/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OG76ParallelWhileSemanticsCore

/-!
# Proof Outlines, Interference-Freedom, Auxiliary Variables, & Soundness (Owicki & Gries 1976)

This module formalizes the Owicki–Gries axiomatic proof system for shared-memory parallel
`While` programs from Susan Owicki and David Gries (*An axiomatic proof technique for parallel
programs I*, *Acta Informatica* **6**(4):319–340, 1976, `doi:10.1007/bf00268134`), proving
unconditional soundness across all interleavings of `cobegin ... coend` together with the
Auxiliary Variable Elimination Rule and both simulation directions (lifting and projection).

## Main Components

1. **Sequential Hoare Logic & Atomic Action Transitions (`Section 1`):**
   - Standard Hoare logic `SeqHoare P s Q` for sequential atomic bodies `SeqCmd` inside `await`
     blocks, with soundness (`seqHoare_sound`) and Cook-style semantic completeness via weakest
     liberal preconditions (`seqWlp`, `seqHoare_wlp`, `seqHoare_complete`).
   - Atomic action records `AtomicAction` (`assign pre x e` or `await pre b body`) with direct
     state transition semantics `AtomicStep` and syntactic extraction of every assertion
     (`assertionsOf`) and every atomic action (`actionsOf`) in an annotated command.
   - Step-counted operational closure `PStepN` equating `PStepStar` with finite step counts
     (`pStepStar_iff_exists_pStepN`, `pStepN_seq_elim`), enabling clean well-founded reasoning
     for `whileLoop` soundness.
2. **Sequential Proof Outlines & Pairwise Interference-Freedom (`Section 2`):**
   - `InterfereFreeAtom a R` (`{R ∧ pre(a)} a {R}`), `InterfereFree (c₁, Q₁) (c₂, Q₂)`, and
     `PairwiseInterfereFree ts` across all distinct threads `i ≠ j` in `cobegin ts`.
   - `SeqOutline c Q`: well-annotated Owicki–Gries proof outline covering all constructs
     including nested `cobegin` blocks with pairwise interference-freedom.
   - **Step Preservation Theorem (`seqOutline_step_preservation`):** every small step from a
     valid `SeqOutline` preserves outline validity, advances `entryPre`, and preserves every
     interference-free external assertion `R`, yielding `seqOutline_sound`.
3. **Auxiliary-Variable Discipline, Erasure, Lifting, & Projection (`Section 3`):**
   - `ErasesAuxSeq A s s'` and `ErasesAux A c c'`: Owicki–Gries §4 auxiliary-variable relation
     requiring variables in `A` to occur only in assignments targeting `A` (never in guards or
     right-hand sides of program-variable assignments), supporting both `skip`-substitution
     and clean erasure of auxiliary sequences (`⟨x := x + 1; y := 1⟩ ⇝ ⟨x := x + 1⟩`,
     `y := 0; c ⇝ c`) as well as annotation stripping.
   - Constructive erasure functions `eraseAuxSeq` / `eraseAux` and syntactic predicate
     `IsAuxVarSet` with bridge `isAuxVarSet_erasesAux`.
   - **Bidirectional Simulation:**
     - **Lifting (`pStepStar_erasesAux_lift`):** every terminating execution of the erased
       command `c'` lifts to a terminating execution of `c` agreeing off `A` (justifying
       `OGProof.auxVar` soundness).
     - **Projection (`pStepStar_erasesAux_project`):** every terminating execution of `c`
       projects to a terminating execution of `c'` agreeing off `A` (supporting relative
       completeness with ghost program counters).
4. **Owicki–Gries Proof System (`OGProof`) & Flagship Soundness Theorem (`Section 4`):**
   - Full inductive proof system `OGProof P c Q` covering `skip`, `assign`, `seq`, `ite`,
     `whileLoop`, `await`, `conseq`, **`cobegin`** (local `SeqOutline` +
     `PairwiseInterfereFree`), and **`auxVar`** (Auxiliary Variable Elimination Rule).
   - **Flagship Theorem 1 (`og76_soundness`):** every derivable `OGProof P c Q` guarantees
     `PartialCorrect P c Q` across ALL possible interleavings of `cobegin ... coend`.

## Prior Art

The annotated proof-outline calculus, pairwise interference-freedom condition, and
auxiliary-variable rule follow Owicki and Gries (1976, `doi:10.1007/bf00268134`), building on
Hoare (1969) and preceding Jones (1983) Rely-Guarantee. Notable prior mechanizations include
Nieto's Isabelle/HOL `HOL-Hoare_Parallel`, Preoteasa's formalizations, and Coq and Lean
Owicki–Gries libraries.
-/

set_option autoImplicit false

namespace PNP.OG76InterferenceFreedomCore

open PNP.OG76ParallelWhileSemanticsCore

/-! ## Section 1: Sequential Hoare Logic, Atomic Actions, and Step-Counted Closure -/

/-- Standard Hoare logic `SeqHoare P s Q` for sequential bodies inside `await` blocks. -/
inductive SeqHoare : Assn → SeqCmd → Assn → Prop where
  | skip (P : Assn) : SeqHoare P .skip P
  | assign (P : Assn) (x : Var) (e : AExpr) : SeqHoare (aSubst P x e) (.assign x e) P
  | seq {P Q R : Assn} {s₁ s₂ : SeqCmd} :
      SeqHoare P s₁ Q → SeqHoare Q s₂ R → SeqHoare P (.seq s₁ s₂) R
  | ite {P Q : Assn} {b : BExpr} {s₁ s₂ : SeqCmd} :
      SeqHoare (aAnd P (aBExpr b)) s₁ Q →
      SeqHoare (aAnd P (aBNot b)) s₂ Q →
      SeqHoare P (.ite b s₁ s₂) Q
  | whileLoop {inv : Assn} {b : BExpr} {body : SeqCmd} :
      SeqHoare (aAnd inv (aBExpr b)) body inv →
      SeqHoare inv (.whileLoop b body) (aAnd inv (aBNot b))
  | conseq {P P' Q Q' : Assn} {s : SeqCmd} :
      aEntails P P' → SeqHoare P' s Q' → aEntails Q' Q → SeqHoare P s Q

/-- Soundness of sequential Hoare logic `SeqHoare` with respect to `SeqEval`. -/
theorem seqHoare_sound {P Q : Assn} {s : SeqCmd} (h : SeqHoare P s Q) :
    ∀ {σ σ' : State}, P σ → SeqEval s σ σ' → Q σ' := by
  induction h with
  | skip _ =>
    intro σ σ' hP hev
    cases hev
    exact hP
  | assign _ _ _ =>
    intro σ σ' hP hev
    cases hev
    exact hP
  | seq _ _ ih₁ ih₂ =>
    intro σ σ' hP hev
    cases hev with
    | seq hev₁ hev₂ => exact ih₂ (ih₁ hP hev₁) hev₂
  | ite _ _ ih₁ ih₂ =>
    intro σ σ' hP hev
    cases hev with
    | iteTrue hb hev₁ => exact ih₁ ⟨hP, hb⟩ hev₁
    | iteFalse hb hev₂ => exact ih₂ ⟨hP, hb⟩ hev₂
  | whileLoop _ ih =>
    intro σ σ' hP hev
    generalize hs : SeqCmd.whileLoop _ _ = s' at hev
    induction hev with
    | skip | assign | seq _ _ | iteTrue _ _ | iteFalse _ _ => cases hs
    | whileFalse hb =>
      cases hs
      exact ⟨hP, hb⟩
    | whileTrue hb hev_body _ _ ih_rest =>
      cases hs
      exact ih_rest (ih ⟨hP, hb⟩ hev_body) rfl
  | conseq hP' _ hQ' ih =>
    intro σ σ' hP hev
    exact hQ' _ (ih (hP' _ hP) hev)

/-- Semantic weakest liberal precondition for sequential commands inside `await`. -/
def seqWlp (s : SeqCmd) (Q : Assn) : Assn :=
  fun σ => ∀ σ' : State, SeqEval s σ σ' → Q σ'

/-- Every sequential command satisfies `SeqHoare (seqWlp s Q) s Q` (Cook-style completeness). -/
theorem seqHoare_wlp (s : SeqCmd) (Q : Assn) : SeqHoare (seqWlp s Q) s Q := by
  induction s generalizing Q with
  | skip =>
    refine .conseq ?_ (.skip Q) (fun _ h => h)
    intro σ hw
    exact hw σ .skip
  | assign x e =>
    refine .conseq ?_ (.assign Q x e) (fun _ h => h)
    intro σ hw
    exact hw (updateState σ x (e.eval σ)) .assign
  | seq s₁ s₂ ih₁ ih₂ =>
    refine .conseq ?_ (.seq (ih₁ (seqWlp s₂ Q)) (ih₂ Q)) (fun _ h => h)
    intro σ hw σ₁ hev₁ σ₂ hev₂
    exact hw σ₂ (.seq hev₁ hev₂)
  | ite b s₁ s₂ ih₁ ih₂ =>
    refine .ite ?_ ?_
    · refine .conseq ?_ (ih₁ Q) (fun _ h => h)
      intro σ ⟨hw, hb⟩ σ' hev₁
      exact hw σ' (.iteTrue hb hev₁)
    · refine .conseq ?_ (ih₂ Q) (fun _ h => h)
      intro σ ⟨hw, hb⟩ σ' hev₂
      exact hw σ' (.iteFalse hb hev₂)
  | whileLoop b body ih =>
    let inv : Assn := seqWlp (.whileLoop b body) Q
    have hbody : SeqHoare (aAnd inv (aBExpr b)) body inv := by
      refine .conseq ?_ (ih inv) (fun _ h => h)
      intro σ ⟨hw, hb⟩ σ₁ hev₁ σ₂ hev₂
      exact hw σ₂ (.whileTrue hb hev₁ hev₂)
    refine .conseq (fun _ h => h) (.whileLoop hbody) ?_
    intro σ ⟨hw, hb⟩
    exact hw σ (.whileFalse hb)

/-- Relative completeness of `SeqHoare` over shallow assertions: semantic validity implies
derivability in `SeqHoare`. -/
theorem seqHoare_complete {P Q : Assn} {s : SeqCmd}
    (hvalid : ∀ σ σ' : State, P σ → SeqEval s σ σ' → Q σ') :
    SeqHoare P s Q :=
  .conseq (fun σ hP σ' hev => hvalid σ σ' hP hev) (seqHoare_wlp s Q) (fun _ h => h)

/-- Step-counted closure of `PStep` taking exactly `n` small steps. -/
inductive PStepN : Nat → (AnnCmd × State) → (AnnCmd × State) → Prop where
  | refl (cfg : AnnCmd × State) : PStepN 0 cfg cfg
  | step {n : Nat} {cfg₁ cfg₂ cfg₃ : AnnCmd × State} :
      PStep cfg₁ cfg₂ → PStepN n cfg₂ cfg₃ → PStepN (n + 1) cfg₁ cfg₃

/-- Converting a step-counted run `PStepN n` back into `PStepStar`. -/
theorem pStepN_to_star {n : Nat} {cfg₁ cfg₂ : AnnCmd × State} (h : PStepN n cfg₁ cfg₂) :
    PStepStar cfg₁ cfg₂ := by
  induction h with
  | refl _ => exact .refl _
  | step hstep _ ih => exact .step hstep ih

/-- Every `PStepStar` run has a finite step count `n : Nat` witnessing `PStepN n`. -/
theorem pStepStar_to_n {cfg₁ cfg₂ : AnnCmd × State} (h : PStepStar cfg₁ cfg₂) :
    ∃ n : Nat, PStepN n cfg₁ cfg₂ := by
  induction h with
  | refl _ => exact ⟨0, .refl _⟩
  | step hstep _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step hstep hn⟩

/-- Equivalence between `PStepStar` and existence of a step-counted run `PStepN n`. -/
theorem pStepStar_iff_exists_pStepN {cfg₁ cfg₂ : AnnCmd × State} :
    PStepStar cfg₁ cfg₂ ↔ ∃ n : Nat, PStepN n cfg₁ cfg₂ :=
  ⟨pStepStar_to_n, fun ⟨_, hn⟩ => pStepN_to_star hn⟩

/-- Step-counted decomposition of sequential termination: `PStepN n (.seq c₁ c₂, σ) (.skip, σ')`
splits into runs of `c₁` and `c₂` whose step counts sum to strictly less than `n`. -/
theorem pStepN_seq_elim {n : Nat} {c₁ c₂ : AnnCmd} {σ σ' : State}
    (h : PStepN n (.seq c₁ c₂, σ) (.skip, σ')) :
    ∃ (n₁ n₂ : Nat) (σ₁ : State),
      n₁ + n₂ < n ∧ PStepN n₁ (c₁, σ) (.skip, σ₁) ∧ PStepN n₂ (c₂, σ₁) (.skip, σ') := by
  generalize hcfg₁ : (AnnCmd.seq c₁ c₂, σ) = cfg₁ at h
  generalize hcfg₂ : (AnnCmd.skip, σ') = cfg₂ at h
  induction h generalizing c₁ σ with
  | refl _ =>
    rw [← hcfg₁] at hcfg₂
    cases hcfg₂
  | @step m _ cfg_mid _ hstep hrest ih =>
    subst hcfg₁
    cases hstep with
    | seqStep h₁ =>
      obtain ⟨n₁, n₂, σ₁, hlt, hr₁, hr₂⟩ := ih rfl hcfg₂
      exact ⟨n₁ + 1, n₂, σ₁, by omega, .step h₁ hr₁, hr₂⟩
    | seqSkip =>
      subst hcfg₂
      exact ⟨0, m, σ, by omega, .refl _, hrest⟩

/-- Atomic action extracted from an annotated command, together with its precondition `pre`. -/
inductive AtomicAction : Type where
  | assign (pre : Assn) (x : Var) (e : AExpr) : AtomicAction
  | await (pre : Assn) (b : BExpr) (body : SeqCmd) : AtomicAction

/-- Precondition assertion attached to an atomic action. -/
def AtomicAction.pre : AtomicAction → Assn
  | .assign pre _ _ => pre
  | .await pre _ _ => pre

/-- State transition relation of a single atomic action. -/
inductive AtomicStep : AtomicAction → State → State → Prop where
  | assign {pre : Assn} {x : Var} {e : AExpr} {σ : State} :
      AtomicStep (.assign pre x e) σ (updateState σ x (e.eval σ))
  | await {pre : Assn} {b : BExpr} {body : SeqCmd} {σ σ' : State} :
      b.eval σ = true → SeqEval body σ σ' → AtomicStep (.await pre b body) σ σ'

/-- Variables potentially modified by a single atomic action. -/
def AtomicAction.modVars : AtomicAction → List Var
  | .assign _ x _ => [x]
  | .await _ _ body => body.modVars

/-- An atomic step preserves all variables outside `a.modVars`. -/
theorem atomicStep_preserves_unmodified {a : AtomicAction} {σ σ' : State}
    (h : AtomicStep a σ σ') : ∀ v : Var, v ∉ a.modVars → σ' v = σ v := by
  cases h with
  | @assign _ x _ _ =>
    intro v hv
    have hne : v ≠ x := fun heq => hv (by simp [AtomicAction.modVars, heq])
    exact updateState_ne _ hne _
  | await _ heval =>
    exact seqEval_preserves_unmodified heval

/-- Owicki–Gries single-action interference-freedom: `{R ∧ pre(a)} a {R}`. -/
def InterfereFreeAtom (a : AtomicAction) (R : Assn) : Prop :=
  ∀ σ σ' : State, R σ → a.pre σ → AtomicStep a σ σ' → R σ'

/-- Syntactic Hoare-triple criterion for interference-freedom of an `await` action. -/
theorem interfereFreeAtom_await_of_seqHoare {pre R : Assn} {b : BExpr} {body : SeqCmd}
    (h : SeqHoare (aAnd (aAnd R pre) (aBExpr b)) body R) :
    InterfereFreeAtom (.await pre b body) R := by
  intro σ σ' hR hpre hstep
  cases hstep with
  | await hb heval =>
    exact seqHoare_sound h ⟨⟨hR, hpre⟩, hb⟩ heval

/-- An assertion independent of `a.modVars` is automatically interference-free with `a`. -/
theorem interfereFreeAtom_of_indep {a : AtomicAction} {R : Assn}
    (hind : AssnIndepSet R a.modVars) : InterfereFreeAtom a R := by
  intro σ σ' hR _ hstep
  have hag : AgreeOff a.modVars σ' σ := atomicStep_preserves_unmodified hstep
  exact (hind σ' σ hag).mpr hR

/-- Conjunction preserves `InterfereFreeAtom`. -/
theorem interfereFreeAtom_aAnd {a : AtomicAction} {R₁ R₂ : Assn}
    (h₁ : InterfereFreeAtom a R₁) (h₂ : InterfereFreeAtom a R₂) :
    InterfereFreeAtom a (aAnd R₁ R₂) :=
  fun σ σ' ⟨hR₁, hR₂⟩ hpre hstep => ⟨h₁ σ σ' hR₁ hpre hstep, h₂ σ σ' hR₂ hpre hstep⟩

/-- Universal quantification over a finite list of threads preserves `InterfereFreeAtom`. -/
theorem interfereFreeAtom_forall_list {a : AtomicAction} {ts : List (AnnCmd × Assn)}
    (hall : ∀ t ∈ ts, InterfereFreeAtom a (entryPre t.1 t.2)) :
    InterfereFreeAtom a (entryPreList ts) := by
  intro σ σ' hR hpre hstep
  rw [entryPreList_iff] at hR ⊢
  intro t ht
  exact hall t ht σ σ' (hR t ht) hpre hstep

mutual
/-- Collects every assertion appearing in an annotated command `c` (including postcondition `Q`). -/
def assertionsOf : AnnCmd → Assn → List Assn
  | .skip, Q => [Q]
  | .assign pre _ _, Q => [pre, Q]
  | .seq c₁ c₂, Q => assertionsOf c₁ (entryPre c₂ Q) ++ assertionsOf c₂ Q
  | .ite pre _ c₁ c₂, Q => pre :: (assertionsOf c₁ Q ++ assertionsOf c₂ Q)
  | .whileLoop inv _ body, Q => inv :: Q :: assertionsOf body inv
  | .await pre _ _, Q => [pre, Q]
  | .cobegin ts, Q => entryPreList ts :: Q :: assertionsOfList ts

/-- Collects all assertions across a list of parallel `(command, postcondition)` threads. -/
def assertionsOfList : List (AnnCmd × Assn) → List Assn
  | [] => []
  | (c, Q) :: rest => assertionsOf c Q ++ assertionsOfList rest
end

/-- Membership characterization for `assertionsOfList`. -/
theorem mem_assertionsOfList_iff (ts : List (AnnCmd × Assn)) (R : Assn) :
    R ∈ assertionsOfList ts ↔ ∃ t ∈ ts, R ∈ assertionsOf t.1 t.2 := by
  induction ts with
  | nil => simp [assertionsOfList]
  | cons hd tl ih =>
    rcases hd with ⟨c, Q⟩
    simp only [assertionsOfList, List.mem_append, ih, List.mem_cons, exists_eq_or_imp]

/-- The entry assertion `entryPre c Q` always belongs to `assertionsOf c Q`. -/
theorem entryPre_mem_assertionsOf (c : AnnCmd) (Q : Assn) :
    entryPre c Q ∈ assertionsOf c Q := by
  cases c with
  | skip => simp [assertionsOf, entryPre]
  | assign pre x e => simp [assertionsOf, entryPre]
  | seq c₁ c₂ =>
    simp only [assertionsOf, entryPre, List.mem_append]
    exact Or.inl (entryPre_mem_assertionsOf c₁ (entryPre c₂ Q))
  | ite pre b c₁ c₂ => simp [assertionsOf, entryPre]
  | whileLoop inv b body => simp [assertionsOf, entryPre]
  | await pre b body => simp [assertionsOf, entryPre]
  | cobegin ts => simp [assertionsOf, entryPre]

/-- The postcondition `Q` always belongs to `assertionsOf c Q`. -/
theorem post_mem_assertionsOf (c : AnnCmd) (Q : Assn) :
    Q ∈ assertionsOf c Q := by
  cases c with
  | skip => simp [assertionsOf]
  | assign pre x e => simp [assertionsOf]
  | seq c₁ c₂ =>
    simp only [assertionsOf, List.mem_append]
    exact Or.inr (post_mem_assertionsOf c₂ Q)
  | ite pre b c₁ c₂ =>
    simp only [assertionsOf, List.mem_cons, List.mem_append]
    exact Or.inr (Or.inl (post_mem_assertionsOf c₁ Q))
  | whileLoop inv b body => simp [assertionsOf]
  | await pre b body => simp [assertionsOf]
  | cobegin ts => simp [assertionsOf]

mutual
/-- Collects every atomic action occurring in an annotated command `c`. -/
def actionsOf : AnnCmd → List AtomicAction
  | .skip => []
  | .assign pre x e => [.assign pre x e]
  | .seq c₁ c₂ => actionsOf c₁ ++ actionsOf c₂
  | .ite _ _ c₁ c₂ => actionsOf c₁ ++ actionsOf c₂
  | .whileLoop _ _ body => actionsOf body
  | .await pre b body => [.await pre b body]
  | .cobegin ts => actionsOfList ts

/-- Collects every atomic action occurring across a list of parallel threads. -/
def actionsOfList : List (AnnCmd × Assn) → List AtomicAction
  | [] => []
  | (c, _) :: rest => actionsOf c ++ actionsOfList rest
end

/-- Membership characterization for `actionsOfList`. -/
theorem mem_actionsOfList_iff (ts : List (AnnCmd × Assn)) (a : AtomicAction) :
    a ∈ actionsOfList ts ↔ ∃ t ∈ ts, a ∈ actionsOf t.1 := by
  induction ts with
  | nil => simp [actionsOfList]
  | cons hd tl ih =>
    rcases hd with ⟨c, Q⟩
    simp only [actionsOfList, List.mem_append, ih, List.mem_cons, exists_eq_or_imp]

/-- Taking a `PStep` never introduces new atomic actions beyond `actionsOf c`. -/
theorem pStep_actions_subset {c c' : AnnCmd} {σ σ' : State}
    (h : PStep (c, σ) (c', σ')) : ∀ a ∈ actionsOf c', a ∈ actionsOf c := by
  generalize hcfg₁ : (c, σ) = cfg₁ at h
  generalize hcfg₂ : (c', σ') = cfg₂ at h
  induction h generalizing c c' σ σ' with
  | assign => cases hcfg₁; cases hcfg₂; intro a ha; cases ha
  | seqStep _ ih =>
    cases hcfg₁; cases hcfg₂
    intro a ha
    simp only [actionsOf, List.mem_append] at ha ⊢
    rcases ha with ha₁ | ha₂
    · exact Or.inl (ih rfl rfl a ha₁)
    · exact Or.inr ha₂
  | seqSkip =>
    cases hcfg₁; cases hcfg₂
    intro a ha
    exact List.mem_append_right _ ha
  | iteTrue _ =>
    cases hcfg₁; cases hcfg₂
    intro a ha
    exact List.mem_append_left _ ha
  | iteFalse _ =>
    cases hcfg₁; cases hcfg₂
    intro a ha
    exact List.mem_append_right _ ha
  | whileTrue _ =>
    cases hcfg₁; cases hcfg₂
    intro a ha
    simp only [actionsOf, List.mem_append] at ha ⊢
    rcases ha with h₁ | h₂
    · exact h₁
    · exact h₂
  | whileFalse _ => cases hcfg₁; cases hcfg₂; intro a ha; cases ha
  | awaitStep _ _ => cases hcfg₁; cases hcfg₂; intro a ha; cases ha
  | @cobeginStep ts i ci ci' Qi _ _ hget _ ih =>
    cases hcfg₁; cases hcfg₂
    intro a ha
    simp only [actionsOf, mem_actionsOfList_iff] at ha ⊢
    obtain ⟨t, ht, hat⟩ := ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    rw [List.length_set] at hj
    by_cases hji : j = i
    · subst hji
      rw [List.getElem_set_self] at hat
      exact ⟨(ci, Qi), List.mem_of_getElem? hget, ih rfl rfl a hat⟩
    · rw [List.getElem_set_ne (Ne.symm hji)] at hat
      exact ⟨ts[j], List.getElem_mem hj, hat⟩
  | cobeginJoin _ => cases hcfg₁; cases hcfg₂; intro a ha; cases ha

/-- Every `PStep` either leaves the state unchanged or executes an `AtomicAction ∈ actionsOf c`. -/
theorem pStep_executes_action_or_stutter {c c' : AnnCmd} {σ σ' : State}
    (h : PStep (c, σ) (c', σ')) :
    σ' = σ ∨ ∃ a ∈ actionsOf c, AtomicStep a σ σ' := by
  generalize hcfg₁ : (c, σ) = cfg₁ at h
  generalize hcfg₂ : (c', σ') = cfg₂ at h
  induction h generalizing c c' σ σ' with
  | @assign P x e _ =>
    cases hcfg₁; cases hcfg₂
    exact Or.inr ⟨.assign P x e, by simp [actionsOf], .assign⟩
  | seqStep _ ih =>
    cases hcfg₁; cases hcfg₂
    rcases ih rfl rfl with hst | ⟨a, ha, hact⟩
    · exact Or.inl hst
    · exact Or.inr ⟨a, List.mem_append_left _ ha, hact⟩
  | seqSkip => cases hcfg₁; cases hcfg₂; exact Or.inl rfl
  | iteTrue _ => cases hcfg₁; cases hcfg₂; exact Or.inl rfl
  | iteFalse _ => cases hcfg₁; cases hcfg₂; exact Or.inl rfl
  | whileTrue _ => cases hcfg₁; cases hcfg₂; exact Or.inl rfl
  | whileFalse _ => cases hcfg₁; cases hcfg₂; exact Or.inl rfl
  | @awaitStep P b body _ _ hb heval =>
    cases hcfg₁; cases hcfg₂
    exact Or.inr ⟨.await P b body, by simp [actionsOf], .await hb heval⟩
  | @cobeginStep ts i ci ci' Qi _ _ hget _ ih =>
    cases hcfg₁; cases hcfg₂
    rcases ih rfl rfl with hst | ⟨a, ha, hact⟩
    · exact Or.inl hst
    · refine Or.inr ⟨a, ?_, hact⟩
      rw [actionsOf, mem_actionsOfList_iff]
      exact ⟨(ci, Qi), List.mem_of_getElem? hget, ha⟩
  | cobeginJoin _ => cases hcfg₁; cases hcfg₂; exact Or.inl rfl

/-! ## Section 2: Proof Outlines, Interference-Freedom, & Step Preservation -/

/-- Component `(c₁, Q₁)` does not interfere with `(c₂, Q₂)` iff every atomic action in `c₁`
preserves every assertion in `assertionsOf c₂ Q₂`. -/
def InterfereFree (t₁ t₂ : AnnCmd × Assn) : Prop :=
  ∀ a ∈ actionsOf t₁.1, ∀ R ∈ assertionsOf t₂.1 t₂.2, InterfereFreeAtom a R

/-- Pairwise interference-freedom across a list of parallel threads: for all distinct indices
`i ≠ j`, every atomic action in thread `i` preserves every assertion in thread `j`. -/
def PairwiseInterfereFree (ts : List (AnnCmd × Assn)) : Prop :=
  ∀ (i j : Nat) (tᵢ tⱼ : AnnCmd × Assn),
    i ≠ j → ts[i]? = some tᵢ → ts[j]? = some tⱼ → InterfereFree tᵢ tⱼ

/-- Two-thread helper constructor for `PairwiseInterfereFree [t₁, t₂]`. -/
theorem pairwiseInterfereFree_pair {t₁ t₂ : AnnCmd × Assn}
    (h₁₂ : InterfereFree t₁ t₂) (h₂₁ : InterfereFree t₂ t₁) :
    PairwiseInterfereFree [t₁, t₂] := by
  intro i j ti tj hne hi hj
  cases i with
  | zero =>
    simp at hi; subst hi
    cases j with
    | zero => exact False.elim (hne rfl)
    | succ j' =>
      cases j' with
      | zero => simp at hj; subst hj; exact h₁₂
      | succ _ => simp at hj
  | succ i' =>
    cases i' with
    | zero =>
      simp at hi; subst hi
      cases j with
      | zero => simp at hj; subst hj; exact h₂₁
      | succ j' =>
        cases j' with
        | zero => exact False.elim (hne rfl)
        | succ _ => simp at hj
    | succ _ => simp at hi

/-- Owicki–Gries valid annotated proof outline `SeqOutline c Q`.

Every local step inside `c` validates the next control point's assertion, and every nested
`cobegin ts` requires valid outlines for all threads, pairwise interference-freedom among
distinct threads, and that the conjunction of thread postconditions entails `Q`. -/
inductive SeqOutline : AnnCmd → Assn → Prop where
  | skip (Q : Assn) : SeqOutline .skip Q
  | assign {pre Q : Assn} {x : Var} {e : AExpr} :
      aEntails pre (aSubst Q x e) →
      SeqOutline (.assign pre x e) Q
  | seq {c₁ c₂ : AnnCmd} {Q : Assn} :
      SeqOutline c₁ (entryPre c₂ Q) →
      SeqOutline c₂ Q →
      SeqOutline (.seq c₁ c₂) Q
  | ite {pre Q : Assn} {b : BExpr} {c₁ c₂ : AnnCmd} :
      aEntails (aAnd pre (aBExpr b)) (entryPre c₁ Q) →
      aEntails (aAnd pre (aBNot b)) (entryPre c₂ Q) →
      SeqOutline c₁ Q →
      SeqOutline c₂ Q →
      SeqOutline (.ite pre b c₁ c₂) Q
  | whileLoop {inv Q : Assn} {b : BExpr} {body : AnnCmd} :
      aEntails (aAnd inv (aBExpr b)) (entryPre body inv) →
      aEntails (aAnd inv (aBNot b)) Q →
      SeqOutline body inv →
      SeqOutline (.whileLoop inv b body) Q
  | await {pre Q : Assn} {b : BExpr} {body : SeqCmd} :
      SeqHoare (aAnd pre (aBExpr b)) body Q →
      SeqOutline (.await pre b body) Q
  | cobegin {ts : List (AnnCmd × Assn)} {Q : Assn} :
      (∀ t ∈ ts, SeqOutline t.1 t.2) →
      PairwiseInterfereFree ts →
      aEntails (fun σ => ∀ t ∈ ts, t.2 σ) Q →
      SeqOutline (.cobegin ts) Q

/-- If an atomic action `a` preserves every assertion in `assertionsOf c Q`, then after any
single step `PStep (c, σ) (c', σ')`, `a` preserves every assertion in `assertionsOf c' Q`. -/
theorem pStep_preserves_interfereFreeAtom {c c' : AnnCmd} {Q : Assn} {σ σ' : State}
    {a : AtomicAction}
    (hstep : PStep (c, σ) (c', σ'))
    (hif : ∀ R ∈ assertionsOf c Q, InterfereFreeAtom a R) :
    ∀ R ∈ assertionsOf c' Q, InterfereFreeAtom a R := by
  generalize hcfg₁ : (c, σ) = cfg₁ at hstep
  generalize hcfg₂ : (c', σ') = cfg₂ at hstep
  induction hstep generalizing c c' Q σ σ' with
  | assign =>
    cases hcfg₁; cases hcfg₂
    intro R hR
    simp only [assertionsOf, List.mem_cons, List.not_mem_nil, or_false] at hR
    subst hR
    exact hif R (by simp [assertionsOf])
  | @seqStep c₁ c₁' c₂ _ _ _ ih =>
    cases hcfg₁; cases hcfg₂
    intro R hR
    simp only [assertionsOf, List.mem_append] at hR
    rcases hR with hR₁ | hR₂
    · exact ih (fun S hS => hif S (List.mem_append_left _ hS)) rfl rfl R hR₁
    · exact hif R (List.mem_append_right _ hR₂)
  | seqSkip =>
    cases hcfg₁; cases hcfg₂
    intro R hR
    exact hif R (List.mem_append_right _ hR)
  | iteTrue _ =>
    cases hcfg₁; cases hcfg₂
    intro R hR
    exact hif R (List.mem_cons_of_mem _ (List.mem_append_left _ hR))
  | iteFalse _ =>
    cases hcfg₁; cases hcfg₂
    intro R hR
    exact hif R (List.mem_cons_of_mem _ (List.mem_append_right _ hR))
  | @whileTrue inv b body _ _ =>
    cases hcfg₁; cases hcfg₂
    intro R hR
    simp only [assertionsOf, entryPre, List.mem_append] at hR
    rcases hR with hbody | hloop
    · exact hif R (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbody))
    · exact hif R hloop
  | whileFalse _ =>
    cases hcfg₁; cases hcfg₂
    intro R hR
    simp only [assertionsOf, List.mem_cons, List.not_mem_nil, or_false] at hR
    subst hR
    exact hif R (by simp [assertionsOf])
  | awaitStep _ _ =>
    cases hcfg₁; cases hcfg₂
    intro R hR
    simp only [assertionsOf, List.mem_cons, List.not_mem_nil, or_false] at hR
    subst hR
    exact hif R (by simp [assertionsOf])
  | @cobeginStep ts i ci ci' Qi _ _ hget _ ih =>
    cases hcfg₁; cases hcfg₂
    intro R hR
    simp only [assertionsOf, List.mem_cons] at hR
    have hif_list : ∀ t ∈ ts, ∀ S ∈ assertionsOf t.1 t.2, InterfereFreeAtom a S := by
      intro t ht S hS
      apply hif S
      simp only [assertionsOf, List.mem_cons, mem_assertionsOfList_iff]
      exact Or.inr (Or.inr ⟨t, ht, hS⟩)
    have hif_ci' : ∀ S ∈ assertionsOf ci' Qi, InterfereFreeAtom a S :=
      ih (hif_list (ci, Qi) (List.mem_of_getElem? hget)) rfl rfl
    rcases hR with rfl | rfl | hmem
    · apply interfereFreeAtom_forall_list
      intro t ht
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
      rw [List.length_set] at hj
      by_cases hji : j = i
      · subst hji
        rw [List.getElem_set_self]
        exact hif_ci' _ (entryPre_mem_assertionsOf ci' Qi)
      · rw [List.getElem_set_ne (Ne.symm hji)]
        exact hif_list ts[j] (List.getElem_mem hj) _ (entryPre_mem_assertionsOf _ _)
    · exact hif R (by simp [assertionsOf])
    · rw [mem_assertionsOfList_iff] at hmem
      obtain ⟨t, ht, hRt⟩ := hmem
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
      rw [List.length_set] at hj
      by_cases hji : j = i
      · subst hji
        rw [List.getElem_set_self] at hRt
        exact hif_ci' R hRt
      · rw [List.getElem_set_ne (Ne.symm hji)] at hRt
        exact hif_list ts[j] (List.getElem_mem hj) R hRt
  | cobeginJoin _ =>
    cases hcfg₁; cases hcfg₂
    intro R hR
    simp only [assertionsOf, List.mem_cons, List.not_mem_nil, or_false] at hR
    subst hR
    exact hif R (by simp [assertionsOf])

/-- **Owicki–Gries Step Preservation & Interference-Freedom Lemma:**
If `SeqOutline c Q` holds, `entryPre c Q σ` holds, and `PStep (c, σ) (c', σ')`, then:
1. `SeqOutline c' Q` continues to hold,
2. `entryPre c' Q σ'` holds in the successor state, and
3. Every external assertion `R` that is interference-free with all actions of `c` and holds in `σ`
   continues to hold in `σ'`. -/
theorem seqOutline_step_preservation {c c' : AnnCmd} {Q : Assn} {σ σ' : State}
    (hout : SeqOutline c Q)
    (hpre : entryPre c Q σ)
    (hstep : PStep (c, σ) (c', σ')) :
    SeqOutline c' Q ∧
    entryPre c' Q σ' ∧
    (∀ R : Assn, (∀ a ∈ actionsOf c, InterfereFreeAtom a R) → R σ → R σ') := by
  generalize hcfg₁ : (c, σ) = cfg₁ at hstep
  generalize hcfg₂ : (c', σ') = cfg₂ at hstep
  induction hstep generalizing c c' Q σ σ' with
  | @assign P x e _ =>
    cases hcfg₁; cases hcfg₂
    cases hout with
    | assign hent =>
      refine ⟨.skip Q, hent _ hpre, fun R hif hR => ?_⟩
      exact hif (.assign P x e) (by simp [actionsOf]) _ _ hR hpre .assign
  | @seqStep c₁ c₁' c₂ _ _ _ ih =>
    cases hcfg₁; cases hcfg₂
    cases hout with
    | seq hout₁ hout₂ =>
      obtain ⟨hout₁', hpre₁', hpres⟩ := ih hout₁ hpre rfl rfl
      refine ⟨.seq hout₁' hout₂, hpre₁', fun R hif hR => ?_⟩
      exact hpres R (fun a ha => hif a (List.mem_append_left _ ha)) hR
  | seqSkip =>
    cases hcfg₁; cases hcfg₂
    cases hout with
    | seq _ hout₂ =>
      exact ⟨hout₂, hpre, fun _ _ hR => hR⟩
  | iteTrue hb =>
    cases hcfg₁; cases hcfg₂
    cases hout with
    | ite h₁ _ hout₁ _ =>
      exact ⟨hout₁, h₁ _ ⟨hpre, hb⟩, fun _ _ hR => hR⟩
  | iteFalse hb =>
    cases hcfg₁; cases hcfg₂
    cases hout with
    | ite _ h₂ _ hout₂ =>
      exact ⟨hout₂, h₂ _ ⟨hpre, hb⟩, fun _ _ hR => hR⟩
  | whileTrue hb =>
    cases hcfg₁; cases hcfg₂
    cases hout with
    | whileLoop hbody hexit hout_body =>
      exact ⟨.seq hout_body (.whileLoop hbody hexit hout_body), hbody _ ⟨hpre, hb⟩,
        fun _ _ hR => hR⟩
  | whileFalse hb =>
    cases hcfg₁; cases hcfg₂
    cases hout with
    | whileLoop _ hexit _ =>
      exact ⟨.skip Q, hexit _ ⟨hpre, hb⟩, fun _ _ hR => hR⟩
  | @awaitStep P b body _ _ hb heval =>
    cases hcfg₁; cases hcfg₂
    cases hout with
    | await hhoare =>
      refine ⟨.skip Q, seqHoare_sound hhoare ⟨hpre, hb⟩ heval, fun R hif hR => ?_⟩
      exact hif (.await P b body) (by simp [actionsOf]) _ _ hR hpre (.await hb heval)
  | @cobeginStep ts i ci ci' Qi σ₀ σ₁ hget hstep_i ih =>
    cases hcfg₁; cases hcfg₂
    cases hout with
    | cobegin hall_out hpif hent_post =>
      have hpre_all : ∀ t ∈ ts, entryPre t.1 t.2 σ₀ := (entryPreList_iff ts σ₀).mp hpre
      have hci_mem : (ci, Qi) ∈ ts := List.mem_of_getElem? hget
      obtain ⟨hout_i', hpre_i', hpres_i⟩ :=
        ih (hall_out (ci, Qi) hci_mem) (hpre_all (ci, Qi) hci_mem) rfl rfl
      have hlt : i < ts.length := (List.getElem?_eq_some_iff.mp hget).1
      have hall_out' : ∀ t ∈ ts.set i (ci', Qi), SeqOutline t.1 t.2 := by
        intro t ht
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
        rw [List.length_set] at hj
        by_cases hji : j = i
        · subst hji
          rw [List.getElem_set_self]
          exact hout_i'
        · rw [List.getElem_set_ne (Ne.symm hji)]
          exact hall_out ts[j] (List.getElem_mem hj)
      have hpif' : PairwiseInterfereFree (ts.set i (ci', Qi)) := by
        intro j k tj tk hjk hj hk
        by_cases hji : j = i
        · subst hji
          rw [List.getElem?_set_self hlt] at hj
          cases hj
          rw [List.getElem?_set_ne hjk] at hk
          have hif_orig := hpif j k (ci, Qi) tk hjk hget hk
          intro a ha R hR
          exact hif_orig a (pStep_actions_subset hstep_i a ha) R hR
        · rw [List.getElem?_set_ne (Ne.symm hji)] at hj
          by_cases hki : k = i
          · subst hki
            rw [List.getElem?_set_self hlt] at hk
            cases hk
            have hif_orig := hpif j k tj (ci, Qi) hjk hj hget
            intro a ha R hR
            exact pStep_preserves_interfereFreeAtom hstep_i (hif_orig a ha) R hR
          · rw [List.getElem?_set_ne (Ne.symm hki)] at hk
            exact hpif j k tj tk hjk hj hk
      have hent_post' : aEntails (fun s => ∀ t ∈ ts.set i (ci', Qi), t.2 s) Q := by
        intro s hs
        apply hent_post s
        intro t ht
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
        have hmem_set : (ts.set i (ci', Qi))[j]'(by simpa using hj) ∈ ts.set i (ci', Qi) :=
          List.getElem_mem (by simpa using hj)
        have hpost_j := hs _ hmem_set
        by_cases hji : j = i
        · subst hji
          rw [List.getElem_set_self] at hpost_j
          have hget_eq : ts[j] = (ci, Qi) := by
            have := List.getElem?_eq_getElem hj
            rw [hget] at this
            exact (Option.some.inj this).symm
          rw [hget_eq]
          exact hpost_j
        · rw [List.getElem_set_ne (Ne.symm hji)] at hpost_j
          exact hpost_j
      have hpre' : entryPre (.cobegin (ts.set i (ci', Qi))) Q σ₁ := by
        rw [entryPre_cobegin_iff]
        intro t ht
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
        rw [List.length_set] at hj
        by_cases hji : j = i
        · subst hji
          rw [List.getElem_set_self]
          exact hpre_i'
        · rw [List.getElem_set_ne (Ne.symm hji)]
          have hget_j : ts[j]? = some ts[j] := List.getElem?_eq_getElem hj
          have hif_ij : InterfereFree (ci, Qi) ts[j] :=
            hpif i j (ci, Qi) ts[j] (Ne.symm hji) hget hget_j
          exact hpres_i (entryPre ts[j].1 ts[j].2)
            (fun a ha => hif_ij a ha _ (entryPre_mem_assertionsOf ts[j].1 ts[j].2))
            (hpre_all ts[j] (List.getElem_mem hj))
      refine ⟨.cobegin hall_out' hpif' hent_post', hpre', fun R hif hR => ?_⟩
      apply hpres_i R _ hR
      intro a ha
      apply hif a
      rw [actionsOf, mem_actionsOfList_iff]
      exact ⟨(ci, Qi), hci_mem, ha⟩
  | @cobeginJoin ts σ₀ hall_skip =>
    cases hcfg₁; cases hcfg₂
    cases hout with
    | cobegin _ _ hent_post =>
      have hposts : ∀ t ∈ ts, t.2 σ₀ := by
        intro t ht
        have h1 : entryPre t.1 t.2 σ₀ := (entryPreList_iff ts σ₀).mp hpre t ht
        rw [hall_skip t ht] at h1
        exact h1
      exact ⟨.skip Q, hent_post σ₀ hposts, fun _ _ hR => hR⟩

/-- Multi-step preservation for `SeqOutline`: every `PStepStar` run preserves outline validity
and the current entry assertion. -/
theorem seqOutline_star_preservation {c c' : AnnCmd} {Q : Assn} {σ σ' : State}
    (hout : SeqOutline c Q)
    (hpre : entryPre c Q σ)
    (hrun : PStepStar (c, σ) (c', σ')) :
    SeqOutline c' Q ∧ entryPre c' Q σ' := by
  generalize hcfg₁ : (c, σ) = cfg₁ at hrun
  generalize hcfg₂ : (c', σ') = cfg₂ at hrun
  induction hrun generalizing c σ with
  | refl _ =>
    rw [← hcfg₁] at hcfg₂
    cases hcfg₂
    exact ⟨hout, hpre⟩
  | @step _ cfg_mid _ hstep _ ih =>
    subst hcfg₁
    rcases cfg_mid with ⟨c_mid, σ_mid⟩
    obtain ⟨hout_mid, hpre_mid, _⟩ := seqOutline_step_preservation hout hpre hstep
    exact ih hout_mid hpre_mid rfl hcfg₂

/-- Every valid `SeqOutline c Q` guarantees partial correctness `{entryPre c Q} c {Q}` over
all possible interleavings. -/
theorem seqOutline_sound {c : AnnCmd} {Q : Assn} (hout : SeqOutline c Q) :
    PartialCorrect (entryPre c Q) c Q := by
  intro σ σ' hpre hrun
  exact (seqOutline_star_preservation hout hpre hrun).2

/-! ## Section 3: Auxiliary-Variable Discipline, Erasure, Lifting, & Projection -/

/-- Auxiliary-variable erasure relation for sequential commands `SeqCmd` (Owicki & Gries §4).

Variables in `A` may appear only in assignments targeting `A`; erasure removes such assignments
(turning them into `skip` or absorbing them across `seq`) while preserving all program-variable
operations and guards unchanged. -/
inductive ErasesAuxSeq (A : List Var) : SeqCmd → SeqCmd → Prop where
  | skip : ErasesAuxSeq A .skip .skip
  | assignAux {x : Var} {e : AExpr} :
      x ∈ A → ErasesAuxSeq A (.assign x e) .skip
  | assignProg {x : Var} {e : AExpr} :
      x ∉ A → (∀ v ∈ e.vars, v ∉ A) → ErasesAuxSeq A (.assign x e) (.assign x e)
  | seq {s₁ s₁' s₂ s₂' : SeqCmd} :
      ErasesAuxSeq A s₁ s₁' → ErasesAuxSeq A s₂ s₂' →
      ErasesAuxSeq A (.seq s₁ s₂) (.seq s₁' s₂')
  | seqSkipLeft {s₁ s₂ s₂' : SeqCmd} :
      ErasesAuxSeq A s₁ .skip → ErasesAuxSeq A s₂ s₂' →
      ErasesAuxSeq A (.seq s₁ s₂) s₂'
  | seqSkipRight {s₁ s₁' s₂ : SeqCmd} :
      ErasesAuxSeq A s₁ s₁' → ErasesAuxSeq A s₂ .skip →
      ErasesAuxSeq A (.seq s₁ s₂) s₁'
  | ite {b : BExpr} {s₁ s₁' s₂ s₂' : SeqCmd} :
      (∀ v ∈ b.vars, v ∉ A) →
      ErasesAuxSeq A s₁ s₁' → ErasesAuxSeq A s₂ s₂' →
      ErasesAuxSeq A (.ite b s₁ s₂) (.ite b s₁' s₂')
  | whileLoop {b : BExpr} {body body' : SeqCmd} :
      (∀ v ∈ b.vars, v ∉ A) →
      ErasesAuxSeq A body body' →
      ErasesAuxSeq A (.whileLoop b body) (.whileLoop b body')

/-- Reflexivity of `ErasesAuxSeq []` on every sequential command. -/
theorem erasesAuxSeq_nil_refl (s : SeqCmd) : ErasesAuxSeq [] s s := by
  induction s with
  | skip => exact .skip
  | assign x e => exact .assignProg (by simp) (fun _ _ => by simp)
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ite _ _ _ ih₁ ih₂ => exact .ite (fun _ _ => by simp) ih₁ ih₂
  | whileLoop _ _ ih => exact .whileLoop (fun _ _ => by simp) ih

/-- Any sequential command erasing to `.skip` terminates from every state while modifying only
auxiliary variables in `A`. -/
theorem erasesAuxSeq_drain {A : List Var} {s : SeqCmd}
    (h : ErasesAuxSeq A s .skip) :
    ∀ σ : State, ∃ σ' : State, SeqEval s σ σ' ∧ AgreeOff A σ' σ := by
  generalize hs' : SeqCmd.skip = s' at h
  induction h with
  | skip =>
    intro σ
    exact ⟨σ, .skip, agreeOff_refl A σ⟩
  | @assignAux x e hx =>
    intro σ
    exact ⟨updateState σ x (e.eval σ), .assign, agreeOff_update_left hx _ (agreeOff_refl A σ)⟩
  | assignProg _ _ => cases hs'
  | seq _ _ => cases hs'
  | seqSkipLeft _ _ ih₁ ih₂ =>
    intro σ
    obtain ⟨σ₁, hev₁, hag₁⟩ := ih₁ rfl σ
    obtain ⟨σ₂, hev₂, hag₂⟩ := ih₂ hs' σ₁
    exact ⟨σ₂, .seq hev₁ hev₂, agreeOff_trans hag₂ hag₁⟩
  | seqSkipRight _ _ ih₁ ih₂ =>
    intro σ
    obtain ⟨σ₁, hev₁, hag₁⟩ := ih₁ hs' σ
    obtain ⟨σ₂, hev₂, hag₂⟩ := ih₂ rfl σ₁
    exact ⟨σ₂, .seq hev₁ hev₂, agreeOff_trans hag₂ hag₁⟩
  | ite _ _ _ => cases hs'
  | whileLoop _ _ => cases hs'

/-- Forward simulation (lifting) for sequential auxiliary-variable erasure: any execution of
`s'` lifts to a matching execution of `s` agreeing on all non-auxiliary variables. -/
theorem seqEval_erasesAuxSeq_lift {A : List Var} {s s' : SeqCmd}
    (h : ErasesAuxSeq A s s') :
    ∀ {σ σ_e σ_e' : State},
      AgreeOff A σ σ_e → SeqEval s' σ_e σ_e' →
      ∃ σ' : State, SeqEval s σ σ' ∧ AgreeOff A σ' σ_e' := by
  induction h with
  | skip =>
    intro σ σ_e σ_e' hag hev
    cases hev
    exact ⟨σ, .skip, hag⟩
  | @assignAux x e hx =>
    intro σ σ_e σ_e' hag hev
    cases hev
    exact ⟨updateState σ x (e.eval σ), .assign, agreeOff_update_left hx _ hag⟩
  | @assignProg x e _ he =>
    intro σ σ_e σ_e' hag hev
    cases hev
    have heval : e.eval σ = e.eval σ_e := e.eval_congr_agreeOff he hag
    refine ⟨updateState σ x (e.eval σ), .assign, ?_⟩
    rw [heval]
    exact agreeOff_update_both x _ hag
  | seq _ _ ih₁ ih₂ =>
    intro σ σ_e σ_e' hag hev
    cases hev with
    | seq hev₁ hev₂ =>
      obtain ⟨σ₁, h₁, hag₁⟩ := ih₁ hag hev₁
      obtain ⟨σ₂, h₂, hag₂⟩ := ih₂ hag₁ hev₂
      exact ⟨σ₂, .seq h₁ h₂, hag₂⟩
  | seqSkipLeft h₁ _ _ ih₂ =>
    intro σ σ_e σ_e' hag hev
    obtain ⟨σ₁, h₁', hag₁⟩ := erasesAuxSeq_drain h₁ σ
    obtain ⟨σ₂, h₂', hag₂⟩ := ih₂ (agreeOff_trans hag₁ hag) hev
    exact ⟨σ₂, .seq h₁' h₂', hag₂⟩
  | seqSkipRight _ h₂ ih₁ _ =>
    intro σ σ_e σ_e' hag hev
    obtain ⟨σ₁, h₁', hag₁⟩ := ih₁ hag hev
    obtain ⟨σ₂, h₂', hag₂⟩ := erasesAuxSeq_drain h₂ σ₁
    exact ⟨σ₂, .seq h₁' h₂', agreeOff_trans hag₂ hag₁⟩
  | @ite b _ _ _ _ hb _ _ ih₁ ih₂ =>
    intro σ σ_e σ_e' hag hev
    cases hev with
    | iteTrue hbt hev₁ =>
      have hbt' : b.eval σ = true := (b.eval_congr_agreeOff hb hag).trans hbt
      obtain ⟨σ', h₁', hag'⟩ := ih₁ hag hev₁
      exact ⟨σ', .iteTrue hbt' h₁', hag'⟩
    | iteFalse hbf hev₂ =>
      have hbf' : b.eval σ = false := (b.eval_congr_agreeOff hb hag).trans hbf
      obtain ⟨σ', h₂', hag'⟩ := ih₂ hag hev₂
      exact ⟨σ', .iteFalse hbf' h₂', hag'⟩
  | @whileLoop b body body' hb _ ih_body =>
    intro σ σ_e σ_e' hag hev
    generalize hw : SeqCmd.whileLoop b body' = cmd at hev
    induction hev generalizing σ with
    | skip | assign | seq _ _ | iteTrue _ _ | iteFalse _ _ => cases hw
    | whileFalse hbf =>
      cases hw
      have hbf' : b.eval σ = false := (b.eval_congr_agreeOff hb hag).trans hbf
      exact ⟨σ, .whileFalse hbf', hag⟩
    | whileTrue hbt hev_b _ _ ih_rest =>
      cases hw
      have hbt' : b.eval σ = true := (b.eval_congr_agreeOff hb hag).trans hbt
      obtain ⟨σ₁, hev_b', hag₁⟩ := ih_body hag hev_b
      obtain ⟨σ₂, hev_r', hag₂⟩ := ih_rest hag₁ rfl
      exact ⟨σ₂, .whileTrue hbt' hev_b' hev_r', hag₂⟩

/-- Reverse simulation (projection) for sequential auxiliary-variable erasure: any execution of
`s` projects to a matching execution of `s'` agreeing on all non-auxiliary variables. -/
theorem seqEval_erasesAuxSeq_project {A : List Var} {s s' : SeqCmd}
    (h : ErasesAuxSeq A s s') :
    ∀ {σ σ_e σ' : State},
      AgreeOff A σ σ_e → SeqEval s σ σ' →
      ∃ σ_e' : State, SeqEval s' σ_e σ_e' ∧ AgreeOff A σ' σ_e' := by
  induction h with
  | skip =>
    intro σ σ_e σ' hag hev
    cases hev
    exact ⟨σ_e, .skip, hag⟩
  | @assignAux x e hx =>
    intro σ σ_e σ' hag hev
    cases hev
    exact ⟨σ_e, .skip, agreeOff_update_left hx _ hag⟩
  | @assignProg x e _ he =>
    intro σ σ_e σ' hag hev
    cases hev
    have heval : e.eval σ = e.eval σ_e := e.eval_congr_agreeOff he hag
    refine ⟨updateState σ_e x (e.eval σ_e), .assign, ?_⟩
    rw [heval]
    exact agreeOff_update_both x _ hag
  | seq _ _ ih₁ ih₂ =>
    intro σ σ_e σ' hag hev
    cases hev with
    | seq hev₁ hev₂ =>
      obtain ⟨σ_e₁, h₁, hag₁⟩ := ih₁ hag hev₁
      obtain ⟨σ_e₂, h₂, hag₂⟩ := ih₂ hag₁ hev₂
      exact ⟨σ_e₂, .seq h₁ h₂, hag₂⟩
  | seqSkipLeft _ _ ih₁ ih₂ =>
    intro σ σ_e σ' hag hev
    cases hev with
    | seq hev₁ hev₂ =>
      obtain ⟨σ_e₁, h₁, hag₁⟩ := ih₁ hag hev₁
      cases h₁
      exact ih₂ hag₁ hev₂
  | seqSkipRight _ _ ih₁ ih₂ =>
    intro σ σ_e σ' hag hev
    cases hev with
    | seq hev₁ hev₂ =>
      obtain ⟨σ_e₁, h₁, hag₁⟩ := ih₁ hag hev₁
      obtain ⟨σ_e₂, h₂, hag₂⟩ := ih₂ hag₁ hev₂
      cases h₂
      exact ⟨σ_e₁, h₁, hag₂⟩
  | @ite b _ _ _ _ hb _ _ ih₁ ih₂ =>
    intro σ σ_e σ' hag hev
    cases hev with
    | iteTrue hbt hev₁ =>
      have hbt' : b.eval σ_e = true := (b.eval_congr_agreeOff hb hag).symm.trans hbt
      obtain ⟨σ_e', h₁', hag'⟩ := ih₁ hag hev₁
      exact ⟨σ_e', .iteTrue hbt' h₁', hag'⟩
    | iteFalse hbf hev₂ =>
      have hbf' : b.eval σ_e = false := (b.eval_congr_agreeOff hb hag).symm.trans hbf
      obtain ⟨σ_e', h₂', hag'⟩ := ih₂ hag hev₂
      exact ⟨σ_e', .iteFalse hbf' h₂', hag'⟩
  | @whileLoop b body body' hb _ ih_body =>
    intro σ σ_e σ' hag hev
    generalize hw : SeqCmd.whileLoop b body = cmd at hev
    induction hev generalizing σ_e with
    | skip | assign | seq _ _ | iteTrue _ _ | iteFalse _ _ => cases hw
    | whileFalse hbf =>
      cases hw
      have hbf' : b.eval σ_e = false := (b.eval_congr_agreeOff hb hag).symm.trans hbf
      exact ⟨σ_e, .whileFalse hbf', hag⟩
    | whileTrue hbt hev_b _ _ ih_rest =>
      cases hw
      have hbt' : b.eval σ_e = true := (b.eval_congr_agreeOff hb hag).symm.trans hbt
      obtain ⟨σ_e₁, hev_b', hag₁⟩ := ih_body hag hev_b
      obtain ⟨σ_e₂, hev_r', hag₂⟩ := ih_rest hag₁ rfl
      exact ⟨σ_e₂, .whileTrue hbt' hev_b' hev_r', hag₂⟩

mutual
/-- Auxiliary-variable erasure relation for annotated parallel commands (Owicki & Gries §4).

Enforces the auxiliary-variable discipline (variables in `A` appear only in assignments targeting
`A`) while erasing auxiliary assignments (and optionally stripping annotations on the erased
command). -/
inductive ErasesAux (A : List Var) : AnnCmd → AnnCmd → Prop where
  | skip : ErasesAux A .skip .skip
  | assignAux {P : Assn} {x : Var} {e : AExpr} :
      x ∈ A → ErasesAux A (.assign P x e) .skip
  | assignProg {P P' : Assn} {x : Var} {e : AExpr} :
      x ∉ A → (∀ v ∈ e.vars, v ∉ A) →
      ErasesAux A (.assign P x e) (.assign P' x e)
  | seq {c₁ c₁' c₂ c₂' : AnnCmd} :
      ErasesAux A c₁ c₁' → ErasesAux A c₂ c₂' →
      ErasesAux A (.seq c₁ c₂) (.seq c₁' c₂')
  | seqSkipLeft {c₁ c₂ c₂' : AnnCmd} :
      ErasesAux A c₁ .skip → ErasesAux A c₂ c₂' →
      ErasesAux A (.seq c₁ c₂) c₂'
  | seqSkipRight {c₁ c₁' c₂ : AnnCmd} :
      ErasesAux A c₁ c₁' → ErasesAux A c₂ .skip →
      ErasesAux A (.seq c₁ c₂) c₁'
  | ite {P P' : Assn} {b : BExpr} {c₁ c₁' c₂ c₂' : AnnCmd} :
      (∀ v ∈ b.vars, v ∉ A) →
      ErasesAux A c₁ c₁' → ErasesAux A c₂ c₂' →
      ErasesAux A (.ite P b c₁ c₂) (.ite P' b c₁' c₂')
  | whileLoop {inv inv' : Assn} {b : BExpr} {body body' : AnnCmd} :
      (∀ v ∈ b.vars, v ∉ A) →
      ErasesAux A body body' →
      ErasesAux A (.whileLoop inv b body) (.whileLoop inv' b body')
  | await {P P' : Assn} {b : BExpr} {body body' : SeqCmd} :
      (∀ v ∈ b.vars, v ∉ A) →
      ErasesAuxSeq A body body' →
      ErasesAux A (.await P b body) (.await P' b body')
  | cobegin {ts ts' : List (AnnCmd × Assn)} :
      ErasesAuxList A ts ts' →
      ErasesAux A (.cobegin ts) (.cobegin ts')

/-- Pointwise auxiliary-variable erasure across lists of parallel threads. -/
inductive ErasesAuxList (A : List Var) :
    List (AnnCmd × Assn) → List (AnnCmd × Assn) → Prop where
  | nil : ErasesAuxList A [] []
  | cons {c c' : AnnCmd} {Q Q' : Assn} {ts ts' : List (AnnCmd × Assn)} :
      ErasesAux A c c' → ErasesAuxList A ts ts' →
      ErasesAuxList A ((c, Q) :: ts) ((c', Q') :: ts')
end

mutual
/-- `SameSkeleton c c'` embeds into `ErasesAux [] c c'`. -/
theorem erasesAux_of_sameSkeleton {c c' : AnnCmd} :
    SameSkeleton c c' → ErasesAux [] c c'
  | .skip => .skip
  | .assign => .assignProg (by simp) (fun _ _ => by simp)
  | .seq h₁ h₂ => .seq (erasesAux_of_sameSkeleton h₁) (erasesAux_of_sameSkeleton h₂)
  | .ite h₁ h₂ =>
    .ite (fun _ _ => by simp) (erasesAux_of_sameSkeleton h₁) (erasesAux_of_sameSkeleton h₂)
  | .whileLoop hb => .whileLoop (fun _ _ => by simp) (erasesAux_of_sameSkeleton hb)
  | .await => .await (fun _ _ => by simp) (erasesAuxSeq_nil_refl _)
  | .cobegin hts => .cobegin (erasesAuxList_of_sameSkeletonList hts)

/-- `SameSkeletonList ts ts'` embeds into `ErasesAuxList [] ts ts'`. -/
theorem erasesAuxList_of_sameSkeletonList {ts ts' : List (AnnCmd × Assn)} :
    SameSkeletonList ts ts' → ErasesAuxList [] ts ts'
  | .nil => .nil
  | .cons hhd htl =>
    .cons (erasesAux_of_sameSkeleton hhd) (erasesAuxList_of_sameSkeletonList htl)
end

/-- Constructive erasure of auxiliary variables `A` from a sequential command (absorbing `skip`). -/
def eraseAuxSeq (A : List Var) : SeqCmd → SeqCmd
  | .skip => .skip
  | .assign x e => if x ∈ A then .skip else .assign x e
  | .seq s₁ s₂ =>
      match eraseAuxSeq A s₁, eraseAuxSeq A s₂ with
      | .skip, s₂' => s₂'
      | s₁', .skip => s₁'
      | s₁', s₂' => .seq s₁' s₂'
  | .ite b s₁ s₂ => .ite b (eraseAuxSeq A s₁) (eraseAuxSeq A s₂)
  | .whileLoop b body => .whileLoop b (eraseAuxSeq A body)

mutual
/-- Constructive erasure of auxiliary variables `A` from an annotated parallel command. -/
def eraseAux (A : List Var) : AnnCmd → AnnCmd
  | .skip => .skip
  | .assign P x e => if x ∈ A then .skip else .assign P x e
  | .seq c₁ c₂ =>
      match eraseAux A c₁, eraseAux A c₂ with
      | .skip, c₂' => c₂'
      | c₁', .skip => c₁'
      | c₁', c₂' => .seq c₁' c₂'
  | .ite P b c₁ c₂ => .ite P b (eraseAux A c₁) (eraseAux A c₂)
  | .whileLoop inv b body => .whileLoop inv b (eraseAux A body)
  | .await P b body => .await P b (eraseAuxSeq A body)
  | .cobegin ts => .cobegin (eraseAuxList A ts)

/-- Constructive erasure of auxiliary variables `A` across a list of parallel threads. -/
def eraseAuxList (A : List Var) : List (AnnCmd × Assn) → List (AnnCmd × Assn)
  | [] => []
  | (c, Q) :: rest => (eraseAux A c, Q) :: eraseAuxList A rest
end

private theorem erasesAux_skip_left {A : List Var} {c' : AnnCmd}
    (h : ErasesAux A .skip c') : c' = .skip := by
  cases h
  rfl

private theorem erasesAuxList_all_skip_left {A : List Var} :
    ∀ {ts ts' : List (AnnCmd × Assn)},
      ErasesAuxList A ts ts' →
      (∀ t ∈ ts, t.1 = .skip) →
      ∀ t' ∈ ts', t'.1 = .skip
  | [], [], .nil, _, _, ht' => by cases ht'
  | (c, Q) :: _, (_, _) :: _, .cons hhd htl, hall, t', ht' => by
    have hc : c = .skip := hall (c, Q) (List.mem_cons_self ..)
    subst hc
    have hc' : _ = AnnCmd.skip := erasesAux_skip_left hhd
    rcases List.mem_cons.mp ht' with rfl | hmem
    · exact hc'
    · exact erasesAuxList_all_skip_left htl (fun u hu => hall u (List.mem_cons_of_mem _ hu)) t' hmem

/-- Any annotated command erasing to `.skip` terminates to `.skip` while modifying only `A`. -/
theorem erasesAux_drain {A : List Var} :
    ∀ {c : AnnCmd}, ErasesAux A c .skip →
      ∀ σ : State, ∃ σ' : State, PStepStar (c, σ) (.skip, σ') ∧ AgreeOff A σ' σ
  | .skip, .skip, σ => ⟨σ, .refl _, agreeOff_refl A σ⟩
  | .assign _ x e, .assignAux hx, σ =>
      ⟨updateState σ x (e.eval σ), pStepStar_single .assign,
        agreeOff_update_left hx _ (agreeOff_refl A σ)⟩
  | .seq _ _, .seqSkipLeft h₁ h₂, σ => by
      obtain ⟨σ₁, hr₁, hag₁⟩ := erasesAux_drain h₁ σ
      obtain ⟨σ₂, hr₂, hag₂⟩ := erasesAux_drain h₂ σ₁
      exact ⟨σ₂, pStepStar_seq_comp hr₁ hr₂, agreeOff_trans hag₂ hag₁⟩
  | .seq _ _, .seqSkipRight h₁ h₂, σ => by
      obtain ⟨σ₁, hr₁, hag₁⟩ := erasesAux_drain h₁ σ
      obtain ⟨σ₂, hr₂, hag₂⟩ := erasesAux_drain h₂ σ₁
      exact ⟨σ₂, pStepStar_seq_comp hr₁ hr₂, agreeOff_trans hag₂ hag₁⟩

private theorem pStepStar_cobegin_cons_skip {Q : Assn} {ts₁ ts₂ : List (AnnCmd × Assn)}
    {s₁ s₂ : State} (hrun : PStepStar (.cobegin ts₁, s₁) (.cobegin ts₂, s₂)) :
    PStepStar (.cobegin ((.skip, Q) :: ts₁), s₁) (.cobegin ((.skip, Q) :: ts₂), s₂) := by
  generalize ha : (AnnCmd.cobegin ts₁, s₁) = cfg₁ at hrun
  generalize hb : (AnnCmd.cobegin ts₂, s₂) = cfg₂ at hrun
  induction hrun generalizing ts₁ s₁ with
  | refl _ =>
    rw [← ha] at hb
    cases hb
    exact .refl _
  | @step _ cfg_mid _ hst hrest ih =>
    subst ha
    cases hst with
    | @cobeginStep _ idx ci ci' Qi _ _ hget hci =>
      have hget' : ((AnnCmd.skip, Q) :: ts₁)[idx + 1]? = some (ci, Qi) := hget
      exact .step (.cobeginStep hget' hci) (ih rfl hb)
    | cobeginJoin _ =>
      subst hb
      obtain ⟨hsk_eq, _⟩ := pStepStar_skip_iff.mp hrest
      cases hsk_eq

private theorem erasesAuxList_drain {A : List Var} :
    ∀ {ts ts' : List (AnnCmd × Assn)},
      ErasesAuxList A ts ts' →
      (∀ t' ∈ ts', t'.1 = .skip) →
      ∀ σ : State,
        ∃ (ts_end : List (AnnCmd × Assn)) (σ' : State),
          PStepStar (.cobegin ts, σ) (.cobegin ts_end, σ') ∧
          (∀ t ∈ ts_end, t.1 = .skip) ∧
          AgreeOff A σ' σ
  | [], [], .nil, _, σ =>
      ⟨[], σ, .refl _, (fun _ ht => by cases ht), agreeOff_refl A σ⟩
  | (c, Q) :: rest, (c', Q') :: rest', .cons hhd htl, hall, σ => by
      have hc' : c' = .skip := hall (c', Q') (List.mem_cons_self ..)
      subst hc'
      obtain ⟨σ₁, hrun_c, hag₁⟩ := erasesAux_drain hhd σ
      have hhead :
          PStepStar (.cobegin ((c, Q) :: rest), σ) (.cobegin ((.skip, Q) :: rest), σ₁) :=
        pStepStar_cobegin_thread (i := 0) rfl hrun_c
      obtain ⟨rest_end, σ₂, hrun_rest, hall_rest, hag₂⟩ :=
        erasesAuxList_drain htl (fun u hu => hall u (List.mem_cons_of_mem _ hu)) σ₁
      refine ⟨(.skip, Q) :: rest_end, σ₂,
        pStepStar_trans hhead (pStepStar_cobegin_cons_skip hrun_rest), ?_,
        agreeOff_trans hag₂ hag₁⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · rfl
      · exact hall_rest t ht'

mutual
/-- Single-step forward simulation (lifting) for `ErasesAux A c c'`. -/
theorem pStep_erasesAux_lift {A : List Var} :
    ∀ {c c' d' : AnnCmd} {σ σ' τ' : State},
      ErasesAux A c c' →
      AgreeOff A σ σ' →
      PStep (c', σ') (d', τ') →
      ∃ (d : AnnCmd) (τ : State),
        PStepStar (c, σ) (d, τ) ∧ ErasesAux A d d' ∧ AgreeOff A τ τ'
  | .skip, .skip, _, _, _, _, .skip, _, hstep => by cases hstep
  | .assign _ _ _, .skip, _, _, _, _, .assignAux _, _, hstep => by cases hstep
  | .assign _ x e, .assign _ _ _, _, σ, σ', _, .assignProg _ he, hag, hstep => by
      cases hstep
      have heval : e.eval σ = e.eval σ' := e.eval_congr_agreeOff he hag
      refine ⟨.skip, updateState σ x (e.eval σ), pStepStar_single .assign, .skip, ?_⟩
      rw [heval]
      exact agreeOff_update_both x _ hag
  | .seq c₁ c₂, .seq c₁' c₂', _, σ, σ', τ', .seq h₁ h₂, hag, hstep => by
      cases hstep with
      | seqStep hst₁ =>
        obtain ⟨d₁, τ, hrun₁, hd₁, hag'⟩ := pStep_erasesAux_lift h₁ hag hst₁
        exact ⟨.seq d₁ c₂, τ, pStepStar_seq_left hrun₁, .seq hd₁ h₂, hag'⟩
      | seqSkip =>
        obtain ⟨σ₁, hrun₁, hag₁⟩ := erasesAux_drain h₁ σ
        exact ⟨c₂, σ₁, pStepStar_seq_comp hrun₁ (.refl _), h₂, agreeOff_trans hag₁ hag⟩
  | .seq c₁ c₂, _, _, σ, σ', τ', .seqSkipLeft h₁ h₂, hag, hstep => by
      obtain ⟨σ₁, hrun₁, hag₁⟩ := erasesAux_drain h₁ σ
      obtain ⟨d, τ, hrun₂, hd, hag₂⟩ :=
        pStep_erasesAux_lift h₂ (agreeOff_trans hag₁ hag) hstep
      exact ⟨d, τ, pStepStar_seq_comp hrun₁ hrun₂, hd, hag₂⟩
  | .seq c₁ c₂, _, _, σ, σ', τ', .seqSkipRight h₁ h₂, hag, hstep => by
      obtain ⟨d₁, τ, hrun₁, hd₁, hag'⟩ := pStep_erasesAux_lift h₁ hag hstep
      exact ⟨.seq d₁ c₂, τ, pStepStar_seq_left hrun₁, .seqSkipRight hd₁ h₂, hag'⟩
  | .ite _ b c₁ c₂, .ite _ _ _ _, _, σ, σ', _, .ite hb h₁ h₂, hag, hstep => by
      cases hstep with
      | iteTrue hbt =>
        have hbt' : b.eval σ = true := (b.eval_congr_agreeOff hb hag).trans hbt
        exact ⟨c₁, σ, pStepStar_single (.iteTrue hbt'), h₁, hag⟩
      | iteFalse hbf =>
        have hbf' : b.eval σ = false := (b.eval_congr_agreeOff hb hag).trans hbf
        exact ⟨c₂, σ, pStepStar_single (.iteFalse hbf'), h₂, hag⟩
  | .whileLoop inv b body, .whileLoop _ _ _, _, σ, σ', _, .whileLoop hb hbody, hag, hstep => by
      cases hstep with
      | whileTrue hbt =>
        have hbt' : b.eval σ = true := (b.eval_congr_agreeOff hb hag).trans hbt
        exact ⟨.seq body (.whileLoop inv b body), σ, pStepStar_single (.whileTrue hbt'),
          .seq hbody (.whileLoop hb hbody), hag⟩
      | whileFalse hbf =>
        have hbf' : b.eval σ = false := (b.eval_congr_agreeOff hb hag).trans hbf
        exact ⟨.skip, σ, pStepStar_single (.whileFalse hbf'), .skip, hag⟩
  | .await _ b body, .await _ _ _, _, σ, σ', _, .await hb hbody, hag, hstep => by
      cases hstep with
      | awaitStep hbt hev =>
        have hbt' : b.eval σ = true := (b.eval_congr_agreeOff hb hag).trans hbt
        obtain ⟨τ, hev', hag'⟩ := seqEval_erasesAuxSeq_lift hbody hag hev
        exact ⟨.skip, τ, pStepStar_single (.awaitStep hbt' hev'), .skip, hag'⟩
  | .cobegin ts, .cobegin ts', _, σ, σ', τ', .cobegin hts, hag, hstep => by
      cases hstep with
      | @cobeginStep _ i ci' di' Qi' _ _ hget hst =>
        obtain ⟨ts_next, τ, hrun, hts_next, hag'⟩ :=
          pStep_erasesAuxList_lift hts hag hget hst
        exact ⟨.cobegin ts_next, τ, hrun, .cobegin hts_next, hag'⟩
      | cobeginJoin hall_skip =>
        obtain ⟨ts_end, τ, hrun, hall_end, hag'⟩ := erasesAuxList_drain hts hall_skip σ
        exact ⟨.skip, τ, pStepStar_trans hrun (pStepStar_single (.cobeginJoin hall_end)),
          .skip, agreeOff_trans hag' hag⟩

/-- Thread-level single-step lifting helper for `ErasesAuxList A ts ts'`. -/
theorem pStep_erasesAuxList_lift {A : List Var} :
    ∀ {ts ts' : List (AnnCmd × Assn)} {i : Nat} {ci' di' : AnnCmd} {Qi' : Assn}
      {σ σ' τ' : State},
      ErasesAuxList A ts ts' →
      AgreeOff A σ σ' →
      ts'[i]? = some (ci', Qi') →
      PStep (ci', σ') (di', τ') →
      ∃ (ts_next : List (AnnCmd × Assn)) (τ : State),
        PStepStar (.cobegin ts, σ) (.cobegin ts_next, τ) ∧
        ErasesAuxList A ts_next (ts'.set i (di', Qi')) ∧
        AgreeOff A τ τ'
  | [], [], _, _, _, _, _, _, _, .nil, _, hget, _ => by simp at hget
  | (c, Q) :: rest, (c', Q') :: rest', 0, _, di', Qi', σ, σ', τ',
      .cons hhd htl, hag, hget, hst => by
      simp at hget
      obtain ⟨rfl, rfl⟩ := hget
      obtain ⟨d, τ, hrun, hd, hag'⟩ := pStep_erasesAux_lift hhd hag hst
      exact ⟨(d, Q) :: rest, τ, pStepStar_cobegin_thread (i := 0) rfl hrun,
        .cons hd htl, hag'⟩
  | (c, Q) :: rest, (c', Q') :: rest', i + 1, ci', di', Qi', σ, σ', τ',
      .cons hhd htl, hag, hget, hst => by
      simp at hget
      obtain ⟨rest_next, τ, hrun_rest, hrest_rel, hag'⟩ :=
        pStep_erasesAuxList_lift htl hag hget hst
      -- Lift the run of `cobegin rest` into the tail of `(c, Q) :: rest`.
      have hlift :
          ∀ {us₁ us₂ : List (AnnCmd × Assn)} {s₁ s₂ : State},
            PStepStar (.cobegin us₁, s₁) (.cobegin us₂, s₂) →
            PStepStar (.cobegin ((c, Q) :: us₁), s₁) (.cobegin ((c, Q) :: us₂), s₂) := by
        intro us₁ us₂ s₁ s₂ hr
        generalize ha : (AnnCmd.cobegin us₁, s₁) = ca at hr
        generalize hb : (AnnCmd.cobegin us₂, s₂) = cb at hr
        induction hr generalizing us₁ s₁ with
        | refl _ => rw [← ha] at hb; cases hb; exact .refl _
        | @step _ cmid _ hs hrem ih =>
          subst ha
          cases hs with
          | @cobeginStep _ idx ui ui' UQ _ _ hg hu =>
            have hg' : ((c, Q) :: us₁)[idx + 1]? = some (ui, UQ) := hg
            exact .step (.cobeginStep hg' hu) (ih rfl hb)
          | cobeginJoin _ =>
            subst hb
            obtain ⟨heq, _⟩ := pStepStar_skip_iff.mp hrem
            cases heq
      exact ⟨(c, Q) :: rest_next, τ, hlift hrun_rest, .cons hhd hrest_rel, hag'⟩
end

/-- Multi-step forward simulation (lifting) for `ErasesAux A c c'`: every terminating execution
of `c'` lifts to a terminating execution of `c` agreeing on all non-auxiliary variables. -/
theorem pStepStar_erasesAux_lift {A : List Var} {c c' : AnnCmd}
    (h : ErasesAux A c c') {σ σ' τ' : State}
    (hag : AgreeOff A σ σ')
    (hrun : PStepStar (c', σ') (.skip, τ')) :
    ∃ τ : State, PStepStar (c, σ) (.skip, τ) ∧ AgreeOff A τ τ' := by
  generalize hcfg₁ : (c', σ') = cfg₁ at hrun
  generalize hcfg₂ : (AnnCmd.skip, τ') = cfg₂ at hrun
  induction hrun generalizing c c' σ σ' with
  | refl _ =>
    rw [← hcfg₁] at hcfg₂
    cases hcfg₂
    obtain ⟨τ, hdrain, hag'⟩ := erasesAux_drain h σ
    exact ⟨τ, hdrain, agreeOff_trans hag' hag⟩
  | @step _ cfg_mid _ hstep _ ih =>
    subst hcfg₁
    rcases cfg_mid with ⟨c_mid, σ_mid⟩
    obtain ⟨d, τ₁, hrun₁, hd, hag₁⟩ := pStep_erasesAux_lift h hag hstep
    obtain ⟨τ, hrun₂, hag₂⟩ := ih hd hag₁ rfl hcfg₂
    exact ⟨τ, pStepStar_trans hrun₁ hrun₂, hag₂⟩

mutual
/-- Single-step reverse simulation (projection) for `ErasesAux A c c'`. -/
theorem pStep_erasesAux_project {A : List Var} :
    ∀ {c c' d : AnnCmd} {σ σ' τ : State},
      ErasesAux A c c' →
      AgreeOff A σ σ' →
      PStep (c, σ) (d, τ) →
      ∃ (d' : AnnCmd) (τ' : State),
        PStepStar (c', σ') (d', τ') ∧ ErasesAux A d d' ∧ AgreeOff A τ τ'
  | .skip, .skip, _, _, _, _, .skip, _, hstep => by cases hstep
  | .assign _ x e, .skip, _, σ, σ', _, .assignAux hx, hag, hstep => by
      cases hstep
      exact ⟨.skip, σ', .refl _, .skip, agreeOff_update_left hx _ hag⟩
  | .assign _ x e, .assign _ _ _, _, σ, σ', _, .assignProg _ he, hag, hstep => by
      cases hstep
      have heval : e.eval σ = e.eval σ' := e.eval_congr_agreeOff he hag
      refine ⟨.skip, updateState σ' x (e.eval σ'), pStepStar_single .assign, .skip, ?_⟩
      rw [heval]
      exact agreeOff_update_both x _ hag
  | .seq c₁ c₂, .seq c₁' c₂', _, σ, σ', τ, .seq h₁ h₂, hag, hstep => by
      cases hstep with
      | seqStep hst₁ =>
        obtain ⟨d₁', τ', hrun₁', hd₁, hag'⟩ := pStep_erasesAux_project h₁ hag hst₁
        exact ⟨.seq d₁' c₂', τ', pStepStar_seq_left hrun₁', .seq hd₁ h₂, hag'⟩
      | seqSkip =>
        have hc₁' : c₁' = .skip := erasesAux_skip_left h₁
        subst hc₁'
        exact ⟨c₂', σ', pStepStar_single .seqSkip, h₂, hag⟩
  | .seq c₁ c₂, c₂', _, σ, σ', _, .seqSkipLeft h₁ h₂, hag, hstep => by
      cases hstep with
      | seqStep hst₁ =>
        obtain ⟨d₁', τ', hrun₁', hd₁, hag'⟩ := pStep_erasesAux_project h₁ hag hst₁
        obtain ⟨rfl, hτ⟩ := pStepStar_skip_iff.mp hrun₁'
        subst hτ
        exact ⟨c₂', τ', .refl _, .seqSkipLeft hd₁ h₂, hag'⟩
      | seqSkip =>
        exact ⟨c₂', σ', .refl _, h₂, hag⟩
  | .seq c₁ c₂, c₁', _, σ, σ', _, .seqSkipRight h₁ h₂, hag, hstep => by
      cases hstep with
      | seqStep hst₁ =>
        obtain ⟨d₁', τ', hrun₁', hd₁, hag'⟩ := pStep_erasesAux_project h₁ hag hst₁
        exact ⟨d₁', τ', hrun₁', .seqSkipRight hd₁ h₂, hag'⟩
      | seqSkip =>
        have hc₁' : c₁' = .skip := erasesAux_skip_left h₁
        subst hc₁'
        exact ⟨.skip, σ', .refl _, h₂, hag⟩
  | .ite _ b c₁ c₂, .ite _ _ c₁' c₂', _, σ, σ', _, .ite hb h₁ h₂, hag, hstep => by
      cases hstep with
      | iteTrue hbt =>
        have hbt' : b.eval σ' = true := (b.eval_congr_agreeOff hb hag).symm.trans hbt
        exact ⟨c₁', σ', pStepStar_single (.iteTrue hbt'), h₁, hag⟩
      | iteFalse hbf =>
        have hbf' : b.eval σ' = false := (b.eval_congr_agreeOff hb hag).symm.trans hbf
        exact ⟨c₂', σ', pStepStar_single (.iteFalse hbf'), h₂, hag⟩
  | .whileLoop _ b body, .whileLoop inv' _ body', _, σ, σ', _, .whileLoop hb hbody, hag, hstep => by
      cases hstep with
      | whileTrue hbt =>
        have hbt' : b.eval σ' = true := (b.eval_congr_agreeOff hb hag).symm.trans hbt
        exact ⟨.seq body' (.whileLoop inv' b body'), σ', pStepStar_single (.whileTrue hbt'),
          .seq hbody (.whileLoop hb hbody), hag⟩
      | whileFalse hbf =>
        have hbf' : b.eval σ' = false := (b.eval_congr_agreeOff hb hag).symm.trans hbf
        exact ⟨.skip, σ', pStepStar_single (.whileFalse hbf'), .skip, hag⟩
  | .await _ b body, .await _ _ body', _, σ, σ', _, .await hb hbody, hag, hstep => by
      cases hstep with
      | awaitStep hbt hev =>
        have hbt' : b.eval σ' = true := (b.eval_congr_agreeOff hb hag).symm.trans hbt
        obtain ⟨τ', hev', hag'⟩ := seqEval_erasesAuxSeq_project hbody hag hev
        exact ⟨.skip, τ', pStepStar_single (.awaitStep hbt' hev'), .skip, hag'⟩
  | .cobegin ts, .cobegin ts', _, σ, σ', τ, .cobegin hts, hag, hstep => by
      cases hstep with
      | @cobeginStep _ i ci di Qi _ _ hget hst =>
        obtain ⟨ts'_next, τ', hrun', hts_next, hag'⟩ :=
          pStep_erasesAuxList_project hts hag hget hst
        exact ⟨.cobegin ts'_next, τ', hrun', .cobegin hts_next, hag'⟩
      | cobeginJoin hall_skip =>
        exact ⟨.skip, σ', pStepStar_single (.cobeginJoin (erasesAuxList_all_skip_left hts hall_skip)),
          .skip, hag⟩

/-- Thread-level single-step projection helper for `ErasesAuxList A ts ts'`. -/
theorem pStep_erasesAuxList_project {A : List Var} :
    ∀ {ts ts' : List (AnnCmd × Assn)} {i : Nat} {ci di : AnnCmd} {Qi : Assn}
      {σ σ' τ : State},
      ErasesAuxList A ts ts' →
      AgreeOff A σ σ' →
      ts[i]? = some (ci, Qi) →
      PStep (ci, σ) (di, τ) →
      ∃ (ts'_next : List (AnnCmd × Assn)) (τ' : State),
        PStepStar (.cobegin ts', σ') (.cobegin ts'_next, τ') ∧
        ErasesAuxList A (ts.set i (di, Qi)) ts'_next ∧
        AgreeOff A τ τ'
  | [], [], _, _, _, _, _, _, _, .nil, _, hget, _ => by simp at hget
  | (c, Q) :: rest, (c', Q') :: rest', 0, _, di, Qi, σ, σ', τ,
      .cons hhd htl, hag, hget, hst => by
      simp at hget
      obtain ⟨rfl, rfl⟩ := hget
      obtain ⟨d', τ', hrun', hd, hag'⟩ := pStep_erasesAux_project hhd hag hst
      exact ⟨(d', Q') :: rest', τ', pStepStar_cobegin_thread (i := 0) rfl hrun',
        .cons hd htl, hag'⟩
  | (c, Q) :: rest, (c', Q') :: rest', i + 1, ci, di, Qi, σ, σ', τ,
      .cons hhd htl, hag, hget, hst => by
      simp at hget
      obtain ⟨rest'_next, τ', hrun_rest', hrest_rel, hag'⟩ :=
        pStep_erasesAuxList_project htl hag hget hst
      have hlift :
          ∀ {us₁ us₂ : List (AnnCmd × Assn)} {s₁ s₂ : State},
            PStepStar (.cobegin us₁, s₁) (.cobegin us₂, s₂) →
            PStepStar (.cobegin ((c', Q') :: us₁), s₁) (.cobegin ((c', Q') :: us₂), s₂) := by
        intro us₁ us₂ s₁ s₂ hr
        generalize ha : (AnnCmd.cobegin us₁, s₁) = ca at hr
        generalize hb : (AnnCmd.cobegin us₂, s₂) = cb at hr
        induction hr generalizing us₁ s₁ with
        | refl _ => rw [← ha] at hb; cases hb; exact .refl _
        | @step _ cmid _ hs hrem ih =>
          subst ha
          cases hs with
          | @cobeginStep _ idx ui ui' UQ _ _ hg hu =>
            have hg' : ((c', Q') :: us₁)[idx + 1]? = some (ui, UQ) := hg
            exact .step (.cobeginStep hg' hu) (ih rfl hb)
          | cobeginJoin _ =>
            subst hb
            obtain ⟨heq, _⟩ := pStepStar_skip_iff.mp hrem
            cases heq
      exact ⟨(c', Q') :: rest'_next, τ', hlift hrun_rest', .cons hhd hrest_rel, hag'⟩
end

/-- Multi-step reverse simulation (projection) for `ErasesAux A c c'`: every terminating execution
of `c` projects to a terminating execution of `c'` agreeing on all non-auxiliary variables. -/
theorem pStepStar_erasesAux_project {A : List Var} {c c' : AnnCmd}
    (h : ErasesAux A c c') {σ σ' τ : State}
    (hag : AgreeOff A σ σ')
    (hrun : PStepStar (c, σ) (.skip, τ)) :
    ∃ τ' : State, PStepStar (c', σ') (.skip, τ') ∧ AgreeOff A τ τ' := by
  generalize hcfg₁ : (c, σ) = cfg₁ at hrun
  generalize hcfg₂ : (AnnCmd.skip, τ) = cfg₂ at hrun
  induction hrun generalizing c c' σ σ' with
  | refl _ =>
    rw [← hcfg₁] at hcfg₂
    cases hcfg₂
    have hc' : c' = .skip := erasesAux_skip_left h
    subst hc'
    exact ⟨σ', .refl _, hag⟩
  | @step _ cfg_mid _ hstep _ ih =>
    subst hcfg₁
    rcases cfg_mid with ⟨c_mid, σ_mid⟩
    obtain ⟨d', τ₁', hrun₁', hd, hag₁⟩ := pStep_erasesAux_project h hag hstep
    obtain ⟨τ', hrun₂', hag₂⟩ := ih hd hag₁ rfl hcfg₂
    exact ⟨τ', pStepStar_trans hrun₁' hrun₂', hag₂⟩

/-- Auxiliary-variable erasure preserves semantic partial correctness in both directions whenever
`P` and `Q` are independent of `A`. -/
theorem partialCorrect_erasesAux_iff {P Q : Assn} {A : List Var} {c c' : AnnCmd}
    (h : ErasesAux A c c')
    (_hP : AssnIndepSet P A)
    (hQ : AssnIndepSet Q A) :
    PartialCorrect P c Q ↔ PartialCorrect P c' Q := by
  constructor
  · intro hpc σ σ_e' hPσ hrun
    obtain ⟨σ', hrun_full, hag'⟩ := pStepStar_erasesAux_lift h (agreeOff_refl A σ) hrun
    exact (hQ σ' σ_e' hag').mp (hpc σ σ' hPσ hrun_full)
  · intro hpc' σ σ' hPσ hrun
    obtain ⟨σ_e', hrun_e, hag'⟩ := pStepStar_erasesAux_project h (agreeOff_refl A σ) hrun
    exact (hQ σ' σ_e' hag').mpr (hpc' σ σ_e' hPσ hrun_e)

/-! ## Section 4: Owicki–Gries Proof System (`OGProof`) & Unconditional Soundness -/

/-- The Owicki–Gries axiomatic proof system for parallel `While` programs (Owicki & Gries 1976).

Includes standard Hoare rules for `skip`, `assign`, `seq`, `ite`, `whileLoop`, `await`,
`conseq`, the parallel **`cobegin`** rule (local `SeqOutline` per thread +
`PairwiseInterfereFree`), and the **Auxiliary Variable Elimination Rule (`auxVar`)**. -/
inductive OGProof : Assn → AnnCmd → Assn → Prop where
  | skip (P : Assn) : OGProof P .skip P
  | assign (pre Q : Assn) (x : Var) (e : AExpr) :
      aEntails pre (aSubst Q x e) →
      OGProof pre (.assign pre x e) Q
  | seq {P Q R : Assn} {c₁ c₂ : AnnCmd} :
      OGProof P c₁ Q → OGProof Q c₂ R → OGProof P (.seq c₁ c₂) R
  | ite {P Q : Assn} {b : BExpr} {c₁ c₂ : AnnCmd} :
      OGProof (aAnd P (aBExpr b)) c₁ Q →
      OGProof (aAnd P (aBNot b)) c₂ Q →
      OGProof P (.ite P b c₁ c₂) Q
  | whileLoop {inv : Assn} {b : BExpr} {body : AnnCmd} :
      OGProof (aAnd inv (aBExpr b)) body inv →
      OGProof inv (.whileLoop inv b body) (aAnd inv (aBNot b))
  | await {P Q : Assn} {b : BExpr} {body : SeqCmd} :
      SeqHoare (aAnd P (aBExpr b)) body Q →
      OGProof P (.await P b body) Q
  | cobegin {P Q : Assn} {ts : List (AnnCmd × Assn)} :
      aEntails P (entryPreList ts) →
      (∀ t ∈ ts, SeqOutline t.1 t.2) →
      PairwiseInterfereFree ts →
      aEntails (fun σ => ∀ t ∈ ts, t.2 σ) Q →
      OGProof P (.cobegin ts) Q
  | cobeginEmpty {P Q : Assn} :
      aEntails P Q →
      OGProof P (.cobegin []) Q
  | conseq {P P' Q Q' : Assn} {c : AnnCmd} :
      aEntails P P' → OGProof P' c Q' → aEntails Q' Q → OGProof P c Q
  | auxVar {P Q : Assn} {A : List Var} {c c' : AnnCmd} :
      ErasesAux A c c' →
      AssnIndepSet P A →
      AssnIndepSet Q A →
      OGProof P c Q →
      OGProof P c' Q

/-- Annotation-stripping rule derived directly from `OGProof.auxVar` with `A = []`. -/
theorem ogProof_of_sameSkeleton {P Q : Assn} {c c' : AnnCmd}
    (hsk : SameSkeleton c c') (h : OGProof P c Q) : OGProof P c' Q :=
  .auxVar (erasesAux_of_sameSkeleton hsk) (assnIndepSet_nil P) (assnIndepSet_nil Q) h

private theorem whileLoop_sound_stepCount {inv : Assn} {b : BExpr} {body : AnnCmd}
    (hbody : PartialCorrect (aAnd inv (aBExpr b)) body inv) :
    ∀ (n : Nat) {σ σ' : State},
      inv σ → PStepN n (.whileLoop inv b body, σ) (.skip, σ') → aAnd inv (aBNot b) σ' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro σ σ' hinv hrun
    cases hrun with
    | @step m _ cfg_mid _ hstep hrest =>
      cases hstep with
      | whileFalse hbf =>
        obtain ⟨_, rfl⟩ := pStepStar_skip_iff.mp (pStepN_to_star hrest)
        exact ⟨hinv, hbf⟩
      | whileTrue hbt =>
        obtain ⟨n₁, n₂, σ₁, hlt, hr₁, hr₂⟩ := pStepN_seq_elim hrest
        have hinv₁ : inv σ₁ := hbody σ σ₁ ⟨hinv, hbt⟩ (pStepN_to_star hr₁)
        exact ih n₂ (by omega) hinv₁ hr₂

/-- **Flagship Theorem 1 — Unconditional Soundness of the Owicki–Gries Method (Owicki & Gries 1976):**
Every triple `OGProof P c Q` derivable using local outlines, pairwise interference-freedom,
atomic `await` blocks, and auxiliary-variable elimination is semantically partially correct over
ALL possible interleavings of `cobegin ... coend`. -/
theorem og76_soundness {P Q : Assn} {c : AnnCmd} (h : OGProof P c Q) :
    PartialCorrect P c Q := by
  induction h with
  | skip _ =>
    intro σ σ' hP hrun
    obtain ⟨_, rfl⟩ := pStepStar_skip_iff.mp hrun
    exact hP
  | assign _ _ _ _ hent =>
    intro σ σ' hP hrun
    cases hrun with
    | step hstep hrest =>
      cases hstep with
      | assign =>
        obtain ⟨_, rfl⟩ := pStepStar_skip_iff.mp hrest
        exact hent σ hP
  | seq _ _ ih₁ ih₂ =>
    intro σ σ' hP hrun
    obtain ⟨σ₁, hrun₁, hrun₂⟩ := pStepStar_seq_elim hrun
    exact ih₂ σ₁ σ' (ih₁ σ σ₁ hP hrun₁) hrun₂
  | ite _ _ ih₁ ih₂ =>
    intro σ σ' hP hrun
    cases hrun with
    | step hstep hrest =>
      cases hstep with
      | iteTrue hb => exact ih₁ σ σ' ⟨hP, hb⟩ hrest
      | iteFalse hb => exact ih₂ σ σ' ⟨hP, hb⟩ hrest
  | whileLoop _ ih =>
    intro σ σ' hP hrun
    obtain ⟨n, hn⟩ := pStepStar_to_n hrun
    exact whileLoop_sound_stepCount ih n hP hn
  | await hhoare =>
    intro σ σ' hP hrun
    rcases og76_await_atomicity hrun with ⟨habs, _⟩ | ⟨_, hb, heval⟩
    · cases habs
    · exact seqHoare_sound hhoare ⟨hP, hb⟩ heval
  | @cobegin _ Q_cb ts hent_pre hall_out hpif hent_post =>
    intro σ σ' hP hrun
    have hout : SeqOutline (.cobegin ts) Q_cb := .cobegin hall_out hpif hent_post
    exact seqOutline_sound hout σ σ' (hent_pre σ hP) hrun
  | cobeginEmpty hent =>
    intro σ σ' hP hrun
    cases hrun with
    | step hstep hrest =>
      cases hstep with
      | cobeginStep hget _ => simp at hget
      | cobeginJoin _ =>
        obtain ⟨_, rfl⟩ := pStepStar_skip_iff.mp hrest
        exact hent _ hP
  | conseq hP' _ hQ' ih =>
    intro σ σ' hP hrun
    exact hQ' σ' (ih σ σ' (hP' σ hP) hrun)
  | auxVar her hP hQ _ ih =>
    exact (partialCorrect_erasesAux_iff her hP hQ).mp ih

/-- Convenience theorem constructing a two-thread `OGProof.cobegin` derivation. -/
theorem ogProof_of_cobegin_pair {P Q Q₁ Q₂ : Assn} {c₁ c₂ : AnnCmd}
    (hpre : aEntails P (aAnd (entryPre c₁ Q₁) (entryPre c₂ Q₂)))
    (hout₁ : SeqOutline c₁ Q₁)
    (hout₂ : SeqOutline c₂ Q₂)
    (hif₁₂ : InterfereFree (c₁, Q₁) (c₂, Q₂))
    (hif₂₁ : InterfereFree (c₂, Q₂) (c₁, Q₁))
    (hpost : aEntails (aAnd Q₁ Q₂) Q) :
    OGProof P (.cobegin [(c₁, Q₁), (c₂, Q₂)]) Q := by
  refine .cobegin ?_ ?_ (pairwiseInterfereFree_pair hif₁₂ hif₂₁) ?_
  · intro σ hP
    rw [entryPreList_iff]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact (hpre σ hP).1
    · rcases List.mem_cons.mp ht' with rfl | hnil
      · exact (hpre σ hP).2
      · cases hnil
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hout₁
    · rcases List.mem_cons.mp ht' with rfl | hnil
      · exact hout₂
      · cases hnil
  · intro σ hposts
    exact hpost σ ⟨hposts (c₁, Q₁) (by simp), hposts (c₂, Q₂) (by simp)⟩

/-- Embedding any valid `SeqOutline c Q` directly into `OGProof (entryPre c Q) c Q`. -/
theorem ogProof_of_seqOutline {c : AnnCmd} {Q : Assn} (hout : SeqOutline c Q) :
    OGProof (entryPre c Q) c Q := by
  induction hout with
  | skip Q => exact .skip Q
  | assign hent => exact .assign _ _ _ _ hent
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | ite h₁ h₂ _ _ ih₁ ih₂ =>
    exact .ite (.conseq h₁ ih₁ (fun _ h => h)) (.conseq h₂ ih₂ (fun _ h => h))
  | whileLoop hbody hexit _ ih =>
    exact .conseq (fun _ h => h) (.whileLoop (.conseq hbody ih (fun _ h => h))) hexit
  | await hhoare => exact .await hhoare
  | cobegin hall hpif hent => exact .cobegin (fun _ h => h) hall hpif hent

end PNP.OG76InterferenceFreedomCore
