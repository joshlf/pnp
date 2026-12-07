/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.OG76ParallelWhileSemanticsCore
import PNP.OG76InterferenceFreedomCore

/-!
# Parallel Increment, Auxiliary-Variable Necessity, Sharpness, & Relative Completeness (Owicki & Gries 1976)

This module proves Flagship Theorems 2 and 3 of the Owicki–Gries axiomatic proof technique for
parallel programs (Susan Owicki and David Gries, *An axiomatic proof technique for parallel
programs I*, *Acta Informatica* **6**(4):319–340, 1976, `doi:10.1007/bf00268134`):

1. **Flagship Theorem 2 — Owicki–Gries Classic Parallel Increment (`Section 1`):**
   - Full verified Owicki–Gries proof outline with auxiliary ghost variables `(y, z)`:
     `{x = 0} (y := 0; z := 0; (⟨x := x + 1; y := 1⟩ ‖ ⟨x := x + 1; z := 1⟩)) {x = 2}`,
     together with the auxiliary-initialized `cobegin` triple
     `{x = 0 ∧ y = 0 ∧ z = 0} (⟨x := x + 1; y := 1⟩ ‖ ⟨x := x + 1; z := 1⟩) {x = 2}`.
   - **Auxiliary-Variable Erasure (`og76_parInc_erased_proof`):** applying `OGProof.auxVar` with
     `A = [y, z]` yields `{x = 0} (⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩) {x = 2}` and semantic partial
     correctness over ALL interleavings (`og76_parInc_erased_sound`).
2. **Flagship Theorem 3A — Non-Interference-Free Unsoundness Counterexample (`Section 2`):**
   - Defines `OGProofUnchecked`, identical to `OGProof` except omitting `PairwiseInterfereFree`
     from the `cobegin` rule.
   - Proves `og76_non_interfere_free_unsound`: `{x = 0} (x := 1 ‖ x := 2) {x = 1}` is derivable
     in `OGProofUnchecked`, yet refuted by a concrete interleaving reaching `x = 2 ≠ 1`!
3. **Flagship Theorem 3B — Incompleteness Without Auxiliary Variables (Owicki & Gries §4,
   `Section 3`):**
   - Proves `og76_parInc_impossible_without_auxVars`: for `{x = 0} (⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩)
     {x = 2}`, NO valid interference-free Owicki–Gries `cobegin` proof outline exists whose
     assertions depend solely on the program variable `x` (without auxiliary ghost variables).
   - Strengthens this to `og76_parInc_impossible_any_upper_bound`: using pairwise
     interference-freedom by induction on `k : Nat`, every valid interference-free outline for
     `⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩` starting from `x = 0` forces `P₁(k) ∧ P₂(k) ∧ Q₁(k+1) ∧ Q₂(k+1)`
     for ALL `k : Nat`, making even `{x = 0} (⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩) {x ≤ N}` unprovable
     for every `N : Nat` without auxiliary ghost variables!
   - Also packages `og76_auxVar_necessity_and_sufficiency_separation`, contrasting this
     impossibility with the verified auxiliary-variable derivation `og76_parInc_erased_proof`.
4. **Flagship Theorem 3C — Relative Completeness via Ghost Program-Counter Auxiliary Variables
   (`Section 4`):**
   - Proves sequential relative completeness (`og76_relative_completeness_seq`) via semantic
     weakest liberal preconditions (`annWlp`) for arbitrary sequential `AnnCmd` programs.
   - Formalizes Owicki–Gries §5 relative completeness for arbitrary `n`-thread atomic-action
     parallel programs `rawCobegin specs` (`og76_relative_completeness_atomic_cobegin`): given
     ANY semantically valid triple `PartialCorrect P (rawCobegin specs) Q` where `P, Q` are
     independent of fresh program-counter auxiliary variables `pcs`, constructs an explicit
     ghost-PC-augmented `cobegin` with reachable-history invariants (`GhostPCReach`) that
     locally validates every thread's `SeqOutline`, satisfies `PairwiseInterfereFree`, erases
     via `ErasesAux pcs`, and yields a complete `OGProof P (rawCobegin specs) Q` derivation!
5. **Kernel-Checked Executable Interleaving Witnesses (`Section 5`):**
   - Concrete `rfl` / `decide` witnesses via `execSchedule` & `execSchedule_sound`:
     1. Both interleavings of parallel increment (`thread 0 then thread 1` and `thread 1 then
        thread 0`) reach `x = 2`,
     2. The concrete race interleaving for `x := 1 ‖ x := 2` reaches `x = 2 ≠ 1` (refuting
        unchecked parallel reasoning),
     3. Two-thread producer/flag synchronization (`⟨data := 42; flag := 1⟩ ‖ ⟨await flag = 1 do
        out := data⟩`), verified both with `OGProof` and via a concrete `decide` interleaving
        trace reaching `out = 42`!

## Prior Art

The parallel increment benchmark with auxiliary variables `(y, z)`, the proof of incompleteness
without auxiliary variables, and relative completeness via auxiliary history/program-counter
variables originate in Owicki and Gries (1976, `doi:10.1007/bf00268134`, §§3–5) and Owicki's
1975 thesis, building on Hoare (1969) and inspiring Jones (1983) Rely-Guarantee. Notable prior
mechanizations include Nieto's Isabelle/HOL `HOL-Hoare_Parallel`, Preoteasa's formalizations,
and Coq/Lean Owicki–Gries developments.
-/

set_option autoImplicit false

namespace PNP.OG76AuxVarAndCompletenessTheorem

open PNP.OG76ParallelWhileSemanticsCore
open PNP.OG76InterferenceFreedomCore

/-! ## Section 1: Flagship Theorem 2 — Owicki–Gries Classic Parallel Increment -/

/-- Shared program variable `x` (`varX = 0`). -/
abbrev varX : Var := 0

/-- Auxiliary ghost variable `y` for thread 1 (`varY = 1`). -/
abbrev varY : Var := 1

/-- Auxiliary ghost variable `z` for thread 2 (`varZ = 2`). -/
abbrev varZ : Var := 2

/-- Arithmetic expression `x + 1`. -/
def exprXPlus1 : AExpr := .add (.var varX) (.const 1)

/-- Sequential atomic body `x := x + 1`. -/
def seqIncX : SeqCmd := .assign varX exprXPlus1

/-- Sequential atomic body `x := x + 1; y := 1` for thread 1. -/
def seqIncXY : SeqCmd := .seq seqIncX (.assign varY (.const 1))

/-- Sequential atomic body `x := x + 1; z := 1` for thread 2. -/
def seqIncXZ : SeqCmd := .seq seqIncX (.assign varZ (.const 1))

/-- Precondition assertion of thread 1: `y = 0 ∧ x = z`. -/
def parIncPre1 : Assn := fun σ => σ varY = 0 ∧ σ varX = σ varZ

/-- Postcondition assertion of thread 1: `y = 1 ∧ x = z + 1`. -/
def parIncPost1 : Assn := fun σ => σ varY = 1 ∧ σ varX = σ varZ + 1

/-- Precondition assertion of thread 2: `z = 0 ∧ x = y`. -/
def parIncPre2 : Assn := fun σ => σ varZ = 0 ∧ σ varX = σ varY

/-- Postcondition assertion of thread 2: `z = 1 ∧ x = y + 1`. -/
def parIncPost2 : Assn := fun σ => σ varZ = 1 ∧ σ varX = σ varY + 1

/-- Annotated thread 1 with auxiliary variable `y`: `⟨x := x + 1; y := 1⟩`. -/
def parIncThread1 : AnnCmd := .await parIncPre1 .btrue seqIncXY

/-- Annotated thread 2 with auxiliary variable `z`: `⟨x := x + 1; z := 1⟩`. -/
def parIncThread2 : AnnCmd := .await parIncPre2 .btrue seqIncXZ

/-- Auxiliary-augmented parallel increment command `⟨x := x + 1; y := 1⟩ ‖ ⟨x := x + 1; z := 1⟩`. -/
def parIncAuxCobegin : AnnCmd :=
  .cobegin [(parIncThread1, parIncPost1), (parIncThread2, parIncPost2)]

/-- Full auxiliary-augmented parallel increment with ghost initialization `y := 0; z := 0; cobegin`. -/
def parIncAuxProg : AnnCmd :=
  .seq (.assign (fun σ => σ varX = 0) varY (.const 0))
    (.seq (.assign (fun σ => σ varX = 0 ∧ σ varY = 0) varZ (.const 0))
      parIncAuxCobegin)

/-- Pure program-variable parallel increment `⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩` (auxiliary variables
`y, z` erased). -/
def parIncErasedCobegin : AnnCmd :=
  .cobegin [(.await aTrue .btrue seqIncX, aTrue), (.await aTrue .btrue seqIncX, aTrue)]

/-- Pure assertion `x = 0`. -/
def assnXEq0 : Assn := fun σ => σ varX = 0

/-- Pure assertion `x = 2`. -/
def assnXEq2 : Assn := fun σ => σ varX = 2

/-- Pure assertion `x = 0 ∧ y = 0 ∧ z = 0`. -/
def assnParIncInit : Assn := fun σ => σ varX = 0 ∧ σ varY = 0 ∧ σ varZ = 0

/-- Exact big-step characterization of `seqIncXY`. -/
theorem seqEval_seqIncXY_iff {σ σ' : State} :
    SeqEval seqIncXY σ σ' ↔
      σ' = updateState (updateState σ varX (σ varX + 1)) varY 1 := by
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ =>
      cases h₁
      cases h₂
      rfl
  · intro h
    subst h
    exact .seq .assign .assign

/-- Exact big-step characterization of `seqIncXZ`. -/
theorem seqEval_seqIncXZ_iff {σ σ' : State} :
    SeqEval seqIncXZ σ σ' ↔
      σ' = updateState (updateState σ varX (σ varX + 1)) varZ 1 := by
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ =>
      cases h₁
      cases h₂
      rfl
  · intro h
    subst h
    exact .seq .assign .assign

/-- Sequential Hoare proof for thread 1's atomic body `⟨x := x + 1; y := 1⟩`. -/
theorem seqHoare_parIncThread1 :
    SeqHoare (aAnd parIncPre1 (aBExpr .btrue)) seqIncXY parIncPost1 := by
  refine .seq (Q := fun σ => σ varY = 0 ∧ σ varX = σ varZ + 1) ?_ ?_
  · refine .conseq ?_ (.assign (fun σ => σ varY = 0 ∧ σ varX = σ varZ + 1) varX exprXPlus1)
      (fun _ h => h)
    intro σ ⟨⟨hy, hxz⟩, _⟩
    simp only [aSubst, exprXPlus1, AExpr.eval, updateState, varX, varY, varZ] at hy hxz ⊢
    exact ⟨hy, by simp [hxz]⟩
  · refine .conseq ?_ (.assign parIncPost1 varY (.const 1)) (fun _ h => h)
    intro σ ⟨_, hxz⟩
    simp only [aSubst, parIncPost1, AExpr.eval, updateState, varX, varY, varZ] at hxz ⊢
    exact ⟨rfl, hxz⟩

/-- Sequential Hoare proof for thread 2's atomic body `⟨x := x + 1; z := 1⟩`. -/
theorem seqHoare_parIncThread2 :
    SeqHoare (aAnd parIncPre2 (aBExpr .btrue)) seqIncXZ parIncPost2 := by
  refine .seq (Q := fun σ => σ varZ = 0 ∧ σ varX = σ varY + 1) ?_ ?_
  · refine .conseq ?_ (.assign (fun σ => σ varZ = 0 ∧ σ varX = σ varY + 1) varX exprXPlus1)
      (fun _ h => h)
    intro σ ⟨⟨hz, hxy⟩, _⟩
    simp only [aSubst, exprXPlus1, AExpr.eval, updateState, varX, varY, varZ] at hz hxy ⊢
    exact ⟨hz, by simp [hxy]⟩
  · refine .conseq ?_ (.assign parIncPost2 varZ (.const 1)) (fun _ h => h)
    intro σ ⟨_, hxy⟩
    simp only [aSubst, parIncPost2, AExpr.eval, updateState, varX, varY, varZ] at hxy ⊢
    exact ⟨rfl, hxy⟩

/-- Local proof outline for thread 1. -/
theorem seqOutline_parIncThread1 : SeqOutline parIncThread1 parIncPost1 :=
  .await seqHoare_parIncThread1

/-- Local proof outline for thread 2. -/
theorem seqOutline_parIncThread2 : SeqOutline parIncThread2 parIncPost2 :=
  .await seqHoare_parIncThread2

/-- Thread 1 (`⟨x := x + 1; y := 1⟩`) does not interfere with thread 2's assertions
(`parIncPre2`, `parIncPost2`). -/
theorem interfereFree_parInc_12 :
    InterfereFree (parIncThread1, parIncPost1) (parIncThread2, parIncPost2) := by
  intro a ha R hR σ σ' hRσ hpre hstep
  simp only [parIncThread1, actionsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  cases hstep with
  | await _ heval =>
    have hσ' := seqEval_seqIncXY_iff.mp heval
    subst hσ'
    simp only [parIncThread2, assertionsOf, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · rcases hRσ with ⟨hz, hxy⟩
      rcases hpre with ⟨hy, hxz⟩
      simp only [parIncPre2, updateState, varX, varY, varZ]
      refine ⟨?_, ?_⟩
      · simpa [varZ] using hz
      · change σ 0 + 1 = 1
        have h0 : σ 0 = 0 := by
          change σ 0 = σ 1 at hxy
          change σ 1 = 0 at hy
          rw [hxy, hy]
        rw [h0]
    · rcases hRσ with ⟨hz, hxy⟩
      rcases hpre with ⟨hy, hxz⟩
      simp only [parIncPost2, updateState, varX, varY, varZ]
      refine ⟨?_, ?_⟩
      · simpa [varZ] using hz
      · change σ 0 + 1 = 1 + 1
        have h0 : σ 0 = 1 := by
          change σ 0 = σ 2 at hxz
          change σ 2 = 1 at hz
          rw [hxz, hz]
        rw [h0]

/-- Thread 2 (`⟨x := x + 1; z := 1⟩`) does not interfere with thread 1's assertions
(`parIncPre1`, `parIncPost1`). -/
theorem interfereFree_parInc_21 :
    InterfereFree (parIncThread2, parIncPost2) (parIncThread1, parIncPost1) := by
  intro a ha R hR σ σ' hRσ hpre hstep
  simp only [parIncThread2, actionsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
  subst ha
  cases hstep with
  | await _ heval =>
    have hσ' := seqEval_seqIncXZ_iff.mp heval
    subst hσ'
    simp only [parIncThread1, assertionsOf, List.mem_cons, List.not_mem_nil, or_false] at hR
    rcases hR with rfl | rfl
    · rcases hRσ with ⟨hy, hxz⟩
      rcases hpre with ⟨hz, hxy⟩
      simp only [parIncPre1, updateState, varX, varY, varZ]
      refine ⟨?_, ?_⟩
      · simpa [varY] using hy
      · change σ 0 + 1 = 1
        have h0 : σ 0 = 0 := by
          change σ 0 = σ 2 at hxz
          change σ 2 = 0 at hz
          rw [hxz, hz]
        rw [h0]
    · rcases hRσ with ⟨hy, hxz⟩
      rcases hpre with ⟨hz, hxy⟩
      simp only [parIncPost1, updateState, varX, varY, varZ]
      refine ⟨?_, ?_⟩
      · simpa [varY] using hy
      · change σ 0 + 1 = 1 + 1
        have h0 : σ 0 = 1 := by
          change σ 0 = σ 1 at hxy
          change σ 1 = 1 at hy
          rw [hxy, hy]
        rw [h0]

/-- Verified Owicki–Gries `cobegin` proof for
`{x = 0 ∧ y = 0 ∧ z = 0} (⟨x:=x+1; y:=1⟩ ‖ ⟨x:=x+1; z:=1⟩) {x = 2}`. -/
theorem og76_parInc_aux_cobegin_proof :
    OGProof assnParIncInit parIncAuxCobegin assnXEq2 := by
  apply ogProof_of_cobegin_pair
  · intro σ ⟨hx, hy, hz⟩
    exact ⟨⟨hy, hx.trans hz.symm⟩, ⟨hz, hx.trans hy.symm⟩⟩
  · exact seqOutline_parIncThread1
  · exact seqOutline_parIncThread2
  · exact interfereFree_parInc_12
  · exact interfereFree_parInc_21
  · intro σ ⟨⟨_, hxz⟩, ⟨hz, _⟩⟩
    show σ varX = 2
    rw [hxz, hz]

/-- Verified Owicki–Gries proof for the full auxiliary-initialized parallel increment program
`{x = 0} (y := 0; z := 0; (⟨x := x + 1; y := 1⟩ ‖ ⟨x := x + 1; z := 1⟩)) {x = 2}`. -/
theorem og76_parInc_aux_prog_proof :
    OGProof assnXEq0 parIncAuxProg assnXEq2 := by
  refine .seq (Q := fun σ => σ varX = 0 ∧ σ varY = 0) ?_
    (.seq (Q := assnParIncInit) ?_ og76_parInc_aux_cobegin_proof)
  · apply OGProof.assign
    intro σ hx
    simp only [aSubst, AExpr.eval, updateState, varX, varY] at hx ⊢
    exact ⟨hx, rfl⟩
  · apply OGProof.assign
    intro σ ⟨hx, hy⟩
    simp only [aSubst, assnParIncInit, AExpr.eval, updateState, varX, varY, varZ] at hx hy ⊢
    exact ⟨hx, hy, rfl⟩

/-- Auxiliary-variable erasure witness: erasing `A = [varY, varZ]` transforms `parIncAuxProg`
into the pure program-variable parallel increment `⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩`. -/
theorem erasesAux_parIncAuxProg :
    ErasesAux [varY, varZ] parIncAuxProg parIncErasedCobegin := by
  apply ErasesAux.seqSkipLeft (.assignAux (by simp [varY, varZ]))
  apply ErasesAux.seqSkipLeft (.assignAux (by simp [varY, varZ]))
  refine .cobegin (.cons ?_ (.cons ?_ .nil))
  · refine .await (fun _ h => by cases h) ?_
    refine .seqSkipRight ?_ (.assignAux (by simp [varY, varZ]))
    exact .assignProg (by simp [varX, varY, varZ])
      (fun v hv => by simp [exprXPlus1, AExpr.vars] at hv; subst hv; simp [varX, varY, varZ])
  · refine .await (fun _ h => by cases h) ?_
    refine .seqSkipRight ?_ (.assignAux (by simp [varY, varZ]))
    exact .assignProg (by simp [varX, varY, varZ])
      (fun v hv => by simp [exprXPlus1, AExpr.vars] at hv; subst hv; simp [varX, varY, varZ])

/-- **Flagship Theorem 2 — Verified Parallel Increment via Auxiliary Variables & Erasure:**
Derives `{x = 0} (⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩) {x = 2}` inside `OGProof` by applying the
Auxiliary Variable Elimination Rule (`OGProof.auxVar`) to `og76_parInc_aux_prog_proof`, and
deduces semantic partial correctness across all interleavings. -/
theorem og76_parInc_erased_proof :
    OGProof assnXEq0 parIncErasedCobegin assnXEq2 := by
  refine .auxVar erasesAux_parIncAuxProg ?_ ?_ og76_parInc_aux_prog_proof
  · intro σ₁ σ₂ hag
    have hx : σ₁ varX = σ₂ varX := hag varX (by simp [varX, varY, varZ])
    simp only [assnXEq0, hx]
  · intro σ₁ σ₂ hag
    have hx : σ₁ varX = σ₂ varX := hag varX (by simp [varX, varY, varZ])
    simp only [assnXEq2, hx]

/-- Semantic partial correctness corollary for `⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩`: every terminating
interleaving from `x = 0` ends in `x = 2`. -/
theorem og76_parInc_erased_sound :
    PartialCorrect assnXEq0 parIncErasedCobegin assnXEq2 :=
  og76_soundness og76_parInc_erased_proof

/-! ## Section 2: Flagship Theorem 3A — Non-Interference-Free Unsoundness Counterexample -/

/-- Unchecked variant of `OGProof` identical to `OGProof` except that `cobegin` OMITS the
`PairwiseInterfereFree` premise, demonstrating the necessity of interference-freedom. -/
inductive OGProofUnchecked : Assn → AnnCmd → Assn → Prop where
  | skip (P : Assn) : OGProofUnchecked P .skip P
  | assign (pre Q : Assn) (x : Var) (e : AExpr) :
      aEntails pre (aSubst Q x e) →
      OGProofUnchecked pre (.assign pre x e) Q
  | seq {P Q R : Assn} {c₁ c₂ : AnnCmd} :
      OGProofUnchecked P c₁ Q → OGProofUnchecked Q c₂ R → OGProofUnchecked P (.seq c₁ c₂) R
  | cobeginNoIF {P Q : Assn} {ts : List (AnnCmd × Assn)} :
      aEntails P (entryPreList ts) →
      (∀ t ∈ ts, SeqOutline t.1 t.2) →
      aEntails (fun σ => ∀ t ∈ ts, t.2 σ) Q →
      OGProofUnchecked P (.cobegin ts) Q
  | conseq {P P' Q Q' : Assn} {c : AnnCmd} :
      aEntails P P' → OGProofUnchecked P' c Q' → aEntails Q' Q → OGProofUnchecked P c Q

/-- Counterexample parallel race program `x := 1 ‖ x := 2`. -/
def raceCmd : AnnCmd :=
  .cobegin [(.assign aTrue varX (.const 1), fun σ => σ varX = 1),
            (.assign aTrue varX (.const 2), fun σ => σ varX = 2)]

/-- Unchecked `cobegin` derives the false postcondition `{x = 0} (x := 1 ‖ x := 2) {x = 1}`
(indeed even `{x = 0} (x := 1 ‖ x := 2) {x = 1 ∧ x = 2}`). -/
theorem ogProofUnchecked_race_derivable :
    OGProofUnchecked assnXEq0 raceCmd (fun σ => σ varX = 1) := by
  refine .cobeginNoIF ?_ ?_ ?_
  · intro σ _
    rw [entryPreList_iff]
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · trivial
    · rcases List.mem_cons.mp ht' with rfl | hnil
      · trivial
      · cases hnil
  · intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact .assign (fun σ _ => by simp [aSubst, AExpr.eval, updateState])
    · rcases List.mem_cons.mp ht' with rfl | hnil
      · exact .assign (fun σ _ => by simp [aSubst, AExpr.eval, updateState])
      · cases hnil
  · intro σ hposts
    exact hposts (.assign aTrue varX (.const 1), fun s => s varX = 1) (by simp)

/-- Concrete interleaving where thread 0 (`x := 1`) runs first and thread 1 (`x := 2`) overwrites
`x`, terminating at `σ' varX = 2 ≠ 1` and refuting `{x = 0} (x := 1 ‖ x := 2) {x = 1}`. -/
theorem raceCmd_not_partialCorrect :
    ¬ PartialCorrect assnXEq0 raceCmd (fun σ => σ varX = 1) := by
  intro hpc
  let σ₀ : State := fun _ => 0
  let σ₁ : State := updateState σ₀ varX 1
  let σ₂ : State := updateState σ₁ varX 2
  have hstep1 : PStep (raceCmd, σ₀)
      (.cobegin [(.skip, fun σ => σ varX = 1),
                 (.assign aTrue varX (.const 2), fun σ => σ varX = 2)], σ₁) :=
    .cobeginStep (i := 0) rfl .assign
  have hstep2 : PStep
      (.cobegin [(.skip, fun σ => σ varX = 1),
                 (.assign aTrue varX (.const 2), fun σ => σ varX = 2)], σ₁)
      (.cobegin [(.skip, fun σ => σ varX = 1),
                 (.skip, fun σ => σ varX = 2)], σ₂) :=
    .cobeginStep (i := 1) rfl .assign
  have hstep3 : PStep
      (.cobegin [(.skip, fun σ => σ varX = 1),
                 (.skip, fun σ => σ varX = 2)], σ₂)
      (.skip, σ₂) :=
    .cobeginJoin (fun t ht => by
      rcases List.mem_cons.mp ht with rfl | ht'
      · rfl
      · rcases List.mem_cons.mp ht' with rfl | hnil
        · rfl
        · cases hnil)
  have hrun : PStepStar (raceCmd, σ₀) (.skip, σ₂) :=
    .step hstep1 (.step hstep2 (pStepStar_single hstep3))
  have hbad : σ₂ varX = 1 := hpc σ₀ σ₂ rfl hrun
  have htwo : σ₂ varX = 2 := by simp [σ₂]
  rw [htwo] at hbad
  cases hbad

/-- **Flagship Theorem 3A — Interference-Freedom Sharpness:**
Omitting `PairwiseInterfereFree` from the Owicki–Gries `cobegin` rule makes the proof system
unsound: there exists a concrete triple derivable in `OGProofUnchecked` that fails
`PartialCorrect`. -/
theorem og76_non_interfere_free_unsound :
    ∃ (P Q : Assn) (c : AnnCmd),
      OGProofUnchecked P c Q ∧ ¬ PartialCorrect P c Q :=
  ⟨assnXEq0, fun σ => σ varX = 1, raceCmd,
    ogProofUnchecked_race_derivable, raceCmd_not_partialCorrect⟩

/-! ## Section 3: Flagship Theorem 3B — Incompleteness Without Auxiliary Variables (Owicki & Gries §4) -/

/-- **Flagship Theorem 3B — Necessity of Auxiliary Variables (Owicki & Gries 1976, §4):**
For the parallel increment `{x = 0} (⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩) {x = 2}`, NO valid
interference-free Owicki–Gries `cobegin` proof outline exists whose thread assertions
`(P₁, Q₁, P₂, Q₂)` depend solely on the program variable `x` (without auxiliary ghost variables). -/
theorem og76_parInc_impossible_without_auxVars :
    ¬ ∃ (P₁ Q₁ P₂ Q₂ : Assn),
        OnlyDependsOn varX P₁ ∧ OnlyDependsOn varX Q₁ ∧
        OnlyDependsOn varX P₂ ∧ OnlyDependsOn varX Q₂ ∧
        aEntails assnXEq0 (aAnd P₁ P₂) ∧
        SeqOutline (.await P₁ .btrue seqIncX) Q₁ ∧
        SeqOutline (.await P₂ .btrue seqIncX) Q₂ ∧
        InterfereFree (.await P₁ .btrue seqIncX, Q₁) (.await P₂ .btrue seqIncX, Q₂) ∧
        InterfereFree (.await P₂ .btrue seqIncX, Q₂) (.await P₁ .btrue seqIncX, Q₁) ∧
        aEntails (aAnd Q₁ Q₂) assnXEq2 := by
  rintro ⟨P₁, Q₁, P₂, Q₂, _hdepP₁, _hdepQ₁, _hdepP₂, _hdepQ₂,
          hpre, hout₁, hout₂, _hif₁₂, _hif₂₁, hpost⟩
  -- Starting from the state `σ₀` where `x = 0`, both `P₁ σ₀` and `P₂ σ₀` hold.
  let σ₀ : State := fun _ => 0
  have hP0 : P₁ σ₀ ∧ P₂ σ₀ := hpre σ₀ rfl
  -- Both threads execute the exact same transition `x := x + 1` from `σ₀`, reaching `σ₁` (`x = 1`).
  let σ₁ : State := updateState σ₀ varX 1
  have hev : SeqEval seqIncX σ₀ σ₁ := by
    have : σ₁ = updateState σ₀ varX (exprXPlus1.eval σ₀) := by
      simp [σ₁, σ₀, exprXPlus1, AExpr.eval]
    rw [this]
    exact .assign
  cases hout₁ with
  | await hH₁ =>
    cases hout₂ with
    | await hH₂ =>
      have hQ₁_1 : Q₁ σ₁ := seqHoare_sound hH₁ ⟨hP0.1, rfl⟩ hev
      have hQ₂_1 : Q₂ σ₁ := seqHoare_sound hH₂ ⟨hP0.2, rfl⟩ hev
      -- Therefore `Q₁ σ₁ ∧ Q₂ σ₁` holds at `σ₁` where `σ₁ varX = 1`, contradicting `Q₁ ∧ Q₂ ⊢ x = 2`!
      have hx2 : σ₁ varX = 2 := hpost σ₁ ⟨hQ₁_1, hQ₂_1⟩
      have hx1 : σ₁ varX = 1 := by simp [σ₁]
      rw [hx1] at hx2
      cases hx2

/-- Interference-freedom induction lemma for `⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩` without auxiliary
variables: pairwise interference-freedom forces `P₁` and `P₂` to hold at `x = k` and `Q₁, Q₂`
to hold at `x = k + 1` for EVERY `k : Nat`, so NO finite upper bound `x ≤ N` is provable without
modifying auxiliary ghost state! -/
theorem og76_parInc_impossible_any_upper_bound (N : Nat) :
    ¬ ∃ (P₁ Q₁ P₂ Q₂ : Assn),
        aEntails assnXEq0 (aAnd P₁ P₂) ∧
        SeqOutline (.await P₁ .btrue seqIncX) Q₁ ∧
        SeqOutline (.await P₂ .btrue seqIncX) Q₂ ∧
        InterfereFree (.await P₁ .btrue seqIncX, Q₁) (.await P₂ .btrue seqIncX, Q₂) ∧
        InterfereFree (.await P₂ .btrue seqIncX, Q₂) (.await P₁ .btrue seqIncX, Q₁) ∧
        aEntails (aAnd Q₁ Q₂) (fun σ => σ varX ≤ N) := by
  rintro ⟨P₁, Q₁, P₂, Q₂, hpre, hout₁, hout₂, hif₁₂, hif₂₁, hpost⟩
  let σ₀ : State := fun _ => 0
  let st (k : Nat) : State := updateState σ₀ varX k
  have hstep_st : ∀ k : Nat, SeqEval seqIncX (st k) (st (k + 1)) := by
    intro k
    have heq : st (k + 1) = updateState (st k) varX (exprXPlus1.eval (st k)) := by
      simp [st, exprXPlus1, AExpr.eval]
    rw [heq]
    exact .assign
  have hP_all : ∀ k : Nat, P₁ (st k) ∧ P₂ (st k) := by
    intro k
    induction k with
    | zero =>
      exact hpre (st 0) (by simp [assnXEq0, st])
    | succ k ih =>
      have hP₂' : P₂ (st (k + 1)) :=
        hif₁₂ (.await P₁ .btrue seqIncX) (by simp [actionsOf])
          P₂ (by simp [assertionsOf]) (st k) (st (k + 1)) ih.2 ih.1 (.await rfl (hstep_st k))
      have hP₁' : P₁ (st (k + 1)) :=
        hif₂₁ (.await P₂ .btrue seqIncX) (by simp [actionsOf])
          P₁ (by simp [assertionsOf]) (st k) (st (k + 1)) ih.1 ih.2 (.await rfl (hstep_st k))
      exact ⟨hP₁', hP₂'⟩
  cases hout₁ with
  | await hH₁ =>
    cases hout₂ with
    | await hH₂ =>
      have hP_N := hP_all N
      have hQ₁ : Q₁ (st (N + 1)) := seqHoare_sound hH₁ ⟨hP_N.1, rfl⟩ (hstep_st N)
      have hQ₂ : Q₂ (st (N + 1)) := seqHoare_sound hH₂ ⟨hP_N.2, rfl⟩ (hstep_st N)
      have hle : st (N + 1) varX ≤ N := hpost (st (N + 1)) ⟨hQ₁, hQ₂⟩
      have hval : st (N + 1) varX = N + 1 := by simp [st]
      rw [hval] at hle
      exact Nat.not_succ_le_self N hle

/-- Strengthened sharpness: even allowing arbitrary assertions over ALL variables (not only `x`),
no `cobegin` outline for `{x = 0} (⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩) {x = 2}` can succeed without
modifying auxiliary ghost state inside the thread bodies! -/
theorem og76_parInc_no_direct_cobegin_outline :
    ¬ ∃ (P₁ Q₁ P₂ Q₂ : Assn),
        aEntails assnXEq0 (aAnd P₁ P₂) ∧
        SeqOutline (.await P₁ .btrue seqIncX) Q₁ ∧
        SeqOutline (.await P₂ .btrue seqIncX) Q₂ ∧
        aEntails (aAnd Q₁ Q₂) assnXEq2 := by
  rintro ⟨P₁, Q₁, P₂, Q₂, hpre, hout₁, hout₂, hpost⟩
  let σ₀ : State := fun _ => 0
  have hP0 : P₁ σ₀ ∧ P₂ σ₀ := hpre σ₀ rfl
  let σ₁ : State := updateState σ₀ varX 1
  have hev : SeqEval seqIncX σ₀ σ₁ := by
    have : σ₁ = updateState σ₀ varX (exprXPlus1.eval σ₀) := by
      simp [σ₁, σ₀, exprXPlus1, AExpr.eval]
    rw [this]
    exact .assign
  cases hout₁ with
  | await hH₁ =>
    cases hout₂ with
    | await hH₂ =>
      have hx2 : σ₁ varX = 2 :=
        hpost σ₁ ⟨seqHoare_sound hH₁ ⟨hP0.1, rfl⟩ hev, seqHoare_sound hH₂ ⟨hP0.2, rfl⟩ hev⟩
      have hx1 : σ₁ varX = 1 := by simp [σ₁]
      rw [hx1] at hx2
      cases hx2

/-- **Auxiliary-Variable Separation Theorem:**
For the exact same triple `{x = 0} (⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩) {x = 2}`:
1. No direct `cobegin` proof outline exists without auxiliary ghost assignments, YET
2. Adding auxiliary variables `[y, z]` and erasing them via `OGProof.auxVar` yields a full
   verified `OGProof` derivation! -/
theorem og76_auxVar_necessity_and_sufficiency_separation :
    (¬ ∃ (P₁ Q₁ P₂ Q₂ : Assn),
        OnlyDependsOn varX P₁ ∧ OnlyDependsOn varX Q₁ ∧
        OnlyDependsOn varX P₂ ∧ OnlyDependsOn varX Q₂ ∧
        aEntails assnXEq0 (aAnd P₁ P₂) ∧
        SeqOutline (.await P₁ .btrue seqIncX) Q₁ ∧
        SeqOutline (.await P₂ .btrue seqIncX) Q₂ ∧
        InterfereFree (.await P₁ .btrue seqIncX, Q₁) (.await P₂ .btrue seqIncX, Q₂) ∧
        InterfereFree (.await P₂ .btrue seqIncX, Q₂) (.await P₁ .btrue seqIncX, Q₁) ∧
        aEntails (aAnd Q₁ Q₂) assnXEq2) ∧
    OGProof assnXEq0 parIncErasedCobegin assnXEq2 :=
  ⟨og76_parInc_impossible_without_auxVars, og76_parInc_erased_proof⟩

/-! ## Section 4: Flagship Theorem 3C — Relative Completeness via Ghost Program Counters -/

/-- Predicate characterizing purely sequential annotated commands (containing no `cobegin`). -/
inductive IsSequential : AnnCmd → Prop where
  | skip : IsSequential .skip
  | assign {P : Assn} {x : Var} {e : AExpr} : IsSequential (.assign P x e)
  | seq {c₁ c₂ : AnnCmd} : IsSequential c₁ → IsSequential c₂ → IsSequential (.seq c₁ c₂)
  | ite {P : Assn} {b : BExpr} {c₁ c₂ : AnnCmd} :
      IsSequential c₁ → IsSequential c₂ → IsSequential (.ite P b c₁ c₂)
  | whileLoop {inv : Assn} {b : BExpr} {body : AnnCmd} :
      IsSequential body → IsSequential (.whileLoop inv b body)
  | await {P : Assn} {b : BExpr} {body : SeqCmd} : IsSequential (.await P b body)

/-- Semantic weakest liberal precondition `annWlp c Q` over `PStepStar`. -/
def annWlp (c : AnnCmd) (Q : Assn) : Assn :=
  fun σ => ∀ σ' : State, PStepStar (c, σ) (.skip, σ') → Q σ'

/-- Re-annotates a sequential command `c` with exact semantic weakest liberal preconditions
while preserving its operational skeleton. -/
def annotateWlp : AnnCmd → Assn → AnnCmd
  | .skip, _ => .skip
  | .assign _ x e, Q => .assign (annWlp (.assign aTrue x e) Q) x e
  | .seq c₁ c₂, Q => .seq (annotateWlp c₁ (annWlp c₂ Q)) (annotateWlp c₂ Q)
  | .ite _ b c₁ c₂, Q => .ite (annWlp (.ite aTrue b c₁ c₂) Q) b
      (annotateWlp c₁ Q) (annotateWlp c₂ Q)
  | .whileLoop _ b body, Q =>
      let inv := annWlp (.whileLoop aTrue b body) Q
      .whileLoop inv b (annotateWlp body inv)
  | .await _ b body, Q => .await (annWlp (.await aTrue b body) Q) b body
  | .cobegin ts, _ => .cobegin ts

/-- `annotateWlp c Q` preserves the operational skeleton of `c`. -/
theorem sameSkeleton_annotateWlp (c : AnnCmd) (Q : Assn) :
    SameSkeleton (annotateWlp c Q) c := by
  match c with
  | .skip => exact .skip
  | .assign _ _ _ => exact .assign
  | .seq c₁ c₂ => exact .seq (sameSkeleton_annotateWlp c₁ _) (sameSkeleton_annotateWlp c₂ _)
  | .ite _ _ c₁ c₂ => exact .ite (sameSkeleton_annotateWlp c₁ _) (sameSkeleton_annotateWlp c₂ _)
  | .whileLoop _ _ body => exact .whileLoop (sameSkeleton_annotateWlp body _)
  | .await _ _ _ => exact .await
  | .cobegin ts => exact .cobegin (sameSkeletonList_refl ts)

/-- Every sequential command annotated by `annotateWlp` derives `OGProof (annWlp c Q) _ Q`. -/
theorem ogProof_annotateWlp {c : AnnCmd} (hseq : IsSequential c) :
    ∀ Q : Assn, OGProof (annWlp c Q) (annotateWlp c Q) Q := by
  induction hseq with
  | skip =>
    intro Q
    refine .conseq ?_ (.skip Q) (fun _ h => h)
    intro σ hw
    exact hw σ (.refl _)
  | @assign _ x e =>
    intro Q
    refine .conseq ?_ (.assign (annWlp (.assign aTrue x e) Q) Q x e ?_) (fun _ h => h)
    · intro σ hw σ' hrun
      obtain ⟨d, hrun', hsk⟩ := pStepStar_sameSkeleton (.assign (P₁ := aTrue)) hrun
      cases hsk
      exact hw σ' hrun'
    · intro σ hw
      exact hw (updateState σ x (e.eval σ)) (pStepStar_single .assign)
  | @seq c₁ c₂ _ _ ih₁ ih₂ =>
    intro Q
    refine .conseq ?_ (.seq (ih₁ (annWlp c₂ Q)) (ih₂ Q)) (fun _ h => h)
    intro σ hw σ₁ hr₁ σ₂ hr₂
    exact hw σ₂ (pStepStar_seq_comp hr₁ hr₂)
  | @ite _ b c₁ c₂ _ _ ih₁ ih₂ =>
    intro Q
    refine .conseq ?_ (.ite ?_ ?_) (fun _ h => h)
    · intro σ hw σ' hrun
      obtain ⟨d, hrun', hsk⟩ := pStepStar_sameSkeleton
        (.ite (P₁ := aTrue) (sameSkeleton_refl c₁) (sameSkeleton_refl c₂)) hrun
      cases hsk
      exact hw σ' hrun'
    · refine .conseq ?_ (ih₁ Q) (fun _ h => h)
      intro σ ⟨hw, hb⟩ σ' hr₁
      exact hw σ' (.step (.iteTrue hb) hr₁)
    · refine .conseq ?_ (ih₂ Q) (fun _ h => h)
      intro σ ⟨hw, hb⟩ σ' hr₂
      exact hw σ' (.step (.iteFalse hb) hr₂)
  | @whileLoop _ b body _ ih =>
    intro Q
    let inv := annWlp (.whileLoop aTrue b body) Q
    have hbody : OGProof (aAnd inv (aBExpr b)) (annotateWlp body inv) inv := by
      refine .conseq ?_ (ih inv) (fun _ h => h)
      intro σ ⟨hw, hb⟩ σ₁ hr₁ σ₂ hr₂
      exact hw σ₂ (.step (.whileTrue hb) (pStepStar_seq_comp hr₁ hr₂))
    refine .conseq ?_ (.whileLoop hbody) ?_
    · intro σ hw σ' hrun
      obtain ⟨d, hrun', hsk⟩ := pStepStar_sameSkeleton
        (.whileLoop (inv₁ := aTrue) (sameSkeleton_refl body)) hrun
      cases hsk
      exact hw σ' hrun'
    · intro σ ⟨hw, hb⟩
      exact hw σ (pStepStar_single (.whileFalse hb))
  | @await _ b body =>
    intro Q
    refine .conseq ?_ (.await ?_) (fun _ h => h)
    · intro σ hw σ' hrun
      obtain ⟨d, hrun', hsk⟩ := pStepStar_sameSkeleton (.await (P₁ := aTrue)) hrun
      cases hsk
      exact hw σ' hrun'
    · apply seqHoare_complete
      intro σ σ' ⟨hw, hb⟩ hev
      exact hw σ' (pStepStar_single (.awaitStep hb hev))

/-- **Cook-Style Sequential Relative Completeness:** Every semantically valid triple
`PartialCorrect P c Q` for a sequential command `c` is derivable in `OGProof P c Q`. -/
theorem og76_relative_completeness_seq {P Q : Assn} {c : AnnCmd}
    (hseq : IsSequential c) (hvalid : PartialCorrect P c Q) :
    OGProof P c Q := by
  have h1 : OGProof P (annotateWlp c Q) Q :=
    .conseq (fun σ hP σ' hrun => hvalid σ σ' hP hrun) (ogProof_annotateWlp hseq Q) (fun _ h => h)
  exact ogProof_of_sameSkeleton (sameSkeleton_annotateWlp c Q) h1

/-- An unannotated atomic parallel action `(b, body)` representing `await b do body end`. -/
structure RawAtomicThread where
  -- Boolean synchronization guard.
  guard : BExpr
  -- Sequential body executed atomically when `guard` holds.
  body : SeqCmd

/-- Converts a list of raw atomic threads into an annotated `cobegin` with placeholder assertions. -/
def rawCobegin (specs : List RawAtomicThread) : AnnCmd :=
  .cobegin (specs.map fun sp => (.await aTrue sp.guard sp.body, aTrue))

/-- Condition stating that the fresh program-counter variables `pcs` are pairwise distinct,
have length matching `specs`, and do not occur in any thread's guard or body. -/
def FreshPCVars (specs : List RawAtomicThread) (pcs : List Var) : Prop :=
  pcs.length = specs.length ∧
  pcs.Nodup ∧
  (∀ sp ∈ specs,
    (∀ v ∈ sp.guard.vars, v ∉ pcs) ∧
    (∀ v ∈ sp.body.usedVars, v ∉ pcs))

/-- Sequential command `body` does not read or write any variable in `A` implies
`ErasesAuxSeq A body body`. -/
theorem erasesAuxSeq_self_of_disj {A : List Var} {s : SeqCmd}
    (hdisj : ∀ v ∈ s.usedVars, v ∉ A) : ErasesAuxSeq A s s := by
  induction s with
  | skip => exact .skip
  | assign x e =>
    exact .assignProg (hdisj x (by simp [SeqCmd.usedVars]))
      (fun v hv => hdisj v (List.mem_cons_of_mem x hv))
  | seq _ _ ih₁ ih₂ =>
    exact .seq
      (ih₁ (fun v hv => hdisj v (List.mem_append_left _ hv)))
      (ih₂ (fun v hv => hdisj v (List.mem_append_right _ hv)))
  | ite b _ _ ih₁ ih₂ =>
    refine .ite (fun v hv => hdisj v (List.mem_append_left _ (List.mem_append_left _ hv)))
      (ih₁ (fun v hv => hdisj v (List.mem_append_left _ (List.mem_append_right _ hv))))
      (ih₂ (fun v hv => hdisj v (List.mem_append_right _ hv)))
  | whileLoop b _ ih =>
    exact .whileLoop
      (fun v hv => hdisj v (List.mem_append_left _ hv))
      (ih (fun v hv => hdisj v (List.mem_append_right _ hv)))

/-- Ghost-PC state-transition relation for `specs` and `pcs`: thread `k` may fire if its guard
holds, its ghost PC is `0`, and its body updates shared state while setting `pcs[k] := 1`. -/
inductive GhostPCStep (specs : List RawAtomicThread) (pcs : List Var) : State → State → Prop where
  | fire {k : Nat} {sp : RawAtomicThread} {pc : Var} {σ σ_body : State} :
      specs[k]? = some sp →
      pcs[k]? = some pc →
      σ pc = 0 →
      sp.guard.eval σ = true →
      SeqEval sp.body σ σ_body →
      GhostPCStep specs pcs σ (updateState σ_body pc 1)

/-- Reflexive-transitive closure of `GhostPCStep`, capturing the exact strongest invariant
(reachable ghost-PC states) from initial states satisfying `P ∧ ∀ pc ∈ pcs, σ pc = 0`. -/
inductive GhostPCReach (specs : List RawAtomicThread) (pcs : List Var) (P : Assn) :
    State → Prop where
  | init {σ : State} :
      P σ → (∀ pc ∈ pcs, σ pc = 0) → GhostPCReach specs pcs P σ
  | step {σ σ' : State} :
      GhostPCReach specs pcs P σ → GhostPCStep specs pcs σ σ' → GhostPCReach specs pcs P σ'

/-- Initial ghost-PC zeroing prefix: assigns `pc := 0` sequentially for every `pc ∈ suf`,
annotating each step with `P ∧ ∀ v ∈ pref, σ v = 0` as variables are zeroed. -/
def initPCsCmd (P : Assn) : List Var → List Var → AnnCmd → AnnCmd
  | _, [], rest => rest
  | pref, pc :: tail, rest =>
      .seq (.assign (fun σ => P σ ∧ ∀ v ∈ pref, σ v = 0) pc (.const 0))
        (initPCsCmd P (pc :: pref) tail rest)

/-- Erasing `A` removes `initPCsCmd P pref suf rest` whenever every `pc ∈ suf` belongs to `A`. -/
theorem erasesAux_initPCsCmd {A pref suf : List Var} {P : Assn} {rest rest' : AnnCmd}
    (hsub : ∀ pc ∈ suf, pc ∈ A) (hrest : ErasesAux A rest rest') :
    ErasesAux A (initPCsCmd P pref suf rest) rest' := by
  induction suf generalizing pref with
  | nil => exact hrest
  | cons pc tail ih =>
    apply ErasesAux.seqSkipLeft (.assignAux (hsub pc (List.mem_cons_self ..)))
    exact ih (fun v hv => hsub v (List.mem_cons_of_mem _ hv))

private theorem ogProof_initPCsCmd {pcs : List Var} {P Q : Assn} {rest : AnnCmd}
    (hP : AssnIndepSet P pcs) :
    ∀ (pref suf : List Var),
      (∀ v ∈ suf, v ∈ pcs) →
      OGProof (fun σ => P σ ∧ ∀ v ∈ pref ++ suf, σ v = 0) rest Q →
      OGProof (fun σ => P σ ∧ ∀ v ∈ pref, σ v = 0) (initPCsCmd P pref suf rest) Q
  | pref, [], _, hrest => by
    simp only [initPCsCmd, List.append_nil] at hrest ⊢
    exact hrest
  | pref, pc :: tail, hsub, hrest => by
    have hpc_mem : pc ∈ pcs := hsub pc (List.mem_cons_self ..)
    have hrest' : OGProof (fun σ => P σ ∧ ∀ v ∈ (pc :: pref) ++ tail, σ v = 0) rest Q := by
      refine .conseq ?_ hrest (fun _ h => h)
      intro σ ⟨hPσ, hzero⟩
      refine ⟨hPσ, fun v hv => hzero v ?_⟩
      simp only [List.mem_append, List.mem_cons] at hv ⊢
      rcases hv with hv1 | rfl | hv2
      · exact Or.inl (Or.inr hv1)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hv2
    have htail := ogProof_initPCsCmd hP (pc :: pref) tail
      (fun v hv => hsub v (List.mem_cons_of_mem _ hv)) hrest'
    refine .seq ?_ htail
    apply OGProof.assign
    intro σ ⟨hPσ, hzero⟩
    refine ⟨?_, ?_⟩
    · have hag : AgreeOff pcs (updateState σ pc 0) σ :=
        agreeOff_update_left hpc_mem 0 (agreeOff_refl pcs σ)
      exact (hP (updateState σ pc 0) σ hag).mpr hPσ
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · simp [updateState, AExpr.eval]
      · by_cases hvp : v = pc
        · subst hvp; simp [updateState, AExpr.eval]
        · rw [updateState_ne _ hvp]
          exact hzero v hv'

/-- Auxiliary helper building the ghost-PC-augmented thread list `(c_k, Q_k)` for indices
`0, ..., n - 1` where each thread `k` executes `⟨sp.body; pc_k := 1⟩` with precondition
`GhostPCReach ∧ pc_k = 0` and postcondition `GhostPCReach ∧ pc_k = 1`. -/
def ghostPCThreads (specs : List RawAtomicThread) (pcs : List Var) (P : Assn) :
    List (AnnCmd × Assn) :=
  (specs.zip pcs).map fun ⟨sp, pc⟩ =>
    (AnnCmd.await
        (fun σ => GhostPCReach specs pcs P σ ∧ σ pc = 0)
        sp.guard
        (.seq sp.body (.assign pc (.const 1))),
      fun σ => GhostPCReach specs pcs P σ ∧ σ pc = 1)

private theorem mem_zip_iff_exists_idx {α β : Type} {xs : List α} {ys : List β}
    {a : α} {b : β} :
    (a, b) ∈ xs.zip ys ↔ ∃ k : Nat, xs[k]? = some a ∧ ys[k]? = some b := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨k, hk1, hk2⟩)
        · exact ⟨0, rfl, rfl⟩
        · exact ⟨k + 1, hk1, hk2⟩
      · rintro ⟨k, hk1, hk2⟩
        cases k with
        | zero => simp at hk1 hk2; exact Or.inl ⟨hk1.symm, hk2.symm⟩
        | succ k => exact Or.inr ⟨k, hk1, hk2⟩

private theorem getElem?_zip_eq {α β : Type} {xs : List α} {ys : List β} {k : Nat}
    {a : α} {b : β} :
    (xs.zip ys)[k]? = some (a, b) ↔ xs[k]? = some a ∧ ys[k]? = some b := by
  induction xs generalizing ys k with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      cases k with
      | zero => simp [Prod.mk.injEq]
      | succ k => simp [ih]

private theorem seqEval_body_assign_pc {s : SeqCmd} {pc : Var} {σ σ' : State} :
    SeqEval (.seq s (.assign pc (.const 1))) σ σ' ↔
      ∃ σ_body, SeqEval s σ σ_body ∧ σ' = updateState σ_body pc 1 := by
  constructor
  · intro h
    cases h with
    | seq h₁ h₂ =>
      cases h₂
      exact ⟨_, h₁, rfl⟩
  · rintro ⟨σ_body, h₁, rfl⟩
    exact .seq h₁ .assign

private theorem ghostPCThreads_erasesAux {specs : List RawAtomicThread} {pcs : List Var} {P : Assn}
    (hlen : pcs.length = specs.length)
    (hdisj : ∀ sp ∈ specs,
      (∀ v ∈ sp.guard.vars, v ∉ pcs) ∧ (∀ v ∈ sp.body.usedVars, v ∉ pcs)) :
    ErasesAuxList pcs (ghostPCThreads specs pcs P)
      (specs.map fun sp => (.await aTrue sp.guard sp.body, aTrue)) := by
  have aux : ∀ (ss : List RawAtomicThread) (ps : List Var),
      ps.length = ss.length →
      (∀ pc ∈ ps, pc ∈ pcs) →
      (∀ sp ∈ ss, (∀ v ∈ sp.guard.vars, v ∉ pcs) ∧ (∀ v ∈ sp.body.usedVars, v ∉ pcs)) →
      ErasesAuxList pcs
        ((ss.zip ps).map fun ⟨sp, pc⟩ =>
          (AnnCmd.await (fun σ => GhostPCReach specs pcs P σ ∧ σ pc = 0)
            sp.guard (.seq sp.body (.assign pc (.const 1))),
           fun σ => GhostPCReach specs pcs P σ ∧ σ pc = 1))
        (ss.map fun sp => (.await aTrue sp.guard sp.body, aTrue)) := by
    intro ss
    induction ss with
    | nil =>
      intro ps hlen' _ _
      cases ps with
      | nil => exact .nil
      | cons _ _ => simp at hlen'
    | cons sp ss ih =>
      intro ps hlen' hsub hdj
      cases ps with
      | nil => simp at hlen'
      | cons pc ps =>
        simp only [List.zip_cons_cons, List.map_cons]
        have hsp := hdj sp (List.mem_cons_self ..)
        refine .cons ?_ (ih ps (by simpa using hlen')
          (fun v hv => hsub v (List.mem_cons_of_mem _ hv))
          (fun s hs => hdj s (List.mem_cons_of_mem _ hs)))
        refine .await hsp.1 ?_
        exact .seqSkipRight (erasesAuxSeq_self_of_disj hsp.2)
          (.assignAux (hsub pc (List.mem_cons_self ..)))
  exact aux specs pcs hlen (fun _ h => h) hdisj

private theorem nodup_getElem?_ne {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} {a b : α} (hij : i ≠ j) (hi : xs[i]? = some a) (hj : xs[j]? = some b) :
    a ≠ b := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    cases hnd with
    | cons hnot hnd_tl =>
      cases i with
      | zero =>
        simp at hi; subst hi
        cases j with
        | zero => exact False.elim (hij rfl)
        | succ j =>
          simp at hj
          intro heq; subst heq
          exact hnot x (List.mem_of_getElem? hj) rfl
      | succ i =>
        simp at hi
        cases j with
        | zero =>
          simp at hj; subst hj
          intro heq; subst heq
          exact hnot _ (List.mem_of_getElem? hi) rfl
        | succ j =>
          simp at hj
          exact ih hnd_tl (fun heq => hij (congrArg Nat.succ heq)) hi hj

private theorem seqCmd_modVars_subset_usedVars {s : SeqCmd} {v : Var}
    (hv : v ∈ s.modVars) : v ∈ s.usedVars := by
  induction s with
  | skip => cases hv
  | assign x e =>
    simp only [SeqCmd.modVars, List.mem_cons, List.not_mem_nil, or_false] at hv
    subst hv
    simp [SeqCmd.usedVars]
  | seq _ _ ih₁ ih₂ =>
    simp only [SeqCmd.modVars, List.mem_append] at hv
    simp only [SeqCmd.usedVars, List.mem_append]
    rcases hv with h₁ | h₂
    · exact Or.inl (ih₁ h₁)
    · exact Or.inr (ih₂ h₂)
  | ite _ _ _ ih₁ ih₂ =>
    simp only [SeqCmd.modVars, List.mem_append] at hv
    simp only [SeqCmd.usedVars, List.mem_append]
    rcases hv with h₁ | h₂
    · exact Or.inl (Or.inr (ih₁ h₁))
    · exact Or.inr (ih₂ h₂)
  | whileLoop _ _ ih =>
    simp only [SeqCmd.modVars] at hv
    simp only [SeqCmd.usedVars, List.mem_append]
    exact Or.inr (ih hv)

/-- Soundness of `GhostPCReach` back to `rawCobegin specs`: if `σ` is reachable via `GhostPCReach`
and every `pc ∈ pcs` has reached `1`, then there is an initial state `σ₀` satisfying `P` and a
complete terminating run `PStepStar (rawCobegin specs, σ₀) (.skip, σ')` with `AgreeOff pcs σ σ'`. -/
theorem ghostPCReach_to_rawCobegin_run {specs : List RawAtomicThread} {pcs : List Var} {P : Assn}
    (hf : FreshPCVars specs pcs) :
    ∀ {σ : State},
      GhostPCReach specs pcs P σ →
      ∃ (σ₀ : State) (ts_cur : List (AnnCmd × Assn)) (σ_cur : State),
        P σ₀ ∧
        PStepStar (rawCobegin specs, σ₀) (.cobegin ts_cur, σ_cur) ∧
        AgreeOff pcs σ σ_cur ∧
        ts_cur.length = specs.length ∧
        ∀ (k : Nat) (sp : RawAtomicThread) (pc : Var),
          specs[k]? = some sp → pcs[k]? = some pc →
          (σ pc = 0 → ts_cur[k]? = some (.await aTrue sp.guard sp.body, aTrue)) ∧
          (σ pc = 1 → ts_cur[k]? = some (.skip, aTrue)) := by
  intro σ hreach
  induction hreach with
  | @init σ_init hP hzero =>
    refine ⟨σ_init, specs.map (fun sp => (.await aTrue sp.guard sp.body, aTrue)), σ_init,
      hP, .refl _, agreeOff_refl pcs σ_init, by simp, ?_⟩
    intro k sp pc hsp hpc
    refine ⟨fun _ => ?_, fun h1 => ?_⟩
    · simp [List.getElem?_map, hsp]
    · have h0 : σ_init pc = 0 := hzero pc (List.mem_of_getElem? hpc)
      rw [h0] at h1
      cases h1
  | @step σ₁ σ₂ _ hstep ih =>
    obtain ⟨σ₀, ts_cur, σ_cur, hP₀, hrun, hag, hlen_cur, hmatch⟩ := ih
    cases hstep with
    | @fire k sp pc _ σ_body hsp hpc hpc0 hguard heval =>
      have hsp_mem : sp ∈ specs := List.mem_of_getElem? hsp
      have hpc_mem : pc ∈ pcs := List.mem_of_getElem? hpc
      have hdisj := hf.2.2 sp hsp_mem
      have htk : ts_cur[k]? = some (.await aTrue sp.guard sp.body, aTrue) :=
        (hmatch k sp pc hsp hpc).1 hpc0
      have hguard_cur : sp.guard.eval σ_cur = true :=
        (sp.guard.eval_congr_agreeOff hdisj.1 hag).symm.trans hguard
      obtain ⟨σ_cur', heval_cur, hag_body⟩ :=
        seqEval_erasesAuxSeq_project (erasesAuxSeq_self_of_disj hdisj.2) hag heval
      have hstep_cur : PStep (.cobegin ts_cur, σ_cur)
          (.cobegin (ts_cur.set k (.skip, aTrue)), σ_cur') :=
        .cobeginStep htk (.awaitStep hguard_cur heval_cur)
      refine ⟨σ₀, ts_cur.set k (.skip, aTrue), σ_cur', hP₀,
        pStepStar_trans hrun (pStepStar_single hstep_cur),
        agreeOff_update_left hpc_mem 1 hag_body,
        by simpa using hlen_cur, ?_⟩
      intro j spj pcj hspj hpcj
      by_cases hjk : j = k
      · subst hjk
        rw [hsp] at hspj; cases hspj
        rw [hpc] at hpcj; cases hpcj
        have hlt : j < ts_cur.length := (List.getElem?_eq_some_iff.mp htk).1
        refine ⟨fun h0 => ?_, fun _ => ?_⟩
        · simp [updateState] at h0
        · exact List.getElem?_set_self hlt
      · have hpc_ne : pcj ≠ pc :=
          nodup_getElem?_ne hf.2.1 hjk hpcj hpc
        have hpcj_pres : σ_body pcj = σ₁ pcj := by
          apply seqEval_preserves_unmodified heval
          intro hmod
          exact hdisj.2 pcj (seqCmd_modVars_subset_usedVars hmod) (List.mem_of_getElem? hpcj)
        have hval : updateState σ_body pc 1 pcj = σ₁ pcj := by
          rw [updateState_ne _ hpc_ne, hpcj_pres]
        rw [hval, List.getElem?_set_ne (Ne.symm hjk)]
        exact hmatch j spj pcj hspj hpcj

/-- **Flagship Theorem 3C — Relative Completeness of Owicki–Gries with Auxiliary Program
Counters (Owicki & Gries 1976, §5):**
For ANY parallel composition `rawCobegin specs` of atomic `await` threads and ANY assertions
`P, Q` independent of fresh auxiliary program-counter variables `pcs`, semantic partial
correctness `PartialCorrect P (rawCobegin specs) Q` implies syntactic derivability
`OGProof P (rawCobegin specs) Q`! -/
theorem og76_relative_completeness_atomic_cobegin
    {specs : List RawAtomicThread} {pcs : List Var} {P Q : Assn}
    (hf : FreshPCVars specs pcs)
    (hP : AssnIndepSet P pcs)
    (hQ : AssnIndepSet Q pcs)
    (hvalid : PartialCorrect P (rawCobegin specs) Q) :
    OGProof P (rawCobegin specs) Q := by
  cases hspecs : specs with
  | nil =>
    apply OGProof.cobeginEmpty
    intro σ hPσ
    exact hvalid σ σ hPσ (pStepStar_single (.cobeginJoin (fun _ ht => by simp [hspecs] at ht)))
  | cons sp0 rest0 =>
    let ts := ghostPCThreads (sp0 :: rest0) pcs P
    have hf' : FreshPCVars (sp0 :: rest0) pcs := hspecs ▸ hf
    have hvalid' : PartialCorrect P (rawCobegin (sp0 :: rest0)) Q := hspecs ▸ hvalid
    have hcobegin : OGProof (fun σ => P σ ∧ ∀ pc ∈ pcs, σ pc = 0) (.cobegin ts) Q := by
      refine .cobegin ?_ ?_ ?_ ?_
      · intro σ ⟨hPσ, hzero⟩
        rw [entryPreList_iff]
        intro t ht
        simp only [ts, ghostPCThreads, List.mem_map] at ht
        obtain ⟨⟨sp, pc⟩, hmem_zip, rfl⟩ := ht
        obtain ⟨k, _, hpc⟩ := mem_zip_iff_exists_idx.mp hmem_zip
        exact ⟨.init hPσ hzero, hzero pc (List.mem_of_getElem? hpc)⟩
      · intro t ht
        simp only [ts, ghostPCThreads, List.mem_map] at ht
        obtain ⟨⟨sp, pc⟩, hmem_zip, rfl⟩ := ht
        obtain ⟨k, hsp, hpc⟩ := mem_zip_iff_exists_idx.mp hmem_zip
        apply SeqOutline.await
        apply seqHoare_complete
        intro σ σ' ⟨⟨hreach, hpc0⟩, hguard⟩ heval
        obtain ⟨σ_body, hbody, rfl⟩ := seqEval_body_assign_pc.mp heval
        exact ⟨.step hreach (.fire hsp hpc hpc0 hguard hbody), by simp [updateState]⟩
      · intro i j ti tj hij hi hj
        simp only [ts, ghostPCThreads, List.getElem?_map] at hi hj
        cases hzi : ((sp0 :: rest0).zip pcs)[i]? with
        | none => rw [hzi] at hi; cases hi
        | some pi =>
          rw [hzi] at hi
          rcases pi with ⟨spi, pci⟩
          simp only [Option.map_some, Option.some.injEq] at hi
          subst hi
          cases hzj : ((sp0 :: rest0).zip pcs)[j]? with
          | none => rw [hzj] at hj; cases hj
          | some pj =>
            rw [hzj] at hj
            rcases pj with ⟨spj, pcj⟩
            simp only [Option.map_some, Option.some.injEq] at hj
            subst hj
            obtain ⟨hspi, hpci⟩ := getElem?_zip_eq.mp hzi
            obtain ⟨hspj, hpcj⟩ := getElem?_zip_eq.mp hzj
            have hpc_ne : pcj ≠ pci :=
              nodup_getElem?_ne hf'.2.1 (Ne.symm hij) hpcj hpci
            have hdisj_i := hf'.2.2 spi (List.mem_of_getElem? hspi)
            intro a ha R hR σ σ' hRσ hpre hstep
            simp only [actionsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
            subst ha
            cases hstep with
            | await hguard heval =>
              obtain ⟨σ_body, hbody, rfl⟩ := seqEval_body_assign_pc.mp heval
              have hreach' : GhostPCReach (sp0 :: rest0) pcs P (updateState σ_body pci 1) :=
                .step hpre.1 (.fire hspi hpci hpre.2 hguard hbody)
              have hpcj_pres : σ_body pcj = σ pcj := by
                apply seqEval_preserves_unmodified hbody
                intro hmod
                exact hdisj_i.2 pcj (seqCmd_modVars_subset_usedVars hmod)
                  (List.mem_of_getElem? hpcj)
              have hval : updateState σ_body pci 1 pcj = σ pcj := by
                rw [updateState_ne _ hpc_ne, hpcj_pres]
              simp only [assertionsOf, List.mem_cons, List.not_mem_nil, or_false] at hR
              rcases hR with rfl | rfl
              · exact ⟨hreach', by rw [hval]; exact hRσ.2⟩
              · exact ⟨hreach', by rw [hval]; exact hRσ.2⟩
      · intro σ hposts
        have hlen_pos : 0 < pcs.length := by rw [hf'.1]; simp
        have hpc0_eq : pcs[0]? = some (pcs[0]'hlen_pos) := List.getElem?_eq_getElem hlen_pos
        have hsp0_eq : (sp0 :: rest0)[0]? = some sp0 := rfl
        have hmem0 :
            (AnnCmd.await
                (fun s => GhostPCReach (sp0 :: rest0) pcs P s ∧ s (pcs[0]'hlen_pos) = 0)
                sp0.guard (.seq sp0.body (.assign (pcs[0]'hlen_pos) (.const 1))),
             fun s => GhostPCReach (sp0 :: rest0) pcs P s ∧ s (pcs[0]'hlen_pos) = 1) ∈ ts := by
          simp only [ts, ghostPCThreads, List.mem_map]
          refine ⟨(sp0, pcs[0]'hlen_pos), ?_, rfl⟩
          exact mem_zip_iff_exists_idx.mpr ⟨0, hsp0_eq, hpc0_eq⟩
        have hreach : GhostPCReach (sp0 :: rest0) pcs P σ := (hposts _ hmem0).1
        obtain ⟨σ₀, ts_cur, σ_cur, hP₀, hrun, hag, hlen_cur, hmatch⟩ :=
          ghostPCReach_to_rawCobegin_run hf' hreach
        have hall_skip : ∀ t ∈ ts_cur, t.1 = .skip := by
          intro t ht
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
          have hk_s : k < (sp0 :: rest0).length := by omega
          have hk_p : k < pcs.length := by rw [hf'.1]; exact hk_s
          have hspk : (sp0 :: rest0)[k]? = some (sp0 :: rest0)[k] := List.getElem?_eq_getElem hk_s
          have hpck : pcs[k]? = some pcs[k] := List.getElem?_eq_getElem hk_p
          have hmem_k :
              (AnnCmd.await (fun s => GhostPCReach (sp0 :: rest0) pcs P s ∧ s pcs[k] = 0)
                (sp0 :: rest0)[k].guard (.seq (sp0 :: rest0)[k].body (.assign pcs[k] (.const 1))),
               fun s => GhostPCReach (sp0 :: rest0) pcs P s ∧ s pcs[k] = 1) ∈ ts := by
            simp only [ts, ghostPCThreads, List.mem_map]
            exact ⟨((sp0 :: rest0)[k], pcs[k]), mem_zip_iff_exists_idx.mpr ⟨k, hspk, hpck⟩, rfl⟩
          have hpc1 : σ pcs[k] = 1 := (hposts _ hmem_k).2
          have htk := (hmatch k (sp0 :: rest0)[k] pcs[k] hspk hpck).2 hpc1
          have htk' : ts_cur[k]? = some ts_cur[k] := List.getElem?_eq_getElem hk
          rw [htk] at htk'
          have heq := Option.some.inj htk'
          rw [← heq]
        have hrun_end : PStepStar (rawCobegin (sp0 :: rest0), σ₀) (.skip, σ_cur) :=
          pStepStar_trans hrun (pStepStar_single (.cobeginJoin hall_skip))
        have hQcur : Q σ_cur := hvalid' σ₀ σ_cur hP₀ hrun_end
        exact (hQ σ σ_cur hag).mpr hQcur
    have hfull : OGProof P (initPCsCmd P [] pcs (.cobegin ts)) Q := by
      refine .conseq (P' := fun σ => P σ ∧ ∀ v ∈ ([] : List Var), σ v = 0)
        (fun σ hPσ => ⟨hPσ, fun _ h => by cases h⟩) ?_ (fun _ h => h)
      exact ogProof_initPCsCmd hP [] pcs (fun _ h => h) (by simpa using hcobegin)
    have her : ErasesAux pcs (initPCsCmd P [] pcs (.cobegin ts)) (rawCobegin (sp0 :: rest0)) :=
      erasesAux_initPCsCmd (fun _ h => h)
        (.cobegin (ghostPCThreads_erasesAux hf'.1 hf'.2.2))
    exact .auxVar her hP hQ hfull

/-! ## Section 5: Kernel-Checked Executable Interleaving Traces & Producer/Flag Sync -/

/-- Shared variable `data` (`varData = 3`) for the two-thread producer/flag benchmark. -/
abbrev varData : Var := 3

/-- Shared synchronization variable `flag` (`varFlag = 4`). -/
abbrev varFlag : Var := 4

/-- Consumer output variable `out` (`varOut = 5`). -/
abbrev varOut : Var := 5

/-- Producer thread: `⟨data := 42; flag := 1⟩` with precondition `flag = 0`. -/
def prodThread : AnnCmd :=
  .await (fun σ => σ varFlag = 0) .btrue
    (.seq (.assign varData (.const 42)) (.assign varFlag (.const 1)))

/-- Producer postcondition: `flag = 1 ∧ data = 42`. -/
def prodPost : Assn := fun σ => σ varFlag = 1 ∧ σ varData = 42

/-- Consumer precondition: `flag = 1 → data = 42`. -/
def consPre : Assn := fun σ => σ varFlag = 1 → σ varData = 42

/-- Consumer thread: `await flag = 1 do out := data end`. -/
def consThread : AnnCmd :=
  .await consPre (.eq (.var varFlag) (.const 1)) (.assign varOut (.var varData))

/-- Consumer postcondition: `out = 42`. -/
def consPost : Assn := fun σ => σ varOut = 42

/-- Two-thread producer/flag synchronization program. -/
def prodConsCmd : AnnCmd :=
  .cobegin [(prodThread, prodPost), (consThread, consPost)]

/-- Verified Owicki–Gries proof for two-thread producer/flag synchronization:
`{flag = 0} (⟨data := 42; flag := 1⟩ ‖ await flag = 1 do out := data end) {out = 42}`. -/
theorem og76_prodCons_proof :
    OGProof (fun σ => σ varFlag = 0) prodConsCmd consPost := by
  apply ogProof_of_cobegin_pair
  · intro σ hf0
    exact ⟨hf0, fun hf1 => by rw [hf0] at hf1; cases hf1⟩
  · apply SeqOutline.await
    apply seqHoare_complete
    intro σ σ' _ heval
    cases heval with
    | seq h₁ h₂ =>
      cases h₁; cases h₂
      simp [prodPost, updateState, AExpr.eval, varData, varFlag]
  · apply SeqOutline.await
    apply seqHoare_complete
    intro σ σ' ⟨himp, hguard⟩ heval
    cases heval
    simp only [aBExpr, BExpr.eval, AExpr.eval] at hguard
    have hfl : σ varFlag = 1 := of_decide_eq_true hguard
    simp only [consPost, updateState, AExpr.eval, ↓reduceIte]
    exact himp hfl
  · intro a ha R hR σ σ' hRσ _ hstep
    simp only [prodThread, actionsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    cases hstep with
    | await _ heval =>
      cases heval with
      | seq h₁ h₂ =>
        cases h₁; cases h₂
        simp only [consThread, assertionsOf, List.mem_cons, List.not_mem_nil, or_false] at hR
        rcases hR with rfl | rfl
        · intro _
          simp [updateState, AExpr.eval, varData, varFlag]
        · simpa [consPost, updateState, varData, varFlag, varOut] using hRσ
  · intro a ha R hR σ σ' hRσ _ hstep
    simp only [consThread, actionsOf, List.mem_cons, List.not_mem_nil, or_false] at ha
    subst ha
    cases hstep with
    | await _ heval =>
      cases heval
      simp only [prodThread, assertionsOf, List.mem_cons, List.not_mem_nil, or_false] at hR
      rcases hR with rfl | rfl
      · simpa [updateState, varFlag, varOut] using hRσ
      · simpa [prodPost, updateState, varData, varFlag, varOut] using hRσ
  · intro σ ⟨_, hout⟩
    exact hout

/-- Initial all-zero state for concrete executable interleaving witnesses. -/
def zeroState : State := fun _ => 0

/-- Evaluates a scheduled execution of `parIncErasedCobegin` and inspects `(isSkip, σ varX)`. -/
def runParIncSummary (sched : List StepChoice) : Option (Bool × Val) :=
  (execSchedule 10 sched parIncErasedCobegin zeroState).map fun p => (p.1.isSkip, p.2 varX)

/-- Evaluates a scheduled execution of `raceCmd` and inspects `(isSkip, σ varX)`. -/
def runRaceSummary (sched : List StepChoice) : Option (Bool × Val) :=
  (execSchedule 10 sched raceCmd zeroState).map fun p => (p.1.isSkip, p.2 varX)

/-- Evaluates a scheduled execution of `prodConsCmd` and inspects `(isSkip, flag, data, out)`. -/
def runProdConsSummary (sched : List StepChoice) : Option (Bool × Val × Val × Val) :=
  (execSchedule 10 sched prodConsCmd zeroState).map fun p =>
    (p.1.isSkip, p.2 varFlag, p.2 varData, p.2 varOut)

/-- Kernel-checked `decide` / `rfl` interleaving traces:
1. Both schedules of `⟨x := x + 1⟩ ‖ ⟨x := x + 1⟩` reach `x = 2`,
2. Schedule `[thread 0, thread 1, join]` of `x := 1 ‖ x := 2` reaches `x = 2`,
3. Schedule `[thread 1, thread 0, join]` of `x := 1 ‖ x := 2` reaches `x = 1`,
4. Consumer trying before producer blocks (`none`), while producer-then-consumer reaches
   `(flag = 1, data = 42, out = 42)`. -/
theorem og76_concrete_interleaving_traces :
    runParIncSummary [.thread 0 .localStep, .thread 1 .localStep, .localStep] = some (true, 2) ∧
    runParIncSummary [.thread 1 .localStep, .thread 0 .localStep, .localStep] = some (true, 2) ∧
    runRaceSummary [.thread 0 .localStep, .thread 1 .localStep, .localStep] = some (true, 2) ∧
    runRaceSummary [.thread 1 .localStep, .thread 0 .localStep, .localStep] = some (true, 1) ∧
    runProdConsSummary [.thread 1 .localStep] = none ∧
    runProdConsSummary [.thread 0 .localStep, .thread 1 .localStep, .localStep] =
      some (true, 1, 42, 42) := by
  decide

end PNP.OG76AuxVarAndCompletenessTheorem
