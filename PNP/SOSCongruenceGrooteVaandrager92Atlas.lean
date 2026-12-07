/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GV92SOSSignatureRuleCore
import PNP.GV92TyftStratifiedModelCore
import PNP.GV92BisimCongruenceTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.AlternationCKS81Atlas
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Structured Operational Semantics and Bisimulation as a Congruence (Groote & Vaandrager 1992): Atlas

This capstone bundles the formalization of Jan Friso Groote and Frits Vaandrager, *"Structured
operational semantics and bisimulation as a congruence"*, *Information and Computation*
**100**(2):202–260 (October 1992), `doi:10.1016/0890-5401(92)90013-6` (preliminary version
ICALP 1989), developed across:

* `PNP.GV92SOSSignatureRuleCore` (algebraic signatures `Sig`, open/closed terms `Term`/`CTerm`,
  substitution algebra, Transition System Specifications `TSS`, inductive proof-tree transition
  relation `TSSStep` and height stratification `TSSStepN`, coinductive strong bisimilarity `Bisim`,
  and operator congruence `IsCongruence`),
* `PNP.GV92TyftStratifiedModelCore` (`tyft`/`tyxt` rule formats, computable validators
  `isTyftRuleB`/`isRankedWellFoundedB`, variable dependency graph `RuleDep`, well-foundedness
  `WellFoundedRule`, Groote–Vaandrager `tyxt`-elimination `elimTyxt`, and the congruence closure
  `BisimCong`), and
* `PNP.GV92BisimCongruenceTheorem` (Flagship Theorem 1: Groote–Vaandrager Congruence Meta-Theorem;
  Flagship Theorem 2: one-line congruence for CCS + Sequential Composition combinators with
  executable `rfl`/`decide` witnesses; Flagship Theorem 3: lookahead, non-linear, and circular
  premise sharpness counterexamples),

and constructs five genuine structural bridges to published modules of this repository:

1. **Bridge to `PNP.FiniteAutomata`.** Realizes every compiled DFA `compile words` as a
   well-founded `tyft` TSS `dfaTSS words` (obtaining operator congruence in one line from Flagship
   Theorem 1) and proves the exact Myhill–Nerode characterization: two DFA states are strongly
   bisimilar in `dfaTSS words` iff they recognize identical residual languages, and start-state
   acceptance observations match `compile_accepts` / `decideWord_iff`.
2. **Bridge to `PNP.ComputablePeanoProof`.** Embeds computable Tait/LK2 Peano proof verification
   `checkProofPeanoNat` into a well-founded `tyft` TSS `peanoTSS` (one-line congruence), proving
   exact correspondence between derivable SOS transitions and `Bootstrapping.Proof Peano d φ`
   (including specialization to `FiniteObstruction.badCode m` at `13 = ⌜⊥⌝`) and characterizing
   strong bisimilarity as logical equivalence of proofhood.
3. **Bridge to `PNP.AlternationCKS81Atlas` / `PNP.CKSAlternatingTMCore`.** Realizes every
   configuration-graph alternating Turing machine `M : ATM C` as a well-founded `tyft` TSS
   `atmTSS M` (one-line congruence), proves that strong bisimilarity in `atmTSS M` preserves
   depth-bounded alternating game-tree evaluation `M.eval t` at every depth `t`, and instantiates
   this theorem on `AlternationCKS81Atlas.qbfATM` (`qbfATM_halts`, `qbfWord_eq_qbfATM`).
4. **Bridge to `PNP.SelfReduciblePSPACE`.** Models any `BoundedQBFCandidate` alongside ground-truth
   `evalQBF` inside a well-founded `tyft` TSS `qbfTSS run` (one-line congruence), proves that
   passing every 3-call Bellman local self-reduction test (`qbfLocalTest`) is equivalent to
   universal strong bisimilarity between candidate and ground-truth terms, and separates
   `spoofTrue` from truth on `.falsum`.
5. **Bridge to `PNP.GrandBarrierSynthesis`.** Realizes direct SAT (`FiniteSearch.sat`) and
   active-variable SAT (`WhiteBoxTableauDiagonal.satActiveVars`) inside a well-founded `tyft` TSS
   `satObsTSS` (one-line congruence), proves universal strong bisimilarity between direct and
   active-variable formula observers via `unconditional_constructive_separations_choice_free.1`,
   and certifies transitions and length bounds on every padded tautology `tautFormula N₀`.

## Prior Art and Scope Caveats

* Prior art: Plotkin (1981 SOS), De Simone (1985), Bloom–Istrail–Meyer (1988/1995 GSOS),
  Groote & Vaandrager (1992 `tyft`/`tyxt`), Groote (1993 `ntyft`/`ntyxt`), Fokkink (1994/1996
  tree-rule reduction), Aceto–Fokkink–Verhoef (2001), and prior Coq, Isabelle/HOL, and Lean SOS
  meta-theory formalizations.
* Scope: this formalization treats positive single-sorted first-order SOS rules with finitary
  premise lists (`List (TransFormula S Act V)`) and strong bisimilarity; it does not formalize
  negative premises (`ntyft`/`ntyxt` stratification, Groote 1993), infinitary premise index sets,
  or weak/branching bisimilarity congruence formats.
-/

namespace PNP.SOSCongruenceGrooteVaandrager92Atlas

open PNP.GV92SOSSignatureRuleCore
open PNP.GV92TyftStratifiedModelCore
open PNP.GV92BisimCongruenceTheorem

/-! ## Shared Helpers for Well-Founded `tyft` Nullary + Binary Choice TSSs -/

/-- Generic helper certifying that a premise-free rule with a nullary operator conclusion is a
well-founded `tyft` rule. -/
private theorem nullary_axiom_wf_tyft {S : Sig} {Act : Type}
    (op : S.Op) (hop : S.arity op = 0) (a : Act) (dst : Term S Nat) :
    let r : Rule S Act Nat := ⟨[], ⟨.app op (fun i => Fin.elim0 (hop ▸ i)), a, dst⟩⟩
    IsTyftRule r ∧ WellFoundedRule r := by
  intro r
  refine ⟨⟨?_, (fun _ hf => nomatch hf), (fun i _ _ _ _ => Fin.elim0 i),
    (fun _ hf _ _ => nomatch hf)⟩, wellFoundedRule_nil r rfl⟩
  refine ⟨op, fun i => Fin.elim0 (hop ▸ i), fun i _ _ => Fin.elim0 (hop ▸ i), ?_⟩
  apply congrArg (Term.app (S := S) op)
  funext i
  exact Fin.elim0 (hop ▸ i)

/-- Generic helper certifying that left/right binary choice rules over a binary operator `op`
(`S.arity op = 2`) with source variables `0, 1` and premise target `2` are well-founded `tyft`. -/
private theorem choice_rules_wf_tyft {S : Sig} {Act : Type}
    (op : S.Op) (hop : S.arity op = 2) (a : Act) :
    let src : Term S Nat := .app op (fun i => if i.val = 0 then .var 0 else .var 1)
    let rL : Rule S Act Nat := ⟨[⟨.var 0, a, .var 2⟩], ⟨src, a, .var 2⟩⟩
    let rR : Rule S Act Nat := ⟨[⟨.var 1, a, .var 2⟩], ⟨src, a, .var 2⟩⟩
    (IsTyftRule rL ∧ WellFoundedRule rL) ∧ (IsTyftRule rR ∧ WellFoundedRule rR) := by
  intro src rL rR
  have hconc : IsTyftConclusion ⟨src, a, .var 2⟩ := by
    refine ⟨op, fun i => if i.val = 0 then 0 else 1, ?_, ?_⟩
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hi2 : i < 2 := hop ▸ hi
      have hj2 : j < 2 := hop ▸ hj
      match i, hi2, j, hj2 with
      | 0, _, 0, _ => rfl
      | 1, _, 1, _ => rfl
      | 0, _, 1, _ => simp at hij
      | 1, _, 0, _ => simp at hij
    · apply congrArg (Term.app (S := S) op)
      funext i
      by_cases hi : i.val = 0 <;> simp [hi]
  have hnot2 : ¬ src.HasVar 2 := by
    rintro ⟨i, hi⟩
    dsimp only [src] at hi
    split at hi <;> cases hi
  refine ⟨⟨⟨hconc, ?_, ?_, ?_⟩, ?_⟩, ⟨⟨hconc, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro f hf; simp only [rL, List.mem_singleton] at hf; subst hf; exact ⟨2, rfl⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ _ _ _
    simp only [rL, List.length_singleton] at hi hj
    exact Fin.ext (show i = j by omega)
  · intro f hf y hy
    simp only [rL, List.mem_singleton] at hf; subst hf
    cases Term.var.inj hy
    exact hnot2
  · apply wellFoundedRule_of_rank rL id
    intro u v ⟨f, hf, hu, hdst⟩
    simp only [rL, List.mem_singleton] at hf; subst hf
    cases hu; cases Term.var.inj hdst; decide
  · intro f hf; simp only [rR, List.mem_singleton] at hf; subst hf; exact ⟨2, rfl⟩
  · intro ⟨i, hi⟩ ⟨j, hj⟩ _ _ _
    simp only [rR, List.length_singleton] at hi hj
    exact Fin.ext (show i = j by omega)
  · intro f hf y hy
    simp only [rR, List.mem_singleton] at hf; subst hf
    cases Term.var.inj hy
    exact hnot2
  · apply wellFoundedRule_of_rank rR id
    intro u v ⟨f, hf, hu, hdst⟩
    simp only [rR, List.mem_singleton] at hf; subst hf
    cases hu; cases Term.var.inj hdst; decide

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Operator symbols for the SOS realization of a compiled finite-word DFA
`PNP.FiniteAutomata.compile words`: nullary automaton states plus binary algebraic choice. -/
inductive DFAOp (words : List (List Bool)) : Type where
  -- Nullary state constant representing a DFA state `s : ListState words`.
  | state : PNP.FiniteAutomata.ListState words → DFAOp words
  -- Binary nondeterministic choice combinator `P + Q`.
  | choice : DFAOp words

/-- Algebraic signature of the compiled DFA TSS. -/
def dfaSig (words : List (List Bool)) : Sig where
  Op := DFAOp words
  arity
    | .state _ => 0
    | .choice => 2

/-- Closed or open term denoting DFA state `s`. -/
def dfaStateTerm {words : List (List Bool)} {V : Type}
    (s : PNP.FiniteAutomata.ListState words) : Term (dfaSig words) V :=
  .app (.state s) Fin.elim0

/-- Binary choice combinator over `dfaSig words`. -/
def dfaChoiceTerm {words : List (List Bool)} {V : Type}
    (p q : Term (dfaSig words) V) : Term (dfaSig words) V :=
  .app .choice (fun i => if i.val = 0 then p else q)

/-- Input-transition axiom `state s —some b→ state (step s b)` for `compile words`. -/
def dfaRuleStep (words : List (List Bool)) (s : PNP.FiniteAutomata.ListState words) (b : Bool) :
    Rule (dfaSig words) (Option Bool) Nat where
  premises := []
  conclusion := ⟨dfaStateTerm s, some b, dfaStateTerm ((PNP.FiniteAutomata.compile words).step s b)⟩

/-- Acceptance-observation axiom `state s —none→ state s` (enabled when `acceptState words s = true`). -/
def dfaRuleAcc (words : List (List Bool)) (s : PNP.FiniteAutomata.ListState words) :
    Rule (dfaSig words) (Option Bool) Nat where
  premises := []
  conclusion := ⟨dfaStateTerm s, none, dfaStateTerm s⟩

/-- Left choice rule for `dfaTSS words`. -/
def dfaRuleChoiceL (words : List (List Bool)) (a : Option Bool) :
    Rule (dfaSig words) (Option Bool) Nat where
  premises := [⟨.var 0, a, .var 2⟩]
  conclusion := ⟨dfaChoiceTerm (.var 0) (.var 1), a, .var 2⟩

/-- Right choice rule for `dfaTSS words`. -/
def dfaRuleChoiceR (words : List (List Bool)) (a : Option Bool) :
    Rule (dfaSig words) (Option Bool) Nat where
  premises := [⟨.var 1, a, .var 2⟩]
  conclusion := ⟨dfaChoiceTerm (.var 0) (.var 1), a, .var 2⟩

/-- Well-founded `tyft` Transition System Specification realizing `PNP.FiniteAutomata.compile words`
together with binary nondeterministic choice. -/
def dfaTSS (words : List (List Bool)) : TSS (dfaSig words) (Option Bool) Nat where
  rules r :=
    (∃ s b, r = dfaRuleStep words s b) ∨
    (∃ s, PNP.FiniteAutomata.acceptState words s = true ∧ r = dfaRuleAcc words s) ∨
    (∃ a, r = dfaRuleChoiceL words a) ∨
    (∃ a, r = dfaRuleChoiceR words a)

/-- `dfaTSS words` is a well-founded `tyft`/`tyxt` TSS. -/
theorem dfaTSS_isWellFoundedTyftTyxt (words : List (List Bool)) :
    IsWellFoundedTyftTyxtTSS (dfaTSS words) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rcases hr with ⟨s, b, rfl⟩ | ⟨s, _, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inl (nullary_axiom_wf_tyft (S := dfaSig words) (.state s) rfl (some b) _).1
    · exact Or.inl (nullary_axiom_wf_tyft (S := dfaSig words) (.state s) rfl none _).1
    · exact Or.inl (choice_rules_wf_tyft (S := dfaSig words) .choice rfl a).1.1
    · exact Or.inl (choice_rules_wf_tyft (S := dfaSig words) .choice rfl a).2.1
  · rcases hr with ⟨s, b, rfl⟩ | ⟨s, _, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (nullary_axiom_wf_tyft (S := dfaSig words) (.state s) rfl (some b) _).2
    · exact (nullary_axiom_wf_tyft (S := dfaSig words) (.state s) rfl none _).2
    · exact (choice_rules_wf_tyft (S := dfaSig words) .choice rfl a).1.2
    · exact (choice_rules_wf_tyft (S := dfaSig words) .choice rfl a).2.2

/-- **One-Line Congruence for Compiled DFAs:** Strong bisimilarity on `dfaTSS words` is a
congruence for all operators (in particular binary choice) directly from Flagship Theorem 1. -/
theorem dfaTSS_isCongruence (words : List (List Bool)) : IsCongruence (dfaTSS words) :=
  groote_vaandrager_congruence_theorem (dfaTSS_isWellFoundedTyftTyxt words)

/-- Helper: ground evaluation of a nullary `dfaStateTerm s` returns `dfaStateTerm s`. -/
private theorem eval_dfaStateTerm {words : List (List Bool)}
    (σ : Nat → CTerm (dfaSig words)) (s : PNP.FiniteAutomata.ListState words) :
    Term.eval σ (dfaStateTerm s : Term (dfaSig words) Nat) = dfaStateTerm s :=
  congrArg (Term.app (S := dfaSig words) (.state s)) (funext fun i => Fin.elim0 i)

/-- Exact characterization of symbol-reading transitions `some b` from a DFA state term. -/
theorem dfaTSS_step_some_iff (words : List (List Bool))
    (s : PNP.FiniteAutomata.ListState words) (b : Bool) (q : CTerm (dfaSig words)) :
    TSSStep (dfaTSS words) (dfaStateTerm s) (some b) q ↔
      q = dfaStateTerm ((PNP.FiniteAutomata.compile words).step s b) := by
  constructor
  · intro h
    generalize hsrc : (dfaStateTerm s : CTerm (dfaSig words)) = p at h
    generalize hact : (some b : Option Bool) = a at h
    cases h with
    | rule r hr σ _ =>
      rcases hr with ⟨s', b', rfl⟩ | ⟨s', _, rfl⟩ | ⟨a', rfl⟩ | ⟨a', rfl⟩
      · have hs : s = s' := by
          have hop := (Term.app.inj hsrc).1
          cases hop; rfl
        have hb : b = b' := Option.some.inj hact
        subst hs; subst hb
        exact eval_dfaStateTerm σ _
      · cases hact
      · cases hsrc
      · cases hsrc
  · rintro rfl
    have h := TSSStep.rule (T := dfaTSS words) (dfaRuleStep words s b)
      (Or.inl ⟨s, b, rfl⟩) (fun _ => dfaStateTerm s) (fun _ h => nomatch h)
    change TSSStep (dfaTSS words) (Term.eval _ (dfaStateTerm s)) (some b)
      (Term.eval _ (dfaStateTerm ((PNP.FiniteAutomata.compile words).step s b))) at h
    rwa [eval_dfaStateTerm, eval_dfaStateTerm] at h

/-- Exact characterization of acceptance observations `none` from a DFA state term. -/
theorem dfaTSS_step_none_iff (words : List (List Bool))
    (s : PNP.FiniteAutomata.ListState words) (q : CTerm (dfaSig words)) :
    TSSStep (dfaTSS words) (dfaStateTerm s) none q ↔
      s ∈ (PNP.FiniteAutomata.compile words).accept ∧ q = dfaStateTerm s := by
  constructor
  · intro h
    generalize hsrc : (dfaStateTerm s : CTerm (dfaSig words)) = p at h
    generalize hact : (none : Option Bool) = a at h
    cases h with
    | rule r hr σ _ =>
      rcases hr with ⟨s', b', rfl⟩ | ⟨s', hacc, rfl⟩ | ⟨a', rfl⟩ | ⟨a', rfl⟩
      · cases hact
      · have hs : s = s' := by
          have hop := (Term.app.inj hsrc).1
          cases hop; rfl
        subst hs
        exact ⟨(PNP.FiniteAutomata.acceptState_iff words s).mp hacc, rfl⟩
      · cases hsrc
      · cases hsrc
  · rintro ⟨hacc, rfl⟩
    have haccB : PNP.FiniteAutomata.acceptState words s = true :=
      (PNP.FiniteAutomata.acceptState_iff words s).mpr hacc
    have h := TSSStep.rule (T := dfaTSS words) (dfaRuleAcc words s)
      (Or.inr (Or.inl ⟨s, haccB, rfl⟩)) (fun _ => dfaStateTerm s) (fun _ h => nomatch h)
    change TSSStep (dfaTSS words) (Term.eval _ (dfaStateTerm s)) none
      (Term.eval _ (dfaStateTerm s)) at h
    rwa [eval_dfaStateTerm] at h

/-- **Bridge Theorem 1 (Myhill–Nerode ⇔ Strong Bisimilarity for Compiled DFAs):**
Two states `s₁, s₂` of `PNP.FiniteAutomata.compile words` are strongly bisimilar in `dfaTSS words`
if and only if they accept the exact same residual language (`evalFrom s₁ w ∈ accept ↔
evalFrom s₂ w ∈ accept` for all binary words `w`). -/
theorem dfaTSS_bisim_iff_myhill_nerode (words : List (List Bool))
    (s₁ s₂ : PNP.FiniteAutomata.ListState words) :
    Bisim (dfaTSS words) (dfaStateTerm s₁) (dfaStateTerm s₂) ↔
      ∀ w : List Bool,
        (PNP.FiniteAutomata.compile words).evalFrom s₁ w ∈ (PNP.FiniteAutomata.compile words).accept ↔
        (PNP.FiniteAutomata.compile words).evalFrom s₂ w ∈ (PNP.FiniteAutomata.compile words).accept := by
  constructor
  · intro hbis w
    induction w generalizing s₁ s₂ with
    | nil =>
      simp only [DFA.evalFrom_nil]
      constructor
      · intro h1
        have hstep1 : TSSStep (dfaTSS words) (dfaStateTerm s₁) none (dfaStateTerm s₁) :=
          (dfaTSS_step_none_iff words s₁ _).mpr ⟨h1, rfl⟩
        rcases (isBisimulation_bisim (dfaTSS words)).forth hbis hstep1 with ⟨q', hq', _⟩
        exact ((dfaTSS_step_none_iff words s₂ q').mp hq').1
      · intro h2
        have hstep2 : TSSStep (dfaTSS words) (dfaStateTerm s₂) none (dfaStateTerm s₂) :=
          (dfaTSS_step_none_iff words s₂ _).mpr ⟨h2, rfl⟩
        rcases (isBisimulation_bisim (dfaTSS words)).back hbis hstep2 with ⟨p', hp', _⟩
        exact ((dfaTSS_step_none_iff words s₁ p').mp hp').1
    | cons b bs ih =>
      simp only [DFA.evalFrom_cons]
      have hstep1 : TSSStep (dfaTSS words) (dfaStateTerm s₁) (some b)
          (dfaStateTerm ((PNP.FiniteAutomata.compile words).step s₁ b)) :=
        (dfaTSS_step_some_iff words s₁ b _).mpr rfl
      rcases (isBisimulation_bisim (dfaTSS words)).forth hbis hstep1 with ⟨q', hq', hbis'⟩
      have hqeq : q' = dfaStateTerm ((PNP.FiniteAutomata.compile words).step s₂ b) :=
        (dfaTSS_step_some_iff words s₂ b q').mp hq'
      subst hqeq
      exact ih _ _ hbis'
  · intro hequiv
    let R : CTerm (dfaSig words) → CTerm (dfaSig words) → Prop := fun p q =>
      ∃ t₁ t₂ : PNP.FiniteAutomata.ListState words,
        p = dfaStateTerm t₁ ∧ q = dfaStateTerm t₂ ∧
        ∀ w : List Bool,
          (PNP.FiniteAutomata.compile words).evalFrom t₁ w ∈ (PNP.FiniteAutomata.compile words).accept ↔
          (PNP.FiniteAutomata.compile words).evalFrom t₂ w ∈ (PNP.FiniteAutomata.compile words).accept
    refine ⟨R, ⟨?_, ?_⟩, ⟨s₁, s₂, rfl, rfl, hequiv⟩⟩
    · rintro p q a p' ⟨t₁, t₂, rfl, rfl, hres⟩ hstep
      cases a with
      | none =>
        rcases (dfaTSS_step_none_iff words t₁ p').mp hstep with ⟨hacc1, rfl⟩
        have hacc2 : t₂ ∈ (PNP.FiniteAutomata.compile words).accept := (hres []).mp hacc1
        exact ⟨dfaStateTerm t₂, (dfaTSS_step_none_iff words t₂ _).mpr ⟨hacc2, rfl⟩,
          ⟨t₁, t₂, rfl, rfl, hres⟩⟩
      | some b =>
        have hp' : p' = dfaStateTerm ((PNP.FiniteAutomata.compile words).step t₁ b) :=
          (dfaTSS_step_some_iff words t₁ b p').mp hstep
        subst hp'
        refine ⟨dfaStateTerm ((PNP.FiniteAutomata.compile words).step t₂ b),
          (dfaTSS_step_some_iff words t₂ b _).mpr rfl,
          ⟨_, _, rfl, rfl, fun w => by simpa [DFA.evalFrom_cons] using hres (b :: w)⟩⟩
    · rintro p q a q' ⟨t₁, t₂, rfl, rfl, hres⟩ hstep
      cases a with
      | none =>
        rcases (dfaTSS_step_none_iff words t₂ q').mp hstep with ⟨hacc2, rfl⟩
        have hacc1 : t₁ ∈ (PNP.FiniteAutomata.compile words).accept := (hres []).mpr hacc2
        exact ⟨dfaStateTerm t₁, (dfaTSS_step_none_iff words t₁ _).mpr ⟨hacc1, rfl⟩,
          ⟨t₁, t₂, rfl, rfl, hres⟩⟩
      | some b =>
        have hq' : q' = dfaStateTerm ((PNP.FiniteAutomata.compile words).step t₂ b) :=
          (dfaTSS_step_some_iff words t₂ b q').mp hstep
        subst hq'
        refine ⟨dfaStateTerm ((PNP.FiniteAutomata.compile words).step t₁ b),
          (dfaTSS_step_some_iff words t₁ b _).mpr rfl,
          ⟨_, _, rfl, rfl, fun w => by simpa [DFA.evalFrom_cons] using hres (b :: w)⟩⟩

/-- Start-state acceptance observation in `dfaTSS words` agrees exactly with
`PNP.FiniteAutomata.compile_accepts` and `PNP.FiniteAutomata.decideWord`. -/
theorem dfaTSS_eval_accepts_iff (words : List (List Bool)) (w : List Bool) :
    (∃ q, TSSStep (dfaTSS words) (dfaStateTerm ((PNP.FiniteAutomata.compile words).eval w)) none q) ↔
      w ∈ (PNP.FiniteAutomata.compile words).accepts := by
  constructor
  · rintro ⟨q, hq⟩
    exact ((dfaTSS_step_none_iff words _ q).mp hq).1
  · intro hacc
    exact ⟨_, (dfaTSS_step_none_iff words _ _).mpr ⟨hacc, rfl⟩⟩

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Operator symbols for the Peano proof-verification SOS specification. -/
inductive PeanoOp : Type where
  -- Nullary term representing a candidate `(derivationCode, formulaCode)` pair.
  | pair : Nat → Nat → PeanoOp
  -- Nullary terminal state reached upon verified proof acceptance.
  | ok : PeanoOp
  -- Binary nondeterministic choice combinator.
  | choice : PeanoOp
  deriving DecidableEq, Repr

/-- Algebraic signature for `peanoTSS`. -/
def peanoSig : Sig where
  Op := PeanoOp
  arity
    | .pair _ _ => 0
    | .ok => 0
    | .choice => 2

/-- Nullary term representing Peano proof candidate `(d, φ)`. -/
def peanoPairTerm {V : Type} (d φ : Nat) : Term peanoSig V := .app (.pair d φ) Fin.elim0

/-- Nullary terminal state `ok`. -/
def peanoOkTerm {V : Type} : Term peanoSig V := .app .ok Fin.elim0

/-- Binary choice term in `peanoSig`. -/
def peanoChoiceTerm {V : Type} (p q : Term peanoSig V) : Term peanoSig V :=
  .app .choice (fun i => if i.val = 0 then p else q)

/-- Verified Peano proof-step axiom: `pair d φ —()→ ok` (enabled iff `checkProofPeanoNat d φ = true`). -/
def peanoRuleVerify (d φ : Nat) : Rule peanoSig Unit Nat where
  premises := []
  conclusion := ⟨peanoPairTerm d φ, (), peanoOkTerm⟩

/-- Left choice rule for `peanoTSS`. -/
def peanoRuleChoiceL : Rule peanoSig Unit Nat where
  premises := [⟨.var 0, (), .var 2⟩]
  conclusion := ⟨peanoChoiceTerm (.var 0) (.var 1), (), .var 2⟩

/-- Right choice rule for `peanoTSS`. -/
def peanoRuleChoiceR : Rule peanoSig Unit Nat where
  premises := [⟨.var 1, (), .var 2⟩]
  conclusion := ⟨peanoChoiceTerm (.var 0) (.var 1), (), .var 2⟩

/-- Well-founded `tyft` TSS realizing `PNP.ComputablePeanoProof.checkProofPeanoNat`. -/
def peanoTSS : TSS peanoSig Unit Nat where
  rules r :=
    (∃ d φ, PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true ∧ r = peanoRuleVerify d φ) ∨
    r = peanoRuleChoiceL ∨
    r = peanoRuleChoiceR

/-- `peanoTSS` is a well-founded `tyft`/`tyxt` TSS. -/
theorem peanoTSS_isWellFoundedTyftTyxt : IsWellFoundedTyftTyxtTSS peanoTSS := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rcases hr with ⟨d, φ, _, rfl⟩ | rfl | rfl
    · exact Or.inl (nullary_axiom_wf_tyft (S := peanoSig) (.pair d φ) rfl () _).1
    · exact Or.inl (choice_rules_wf_tyft (S := peanoSig) .choice rfl ()).1.1
    · exact Or.inl (choice_rules_wf_tyft (S := peanoSig) .choice rfl ()).2.1
  · rcases hr with ⟨d, φ, _, rfl⟩ | rfl | rfl
    · exact (nullary_axiom_wf_tyft (S := peanoSig) (.pair d φ) rfl () _).2
    · exact (choice_rules_wf_tyft (S := peanoSig) .choice rfl ()).1.2
    · exact (choice_rules_wf_tyft (S := peanoSig) .choice rfl ()).2.2

/-- **One-Line Congruence for `peanoTSS`:** Strong bisimilarity on Peano proof-verification terms
is a congruence for all operators directly from Flagship Theorem 1. -/
theorem peanoTSS_isCongruence : IsCongruence peanoTSS :=
  groote_vaandrager_congruence_theorem peanoTSS_isWellFoundedTyftTyxt

/-- Helper: `peanoPairTerm` and `peanoOkTerm` evaluate to themselves under any substitution. -/
private theorem eval_peano_nullary (σ : Nat → CTerm peanoSig) (d φ : Nat) :
    Term.eval σ (peanoPairTerm d φ : Term peanoSig Nat) = peanoPairTerm d φ ∧
    Term.eval σ (peanoOkTerm : Term peanoSig Nat) = peanoOkTerm :=
  ⟨congrArg (Term.app (S := peanoSig) (.pair d φ)) (funext fun i => Fin.elim0 i),
    congrArg (Term.app (S := peanoSig) .ok) (funext fun i => Fin.elim0 i)⟩

/-- Helper: `peanoOkTerm` has no outgoing transitions in `peanoTSS`. -/
private theorem peanoOk_deadlock (a : Unit) (q : CTerm peanoSig) :
    ¬ TSSStep peanoTSS peanoOkTerm a q := by
  intro h
  generalize hsrc : (peanoOkTerm : CTerm peanoSig) = p at h
  cases h with
  | rule r hr _ _ =>
    rcases hr with ⟨_, _, _, rfl⟩ | rfl | rfl <;> cases hsrc

/-- Exact step characterization for `peanoPairTerm d φ` in `peanoTSS`. -/
theorem peanoTSS_pair_step_iff (d φ : Nat) (q : CTerm peanoSig) :
    TSSStep peanoTSS (peanoPairTerm d φ) () q ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ ∧
      q = peanoOkTerm := by
  rw [← PNP.ComputablePeanoProof.checkProofPeanoNat_iff]
  constructor
  · intro h
    generalize hsrc : (peanoPairTerm d φ : CTerm peanoSig) = p at h
    cases h with
    | rule r hr σ _ =>
      rcases hr with ⟨d', φ', hchk, rfl⟩ | rfl | rfl
      · have hop := (Term.app.inj hsrc).1
        cases hop
        exact ⟨hchk, (eval_peano_nullary σ d φ).2⟩
      · cases hsrc
      · cases hsrc
  · rintro ⟨hchk, rfl⟩
    have h := TSSStep.rule (T := peanoTSS) (peanoRuleVerify d φ)
      (Or.inl ⟨d, φ, hchk, rfl⟩) (fun _ => peanoOkTerm) (fun _ h => nomatch h)
    have hev := eval_peano_nullary (fun _ => peanoOkTerm) d φ
    change TSSStep peanoTSS (Term.eval _ (peanoPairTerm d φ)) () (Term.eval _ peanoOkTerm) at h
    rwa [hev.1, hev.2] at h

/-- **Bridge Theorem 2 (Peano Proofhood & `badCode` via `peanoTSS`):**
Transition derivability at `peanoPairTerm d φ` coincides with `Bootstrapping.Proof Peano d φ`,
specializes at `13 = ⌜⊥⌝` to `FiniteObstruction.badCode m`, and strong bisimilarity between two
proof-check terms coincides with logical equivalence of Peano proofhood. -/
theorem peanoTSS_proof_and_bisim_bridge (d₁ φ₁ d₂ φ₂ m : Nat) :
    (TSSStep peanoTSS (peanoPairTerm d₁ φ₁) () peanoOkTerm ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d₁ φ₁) ∧
    (TSSStep peanoTSS (peanoPairTerm m 13) () peanoOkTerm ↔
      PNP.FiniteObstruction.badCode m) ∧
    (Bisim peanoTSS (peanoPairTerm d₁ φ₁) (peanoPairTerm d₂ φ₂) ↔
      (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d₁ φ₁ ↔
       FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d₂ φ₂)) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using peanoTSS_pair_step_iff d₁ φ₁ peanoOkTerm
  · rw [peanoTSS_pair_step_iff]
    simp only [and_true, ← PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
      PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff]
  · constructor
    · intro hbis
      constructor
      · intro hp1
        have hstep1 := (peanoTSS_pair_step_iff d₁ φ₁ peanoOkTerm).mpr ⟨hp1, rfl⟩
        rcases (isBisimulation_bisim peanoTSS).forth hbis hstep1 with ⟨q', hq', _⟩
        exact ((peanoTSS_pair_step_iff d₂ φ₂ q').mp hq').1
      · intro hp2
        have hstep2 := (peanoTSS_pair_step_iff d₂ φ₂ peanoOkTerm).mpr ⟨hp2, rfl⟩
        rcases (isBisimulation_bisim peanoTSS).back hbis hstep2 with ⟨p', hp', _⟩
        exact ((peanoTSS_pair_step_iff d₁ φ₁ p').mp hp').1
    · intro hiff
      refine ⟨fun x y => x = y ∨ (x = peanoPairTerm d₁ φ₁ ∧ y = peanoPairTerm d₂ φ₂),
        ⟨?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
      · rintro x y u x' (rfl | ⟨rfl, rfl⟩) hstep
        · exact ⟨x', hstep, Or.inl rfl⟩
        · cases u
          rcases (peanoTSS_pair_step_iff d₁ φ₁ x').mp hstep with ⟨hp1, rfl⟩
          exact ⟨peanoOkTerm, (peanoTSS_pair_step_iff d₂ φ₂ _).mpr ⟨hiff.mp hp1, rfl⟩, Or.inl rfl⟩
      · rintro x y u y' (rfl | ⟨rfl, rfl⟩) hstep
        · exact ⟨y', hstep, Or.inl rfl⟩
        · cases u
          rcases (peanoTSS_pair_step_iff d₂ φ₂ y').mp hstep with ⟨hp2, rfl⟩
          exact ⟨peanoOkTerm, (peanoTSS_pair_step_iff d₁ φ₁ _).mpr ⟨hiff.mpr hp2, rfl⟩, Or.inl rfl⟩

/-! ## Section 3: Bridge to `PNP.AlternationCKS81Atlas` (`CKSAlternatingTMCore.ATM`) -/

/-- Operator symbols realizing an arbitrary configuration-graph alternating machine `M : ATM C`
together with binary nondeterministic choice. -/
inductive ATMOp (C : Type) : Type where
  -- Nullary configuration constant `cfg c`.
  | cfg : C → ATMOp C
  -- Binary choice combinator.
  | choice : ATMOp C

/-- Algebraic signature for `atmTSS M`. -/
def atmSig (C : Type) : Sig where
  Op := ATMOp C
  arity
    | .cfg _ => 0
    | .choice => 2

/-- Nullary term representing alternating-machine configuration `c : C`. -/
def atmCfgTerm {C V : Type} (c : C) : Term (atmSig C) V := .app (.cfg c) Fin.elim0

/-- Binary choice combinator in `atmSig C`. -/
def atmChoiceTerm {C V : Type} (p q : Term (atmSig C) V) : Term (atmSig C) V :=
  .app .choice (fun i => if i.val = 0 then p else q)

/-- Mode-observation axiom `cfg c —some (M.mode c)→ cfg c`. -/
def atmRuleMode {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) (c : C) :
    Rule (atmSig C) (Option PNP.CKSAlternatingTMCore.Mode) Nat where
  premises := []
  conclusion := ⟨atmCfgTerm c, some (M.mode c), atmCfgTerm c⟩

/-- Configuration-step axiom `cfg c —none→ cfg c'` (enabled when `c' ∈ M.next c`). -/
def atmRuleNext {C : Type} (c c' : C) :
    Rule (atmSig C) (Option PNP.CKSAlternatingTMCore.Mode) Nat where
  premises := []
  conclusion := ⟨atmCfgTerm c, none, atmCfgTerm c'⟩

/-- Left choice rule for `atmTSS M`. -/
def atmRuleChoiceL (C : Type) (a : Option PNP.CKSAlternatingTMCore.Mode) :
    Rule (atmSig C) (Option PNP.CKSAlternatingTMCore.Mode) Nat where
  premises := [⟨.var 0, a, .var 2⟩]
  conclusion := ⟨atmChoiceTerm (.var 0) (.var 1), a, .var 2⟩

/-- Right choice rule for `atmTSS M`. -/
def atmRuleChoiceR (C : Type) (a : Option PNP.CKSAlternatingTMCore.Mode) :
    Rule (atmSig C) (Option PNP.CKSAlternatingTMCore.Mode) Nat where
  premises := [⟨.var 1, a, .var 2⟩]
  conclusion := ⟨atmChoiceTerm (.var 0) (.var 1), a, .var 2⟩

/-- Well-founded `tyft` TSS realizing any configuration-graph alternating machine `M : ATM C`. -/
def atmTSS {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) :
    TSS (atmSig C) (Option PNP.CKSAlternatingTMCore.Mode) Nat where
  rules r :=
    (∃ c, r = atmRuleMode M c) ∨
    (∃ c c', c' ∈ M.next c ∧ r = atmRuleNext c c') ∨
    (∃ a, r = atmRuleChoiceL C a) ∨
    (∃ a, r = atmRuleChoiceR C a)

/-- `atmTSS M` is a well-founded `tyft`/`tyxt` TSS for every alternating machine `M`. -/
theorem atmTSS_isWellFoundedTyftTyxt {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) :
    IsWellFoundedTyftTyxtTSS (atmTSS M) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rcases hr with ⟨c, rfl⟩ | ⟨c, c', _, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inl (nullary_axiom_wf_tyft (S := atmSig C) (.cfg c) rfl (some (M.mode c)) _).1
    · exact Or.inl (nullary_axiom_wf_tyft (S := atmSig C) (.cfg c) rfl none _).1
    · exact Or.inl (choice_rules_wf_tyft (S := atmSig C) .choice rfl a).1.1
    · exact Or.inl (choice_rules_wf_tyft (S := atmSig C) .choice rfl a).2.1
  · rcases hr with ⟨c, rfl⟩ | ⟨c, c', _, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (nullary_axiom_wf_tyft (S := atmSig C) (.cfg c) rfl (some (M.mode c)) _).2
    · exact (nullary_axiom_wf_tyft (S := atmSig C) (.cfg c) rfl none _).2
    · exact (choice_rules_wf_tyft (S := atmSig C) .choice rfl a).1.2
    · exact (choice_rules_wf_tyft (S := atmSig C) .choice rfl a).2.2

/-- **One-Line Congruence for Alternating Machines:** Strong bisimilarity on `atmTSS M` is a
congruence for all operators directly from Flagship Theorem 1. -/
theorem atmTSS_isCongruence {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) :
    IsCongruence (atmTSS M) :=
  groote_vaandrager_congruence_theorem (atmTSS_isWellFoundedTyftTyxt M)

/-- Helper: `atmCfgTerm c` evaluates to itself under any substitution. -/
private theorem eval_atmCfgTerm {C : Type} (σ : Nat → CTerm (atmSig C)) (c : C) :
    Term.eval σ (atmCfgTerm c : Term (atmSig C) Nat) = atmCfgTerm c :=
  congrArg (Term.app (S := atmSig C) (.cfg c)) (funext fun i => Fin.elim0 i)

/-- Exact characterization of mode observations `some m` from `atmCfgTerm c`. -/
theorem atmTSS_step_mode_iff {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C)
    (c : C) (m : PNP.CKSAlternatingTMCore.Mode) (q : CTerm (atmSig C)) :
    TSSStep (atmTSS M) (atmCfgTerm c) (some m) q ↔ M.mode c = m ∧ q = atmCfgTerm c := by
  constructor
  · intro h
    generalize hsrc : (atmCfgTerm c : CTerm (atmSig C)) = p at h
    generalize hact : (some m : Option PNP.CKSAlternatingTMCore.Mode) = a at h
    cases h with
    | rule r hr σ _ =>
      rcases hr with ⟨c₀, rfl⟩ | ⟨c₀, c₁, _, rfl⟩ | ⟨a', rfl⟩ | ⟨a', rfl⟩
      · have hc : c = c₀ := by
          have hop := (Term.app.inj hsrc).1; cases hop; rfl
        subst hc
        exact ⟨(Option.some.inj hact).symm, rfl⟩
      · cases hact
      · cases hsrc
      · cases hsrc
  · rintro ⟨hm, rfl⟩
    subst hm
    have h := TSSStep.rule (T := atmTSS M) (atmRuleMode M c) (Or.inl ⟨c, rfl⟩)
      (fun _ => atmCfgTerm c) (fun _ h => nomatch h)
    change TSSStep (atmTSS M) (Term.eval _ (atmCfgTerm c)) (some (M.mode c))
      (Term.eval _ (atmCfgTerm c)) at h
    rwa [eval_atmCfgTerm] at h

/-- Exact characterization of successor transitions `none` from `atmCfgTerm c`. -/
theorem atmTSS_step_next_iff {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C)
    (c : C) (q : CTerm (atmSig C)) :
    TSSStep (atmTSS M) (atmCfgTerm c) none q ↔ ∃ c' ∈ M.next c, q = atmCfgTerm c' := by
  constructor
  · intro h
    generalize hsrc : (atmCfgTerm c : CTerm (atmSig C)) = p at h
    generalize hact : (none : Option PNP.CKSAlternatingTMCore.Mode) = a at h
    cases h with
    | rule r hr σ _ =>
      rcases hr with ⟨c₀, rfl⟩ | ⟨c₀, c₁, hmem, rfl⟩ | ⟨a', rfl⟩ | ⟨a', rfl⟩
      · cases hact
      · have hc : c = c₀ := by
          have hop := (Term.app.inj hsrc).1; cases hop; rfl
        subst hc
        exact ⟨c₁, hmem, eval_atmCfgTerm σ c₁⟩
      · cases hsrc
      · cases hsrc
  · rintro ⟨c', hmem, rfl⟩
    have h := TSSStep.rule (T := atmTSS M) (atmRuleNext c c')
      (Or.inr (Or.inl ⟨c, c', hmem, rfl⟩)) (fun _ => atmCfgTerm c) (fun _ h => nomatch h)
    change TSSStep (atmTSS M) (Term.eval _ (atmCfgTerm c)) none
      (Term.eval _ (atmCfgTerm c')) at h
    rwa [eval_atmCfgTerm, eval_atmCfgTerm] at h

/-- **Bridge Theorem 3 (Strong Bisimilarity Preserves Alternating Game-Tree Evaluation):**
For EVERY alternating machine `M : ATM C`, if `atmCfgTerm c₁` and `atmCfgTerm c₂` are strongly
bisimilar in `atmTSS M`, then `M.eval t c₁ = M.eval t c₂` at every computation-tree depth `t : ℕ`. -/
theorem bisim_preserves_atm_eval {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C) :
    ∀ (t : Nat) {c₁ c₂ : C},
      Bisim (atmTSS M) (atmCfgTerm c₁) (atmCfgTerm c₂) → M.eval t c₁ = M.eval t c₂
  | 0, c₁, c₂, hbis => by
      have hm1 : TSSStep (atmTSS M) (atmCfgTerm c₁) (some (M.mode c₁)) (atmCfgTerm c₁) :=
        (atmTSS_step_mode_iff M c₁ (M.mode c₁) _).mpr ⟨rfl, rfl⟩
      rcases (isBisimulation_bisim (atmTSS M)).forth hbis hm1 with ⟨q', hq', _⟩
      have hmode : M.mode c₂ = M.mode c₁ := ((atmTSS_step_mode_iff M c₂ (M.mode c₁) q').mp hq').1
      simp only [PNP.CKSAlternatingTMCore.ATM.eval, hmode]
  | t + 1, c₁, c₂, hbis => by
      have hm1 : TSSStep (atmTSS M) (atmCfgTerm c₁) (some (M.mode c₁)) (atmCfgTerm c₁) :=
        (atmTSS_step_mode_iff M c₁ (M.mode c₁) _).mpr ⟨rfl, rfl⟩
      rcases (isBisimulation_bisim (atmTSS M)).forth hbis hm1 with ⟨q', hq', _⟩
      have hmode : M.mode c₂ = M.mode c₁ := ((atmTSS_step_mode_iff M c₂ (M.mode c₁) q').mp hq').1
      simp only [PNP.CKSAlternatingTMCore.ATM.eval, hmode]
      cases M.mode c₁ with
      | acc => rfl
      | rej => rfl
      | exist =>
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨d₁, hd₁, hev₁⟩
          have hs1 := (atmTSS_step_next_iff M c₁ (atmCfgTerm d₁)).mpr ⟨d₁, hd₁, rfl⟩
          rcases (isBisimulation_bisim (atmTSS M)).forth hbis hs1 with ⟨q₂, hq₂, hbis'⟩
          rcases (atmTSS_step_next_iff M c₂ q₂).mp hq₂ with ⟨d₂, hd₂, rfl⟩
          exact ⟨d₂, hd₂, (bisim_preserves_atm_eval M t hbis').symm.trans hev₁⟩
        · rintro ⟨d₂, hd₂, hev₂⟩
          have hs2 := (atmTSS_step_next_iff M c₂ (atmCfgTerm d₂)).mpr ⟨d₂, hd₂, rfl⟩
          rcases (isBisimulation_bisim (atmTSS M)).back hbis hs2 with ⟨p₁, hp₁, hbis'⟩
          rcases (atmTSS_step_next_iff M c₁ p₁).mp hp₁ with ⟨d₁, hd₁, rfl⟩
          exact ⟨d₁, hd₁, (bisim_preserves_atm_eval M t hbis').trans hev₂⟩
      | univ =>
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor
        · intro hall d₂ hd₂
          have hs2 := (atmTSS_step_next_iff M c₂ (atmCfgTerm d₂)).mpr ⟨d₂, hd₂, rfl⟩
          rcases (isBisimulation_bisim (atmTSS M)).back hbis hs2 with ⟨p₁, hp₁, hbis'⟩
          rcases (atmTSS_step_next_iff M c₁ p₁).mp hp₁ with ⟨d₁, hd₁, rfl⟩
          exact (bisim_preserves_atm_eval M t hbis').symm.trans (hall d₁ hd₁)
        · intro hall d₁ hd₁
          have hs1 := (atmTSS_step_next_iff M c₁ (atmCfgTerm d₁)).mpr ⟨d₁, hd₁, rfl⟩
          rcases (isBisimulation_bisim (atmTSS M)).forth hbis hs1 with ⟨q₂, hq₂, hbis'⟩
          rcases (atmTSS_step_next_iff M c₂ q₂).mp hq₂ with ⟨d₂, hd₂, rfl⟩
          exact (bisim_preserves_atm_eval M t hbis').trans (hall d₂ hd₂)

/-- Specialization of Bridge Theorem 3 to `AlternationCKS81Atlas`'s total halting `qbfATM`:
any two bisimilar equal-depth QBF configurations agree on both `evalQBF` and raw-word `qbfWord`. -/
theorem qbfATM_bisim_preserves_qbfWord
    (qs₁ qs₂ : List Bool) (hlen : qs₁.length = qs₂.length)
    (f₁ : PNP.FiniteSearch.Formula qs₁.length) (f₂ : PNP.FiniteSearch.Formula qs₂.length)
    (hbis : Bisim (atmTSS PNP.CKSAPTimeEqPSPACETheorem.qbfATM)
      (atmCfgTerm ⟨qs₁, f₁⟩) (atmCfgTerm ⟨qs₂, f₂⟩)) :
    PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs₁ f₁) =
      PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs₂ f₂) := by
  rw [PNP.AlternationCKS81Atlas.qbfWord_eq_qbfATM, PNP.AlternationCKS81Atlas.qbfWord_eq_qbfATM,
    ← hlen]
  exact bisim_preserves_atm_eval PNP.CKSAPTimeEqPSPACETheorem.qbfATM qs₁.length hbis

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

/-- Operator symbols comparing a `BoundedQBFCandidate` against ground-truth `evalQBF` inside a
well-founded `tyft` TSS. -/
inductive QBFOp : Type where
  -- Nullary ground-truth QBF observer.
  | truth : (qs : List Bool) → PNP.FiniteSearch.Formula qs.length → QBFOp
  -- Nullary candidate QBF observer.
  | cand : (qs : List Bool) → PNP.FiniteSearch.Formula qs.length → QBFOp
  -- Nullary deadlock terminal state `nil`.
  | nil : QBFOp
  -- Binary choice combinator.
  | choice : QBFOp

/-- Algebraic signature for `qbfTSS`. -/
def qbfSig : Sig where
  Op := QBFOp
  arity
    | .truth _ _ => 0
    | .cand _ _ => 0
    | .nil => 0
    | .choice => 2

/-- Ground-truth QBF term in `qbfSig`. -/
def qbfTruthTerm {V : Type} (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    Term qbfSig V :=
  .app (.truth qs f) Fin.elim0

/-- Candidate QBF term in `qbfSig`. -/
def qbfCandTerm {V : Type} (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    Term qbfSig V :=
  .app (.cand qs f) Fin.elim0

/-- Deadlock term `nil` in `qbfSig`. -/
def qbfNilTerm {V : Type} : Term qbfSig V := .app .nil Fin.elim0

/-- Binary choice term in `qbfSig`. -/
def qbfChoiceTerm {V : Type} (p q : Term qbfSig V) : Term qbfSig V :=
  .app .choice (fun i => if i.val = 0 then p else q)

/-- Ground-truth QBF observation axiom `truth qs f —evalQBF qs f→ nil`. -/
def qbfRuleTruth (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    Rule qbfSig Bool Nat where
  premises := []
  conclusion := ⟨qbfTruthTerm qs f, PNP.SelfReduciblePSPACE.evalQBF qs f, qbfNilTerm⟩

/-- Candidate QBF observation axiom `cand qs f —b→ nil` (enabled when `run qs f = some b`). -/
def qbfRuleCand (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) (b : Bool) :
    Rule qbfSig Bool Nat where
  premises := []
  conclusion := ⟨qbfCandTerm qs f, b, qbfNilTerm⟩

/-- Left choice rule for `qbfTSS`. -/
def qbfRuleChoiceL (b : Bool) : Rule qbfSig Bool Nat where
  premises := [⟨.var 0, b, .var 2⟩]
  conclusion := ⟨qbfChoiceTerm (.var 0) (.var 1), b, .var 2⟩

/-- Right choice rule for `qbfTSS`. -/
def qbfRuleChoiceR (b : Bool) : Rule qbfSig Bool Nat where
  premises := [⟨.var 1, b, .var 2⟩]
  conclusion := ⟨qbfChoiceTerm (.var 0) (.var 1), b, .var 2⟩

/-- Well-founded `tyft` TSS pairing ground-truth `evalQBF` with a `BoundedQBFCandidate`. -/
def qbfTSS (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate) : TSS qbfSig Bool Nat where
  rules r :=
    (∃ qs f, r = qbfRuleTruth qs f) ∨
    (∃ qs f b, run qs f = some b ∧ r = qbfRuleCand qs f b) ∨
    (∃ b, r = qbfRuleChoiceL b) ∨
    (∃ b, r = qbfRuleChoiceR b)

/-- `qbfTSS run` is a well-founded `tyft`/`tyxt` TSS for every candidate `run`. -/
theorem qbfTSS_isWellFoundedTyftTyxt (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate) :
    IsWellFoundedTyftTyxtTSS (qbfTSS run) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rcases hr with ⟨qs, f, rfl⟩ | ⟨qs, f, b, _, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact Or.inl (nullary_axiom_wf_tyft (S := qbfSig) (.truth qs f) rfl _ _).1
    · exact Or.inl (nullary_axiom_wf_tyft (S := qbfSig) (.cand qs f) rfl b _).1
    · exact Or.inl (choice_rules_wf_tyft (S := qbfSig) .choice rfl b).1.1
    · exact Or.inl (choice_rules_wf_tyft (S := qbfSig) .choice rfl b).2.1
  · rcases hr with ⟨qs, f, rfl⟩ | ⟨qs, f, b, _, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact (nullary_axiom_wf_tyft (S := qbfSig) (.truth qs f) rfl _ _).2
    · exact (nullary_axiom_wf_tyft (S := qbfSig) (.cand qs f) rfl b _).2
    · exact (choice_rules_wf_tyft (S := qbfSig) .choice rfl b).1.2
    · exact (choice_rules_wf_tyft (S := qbfSig) .choice rfl b).2.2

/-- **One-Line Congruence for `qbfTSS`:** Strong bisimilarity on `qbfTSS run` is a congruence
directly from Flagship Theorem 1. -/
theorem qbfTSS_isCongruence (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate) :
    IsCongruence (qbfTSS run) :=
  groote_vaandrager_congruence_theorem (qbfTSS_isWellFoundedTyftTyxt run)

/-- Helper: nullary `qbfSig` terms evaluate to themselves under any substitution. -/
private theorem eval_qbf_nullary (σ : Nat → CTerm qbfSig) (qs : List Bool)
    (f : PNP.FiniteSearch.Formula qs.length) :
    Term.eval σ (qbfTruthTerm qs f : Term qbfSig Nat) = qbfTruthTerm qs f ∧
    Term.eval σ (qbfCandTerm qs f : Term qbfSig Nat) = qbfCandTerm qs f ∧
    Term.eval σ (qbfNilTerm : Term qbfSig Nat) = qbfNilTerm :=
  ⟨congrArg (Term.app (S := qbfSig) (.truth qs f)) (funext fun i => Fin.elim0 i),
    congrArg (Term.app (S := qbfSig) (.cand qs f)) (funext fun i => Fin.elim0 i),
    congrArg (Term.app (S := qbfSig) .nil) (funext fun i => Fin.elim0 i)⟩

/-- Exact transition characterization for `qbfTruthTerm qs f`. -/
theorem qbfTSS_truth_step_iff (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate)
    (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) (b : Bool) (q : CTerm qbfSig) :
    TSSStep (qbfTSS run) (qbfTruthTerm qs f) b q ↔
      b = PNP.SelfReduciblePSPACE.evalQBF qs f ∧ q = qbfNilTerm := by
  constructor
  · intro h
    generalize hsrc : (qbfTruthTerm qs f : CTerm qbfSig) = p at h
    cases h with
    | rule r hr σ _ =>
      rcases hr with ⟨qs', f', rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · have hop := (Term.app.inj hsrc).1
        cases hop
        exact ⟨rfl, (eval_qbf_nullary σ qs f).2.2⟩
      · cases hsrc
      · cases hsrc
      · cases hsrc
  · rintro ⟨rfl, rfl⟩
    have h := TSSStep.rule (T := qbfTSS run) (qbfRuleTruth qs f)
      (Or.inl ⟨qs, f, rfl⟩) (fun _ => qbfNilTerm) (fun _ h => nomatch h)
    have hev := eval_qbf_nullary (fun _ => qbfNilTerm) qs f
    change TSSStep (qbfTSS run) (Term.eval _ (qbfTruthTerm qs f)) _ (Term.eval _ qbfNilTerm) at h
    rwa [hev.1, hev.2.2] at h

/-- Exact transition characterization for `qbfCandTerm qs f`. -/
theorem qbfTSS_cand_step_iff (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate)
    (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) (b : Bool) (q : CTerm qbfSig) :
    TSSStep (qbfTSS run) (qbfCandTerm qs f) b q ↔ run qs f = some b ∧ q = qbfNilTerm := by
  constructor
  · intro h
    generalize hsrc : (qbfCandTerm qs f : CTerm qbfSig) = p at h
    cases h with
    | rule r hr σ _ =>
      rcases hr with ⟨_, _, rfl⟩ | ⟨qs', f', b', hrun, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · cases hsrc
      · have hop := (Term.app.inj hsrc).1
        cases hop
        exact ⟨hrun, (eval_qbf_nullary σ qs f).2.2⟩
      · cases hsrc
      · cases hsrc
  · rintro ⟨hrun, rfl⟩
    have h := TSSStep.rule (T := qbfTSS run) (qbfRuleCand qs f b)
      (Or.inr (Or.inl ⟨qs, f, b, hrun, rfl⟩)) (fun _ => qbfNilTerm) (fun _ h => nomatch h)
    have hev := eval_qbf_nullary (fun _ => qbfNilTerm) qs f
    change TSSStep (qbfTSS run) (Term.eval _ (qbfCandTerm qs f)) b (Term.eval _ qbfNilTerm) at h
    rwa [hev.2.1, hev.2.2] at h

/-- **Bridge Theorem 4 (Local QBF Self-Reduction ⇔ Universal Strong Bisimilarity):**
A `BoundedQBFCandidate` passes every 3-call Bellman local test (`qbfLocalTest`) if and only if
every candidate term `qbfCandTerm qs f` is strongly bisimilar to `qbfTruthTerm qs f` in
`qbfTSS run`. -/
theorem qbfLocalTest_iff_all_bisim (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate) :
    (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
      ∀ qs f, Bisim (qbfTSS run) (qbfCandTerm qs f) (qbfTruthTerm qs f) := by
  rw [PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct]
  constructor
  · intro hcorr qs f
    refine ⟨fun x y => x = y ∨ (x = qbfCandTerm qs f ∧ y = qbfTruthTerm qs f),
      ⟨?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro x y b x' (rfl | ⟨rfl, rfl⟩) hstep
      · exact ⟨x', hstep, Or.inl rfl⟩
      · rcases (qbfTSS_cand_step_iff run qs f b x').mp hstep with ⟨hrun, rfl⟩
        rw [hcorr qs f] at hrun
        have hb : b = PNP.SelfReduciblePSPACE.evalQBF qs f := (Option.some.inj hrun).symm
        exact ⟨qbfNilTerm, (qbfTSS_truth_step_iff run qs f b _).mpr ⟨hb, rfl⟩, Or.inl rfl⟩
    · rintro x y b y' (rfl | ⟨rfl, rfl⟩) hstep
      · exact ⟨y', hstep, Or.inl rfl⟩
      · rcases (qbfTSS_truth_step_iff run qs f b y').mp hstep with ⟨rfl, rfl⟩
        exact ⟨qbfNilTerm, (qbfTSS_cand_step_iff run qs f _ _).mpr ⟨hcorr qs f, rfl⟩, Or.inl rfl⟩
  · intro hall qs f
    have htruth : TSSStep (qbfTSS run) (qbfTruthTerm qs f)
        (PNP.SelfReduciblePSPACE.evalQBF qs f) qbfNilTerm :=
      (qbfTSS_truth_step_iff run qs f _ _).mpr ⟨rfl, rfl⟩
    rcases (isBisimulation_bisim (qbfTSS run)).back (hall qs f) htruth with ⟨p', hp', _⟩
    exact ((qbfTSS_cand_step_iff run qs f _ p').mp hp').1

/-- Concrete separation of the one-sided spoofer `PNP.SelfReduciblePSPACE.spoofTrue` from
ground-truth QBF bisimilarity on `.falsum`. -/
theorem spoofTrue_not_bisim_truth :
    ¬ Bisim (qbfTSS PNP.SelfReduciblePSPACE.spoofTrue)
        (qbfCandTerm [] .falsum) (qbfTruthTerm [] .falsum) := by
  intro hbis
  have htruth : TSSStep (qbfTSS PNP.SelfReduciblePSPACE.spoofTrue)
      (qbfTruthTerm [] .falsum) false qbfNilTerm :=
    (qbfTSS_truth_step_iff _ [] .falsum false _).mpr ⟨rfl, rfl⟩
  rcases (isBisimulation_bisim _).back hbis htruth with ⟨p', hp', _⟩
  have hrun := ((qbfTSS_cand_step_iff _ [] .falsum false p').mp hp').1
  simp [PNP.SelfReduciblePSPACE.spoofTrue] at hrun

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Unified Atlas -/

/-- Operator symbols comparing direct SAT (`FiniteSearch.sat`) and active-variable SAT
(`WhiteBoxTableauDiagonal.satActiveVars`) inside a well-founded `tyft` TSS. -/
inductive SATOp : Type where
  -- Direct satisfiability observer for `f : Formula n`.
  | direct : (n : Nat) → PNP.FiniteSearch.Formula n → SATOp
  -- Active-variable satisfiability observer for `f : Formula n`.
  | active : (n : Nat) → PNP.FiniteSearch.Formula n → SATOp
  -- Nullary terminal state reached upon satisfiability witness.
  | ok : SATOp
  -- Binary choice combinator.
  | choice : SATOp

/-- Algebraic signature for `satObsTSS`. -/
def satSig : Sig where
  Op := SATOp
  arity
    | .direct _ _ => 0
    | .active _ _ => 0
    | .ok => 0
    | .choice => 2

/-- Direct SAT observer term in `satSig`. -/
def satDirectTerm {V : Type} (n : Nat) (f : PNP.FiniteSearch.Formula n) : Term satSig V :=
  .app (.direct n f) Fin.elim0

/-- Active-variable SAT observer term in `satSig`. -/
def satActiveTerm {V : Type} (n : Nat) (f : PNP.FiniteSearch.Formula n) : Term satSig V :=
  .app (.active n f) Fin.elim0

/-- Terminal `ok` state in `satSig`. -/
def satOkTerm {V : Type} : Term satSig V := .app .ok Fin.elim0

/-- Binary choice term in `satSig`. -/
def satChoiceTerm {V : Type} (p q : Term satSig V) : Term satSig V :=
  .app .choice (fun i => if i.val = 0 then p else q)

/-- Direct SAT observation axiom `direct n f —()→ ok`. -/
def satRuleDirect (n : Nat) (f : PNP.FiniteSearch.Formula n) : Rule satSig Unit Nat where
  premises := []
  conclusion := ⟨satDirectTerm n f, (), satOkTerm⟩

/-- Active-variable SAT observation axiom `active n f —()→ ok`. -/
def satRuleActive (n : Nat) (f : PNP.FiniteSearch.Formula n) : Rule satSig Unit Nat where
  premises := []
  conclusion := ⟨satActiveTerm n f, (), satOkTerm⟩

/-- Left choice rule for `satObsTSS`. -/
def satRuleChoiceL : Rule satSig Unit Nat where
  premises := [⟨.var 0, (), .var 2⟩]
  conclusion := ⟨satChoiceTerm (.var 0) (.var 1), (), .var 2⟩

/-- Right choice rule for `satObsTSS`. -/
def satRuleChoiceR : Rule satSig Unit Nat where
  premises := [⟨.var 1, (), .var 2⟩]
  conclusion := ⟨satChoiceTerm (.var 0) (.var 1), (), .var 2⟩

/-- Well-founded `tyft` TSS observing direct and active-variable Boolean satisfiability. -/
def satObsTSS : TSS satSig Unit Nat where
  rules r :=
    (∃ n f, PNP.FiniteSearch.sat f = true ∧ r = satRuleDirect n f) ∨
    (∃ n f, PNP.WhiteBoxTableauDiagonal.satActiveVars f = true ∧ r = satRuleActive n f) ∨
    r = satRuleChoiceL ∨
    r = satRuleChoiceR

/-- `satObsTSS` is a well-founded `tyft`/`tyxt` TSS. -/
theorem satObsTSS_isWellFoundedTyftTyxt : IsWellFoundedTyftTyxtTSS satObsTSS := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rcases hr with ⟨n, f, _, rfl⟩ | ⟨n, f, _, rfl⟩ | rfl | rfl
    · exact Or.inl (nullary_axiom_wf_tyft (S := satSig) (.direct n f) rfl () _).1
    · exact Or.inl (nullary_axiom_wf_tyft (S := satSig) (.active n f) rfl () _).1
    · exact Or.inl (choice_rules_wf_tyft (S := satSig) .choice rfl ()).1.1
    · exact Or.inl (choice_rules_wf_tyft (S := satSig) .choice rfl ()).2.1
  · rcases hr with ⟨n, f, _, rfl⟩ | ⟨n, f, _, rfl⟩ | rfl | rfl
    · exact (nullary_axiom_wf_tyft (S := satSig) (.direct n f) rfl () _).2
    · exact (nullary_axiom_wf_tyft (S := satSig) (.active n f) rfl () _).2
    · exact (choice_rules_wf_tyft (S := satSig) .choice rfl ()).1.2
    · exact (choice_rules_wf_tyft (S := satSig) .choice rfl ()).2.2

/-- **One-Line Congruence for `satObsTSS`:** Strong bisimilarity on SAT observer terms is a
congruence directly from Flagship Theorem 1. -/
theorem satObsTSS_isCongruence : IsCongruence satObsTSS :=
  groote_vaandrager_congruence_theorem satObsTSS_isWellFoundedTyftTyxt

/-- Helper: nullary `satSig` terms evaluate to themselves under any substitution. -/
private theorem eval_sat_nullary (σ : Nat → CTerm satSig) (n : Nat)
    (f : PNP.FiniteSearch.Formula n) :
    Term.eval σ (satDirectTerm n f : Term satSig Nat) = satDirectTerm n f ∧
    Term.eval σ (satActiveTerm n f : Term satSig Nat) = satActiveTerm n f ∧
    Term.eval σ (satOkTerm : Term satSig Nat) = satOkTerm :=
  ⟨congrArg (Term.app (S := satSig) (.direct n f)) (funext fun i => Fin.elim0 i),
    congrArg (Term.app (S := satSig) (.active n f)) (funext fun i => Fin.elim0 i),
    congrArg (Term.app (S := satSig) .ok) (funext fun i => Fin.elim0 i)⟩

/-- Exact step characterization for `satDirectTerm n f`. -/
theorem satObs_direct_step_iff (n : Nat) (f : PNP.FiniteSearch.Formula n) (q : CTerm satSig) :
    TSSStep satObsTSS (satDirectTerm n f) () q ↔
      PNP.FiniteSearch.sat f = true ∧ q = satOkTerm := by
  constructor
  · intro h
    generalize hsrc : (satDirectTerm n f : CTerm satSig) = p at h
    cases h with
    | rule r hr σ _ =>
      rcases hr with ⟨n', f', hsat, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl | rfl
      · have hop := (Term.app.inj hsrc).1; cases hop
        exact ⟨hsat, (eval_sat_nullary σ n f).2.2⟩
      · cases hsrc
      · cases hsrc
      · cases hsrc
  · rintro ⟨hsat, rfl⟩
    have h := TSSStep.rule (T := satObsTSS) (satRuleDirect n f)
      (Or.inl ⟨n, f, hsat, rfl⟩) (fun _ => satOkTerm) (fun _ h => nomatch h)
    have hev := eval_sat_nullary (fun _ => satOkTerm) n f
    change TSSStep satObsTSS (Term.eval _ (satDirectTerm n f)) () (Term.eval _ satOkTerm) at h
    rwa [hev.1, hev.2.2] at h

/-- Exact step characterization for `satActiveTerm n f`. -/
theorem satObs_active_step_iff (n : Nat) (f : PNP.FiniteSearch.Formula n) (q : CTerm satSig) :
    TSSStep satObsTSS (satActiveTerm n f) () q ↔
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = true ∧ q = satOkTerm := by
  constructor
  · intro h
    generalize hsrc : (satActiveTerm n f : CTerm satSig) = p at h
    cases h with
    | rule r hr σ _ =>
      rcases hr with ⟨_, _, _, rfl⟩ | ⟨n', f', hsat, rfl⟩ | rfl | rfl
      · cases hsrc
      · have hop := (Term.app.inj hsrc).1; cases hop
        exact ⟨hsat, (eval_sat_nullary σ n f).2.2⟩
      · cases hsrc
      · cases hsrc
  · rintro ⟨hsat, rfl⟩
    have h := TSSStep.rule (T := satObsTSS) (satRuleActive n f)
      (Or.inr (Or.inl ⟨n, f, hsat, rfl⟩)) (fun _ => satOkTerm) (fun _ h => nomatch h)
    have hev := eval_sat_nullary (fun _ => satOkTerm) n f
    change TSSStep satObsTSS (Term.eval _ (satActiveTerm n f)) () (Term.eval _ satOkTerm) at h
    rwa [hev.2.1, hev.2.2] at h

/-- **Bridge Theorem 5 (`GrandBarrierSynthesis` Active-Variable SAT Bisimilarity & Tautology Witness):**
By `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1`, every Boolean
formula's direct SAT observer is strongly bisimilar to its active-variable SAT observer in
`satObsTSS`, and every padded tautology `GrandBarrierSynthesis.tautFormula N₀` fires an
active-variable SAT transition with encoding length `≥ N₀`. -/
theorem satObs_grand_barrier_bridge (n : Nat) (f : PNP.FiniteSearch.Formula n) (N₀ : Nat) :
    Bisim satObsTSS (satDirectTerm n f) (satActiveTerm n f) ∧
    TSSStep satObsTSS (satActiveTerm 0 (PNP.GrandBarrierSynthesis.tautFormula N₀)) () satOkTerm ∧
    N₀ ≤ (PNP.GrandBarrierSynthesis.tautBits N₀).length := by
  have heq : PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f :=
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1 f
  refine ⟨?_, ?_, PNP.GrandBarrierSynthesis.tautBits_length_ge N₀⟩
  · refine ⟨fun x y => x = y ∨ (x = satDirectTerm n f ∧ y = satActiveTerm n f),
      ⟨?_, ?_⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro x y u x' (rfl | ⟨rfl, rfl⟩) hstep
      · exact ⟨x', hstep, Or.inl rfl⟩
      · cases u
        rcases (satObs_direct_step_iff n f x').mp hstep with ⟨hsat, rfl⟩
        exact ⟨satOkTerm, (satObs_active_step_iff n f _).mpr ⟨heq.trans hsat, rfl⟩, Or.inl rfl⟩
    · rintro x y u y' (rfl | ⟨rfl, rfl⟩) hstep
      · exact ⟨y', hstep, Or.inl rfl⟩
      · cases u
        rcases (satObs_active_step_iff n f y').mp hstep with ⟨hsat, rfl⟩
        exact ⟨satOkTerm, (satObs_direct_step_iff n f _).mpr ⟨heq.symm.trans hsat, rfl⟩, Or.inl rfl⟩
  · have hsat := PNP.GrandBarrierSynthesis.sat_tautFormula N₀
    have hact := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1
      (PNP.GrandBarrierSynthesis.tautFormula N₀)
    exact (satObs_active_step_iff 0 _ _).mpr ⟨hact.trans hsat, rfl⟩

/-! ## Section 6: Unified Groote–Vaandrager (1992) Capstone Atlases -/

/-- **Core Groote–Vaandrager (1992) Meta-Theory Atlas:**
Unites the general Congruence Meta-Theorem for all well-founded `tyft`/`tyxt` TSSs, the
`tyxt`-elimination theorem, instant one-line congruence for all CCS + Sequential Composition
combinators with executable witnesses, and all three sharpness counterexamples (syntactic-pattern
lookahead, non-linear conclusion source, and circular/non-well-founded premises). -/
theorem groote_vaandrager_1992_core_atlas :
    (∀ {S : Sig} {Act V : Type} {T : TSS S Act V},
      IsWellFoundedTyftTyxtTSS T → IsCongruence T) ∧
    (∀ {S : Sig} {Act V : Type} {T : TSS S Act V},
      IsWellFoundedTyftTyxtTSS T →
        IsWellFoundedTyftTSS (elimTyxt T) ∧ TSSEquiv T (elimTyxt T)) ∧
    IsCongruence ccsTSS ∧
    ((ccsStepList (ccsPar (ccsPref (.send 0) ccsNil) (ccsPref (.recv 0) ccsNil))).length = 3 ∧
      TSSStep ccsTSS (ccsPar (ccsPref (.send 0) ccsNil) (ccsPref (.recv 0) ccsNil))
        .tau (ccsPar ccsNil ccsNil)) ∧
    ((ccsStepList (ccsSeq ccsTick (ccsPref (.send 0) ccsNil))).length = 1 ∧
      TSSStep ccsTSS (ccsSeq ccsTick (ccsPref (.send 0) ccsNil)) (.send 0) ccsNil) ∧
    (¬ IsCongruence lookaheadTSS ∧ ¬ IsCongruence nonLinTSS ∧ ¬ IsCongruence cycTSS) ∧
    (IsTyftRule pureCyclicTyftRule ∧ ¬ WellFoundedRule pureCyclicTyftRule) :=
  ⟨fun h => groote_vaandrager_congruence_theorem h,
    fun h => tyxt_elimination h,
    ccs_isCongruence,
    ccs_sync_witness,
    ccs_seq_handoff_witness,
    ⟨lookaheadTSS_not_congruence.2.2.2,
      nonLinTSS_not_congruence.2.2.2,
      cycTSS_not_congruence.2.2.2⟩,
    pureCyclicTyftRule_tyft_not_wf⟩

/-- **Full Five-Bridge Groote–Vaandrager (1992) Atlas:**
Unites all five structural bridges to `PNP.FiniteAutomata`, `PNP.ComputablePeanoProof`,
`PNP.AlternationCKS81Atlas` / `PNP.CKSAlternatingTMCore`, `PNP.SelfReduciblePSPACE`, and
`PNP.GrandBarrierSynthesis`, each instantiating a well-founded `tyft` TSS with one-line
congruence from Flagship Theorem 1. -/
theorem groote_vaandrager_1992_five_bridge_atlas :
    (∀ words, IsCongruence (dfaTSS words) ∧
      ∀ s₁ s₂, Bisim (dfaTSS words) (dfaStateTerm s₁) (dfaStateTerm s₂) ↔
        ∀ w, (PNP.FiniteAutomata.compile words).evalFrom s₁ w ∈
            (PNP.FiniteAutomata.compile words).accept ↔
          (PNP.FiniteAutomata.compile words).evalFrom s₂ w ∈
            (PNP.FiniteAutomata.compile words).accept) ∧
    (IsCongruence peanoTSS ∧
      ∀ d φ, TSSStep peanoTSS (peanoPairTerm d φ) () peanoOkTerm ↔
        FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    ((∀ {C : Type} (M : PNP.CKSAlternatingTMCore.ATM C),
        IsCongruence (atmTSS M) ∧
        ∀ t c₁ c₂, Bisim (atmTSS M) (atmCfgTerm c₁) (atmCfgTerm c₂) → M.eval t c₁ = M.eval t c₂) ∧
      ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.HaltsIn qs.length ⟨qs, f⟩) ∧
    ((∀ run, IsCongruence (qbfTSS run) ∧
        ((∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
          ∀ qs f, Bisim (qbfTSS run) (qbfCandTerm qs f) (qbfTruthTerm qs f))) ∧
      ¬ Bisim (qbfTSS PNP.SelfReduciblePSPACE.spoofTrue)
          (qbfCandTerm [] .falsum) (qbfTruthTerm [] .falsum)) ∧
    (IsCongruence satObsTSS ∧
      ∀ n (f : PNP.FiniteSearch.Formula n) N₀,
        Bisim satObsTSS (satDirectTerm n f) (satActiveTerm n f) ∧
        TSSStep satObsTSS (satActiveTerm 0 (PNP.GrandBarrierSynthesis.tautFormula N₀)) () satOkTerm ∧
        N₀ ≤ (PNP.GrandBarrierSynthesis.tautBits N₀).length) :=
  ⟨fun words => ⟨dfaTSS_isCongruence words, dfaTSS_bisim_iff_myhill_nerode words⟩,
    ⟨peanoTSS_isCongruence, fun d φ => (peanoTSS_proof_and_bisim_bridge d φ 0 0 0).1⟩,
    ⟨fun M => ⟨atmTSS_isCongruence M, fun t _ _ h => bisim_preserves_atm_eval M t h⟩,
      PNP.AlternationCKS81Atlas.qbfATM_halts⟩,
    ⟨fun run => ⟨qbfTSS_isCongruence run, qbfLocalTest_iff_all_bisim run⟩,
      spoofTrue_not_bisim_truth⟩,
    ⟨satObsTSS_isCongruence, satObs_grand_barrier_bridge⟩⟩

end PNP.SOSCongruenceGrooteVaandrager92Atlas
