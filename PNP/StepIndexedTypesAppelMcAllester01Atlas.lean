/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AM01RecursiveTypesSyntaxCore
import PNP.AM01StepIndexedModelCore
import PNP.AM01FundamentalLemmaSoundnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.AlternationCKS81Atlas
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Step-Indexed Semantic Model of Recursive Types (Appel & McAllester 2001): Atlas

This capstone bundles the formalization of Andrew W. Appel and David McAllester,
*"An indexed model of recursive types for foundational proof-carrying code"*,
*ACM Transactions on Programming Languages and Systems* **23**(5):657–683 (September 2001),
`doi:10.1145/504709.504712`, developed across:

* `PNP.AM01RecursiveTypesSyntaxCore` (CBV iso-recursive calculus, substitution algebra,
  deterministic small-step semantics, and Curry-style syntactic typing),
* `PNP.AM01StepIndexedModelCore` (step-indexed `SemTy`, later modality `▷`, Banach fixpoint
  `fixSemTy`, expression closure `ExprRel`, and semantic typing `SemHasType`), and
* `PNP.AM01FundamentalLemmaSoundnessTheorem` (Fundamental Lemma, semantic type safety,
  semantic-only escape hatches, negative-recursion `omega`/`fixComb`, non-contractive
  sharpness, and executable `rfl`/`decide` traces),

and constructs five genuine structural bridges to published modules of this repository:

1. **Bridge to `PNP.FiniteAutomata`.** Encodes binary words into iso-recursive lists
   (`encodeBoolList`) and lifts every compiled DFA `PNP.FiniteAutomata.compile words` to a
   step-invariant semantic type `dfaSemTy words` agreeing with `decideWord` and
   `(compile words).accepts`, contrasting step-invariant finite-state predicates with the
   1-step shift of `laterSemTy`.
2. **Bridge to `PNP.ComputablePeanoProof`.** Constructs the foundational proof-carrying-code
   semantic type `peanoProofSemTy` classifying canonical `(d, φ)` pairs verified by
   `checkProofPeanoNat`, proving exact correspondence with `Bootstrapping.Proof Peano` and
   `FiniteObstruction.badCode`, and pairing `strongRec1AST` course-of-values recursion with
   the Banach step-indexed fixpoint `fixSemTy`.
3. **Bridge to `PNP.AlternationCKS81Atlas` / `PNP.CKSAlternatingTMCore`.** Realizes the
   CBV iso-recursive calculus directly as a concrete deterministic configuration-graph machine
   `rexprDTM : DTM RExpr`, proving that semantic type safety rules out every rejecting (stuck)
   state, terminating runs accept in `rexprDTM.toATM.eval`, and well-typed diverging `omega`
   never halts (`¬ rexprDTM.toATM.HaltsIn t omega`), contrasting with the total halting
   alternating QBF evaluator `AlternationCKS81Atlas.qbfATM_halts`.
4. **Bridge to `PNP.SelfReduciblePSPACE`.** Characterizes global QBF self-reduction soundness
   (`passesQBFLocalTests_iff_correct`) as exact extensional equality of semantic types
   `qbfCandidateSemTy run = qbfTruthSemTy`, and separates `spoofTrue` from `qbfTruthSemTy`.
5. **Bridge to `PNP.GrandBarrierSynthesis`.** Embeds satisfiable Boolean formulas into a
   step-indexed semantic type `satFormulaSemTy` inhabited by every padded tautology
   `GrandBarrierSynthesis.tautFormula N₀` with active-variable SAT agreement
   (`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1`).

## Prior Art and Scope Caveats

* Prior art: Appel & McAllester (2001), Ahmed (2004, 2006) step-indexed logical relations,
  Dreyer–Ahmed–Birkedal (2011), Jung et al. (*Iris*), and prior Coq/Agda/Lean step-indexed
  semantic soundness developments.
* Scope: this formalization treats the pure CBV iso-recursive lambda calculus (`RTy`, `RExpr`)
  with natural numbers, products, sums, and unrestricted `μX. τ`; it does not formalize
  imperative mutable references, impredicative System F polymorphism, or machine-code
  instruction sets from the full FPCC compiler pipeline.
-/

namespace PNP.StepIndexedTypesAppelMcAllester01Atlas

open PNP.AM01RecursiveTypesSyntaxCore
open PNP.AM01StepIndexedModelCore
open PNP.AM01FundamentalLemmaSoundnessTheorem

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` -/

/-- Encode a binary word `List Bool` as an iso-recursive `natListTy` canonical value
(mapping `false ↦ 0` and `true ↦ 1`). -/
def encodeBoolList (bs : List Bool) : RExpr :=
  encodeNatList (bs.map Bool.toNat)

/-- Every encoded binary word is a canonical CBV value. -/
theorem isVal_encodeBoolList (bs : List Bool) : IsVal (encodeBoolList bs) :=
  isVal_encodeNatList (bs.map Bool.toNat)

/-- Every encoded binary word is syntactically well-typed at `natListTy`. -/
theorem hasType_encodeBoolList (bs : List Bool) : HasType [] (encodeBoolList bs) natListTy :=
  hasType_encodeNatList (bs.map Bool.toNat)

/-- `encodeNatList` is injective on `List Nat`. -/
theorem encodeNatList_injective : ∀ {xs ys : List Nat},
    encodeNatList xs = encodeNatList ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | x :: xs, y :: ys, h => by
    simp only [encodeNatList, consList, RExpr.fold.injEq, RExpr.inr.injEq,
      RExpr.pair.injEq, RExpr.natLit.injEq] at h
    exact congrArg₂ List.cons h.1 (encodeNatList_injective h.2)

/-- `encodeBoolList` is injective on `List Bool`. -/
theorem encodeBoolList_injective {xs ys : List Bool}
    (h : encodeBoolList xs = encodeBoolList ys) : xs = ys := by
  have hnat : xs.map Bool.toNat = ys.map Bool.toNat := encodeNatList_injective h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => cases hnat
  | cons x xs ih =>
    cases ys with
    | nil => cases hnat
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hnat
      have hxy : x = y := by cases x <;> cases y <;> simp_all
      exact congrArg₂ List.cons hxy (ih (congrArg encodeNatList hnat.2) hnat.2)

/-- Semantic type refinement of `natListTy` accepting exactly those encoded binary words
accepted by the compiled DFA `PNP.FiniteAutomata.compile words`. -/
def dfaSemTy (words : List (List Bool)) : SemTy where
  pred _ v := ∃ bs : List Bool, v = encodeBoolList bs ∧ PNP.FiniteAutomata.decideWord words bs = true
  isVal := fun ⟨bs, hv, _⟩ => hv ▸ isVal_encodeBoolList bs
  down _ h := h

/-- Membership of `encodeBoolList bs` in `dfaSemTy words` at any step `k` holds iff `bs ∈ words`. -/
theorem dfaSemTy_iff_mem_words (words : List (List Bool)) (k : Nat) (bs : List Bool) :
    (dfaSemTy words).pred k (encodeBoolList bs) ↔ bs ∈ words := by
  constructor
  · rintro ⟨bs', heq, hdec⟩
    have hbs : bs = bs' := encodeBoolList_injective heq
    subst hbs
    exact (PNP.FiniteAutomata.decideWord_iff words bs).mp hdec
  · intro hmem
    exact ⟨bs, rfl, (PNP.FiniteAutomata.decideWord_iff words bs).mpr hmem⟩

/-- Membership in `dfaSemTy words` agrees exactly with DFA acceptance of `compile words`. -/
theorem dfaSemTy_iff_compile_accepts (words : List (List Bool)) (k : Nat) (bs : List Bool) :
    (dfaSemTy words).pred k (encodeBoolList bs) ↔
      bs ∈ (PNP.FiniteAutomata.compile words).accepts := by
  rw [dfaSemTy_iff_mem_words, PNP.FiniteAutomata.compile_accepts]

/-- Finite-state DFA semantic types are completely step-invariant across all step indices. -/
theorem dfaSemTy_step_invariant (words : List (List Bool)) (k₁ k₂ : Nat) (v : RExpr) :
    (dfaSemTy words).pred k₁ v ↔ (dfaSemTy words).pred k₂ v :=
  Iff.rfl

/-- Contrast with the later modality `▷`: for any rejected word `bs ∉ words`,
`encodeBoolList bs` is accepted by `laterSemTy (dfaSemTy words)` at step `0` (as a value)
yet rejected at every positive step `k + 1`. -/
theorem laterSemTy_dfaSemTy_strict_shift (words : List (List Bool)) {bs : List Bool}
    (hnot : bs ∉ words) :
    (laterSemTy (dfaSemTy words)).pred 0 (encodeBoolList bs) ∧
    ∀ k : Nat, ¬ (laterSemTy (dfaSemTy words)).pred (k + 1) (encodeBoolList bs) := by
  refine ⟨(laterSemTy_zero_iff _ _).mpr (isVal_encodeBoolList bs), fun k h => ?_⟩
  rw [laterSemTy_succ_iff, dfaSemTy_iff_mem_words] at h
  exact hnot h

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` -/

/-- Foundational proof-carrying-code semantic type classifying canonical natural-number pairs
`⟨d, φ⟩` such that `PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true`. -/
def peanoProofSemTy : SemTy where
  pred _ v :=
    ∃ d φ : Nat, v = .pair (.natLit d) (.natLit φ) ∧
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true
  isVal := fun ⟨d, φ, hv, _⟩ => hv ▸ IsVal.pair (IsVal.natLit d) (IsVal.natLit φ)
  down _ h := h

/-- Membership of `⟨d, φ⟩` in `peanoProofSemTy` at any step index `k` is equivalent to
`checkProofPeanoNat d φ = true`. -/
theorem peanoProofSemTy_iff_check (k d φ : Nat) :
    peanoProofSemTy.pred k (.pair (.natLit d) (.natLit φ)) ↔
      PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true := by
  constructor
  · rintro ⟨d', φ', heq, hchk⟩
    simp only [RExpr.pair.injEq, RExpr.natLit.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact hchk
  · intro hchk
    exact ⟨d, φ, rfl, hchk⟩

/-- Exact equivalence between `peanoProofSemTy` membership and Tait/LK2 Peano proofhood
`Bootstrapping.Proof Peano d φ`. -/
theorem peanoProofSemTy_iff_proof (k d φ : Nat) :
    peanoProofSemTy.pred k (.pair (.natLit d) (.natLit φ)) ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ := by
  rw [peanoProofSemTy_iff_check, PNP.ComputablePeanoProof.checkProofPeanoNat_iff]

/-- Specialization to Gödel code `13 = ⌜⊥⌝`: `⟨m, 13⟩` inhabits `peanoProofSemTy` iff `m`
is a `FiniteObstruction.badCode` (a Peano proof of falsum). -/
theorem peanoProofSemTy_badCode_iff (k m : Nat) :
    peanoProofSemTy.pred k (.pair (.natLit m) (.natLit 13)) ↔
      PNP.FiniteObstruction.badCode m := by
  rw [peanoProofSemTy_iff_check, PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff]

/-- Course-of-values strong-recursion duality: `ComputablePeanoProof.strongRec1AST` unfolds
value `n` from strictly smaller history entries `< n`, paralleling the Banach step-indexed
fixpoint `fixSemTy` stabilizing step `k` from strictly smaller approximants. -/
theorem strongRec_and_banach_step_duality (step : PNP.ReifiedPartrec.PrimrecAST) (n : Nat)
    (F : SemTy → SemTy) (hF : Contractive F) :
    PNP.ReifiedPartrec.evalAST (PNP.ComputablePeanoProof.strongRec1AST step) n =
      PNP.ReifiedPartrec.evalAST step
        (Nat.pair n (PNP.ReifiedPartrec.listCode
          ((List.range n).map
            (PNP.ReifiedPartrec.evalAST (PNP.ComputablePeanoProof.strongRec1AST step))))) ∧
    SemTyApprox n (fixSemTy F hF) (iterSemTy F n) ∧
    F (fixSemTy F hF) = fixSemTy F hF :=
  ⟨PNP.ComputablePeanoProof.evalAST_strongRec1AST step n,
    fixSemTy_approx_iter F hF n, fixSemTy_eq F hF⟩

/-! ## Section 3: Bridge to `PNP.AlternationCKS81Atlas` (`CKSAlternatingTMCore.DTM`) -/

/-- The iso-recursive CBV calculus realized directly as a deterministic configuration-graph
machine `DTM RExpr` in the sense of `PNP.CKSAlternatingTMCore`: canonical values accept
(`some true`), stuck non-values reject (`some false`), and stepping terms transition via
`stepFn`. -/
def rexprDTM : PNP.CKSAlternatingTMCore.DTM RExpr where
  halt e :=
    if isValB e then some true
    else if (stepFn e).isNone then some false
    else none
  step e := (stepFn e).getD e

/-- The induced alternating machine `rexprDTM.toATM` is deterministic. -/
theorem rexprDTM_isDet : rexprDTM.toATM.IsDet :=
  PNP.CKSAlternatingTMCore.DTM.toATM_isDet rexprDTM

/-- `rexprDTM` accepts `e` iff `e` is a canonical value. -/
theorem rexprDTM_halt_accept_iff (e : RExpr) : rexprDTM.halt e = some true ↔ IsVal e := by
  simp only [rexprDTM]
  cases hv : isValB e with
  | true =>
    simp only [ite_true, true_iff]
    exact (isValB_eq_true_iff e).mp hv
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    constructor
    · intro h
      split at h <;> cases h
    · intro hval
      rw [(isValB_eq_true_iff e).mpr hval] at hv
      cases hv

/-- `rexprDTM` rejects `e` iff `e` is stuck (`IsStuck e`). -/
theorem rexprDTM_halt_reject_iff (e : RExpr) : rexprDTM.halt e = some false ↔ IsStuck e := by
  simp only [rexprDTM, ← isStuckB_eq_true_iff, isStuckB]
  cases hv : isValB e with
  | true =>
    simp
  | false =>
    cases hs : stepFn e with
    | none => simp
    | some e' => simp

/-- `rexprDTM` is active (`halt e = none`) iff `e` takes a CBV reduction step. -/
theorem rexprDTM_halt_none_iff (e : RExpr) :
    rexprDTM.halt e = none ↔ ∃ e', RStep e e' := by
  simp only [rexprDTM]
  cases hv : isValB e with
  | true =>
    simp only [ite_true, reduceCtorEq, false_iff, not_exists]
    exact fun e' hs => isVal_irreducible ((isValB_eq_true_iff e).mp hv) e' hs
  | false =>
    cases hs : stepFn e with
    | none =>
      simp only [Bool.false_eq_true, ite_false, Option.isNone_none, ite_true, reduceCtorEq,
        false_iff, not_exists]
      exact fun e' hstep => by rw [stepFn_of_rstep hstep] at hs; cases hs
    | some e' =>
      simp only [Bool.false_eq_true, ite_false, Option.isNone_some, true_iff]
      exact ⟨e', rstep_of_stepFn hs⟩

/-- **Semantic Type Safety ⇒ Zero Rejecting Machine States:**
Every state reachable from a semantically well-typed closed program `[] ⊨ e : τ` is never a
rejecting state of `rexprDTM` (nor mode `.rej` of `rexprDTM.toATM`). -/
theorem semantic_safety_rexprDTM_no_reject {e : RExpr} {τ : RTy}
    (h : SemHasType [] e τ) {k : Nat} {e' : RExpr} (hrun : RStepN k e e') :
    rexprDTM.halt e' ≠ some false ∧ rexprDTM.toATM.mode e' ≠ .rej := by
  have hns : ¬ IsStuck e' := (safe_iff_no_stuck e).mp (semantic_type_safety h) k e' hrun
  have hne : rexprDTM.halt e' ≠ some false := fun hr => hns ((rexprDTM_halt_reject_iff e').mp hr)
  refine ⟨hne, fun hmode => ?_⟩
  simp only [PNP.CKSAlternatingTMCore.DTM.toATM] at hmode
  cases hh : rexprDTM.halt e' with
  | none => rw [hh] at hmode; cases hmode
  | some b =>
    cases b with
    | true => rw [hh] at hmode; cases hmode
    | false => exact hne hh

/-- Any CBV evaluation `RStepN k e v` to a value `v` is accepted by `rexprDTM.run t e` and
`rexprDTM.toATM.eval t e` for every depth `t ≥ k`. -/
theorem rexprDTM_accepts_of_rstepN_val :
    ∀ {k t : Nat} {e v : RExpr}, k ≤ t → RStepN k e v → IsVal v →
      rexprDTM.run t e = true ∧ rexprDTM.toATM.eval t e = true
  | 0, t, e, v, _, hrun, hv => by
    cases hrun
    have hacc : rexprDTM.halt e = some true := (rexprDTM_halt_accept_iff e).mpr hv
    have hrun_eq : rexprDTM.run t e = true := by
      cases t with
      | zero => simp [PNP.CKSAlternatingTMCore.DTM.run, hacc]
      | succ t' => simp [PNP.CKSAlternatingTMCore.DTM.run, hacc]
    rw [PNP.CKSAlternatingTMCore.DTM.eval_toATM]
    exact ⟨hrun_eq, hrun_eq⟩
  | k + 1, t, e, v, hkt, hrun, hv => by
    cases t with
    | zero => exact False.elim (Nat.not_succ_le_zero k hkt)
    | succ t' =>
      cases hrun with
      | @step _ _ e₂ _ hs hr =>
        have hnone : rexprDTM.halt e = none := (rexprDTM_halt_none_iff e).mpr ⟨e₂, hs⟩
        have hstep_eq : rexprDTM.step e = e₂ := by
          simp [rexprDTM, stepFn_of_rstep hs]
        have ih := rexprDTM_accepts_of_rstepN_val (Nat.le_of_succ_le_succ hkt) hr hv
        have hrun_eq : rexprDTM.run (t' + 1) e = true := by
          simp only [PNP.CKSAlternatingTMCore.DTM.run, hnone, hstep_eq]
          exact ih.1
        rw [PNP.CKSAlternatingTMCore.DTM.eval_toATM]
        exact ⟨hrun_eq, hrun_eq⟩

/-- **Partial Soundness vs Total Halting (`omega` vs `qbfATM`):**
The negative-recursive term `omega` is well-typed at every type and never rejects in
`rexprDTM`, yet `rexprDTM.toATM.HaltsIn t omega` is FALSE for every depth `t : ℕ` (in sharp
contrast to the total halting alternating evaluator `AlternationCKS81Atlas.qbfATM_halts`). -/
theorem omega_never_halts_in_rexprDTM :
    ∀ t : Nat, ¬ rexprDTM.toATM.HaltsIn t omega ∧ ¬ rexprDTM.toATM.HaltsIn t omegaMid
  | 0 => by
    have h1 : rexprDTM.halt omega = none := (rexprDTM_halt_none_iff omega).mpr ⟨omegaMid, omega_step1⟩
    have h2 : rexprDTM.halt omegaMid = none := (rexprDTM_halt_none_iff omegaMid).mpr ⟨omega, omega_step2⟩
    constructor <;> intro h <;>
      simp [PNP.CKSAlternatingTMCore.ATM.HaltsIn, PNP.CKSAlternatingTMCore.DTM.toATM,
        PNP.CKSAlternatingTMCore.DTM.modeOf, h1, h2] at h
  | t + 1 => by
    have ih := omega_never_halts_in_rexprDTM t
    have h1 : rexprDTM.halt omega = none := (rexprDTM_halt_none_iff omega).mpr ⟨omegaMid, omega_step1⟩
    have h2 : rexprDTM.halt omegaMid = none := (rexprDTM_halt_none_iff omegaMid).mpr ⟨omega, omega_step2⟩
    have hs1 : rexprDTM.step omega = omegaMid := by simp [rexprDTM, stepFn_of_rstep omega_step1]
    have hs2 : rexprDTM.step omegaMid = omega := by simp [rexprDTM, stepFn_of_rstep omega_step2]
    constructor
    · intro h
      simp only [PNP.CKSAlternatingTMCore.ATM.HaltsIn, PNP.CKSAlternatingTMCore.DTM.toATM,
        PNP.CKSAlternatingTMCore.DTM.modeOf, h1, hs1, reduceCtorEq, false_or,
        List.mem_singleton, forall_eq] at h
      exact ih.2 h
    · intro h
      simp only [PNP.CKSAlternatingTMCore.ATM.HaltsIn, PNP.CKSAlternatingTMCore.DTM.toATM,
        PNP.CKSAlternatingTMCore.DTM.modeOf, h2, hs2, reduceCtorEq, false_or,
        List.mem_singleton, forall_eq] at h
      exact ih.1 h

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` -/

open PNP.FiniteSearch in
/-- Ground-truth QBF semantic type classifying canonical pairs
`⟨encodeBoolList (encodeQBF qs f), evalQBF qs f⟩`. -/
def qbfTruthSemTy : SemTy where
  pred _ v :=
    ∃ (qs : List Bool) (f : Formula qs.length),
      v = .pair (encodeBoolList (PNP.SelfReduciblePSPACE.encodeQBF qs f))
        (.natLit (PNP.SelfReduciblePSPACE.evalQBF qs f).toNat)
  isVal := fun ⟨_, _, hv⟩ =>
    hv ▸ IsVal.pair (isVal_encodeBoolList _) (IsVal.natLit _)
  down _ h := h

open PNP.FiniteSearch in
/-- Candidate QBF semantic type classifying canonical pairs
`⟨encodeBoolList (encodeQBF qs f), b⟩` produced by a `BoundedQBFCandidate`. -/
def qbfCandidateSemTy (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate) : SemTy where
  pred _ v :=
    ∃ (qs : List Bool) (f : Formula qs.length) (b : Bool),
      run qs f = some b ∧
      v = .pair (encodeBoolList (PNP.SelfReduciblePSPACE.encodeQBF qs f)) (.natLit b.toNat)
  isVal := fun ⟨_, _, b, _, hv⟩ =>
    hv ▸ IsVal.pair (isVal_encodeBoolList _) (IsVal.natLit b.toNat)
  down _ h := h

open PNP.FiniteSearch in
/-- **Local Self-Reduction ⇔ Semantic Type Equality:**
A `BoundedQBFCandidate` passes every local QBF self-reduction check (`qbfLocalTest`)
if and only if its semantic graph `qbfCandidateSemTy run` equals `qbfTruthSemTy`. -/
theorem qbfLocalTest_iff_semTy_eq (run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate) :
    (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
      qbfCandidateSemTy run = qbfTruthSemTy := by
  rw [PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct]
  constructor
  · intro hcorr
    apply SemTy.ext
    intro k v
    simp only [qbfCandidateSemTy, qbfTruthSemTy]
    constructor
    · rintro ⟨qs, f, b, hrun, rfl⟩
      rw [hcorr qs f] at hrun
      cases hrun
      exact ⟨qs, f, rfl⟩
    · rintro ⟨qs, f, rfl⟩
      exact ⟨qs, f, PNP.SelfReduciblePSPACE.evalQBF qs f, hcorr qs f, rfl⟩
  · intro heq qs f
    have hmem : (qbfCandidateSemTy run).pred 0
        (.pair (encodeBoolList (PNP.SelfReduciblePSPACE.encodeQBF qs f))
          (.natLit (PNP.SelfReduciblePSPACE.evalQBF qs f).toNat)) := by
      rw [heq]
      exact ⟨qs, f, rfl⟩
    rcases hmem with ⟨qs', f', b, hrun, hpair⟩
    simp only [RExpr.pair.injEq, RExpr.natLit.injEq] at hpair
    have hword : PNP.SelfReduciblePSPACE.encodeQBF qs f =
        PNP.SelfReduciblePSPACE.encodeQBF qs' f' :=
      encodeBoolList_injective hpair.1
    have hsig := PNP.SelfReduciblePSPACE.encodeQBF_injective hword
    cases hsig
    have hb : b = PNP.SelfReduciblePSPACE.evalQBF qs f := by
      cases b <;> cases h : PNP.SelfReduciblePSPACE.evalQBF qs f <;> simp_all
    subst hb
    exact hrun

/-- The one-sided spoofer `PNP.SelfReduciblePSPACE.spoofTrue` fails semantic equality with
`qbfTruthSemTy`, separated concretely on the closed false formula `.falsum`. -/
theorem spoofTrue_semTy_ne_truth :
    qbfCandidateSemTy PNP.SelfReduciblePSPACE.spoofTrue ≠ qbfTruthSemTy := by
  intro heq
  have hcorr :=
    (PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct _).mp
      ((qbfLocalTest_iff_semTy_eq _).mpr heq)
  have hfalse := hcorr [] .falsum
  simp [PNP.SelfReduciblePSPACE.spoofTrue, PNP.SelfReduciblePSPACE.evalQBF,
    PNP.FiniteSearch.Formula.eval] at hfalse

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` and Unified Atlas -/

open PNP.FiniteSearch in
/-- Semantic type classifying encoded satisfiable Boolean formulas `SATCertificate.encodeFormula f`
(equivalently, formulas accepted by `WhiteBoxTableauDiagonal.satActiveVars`). -/
def satFormulaSemTy : SemTy where
  pred _ v :=
    ∃ (n : Nat) (f : Formula n),
      v = encodeBoolList (PNP.SATCertificate.encodeFormula f) ∧
      PNP.FiniteSearch.sat f = true
  isVal := fun ⟨_, _, hv, _⟩ => hv ▸ isVal_encodeBoolList _
  down _ h := h

/-- Every padded tautology `GrandBarrierSynthesis.tautFormula N₀` inhabits `satFormulaSemTy`
at every step index `k`, has `satActiveVars = true` via the choice-free constructive core
`GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1`, and carries
encoding length `≥ N₀` (`GrandBarrierSynthesis.tautBits_length_ge`). -/
theorem tautFormula_in_satFormulaSemTy (N₀ k : Nat) :
    satFormulaSemTy.pred k
      (encodeBoolList (PNP.SATCertificate.encodeFormula (PNP.GrandBarrierSynthesis.tautFormula N₀))) ∧
    PNP.WhiteBoxTableauDiagonal.satActiveVars (PNP.GrandBarrierSynthesis.tautFormula N₀) = true ∧
    N₀ ≤ (PNP.GrandBarrierSynthesis.tautBits N₀).length := by
  have hsat := PNP.GrandBarrierSynthesis.sat_tautFormula N₀
  have hact := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1
    (PNP.GrandBarrierSynthesis.tautFormula N₀)
  exact ⟨⟨0, PNP.GrandBarrierSynthesis.tautFormula N₀, rfl, hsat⟩,
    hact.trans hsat, PNP.GrandBarrierSynthesis.tautBits_length_ge N₀⟩

/-- **Constructive (`Classical.choice`-Free) Appel–McAllester 2001 Core Atlas:**
Bundles the Banach step-indexed fixpoint theorem, the Fundamental Lemma for iso-recursive types,
unconditional semantic type safety, both semantic-only escape hatches, negative-recursion
`omega` safety/divergence and `fixComb` typing, non-contractive sharpness (unguarded `μX. X`,
unguarded `X → Nat`, Cantor's theorem, unguarded vs guarded Heyting negation), and the
executable factorial and recursive list traces. -/
theorem appel_mcallester_2001_core_atlas :
    (∀ (F : SemTy → SemTy) (hF : Contractive F),
      F (fixSemTy F hF) = fixSemTy F hF ∧ ∀ T, F T = T → T = fixSemTy F hF) ∧
    (∀ {Γ e τ}, HasType Γ e τ → SemHasType Γ e τ) ∧
    (∀ {e τ}, SemHasType [] e τ → Safe e) ∧
    (SemHasType [] deadBranchExpr .nat ∧ ¬ ∃ τ, HasType [] deadBranchExpr τ) ∧
    (SemHasType [] polyIdExpr (.prod .nat (.arr .nat .nat)) ∧ ¬ ∃ τ, HasType [] polyIdExpr τ) ∧
    ((∀ τ, HasType [] omega τ) ∧ Safe omega ∧ ∀ k v, RStepN k omega v → ¬ IsVal v) ∧
    (¬ Contractive (fun T => arrSemTy T natSemTy) ∧
      ¬ (∃ T : SemTy, heytingNegSemTy T = T) ∧
      (∃ k ≤ 150, RStepN k (.app factTerm (.natLit 4)) (.natLit 24)) ∧
      (∃ k ≤ 150, RStepN k (.app listSumTerm (encodeNatList [1, 2, 3])) (.natLit 6))) :=
  ⟨fun F hF => ⟨fixSemTy_eq F hF, fun _ hfix => fixSemTy_unique F hF hfix⟩,
    fun h => fundamental_lemma h,
    fun h => semantic_type_safety h,
    ⟨deadBranchExpr_semHasType, deadBranchExpr_not_hasType⟩,
    ⟨polyIdExpr_semHasType, polyIdExpr_not_hasType⟩,
    ⟨hasType_omega, omega_safe, omega_never_terminates⟩,
    ⟨unguarded_arr_not_contractive, heytingNeg_no_fixpoint, fact_eval_4, listSum_eval_123⟩⟩

/-- **Full Five-Bridge Appel–McAllester 2001 Atlas:**
Unites the core step-indexed soundness development with all five structural bridges to
`PNP.FiniteAutomata`, `PNP.ComputablePeanoProof`, `PNP.AlternationCKS81Atlas` /
`PNP.CKSAlternatingTMCore`, `PNP.SelfReduciblePSPACE`, and `PNP.GrandBarrierSynthesis`. -/
theorem appel_mcallester_2001_five_bridge_atlas :
    (∀ words k bs, (dfaSemTy words).pred k (encodeBoolList bs) ↔
      bs ∈ (PNP.FiniteAutomata.compile words).accepts) ∧
    (∀ k d φ, peanoProofSemTy.pred k (.pair (.natLit d) (.natLit φ)) ↔
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    (rexprDTM.toATM.IsDet ∧ (∀ t, ¬ rexprDTM.toATM.HaltsIn t omega) ∧
      ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.CKSAPTimeEqPSPACETheorem.qbfATM.HaltsIn qs.length ⟨qs, f⟩) ∧
    ((∀ run, (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        qbfCandidateSemTy run = qbfTruthSemTy) ∧
      qbfCandidateSemTy PNP.SelfReduciblePSPACE.spoofTrue ≠ qbfTruthSemTy) ∧
    (∀ N₀ k, satFormulaSemTy.pred k
      (encodeBoolList (PNP.SATCertificate.encodeFormula
        (PNP.GrandBarrierSynthesis.tautFormula N₀)))) :=
  ⟨dfaSemTy_iff_compile_accepts,
    peanoProofSemTy_iff_proof,
    ⟨rexprDTM_isDet, fun t => (omega_never_halts_in_rexprDTM t).1,
      PNP.AlternationCKS81Atlas.qbfATM_halts⟩,
    ⟨qbfLocalTest_iff_semTy_eq, spoofTrue_semTy_ne_truth⟩,
    fun N₀ k => (tautFormula_in_satFormulaSemTy N₀ k).1⟩

end PNP.StepIndexedTypesAppelMcAllester01Atlas
