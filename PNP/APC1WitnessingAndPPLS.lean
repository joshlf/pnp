/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.APC1WitnessingCore

/-!
# `T¹₂ + WPHP(PV₁) ↔ PPLS` Bidirectional Equivalence and Relativized `dWPHP` Separations

This module extends `PNP.APC1WitnessingCore` to mechanize the Jeřábek (*APAL* 157(2–3):195–218,
2009; *APAL* 129(1–3):1–37, 2004; *JSL* 72(3):959–993, 2007) bidirectional witnessing
characterization of `T¹₂ + WPHP(PV₁)` and relativized black-box query separations:

1. **`T¹₂ + WPHP(PV₁) ↔ PPLS` Bidirectional Equivalence (`t12_plus_wphp_iff_ppls`, Jeřábek 2009):**
   - Defines `T12PlusWPHPProof` (`PV₁(Th_∀) + PLS + WPHP`), embeds `PV₁ + PLS` and `PV₁ + WPHP`,
     extracts `PV1PPLSInstance 1` + `BoundedTuringReduces` (`t12PlusWPHP_witnessing`), compiles
     `BoundedTuringReduces` back into `T12PlusWPHPProof` (`boundedTuring_to_t12PlusWPHP`), and
     derives `sWPHP`, `LossyCode`, `rWPHP`, `CLS`, and `PPLS` inside `T¹₂ + WPHP(PV₁)`.
2. **Relativized Separation (`dWPHP(α)` / `WPHP(α)` vs `PLS(α)` vs `S¹₂(α)`):**
   - Combines `s12Alpha_strictly_below_wphp`, `s12Alpha_strictly_below_t12Alpha`, `APX₁(α) ⊬ rWPHP(α)`
     vs `APC₁(α) ⊢ rWPHP(α)`, and a choice-free deterministic query lower bound showing `< a` black-box
     queries cannot isolate an avoided element of `[0, 2 * a)` (`dwphp_deterministic_query_lower_bound`).

Note: `cslib-frontier` (`Computability/Complexity/Classes/PH/SipserLautemann.lean`,
`Computability/Complexity/RangeAvoidance.lean`) formalizes standard-model Sipser–Lautemann and
range avoidance; here we formalize `T¹₂ + WPHP(PV₁) ↔ PPLS` witnessing and relativized separations.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.APC1WitnessingAndPPLS

open PNP.PV1BoundedArithmetic
open PNP.KPTStudentTeacherAndT12PLS
open PNP.TFNPBoundedArithLattice
open PNP.APC1ApproxCounting
open PNP.APC1RandomizedComplexity
open PNP.ProbabilisticBoundedArithmeticAPX1
open PNP.RelativizedBoundedArithmetic
open PNP.WeakPigeonholeTFNPSubclasses
open PNP.APC1WitnessingCore

/-! ## Section 3: `T¹₂ + WPHP(PV₁) ↔ PPLS` Bidirectional Characterization (Jeřábek 2009) -/

/-- Congruence lemma for evaluating `pairBoundTerm`. -/
private theorem evalTermPure_pairBoundTerm_congr {ctx₁ ctx₂ : Nat}
    {ρ₁ : Fin ctx₁ → Nat} {ρ₂ : Fin ctx₂ → Nat}
    {a₁ b₁ : PV1Term false ctx₁} {a₂ b₂ : PV1Term false ctx₂}
    (ha : evalTermPure ρ₁ a₁ = evalTermPure ρ₂ a₂)
    (hb : evalTermPure ρ₁ b₁ = evalTermPure ρ₂ b₂) :
    evalTermPure ρ₁ (pairBoundTerm a₁ b₁) = evalTermPure ρ₂ (pairBoundTerm a₂ b₂) := by
  change evalTerm defaultOracleFamily ρ₁ (pairBoundTerm a₁ b₁) =
    evalTerm defaultOracleFamily ρ₂ (pairBoundTerm a₂ b₂)
  simp only [pairBoundTerm, evalTerm, evalPV1, vec2, Fin.val_zero, Fin.val_one,
    ↓reduceIte, Nat.one_ne_zero, evalPV1_max2Func, evalTerm_s1Term, smash,
    bitLen_evalPV1_iterS1, bitLen_zero, Nat.zero_add, bitLen_s1]
  have h1 : evalTerm defaultOracleFamily ρ₁ a₁ = evalTerm defaultOracleFamily ρ₂ a₂ := ha
  have h2 : evalTerm defaultOracleFamily ρ₁ b₁ = evalTerm defaultOracleFamily ρ₂ b₂ := hb
  rw [h1, h2]

/-- Pack any `PV1PPLSInstance ctx` into an equivalent unary `PV1PPLSInstance 1`. -/
def packPPLSArity1 {ctx : Nat} (P : PV1PPLSInstance ctx) : PV1PPLSInstance 1 where
  pls := AxInstance.packArity1 (ax := .pls) P.pls
  pwpp := AxInstance.packArity1 (ax := .wphp) P.pwpp

/-- Packing a `PV1PPLSInstance` to arity `1` preserves `IsSolution` on packed inputs. -/
theorem packPPLSArity1_isSolution_iff {ctx : Nat} (P : PV1PPLSInstance ctx)
    (ρ : Fin ctx → Nat) (y : Nat) :
    (packPPLSArity1 P).toSearchProblem.IsSolution
      (fun _ => evalTermPure ρ (packTermVec PV1Term.var)) y ↔
      P.toSearchProblem.IsSolution ρ y := by
  rw [PV1PPLSInstance.toSearchProblem_isSolution_iff,
    PV1PPLSInstance.toSearchProblem_isSolution_iff]
  have hplsF : ∀ a, (AxInstance.packArity1 (ax := .pls) P.pls).IsLocalOpt
      (fun _ => evalTermPure ρ (packTermVec PV1Term.var)) a ↔ P.pls.IsLocalOpt ρ a := fun a => by
    have h := AxInstance.packArity1_isSolution_iff (ax := .pls) P.pls ρ a
    dsimp only [AxInstance.toSearchProblem] at h
    rwa [plsToSearchProblem_isSolution_iff, plsToSearchProblem_isSolution_iff] at h
  have hpwppF : ∀ a, (AxInstance.packArity1 (ax := .wphp) P.pwpp).IsSolution
      (fun _ => evalTermPure ρ (packTermVec PV1Term.var)) a ↔ P.pwpp.IsSolution ρ a := fun a => by
    have h := AxInstance.packArity1_isSolution_iff (ax := .wphp) P.pwpp ρ a
    dsimp only [AxInstance.toSearchProblem] at h
    rwa [PV1WeakPigeonInstance.toSearchProblem_isSolution_iff,
      PV1WeakPigeonInstance.toSearchProblem_isSolution_iff] at h
  have hwbd : evalTermPure (fun _ => evalTermPure ρ (packTermVec PV1Term.var))
      (packPPLSArity1 P).witBound = evalTermPure ρ P.witBound := by
    let σ : Fin ctx → PV1Term false 1 := unpackTermAt (.var 0)
    have henv : (fun i : Fin ctx =>
        evalTermPure (fun _ : Fin 1 => evalTermPure ρ (packTermVec PV1Term.var)) (σ i)) = ρ := by
      funext i
      have hrec : ∀ {k : Nat} (t : PV1Term false ctx) (u : Fin k),
          evalTermPure (fun _ : Fin 1 => evalTermPure ρ t) (unpackTermAt (.var 0) u) =
            evalTermPure ρ (unpackTermAt t u) := by
        intro k t u
        induction k generalizing t with
        | zero => exact Fin.elim0 u
        | succ m ih =>
            cases u using Fin.cases with
            | zero =>
                simp only [unpackTermAt, Fin.cases_zero, evalTermPure_fstTerm, evalTermPure_var]
            | succ r =>
                simp only [unpackTermAt, Fin.cases_succ]
                have hstep : ∀ {k' : Nat} (a b : PV1Term false 1) (u' : Fin k'),
                    evalTermPure (fun _ : Fin 1 => evalTermPure ρ t) a =
                    evalTermPure (fun _ : Fin 1 => evalTermPure ρ (sndTerm t)) b →
                    evalTermPure (fun _ : Fin 1 => evalTermPure ρ t) (unpackTermAt a u') =
                    evalTermPure (fun _ : Fin 1 => evalTermPure ρ (sndTerm t))
                      (unpackTermAt b u') := by
                  intro k' a b u' heq
                  induction k' generalizing a b with
                  | zero => exact Fin.elim0 u'
                  | succ m' ih' =>
                      cases u' using Fin.cases with
                      | zero => simp only [unpackTermAt, Fin.cases_zero, evalTermPure_fstTerm, heq]
                      | succ r' =>
                          simp only [unpackTermAt, Fin.cases_succ]
                          exact ih' (sndTerm a) (sndTerm b) r'
                            (by simp [evalTermPure_sndTerm, heq])
                rw [hstep (sndTerm (.var 0)) (.var 0) r
                  (by simp [evalTermPure_sndTerm, evalTermPure_var])]
                exact ih (sndTerm t) r
      rw [hrec (packTermVec PV1Term.var) i, evalTermPure_unpackTermAt_packTermVec]
      rfl
    have hpb : evalTermPure (fun _ => evalTermPure ρ (packTermVec PV1Term.var))
        (packPPLSArity1 P).pls.bound = evalTermPure ρ P.pls.bound := by
      simp only [packPPLSArity1, AxInstance.packArity1, AxInstance.subst, evalTermPure_subst]
      exact congrArg (fun e => evalTermPure e P.pls.bound) henv
    have hlp : evalTermPure (fun _ => evalTermPure ρ (packTermVec PV1Term.var))
        (packPPLSArity1 P).pwpp.lenParam = evalTermPure ρ P.pwpp.lenParam := by
      simp only [packPPLSArity1, AxInstance.packArity1, AxInstance.subst, evalTermPure_subst]
      exact congrArg (fun e => evalTermPure e P.pwpp.lenParam) henv
    have hdom : evalTermPure (fun _ => evalTermPure ρ (packTermVec PV1Term.var))
        (packPPLSArity1 P).pwpp.domBound = evalTermPure ρ P.pwpp.domBound := by
      simp only [PV1WeakPigeonInstance.domBound, evalTermPure_ones2LenTerm,
        evalTermPure_s1Term, hlp]
    have hw1 : evalTermPure (fun _ => evalTermPure ρ (packTermVec PV1Term.var))
        (packPPLSArity1 P).pwpp.witBound = evalTermPure ρ P.pwpp.witBound :=
      evalTermPure_pairBoundTerm_congr hdom hdom
    simp only [PV1PPLSInstance.witBound]
    exact evalTermPure_pairBoundTerm_congr hpb hw1
  dsimp only [PV1PPLSInstance.IsSolution, packPPLSArity1]
  dsimp only [packPPLSArity1] at hwbd
  rw [hwbd, ← hplsF (fstNat y), ← hpwppF (sndNat y)]

/-- Tagged disjoint union of two unary `PV1PPLSInstance 1` problems (`tag = 0 ↦ P₁`, `tag = 1 ↦ P₂`),
combining `AxInstance.disjointUnion` on `.pls` and `.wphp`. -/
def disjointUnionPPLS (P₁ P₂ : PV1PPLSInstance 1) : PV1PPLSInstance 1 where
  pls := AxInstance.disjointUnion (ax := .pls) P₁.pls P₂.pls
  pwpp := AxInstance.disjointUnion (ax := .wphp) P₁.pwpp P₂.pwpp

/-- Helper: `witBound` of `disjointUnionPPLS P₁ P₂` at tag `0` or tag `1`. -/
private theorem evalTermPure_disjointUnionPPLS_witBound
    (P₁ P₂ : PV1PPLSInstance 1) (tag x : Nat) :
    evalTermPure (fun _ => pairNat tag x) (disjointUnionPPLS P₁ P₂).witBound =
      evalTermPure (fun _ => x) (if tag = 0 then P₁ else P₂).witBound := by
  let J := if tag = 0 then P₁ else P₂
  have hbd : evalTermPure (fun _ => pairNat tag x) (disjointUnionPPLS P₁ P₂).pls.bound =
      evalTermPure (fun _ => x) J.pls.bound := by
    by_cases htag : tag = 0 <;>
      · simp only [disjointUnionPPLS, AxInstance.disjointUnion, J, htag, ↓reduceIte,
          evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
          evalTermPure_var, evalTermPure_zeroTerm, fstNat_pairNat, evalTermPure_subst,
          evalTermPure_sndTerm, sndNat_pairNat]
        try rfl
  have hlp : evalTermPure (fun _ => pairNat tag x) (disjointUnionPPLS P₁ P₂).pwpp.lenParam =
      evalTermPure (fun _ => x) J.pwpp.lenParam := by
    by_cases htag : tag = 0 <;>
      · simp only [disjointUnionPPLS, AxInstance.disjointUnion, J, htag, ↓reduceIte,
          evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
          evalTermPure_var, evalTermPure_zeroTerm, fstNat_pairNat, evalTermPure_subst,
          evalTermPure_sndTerm, sndNat_pairNat]
        try rfl
  have hdom : evalTermPure (fun _ => pairNat tag x) (disjointUnionPPLS P₁ P₂).pwpp.domBound =
      evalTermPure (fun _ => x) J.pwpp.domBound := by
    simp only [PV1WeakPigeonInstance.domBound, evalTermPure_ones2LenTerm,
      evalTermPure_s1Term, hlp]
  have hw1 : evalTermPure (fun _ => pairNat tag x) (disjointUnionPPLS P₁ P₂).pwpp.witBound =
      evalTermPure (fun _ => x) J.pwpp.witBound :=
    evalTermPure_pairBoundTerm_congr hdom hdom
  simp only [PV1PPLSInstance.witBound]
  exact evalTermPure_pairBoundTerm_congr hbd hw1

/-- Left projection of `disjointUnionPPLS` at `pairNat 0 x`. -/
theorem disjointUnionPPLS_left_iff (P₁ P₂ : PV1PPLSInstance 1) (x y : Nat) :
    (disjointUnionPPLS P₁ P₂).toSearchProblem.IsSolution (fun _ => pairNat 0 x) y ↔
      P₁.toSearchProblem.IsSolution (fun _ => x) y := by
  rw [PV1PPLSInstance.toSearchProblem_isSolution_iff,
    PV1PPLSInstance.toSearchProblem_isSolution_iff]
  have hpls := AxInstance.disjointUnion_left_iff (ax := .pls) P₁.pls P₂.pls x (fstNat y)
  have hpwpp := AxInstance.disjointUnion_left_iff (ax := .wphp) P₁.pwpp P₂.pwpp x (sndNat y)
  simp only [AxInstance.toSearchProblem, plsToSearchProblem_isSolution_iff,
    PV1WeakPigeonInstance.toSearchProblem_isSolution_iff] at hpls hpwpp
  have hwbd := evalTermPure_disjointUnionPPLS_witBound P₁ P₂ 0 x
  simp only [↓reduceIte] at hwbd
  dsimp only [PV1PPLSInstance.IsSolution, disjointUnionPPLS]
  dsimp only [disjointUnionPPLS] at hwbd
  rw [hwbd, hpls, hpwpp]

/-- Right projection of `disjointUnionPPLS` at `pairNat 1 x`. -/
theorem disjointUnionPPLS_right_iff (P₁ P₂ : PV1PPLSInstance 1) (x y : Nat) :
    (disjointUnionPPLS P₁ P₂).toSearchProblem.IsSolution (fun _ => pairNat 1 x) y ↔
      P₂.toSearchProblem.IsSolution (fun _ => x) y := by
  rw [PV1PPLSInstance.toSearchProblem_isSolution_iff,
    PV1PPLSInstance.toSearchProblem_isSolution_iff]
  have hpls := AxInstance.disjointUnion_right_iff (ax := .pls) P₁.pls P₂.pls x (fstNat y)
  have hpwpp := AxInstance.disjointUnion_right_iff (ax := .wphp) P₁.pwpp P₂.pwpp x (sndNat y)
  simp only [AxInstance.toSearchProblem, plsToSearchProblem_isSolution_iff,
    PV1WeakPigeonInstance.toSearchProblem_isSolution_iff] at hpls hpwpp
  have hwbd := evalTermPure_disjointUnionPPLS_witBound P₁ P₂ 1 x
  simp only [Nat.one_ne_zero, ↓reduceIte] at hwbd
  dsimp only [PV1PPLSInstance.IsSolution, disjointUnionPPLS]
  dsimp only [disjointUnionPPLS] at hwbd
  rw [hwbd, hpls, hpwpp]

/-- Lift a single `OracleQueryTree 1 ctx` targeting `P₁` into `(disjointUnionPPLS P₁ P₂)` via
`tagQueries zeroTerm`. -/
private theorem oracleTree_ppls_tagLeft (P₁ P₂ : PV1PPLSInstance 1) :
    ∀ {ctx : Nat} (T : OracleQueryTree 1 ctx) (ρ : Fin ctx → Nat) (y : Nat),
      (T.tagQueries zeroTerm).RelEval (disjointUnionPPLS P₁ P₂).toSearchProblem ρ y →
      T.RelEval P₁.toSearchProblem ρ y
  | _, .leaf out, ρ, _, h => by cases h; exact .leaf out ρ
  | _, .branch c t e, ρ, y, h => by
      cases h with
      | branchTrue hc ht => exact .branchTrue hc (oracleTree_ppls_tagLeft P₁ P₂ t ρ y ht)
      | branchFalse hc he => exact .branchFalse hc (oracleTree_ppls_tagLeft P₁ P₂ e ρ y he)
  | _, .ask q cont, ρ, y, h => by
      cases h with
      | ask ha hcont =>
          have hq0 : (fun i : Fin 1 =>
              evalTermPure ρ ((fun _ => pairTerm (zeroTerm.rename Fin.elim0) (q 0)) i)) =
              (fun _ => pairNat 0 (evalTermPure ρ (q 0))) := by
            funext i; fin_cases i
            simp [evalTermPure_pairTerm, evalTermPure_rename, evalTermPure_zeroTerm]
          have hq1 : (fun i : Fin 1 => evalTermPure ρ (q i)) =
              (fun _ => evalTermPure ρ (q 0)) := by
            funext i; fin_cases i; rfl
          rw [hq0, disjointUnionPPLS_left_iff] at ha
          rw [← hq1] at ha
          exact .ask ha (oracleTree_ppls_tagLeft P₁ P₂ cont _ y hcont)

/-- Lift a single `OracleQueryTree 1 ctx` targeting `P₂` into `(disjointUnionPPLS P₁ P₂)` via
`tagQueries oneTerm`. -/
private theorem oracleTree_ppls_tagRight (P₁ P₂ : PV1PPLSInstance 1) :
    ∀ {ctx : Nat} (T : OracleQueryTree 1 ctx) (ρ : Fin ctx → Nat) (y : Nat),
      (T.tagQueries oneTerm).RelEval (disjointUnionPPLS P₁ P₂).toSearchProblem ρ y →
      T.RelEval P₂.toSearchProblem ρ y
  | _, .leaf out, ρ, _, h => by cases h; exact .leaf out ρ
  | _, .branch c t e, ρ, y, h => by
      cases h with
      | branchTrue hc ht => exact .branchTrue hc (oracleTree_ppls_tagRight P₁ P₂ t ρ y ht)
      | branchFalse hc he => exact .branchFalse hc (oracleTree_ppls_tagRight P₁ P₂ e ρ y he)
  | _, .ask q cont, ρ, y, h => by
      cases h with
      | ask ha hcont =>
          have hq0 : (fun i : Fin 1 =>
              evalTermPure ρ ((fun _ => pairTerm (oneTerm.rename Fin.elim0) (q 0)) i)) =
              (fun _ => pairNat 1 (evalTermPure ρ (q 0))) := by
            funext i; fin_cases i
            simp [evalTermPure_pairTerm, evalTermPure_rename, evalTermPure_oneTerm]
          have hq1 : (fun i : Fin 1 => evalTermPure ρ (q i)) =
              (fun _ => evalTermPure ρ (q 0)) := by
            funext i; fin_cases i; rfl
          rw [hq0, disjointUnionPPLS_right_iff] at ha
          rw [← hq1] at ha
          exact .ask ha (oracleTree_ppls_tagRight P₁ P₂ cont _ y hcont)

/-- Syntactic sequent calculus `T12PlusWPHPProof semAx Γ Δ` formalizing `T¹₂ + WPHP(PV₁)`
(`PV₁(Th_∀) + PLS + WPHP`, Jeřábek 2009): lifts `PV₁(Th_∀)` derivations (`liftPV1`), closes under
Gentzen `Σ₁ᵇ` structural/logical/quantifier/cut rules, and adjoins both `PLS` (`axPLS`) and
`WPHP` (`axWPHP`) totality axioms. -/
inductive T12PlusWPHPProof (semAx : Bool) :
    {ctx : Nat} → List (Sigma1bFormula ctx) → List (Sigma1bFormula ctx) → Type
  | liftPV1 {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      (π : PV1PlusAxProof semAx .none Γ Δ) : T12PlusWPHPProof semAx Γ Δ
  | weakenL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : T12PlusWPHPProof semAx Γ Δ) : T12PlusWPHPProof semAx (φ :: Γ) Δ
  | weakenR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : T12PlusWPHPProof semAx Γ Δ) : T12PlusWPHPProof semAx Γ (φ :: Δ)
  | contractL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : T12PlusWPHPProof semAx (φ :: φ :: Γ) Δ) : T12PlusWPHPProof semAx (φ :: Γ) Δ
  | contractR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx}
      (π : T12PlusWPHPProof semAx Γ (φ :: φ :: Δ)) : T12PlusWPHPProof semAx Γ (φ :: Δ)
  | exchangeL {ctx : Nat} {Γ₁ Γ₂ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : T12PlusWPHPProof semAx (Γ₁ ++ φ :: ψ :: Γ₂) Δ) :
      T12PlusWPHPProof semAx (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchangeR {ctx : Nat} {Γ Δ₁ Δ₂ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : T12PlusWPHPProof semAx Γ (Δ₁ ++ φ :: ψ :: Δ₂)) :
      T12PlusWPHPProof semAx Γ (Δ₁ ++ ψ :: φ :: Δ₂)
  | sharpNegL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q : PV1SharpFormula ctx}
      (π : T12PlusWPHPProof semAx Γ (.sharp q :: Δ)) :
      T12PlusWPHPProof semAx (.sharp (.neg q) :: Γ) Δ
  | sharpNegR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q : PV1SharpFormula ctx}
      (π : T12PlusWPHPProof semAx (.sharp q :: Γ) Δ) :
      T12PlusWPHPProof semAx Γ (.sharp (.neg q) :: Δ)
  | sharpConjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (π : T12PlusWPHPProof semAx (.sharp q₁ :: .sharp q₂ :: Γ) Δ) :
      T12PlusWPHPProof semAx (.sharp (.conj q₁ q₂) :: Γ) Δ
  | sharpConjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : T12PlusWPHPProof semAx Γ (.sharp q₁ :: Δ))
      (d₂ : T12PlusWPHPProof semAx Γ (.sharp q₂ :: Δ)) :
      T12PlusWPHPProof semAx Γ (.sharp (.conj q₁ q₂) :: Δ)
  | sharpDisjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : T12PlusWPHPProof semAx (.sharp q₁ :: Γ) Δ)
      (d₂ : T12PlusWPHPProof semAx (.sharp q₂ :: Γ) Δ) :
      T12PlusWPHPProof semAx (.sharp (.disj q₁ q₂) :: Γ) Δ
  | sharpDisjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (π : T12PlusWPHPProof semAx Γ (.sharp q₁ :: .sharp q₂ :: Δ)) :
      T12PlusWPHPProof semAx Γ (.sharp (.disj q₁ q₂) :: Δ)
  | sharpImplL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (d₁ : T12PlusWPHPProof semAx Γ (.sharp q₁ :: Δ))
      (d₂ : T12PlusWPHPProof semAx (.sharp q₂ :: Γ) Δ) :
      T12PlusWPHPProof semAx (.sharp (.impl q₁ q₂) :: Γ) Δ
  | sharpImplR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {q₁ q₂ : PV1SharpFormula ctx}
      (π : T12PlusWPHPProof semAx (.sharp q₁ :: Γ) (.sharp q₂ :: Δ)) :
      T12PlusWPHPProof semAx Γ (.sharp (.impl q₁ q₂) :: Δ)
  | sAllL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)} (t : PV1Term false ctx)
      (π : T12PlusWPHPProof semAx (.sharp (q.subst (substOne t)) :: Γ) Δ) :
      T12PlusWPHPProof semAx (.sharp (.le t (bitLenTerm b)) :: .sharp (.sAll b q) :: Γ) Δ
  | sAllR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)}
      (π : T12PlusWPHPProof semAx
        (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (.sharp q :: Δ.map (Sigma1bFormula.rename Fin.succ))) :
      T12PlusWPHPProof semAx Γ (.sharp (.sAll b q) :: Δ)
  | sExL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)}
      (π : T12PlusWPHPProof semAx
        (.sharp (.le (.var 0) (bitLenTerm (b.rename Fin.succ))) :: .sharp q ::
          Γ.map (Sigma1bFormula.rename Fin.succ))
        (Δ.map (Sigma1bFormula.rename Fin.succ))) :
      T12PlusWPHPProof semAx (.sharp (.sEx b q) :: Γ) Δ
  | sExR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {q : PV1SharpFormula (ctx + 1)} (t : PV1Term false ctx)
      (π : T12PlusWPHPProof semAx Γ (.sharp (q.subst (substOne t)) :: Δ)) :
      T12PlusWPHPProof semAx (.sharp (.le t (bitLenTerm b)) :: Γ) (.sharp (.sEx b q) :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : T12PlusWPHPProof semAx (φ :: ψ :: Γ) Δ) : T12PlusWPHPProof semAx (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (d₁ : T12PlusWPHPProof semAx Γ (φ :: Δ)) (d₂ : T12PlusWPHPProof semAx Γ (ψ :: Δ)) :
      T12PlusWPHPProof semAx Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (d₁ : T12PlusWPHPProof semAx (φ :: Γ) Δ) (d₂ : T12PlusWPHPProof semAx (ψ :: Γ) Δ) :
      T12PlusWPHPProof semAx (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ ψ : Sigma1bFormula ctx}
      (π : T12PlusWPHPProof semAx Γ (φ :: ψ :: Δ)) : T12PlusWPHPProof semAx Γ (.disj φ ψ :: Δ)
  | bExL {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)}
      (π : T12PlusWPHPProof semAx
        (.sharp (.le (.var 0) (b.rename Fin.succ)) :: φ :: Γ.map (Sigma1bFormula.rename Fin.succ))
        (Δ.map (Sigma1bFormula.rename Fin.succ))) :
      T12PlusWPHPProof semAx (.bEx b φ :: Γ) Δ
  | bExR {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
      {b : PV1Term false ctx} {φ : Sigma1bFormula (ctx + 1)} (t : PV1Term false ctx)
      (d₁ : T12PlusWPHPProof semAx Γ (.sharp (.le t b) :: Δ))
      (d₂ : T12PlusWPHPProof semAx Γ (φ.subst (substOne t) :: Δ)) :
      T12PlusWPHPProof semAx Γ (.bEx b φ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (A : Sigma1bFormula ctx)
      (d₁ : T12PlusWPHPProof semAx Γ (A :: Δ)) (d₂ : T12PlusWPHPProof semAx (A :: Γ) Δ) :
      T12PlusWPHPProof semAx Γ Δ
  | axPLS {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (P : PV1PLSInstance ctx) :
      T12PlusWPHPProof semAx Γ (P.totalityFormula :: Δ)
  | axWPHP {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (W : PV1WeakPigeonInstance ctx) :
      T12PlusWPHPProof semAx Γ (W.totalityFormula :: Δ)

/-- Sequential `PLS`/`WPHP` oracle query depth `maxAxDepth` of a `T12PlusWPHPProof`. -/
def T12PlusWPHPProof.maxAxDepth {semAx : Bool} :
    {ctx : Nat} → {Γ Δ : List (Sigma1bFormula ctx)} → T12PlusWPHPProof semAx Γ Δ → Nat
  | _, _, _, .liftPV1 _ => 0
  | _, _, _, .weakenL π => π.maxAxDepth
  | _, _, _, .weakenR π => π.maxAxDepth
  | _, _, _, .contractL π => π.maxAxDepth
  | _, _, _, .contractR π => π.maxAxDepth
  | _, _, _, .exchangeL π => π.maxAxDepth
  | _, _, _, .exchangeR π => π.maxAxDepth
  | _, _, _, .sharpNegL π => π.maxAxDepth
  | _, _, _, .sharpNegR π => π.maxAxDepth
  | _, _, _, .sharpConjL π => π.maxAxDepth
  | _, _, _, .sharpConjR d₁ d₂ => Nat.max d₁.maxAxDepth d₂.maxAxDepth
  | _, _, _, .sharpDisjL d₁ d₂ => Nat.max d₁.maxAxDepth d₂.maxAxDepth
  | _, _, _, .sharpDisjR π => π.maxAxDepth
  | _, _, _, .sharpImplL d₁ d₂ => Nat.max d₁.maxAxDepth d₂.maxAxDepth
  | _, _, _, .sharpImplR π => π.maxAxDepth
  | _, _, _, .sAllL _ π => π.maxAxDepth
  | _, _, _, .sAllR π => π.maxAxDepth
  | _, _, _, .sExL π => π.maxAxDepth
  | _, _, _, .sExR _ π => π.maxAxDepth
  | _, _, _, .conjL π => π.maxAxDepth
  | _, _, _, .conjR d₁ d₂ => d₁.maxAxDepth + d₂.maxAxDepth
  | _, _, _, .disjL d₁ d₂ => Nat.max d₁.maxAxDepth d₂.maxAxDepth
  | _, _, _, .disjR π => π.maxAxDepth
  | _, _, _, .bExL π => π.maxAxDepth
  | _, _, _, .bExR _ d₁ d₂ => d₁.maxAxDepth + d₂.maxAxDepth
  | _, _, _, .cut _ d₁ d₂ => d₁.maxAxDepth + d₂.maxAxDepth
  | _, _, _, .axPLS _ => 1
  | _, _, _, .axWPHP _ => 1

/-- Lift `semAx = false` into `semAx = true`. -/
def T12PlusWPHPProof.liftSem :
    {ctx : Nat} → {Γ Δ : List (Sigma1bFormula ctx)} →
    T12PlusWPHPProof false Γ Δ → T12PlusWPHPProof true Γ Δ
  | _, _, _, .liftPV1 π => .liftPV1 π.liftSem
  | _, _, _, .weakenL π => .weakenL π.liftSem
  | _, _, _, .weakenR π => .weakenR π.liftSem
  | _, _, _, .contractL π => .contractL π.liftSem
  | _, _, _, .contractR π => .contractR π.liftSem
  | _, _, _, .exchangeL π => .exchangeL π.liftSem
  | _, _, _, .exchangeR π => .exchangeR π.liftSem
  | _, _, _, .sharpNegL π => .sharpNegL π.liftSem
  | _, _, _, .sharpNegR π => .sharpNegR π.liftSem
  | _, _, _, .sharpConjL π => .sharpConjL π.liftSem
  | _, _, _, .sharpConjR d₁ d₂ => .sharpConjR d₁.liftSem d₂.liftSem
  | _, _, _, .sharpDisjL d₁ d₂ => .sharpDisjL d₁.liftSem d₂.liftSem
  | _, _, _, .sharpDisjR π => .sharpDisjR π.liftSem
  | _, _, _, .sharpImplL d₁ d₂ => .sharpImplL d₁.liftSem d₂.liftSem
  | _, _, _, .sharpImplR π => .sharpImplR π.liftSem
  | _, _, _, .sAllL t π => .sAllL t π.liftSem
  | _, _, _, .sAllR π => .sAllR π.liftSem
  | _, _, _, .sExL π => .sExL π.liftSem
  | _, _, _, .sExR t π => .sExR t π.liftSem
  | _, _, _, .conjL π => .conjL π.liftSem
  | _, _, _, .conjR d₁ d₂ => .conjR d₁.liftSem d₂.liftSem
  | _, _, _, .disjL d₁ d₂ => .disjL d₁.liftSem d₂.liftSem
  | _, _, _, .disjR π => .disjR π.liftSem
  | _, _, _, .bExL π => .bExL π.liftSem
  | _, _, _, .bExR t d₁ d₂ => .bExR t d₁.liftSem d₂.liftSem
  | _, _, _, .cut A d₁ d₂ => .cut A d₁.liftSem d₂.liftSem
  | _, _, _, .axPLS P => .axPLS P
  | _, _, _, .axWPHP W => .axWPHP W

/-- Standard-model soundness of `T12PlusWPHPProof` (`t12PlusWPHP_sound`). -/
theorem t12PlusWPHP_sound {semAx : Bool} :
    ∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (_ : T12PlusWPHPProof semAx Γ Δ)
      (ρ : Fin ctx → Nat), (∀ γ ∈ Γ, evalSigma1b ρ γ) → ∃ δ ∈ Δ, evalSigma1b ρ δ
  | _, _, _, .liftPV1 π, ρ, hΓ => pv1PlusAx_sound π ρ hΓ
  | _, _, _, .weakenL π, ρ, hΓ =>
      t12PlusWPHP_sound π ρ fun γ hm => hΓ γ (List.mem_cons_of_mem _ hm)
  | _, _, _, .weakenR π, ρ, hΓ =>
      let ⟨δ, hm, hs⟩ := t12PlusWPHP_sound π ρ hΓ; ⟨δ, List.mem_cons_of_mem _ hm, hs⟩
  | _, _, _, .contractL π, ρ, hΓ =>
      t12PlusWPHP_sound π ρ fun γ hm =>
        match List.mem_cons.mp hm with
        | Or.inl h => h ▸ hΓ _ List.mem_cons_self
        | Or.inr hm' => hΓ γ hm'
  | _, _, _, .contractR π, ρ, hΓ =>
      let ⟨δ, hm, hs⟩ := t12PlusWPHP_sound π ρ hΓ
      match List.mem_cons.mp hm with
      | Or.inl h => ⟨_, List.mem_cons_self, h ▸ hs⟩
      | Or.inr hm' => ⟨δ, hm', hs⟩
  | _, _, _, .exchangeL π, ρ, hΓ =>
      t12PlusWPHP_sound π ρ fun γ hm => by
        rw [List.mem_append, List.mem_cons, List.mem_cons] at hm
        apply hΓ; rw [List.mem_append, List.mem_cons, List.mem_cons]; tauto
  | _, _, _, .exchangeR π, ρ, hΓ => by
      obtain ⟨δ, hm, hs⟩ := t12PlusWPHP_sound π ρ hΓ
      rw [List.mem_append, List.mem_cons, List.mem_cons] at hm
      refine ⟨δ, ?_, hs⟩; rw [List.mem_append, List.mem_cons, List.mem_cons]; tauto
  | _, _, _, .sharpNegL (q := q) π, ρ, hΓ => by
      have hhd := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp, Bool.not_eq_true'] at hhd
      obtain ⟨δ, hm, hs⟩ := t12PlusWPHP_sound π ρ fun γ hm => hΓ γ (List.mem_cons_of_mem _ hm)
      rcases List.mem_cons.mp hm with rfl | hrest
      · change evalSharp ρ q = true at hs; rw [hs] at hhd; cases hhd
      · exact ⟨δ, hrest, hs⟩
  | _, _, _, .sharpNegR (q := q) π, ρ, hΓ => by
      by_cases hq : evalSharp ρ q = true
      · obtain ⟨δ, hm, hs⟩ := t12PlusWPHP_sound π ρ fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ hq
          | Or.inr hm' => hΓ γ hm'
        exact ⟨δ, List.mem_cons_of_mem _ hm, hs⟩
      · have hqf : evalSharp ρ q = false := by cases h : evalSharp ρ q <;> [exact rfl; exact absurd h hq]
        exact ⟨_, List.mem_cons_self, by simp only [evalSigma1b, evalSharp, hqf]; rfl⟩
  | _, _, _, .sharpConjL π, ρ, hΓ => by
      have hhd := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp, Bool.and_eq_true] at hhd
      exact t12PlusWPHP_sound π ρ fun γ hm =>
        match List.mem_cons.mp hm with
        | Or.inl h => h ▸ hhd.1
        | Or.inr hm' =>
            match List.mem_cons.mp hm' with
            | Or.inl h => h ▸ hhd.2
            | Or.inr hm'' => hΓ γ (List.mem_cons_of_mem _ hm'')
  | _, _, _, .sharpConjR d₁ d₂, ρ, hΓ => by
      obtain ⟨δ₁, hm₁, hs₁⟩ := t12PlusWPHP_sound d₁ ρ hΓ
      rcases List.mem_cons.mp hm₁ with rfl | hΔ₁
      · obtain ⟨δ₂, hm₂, hs₂⟩ := t12PlusWPHP_sound d₂ ρ hΓ
        rcases List.mem_cons.mp hm₂ with rfl | hΔ₂
        · exact ⟨_, List.mem_cons_self,
            by simp only [evalSigma1b, evalSharp, Bool.and_eq_true] at *; exact ⟨hs₁, hs₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hΔ₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hΔ₁, hs₁⟩
  | _, _, _, .sharpDisjL d₁ d₂, ρ, hΓ => by
      have hhd := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp, Bool.or_eq_true] at hhd
      rcases hhd with h1 | h2
      · exact t12PlusWPHP_sound d₁ ρ fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ h1
          | Or.inr hm' => hΓ γ (List.mem_cons_of_mem _ hm')
      · exact t12PlusWPHP_sound d₂ ρ fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ h2
          | Or.inr hm' => hΓ γ (List.mem_cons_of_mem _ hm')
  | _, _, _, .sharpDisjR π, ρ, hΓ => by
      obtain ⟨δ, hm, hs⟩ := t12PlusWPHP_sound π ρ hΓ
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact ⟨_, List.mem_cons_self, by simp only [evalSigma1b, evalSharp, Bool.or_eq_true]; exact Or.inl hs⟩
      · rcases List.mem_cons.mp hrest with rfl | hrest2
        · exact ⟨_, List.mem_cons_self, by simp only [evalSigma1b, evalSharp, Bool.or_eq_true]; exact Or.inr hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hrest2, hs⟩
  | _, _, _, .sharpImplL (q₁ := q₁) (q₂ := q₂) d₁ d₂, ρ, hΓ => by
      have hhd := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp, Bool.or_eq_true, Bool.not_eq_true'] at hhd
      obtain ⟨δ₁, hm₁, hs₁⟩ := t12PlusWPHP_sound d₁ ρ fun γ hm => hΓ γ (List.mem_cons_of_mem _ hm)
      rcases List.mem_cons.mp hm₁ with rfl | hΔ₁
      · dsimp only [evalSigma1b] at hs₁
        have hq₂ : evalSharp ρ q₂ = true := by
          cases hhd with | inl hf => rw [hs₁] at hf; cases hf | inr ht => exact ht
        exact t12PlusWPHP_sound d₂ ρ fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ hq₂
          | Or.inr hm' => hΓ γ (List.mem_cons_of_mem _ hm')
      · exact ⟨δ₁, hΔ₁, hs₁⟩
  | _, _, _, .sharpImplR (q₁ := q₁) (q₂ := q₂) π, ρ, hΓ => by
      by_cases hq₁ : evalSharp ρ q₁ = true
      · obtain ⟨δ, hm, hs⟩ := t12PlusWPHP_sound π ρ fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ hq₁
          | Or.inr hm' => hΓ γ hm'
        rcases List.mem_cons.mp hm with rfl | hrest
        · exact ⟨_, List.mem_cons_self,
            by simp only [evalSigma1b, evalSharp, Bool.or_eq_true]; exact Or.inr hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hrest, hs⟩
      · have hqf : evalSharp ρ q₁ = false := by cases h : evalSharp ρ q₁ <;> [exact rfl; exact absurd h hq₁]
        exact ⟨_, List.mem_cons_self,
          by simp only [evalSigma1b, evalSharp, hqf]; rfl⟩
  | _, _, _, .sAllL (b := b) (q := q) t π, ρ, hΓ => by
      have hle := hΓ _ List.mem_cons_self
      have hall := hΓ _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [evalSigma1b, evalSharp, decide_eq_true_eq] at hle
      change evalTerm defaultOracleFamily ρ t ≤ evalTerm defaultOracleFamily ρ (bitLenTerm b) at hle
      rw [KPTStudentTeacherAndT12PLS.evalTerm_bitLenTerm] at hle
      rw [evalSigma1b, evalSharp_sAll_iff] at hall
      exact t12PlusWPHP_sound π ρ fun γ hm =>
        match List.mem_cons.mp hm with
        | Or.inl h => by
            subst h; dsimp only [evalSigma1b]
            rw [KPTStudentTeacherAndT12PLS.evalSharp_substOne]
            exact hall _ hle
        | Or.inr hm' => hΓ γ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm'))
  | _, _, _, .sAllR (b := b) (q := q) π, ρ, hΓ => by
      by_cases hall : ∀ y ≤ bitLen (evalTermPure ρ b), evalSharp (consEnv y ρ) q = true
      · exact ⟨_, List.mem_cons_self, by simpa only [evalSigma1b, evalSharp_sAll_iff] using hall⟩
      · have hex : ∃ y ≤ bitLen (evalTermPure ρ b), evalSharp (consEnv y ρ) q = false := by
          by_contra hnone; apply hall; intro y hy
          cases hv : evalSharp (consEnv y ρ) q with
          | true => rfl | false => exact False.elim (hnone ⟨y, hy, hv⟩)
        obtain ⟨y, hy, hfalse⟩ := hex
        obtain ⟨δ, hm, hs⟩ := t12PlusWPHP_sound π (consEnv y ρ) fun γ hgm => by
          rcases List.mem_cons.mp hgm with rfl | hrest
          · simp only [evalSigma1b, evalSharp, decide_eq_true_eq, evalTermPure_var, consEnv_zero]
            rw [show evalTermPure (consEnv y ρ) (bitLenTerm (b.rename Fin.succ)) =
              bitLen (evalTermPure (consEnv y ρ) (b.rename Fin.succ)) from
              KPTStudentTeacherAndT12PLS.evalTerm_bitLenTerm defaultOracleFamily _ _]
            rw [evalTermPure_weaken]; exact decide_eq_true hy
          · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp hrest
            simpa only [evalSigma1b_weaken] using hΓ γ₀ hm₀
        rcases List.mem_cons.mp hm with rfl | hrest
        · change evalSharp (consEnv y ρ) q = true at hs; rw [hs] at hfalse; cases hfalse
        · obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hrest
          rw [evalSigma1b_weaken] at hs; exact ⟨δ₀, List.mem_cons_of_mem _ hm₀, hs⟩
  | _, _, _, .sExL (b := b) π, ρ, hΓ => by
      have hex := hΓ _ List.mem_cons_self
      simp only [evalSigma1b, evalSharp_sEx_iff] at hex
      obtain ⟨y, hy, hq⟩ := hex
      obtain ⟨δ, hm, hs⟩ := t12PlusWPHP_sound π (consEnv y ρ) fun γ hgm => by
        rcases List.mem_cons.mp hgm with rfl | hrest
        · simp only [evalSigma1b, evalSharp, decide_eq_true_eq, evalTermPure_var, consEnv_zero]
          rw [show evalTermPure (consEnv y ρ) (bitLenTerm (b.rename Fin.succ)) =
            bitLen (evalTermPure (consEnv y ρ) (b.rename Fin.succ)) from
            KPTStudentTeacherAndT12PLS.evalTerm_bitLenTerm defaultOracleFamily _ _]
          rw [evalTermPure_weaken]; exact decide_eq_true hy
        · rcases List.mem_cons.mp hrest with rfl | hrest2
          · exact hq
          · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp hrest2
            simpa only [evalSigma1b_weaken] using hΓ γ₀ (List.mem_cons_of_mem _ hm₀)
      obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hm
      rw [evalSigma1b_weaken] at hs; exact ⟨δ₀, hm₀, hs⟩
  | _, _, _, .sExR (b := b) (q := q) t π, ρ, hΓ => by
      obtain ⟨δ, hm, hs⟩ := t12PlusWPHP_sound π ρ fun γ hgm => hΓ γ (List.mem_cons_of_mem _ hgm)
      rcases List.mem_cons.mp hm with rfl | hrest
      · refine ⟨_, List.mem_cons_self, ?_⟩
        have hle := hΓ _ List.mem_cons_self
        rw [evalSigma1b, evalSharp, decide_eq_true_eq] at hle
        change evalTerm defaultOracleFamily ρ t ≤ evalTerm defaultOracleFamily ρ (bitLenTerm b) at hle
        rw [KPTStudentTeacherAndT12PLS.evalTerm_bitLenTerm] at hle
        dsimp only [evalSigma1b] at hs
        rw [evalSigma1b, evalSharp_sEx_iff]
        refine ⟨evalTermPure ρ t, hle, ?_⟩
        rwa [← KPTStudentTeacherAndT12PLS.evalSharp_substOne ρ t q]
      · exact ⟨δ, List.mem_cons_of_mem _ hrest, hs⟩
  | _, _, _, .conjL π, ρ, hΓ => by
      have hc := hΓ _ List.mem_cons_self; simp only [evalSigma1b] at hc
      exact t12PlusWPHP_sound π ρ fun γ hm =>
        match List.mem_cons.mp hm with
        | Or.inl h => h ▸ hc.1
        | Or.inr hm' =>
            match List.mem_cons.mp hm' with
            | Or.inl h => h ▸ hc.2
            | Or.inr hm'' => hΓ γ (List.mem_cons_of_mem _ hm'')
  | _, _, _, .conjR d₁ d₂, ρ, hΓ => by
      obtain ⟨δ₁, hm₁, hs₁⟩ := t12PlusWPHP_sound d₁ ρ hΓ
      rcases List.mem_cons.mp hm₁ with rfl | hΔ₁
      · obtain ⟨δ₂, hm₂, hs₂⟩ := t12PlusWPHP_sound d₂ ρ hΓ
        rcases List.mem_cons.mp hm₂ with rfl | hΔ₂
        · exact ⟨_, List.mem_cons_self, ⟨hs₁, hs₂⟩⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hΔ₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hΔ₁, hs₁⟩
  | _, _, _, .disjL d₁ d₂, ρ, hΓ => by
      have hd := hΓ _ List.mem_cons_self; simp only [evalSigma1b] at hd
      rcases hd with h1 | h2
      · exact t12PlusWPHP_sound d₁ ρ fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ h1
          | Or.inr hm' => hΓ γ (List.mem_cons_of_mem _ hm')
      · exact t12PlusWPHP_sound d₂ ρ fun γ hm =>
          match List.mem_cons.mp hm with
          | Or.inl h => h ▸ h2
          | Or.inr hm' => hΓ γ (List.mem_cons_of_mem _ hm')
  | _, _, _, .disjR π, ρ, hΓ => by
      obtain ⟨δ, hm, hs⟩ := t12PlusWPHP_sound π ρ hΓ
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact ⟨_, List.mem_cons_self, Or.inl hs⟩
      · rcases List.mem_cons.mp hrest with rfl | hrest2
        · exact ⟨_, List.mem_cons_self, Or.inr hs⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hrest2, hs⟩
  | _, _, _, .bExL π, ρ, hΓ => by
      have hex := hΓ _ List.mem_cons_self; simp only [evalSigma1b] at hex
      obtain ⟨y, hy, hφ⟩ := hex
      obtain ⟨δ, hm, hs⟩ := t12PlusWPHP_sound π (consEnv y ρ) fun γ hgm => by
        rcases List.mem_cons.mp hgm with rfl | hrest
        · simpa only [evalSigma1b, evalSharp, decide_eq_true_eq, evalTermPure_var,
            evalTermPure_weaken, consEnv_zero] using hy
        · rcases List.mem_cons.mp hrest with rfl | hrest2
          · exact hφ
          · obtain ⟨γ₀, hm₀, rfl⟩ := List.mem_map.mp hrest2
            simpa only [evalSigma1b_weaken] using hΓ γ₀ (List.mem_cons_of_mem _ hm₀)
      obtain ⟨δ₀, hm₀, rfl⟩ := List.mem_map.mp hm
      rw [evalSigma1b_weaken] at hs; exact ⟨δ₀, hm₀, hs⟩
  | _, _, _, .bExR t d₁ d₂, ρ, hΓ => by
      obtain ⟨δ₁, hm₁, hs₁⟩ := t12PlusWPHP_sound d₁ ρ hΓ
      rcases List.mem_cons.mp hm₁ with rfl | hΔ₁
      · obtain ⟨δ₂, hm₂, hs₂⟩ := t12PlusWPHP_sound d₂ ρ hΓ
        rcases List.mem_cons.mp hm₂ with rfl | hΔ₂
        · exact ⟨_, List.mem_cons_self, evalTermPure ρ t,
            by simpa only [evalSigma1b, evalSharp, decide_eq_true_eq] using hs₁,
            (evalSigma1b_substOne ρ t _).mp hs₂⟩
        · exact ⟨δ₂, List.mem_cons_of_mem _ hΔ₂, hs₂⟩
      · exact ⟨δ₁, List.mem_cons_of_mem _ hΔ₁, hs₁⟩
  | _, _, _, .cut A d₁ d₂, ρ, hΓ => by
      obtain ⟨δ₁, hm₁, hs₁⟩ := t12PlusWPHP_sound d₁ ρ hΓ
      rcases List.mem_cons.mp hm₁ with heq | hΔ₁
      · exact t12PlusWPHP_sound d₂ ρ fun γ hm =>
          match List.mem_cons.mp hm with | Or.inl h => h ▸ heq ▸ hs₁ | Or.inr hm' => hΓ γ hm'
      · exact ⟨δ₁, hΔ₁, hs₁⟩
  | _, _, _, .axPLS P, ρ, _ => by
      obtain ⟨s, hs⟩ := pls_has_local_opt P ρ
      exact ⟨P.totalityFormula, List.mem_cons_self, (P.eval_totalityFormula_iff ρ).mpr ⟨s, hs⟩⟩
  | _, _, _, .axWPHP W, ρ, _ => by
      obtain ⟨w, hw⟩ := weakPigeon_total W ρ
      refine ⟨W.totalityFormula, List.mem_cons_self, ?_⟩
      simp only [PV1WeakPigeonInstance.totalityFormula, evalSigma1b]
      exact ⟨w, hw.1, (W.eval_isSolutionForm_iff ρ w).mpr hw.2⟩
termination_by _ _ _ π _ _ => sizeOf π

/-- Helper: weaken antecedent by a list in `T12PlusWPHPProof`, preserving `maxAxDepth`. -/
private def t12PlusWPHP_weakenLList {semAx : Bool} {ctx : Nat} :
    (L : List (Sigma1bFormula ctx)) → {Γ Δ : List (Sigma1bFormula ctx)} →
    T12PlusWPHPProof semAx Γ Δ → T12PlusWPHPProof semAx (L ++ Γ) Δ
  | [], _, _, π => π
  | _ :: L', _, _, π => .weakenL (t12PlusWPHP_weakenLList L' π)

private theorem maxAxDepth_t12PlusWPHP_weakenLList {semAx : Bool} {ctx : Nat}
    (L : List (Sigma1bFormula ctx)) {Γ Δ : List (Sigma1bFormula ctx)}
    (π : T12PlusWPHPProof semAx Γ Δ) :
    (t12PlusWPHP_weakenLList L π).maxAxDepth = π.maxAxDepth := by
  induction L with | nil => rfl | cons _ L' ih => exact ih

/-- Helper: weaken succedent tail by a list in `T12PlusWPHPProof`, preserving `maxAxDepth`. -/
private def t12PlusWPHP_weakenRSingle {semAx : Bool} {ctx : Nat} {Γ : List (Sigma1bFormula ctx)}
    {φ : Sigma1bFormula ctx} (Δ : List (Sigma1bFormula ctx)) (π : T12PlusWPHPProof semAx Γ [φ]) :
    T12PlusWPHPProof semAx Γ (φ :: Δ) :=
  match Δ with
  | [] => π
  | _ :: Δ' => .exchangeR (Δ₁ := []) (.weakenR (t12PlusWPHP_weakenRSingle Δ' π))

private theorem maxAxDepth_t12PlusWPHP_weakenRSingle {semAx : Bool} {ctx : Nat}
    {Γ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx} (Δ : List (Sigma1bFormula ctx))
    (π : T12PlusWPHPProof semAx Γ [φ]) :
    (t12PlusWPHP_weakenRSingle Δ π).maxAxDepth = π.maxAxDepth := by
  induction Δ with | nil => rfl | cons _ Δ' ih => exact ih

/-- Embed `PV₁(Th_∀) + PLS` (`PV1PlusAxProof semAx .pls`) into `T12PlusWPHPProof semAx`,
preserving `maxAxDepth` on the nose. -/
def of_pv1PlusPLS {semAx : Bool} :
    {ctx : Nat} → {Γ Δ : List (Sigma1bFormula ctx)} →
    PV1PlusAxProof semAx .pls Γ Δ → T12PlusWPHPProof semAx Γ Δ
  | _, _, _, .ax => .liftPV1 .ax
  | _, _, _, .basicAx h => .liftPV1 (.basicAx h)
  | _, _, _, .trueSharpAx hsem h => .liftPV1 (.trueSharpAx hsem h)
  | _, _, _, .botL => .liftPV1 .botL
  | _, _, _, .topR => .liftPV1 .topR
  | _, _, _, .eqRefl t => .liftPV1 (.eqRefl t)
  | _, _, _, .eqSubst t₁ t₂ φ => .liftPV1 (.eqSubst t₁ t₂ φ)
  | _, _, _, .weakenL π => .weakenL (of_pv1PlusPLS π)
  | _, _, _, .weakenR π => .weakenR (of_pv1PlusPLS π)
  | _, _, _, .contractL π => .contractL (of_pv1PlusPLS π)
  | _, _, _, .contractR π => .contractR (of_pv1PlusPLS π)
  | _, _, _, .exchangeL π => .exchangeL (of_pv1PlusPLS π)
  | _, _, _, .exchangeR π => .exchangeR (of_pv1PlusPLS π)
  | _, _, _, .sharpNegL π => .sharpNegL (of_pv1PlusPLS π)
  | _, _, _, .sharpNegR π => .sharpNegR (of_pv1PlusPLS π)
  | _, _, _, .sharpConjL π => .sharpConjL (of_pv1PlusPLS π)
  | _, _, _, .sharpConjR d₁ d₂ => .sharpConjR (of_pv1PlusPLS d₁) (of_pv1PlusPLS d₂)
  | _, _, _, .sharpDisjL d₁ d₂ => .sharpDisjL (of_pv1PlusPLS d₁) (of_pv1PlusPLS d₂)
  | _, _, _, .sharpDisjR π => .sharpDisjR (of_pv1PlusPLS π)
  | _, _, _, .sharpImplL d₁ d₂ => .sharpImplL (of_pv1PlusPLS d₁) (of_pv1PlusPLS d₂)
  | _, _, _, .sharpImplR π => .sharpImplR (of_pv1PlusPLS π)
  | _, _, _, .sAllL t π => .sAllL t (of_pv1PlusPLS π)
  | _, _, _, .sAllR π => .sAllR (of_pv1PlusPLS π)
  | _, _, _, .sExL π => .sExL (of_pv1PlusPLS π)
  | _, _, _, .sExR t π => .sExR t (of_pv1PlusPLS π)
  | _, _, _, .conjL π => .conjL (of_pv1PlusPLS π)
  | _, _, _, .conjR d₁ d₂ => .conjR (of_pv1PlusPLS d₁) (of_pv1PlusPLS d₂)
  | _, _, _, .disjL d₁ d₂ => .disjL (of_pv1PlusPLS d₁) (of_pv1PlusPLS d₂)
  | _, _, _, .disjR π => .disjR (of_pv1PlusPLS π)
  | _, _, _, .bExL π => .bExL (of_pv1PlusPLS π)
  | _, _, _, .bExR t d₁ d₂ => .bExR t (of_pv1PlusPLS d₁) (of_pv1PlusPLS d₂)
  | _, _, _, .cut A d₁ d₂ => .cut A (of_pv1PlusPLS d₁) (of_pv1PlusPLS d₂)
  | _, _, _, .axPrinciple P => .axPLS P

/-- `of_pv1PlusPLS` preserves `maxAxDepth`. -/
@[simp] theorem maxAxDepth_of_pv1PlusPLS {semAx : Bool} :
    ∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (π : PV1PlusAxProof semAx .pls Γ Δ),
      (of_pv1PlusPLS π).maxAxDepth = π.maxAxDepth
  | _, _, _, .ax | _, _, _, .basicAx _ | _, _, _, .trueSharpAx _ _
  | _, _, _, .botL | _, _, _, .topR | _, _, _, .eqRefl _ | _, _, _, .eqSubst _ _ _
  | _, _, _, .axPrinciple _ => rfl
  | _, _, _, .weakenL π | _, _, _, .weakenR π | _, _, _, .contractL π | _, _, _, .contractR π
  | _, _, _, .exchangeL π | _, _, _, .exchangeR π | _, _, _, .sharpNegL π
  | _, _, _, .sharpNegR π | _, _, _, .sharpConjL π | _, _, _, .sharpDisjR π
  | _, _, _, .sharpImplR π | _, _, _, .sAllL _ π | _, _, _, .sAllR π | _, _, _, .sExL π
  | _, _, _, .sExR _ π | _, _, _, .conjL π | _, _, _, .disjR π | _, _, _, .bExL π =>
      maxAxDepth_of_pv1PlusPLS π
  | _, _, _, .sharpConjR d₁ d₂ | _, _, _, .sharpDisjL d₁ d₂ | _, _, _, .sharpImplL d₁ d₂
  | _, _, _, .conjR d₁ d₂ | _, _, _, .disjL d₁ d₂ | _, _, _, .bExR _ d₁ d₂
  | _, _, _, .cut _ d₁ d₂ => by
      simp only [of_pv1PlusPLS, T12PlusWPHPProof.maxAxDepth, PV1PlusAxProof.maxAxDepth,
        maxAxDepth_of_pv1PlusPLS d₁, maxAxDepth_of_pv1PlusPLS d₂]

/-- Embed `PV₁(Th_∀) + WPHP` (`PV1PlusAxProof semAx .wphp`) into `T12PlusWPHPProof semAx`,
preserving `maxAxDepth` on the nose. -/
def of_pv1PlusWPHP {semAx : Bool} :
    {ctx : Nat} → {Γ Δ : List (Sigma1bFormula ctx)} →
    PV1PlusAxProof semAx .wphp Γ Δ → T12PlusWPHPProof semAx Γ Δ
  | _, _, _, .ax => .liftPV1 .ax
  | _, _, _, .basicAx h => .liftPV1 (.basicAx h)
  | _, _, _, .trueSharpAx hsem h => .liftPV1 (.trueSharpAx hsem h)
  | _, _, _, .botL => .liftPV1 .botL
  | _, _, _, .topR => .liftPV1 .topR
  | _, _, _, .eqRefl t => .liftPV1 (.eqRefl t)
  | _, _, _, .eqSubst t₁ t₂ φ => .liftPV1 (.eqSubst t₁ t₂ φ)
  | _, _, _, .weakenL π => .weakenL (of_pv1PlusWPHP π)
  | _, _, _, .weakenR π => .weakenR (of_pv1PlusWPHP π)
  | _, _, _, .contractL π => .contractL (of_pv1PlusWPHP π)
  | _, _, _, .contractR π => .contractR (of_pv1PlusWPHP π)
  | _, _, _, .exchangeL π => .exchangeL (of_pv1PlusWPHP π)
  | _, _, _, .exchangeR π => .exchangeR (of_pv1PlusWPHP π)
  | _, _, _, .sharpNegL π => .sharpNegL (of_pv1PlusWPHP π)
  | _, _, _, .sharpNegR π => .sharpNegR (of_pv1PlusWPHP π)
  | _, _, _, .sharpConjL π => .sharpConjL (of_pv1PlusWPHP π)
  | _, _, _, .sharpConjR d₁ d₂ => .sharpConjR (of_pv1PlusWPHP d₁) (of_pv1PlusWPHP d₂)
  | _, _, _, .sharpDisjL d₁ d₂ => .sharpDisjL (of_pv1PlusWPHP d₁) (of_pv1PlusWPHP d₂)
  | _, _, _, .sharpDisjR π => .sharpDisjR (of_pv1PlusWPHP π)
  | _, _, _, .sharpImplL d₁ d₂ => .sharpImplL (of_pv1PlusWPHP d₁) (of_pv1PlusWPHP d₂)
  | _, _, _, .sharpImplR π => .sharpImplR (of_pv1PlusWPHP π)
  | _, _, _, .sAllL t π => .sAllL t (of_pv1PlusWPHP π)
  | _, _, _, .sAllR π => .sAllR (of_pv1PlusWPHP π)
  | _, _, _, .sExL π => .sExL (of_pv1PlusWPHP π)
  | _, _, _, .sExR t π => .sExR t (of_pv1PlusWPHP π)
  | _, _, _, .conjL π => .conjL (of_pv1PlusWPHP π)
  | _, _, _, .conjR d₁ d₂ => .conjR (of_pv1PlusWPHP d₁) (of_pv1PlusWPHP d₂)
  | _, _, _, .disjL d₁ d₂ => .disjL (of_pv1PlusWPHP d₁) (of_pv1PlusWPHP d₂)
  | _, _, _, .disjR π => .disjR (of_pv1PlusWPHP π)
  | _, _, _, .bExL π => .bExL (of_pv1PlusWPHP π)
  | _, _, _, .bExR t d₁ d₂ => .bExR t (of_pv1PlusWPHP d₁) (of_pv1PlusWPHP d₂)
  | _, _, _, .cut A d₁ d₂ => .cut A (of_pv1PlusWPHP d₁) (of_pv1PlusWPHP d₂)
  | _, _, _, .axPrinciple W => .axWPHP W

/-- `of_pv1PlusWPHP` preserves `maxAxDepth`. -/
@[simp] theorem maxAxDepth_of_pv1PlusWPHP {semAx : Bool} :
    ∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (π : PV1PlusAxProof semAx .wphp Γ Δ),
      (of_pv1PlusWPHP π).maxAxDepth = π.maxAxDepth
  | _, _, _, .ax | _, _, _, .basicAx _ | _, _, _, .trueSharpAx _ _
  | _, _, _, .botL | _, _, _, .topR | _, _, _, .eqRefl _ | _, _, _, .eqSubst _ _ _
  | _, _, _, .axPrinciple _ => rfl
  | _, _, _, .weakenL π | _, _, _, .weakenR π | _, _, _, .contractL π | _, _, _, .contractR π
  | _, _, _, .exchangeL π | _, _, _, .exchangeR π | _, _, _, .sharpNegL π
  | _, _, _, .sharpNegR π | _, _, _, .sharpConjL π | _, _, _, .sharpDisjR π
  | _, _, _, .sharpImplR π | _, _, _, .sAllL _ π | _, _, _, .sAllR π | _, _, _, .sExL π
  | _, _, _, .sExR _ π | _, _, _, .conjL π | _, _, _, .disjR π | _, _, _, .bExL π =>
      maxAxDepth_of_pv1PlusWPHP π
  | _, _, _, .sharpConjR d₁ d₂ | _, _, _, .sharpDisjL d₁ d₂ | _, _, _, .sharpImplL d₁ d₂
  | _, _, _, .conjR d₁ d₂ | _, _, _, .disjL d₁ d₂ | _, _, _, .bExR _ d₁ d₂
  | _, _, _, .cut _ d₁ d₂ => by
      simp only [of_pv1PlusWPHP, T12PlusWPHPProof.maxAxDepth, PV1PlusAxProof.maxAxDepth,
        maxAxDepth_of_pv1PlusWPHP d₁, maxAxDepth_of_pv1PlusWPHP d₂]

/-- Canonical default unary `PV1PPLSInstance 1`. -/
def defaultPPLS1 : PV1PPLSInstance 1 :=
  ⟨AxInstance.default1 .pls, AxInstance.default1 .wphp⟩

/-- Collapse any `OracleQueryTree 1 ctx` over `.none` into a zero-query `OracleQueryTree 1 ctx`. -/
private def oracleTreeNoneToOracle : {ctx : Nat} → OracleQueryTree 1 ctx → OracleQueryTree 1 ctx
  | _, .leaf out => .leaf out
  | _, .branch c t e => .branch c (oracleTreeNoneToOracle t) (oracleTreeNoneToOracle e)
  | _, .ask _ cont => (oracleTreeNoneToOracle cont).subst (Fin.cases zeroTerm PV1Term.var)

private theorem oracleTreeNoneToOracle_maxQueries :
    ∀ {ctx : Nat} (T : OracleQueryTree 1 ctx), (oracleTreeNoneToOracle T).maxQueries = 0
  | _, .leaf _ => rfl
  | _, .branch _ t e => by
      simp only [oracleTreeNoneToOracle, OracleQueryTree.maxQueries,
        oracleTreeNoneToOracle_maxQueries t, oracleTreeNoneToOracle_maxQueries e, Nat.max_self]
  | _, .ask _ cont => by
      simp only [oracleTreeNoneToOracle, OracleQueryTree.maxQueries_subst,
        oracleTreeNoneToOracle_maxQueries cont]

private theorem oracleTreeNoneToOracle_relEval :
    ∀ {ctx : Nat} (T : OracleQueryTree 1 ctx) (I : AxInstance .none 1)
      (Q : PV1SearchProblem 1) (ρ : Fin ctx → Nat) (y : Nat),
      (oracleTreeNoneToOracle T).RelEval Q ρ y → T.RelEval I.toSearchProblem ρ y
  | _, .leaf out, _, _, ρ, _, h => by cases h; exact .leaf out ρ
  | _, .branch c t e, I, Q, ρ, y, h => by
      cases h with
      | branchTrue hc ht => exact .branchTrue hc (oracleTreeNoneToOracle_relEval t I Q ρ y ht)
      | branchFalse hc he => exact .branchFalse hc (oracleTreeNoneToOracle_relEval e I Q ρ y he)
  | _, .ask q cont, I, Q, ρ, y, h => by
      change ((oracleTreeNoneToOracle cont).subst (Fin.cases zeroTerm PV1Term.var)).RelEval Q ρ y at h
      have hsub := OracleQueryTree.relEval_subst Q (Fin.cases zeroTerm PV1Term.var)
        (oracleTreeNoneToOracle cont) ρ y h
      have henv : (fun i => evalTermPure ρ (Fin.cases zeroTerm PV1Term.var i)) = consEnv 0 ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [henv] at hsub
      have hsol : I.toSearchProblem.IsSolution (fun j => evalTermPure ρ (q j)) 0 := by
        simp only [AxInstance.toSearchProblem, trivialSearchProblem, PV1SearchProblem.IsSolution,
          evalTermPure_zeroTerm, evalPV1Pure, evalPV1_oneFunc]
        exact ⟨Nat.le_refl 0, trivial⟩
      exact .ask hsol (oracleTreeNoneToOracle_relEval cont I Q (consEnv 0 ρ) y hsub)

/-- Helper: `OracleQueryTree.relEval` along `substZeroInPlace u`. -/
private theorem oracleTree_relEval_substZero {Q : PV1SearchProblem 1} {ctx : Nat}
    (T : OracleQueryTree 1 (ctx + 1)) (u : PV1Term false (ctx + 1))
    (ρ : Fin ctx → Nat) (wIn wOut : Nat)
    (h : (T.subst (substZeroInPlace u)).RelEval Q (consEnv wIn ρ) wOut) :
    T.RelEval Q (consEnv (evalTermPure (consEnv wIn ρ) u) ρ) wOut := by
  have hr := T.relEval_subst Q (substZeroInPlace u) (consEnv wIn ρ) wOut h
  have henv : (fun i => evalTermPure (consEnv wIn ρ) (substZeroInPlace u i)) =
      consEnv (evalTermPure (consEnv wIn ρ) u) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  rwa [henv] at hr

/-- Helper: `OracleQueryTree.relEval` along `Fin.cases a (Fin.cases b (fun i => .var i.succ))`. -/
private theorem oracleTree_relEval_finCases2 {Q : PV1SearchProblem 1} {ctx : Nat}
    (T : OracleQueryTree 1 (ctx + 2)) (a b : PV1Term false (ctx + 1))
    (ρ : Fin ctx → Nat) (wIn wOut : Nat)
    (h : (T.subst (Fin.cases a (Fin.cases b (fun i => .var i.succ)))).RelEval Q
      (consEnv wIn ρ) wOut) :
    T.RelEval Q (consEnv (evalTermPure (consEnv wIn ρ) a)
      (consEnv (evalTermPure (consEnv wIn ρ) b) ρ)) wOut := by
  have hr := T.relEval_subst Q _ (consEnv wIn ρ) wOut h
  have henv : (fun i => evalTermPure (consEnv wIn ρ)
      (Fin.cases a (Fin.cases b (fun i => .var i.succ)) i)) =
      consEnv (evalTermPure (consEnv wIn ρ) a)
        (consEnv (evalTermPure (consEnv wIn ρ) b) ρ) := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  rwa [henv] at hr

/-- Semantic `PPLS` sequent witnessing predicate for `T12PlusWPHPProof`. -/
def PPLSWitnessesSequent {ctx : Nat} (P : PV1PPLSInstance 1)
    (Γ Δ : List (Sigma1bFormula ctx)) (T : OracleQueryTree 1 (ctx + 1)) : Prop :=
  ∀ (ρ : Fin ctx → Nat) (wIn wOut : Nat),
    evalSharp (consEnv wIn ρ) (listConj Γ).checkWitForm = true →
    T.RelEval P.toSearchProblem (consEnv wIn ρ) wOut →
    evalSharp (consEnv wOut ρ) (listDisj Δ).checkWitForm = true

/-- **Sequent Witnessing for `T12PlusWPHPProof` (`t12PlusWPHP_sequent_witnessing`):**
Every `T12PlusWPHPProof true Γ Δ` constructively extracts a unary `PV1PPLSInstance 1` and a
bounded-depth `OracleQueryTree 1 (ctx + 1)` (`T.maxQueries ≤ π.maxAxDepth`) witnessing `Γ ⊢ Δ`. -/
theorem t12PlusWPHP_sequent_witnessing :
    ∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} (π : T12PlusWPHPProof true Γ Δ),
      ∃ (P : PV1PPLSInstance 1) (T : OracleQueryTree 1 (ctx + 1)),
        T.maxQueries ≤ π.maxAxDepth ∧ PPLSWitnessesSequent P Γ Δ T
  | _, _, _, .liftPV1 π => by
      obtain ⟨I, T₀, _, hw⟩ := pv1PlusAx_sequent_witnessing π
      refine ⟨defaultPPLS1, oracleTreeNoneToOracle T₀,
        by rw [oracleTreeNoneToOracle_maxQueries]; exact Nat.zero_le _,
        fun ρ wIn wOut hIn hrel =>
          hw ρ wIn wOut hIn (oracleTreeNoneToOracle_relEval T₀ I _ (consEnv wIn ρ) wOut hrel)⟩
  | _, _, _, .weakenL π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      refine ⟨P, T.subst (substZeroInPlace (sndTerm (.var 0))),
        by rw [OracleQueryTree.maxQueries_subst]; exact hq, fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons] at hIn
      have hrel' := oracleTree_relEval_substZero T (sndTerm (.var 0)) ρ wIn wOut hrel
      simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero] at hrel'
      exact hw ρ (sndNat wIn) wOut hIn.2 hrel'
  | _, _, _, .weakenR π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      refine ⟨P, T.mapOut (pairTerm oneTerm (.var 0)),
        by rw [OracleQueryTree.maxQueries_mapOut]; exact hq, fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut P.toSearchProblem (pairTerm oneTerm (.var 0))
        (consEnv wIn ρ) wOut hrel
      rw [checkWit_listDisj_cons]; right
      simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_var, consEnv_zero,
        fstNat_pairNat, sndNat_pairNat]
      exact ⟨Nat.one_ne_zero, hw ρ wIn z hIn hz⟩
  | ctx, _, _, .contractL π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let u : PV1Term false (ctx + 1) := pairTerm (fstTerm (.var 0)) (.var 0)
      refine ⟨P, T.subst (substZeroInPlace u), by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      have hInPair := hIn
      rw [checkWit_listConj_cons] at hIn
      have hrel' := oracleTree_relEval_substZero T u ρ wIn wOut hrel
      simp only [u, evalTermPure_pairTerm, evalTermPure_fstTerm, evalTermPure_var, consEnv_zero] at hrel'
      exact hw ρ _ wOut (by rw [checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]; exact ⟨hIn.1, hInPair⟩) hrel'
  | ctx, _, _, .contractR π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let g : PV1Term false (ctx + 1 + 1) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm) (.var 0) (sndTerm (.var 0))
      refine ⟨P, T.mapOut g, by rw [OracleQueryTree.maxQueries_mapOut]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut P.toSearchProblem g (consEnv wIn ρ) wOut hrel
      have hz' := hw ρ wIn z hIn hz
      rw [checkWit_listDisj_cons] at hz'
      rcases hz' with ⟨h0, hφ⟩ | ⟨hne0, hrest⟩
      · simp only [g, evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
          evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero, h0, ↓reduceIte]
        rw [checkWit_listDisj_cons]; exact Or.inl ⟨h0, hφ⟩
      · simp only [g, evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
          evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero, hne0, ↓reduceIte, evalTermPure_sndTerm]
        exact hrest
  | ctx, _, _, .exchangeL (Γ₁ := Γ₁) (Γ₂ := Γ₂) (φ := φ) (ψ := ψ) π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let rt := reorderTermL Γ₁ (.var 0)
      refine ⟨P, T.subst (substZeroInPlace rt),
        by rw [OracleQueryTree.maxQueries_subst]; exact hq, fun ρ wIn wOut hIn hrel => ?_⟩
      exact hw ρ _ wOut (checkWit_reorderTermL Γ₂ Γ₁ φ ψ (.var 0) wIn ρ hIn)
        (oracleTree_relEval_substZero T rt ρ wIn wOut hrel)
  | ctx, _, _, .exchangeR (Δ₁ := Δ₁) (Δ₂ := Δ₂) (φ := φ) (ψ := ψ) π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let rr : PV1Term false (ctx + 1 + 1) := reorderTermR Δ₁ (.var 0)
      refine ⟨P, T.mapOut rr, by rw [OracleQueryTree.maxQueries_mapOut]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut P.toSearchProblem rr (consEnv wIn ρ) wOut hrel
      exact checkWit_reorderTermR Δ₂ Δ₁ φ ψ (.var 0) (consEnv z (consEnv wIn ρ)) ρ
        (by simpa only [evalTermPure_var, consEnv_zero] using hw ρ wIn z hIn hz)
  | ctx, _, _, .sharpNegL (q := q) π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      refine ⟨P, (T.subst (substZeroInPlace (sndTerm (.var 0)))).mapOut (sndTerm (.var 0)),
        by rw [OracleQueryTree.maxQueries_mapOut, OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_sharp, evalSharp, Bool.not_eq_true'] at hIn
      obtain ⟨z, hz, rfl⟩ := OracleQueryTree.relEval_mapOut P.toSearchProblem (sndTerm (.var 0))
        _ (consEnv wIn ρ) wOut hrel
      have hz' := oracleTree_relEval_substZero T (sndTerm (.var 0)) ρ wIn z hz
      simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero] at hz'
      have hres := hw ρ (sndNat wIn) z hIn.2 hz'
      rw [checkWit_listDisj_cons] at hres
      rcases hres with ⟨_, hqt⟩ | ⟨_, hΔ⟩
      · rw [checkWit_sharp] at hqt; rw [hqt] at hIn; cases hIn.1
      · simpa only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero] using hΔ
  | ctx, _, _, .sharpNegR (q := q) π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let u : PV1Term false (ctx + 1) := pairTerm zeroTerm (.var 0)
      let T' : OracleQueryTree 1 (ctx + 1) :=
        .branch (q.rename Fin.succ) ((T.subst (substZeroInPlace u)).mapOut (pairTerm oneTerm (.var 0)))
          (.leaf (pairTerm zeroTerm zeroTerm))
      refine ⟨P, T', by simp only [T', OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_mapOut,
          OracleQueryTree.maxQueries_subst, T12PlusWPHPProof.maxAxDepth]; exact Nat.max_le.mpr ⟨hq, Nat.zero_le _⟩,
        fun ρ wIn wOut hIn hrel => ?_⟩
      dsimp only [T'] at hrel
      cases hrel with
      | branchTrue hc ht =>
          rw [evalSharp_weaken] at hc
          obtain ⟨z, hz, rfl⟩ := OracleQueryTree.relEval_mapOut P.toSearchProblem
            (pairTerm oneTerm (.var 0)) (T.subst (substZeroInPlace u)) (consEnv wIn ρ) wOut ht
          have hz' := oracleTree_relEval_substZero T u ρ wIn z hz
          simp only [u, evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_var, consEnv_zero] at hz'
          have hres := hw ρ (pairNat 0 wIn) z (by
            rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat]; exact ⟨hc, hIn⟩) hz'
          rw [checkWit_listDisj_cons]; right
          simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_var, consEnv_zero,
            fstNat_pairNat, sndNat_pairNat]
          exact ⟨Nat.one_ne_zero, hres⟩
      | branchFalse hc he =>
          cases he; rw [evalSharp_weaken] at hc
          rw [checkWit_listDisj_cons]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat,
            checkWit_sharp, evalSharp, hc]
          exact ⟨trivial, rfl⟩
  | ctx, _, _, .sharpConjL π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let u : PV1Term false (ctx + 1) := pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0)))
      refine ⟨P, T.subst (substZeroInPlace u), by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_sharp, evalSharp, Bool.and_eq_true] at hIn
      have hrel' := oracleTree_relEval_substZero T u ρ wIn wOut hrel
      simp only [u, evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
        evalTermPure_var, consEnv_zero] at hrel'
      exact hw ρ _ wOut (by
        rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat,
          checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat]
        exact ⟨hIn.1.1, hIn.1.2, hIn.2⟩) hrel'
  | ctx, _, _, .sharpConjR (q₁ := q₁) d₁ d₂ => by
      obtain ⟨P₁, T₁, hq₁, hw₁⟩ := t12PlusWPHP_sequent_witnessing d₁
      obtain ⟨P₂, T₂, hq₂, hw₂⟩ := t12PlusWPHP_sequent_witnessing d₂
      let P := disjointUnionPPLS P₁ P₂
      let T : OracleQueryTree 1 (ctx + 1) :=
        .branch (q₁.rename Fin.succ) (T₂.tagQueries oneTerm) (T₁.tagQueries zeroTerm)
      refine ⟨P, T, by simp only [T, OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_tagQueries,
          T12PlusWPHPProof.maxAxDepth]; exact Nat.max_le.mpr ⟨Nat.le_trans hq₂ (Nat.le_max_right _ _),
          Nat.le_trans hq₁ (Nat.le_max_left _ _)⟩, fun ρ wIn wOut hIn hrel => ?_⟩
      dsimp only [T] at hrel
      cases hrel with
      | branchTrue hc ht =>
          rw [evalSharp_weaken] at hc
          have h2 := hw₂ ρ wIn wOut hIn (oracleTree_ppls_tagRight P₁ P₂ T₂ (consEnv wIn ρ) wOut ht)
          rw [checkWit_listDisj_cons] at h2 ⊢
          rcases h2 with ⟨h0, hq₂t⟩ | ⟨hne, hΔ⟩
          · left; refine ⟨h0, ?_⟩
            rw [checkWit_sharp] at hq₂t ⊢; simp only [evalSharp, Bool.and_eq_true]; exact ⟨hc, hq₂t⟩
          · exact Or.inr ⟨hne, hΔ⟩
      | branchFalse hc he =>
          rw [evalSharp_weaken] at hc
          have h1 := hw₁ ρ wIn wOut hIn (oracleTree_ppls_tagLeft P₁ P₂ T₁ (consEnv wIn ρ) wOut he)
          rw [checkWit_listDisj_cons] at h1 ⊢
          rcases h1 with ⟨_, hq₁t⟩ | ⟨hne, hΔ⟩
          · rw [checkWit_sharp] at hq₁t; rw [hq₁t] at hc; cases hc
          · exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, .sharpDisjL (q₁ := q₁) d₁ d₂ => by
      obtain ⟨P₁, T₁, hq₁, hw₁⟩ := t12PlusWPHP_sequent_witnessing d₁
      obtain ⟨P₂, T₂, hq₂, hw₂⟩ := t12PlusWPHP_sequent_witnessing d₂
      let P := disjointUnionPPLS P₁ P₂
      let T : OracleQueryTree 1 (ctx + 1) :=
        .branch (q₁.rename Fin.succ) (T₁.tagQueries zeroTerm) (T₂.tagQueries oneTerm)
      refine ⟨P, T, by simp only [T, OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_tagQueries,
          T12PlusWPHPProof.maxAxDepth]; exact Nat.max_le.mpr ⟨Nat.le_trans hq₁ (Nat.le_max_left _ _),
          Nat.le_trans hq₂ (Nat.le_max_right _ _)⟩, fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_sharp, evalSharp, Bool.or_eq_true] at hIn
      dsimp only [T] at hrel
      cases hrel with
      | branchTrue hc ht =>
          rw [evalSharp_weaken] at hc
          exact hw₁ ρ wIn wOut (by rw [checkWit_listConj_cons, checkWit_sharp]; exact ⟨hc, hIn.2⟩)
            (oracleTree_ppls_tagLeft P₁ P₂ T₁ (consEnv wIn ρ) wOut ht)
      | branchFalse hc he =>
          rw [evalSharp_weaken] at hc
          rcases hIn.1 with h1 | h2
          · rw [h1] at hc; cases hc
          · exact hw₂ ρ wIn wOut (by rw [checkWit_listConj_cons, checkWit_sharp]; exact ⟨h2, hIn.2⟩)
              (oracleTree_ppls_tagRight P₁ P₂ T₂ (consEnv wIn ρ) wOut he)
  | ctx, _, _, .sharpDisjR π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let post : PV1Term false (ctx + 1 + 1) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm) (pairTerm zeroTerm zeroTerm) (sndTerm (.var 0))
      refine ⟨P, T.mapOut post, by rw [OracleQueryTree.maxQueries_mapOut]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut P.toSearchProblem post (consEnv wIn ρ) wOut hrel
      have hz' := hw ρ wIn z hIn hz
      rw [checkWit_listDisj_cons] at hz'
      simp only [post, evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
        evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
      rcases hz' with ⟨h0, hq₁⟩ | ⟨hne0, hrest⟩
      · simp only [h0, ↓reduceIte]
        rw [checkWit_listDisj_cons]; left
        simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat]
        rw [checkWit_sharp] at hq₁ ⊢
        simp only [evalSharp, Bool.or_eq_true]; exact ⟨trivial, Or.inl hq₁⟩
      · simp only [hne0, ↓reduceIte, evalTermPure_sndTerm]
        rw [checkWit_listDisj_cons] at hrest ⊢
        rcases hrest with ⟨h1, hq₂⟩ | ⟨hne1, hΔ⟩
        · left; refine ⟨h1, ?_⟩
          rw [checkWit_sharp] at hq₂ ⊢; simp only [evalSharp, Bool.or_eq_true]; exact Or.inr hq₂
        · exact Or.inr ⟨hne1, hΔ⟩
  | ctx, _, _, .sharpImplL (q₁ := q₁) d₁ d₂ => by
      obtain ⟨P₁, T₁, hq₁, hw₁⟩ := t12PlusWPHP_sequent_witnessing d₁
      obtain ⟨P₂, T₂, hq₂, hw₂⟩ := t12PlusWPHP_sequent_witnessing d₂
      let P := disjointUnionPPLS P₁ P₂
      let u₂ : PV1Term false (ctx + 1) := pairTerm zeroTerm (sndTerm (.var 0))
      let u₁ : PV1Term false (ctx + 1) := sndTerm (.var 0)
      let T : OracleQueryTree 1 (ctx + 1) :=
        .branch (q₁.rename Fin.succ)
          ((T₂.subst (substZeroInPlace u₂)).tagQueries oneTerm)
          (((T₁.subst (substZeroInPlace u₁)).mapOut (sndTerm (.var 0))).tagQueries zeroTerm)
      refine ⟨P, T, by simp only [T, OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_tagQueries,
          OracleQueryTree.maxQueries_subst, OracleQueryTree.maxQueries_mapOut,
          T12PlusWPHPProof.maxAxDepth]; exact Nat.max_le.mpr ⟨Nat.le_trans hq₂ (Nat.le_max_right _ _),
          Nat.le_trans hq₁ (Nat.le_max_left _ _)⟩, fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_sharp, evalSharp, Bool.or_eq_true, Bool.not_eq_true'] at hIn
      dsimp only [T] at hrel
      cases hrel with
      | branchTrue hc ht =>
          rw [evalSharp_weaken] at hc
          rcases hIn.1 with h1 | hq₂
          · rw [hc] at h1; cases h1
          · have ht' := oracleTree_relEval_substZero T₂ u₂ ρ wIn wOut
              (oracleTree_ppls_tagRight P₁ P₂ (T₂.subst (substZeroInPlace u₂)) (consEnv wIn ρ) wOut ht)
            simp only [u₂, evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
              evalTermPure_var, consEnv_zero] at ht'
            exact hw₂ ρ (pairNat 0 (sndNat wIn)) wOut
              (by rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat]; exact ⟨hq₂, hIn.2⟩) ht'
      | branchFalse hc he =>
          rw [evalSharp_weaken] at hc
          have he' := oracleTree_ppls_tagLeft P₁ P₂
            ((T₁.subst (substZeroInPlace u₁)).mapOut (sndTerm (.var 0))) (consEnv wIn ρ) wOut he
          obtain ⟨z, hz, rfl⟩ := OracleQueryTree.relEval_mapOut P₁.toSearchProblem
            (sndTerm (.var 0)) (T₁.subst (substZeroInPlace u₁)) (consEnv wIn ρ) wOut he'
          have hz' := oracleTree_relEval_substZero T₁ u₁ ρ wIn z hz
          simp only [u₁, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero] at hz'
          have hres := hw₁ ρ (sndNat wIn) z hIn.2 hz'
          rw [checkWit_listDisj_cons] at hres
          rcases hres with ⟨_, hq₁t⟩ | ⟨_, hΔ⟩
          · rw [checkWit_sharp] at hq₁t; rw [hq₁t] at hc; cases hc
          · simpa only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero] using hΔ
  | ctx, _, _, .sharpImplR (q₁ := q₁) π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let u : PV1Term false (ctx + 1) := pairTerm zeroTerm (.var 0)
      let post : PV1Term false (ctx + 1 + 1) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm) (pairTerm zeroTerm zeroTerm) (.var 0)
      let T' : OracleQueryTree 1 (ctx + 1) :=
        .branch (q₁.rename Fin.succ) ((T.subst (substZeroInPlace u)).mapOut post)
          (.leaf (pairTerm zeroTerm zeroTerm))
      refine ⟨P, T', by simp only [T', OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_mapOut,
          OracleQueryTree.maxQueries_subst, T12PlusWPHPProof.maxAxDepth]; exact Nat.max_le.mpr ⟨hq, Nat.zero_le _⟩,
        fun ρ wIn wOut hIn hrel => ?_⟩
      dsimp only [T'] at hrel
      cases hrel with
      | branchTrue hc ht =>
          rw [evalSharp_weaken] at hc
          obtain ⟨z, hz, rfl⟩ := OracleQueryTree.relEval_mapOut P.toSearchProblem post
            (T.subst (substZeroInPlace u)) (consEnv wIn ρ) wOut ht
          have hz' := oracleTree_relEval_substZero T u ρ wIn z hz
          simp only [u, evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_var, consEnv_zero] at hz'
          have hres := hw ρ (pairNat 0 wIn) z (by
            rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat]; exact ⟨hc, hIn⟩) hz'
          rw [checkWit_listDisj_cons] at hres
          simp only [post, evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
            evalTermPure_fstTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
          rcases hres with ⟨h0, hq₂⟩ | ⟨hne0, hrest⟩
          · simp only [h0, ↓reduceIte]
            rw [checkWit_listDisj_cons]; left
            simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat]
            rw [checkWit_sharp] at hq₂ ⊢
            simp only [evalSharp, Bool.or_eq_true]; exact ⟨trivial, Or.inr hq₂⟩
          · simp only [hne0, ↓reduceIte]; rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne0, hrest⟩
      | branchFalse hc he =>
          cases he; rw [evalSharp_weaken] at hc
          rw [checkWit_listDisj_cons]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat,
            checkWit_sharp, evalSharp, Bool.or_eq_true, Bool.not_eq_true', hc]
          exact ⟨trivial, Or.inl trivial⟩
  | ctx, _, _, .sAllL (b := b) (q := q) t π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let u : PV1Term false (ctx + 1) := pairTerm zeroTerm (sndTerm (sndTerm (.var 0)))
      refine ⟨P, T.subst (substZeroInPlace u), by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_sharp] at hIn
      have hIn2 := hIn.2; rw [checkWit_listConj_cons, checkWit_sharp] at hIn2
      have hbd := hIn.1
      rw [evalSharp, decide_eq_true_eq] at hbd
      change evalTerm defaultOracleFamily ρ t ≤ evalTerm defaultOracleFamily ρ (bitLenTerm b) at hbd
      rw [KPTStudentTeacherAndT12PLS.evalTerm_bitLenTerm] at hbd
      have hAll := hIn2.1; rw [evalSharp_sAll_iff] at hAll
      have hrel' := oracleTree_relEval_substZero T u ρ wIn wOut hrel
      simp only [u, evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
        evalTermPure_var, consEnv_zero] at hrel'
      refine hw ρ (pairNat 0 (sndNat (sndNat wIn))) wOut ?_ hrel'
      rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat]
      exact ⟨(KPTStudentTeacherAndT12PLS.evalSharp_substOne ρ t q).symm ▸ hAll _ hbd, hIn2.2⟩
  | ctx, _, _, .sAllR (b := b) (q := q) π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let ce : PV1Term false (ctx + 1) := (sAllCounterexTerm b q).rename Fin.succ
      let cond : PV1SharpFormula (ctx + 1) := (PV1SharpFormula.sAll b q).rename Fin.succ
      let post : OracleQueryTree 1 (ctx + 1) := .branch cond (.leaf (pairTerm zeroTerm zeroTerm))
        (T.subst (Fin.cases (pairTerm zeroTerm (.var 0)) (Fin.cases ce (fun i => .var i.succ))))
      refine ⟨P, post, by simp only [post, OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_subst,
          T12PlusWPHPProof.maxAxDepth, Nat.zero_le, Nat.max_eq_right]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      dsimp only [post] at hrel
      cases hrel with
      | branchTrue hc ht =>
          cases ht; rw [evalSharp_weaken] at hc
          rw [checkWit_listDisj_cons]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, fstNat_pairNat, checkWit_sharp]
          exact ⟨trivial, hc⟩
      | branchFalse hc he =>
          rw [evalSharp_weaken] at hc
          have hce := evalSharp_sAllCounterexTerm ρ b q hc
          have he' := oracleTree_relEval_finCases2 T (pairTerm zeroTerm (.var 0)) ce ρ wIn wOut he
          simp only [ce, evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_var,
            evalTermPure_weaken, consEnv_zero] at he'
          have hres := hw (consEnv (evalTermPure ρ (sAllCounterexTerm b q)) ρ) (pairNat 0 wIn) wOut (by
            rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat,
              listConj_map_rename, evalSharp_checkWit_rename]
            refine ⟨?_, hIn⟩
            simp only [evalSharp, decide_eq_true_eq, evalTermPure_var, consEnv_zero]
            rw [show evalTermPure (consEnv (evalTermPure ρ (sAllCounterexTerm b q)) ρ)
                (bitLenTerm (b.rename Fin.succ)) =
              bitLen (evalTermPure (consEnv (evalTermPure ρ (sAllCounterexTerm b q)) ρ)
                (b.rename Fin.succ)) from
              KPTStudentTeacherAndT12PLS.evalTerm_bitLenTerm defaultOracleFamily _ _]
            rw [evalTermPure_weaken]; exact decide_eq_true hce.1) he'
          rw [checkWit_listDisj_cons] at hres
          rcases hres with ⟨_, hqT⟩ | ⟨hne, hΔ⟩
          · rw [checkWit_sharp] at hqT; exact absurd hqT (by simp [hce.2])
          · rw [listDisj_map_rename, evalSharp_checkWit_rename] at hΔ
            rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, .sExL (b := b) (q := q) π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let wWit : PV1Term false (ctx + 1) := (sExWitnessTerm b q).rename Fin.succ
      let a0 : PV1Term false (ctx + 1) := pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0)))
      refine ⟨P, T.subst (Fin.cases a0 (Fin.cases wWit (fun i => .var i.succ))),
        by rw [OracleQueryTree.maxQueries_subst]; exact hq, fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_sharp] at hIn
      have hEx := evalSharp_sExWitnessTerm ρ b q hIn.1
      have hrel' := oracleTree_relEval_finCases2 T a0 wWit ρ wIn wOut hrel
      simp only [a0, wWit, evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
        evalTermPure_var, evalTermPure_weaken, consEnv_zero] at hrel'
      have hres := hw (consEnv (evalTermPure ρ (sExWitnessTerm b q)) ρ)
        (pairNat 0 (pairNat 0 (sndNat wIn))) wOut (by
          rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat,
            checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat,
            listConj_map_rename, evalSharp_checkWit_rename]
          refine ⟨?_, hEx.2, hIn.2⟩
          simp only [evalSharp, decide_eq_true_eq, evalTermPure_var, consEnv_zero]
          rw [show evalTermPure (consEnv (evalTermPure ρ (sExWitnessTerm b q)) ρ)
              (bitLenTerm (b.rename Fin.succ)) =
            bitLen (evalTermPure (consEnv (evalTermPure ρ (sExWitnessTerm b q)) ρ)
              (b.rename Fin.succ)) from
            KPTStudentTeacherAndT12PLS.evalTerm_bitLenTerm defaultOracleFamily _ _]
          rw [evalTermPure_weaken]; exact decide_eq_true hEx.1) hrel'
      rwa [listDisj_map_rename, evalSharp_checkWit_rename] at hres
  | ctx, _, _, .sExR (b := b) (q := q) t π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      refine ⟨P, T.subst (substZeroInPlace (sndTerm (.var 0))),
        by rw [OracleQueryTree.maxQueries_subst]; exact hq, fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_sharp] at hIn
      have hbd := hIn.1
      rw [evalSharp, decide_eq_true_eq] at hbd
      change evalTerm defaultOracleFamily ρ t ≤ evalTerm defaultOracleFamily ρ (bitLenTerm b) at hbd
      rw [KPTStudentTeacherAndT12PLS.evalTerm_bitLenTerm] at hbd
      have hrel' := oracleTree_relEval_substZero T (sndTerm (.var 0)) ρ wIn wOut hrel
      simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero] at hrel'
      have hres := hw ρ (sndNat wIn) wOut hIn.2 hrel'
      rw [checkWit_listDisj_cons] at hres ⊢
      rcases hres with ⟨h0, hqt⟩ | ⟨hne, hΔ⟩
      · left; refine ⟨h0, ?_⟩
        rw [checkWit_sharp] at hqt ⊢; rw [evalSharp_sEx_iff]
        exact ⟨evalTermPure ρ t, hbd,
          (KPTStudentTeacherAndT12PLS.evalSharp_substOne ρ t q) ▸ hqt⟩
      · exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, .conjL π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let u : PV1Term false (ctx + 1) :=
        pairTerm (fstTerm (fstTerm (.var 0))) (pairTerm (sndTerm (fstTerm (.var 0))) (sndTerm (.var 0)))
      refine ⟨P, T.subst (substZeroInPlace u), by rw [OracleQueryTree.maxQueries_subst]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_conj] at hIn
      have hrel' := oracleTree_relEval_substZero T u ρ wIn wOut hrel
      simp only [u, evalTermPure_pairTerm, evalTermPure_fstTerm, evalTermPure_sndTerm,
        evalTermPure_var, consEnv_zero] at hrel'
      refine hw ρ _ wOut ?_ hrel'
      rw [checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat,
        checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]
      exact ⟨hIn.1.1, hIn.1.2, hIn.2⟩
  | ctx, _, _, .conjR (φ := φ) d₁ d₂ => by
      obtain ⟨P₁, T₁, hq₁, hw₁⟩ := t12PlusWPHP_sequent_witnessing d₁
      obtain ⟨P₂, T₂, hq₂, hw₂⟩ := t12PlusWPHP_sequent_witnessing d₂
      let P := disjointUnionPPLS P₁ P₂
      let post : OracleQueryTree 1 (ctx + 2) :=
        .branch (.eq (fstTerm (.var 0)) zeroTerm)
          (((T₂.rename Fin.succ).tagQueries oneTerm).mapOut
            (condSharp (.eq (fstTerm (.var 0)) zeroTerm)
              (pairTerm zeroTerm (pairTerm (sndTerm (.var 1)) (sndTerm (.var 0)))) (.var 0)))
          (.leaf (.var 0))
      let T : OracleQueryTree 1 (ctx + 1) := (T₁.tagQueries zeroTerm).bind post
      refine ⟨P, T, by
          have hb := OracleQueryTree.maxQueries_bind (T₁.tagQueries zeroTerm) post
          simp only [OracleQueryTree.maxQueries_tagQueries, post, OracleQueryTree.maxQueries,
            OracleQueryTree.maxQueries_mapOut, OracleQueryTree.maxQueries_rename, Nat.max_zero] at hb
          exact Nat.le_trans hb (Nat.add_le_add hq₁ hq₂), fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z₁, hz₁, hpost⟩ := OracleQueryTree.relEval_bind P.toSearchProblem
        (T₁.tagQueries zeroTerm) post (consEnv wIn ρ) wOut hrel
      have h1 := hw₁ ρ wIn z₁ hIn (oracleTree_ppls_tagLeft P₁ P₂ T₁ (consEnv wIn ρ) z₁ hz₁)
      rw [checkWit_listDisj_cons] at h1
      dsimp only [post] at hpost
      cases hpost with
      | branchTrue hc ht =>
          simp only [evalSharp, decide_eq_true_eq, evalTermPure_fstTerm, evalTermPure_var,
            evalTermPure_zeroTerm, consEnv_zero] at hc
          have hφ : evalSharp (consEnv (sndNat z₁) ρ) φ.checkWitForm = true := by
            rcases h1 with ⟨_, hφ⟩ | ⟨hne, _⟩; exact hφ; exact absurd hc hne
          obtain ⟨z₂, hz₂, rfl⟩ := OracleQueryTree.relEval_mapOut P.toSearchProblem _ _
            (consEnv z₁ (consEnv wIn ρ)) wOut ht
          have hz₂' := T₂.relEval_rename P₂.toSearchProblem Fin.succ (consEnv z₁ (consEnv wIn ρ)) z₂
            (oracleTree_ppls_tagRight P₁ P₂ (T₂.rename Fin.succ) (consEnv z₁ (consEnv wIn ρ)) z₂ hz₂)
          have h2 := hw₂ ρ wIn z₂ hIn hz₂'
          rw [checkWit_listDisj_cons] at h2
          simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
            evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
          rcases h2 with ⟨h0, hψ⟩ | ⟨hne, hΔ⟩
          · simp only [h0, ↓reduceIte]; rw [checkWit_listDisj_cons]; left
            simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
              evalTermPure_var, consEnv_zero, PV1BoundedArithmetic.consEnv_succ,
              fstNat_pairNat, sndNat_pairNat, checkWit_conj]
            exact ⟨trivial, hφ, hψ⟩
          · simp only [hne, ↓reduceIte]; rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne, hΔ⟩
      | branchFalse hc he =>
          simp only [evalSharp, decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_var,
            evalTermPure_zeroTerm, consEnv_zero] at hc
          cases he; rw [checkWit_listDisj_cons]
          rcases h1 with ⟨h0, _⟩ | ⟨hne, hΔ⟩
          · exact absurd h0 hc
          · simp only [evalTermPure_var, consEnv_zero]; exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, .disjL (φ := φ) (ψ := ψ) d₁ d₂ => by
      obtain ⟨P₁, T₁, hq₁, hw₁⟩ := t12PlusWPHP_sequent_witnessing d₁
      obtain ⟨P₂, T₂, hq₂, hw₂⟩ := t12PlusWPHP_sequent_witnessing d₂
      let P := disjointUnionPPLS P₁ P₂
      let u : PV1Term false (ctx + 1) := pairTerm (sndTerm (fstTerm (.var 0))) (sndTerm (.var 0))
      let T : OracleQueryTree 1 (ctx + 1) :=
        .branch (.eq (fstTerm (fstTerm (.var 0))) zeroTerm)
          ((T₁.subst (substZeroInPlace u)).tagQueries zeroTerm)
          ((T₂.subst (substZeroInPlace u)).tagQueries oneTerm)
      refine ⟨P, T, by
          simp only [T, OracleQueryTree.maxQueries, OracleQueryTree.maxQueries_tagQueries,
            OracleQueryTree.maxQueries_subst, T12PlusWPHPProof.maxAxDepth]
          exact Nat.max_le.mpr ⟨Nat.le_trans hq₁ (Nat.le_max_left _ _),
            Nat.le_trans hq₂ (Nat.le_max_right _ _)⟩, fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_disj] at hIn
      dsimp only [T] at hrel
      cases hrel with
      | branchTrue hc ht =>
          simp only [evalSharp, decide_eq_true_eq, evalTermPure_fstTerm, evalTermPure_var,
            evalTermPure_zeroTerm, consEnv_zero] at hc
          have hφ : evalSharp (consEnv (sndNat (fstNat wIn)) ρ) φ.checkWitForm = true := by
            rcases hIn.1 with ⟨_, hφ⟩ | ⟨hne, _⟩; exact hφ; exact absurd hc hne
          have ht' := oracleTree_relEval_substZero T₁ u ρ wIn wOut
            (oracleTree_ppls_tagLeft P₁ P₂ (T₁.subst (substZeroInPlace u)) (consEnv wIn ρ) wOut ht)
          simp only [u, evalTermPure_pairTerm, evalTermPure_fstTerm, evalTermPure_sndTerm,
            evalTermPure_var, consEnv_zero] at ht'
          exact hw₁ ρ _ wOut (by rw [checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]; exact ⟨hφ, hIn.2⟩) ht'
      | branchFalse hc he =>
          simp only [evalSharp, decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_var,
            evalTermPure_zeroTerm, consEnv_zero] at hc
          have hψ : evalSharp (consEnv (sndNat (fstNat wIn)) ρ) ψ.checkWitForm = true := by
            rcases hIn.1 with ⟨h0, _⟩ | ⟨_, hψ⟩; exact absurd h0 hc; exact hψ
          have he' := oracleTree_relEval_substZero T₂ u ρ wIn wOut
            (oracleTree_ppls_tagRight P₁ P₂ (T₂.subst (substZeroInPlace u)) (consEnv wIn ρ) wOut he)
          simp only [u, evalTermPure_pairTerm, evalTermPure_fstTerm, evalTermPure_sndTerm,
            evalTermPure_var, consEnv_zero] at he'
          exact hw₂ ρ _ wOut (by rw [checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]; exact ⟨hψ, hIn.2⟩) he'
  | ctx, _, _, .disjR π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let post : PV1Term false (ctx + 1 + 1) :=
        condSharp (.eq (fstTerm (.var 0)) zeroTerm)
          (pairTerm zeroTerm (pairTerm zeroTerm (sndTerm (.var 0))))
          (condSharp (.eq (fstTerm (sndTerm (.var 0))) zeroTerm)
            (pairTerm zeroTerm (pairTerm oneTerm (sndTerm (sndTerm (.var 0)))))
            (pairTerm oneTerm (sndTerm (sndTerm (.var 0)))))
      refine ⟨P, T.mapOut post, by rw [OracleQueryTree.maxQueries_mapOut]; exact hq,
        fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z, hz, rfl⟩ := T.relEval_mapOut P.toSearchProblem post (consEnv wIn ρ) wOut hrel
      have hz' := hw ρ wIn z hIn hz
      rw [checkWit_listDisj_cons] at hz'
      simp only [post, evalTermPure_condSharp, evalSharp, decide_eq_true_eq,
        evalTermPure_fstTerm, evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
      rcases hz' with ⟨h0, hφ⟩ | ⟨hne0, hrest⟩
      · simp only [h0, ↓reduceIte]; rw [checkWit_listDisj_cons]; left
        simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
          evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat, checkWit_disj]
        exact ⟨trivial, Or.inl ⟨trivial, hφ⟩⟩
      · simp only [hne0, ↓reduceIte]; rw [checkWit_listDisj_cons] at hrest
        rcases hrest with ⟨h1, hψ⟩ | ⟨hne1, hΔ⟩
        · simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, h1, ↓reduceIte]
          rw [checkWit_listDisj_cons]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_oneTerm,
            evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat, checkWit_disj]
          exact ⟨trivial, Or.inr ⟨Nat.one_ne_zero, hψ⟩⟩
        · simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero, hne1, ↓reduceIte]
          rw [checkWit_listDisj_cons]; right
          simp only [evalTermPure_pairTerm, evalTermPure_oneTerm, evalTermPure_sndTerm,
            evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat]
          exact ⟨Nat.one_ne_zero, hΔ⟩
  | ctx, _, _, .bExL π => by
      obtain ⟨P, T, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
      let a0 : PV1Term false (ctx + 1) :=
        pairTerm zeroTerm (pairTerm (sndTerm (fstTerm (.var 0))) (sndTerm (.var 0)))
      let b0 : PV1Term false (ctx + 1) := fstTerm (fstTerm (.var 0))
      refine ⟨P, T.subst (Fin.cases a0 (Fin.cases b0 (fun i => .var i.succ))),
        by rw [OracleQueryTree.maxQueries_subst]; exact hq, fun ρ wIn wOut hIn hrel => ?_⟩
      rw [checkWit_listConj_cons, checkWit_bEx] at hIn
      have hrel' := oracleTree_relEval_finCases2 T a0 b0 ρ wIn wOut hrel
      simp only [a0, b0, evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_fstTerm,
        evalTermPure_sndTerm, evalTermPure_var, consEnv_zero] at hrel'
      have hres := hw (consEnv (fstNat (fstNat wIn)) ρ)
        (pairNat 0 (pairNat (sndNat (fstNat wIn)) (sndNat wIn))) wOut (by
          rw [checkWit_listConj_cons, checkWit_sharp, sndNat_pairNat,
            checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]
          refine ⟨?_, hIn.1.2, ?_⟩
          · simp only [evalSharp, decide_eq_true_eq, evalTermPure_var, evalTermPure_weaken, consEnv_zero]
            exact hIn.1.1
          · rw [listConj_map_rename, evalSharp_checkWit_rename]; exact hIn.2) hrel'
      rwa [listDisj_map_rename, evalSharp_checkWit_rename] at hres
  | ctx, _, _, .bExR (b := b) (φ := φ) t d₁ d₂ => by
      obtain ⟨P₁, T₁, hq₁, hw₁⟩ := t12PlusWPHP_sequent_witnessing d₁
      obtain ⟨P₂, T₂, hq₂, hw₂⟩ := t12PlusWPHP_sequent_witnessing d₂
      let P := disjointUnionPPLS P₁ P₂
      let tW : PV1Term false (ctx + 1 + 1) := (t.rename Fin.succ).rename Fin.succ
      let post : OracleQueryTree 1 (ctx + 2) :=
        .branch (.eq (fstTerm (.var 0)) zeroTerm)
          (((T₂.rename Fin.succ).tagQueries oneTerm).mapOut
            (condSharp (.eq (fstTerm (.var 0)) zeroTerm)
              (pairTerm zeroTerm (pairTerm (tW.rename Fin.succ) (sndTerm (.var 0)))) (.var 0)))
          (.leaf (.var 0))
      let T : OracleQueryTree 1 (ctx + 1) := (T₁.tagQueries zeroTerm).bind post
      refine ⟨P, T, by
          have hb := OracleQueryTree.maxQueries_bind (T₁.tagQueries zeroTerm) post
          simp only [OracleQueryTree.maxQueries_tagQueries, post, OracleQueryTree.maxQueries,
            OracleQueryTree.maxQueries_mapOut, OracleQueryTree.maxQueries_rename, Nat.max_zero] at hb
          exact Nat.le_trans hb (Nat.add_le_add hq₁ hq₂), fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z₁, hz₁, hpost⟩ := OracleQueryTree.relEval_bind P.toSearchProblem
        (T₁.tagQueries zeroTerm) post (consEnv wIn ρ) wOut hrel
      have h1 := hw₁ ρ wIn z₁ hIn (oracleTree_ppls_tagLeft P₁ P₂ T₁ (consEnv wIn ρ) z₁ hz₁)
      rw [checkWit_listDisj_cons, checkWit_sharp] at h1
      dsimp only [post] at hpost
      cases hpost with
      | branchTrue hc ht =>
          simp only [evalSharp, decide_eq_true_eq, evalTermPure_fstTerm, evalTermPure_var,
            evalTermPure_zeroTerm, consEnv_zero] at hc
          have hle : evalTermPure ρ t ≤ evalTermPure ρ b := by
            rcases h1 with ⟨_, hle⟩ | ⟨hne, _⟩
            · simp only [evalSharp, decide_eq_true_eq] at hle; exact hle
            · exact absurd hc hne
          obtain ⟨z₂, hz₂, rfl⟩ := OracleQueryTree.relEval_mapOut P.toSearchProblem _ _
            (consEnv z₁ (consEnv wIn ρ)) wOut ht
          have hz₂' := T₂.relEval_rename P₂.toSearchProblem Fin.succ (consEnv z₁ (consEnv wIn ρ)) z₂
            (oracleTree_ppls_tagRight P₁ P₂ (T₂.rename Fin.succ) (consEnv z₁ (consEnv wIn ρ)) z₂ hz₂)
          have h2 := hw₂ ρ wIn z₂ hIn hz₂'
          rw [checkWit_listDisj_cons] at h2
          simp only [evalTermPure_condSharp, evalSharp, decide_eq_true_eq, evalTermPure_fstTerm,
            evalTermPure_var, evalTermPure_zeroTerm, consEnv_zero]
          rcases h2 with ⟨h0, hφt⟩ | ⟨hne, hΔ⟩
          · simp only [h0, ↓reduceIte]; rw [checkWit_listDisj_cons]; left
            simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
              evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat, checkWit_bEx, tW, evalTermPure_weaken]
            refine ⟨trivial, hle, ?_⟩
            rw [evalSharp_checkWit_subst] at hφt
            have henv : (fun i => evalTermPure ρ (substOne t i)) = consEnv (evalTermPure ρ t) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [henv] at hφt; exact hφt
          · simp only [hne, ↓reduceIte]; rw [checkWit_listDisj_cons]; exact Or.inr ⟨hne, hΔ⟩
      | branchFalse hc he =>
          simp only [evalSharp, decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_var,
            evalTermPure_zeroTerm, consEnv_zero] at hc
          cases he; rw [checkWit_listDisj_cons]
          rcases h1 with ⟨h0, _⟩ | ⟨hne, hΔ⟩
          · exact absurd h0 hc
          · simp only [evalTermPure_var, consEnv_zero]; exact Or.inr ⟨hne, hΔ⟩
  | ctx, _, _, .cut A d₁ d₂ => by
      obtain ⟨P₁, T₁, hq₁, hw₁⟩ := t12PlusWPHP_sequent_witnessing d₁
      obtain ⟨P₂, T₂, hq₂, hw₂⟩ := t12PlusWPHP_sequent_witnessing d₂
      let P := disjointUnionPPLS P₁ P₂
      let σ₂ : Fin (ctx + 1) → PV1Term false (ctx + 2) :=
        Fin.cases (pairTerm (sndTerm (.var 0)) (.var 1)) (fun i => .var i.succ.succ)
      let post : OracleQueryTree 1 (ctx + 2) :=
        .branch (.eq (fstTerm (.var 0)) zeroTerm)
          ((T₂.subst σ₂).tagQueries oneTerm) (.leaf (sndTerm (.var 0)))
      let T : OracleQueryTree 1 (ctx + 1) := (T₁.tagQueries zeroTerm).bind post
      refine ⟨P, T, by
          have hb := OracleQueryTree.maxQueries_bind (T₁.tagQueries zeroTerm) post
          simp only [OracleQueryTree.maxQueries_tagQueries, post, OracleQueryTree.maxQueries,
            OracleQueryTree.maxQueries_subst, Nat.max_zero] at hb
          exact Nat.le_trans hb (Nat.add_le_add hq₁ hq₂), fun ρ wIn wOut hIn hrel => ?_⟩
      obtain ⟨z₁, hz₁, hpost⟩ := OracleQueryTree.relEval_bind P.toSearchProblem
        (T₁.tagQueries zeroTerm) post (consEnv wIn ρ) wOut hrel
      have h1 := hw₁ ρ wIn z₁ hIn (oracleTree_ppls_tagLeft P₁ P₂ T₁ (consEnv wIn ρ) z₁ hz₁)
      rw [checkWit_listDisj_cons] at h1
      dsimp only [post] at hpost
      cases hpost with
      | branchTrue hc ht =>
          simp only [evalSharp, decide_eq_true_eq, evalTermPure_fstTerm, evalTermPure_var,
            evalTermPure_zeroTerm, consEnv_zero] at hc
          have hA : evalSharp (consEnv (sndNat z₁) ρ) A.checkWitForm = true := by
            rcases h1 with ⟨_, hA⟩ | ⟨hne, _⟩; exact hA; exact absurd hc hne
          have ht' := T₂.relEval_subst P₂.toSearchProblem σ₂ (consEnv z₁ (consEnv wIn ρ)) wOut
            (oracleTree_ppls_tagRight P₁ P₂ (T₂.subst σ₂) (consEnv z₁ (consEnv wIn ρ)) wOut ht)
          have henv : (fun i => evalTermPure (consEnv z₁ (consEnv wIn ρ)) (σ₂ i)) =
              consEnv (pairNat (sndNat z₁) wIn) ρ := by
            funext i; cases i using Fin.cases with
            | zero => simp only [σ₂, Fin.cases_zero, evalTermPure_pairTerm, evalTermPure_sndTerm,
                evalTermPure_var, consEnv_zero]; rfl
            | succ _ => rfl
          rw [henv] at ht'
          exact hw₂ ρ _ wOut (by rw [checkWit_listConj_cons, fstNat_pairNat, sndNat_pairNat]; exact ⟨hA, hIn⟩) ht'
      | branchFalse hc he =>
          simp only [evalSharp, decide_eq_false_iff_not, evalTermPure_fstTerm, evalTermPure_var,
            evalTermPure_zeroTerm, consEnv_zero] at hc
          cases he; rcases h1 with ⟨h0, _⟩ | ⟨_, hΔ⟩
          · exact absurd h0 hc
          · simp only [evalTermPure_sndTerm, evalTermPure_var, consEnv_zero]; exact hΔ
  | ctx, _, _, .axPLS P => by
      let P' : PV1PPLSInstance 1 := ⟨AxInstance.packArity1 (ax := .pls) P, AxInstance.default1 .wphp⟩
      let qVec : Fin 1 → PV1Term false (ctx + 1) := fun _ => (packTermVec PV1Term.var).rename Fin.succ
      refine ⟨P', .ask qVec (.leaf (pairTerm zeroTerm (pairTerm (fstTerm (.var 0)) zeroTerm))),
        Nat.le_refl 1, fun ρ wIn wOut _ hrel => ?_⟩
      cases hrel with
      | ask ha hcont =>
          cases hcont; rw [PV1PPLSInstance.toSearchProblem_isSolution_iff] at ha
          have hq : (fun _ : Fin 1 => evalTermPure (consEnv wIn ρ) (qVec 0)) =
              (fun _ => evalTermPure ρ (packTermVec PV1Term.var)) := by
            funext _; simp only [qVec, evalTermPure_weaken]
          rw [hq] at ha
          have hsol := (AxInstance.packArity1_isSolution_iff (ax := .pls) P ρ _).mp
            (by simpa [AxInstance.toSearchProblem, plsToSearchProblem_isSolution_iff] using ha.2.1)
          dsimp only [AxInstance.toSearchProblem] at hsol; rw [plsToSearchProblem_isSolution_iff] at hsol
          rw [checkWit_listDisj_cons]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_fstTerm,
            evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat,
            PV1PLSInstance.totalityFormula, checkWit_bEx, checkWit_sharp]
          refine ⟨trivial, hsol.1, ?_⟩
          simp only [PV1PLSInstance.isLocalOptForm, evalSharp, decide_eq_true_eq, P.eval_nextCost]
          exact hsol.2
  | ctx, _, _, .axWPHP W => by
      let P'' : PV1PPLSInstance 1 := ⟨AxInstance.default1 .pls, AxInstance.packArity1 (ax := .wphp) W⟩
      let qVec : Fin 1 → PV1Term false (ctx + 1) := fun _ => (packTermVec PV1Term.var).rename Fin.succ
      refine ⟨P'', .ask qVec (.leaf (pairTerm zeroTerm (pairTerm (sndTerm (.var 0)) zeroTerm))),
        Nat.le_refl 1, fun ρ wIn wOut _ hrel => ?_⟩
      cases hrel with
      | ask ha hcont =>
          cases hcont; rw [PV1PPLSInstance.toSearchProblem_isSolution_iff] at ha
          have hq : (fun _ : Fin 1 => evalTermPure (consEnv wIn ρ) (qVec 0)) =
              (fun _ => evalTermPure ρ (packTermVec PV1Term.var)) := by
            funext _; simp only [qVec, evalTermPure_weaken]
          rw [hq] at ha
          have hsol := (AxInstance.packArity1_isSolution_iff (ax := .wphp) W ρ _).mp (by
            simpa [AxInstance.toSearchProblem, PV1WeakPigeonInstance.toSearchProblem_isSolution_iff] using ha.2.2)
          dsimp only [AxInstance.toSearchProblem] at hsol
          rw [PV1WeakPigeonInstance.toSearchProblem_isSolution_iff] at hsol
          rw [checkWit_listDisj_cons]; left
          simp only [evalTermPure_pairTerm, evalTermPure_zeroTerm, evalTermPure_sndTerm,
            evalTermPure_var, consEnv_zero, fstNat_pairNat, sndNat_pairNat,
            PV1WeakPigeonInstance.totalityFormula, checkWit_bEx, checkWit_sharp]
          exact ⟨trivial, hsol.1, (W.eval_isSolutionForm_iff ρ _).mpr hsol.2⟩

/-- **Forward `T¹₂ + WPHP(PV₁) ⇒ PPLS` Witnessing (`t12PlusWPHP_witnessing`):**
Every `PV1SearchProblem ctx` proved total in `T12PlusWPHPProof true [] [R.toSigma1b]` admits a
`BoundedTuringReduces` (and compiled `TuringReduces`) reduction to some `P : PV1PPLSInstance 1`. -/
theorem t12PlusWPHP_witnessing {ctx : Nat} (R : PV1SearchProblem ctx)
    (π : T12PlusWPHPProof true [] [R.toSigma1b]) :
    ∃ (P : PV1PPLSInstance 1) (r : BoundedTuringReduces R P.toSearchProblem),
      r.tree.maxQueries ≤ π.maxAxDepth ∧ Nonempty (TuringReduces R P.toSearchProblem) := by
  obtain ⟨P, T₀, hq, hw⟩ := t12PlusWPHP_sequent_witnessing π
  let T : OracleQueryTree 1 ctx :=
    (T₀.subst (Fin.cases zeroTerm PV1Term.var)).mapOut (fstTerm (sndTerm (.var 0)))
  have hsound : ∀ (ρ : Fin ctx → Nat) (y : Nat),
      T.RelEval P.toSearchProblem ρ y → R.IsSolution ρ y := fun ρ y hy => by
    dsimp only [T] at hy
    obtain ⟨z, hz, rfl⟩ := OracleQueryTree.relEval_mapOut P.toSearchProblem
      (fstTerm (sndTerm (.var 0))) (T₀.subst (Fin.cases zeroTerm PV1Term.var)) ρ y hy
    have hz' := T₀.relEval_subst P.toSearchProblem (Fin.cases zeroTerm PV1Term.var) ρ z hz
    have henv : (fun i => evalTermPure ρ (Fin.cases zeroTerm PV1Term.var i)) = consEnv 0 ρ := by
      funext i; cases i using Fin.cases <;> rfl
    rw [henv] at hz'
    have hdisj := hw ρ 0 z
      (by simp [listConj, Sigma1bFormula.checkWitForm, PV1SharpFormula.rename, evalSharp]) hz'
    rw [checkWit_listDisj_cons] at hdisj
    rcases hdisj with ⟨_, hbex⟩ | ⟨_, hbot⟩
    · rw [PV1SearchProblem.toSigma1b, checkWit_bEx, checkWit_sharp] at hbex
      simp only [evalTermPure_fstTerm, evalTermPure_sndTerm, evalTermPure_var, consEnv_zero]
      refine ⟨hbex.1, ?_⟩
      have hv := hbex.2
      simp only [PV1SearchProblem.verForm, evalSharp, evalTermPure, evalTerm, evalTerm_oneTerm] at hv
      exact of_decide_eq_true hv
    · simp only [listDisj, checkWit_sharp, evalSharp] at hbot; cases hbot
  let r : BoundedTuringReduces R P.toSearchProblem := ⟨T, hsound⟩
  refine ⟨P, r, ?_, ⟨r.toTuring⟩⟩
  simp only [r, T, OracleQueryTree.maxQueries_mapOut, OracleQueryTree.maxQueries_subst]
  exact hq

/-- Substitute parameter terms into a `PV1PPLSInstance`. -/
def pplsSubst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (P : PV1PPLSInstance ctx₁) : PV1PPLSInstance ctx₂ where
  pls := AxInstance.subst (ax := .pls) σ P.pls
  pwpp := AxInstance.subst (ax := .wphp) σ P.pwpp

/-- Helper: `pplsSubst` commutes with `IsSolution`. -/
private theorem pplsSubst_isSolution_iff {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (P : PV1PPLSInstance ctx₁)
    (ρ : Fin ctx₂ → Nat) (y : Nat) :
    (pplsSubst σ P).toSearchProblem.IsSolution ρ y ↔
      P.toSearchProblem.IsSolution (fun i => evalTermPure ρ (σ i)) y := by
  rw [PV1PPLSInstance.toSearchProblem_isSolution_iff, PV1PPLSInstance.toSearchProblem_isSolution_iff]
  have hpls := AxInstance.subst_isSolution_iff (ax := .pls) σ P.pls ρ (fstNat y)
  have hpwpp := AxInstance.subst_isSolution_iff (ax := .wphp) σ P.pwpp ρ (sndNat y)
  dsimp only [AxInstance.toSearchProblem] at hpls hpwpp
  rw [plsToSearchProblem_isSolution_iff, plsToSearchProblem_isSolution_iff] at hpls
  rw [PV1WeakPigeonInstance.toSearchProblem_isSolution_iff,
    PV1WeakPigeonInstance.toSearchProblem_isSolution_iff] at hpwpp
  have hpb : evalTermPure ρ (pplsSubst σ P).pls.bound =
      evalTermPure (fun i => evalTermPure ρ (σ i)) P.pls.bound := by
    simp [pplsSubst, AxInstance.subst, evalTermPure_subst]
  have hlp : evalTermPure ρ (pplsSubst σ P).pwpp.lenParam =
      evalTermPure (fun i => evalTermPure ρ (σ i)) P.pwpp.lenParam := by
    simp [pplsSubst, AxInstance.subst, evalTermPure_subst]
  have hdom : evalTermPure ρ (pplsSubst σ P).pwpp.domBound =
      evalTermPure (fun i => evalTermPure ρ (σ i)) P.pwpp.domBound := by
    simp only [PV1WeakPigeonInstance.domBound, evalTermPure_ones2LenTerm, evalTermPure_s1Term, hlp]
  have hwbd : evalTermPure ρ (pplsSubst σ P).witBound =
      evalTermPure (fun i => evalTermPure ρ (σ i)) P.witBound :=
    evalTermPure_pairBoundTerm_congr hpb (evalTermPure_pairBoundTerm_congr hdom hdom)
  dsimp only [PV1PPLSInstance.IsSolution, pplsSubst] at hwbd ⊢
  rw [hwbd, hpls, hpwpp]

/-- Identity axiom in `T12PlusWPHPProof true` via `PV1PlusAxProof.ax`. -/
private def t12Ax {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)} {φ : Sigma1bFormula ctx} :
    T12PlusWPHPProof true (φ :: Γ) (φ :: Δ) := .liftPV1 .ax

@[simp] private theorem maxAxDepth_t12Ax {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    {φ : Sigma1bFormula ctx} : (t12Ax (Γ := Γ) (Δ := Δ) (φ := φ)).maxAxDepth = 0 := rfl

/-- Helper: 4-hypothesis sharp modus ponens via `trueSharpAx`. -/
private def t12PlusWPHP_sharp_of_four {ctx : Nat} (c₁ c₂ c₃ c₄ g : PV1SharpFormula ctx)
    (h : ∀ ρ, evalSharp ρ c₁ = true → evalSharp ρ c₂ = true →
      evalSharp ρ c₃ = true → evalSharp ρ c₄ = true → evalSharp ρ g = true) :
    T12PlusWPHPProof true [.sharp c₁, .sharp c₂, .sharp c₃, .sharp c₄] [.sharp g] :=
  let imp4 := PV1SharpFormula.impl c₁ (.impl c₂ (.impl c₃ (.impl c₄ g)))
  have himp4 : ∀ ρ, evalSharp ρ imp4 = true := fun ρ => by
    simp only [imp4, evalSharp, Bool.or_eq_true, Bool.not_eq_true']
    by_cases h1 : evalSharp ρ c₁ = true
    · right; by_cases h2 : evalSharp ρ c₂ = true
      · right; by_cases h3 : evalSharp ρ c₃ = true
        · right; by_cases h4 : evalSharp ρ c₄ = true
          · exact Or.inr (h ρ h1 h2 h3 h4)
          · exact Or.inl (Bool.eq_false_iff.mpr h4)
        · exact Or.inl (Bool.eq_false_iff.mpr h3)
      · exact Or.inl (Bool.eq_false_iff.mpr h2)
    · exact Or.inl (Bool.eq_false_iff.mpr h1)
  .cut (.sharp imp4) (.liftPV1 (.trueSharpAx rfl himp4))
    (.sharpImplL t12Ax (.sharpImplL (.weakenL t12Ax)
      (.sharpImplL (.weakenL (.weakenL t12Ax))
        (.sharpImplL (.weakenL (.weakenL (.weakenL t12Ax))) t12Ax))))

/-- Every `PV1PPLSInstance ctx` is provably total in `T12PlusWPHPProof true` (`maxAxDepth ≤ 2`). -/
def ppls_provable_in_t12PlusWPHP {ctx : Nat} (P : PV1PPLSInstance ctx) :
    T12PlusWPHPProof true [] [P.toSearchProblem.toSigma1b] :=
  let dPLS : T12PlusWPHPProof true [] [P.pls.totalityFormula] := .axPLS P.pls
  let dWPHP : T12PlusWPHPProof true [P.pls.totalityFormula] [P.pwpp.totalityFormula] :=
    .weakenL (.axWPHP P.pwpp)
  let c₃ : PV1SharpFormula (ctx + 2) :=
    .le (.var 0) ((P.pwpp.witBound.rename Fin.succ).rename Fin.succ)
  let c₄ : PV1SharpFormula (ctx + 2) := P.pwpp.isSolutionForm.rename (liftRen Fin.succ)
  let c₁ : PV1SharpFormula (ctx + 2) :=
    (PV1SharpFormula.le (.var 0) (P.pls.bound.rename Fin.succ)).rename Fin.succ
  let c₂ : PV1SharpFormula (ctx + 2) := P.pls.isLocalOptForm.rename Fin.succ
  let wit : PV1Term false (ctx + 2) := pairTerm (.var 1) (.var 0)
  let wb₂ : PV1Term false (ctx + 2) := (P.witBound.rename Fin.succ).rename Fin.succ
  let ver₂ : PV1SharpFormula (ctx + 3) :=
    (P.toSearchProblem.verForm.rename (liftRen Fin.succ)).rename (liftRen Fin.succ)
  let dLe : T12PlusWPHPProof true [.sharp c₃, .sharp c₄, .sharp c₁, .sharp c₂] [.sharp (.le wit wb₂)] :=
    t12PlusWPHP_sharp_of_four c₃ c₄ c₁ c₂ (.le wit wb₂) fun ρ hs3 hs4 hs1 hs2 => by
      let s := ρ 1; let c := ρ 0; let ρ₀ : Fin ctx → Nat := fun i => ρ i.succ.succ
      have hρ : ρ = consEnv c (consEnv s ρ₀) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => cases j using Fin.cases <;> rfl
      rw [hρ] at hs1 hs3 ⊢
      have hbd1 : s ≤ evalTermPure ρ₀ P.pls.bound := by
        simpa only [c₁, evalSharp_weaken, evalSharp, decide_eq_true_eq,
          evalTermPure_weaken, evalTermPure_var, consEnv_zero] using hs1
      have hbd2 : c ≤ evalTermPure ρ₀ P.pwpp.witBound := by
        simpa only [c₃, evalSharp, decide_eq_true_eq,
          evalTermPure_weaken, evalTermPure_var, consEnv_zero] using hs3
      have hwb : evalTermPure (consEnv c (consEnv s ρ₀)) wb₂ = evalTermPure ρ₀ P.witBound := by
        simp only [wb₂, evalTermPure_weaken]
      simp only [evalSharp, decide_eq_true_eq, wit, evalTermPure_pairTerm, evalTermPure_var,
        consEnv_zero, PV1BoundedArithmetic.consEnv_succ, hwb]
      exact pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ₀ P.pls.bound P.pwpp.witBound hbd1 hbd2
  let dVer : T12PlusWPHPProof true [.sharp c₃, .sharp c₄, .sharp c₁, .sharp c₂]
      [.sharp (ver₂.subst (substOne wit))] :=
    t12PlusWPHP_sharp_of_four c₃ c₄ c₁ c₂ (ver₂.subst (substOne wit)) fun ρ hs3 hs4 hs1 hs2 => by
      let s := ρ 1; let c := ρ 0; let ρ₀ : Fin ctx → Nat := fun i => ρ i.succ.succ
      have hρ : ρ = consEnv c (consEnv s ρ₀) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => cases j using Fin.cases <;> rfl
      rw [hρ] at hs1 hs2 hs3 hs4 ⊢
      have hpls : P.pls.IsLocalOpt ρ₀ s := by
        have h1 : s ≤ evalTermPure ρ₀ P.pls.bound := by
          simpa only [c₁, evalSharp_weaken, evalSharp, decide_eq_true_eq,
            evalTermPure_weaken, evalTermPure_var, consEnv_zero] using hs1
        have h2 : evalSharp (consEnv s ρ₀) P.pls.isLocalOptForm = true := by
          simpa only [c₂, evalSharp_weaken] using hs2
        simp only [PV1PLSInstance.isLocalOptForm, evalSharp, decide_eq_true_eq, P.pls.eval_nextCost] at h2
        exact ⟨h1, h2⟩
      have hpwpp : P.pwpp.IsSolution ρ₀ c := by
        have h3 : c ≤ evalTermPure ρ₀ P.pwpp.witBound := by
          simpa only [c₃, evalSharp, decide_eq_true_eq,
            evalTermPure_weaken, evalTermPure_var, consEnv_zero] using hs3
        have h4 : evalSharp (consEnv c ρ₀) P.pwpp.isSolutionForm = true := by
          have hs4' := hs4
          dsimp only [c₄] at hs4'
          rw [evalSharp_rename] at hs4'
          have henv4 : (fun i => consEnv c (consEnv s ρ₀) (liftRen Fin.succ i)) = consEnv c ρ₀ := by
            funext i; cases i using Fin.cases <;> rfl
          rwa [henv4] at hs4'
        exact ⟨h3, (P.pwpp.eval_isSolutionForm_iff ρ₀ c).mp h4⟩
      have hsol : P.toSearchProblem.IsSolution ρ₀ (pairNat s c) :=
        (P.toSearchProblem_isSolution_iff ρ₀ (pairNat s c)).mpr
          ⟨pairNat_le_eval_pairBoundTerm defaultOracleFamily ρ₀ P.pls.bound P.pwpp.witBound hpls.1 hpwpp.1,
           by simpa only [fstNat_pairNat, sndNat_pairNat] using ⟨hpls, hpwpp⟩⟩
      rw [KPTStudentTeacherAndT12PLS.evalSharp_substOne, evalSharp_rename, evalSharp_rename]
      have henv : (fun i =>
          consEnv (evalTermPure (consEnv c (consEnv s ρ₀)) wit) (consEnv c (consEnv s ρ₀))
            (liftRen Fin.succ (liftRen Fin.succ i))) = consEnv (pairNat s c) ρ₀ := by
        funext i; cases i using Fin.cases with
        | zero =>
            simp only [wit, evalTermPure_pairTerm, evalTermPure_var, liftRen,
              Fin.cases_zero, consEnv_zero]
            have h1 : (1 : Fin (ctx + 2)) = Fin.succ 0 :=
              Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.zero_lt_succ ctx)))
            rw [h1, PV1BoundedArithmetic.consEnv_succ]; rfl
        | succ j => rfl
      rw [henv]
      simp only [PV1SearchProblem.verForm, evalSharp, evalTermPure, evalTerm, evalTerm_oneTerm]
      exact decide_eq_true hsol.2
  let c₀ : Sigma1bFormula (ctx + 1) :=
    .sharp (PV1SharpFormula.le (.var 0) (P.pls.bound.rename Fin.succ))
  have dPair : T12PlusWPHPProof true [P.pls.totalityFormula, P.pwpp.totalityFormula]
      [P.toSearchProblem.toSigma1b] :=
    .bExL (.exchangeL (Γ₁ := [c₀]) (.exchangeL (Γ₁ := []) (.bExL (.bExR wit dLe dVer))))
  .cut P.pls.totalityFormula (.exchangeR (Δ₁ := []) (.weakenR dPLS))
    (.cut P.pwpp.totalityFormula (.exchangeR (Δ₁ := []) (.weakenR dWPHP))
      (.exchangeL (Γ₁ := []) dPair))

private theorem maxAxDepth_t12PlusWPHP_sharp_of_four {ctx : Nat} (c₁ c₂ c₃ c₄ g : PV1SharpFormula ctx)
    (h : ∀ ρ, evalSharp ρ c₁ = true → evalSharp ρ c₂ = true →
      evalSharp ρ c₃ = true → evalSharp ρ c₄ = true → evalSharp ρ g = true) :
    (t12PlusWPHP_sharp_of_four c₁ c₂ c₃ c₄ g h).maxAxDepth = 0 := rfl

private theorem maxAxDepth_ppls_provable_in_t12PlusWPHP {ctx : Nat} (P : PV1PPLSInstance ctx) :
    (ppls_provable_in_t12PlusWPHP P).maxAxDepth = 2 := by
  simp only [ppls_provable_in_t12PlusWPHP, T12PlusWPHPProof.maxAxDepth,
    t12PlusWPHP_sharp_of_four, t12Ax]
  decide

private def t12PlusWPHP_em {ctx : Nat} (Γ Δ : List (Sigma1bFormula ctx)) (c : PV1SharpFormula ctx) :
    T12PlusWPHPProof true Γ (.sharp (.disj c (.neg c)) :: Δ) :=
  .sharpDisjR (.exchangeR (Δ₁ := []) (.sharpNegR t12Ax))

@[simp] private theorem maxAxDepth_t12PlusWPHP_em {ctx : Nat}
    (Γ Δ : List (Sigma1bFormula ctx)) (c : PV1SharpFormula ctx) :
    (t12PlusWPHP_em Γ Δ c).maxAxDepth = 0 := rfl

/-- Helper: functorial rename composition on `PV1Term`. -/
private theorem pv1TermRenComp {b : Bool} {c₁ c₂ c₃ : Nat}
    (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) :
    ∀ t : PV1Term b c₁, (t.rename r₁).rename r₂ = t.rename (r₂ ∘ r₁)
  | .var _ => rfl
  | .app _ args => by
      simp only [PV1Term.rename]; congr 1; funext j; exact pv1TermRenComp r₁ r₂ (args j)

/-- Helper: functorial rename composition on `PV1SharpFormula`. -/
private theorem pv1SharpRenComp :
    ∀ {c₁ c₂ c₃ : Nat} (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) (φ : PV1SharpFormula c₁),
      (φ.rename r₁).rename r₂ = φ.rename (r₂ ∘ r₁)
  | _, _, _, _, _, .top | _, _, _, _, _, .bot => rfl
  | _, _, _, r₁, r₂, .eq _ _ => by simp only [PV1SharpFormula.rename, pv1TermRenComp]
  | _, _, _, r₁, r₂, .le _ _ => by simp only [PV1SharpFormula.rename, pv1TermRenComp]
  | _, _, _, r₁, r₂, .neg φ => congrArg PV1SharpFormula.neg (pv1SharpRenComp r₁ r₂ φ)
  | _, _, _, r₁, r₂, .conj φ ψ =>
      congrArg₂ PV1SharpFormula.conj (pv1SharpRenComp r₁ r₂ φ) (pv1SharpRenComp r₁ r₂ ψ)
  | _, _, _, r₁, r₂, .disj φ ψ =>
      congrArg₂ PV1SharpFormula.disj (pv1SharpRenComp r₁ r₂ φ) (pv1SharpRenComp r₁ r₂ ψ)
  | _, _, _, r₁, r₂, .impl φ ψ =>
      congrArg₂ PV1SharpFormula.impl (pv1SharpRenComp r₁ r₂ φ) (pv1SharpRenComp r₁ r₂ ψ)
  | _, _, _, r₁, r₂, .sAll _ _ => by
      have hl : liftRen r₂ ∘ liftRen r₁ = liftRen (r₂ ∘ r₁) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [PV1SharpFormula.rename, pv1TermRenComp, pv1SharpRenComp, hl]
  | _, _, _, r₁, r₂, .sEx _ _ => by
      have hl : liftRen r₂ ∘ liftRen r₁ = liftRen (r₂ ∘ r₁) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [PV1SharpFormula.rename, pv1TermRenComp, pv1SharpRenComp, hl]

/-- Helper: functorial rename composition on `Sigma1bFormula`. -/
private theorem sigma1bRenComp :
    ∀ {c₁ c₂ c₃ : Nat} (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) (φ : Sigma1bFormula c₁),
      (φ.rename r₁).rename r₂ = φ.rename (r₂ ∘ r₁)
  | _, _, _, r₁, r₂, .sharp q => congrArg Sigma1bFormula.sharp (pv1SharpRenComp r₁ r₂ q)
  | _, _, _, r₁, r₂, .conj φ ψ =>
      congrArg₂ Sigma1bFormula.conj (sigma1bRenComp r₁ r₂ φ) (sigma1bRenComp r₁ r₂ ψ)
  | _, _, _, r₁, r₂, .disj φ ψ =>
      congrArg₂ Sigma1bFormula.disj (sigma1bRenComp r₁ r₂ φ) (sigma1bRenComp r₁ r₂ ψ)
  | _, _, _, r₁, r₂, .bEx _ _ => by
      have hl : liftRen r₂ ∘ liftRen r₁ = liftRen (r₂ ∘ r₁) := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [Sigma1bFormula.rename, pv1TermRenComp, sigma1bRenComp, hl]

/-- Helper: identity rename on `Sigma1bFormula`. -/
private theorem sigma1bRenId : ∀ {ctx : Nat} (φ : Sigma1bFormula ctx), φ.rename id = φ := by
  have ht : ∀ {b : Bool} {ctx : Nat} (t : PV1Term b ctx), t.rename id = t := by
    intro b ctx t; induction t with
    | var _ => rfl
    | app _ args ih => simp only [PV1Term.rename]; congr 1; funext j; exact ih j
  have hLift : ∀ (k : Nat), liftRen (id : Fin k → Fin k) = id := fun k => by
    funext i; cases i using Fin.cases <;> rfl
  have hs : ∀ {ctx : Nat} (q : PV1SharpFormula ctx), q.rename id = q := by
    intro ctx q; induction q with
    | top | bot => rfl
    | eq _ _ | le _ _ => simp only [PV1SharpFormula.rename, ht]
    | neg _ ih => exact congrArg PV1SharpFormula.neg ih
    | conj _ _ ih1 ih2 => exact congrArg₂ PV1SharpFormula.conj ih1 ih2
    | disj _ _ ih1 ih2 => exact congrArg₂ PV1SharpFormula.disj ih1 ih2
    | impl _ _ ih1 ih2 => exact congrArg₂ PV1SharpFormula.impl ih1 ih2
    | sAll _ _ ih | sEx _ _ ih =>
        simp only [PV1SharpFormula.rename, ht, hLift, ih]
  intro ctx φ; induction φ with
  | sharp q => exact congrArg Sigma1bFormula.sharp (hs q)
  | conj _ _ ih1 ih2 => exact congrArg₂ Sigma1bFormula.conj ih1 ih2
  | disj _ _ ih1 ih2 => exact congrArg₂ Sigma1bFormula.disj ih1 ih2
  | bEx _ _ ih =>
      simp only [Sigma1bFormula.rename, ht, hLift, ih]

private theorem maxAxDepth_t12CastR {semAx : Bool} {ctx : Nat} {Γ : List (Sigma1bFormula ctx)}
    {φ ψ : Sigma1bFormula ctx} (h : φ = ψ) (π : T12PlusWPHPProof semAx Γ [φ]) :
    (h ▸ π : T12PlusWPHPProof semAx Γ [ψ]).maxAxDepth = π.maxAxDepth := by
  subst h; rfl

private theorem maxAxDepth_t12CastL {semAx : Bool} {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}
    {φ ψ : Sigma1bFormula ctx} (h : φ = ψ) (π : T12PlusWPHPProof semAx (φ :: Γ) Δ) :
    (h ▸ π : T12PlusWPHPProof semAx (ψ :: Γ) Δ).maxAxDepth = π.maxAxDepth := by
  subst h; rfl

/-- Helper: inductive `T12PlusWPHPProof true` construction from an `OracleQueryTree 1` solving `R` via `P`. -/
private def oracleTree_to_t12PlusWPHP (P : PV1PPLSInstance 1) {ctxR : Nat} (R : PV1SearchProblem ctxR) :
    {ctx : Nat} → (T : OracleQueryTree 1 ctx) → (ren : Fin ctxR → Fin ctx) →
    (guard : PV1SharpFormula ctx) →
    (∀ (ρ : Fin ctx → Nat) (y : Nat),
      evalSharp ρ guard = true → T.RelEval P.toSearchProblem ρ y → R.IsSolution (fun i => ρ (ren i)) y) →
    T12PlusWPHPProof true [.sharp guard] [R.toSigma1b.rename ren]
  | _, .leaf out, ren, guard, hsound =>
      have hle : ∀ ρ, evalSharp ρ (.impl guard (.le out (R.witBound.rename ren))) = true := fun ρ => by
        simp only [evalSharp, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, evalTermPure_rename]
        cases hg : evalSharp ρ guard with
        | false => exact Or.inl rfl | true => exact Or.inr (hsound ρ _ hg (.leaf out ρ)).1
      have hver : ∀ ρ, evalSharp ρ
          (.impl guard ((R.verForm.rename (liftRen ren)).subst (substOne out))) = true := fun ρ => by
        simp only [evalSharp, Bool.or_eq_true, Bool.not_eq_true']
        cases hg : evalSharp ρ guard with
        | false => exact Or.inl rfl
        | true =>
            right; rw [KPTStudentTeacherAndT12PLS.evalSharp_substOne, evalSharp_rename]
            have henv : (fun i => consEnv (evalTermPure ρ out) ρ (liftRen ren i)) =
                consEnv (evalTermPure ρ out) (fun j => ρ (ren j)) := by
              funext i; cases i using Fin.cases <;> rfl
            rw [henv]; simp only [PV1SearchProblem.verForm, evalSharp, evalTermPure, evalTerm, evalTerm_oneTerm]
            exact decide_eq_true (hsound ρ _ hg (.leaf out ρ)).2
      let dLe : T12PlusWPHPProof true [.sharp guard] [.sharp (.le out (R.witBound.rename ren))] :=
        .cut (.sharp (.impl guard (.le out (R.witBound.rename ren))))
          (.liftPV1 (.trueSharpAx rfl hle)) (.sharpImplL t12Ax (.exchangeL (Γ₁ := []) (.weakenL t12Ax)))
      let dVer : T12PlusWPHPProof true [.sharp guard]
          [(Sigma1bFormula.sharp (R.verForm.rename (liftRen ren))).subst (substOne out)] :=
        .cut (.sharp (.impl guard ((R.verForm.rename (liftRen ren)).subst (substOne out))))
          (.liftPV1 (.trueSharpAx rfl hver)) (.sharpImplL t12Ax (.exchangeL (Γ₁ := []) (.weakenL t12Ax)))
      .bExR out dLe dVer
  | _, .branch c t e, ren, guard, hsound =>
      let dt := oracleTree_to_t12PlusWPHP P R t ren (.conj c guard) fun ρ y hg ht => by
        simp only [evalSharp, Bool.and_eq_true] at hg; exact hsound ρ y hg.2 (.branchTrue hg.1 ht)
      let de := oracleTree_to_t12PlusWPHP P R e ren (.conj (.neg c) guard) fun ρ y hg he => by
        simp only [evalSharp, Bool.and_eq_true, Bool.not_eq_true'] at hg; exact hsound ρ y hg.2 (.branchFalse hg.1 he)
      let dt'' := T12PlusWPHPProof.cut (.sharp (.conj c guard))
        (.sharpConjR t12Ax (.exchangeL (Γ₁ := []) t12Ax))
        (.exchangeL (Γ₁ := []) (.weakenL (.exchangeL (Γ₁ := []) (.weakenL dt))))
      let de'' := T12PlusWPHPProof.cut (.sharp (.conj (.neg c) guard))
        (.sharpConjR t12Ax (.exchangeL (Γ₁ := []) t12Ax))
        (.exchangeL (Γ₁ := []) (.weakenL (.exchangeL (Γ₁ := []) (.weakenL de))))
      .cut (.sharp (.disj c (.neg c)))
        (t12PlusWPHP_em [.sharp guard] [R.toSigma1b.rename ren] c) (.sharpDisjL dt'' de'')
  | ctx, .ask q cont, ren, guard, hsound =>
      let Pq : PV1PPLSInstance ctx := pplsSubst q P
      let guard' : PV1SharpFormula (ctx + 1) :=
        .conj (.le (.var 0) (Pq.witBound.rename Fin.succ))
          (.conj (Pq.toSearchProblem.verForm) (guard.rename Fin.succ))
      let ren' : Fin ctxR → Fin (ctx + 1) := fun i => (ren i).succ
      let dCont := oracleTree_to_t12PlusWPHP P R cont ren' guard' fun ρ' y hg' hcont => by
        let a := ρ' 0; let ρ : Fin ctx → Nat := fun i => ρ' i.succ
        have hρ' : ρ' = consEnv a ρ := by funext i; cases i using Fin.cases <;> rfl
        rw [hρ'] at hg' hcont ⊢
        simp only [guard', evalSharp, Bool.and_eq_true, decide_eq_true_eq,
          evalTermPure_var, evalTermPure_weaken, evalSharp_weaken, consEnv_zero] at hg'
        have haPq : Pq.toSearchProblem.IsSolution ρ a := by
          refine ⟨hg'.1, ?_⟩
          have hv := hg'.2.1
          simp only [PV1SearchProblem.verForm, evalSharp, evalTermPure, evalTerm, evalTerm_oneTerm] at hv
          exact of_decide_eq_true hv
        have haP := (pplsSubst_isSolution_iff q P ρ a).mp haPq
        exact hsound ρ y hg'.2.2 (.ask haP hcont)
      have hRenEq : R.toSigma1b.rename ren' = (R.toSigma1b.rename ren).rename Fin.succ :=
        (sigma1bRenComp ren Fin.succ R.toSigma1b).symm
      let dGuard : T12PlusWPHPProof true
          [.sharp (.le (.var 0) (Pq.witBound.rename Fin.succ)),
           .sharp Pq.toSearchProblem.verForm, .sharp (guard.rename Fin.succ)]
          [.sharp guard', (R.toSigma1b.rename ren).rename Fin.succ] :=
        .sharpConjR t12Ax
          (.sharpConjR (.exchangeL (Γ₁ := []) t12Ax)
            (.exchangeL (Γ₁ := []) (.weakenL (.exchangeL (Γ₁ := []) t12Ax))))
      let dBody : T12PlusWPHPProof true
          [.sharp (.le (.var 0) (Pq.witBound.rename Fin.succ)),
           .sharp Pq.toSearchProblem.verForm, .sharp (guard.rename Fin.succ)]
          [(R.toSigma1b.rename ren).rename Fin.succ] :=
        .cut (.sharp guard') dGuard
          (.exchangeL (Γ₁ := []) (.weakenL
            (.exchangeL (Γ₁ := []) (.weakenL
              (.exchangeL (Γ₁ := []) (.weakenL (hRenEq ▸ dCont)))))))
      have hTot : Pq.toSearchProblem.toSigma1b = .bEx Pq.witBound (.sharp Pq.toSearchProblem.verForm) := rfl
      .cut Pq.toSearchProblem.toSigma1b
        (.weakenL (.exchangeR (Δ₁ := [])
          (.weakenR (ppls_provable_in_t12PlusWPHP Pq))))
        (hTot.symm ▸ .bExL dBody)

private theorem maxAxDepth_oracleTree_to_t12PlusWPHP (P : PV1PPLSInstance 1) {ctxR : Nat}
    (R : PV1SearchProblem ctxR) :
    ∀ {ctx : Nat} (T : OracleQueryTree 1 ctx) (ren : Fin ctxR → Fin ctx)
      (guard : PV1SharpFormula ctx)
      (hsound : ∀ (ρ : Fin ctx → Nat) (y : Nat),
        evalSharp ρ guard = true → T.RelEval P.toSearchProblem ρ y → R.IsSolution (fun i => ρ (ren i)) y),
      (oracleTree_to_t12PlusWPHP P R T ren guard hsound).maxAxDepth ≤ 2 * T.maxQueries
  | _, .leaf out, _, _, _ => by
      simp only [oracleTree_to_t12PlusWPHP, T12PlusWPHPProof.maxAxDepth, OracleQueryTree.maxQueries]
      exact Nat.le_refl 0
  | _, .branch c t e, ren, guard, hsound => by
      have ht := maxAxDepth_oracleTree_to_t12PlusWPHP P R t ren (.conj c guard) fun ρ y hg ht => by
        simp only [evalSharp, Bool.and_eq_true] at hg; exact hsound ρ y hg.2 (.branchTrue hg.1 ht)
      have he := maxAxDepth_oracleTree_to_t12PlusWPHP P R e ren (.conj (.neg c) guard) fun ρ y hg he => by
        simp only [evalSharp, Bool.and_eq_true, Bool.not_eq_true'] at hg; exact hsound ρ y hg.2 (.branchFalse hg.1 he)
      simp only [oracleTree_to_t12PlusWPHP, T12PlusWPHPProof.maxAxDepth,
        t12Ax, maxAxDepth_t12PlusWPHP_em,
        OracleQueryTree.maxQueries, Nat.max_self, Nat.zero_add]
      exact Nat.max_le.mpr ⟨ht.trans (Nat.mul_le_mul_left 2 (Nat.le_max_left _ _)),
        he.trans (Nat.mul_le_mul_left 2 (Nat.le_max_right _ _))⟩
  | ctx, .ask q cont, ren, guard, hsound => by
      let Pq : PV1PPLSInstance ctx := pplsSubst q P
      let guard' : PV1SharpFormula (ctx + 1) :=
        .conj (.le (.var 0) (Pq.witBound.rename Fin.succ))
          (.conj Pq.toSearchProblem.verForm (guard.rename Fin.succ))
      have hc := maxAxDepth_oracleTree_to_t12PlusWPHP P R cont (fun i => (ren i).succ) guard'
        fun ρ' y hg' hcont => by
          let a := ρ' 0; let ρ : Fin ctx → Nat := fun i => ρ' i.succ
          have hρ' : ρ' = consEnv a ρ := by funext i; cases i using Fin.cases <;> rfl
          rw [hρ'] at hg' hcont ⊢
          simp only [guard', evalSharp, Bool.and_eq_true, decide_eq_true_eq,
            evalTermPure_var, evalTermPure_weaken, evalSharp_weaken, consEnv_zero] at hg'
          have haPq : Pq.toSearchProblem.IsSolution ρ a := by
            refine ⟨hg'.1, ?_⟩
            have hv := hg'.2.1
            simp only [PV1SearchProblem.verForm, evalSharp, evalTermPure, evalTerm, evalTerm_oneTerm] at hv
            exact of_decide_eq_true hv
          exact hsound ρ y hg'.2.2 (.ask ((pplsSubst_isSolution_iff q P ρ a).mp haPq) hcont)
      dsimp only [guard', Pq] at hc
      simp only [oracleTree_to_t12PlusWPHP, T12PlusWPHPProof.maxAxDepth, OracleQueryTree.maxQueries,
        t12Ax, maxAxDepth_ppls_provable_in_t12PlusWPHP,
        maxAxDepth_t12CastL, maxAxDepth_t12CastR, Nat.max_self, Nat.zero_add]
      omega

/-- **Converse `PPLS ⇒ T¹₂ + WPHP(PV₁)` (`boundedTuring_to_t12PlusWPHP`):**
Every `BoundedTuringReduces R P.toSearchProblem` constructs a concrete `T12PlusWPHPProof true [] [R.toSigma1b]`
with `maxAxDepth ≤ 2 * r.tree.maxQueries`. -/
theorem boundedTuring_to_t12PlusWPHP {ctx : Nat} {R : PV1SearchProblem ctx} {P : PV1PPLSInstance 1}
    (r : BoundedTuringReduces R P.toSearchProblem) :
    ∃ π : T12PlusWPHPProof true [] [R.toSigma1b], π.maxAxDepth ≤ 2 * r.tree.maxQueries := by
  let d0 := oracleTree_to_t12PlusWPHP P R r.tree id .top fun ρ y _ hrel => r.sound ρ y hrel
  have hid : R.toSigma1b.rename id = R.toSigma1b := sigma1bRenId R.toSigma1b
  refine ⟨.cut (.sharp .top) (.liftPV1 .topR) (hid ▸ d0), ?_⟩
  have hd := maxAxDepth_oracleTree_to_t12PlusWPHP P R r.tree id .top fun ρ y _ hrel => r.sound ρ y hrel
  simpa only [T12PlusWPHPProof.maxAxDepth, PV1PlusAxProof.maxAxDepth,
    maxAxDepth_t12CastR, Nat.zero_add] using hd

private theorem evalTermPure_packVecApp {ctx : Nat} :
    ∀ {k : Nat} (fs : Fin k → PV1Func false ctx) (ρ : Fin ctx → Nat),
      evalTermPure ρ (packTermVec (fun i => .app (fs i) PV1Term.var)) =
        evalTermPure (fun i => evalPV1Pure (fs i) ρ) (packTermVec PV1Term.var)
  | 0, _, _ => rfl
  | m + 1, fs, ρ => by
      simp only [packTermVec, evalTermPure_pairTerm]; congr 1
      have hmap : ∀ {p a b : Nat} (ts₁ : Fin p → PV1Term false a) (ts₂ : Fin p → PV1Term false b)
          (e₁ : Fin a → Nat) (e₂ : Fin b → Nat),
          (∀ i, evalTermPure e₁ (ts₁ i) = evalTermPure e₂ (ts₂ i)) →
          evalTermPure e₁ (packTermVec ts₁) = evalTermPure e₂ (packTermVec ts₂) := by
        intro p; induction p with
        | zero => intro _ _ _ _ _ _ _; rfl
        | succ q ihp =>
            intro _ _ ts₁ ts₂ e₁ e₂ he
            simp only [packTermVec, evalTermPure_pairTerm, he 0]
            congr 1; exact ihp (fun i => ts₁ i.succ) (fun i => ts₂ i.succ) e₁ e₂ (fun i => he i.succ)
      rw [evalTermPure_packVecApp (fun i => fs i.succ) ρ]
      exact hmap _ _ _ _ fun i => by simp only [evalTermPure_var]

/-- **Single-Use Converse `≤_m PPLS ⇒ T¹₂ + WPHP(PV₁)` (`manyOne_to_t12PlusWPHP`):** -/
theorem manyOne_to_t12PlusWPHP {ctx ctxQ : Nat} {R : PV1SearchProblem ctx} {P : PV1PPLSInstance ctxQ}
    (r : ManyOneReduces R P.toSearchProblem) :
    ∃ π : T12PlusWPHPProof true [] [R.toSigma1b], π.maxAxDepth ≤ 2 := by
  let P1 : PV1PPLSInstance 1 := packPPLSArity1 P
  let r1 : ManyOneReduces R P1.toSearchProblem :=
    { instMap := fun _ => (packTermVec (fun i => .app (r.instMap i) PV1Term.var)).toFunc
      witMap := r.witMap
      sound := fun ρ a ha => by
        have hpack : (fun _ : Fin 1 =>
            evalPV1Pure (packTermVec (fun i => .app (r.instMap i) PV1Term.var)).toFunc ρ) =
            (fun _ => evalTermPure (fun i => evalPV1Pure (r.instMap i) ρ) (packTermVec PV1Term.var)) := by
          funext _; rw [evalPV1Pure_toFunc]; exact evalTermPure_packVecApp r.instMap ρ
        rw [hpack] at ha
        exact r.sound ρ a ((packPPLSArity1_isSolution_iff P _ a).mp ha) }
  exact boundedTuring_to_t12PlusWPHP r1.toBoundedTuring

/-- **Jeřábek (2009) Bidirectional Equivalence `T¹₂ + WPHP(PV₁) ↔ PPLS` (`t12_plus_wphp_iff_ppls`):**
A `PV₁` search problem `R` is provably total in `T12PlusWPHPProof true` (`T¹₂ + WPHP(PV₁)`) **iff**
there exists `P : PV1PPLSInstance 1` with `BoundedTuringReduces R P.toSearchProblem` (compiling to
`TuringReduces`), unifying both directions together with single-use `ManyOneReduces` closure. -/
theorem t12_plus_wphp_iff_ppls {ctx : Nat} (R : PV1SearchProblem ctx) :
    (Nonempty (T12PlusWPHPProof true [] [R.toSigma1b]) ↔
      ∃ P : PV1PPLSInstance 1, Nonempty (BoundedTuringReduces R P.toSearchProblem)) ∧
    ((∃ P : PV1PPLSInstance 1, Nonempty (ManyOneReduces R P.toSearchProblem)) →
      ∃ π : T12PlusWPHPProof true [] [R.toSigma1b], π.maxAxDepth ≤ 2) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨π⟩; obtain ⟨P, r, _, _⟩ := t12PlusWPHP_witnessing R π; exact ⟨P, ⟨r⟩⟩
  · rintro ⟨P, ⟨r⟩⟩; obtain ⟨π, _⟩ := boundedTuring_to_t12PlusWPHP r; exact ⟨π⟩
  · rintro ⟨P, ⟨r⟩⟩; exact manyOne_to_t12PlusWPHP r

/-- **`T¹₂ + WPHP(PV₁)` Proves `sWPHP` (`swphp_provable_in_t12PlusWPHP`):** -/
theorem swphp_provable_in_t12PlusWPHP {ctx : Nat} (I : PV1SWPHPInstance ctx) :
    ∃ π : T12PlusWPHPProof true [] [I.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 2 :=
  manyOne_to_t12PlusWPHP (swphp_reduces_to_ppls I)

/-- **`T¹₂ + WPHP(PV₁)` Proves `LossyCode` (`lossyCode_provable_in_t12PlusWPHP`):** -/
theorem lossyCode_provable_in_t12PlusWPHP {ctx : Nat} (I : PV1LossyCodeInstance ctx) :
    ∃ π : T12PlusWPHPProof true [] [I.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 2 :=
  manyOne_to_t12PlusWPHP (lossyCode_reduces_to_ppls I)

/-- **`T¹₂ + WPHP(PV₁)` Proves `rWPHP` (`rwphp_provable_in_t12PlusWPHP`):** -/
theorem rwphp_provable_in_t12PlusWPHP {ctx : Nat} (I : PV1RWPHPInstance ctx) :
    ∃ π : T12PlusWPHPProof true [] [I.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 2 :=
  manyOne_to_t12PlusWPHP (rwphp_reduces_to_ppls I)

/-- **`T¹₂ + WPHP(PV₁)` Proves `CLS / EOPL` (`cls_provable_in_t12PlusWPHP`):** -/
theorem cls_provable_in_t12PlusWPHP {ctx : Nat} (I : PV1CLSInstance ctx) :
    ∃ π : T12PlusWPHPProof true [] [I.toSearchProblem.toSigma1b], π.maxAxDepth ≤ 2 :=
  manyOne_to_t12PlusWPHP (eopl_reduces_to_ppls I)

/-! ## Section 4: Relativized Separations & Choice-Free `dWPHP` Deterministic Lower Bound -/

/-- **Relativized Separation Suite (`rel_apc1_strict_above_apx1`):**
Combines `APX₁(α) ⊆ APC₁(α)` and `APX₁(α) ⊬ rWPHP(α)` with `APC₁(α) ⊢ rWPHP(α)`
(`PV1BoundedArithmetic`) together with `S¹₂(α) ⊊ S¹₂(α) + WPHP` and `S¹₂(α) ⊊ T¹₂(α)`. -/
theorem rel_apc1_strict_above_apx1 :
    (∀ {ctx : Nat} {Γ Δ : List (PV1ProbFormula ctx)} {target : PV1QFFormula true (ctx + 1)},
      PV1APX1Proof Γ Δ target →
      PV1APC1Proof (Γ.map compileProbToAPC1) (Δ.map compileProbToAPC1) target) ∧
    PV1APC1Proof [] [] pv1RwphpBody ∧
    (¬ PV1APX1Proof [] [] pv1RwphpBody) ∧
    ((∀ {ctx Γ Δ}, Nonempty (S12AlphaProof ctx Γ Δ) → Nonempty (RelS12PlusAxProof .wphp ctx Γ Δ)) ∧
      Nonempty (RelS12PlusAxProof .wphp 1 [] [wphpForm]) ∧ ¬ Nonempty (S12AlphaProof 1 [] [wphpForm])) ∧
    ((∀ {ctx Γ Δ}, Nonempty (S12AlphaProof ctx Γ Δ) → Nonempty (T12AlphaProof ctx Γ Δ)) ∧
      Nonempty (T12AlphaProof 1 [] [relIterForm]) ∧ ¬ Nonempty (S12AlphaProof 1 [] [relIterForm])) :=
  ⟨fun π => pv1_apx1_subseteq_apc1 π,
   pv1_apc1_proves_rwphp,
   pv1_apx1_unprovable_rwphp,
   s12Alpha_strictly_below_wphp,
   s12Alpha_strictly_below_t12Alpha⟩

/-- Bounded-depth adaptive deterministic query tree querying `f : Nat → Nat` (`depth = d : Nat`). -/
inductive DetQueryTree : Nat → Type
  | leaf (out : Nat) : DetQueryTree 0
  | node {d : Nat} (q : Nat) (cont : Nat → DetQueryTree d) : DetQueryTree (d + 1)

/-- Evaluate an adaptive deterministic query tree against oracle `f : Nat → Nat`. -/
def DetQueryTree.eval : {d : Nat} → DetQueryTree d → (Nat → Nat) → Nat
  | _, .leaf out, _ => out
  | _, .node q cont, f => (cont (f q)).eval f

/-- Recorded list of queries made by `T` on oracle `f`. -/
def DetQueryTree.queries : {d : Nat} → DetQueryTree d → (Nat → Nat) → List Nat
  | _, .leaf _, _ => []
  | _, .node q cont, f => q :: (cont (f q)).queries f

/-- Query trace length equals tree depth `d`. -/
theorem DetQueryTree.length_queries_eq :
    ∀ {d : Nat} (T : DetQueryTree d) (f : Nat → Nat), (T.queries f).length = d
  | _, .leaf _, _ => rfl
  | _, .node _ cont, f => by
      simp only [DetQueryTree.queries, List.length_cons, DetQueryTree.length_queries_eq (cont (f _)) f]

/-- Adaptive query trees agreeing with `f` on `T.queries f` produce identical output. -/
theorem DetQueryTree.eval_eq_of_eq_on_queries :
    ∀ {d : Nat} (T : DetQueryTree d) (f g : Nat → Nat),
      (∀ q ∈ T.queries f, g q = f q) → T.eval g = T.eval f
  | _, .leaf _, _, _, _ => rfl
  | _, .node q cont, f, g, hq => by
      dsimp only [DetQueryTree.eval]
      rw [hq q List.mem_cons_self]
      exact eval_eq_of_eq_on_queries (cont (f q)) f g fun x hx => hq x (List.mem_cons_of_mem _ hx)

/-- Choice-free constructive finder for an unqueried `x₀ < a` outside `L` when `L.length < a`. -/
private theorem exists_unqueried_lt (L : List Nat) (a : Nat) (h : L.length < a) :
    ∃ x : Nat, x < a ∧ x ∉ L := by
  let filt := (List.range a).filter (fun x => !(decide (x ∈ L)))
  have hne : filt ≠ [] := by
    intro hemp
    have hsub : (List.range a).toFinset ⊆ L.toFinset := fun x hx => by
      rw [List.mem_toFinset] at hx ⊢
      by_contra hnL
      have hm : x ∈ filt := List.mem_filter.mpr ⟨hx, by simp [hnL]⟩
      rw [hemp] at hm; exact List.not_mem_nil hm
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range] at hle
    have hle2 := List.toFinset_card_le L
    omega
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil filt hne
  obtain ⟨hxR, hxN⟩ := List.mem_filter.mp hx
  simp only [List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hxR hxN
  exact ⟨x, hxR, hxN⟩

/-- **Choice-Free Deterministic `dWPHP` Query Lower Bound
(`dwphp_deterministic_query_lower_bound`, `[propext, Quot.sound]`):**
Any adaptive deterministic oracle query tree `T : DetQueryTree d` of depth `d < a` fails to
uniformly solve `dWPHP` over `[0, a) → [0, b)` (`0 < b`): against the constant-zero function
`f₀ := fun _ => 0` (`y₀ := T.eval f₀`), either `b ≤ y₀` or patching `fAdv x₀ := y₀` at one
unqueried point `x₀ < a` yields `T.eval fAdv = y₀` yet `¬ DWPHPWitness fAdv a b (T.eval fAdv)`. -/
theorem dwphp_deterministic_query_lower_bound (d a b : Nat) (hd : d < a) (_hb : 0 < b)
    (T : DetQueryTree d) :
    let f₀ : Nat → Nat := fun _ => 0
    let y₀ := T.eval f₀
    b ≤ y₀ ∨ ∃ (x₀ : Nat) (fAdv : Nat → Nat),
      x₀ < a ∧ fAdv x₀ = y₀ ∧ T.eval fAdv = y₀ ∧ ¬ DWPHPWitness fAdv a b (T.eval fAdv) := by
  intro f₀ y₀
  by_cases hbd : b ≤ y₀
  · exact Or.inl hbd
  · right
    have hlt : (T.queries f₀).length < a := by rw [T.length_queries_eq f₀]; exact hd
    obtain ⟨x₀, hx₀Lt, hx₀Not⟩ := exists_unqueried_lt (T.queries f₀) a hlt
    let fAdv : Nat → Nat := fun x => if x = x₀ then y₀ else 0
    have heq : T.eval fAdv = y₀ := T.eval_eq_of_eq_on_queries f₀ fAdv fun q hq => by
      have hne : q ≠ x₀ := fun h => hx₀Not (h ▸ hq)
      simp only [fAdv, f₀, ite_eq_right_iff]; exact fun h => absurd h hne
    refine ⟨x₀, fAdv, hx₀Lt, by simp [fAdv], heq, ?_⟩
    rintro ⟨_, hAvoid⟩
    exact hAvoid x₀ hx₀Lt (by simp [fAdv, heq])

/-- **Master Module Synthesis (`apc1_witnessing_and_ppls_synthesis`):**
Unifies `APC₁` `rWPHP` & half-dense `dWPHP`, `APC₁` `dWPHP` oracle-tree witnessing
(`apc1_sigma1b_witnessed_by_dwphp`) + `DWPHPWithSections` dichotomy, bidirectional
`T¹₂ + WPHP(PV₁) ↔ PPLS` (`t12_plus_wphp_iff_ppls`) + `{sWPHP, LossyCode, rWPHP, CLS}`
provability, `APX₁(α) ⊊ APC₁(α)` + `S¹₂(α) ⊊ S¹₂(α) + WPHP`, and choice-free deterministic
`dWPHP` query lower bounds (`dwphp_deterministic_query_lower_bound`). -/
theorem apc1_witnessing_and_ppls_synthesis :
    ((∀ {ctx : Nat} (I : PV1DWPHPInstance ctx) (ρ : Fin ctx → Nat) (t : Nat),
        let a := evalTermPure ρ I.domBound + 1
        let b := evalTermPure ρ I.codBound + 1
        let f := fun x => evalTermPure (consEnv x ρ) I.fn
        2 ^ t * (Finset.univ.filter (fun rs : Fin t → Fin b =>
          ∀ i : Fin t, isHitBool a b f (rs i) = true)).card ≤
          Fintype.card (Fin t → Fin b)) ∧
     (∀ {ctx : Nat} (R : PV1SearchProblem ctx) (π : APC1WitnessProof [] [R.toSigma1b] []),
        ∃ T : DWPHPQueryTree ctx, T.maxQueries ≤ π.dwphpDepth ∧
          ∀ (ρ : Fin ctx → Nat) (y : Nat), T.RelEval ρ y → R.IsSolution ρ y) ∧
     (∀ {ctx : Nat} (R : PV1SearchProblem ctx),
        (Nonempty (T12PlusWPHPProof true [] [R.toSigma1b]) ↔
          ∃ P : PV1PPLSInstance 1, Nonempty (BoundedTuringReduces R P.toSearchProblem))) ∧
     (∀ (d a b : Nat), d < a → 0 < b → ∀ (T : DetQueryTree d),
        let y₀ := T.eval (fun _ => 0)
        b ≤ y₀ ∨ ∃ (x₀ : Nat) (fAdv : Nat → Nat),
          x₀ < a ∧ fAdv x₀ = y₀ ∧ T.eval fAdv = y₀ ∧ ¬ DWPHPWitness fAdv a b (T.eval fAdv))) := by
  refine ⟨fun I ρ t => ?_, ?_,
    fun R => (t12_plus_wphp_iff_ppls R).1,
    fun d a b hd hb T => dwphp_deterministic_query_lower_bound d a b hd hb T⟩
  · have h := dwphpInstance_avoided_half_dense I ρ
    exact dwphp_amplified_bad_tuples_bound _ _ t h.1 h.2.1 _
  · intro ctx R π
    exact apc1_sigma1b_witnessed_by_dwphp R π

end PNP.APC1WitnessingAndPPLS

