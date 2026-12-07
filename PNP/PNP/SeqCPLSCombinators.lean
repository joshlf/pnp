/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Sigma2bNormalForm

/-!
# Sequent-Level Colored PLS (`SeqCPLS`) Core Combinators

This module develops the core compositional `SeqCPLS Γ Δ` library powering the
Krajíček–Skelley–Thapen (*JSL* 72(2):649–672, 2007, Theorem 8) `T²₂` `∀Σ₁ᵇ`-witnessing theorem
in `PNP.T22WitnessingCPLS`:

1. **`Σ₀ᵇ` Witness & Counterexample Compilers:**
   - Pure `PV₁` sharp-index finder (`findSharpTrueFn`), witness compiler (`sigma0bWitFn`,
     `sigma0bTrimWitFn`), counterexample compiler (`sigma0bCexFn`), table lookup (`lookupIdxFn`),
     and indexed `Δ`-witness trimmer (`trimDeltaFn`).
2. **Direct Sequent `CPLS` (`SeqCPLS Γ Δ`) & Zero-Retagging Combinators:**
   - The `SeqCPLS Γ Δ` sequent-level unlevelled `CPLS` DAG structure parameterized by candidate
     antecedent witness tuples `u` with tag-free `allΓCexFn Γ` root color bounds.
   - Core combinators: `scplsHelper`, `scplsLeaf`, `scplsWeaken`, `scplsBranch`, `scplsRefuteHead`,
     `scplsNegL`, `lexPackNat_le_root`, `scplsCut`, and `scplsConjR` (all with zero color retagging).

## Credits & References

- `cslib-frontier` (`Computability/Complexity/Classes/TFNP/*`) for reference `TFNP` conventions.
- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, Journal of Symbolic Logic 72(2), 649–672 (2007).
- P. Pudlák, *On reducibility and symmetry of disjoint NP pairs*, TCS 295 (2003) / ECCC 2004.
- A. Skelley and N. Thapen, *The provably total search problems of bounded arithmetic*,
  Proc. LMS 103(1), 106–138 (2011).
- S. R. Buss and A. S. Johnson, *Propositional Proofs and Reductions between NP Search Problems*,
  Annals of Pure and Applied Logic 163(9), 1163–1182 (2012).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SeqCPLSCombinators

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure
  notBoolFn andBoolFn orBoolFn
  evalPV1Pure_iteFn evalPV1Pure_notBoolFn evalPV1Pure_andBoolFn evalPV1Pure_orBoolFn
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithHierarchyCore
open PNP.BoundedArithHierarchyWitnessing
open PNP.BoundedArithHierarchyConservativity
open PNP.KPTStudentTeacherAndT12PLS hiding succTerm predTerm bitLenTerm
  evalTerm_succTerm evalTerm_predTerm evalTerm_bitLenTerm
  pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat bitLen_le_self
open PNP.TFNPBoundedArithLattice hiding evalTermPure_succTerm evalTermPure_predTerm
open PNP.ColoredPLSAndT22Core
open PNP.Sigma2bNormalForm
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: `Σ₀ᵇ` Witness/Counterexample Compilers & `SeqCPLS` Core Combinators -/

/-- Pure `PV₁` evaluation of `t.toFunc` matches `evalTermPure`. -/
theorem evalPV1Pure_termToFunc_loc {ctx : Nat} (t : PV1Term false ctx)
    (ρ : Fin ctx → Nat) :
    evalPV1Pure t.toFunc ρ = evalTermPure ρ t :=
  evalPV1_termToFunc defaultOracleFamily ρ t

/-- Lower bound relating `p.eval (maxBitLen ρ)` to `bitLen (polyBoundFunc ctx p ρ)`. -/
theorem polyBound_le_bitLen_loc {ctx : Nat} (p : PolyBound) (ρ : Fin ctx → Nat) :
    p.eval (maxBitLen ρ) ≤ bitLen (evalPV1Pure (polyBoundFunc (b := false) ctx p) ρ) := by
  have hpow := two_pow_le_evalPV1_polyBoundFunc defaultOracleFamily (b := false) ctx p ρ
  have hlt := lt_two_pow_bitLen (evalPV1Pure (polyBoundFunc (b := false) ctx p) ρ)
  exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (Nat.lt_of_le_of_lt hpow hlt))

/-- Upper bound `v ≤ polyBoundFunc ctx p ρ` from `bitLen v ≤ p.eval (maxBitLen ρ)`. -/
theorem le_polyBoundFunc_loc {ctx : Nat} (p : PolyBound) (ρ : Fin ctx → Nat)
    {v : Nat} (hv : bitLen v ≤ p.eval (maxBitLen ρ)) :
    v ≤ evalPV1Pure (polyBoundFunc (b := false) ctx p) ρ :=
  le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily p hv

/-- Upper bound on `maxBitLen (consEnv v ρ)` from a polynomial bound on `bitLen v`. -/
theorem maxBitLen_cons_le_poly_loc {ctx : Nat} (ρ : Fin ctx → Nat) (v : Nat)
    (p : PolyBound) (hv : bitLen v ≤ p.eval (maxBitLen ρ)) :
    maxBitLen (consEnv v ρ) ≤ (p.max PolyBound.id).eval (maxBitLen ρ) := by
  rw [maxBitLen_consEnv]
  exact Nat.max_le.mpr ⟨Nat.le_trans hv (PolyBound.le_eval_max_left _ _ _),
    Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _) (PolyBound.le_eval_max_right _ _ _)⟩

/-- Every `Σ₀ᵇ` formula is `Σ₂ᵇ`. -/
theorem isSigma2b_of_isSigma0b {ctx : Nat} {φ : BussForm ctx} (h0 : IsSigma0b φ = true) :
    IsSigma2b φ = true := by
  have := isSigmaKb_mono (by omega : 0 ≤ 2) (by rwa [isSigmaKb_zero])
  rwa [isSigmaKb_two] at this

/-- Every `Σ₁ᵇ` formula is `Σ₂ᵇ`. -/
theorem isSigma2b_of_isSigma1b {ctx : Nat} {φ : BussForm ctx} (h1 : IsSigma1b φ = true) :
    IsSigma2b φ = true := by
  have := isSigmaKb_mono (by omega : 1 ≤ 2) (by rwa [isSigmaKb_one])
  rwa [isSigmaKb_two] at this

/-- Lift an antecedent witness remapping `uMap` across `1` environment slot (`(u, ρ)`). -/
def liftEnv1 {ctx : Nat} (uMap : PV1Func false (ctx + 1)) :
    Fin (ctx + 1) → PV1Func false (ctx + 1) :=
  Fin.cases uMap (fun i => .proj i.succ)

/-- Lift an antecedent witness remapping `uMap` across `2` environment slots (`(x, u, ρ)`). -/
def liftEnv2 {ctx : Nat} (uMap : PV1Func false (ctx + 1)) :
    Fin (ctx + 2) → PV1Func false (ctx + 2) :=
  Fin.cases (.proj 0) (Fin.cases (.comp uMap (fun i => .proj i.succ)) (fun i => .proj i.succ.succ))

/-- Lift an antecedent witness remapping `uMap` across `3` environment slots (`(y, x, u, ρ)`). -/
def liftEnv3 {ctx : Nat} (uMap : PV1Func false (ctx + 1)) :
    Fin (ctx + 3) → PV1Func false (ctx + 3) :=
  Fin.cases (.proj 0) (Fin.cases (.proj 1)
    (Fin.cases (.comp uMap (fun i => .proj i.succ.succ)) (fun i => .proj i.succ.succ.succ)))

/-- Evaluation of `liftEnv1`. -/
theorem eval_liftEnv1 {ctx : Nat} (uMap : PV1Func false (ctx + 1))
    (ρ : Fin ctx → Nat) (u : Nat) :
    (fun i => evalPV1Pure (liftEnv1 uMap i) (consEnv u ρ)) =
      consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ := by
  funext i; cases i using Fin.cases <;> rfl

/-- Evaluation of `liftEnv2`. -/
theorem eval_liftEnv2 {ctx : Nat} (uMap : PV1Func false (ctx + 1))
    (ρ : Fin ctx → Nat) (u x : Nat) :
    (fun i => evalPV1Pure (liftEnv2 uMap i) (consEnv x (consEnv u ρ))) =
      consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ q => cases q using Fin.cases <;> rfl

/-- Evaluation of `liftEnv3`. -/
theorem eval_liftEnv3 {ctx : Nat} (uMap : PV1Func false (ctx + 1))
    (ρ : Fin ctx → Nat) (u x y : Nat) :
    (fun i => evalPV1Pure (liftEnv3 uMap i) (consEnv y (consEnv x (consEnv u ρ)))) =
      consEnv y (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) := by
  funext i; cases i using Fin.cases with
  | zero => rfl
  | succ q => cases q using Fin.cases with
    | zero => rfl
    | succ r => cases r using Fin.cases <;> rfl

/-- Pure `PV₁` sharp-bound witness finder `findSharpTrueFn t φ`: searches `j = 0 .. |t(ρ)|` for
an index `j` where `evalSigma0b (consEnv j ρ) φ = true`. -/
def findSharpTrueFn {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
    PV1Func false ctx :=
  let base : PV1Func false ctx := .zero ctx
  let jCur : PV1Func false (ctx + 2) := bitLenFn (.proj 0)
  let condFn : PV1Func false (ctx + 2) :=
    .comp (sigma0bFunc φ) (Fin.cases jCur (fun i => .proj i.succ.succ))
  let step : PV1Func false (ctx + 2) := iteFn condFn jCur (.proj 1)
  .comp (.lrn base step step (bitLenFn (.proj 0)))
    (Fin.cases t.toFunc (fun i => .proj i))

/-- Specification of `findSharpTrueFn`: whenever some `j ≤ |t(ρ)|` satisfies `evalSigma0b (j :: ρ) φ = true`,
the returned index `j*` satisfies `j* ≤ |t(ρ)|` and `evalSigma0b (j* :: ρ) φ = true`. -/
theorem evalPV1Pure_findSharpTrueFn {ctx : Nat} (t : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (h0 : IsSigma0b φ = true) (ρ : Fin ctx → Nat) :
    evalPV1Pure (findSharpTrueFn t φ) ρ ≤ bitLen (evalTermPure ρ t) ∧
    ((∃ j ≤ bitLen (evalTermPure ρ t), evalSigma0b (consEnv j ρ) φ = true) →
      evalSigma0b (consEnv (evalPV1Pure (findSharpTrueFn t φ) ρ) ρ) φ = true) := by
  dsimp only [findSharpTrueFn]
  rw [evalPV1Pure_comp]
  have harg : (fun i => evalPV1Pure (Fin.cases t.toFunc (fun j => .proj j) i) ρ) =
      consEnv (evalTermPure ρ t) ρ := by
    funext i; cases i using Fin.cases with
    | zero => exact evalPV1Pure_termToFunc_loc t ρ
    | succ _ => rfl
  rw [harg, evalPV1Pure_lrn, tailEnv_consEnv, consEnv_zero]
  set T := evalTermPure ρ t
  suffices hgen : ∀ x : Nat,
      let r := evalLRN (evalPV1Pure (.zero ctx) ρ)
        (fun cur prev => evalPV1Pure
          (iteFn (.comp (sigma0bFunc φ) (Fin.cases (bitLenFn (.proj 0)) (fun i => .proj i.succ.succ)))
            (bitLenFn (.proj 0)) (.proj 1)) (consEnv cur (consEnv prev ρ)))
        (fun cur prev => evalPV1Pure
          (iteFn (.comp (sigma0bFunc φ) (Fin.cases (bitLenFn (.proj 0)) (fun i => .proj i.succ.succ)))
            (bitLenFn (.proj 0)) (.proj 1)) (consEnv cur (consEnv prev ρ)))
        (fun cur => evalPV1Pure (bitLenFn (.proj 0)) (consEnv cur ρ)) x
      r ≤ bitLen x ∧ ((∃ j ≤ bitLen x, evalSigma0b (consEnv j ρ) φ = true) →
        evalSigma0b (consEnv r ρ) φ = true) from hgen T
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
      dsimp only
      cases x with
      | zero =>
          rw [evalLRN, bitLen_zero, evalPV1Pure_zero]
          refine ⟨Nat.le_refl 0, ?_⟩
          rintro ⟨j, hj, hsat⟩
          have hj0 : j = 0 := by omega
          rwa [hj0] at hsat
      | succ m =>
          have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
          obtain ⟨hle_prev, hsat_prev⟩ := ih ((m + 1) / 2) (by omega)
          rw [evalLRN, ite_self]
          have h1 : ∀ a b, consEnv a (consEnv b ρ) 1 = b := fun _ _ => rfl
          simp only [evalPV1Pure_iteFn, evalPV1Pure_comp, evalPV1Pure_bitLenFn,
            evalPV1Pure_proj, consEnv_zero, h1]
          have hcond_env : ∀ p, (fun i => evalPV1Pure
              (Fin.cases (bitLenFn (.proj 0)) (fun j => .proj j.succ.succ) i)
              (consEnv (m + 1) (consEnv p ρ))) = consEnv (bitLen (m + 1)) ρ := by
            intro p; funext i; cases i using Fin.cases with
            | zero => simp only [Fin.cases_zero, evalPV1Pure_bitLenFn, evalPV1Pure_proj, consEnv_zero]
            | succ _ => rfl
          rw [hcond_env, evalPV1Pure_sigma0bFunc φ h0]
          cases hcur : evalSigma0b (consEnv (bitLen (m + 1)) ρ) φ with
          | true =>
              simp only [↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, Nat.min_self,
                Nat.le_refl, true_and]
              intro _; exact hcur
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
              have hmin : Nat.min (evalLRN (evalPV1Pure (.zero ctx) ρ)
                  (fun cur prev => evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
                    (Fin.cases (bitLenFn (.proj 0)) (fun i => .proj i.succ.succ)))
                    (bitLenFn (.proj 0)) (.proj 1)) (consEnv cur (consEnv prev ρ)))
                  (fun cur prev => evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
                    (Fin.cases (bitLenFn (.proj 0)) (fun i => .proj i.succ.succ)))
                    (bitLenFn (.proj 0)) (.proj 1)) (consEnv cur (consEnv prev ρ)))
                  (fun cur => evalPV1Pure (bitLenFn (.proj 0)) (consEnv cur ρ)) ((m + 1) / 2))
                  (bitLen (m + 1)) = evalLRN (evalPV1Pure (.zero ctx) ρ)
                  (fun cur prev => evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
                    (Fin.cases (bitLenFn (.proj 0)) (fun i => .proj i.succ.succ)))
                    (bitLenFn (.proj 0)) (.proj 1)) (consEnv cur (consEnv prev ρ)))
                  (fun cur prev => evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
                    (Fin.cases (bitLenFn (.proj 0)) (fun i => .proj i.succ.succ)))
                    (bitLenFn (.proj 0)) (.proj 1)) (consEnv cur (consEnv prev ρ)))
                  (fun cur => evalPV1Pure (bitLenFn (.proj 0)) (consEnv cur ρ)) ((m + 1) / 2) :=
                Nat.min_eq_left (by omega)
              have hmin' : (evalLRN (evalPV1Pure (.zero ctx) ρ)
                  (fun cur prev => if ¬(evalPV1Pure (sigma0bFunc φ) (fun i =>
                    evalPV1Pure (Fin.cases (bitLenFn (.proj 0)) (fun i => .proj i.succ.succ) i)
                      (consEnv cur (consEnv prev ρ))) = 0)
                    then bitLen cur else prev)
                  (fun cur prev => if ¬(evalPV1Pure (sigma0bFunc φ) (fun i =>
                    evalPV1Pure (Fin.cases (bitLenFn (.proj 0)) (fun i => .proj i.succ.succ) i)
                      (consEnv cur (consEnv prev ρ))) = 0)
                    then bitLen cur else prev)
                  (fun cur => bitLen cur) ((m + 1) / 2)).min (bitLen (m + 1)) =
                evalLRN (evalPV1Pure (.zero ctx) ρ)
                  (fun cur prev => evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
                    (Fin.cases (bitLenFn (.proj 0)) (fun i => .proj i.succ.succ)))
                    (bitLenFn (.proj 0)) (.proj 1)) (consEnv cur (consEnv prev ρ)))
                  (fun cur prev => evalPV1Pure (iteFn (.comp (sigma0bFunc φ)
                    (Fin.cases (bitLenFn (.proj 0)) (fun i => .proj i.succ.succ)))
                    (bitLenFn (.proj 0)) (.proj 1)) (consEnv cur (consEnv prev ρ)))
                  (fun cur => evalPV1Pure (bitLenFn (.proj 0)) (consEnv cur ρ)) ((m + 1) / 2) := by
                simpa only [evalPV1Pure_iteFn, evalPV1Pure_comp, evalPV1Pure_bitLenFn,
                  evalPV1Pure_proj, consEnv_zero, h1] using hmin
              rw [hmin']
              refine ⟨by omega, ?_⟩
              rintro ⟨j, hj, hjsat⟩
              have hjlt : j ≤ bitLen ((m + 1) / 2) := by
                rcases Nat.eq_or_lt_of_le hj with rfl | hlt
                · rw [hcur] at hjsat; cases hjsat
                · omega
              exact hsat_prev ⟨j, hjlt, hjsat⟩

/-- Pure `PV₁` `Σ₀ᵇ` witness compiler `sigma0bWitFn φ`: for any `φ ∈ Σ₀ᵇ`, produces a witness `w`
such that `evalSigma0b ρ φ = true → ∀ y, s2CexBool ρ w y φ = false`. -/
def sigma0bWitFn : ∀ {ctx : Nat}, BussForm ctx → PV1Func false ctx
  | ctx, .bot | ctx, .top | ctx, .eq _ _ | ctx, .le _ _ | ctx, .neg _
  | ctx, .allB _ _ | ctx, .exB _ _ => .zero ctx
  | _, .conj φ ψ => pairFn (sigma0bWitFn φ) (sigma0bWitFn ψ)
  | ctx, .disj φ ψ =>
      iteFn (sigma0bFunc φ)
        (pairFn (.zero ctx) (sigma0bWitFn φ))
        (pairFn (onePV1 ctx) (sigma0bWitFn ψ))
  | ctx, .impl φ ψ =>
      iteFn (sigma0bFunc φ)
        (pairFn (onePV1 ctx) (sigma0bWitFn ψ))
        (pairFn (.zero ctx) (.zero ctx))
  | _, .exSharp t φ =>
      let jFn := findSharpTrueFn t φ
      pairFn jFn (.comp (sigma0bWitFn φ) (Fin.cases jFn (fun i => .proj i)))
  | ctx, .allSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (s2WitPoly φ).comp envP
      let wm : PV1Func false ctx := polyBoundFunc (b := false) ctx inner
      let entryFn : PV1Func false (ctx + 1) :=
        .comp (trimS2Wit φ) (Fin.cases (sigma0bWitFn φ) (fun i => .proj i))
      buildSeqPV1Func t.toFunc wm entryFn

/-- Correctness of `sigma0bWitFn`: when `evalSigma0b ρ φ = true`, the witness produced by
`sigma0bWitFn φ` has ZERO `s2CexBool` counterexamples! -/
theorem sigma0bWitFn_spec : ∀ {ctx : Nat} (φ : BussForm ctx),
    IsSigma0b φ = true → ∀ (ρ : Fin ctx → Nat),
    evalSigma0b ρ φ = true →
    ∀ y, s2CexBool ρ (evalPV1Pure (sigma0bWitFn φ) ρ) y φ = false
  | _, .bot, _, _, h, _ => by cases h
  | _, .top, _, _, _, _ => rfl
  | _, .eq _ _, _, _, h, _ => by
      simp only [evalSigma0b, decide_eq_true_eq] at h
      change evalTermPure _ _ = evalTermPure _ _ at h
      simp [s2CexBool, h]
  | _, .le _ _, _, _, h, _ => by
      simp only [evalSigma0b, decide_eq_true_eq] at h
      change evalTermPure _ _ ≤ evalTermPure _ _ at h
      simp [s2CexBool, h]
  | _, .neg φ, h0, ρ, h, _ => by
      simp only [IsSigma0b] at h0
      simp only [evalSigma0b, Bool.not_eq_true'] at h
      simp [s2CexBool, h0, h]
  | _, .conj φ ψ, h0, ρ, h, y => by
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      simp only [evalSigma0b, Bool.and_eq_true] at h
      simp only [sigma0bWitFn, evalPV1Pure_pairFn, s2CexBool, fstNat_pairNat, sndNat_pairNat,
        sigma0bWitFn_spec φ h0.1 ρ h.1 y, sigma0bWitFn_spec ψ h0.2 ρ h.2 y, Bool.or_self]
  | _, .disj φ ψ, h0, ρ, h, y => by
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      simp only [evalSigma0b, Bool.or_eq_true] at h
      simp only [sigma0bWitFn, evalPV1Pure_iteFn, evalPV1Pure_sigma0bFunc φ h0.1,
        evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_onePV1]
      cases hφ : evalSigma0b ρ φ with
      | true =>
          simp only [↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, s2CexBool,
            fstNat_pairNat, sndNat_pairNat]
          exact sigma0bWitFn_spec φ h0.1 ρ hφ y
      | false =>
          have hψ : evalSigma0b ρ ψ = true := h.elim (fun hc => by rw [hc] at hφ; cases hφ) id
          simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, s2CexBool,
            fstNat_pairNat, sndNat_pairNat, Nat.one_ne_zero]
          exact sigma0bWitFn_spec ψ h0.2 ρ hψ y
  | _, .impl φ ψ, h0, ρ, h, y => by
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      simp only [evalSigma0b, Bool.or_eq_true, Bool.not_eq_true'] at h
      simp only [sigma0bWitFn, evalPV1Pure_iteFn, evalPV1Pure_sigma0bFunc φ h0.1,
        evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_onePV1]
      cases hφ : evalSigma0b ρ φ with
      | true =>
          have hψ : evalSigma0b ρ ψ = true := h.elim (fun hc => by rw [hc] at hφ; cases hφ) id
          simp only [↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, s2CexBool,
            fstNat_pairNat, sndNat_pairNat, Nat.one_ne_zero]
          exact sigma0bWitFn_spec ψ h0.2 ρ hψ y
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, s2CexBool,
            fstNat_pairNat, h0.1, hφ, Bool.and_false]
  | _, .exSharp t φ, h0, ρ, h, y => by
      simp only [IsSigma0b] at h0
      simp only [evalSigma0b, List.any_eq_true, List.mem_range] at h
      rcases h with ⟨j0, hj0, hsat0⟩
      obtain ⟨hj_le, hj_sat⟩ := evalPV1Pure_findSharpTrueFn t φ h0 ρ
      have hsat_j : evalSigma0b (consEnv (evalPV1Pure (findSharpTrueFn t φ) ρ) ρ) φ = true :=
        hj_sat ⟨j0, Nat.lt_succ_iff.mp hj0, hsat0⟩
      simp only [sigma0bWitFn, evalPV1Pure_pairFn, evalPV1Pure_comp, s2CexBool,
        fstNat_pairNat, sndNat_pairNat, hj_le, ↓reduceIte]
      have harg : (fun i => evalPV1Pure (Fin.cases (findSharpTrueFn t φ) (fun k => .proj k) i) ρ) =
          consEnv (evalPV1Pure (findSharpTrueFn t φ) ρ) ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [harg]
      exact sigma0bWitFn_spec φ h0 _ hsat_j y
  | ctx, .allSharp t φ, h0, ρ, h, y => by
      simp only [IsSigma0b] at h0
      simp only [evalSigma0b, List.all_eq_true, List.mem_range] at h
      dsimp only [sigma0bWitFn]
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (s2WitPoly φ).comp envP
      let wm : PV1Func false ctx := polyBoundFunc (b := false) ctx inner
      let entryFn : PV1Func false (ctx + 1) :=
        .comp (trimS2Wit φ) (Fin.cases (sigma0bWitFn φ) (fun i => .proj i))
      simp only [s2CexBool, Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range,
        not_exists, not_and]
      intro j hj hcj
      have hjLe : j ≤ bitLen (evalTermPure ρ t) := Nat.lt_succ_iff.mp hj
      have h2φ : IsSigma2b φ = true := isSigma2b_of_isSigma0b h0
      have hent : evalPV1Pure entryFn (consEnv j ρ) =
          evalPV1Pure (trimS2Wit φ) (consEnv (evalPV1Pure (sigma0bWitFn φ) (consEnv j ρ)) (consEnv j ρ)) := by
        simp only [entryFn, evalPV1Pure_comp]
        congr 1; funext k; cases k using Fin.cases <;> rfl
      have hfit : bitLen (evalPV1Pure entryFn (consEnv j ρ)) ≤ bitLen (evalPV1Pure wm ρ) := by
        rw [hent]
        have hb := (trimS2Wit_spec φ (consEnv j ρ)
          (evalPV1Pure (sigma0bWitFn φ) (consEnv j ρ)) h2φ).1
        have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc_loc] at ht
        have hmb := maxBitLen_cons_le_poly_loc ρ j (lenPoly t.toFunc)
          (Nat.le_trans (Nat.le_trans (bitLen_le_self j) hjLe) ht)
        exact Nat.le_trans hb (Nat.le_trans (Nat.le_trans (PolyBound.eval_mono _ hmb)
          (PolyBound.le_eval_comp _ _ _)) (polyBound_le_bitLen_loc inner ρ))
      rw [seqGetNat_buildSeqPV1Func t.toFunc wm entryFn ρ j
        (by rw [evalPV1Pure_termToFunc_loc]; exact hjLe) hfit, hent] at hcj
      have hno := sigma0bWitFn_spec φ h0 (consEnv j ρ) (h j hj) y
      have hbad := (trimS2Wit_spec φ (consEnv j ρ) _ h2φ).2 y hcj
      rw [hno] at hbad; cases hbad
  | _, .allB _ _, h0, _, _, _ => by cases h0
  | _, .exB _ _, h0, _, _, _ => by cases h0

/-- Trimmed pure `PV₁` `Σ₀ᵇ` witness compiler `sigma0bTrimWitFn φ`: guarantees BOTH
`bitLen ≤ (s2WitPoly φ).eval (maxBitLen ρ)` AND zero `s2CexBool` counterexamples when true. -/
def sigma0bTrimWitFn {ctx : Nat} (φ : BussForm ctx) : PV1Func false ctx :=
  .comp (trimS2Wit φ) (Fin.cases (sigma0bWitFn φ) (fun i => .proj i))

/-- Specification of `sigma0bTrimWitFn`. -/
theorem sigma0bTrimWitFn_spec {ctx : Nat} (φ : BussForm ctx) (h0 : IsSigma0b φ = true)
    (ρ : Fin ctx → Nat) :
    bitLen (evalPV1Pure (sigma0bTrimWitFn φ) ρ) ≤ (s2WitPoly φ).eval (maxBitLen ρ) ∧
    (evalSigma0b ρ φ = true → ∀ y, s2CexBool ρ (evalPV1Pure (sigma0bTrimWitFn φ) ρ) y φ = false) := by
  have h2 : IsSigma2b φ = true := isSigma2b_of_isSigma0b h0
  have harg : (fun i => evalPV1Pure (Fin.cases (sigma0bWitFn φ) (fun j => .proj j) i) ρ) =
      consEnv (evalPV1Pure (sigma0bWitFn φ) ρ) ρ := by
    funext i; cases i using Fin.cases <;> rfl
  simp only [sigma0bTrimWitFn, evalPV1Pure_comp, harg]
  obtain ⟨hb, hc⟩ := trimS2Wit_spec φ ρ (evalPV1Pure (sigma0bWitFn φ) ρ) h2
  refine ⟨hb, fun hsat y => ?_⟩
  cases hy : s2CexBool ρ (evalPV1Pure (trimS2Wit φ) (consEnv (evalPV1Pure (sigma0bWitFn φ) ρ) ρ)) y φ with
  | false => rfl
  | true =>
      have h1 := hc y hy
      rw [sigma0bWitFn_spec φ h0 ρ hsat y] at h1; cases h1

private theorem list_all_eq_false_exists {α : Type} (p : α → Bool) :
    ∀ l : List α, l.all p = false → ∃ x ∈ l, p x = false
  | [], h => by cases h
  | a :: l, h => by
      simp only [List.all_cons, Bool.and_eq_false_iff] at h
      rcases h with ha | hl
      · exact ⟨a, List.mem_cons_self, ha⟩
      · rcases list_all_eq_false_exists p l hl with ⟨x, hx, hpx⟩
        exact ⟨x, List.mem_cons_of_mem a hx, hpx⟩

/-- If `IsSigma0b φ = true` and `evalSigma0b ρ φ = false`, then `y = 0` refutes EVERY candidate
witness `w` in `s2CexBool`! -/
theorem evalSigma0b_false_implies_s2Cex_zero : ∀ {ctx : Nat} (φ : BussForm ctx),
    IsSigma0b φ = true → ∀ (ρ : Fin ctx → Nat) (w : Nat),
    evalSigma0b ρ φ = false → s2CexBool ρ w 0 φ = true
  | _, .bot, _, _, _, _ => rfl
  | _, .top, _, _, _, h => by cases h
  | _, .eq _ _, _, _, _, h => by
      simp only [evalSigma0b, decide_eq_false_iff_not] at h
      change ¬ (evalTermPure _ _ = evalTermPure _ _) at h
      simp [s2CexBool, h]
  | _, .le _ _, _, _, _, h => by
      simp only [evalSigma0b, decide_eq_false_iff_not] at h
      change ¬ (evalTermPure _ _ ≤ evalTermPure _ _) at h
      simp [s2CexBool, h]
  | _, .neg φ, h0, ρ, _, h => by
      simp only [IsSigma0b] at h0
      simp only [evalSigma0b, Bool.not_eq_false'] at h
      simp [s2CexBool, h0, h]
  | _, .conj φ ψ, h0, ρ, w, h => by
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      simp only [evalSigma0b, Bool.and_eq_false_iff] at h
      simp only [s2CexBool, Bool.or_eq_true]
      exact h.elim (fun h1 => Or.inl (evalSigma0b_false_implies_s2Cex_zero φ h0.1 ρ _ h1))
        (fun h2 => Or.inr (evalSigma0b_false_implies_s2Cex_zero ψ h0.2 ρ _ h2))
  | _, .disj φ ψ, h0, ρ, w, h => by
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      simp only [evalSigma0b, Bool.or_eq_false_iff] at h
      simp only [s2CexBool]
      by_cases hf : fstNat w = 0
      · simp only [hf, ↓reduceIte]; exact evalSigma0b_false_implies_s2Cex_zero φ h0.1 ρ _ h.1
      · simp only [hf, ↓reduceIte]; exact evalSigma0b_false_implies_s2Cex_zero ψ h0.2 ρ _ h.2
  | _, .impl φ ψ, h0, ρ, w, h => by
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      simp only [evalSigma0b, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
      simp only [s2CexBool]
      by_cases hf : fstNat w = 0
      · simp [hf, h0.1, h.1]
      · simp only [hf, ↓reduceIte]; exact evalSigma0b_false_implies_s2Cex_zero ψ h0.2 ρ _ h.2
  | _, .exSharp t φ, h0, ρ, w, h => by
      simp only [IsSigma0b] at h0
      simp only [evalSigma0b, Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range,
        not_exists, not_and] at h
      simp only [s2CexBool]
      by_cases hle : fstNat w ≤ bitLen (evalTermPure ρ t)
      · simp only [hle, ↓reduceIte]
        have hf : evalSigma0b (consEnv (fstNat w) ρ) φ = false := by
          cases hc : evalSigma0b (consEnv (fstNat w) ρ) φ with
          | false => rfl
          | true => exact False.elim (h (fstNat w) (Nat.lt_succ_of_le hle) hc)
        exact evalSigma0b_false_implies_s2Cex_zero φ h0 _ _ hf
      · simp [hle]
  | _, .allSharp t φ, h0, ρ, w, h => by
      simp only [IsSigma0b] at h0
      simp only [evalSigma0b] at h
      rcases list_all_eq_false_exists _ _ h with ⟨j, hj, hfj⟩
      simp only [List.mem_range] at hj
      simp only [s2CexBool, List.any_eq_true, List.mem_range]
      exact ⟨j, hj, evalSigma0b_false_implies_s2Cex_zero φ h0 (consEnv j ρ) (seqGetNat w j) hfj⟩
  | _, .allB _ _, h0, _, _, _ => by cases h0
  | _, .exB _ _, h0, _, _, _ => by cases h0

/-- Pure `PV₁` `Σ₀ᵇ` canonical counterexample compiler `sigma0bCexFn φ`: when `IsSigma0b φ = true`
and `evalSigma0b ρ φ = false`, returns `y` satisfying `pi1CexBool ρ y φ = true`. -/
def sigma0bCexFn : ∀ {ctx : Nat}, BussForm ctx → PV1Func false ctx
  | ctx, .bot | ctx, .top | ctx, .eq _ _ | ctx, .le _ _ | ctx, .neg _
  | ctx, .allB _ _ | ctx, .exB _ _ => .zero ctx
  | ctx, .conj φ ψ =>
      iteFn (sigma0bFunc φ)
        (pairFn (onePV1 ctx) (sigma0bCexFn ψ))
        (pairFn (.zero ctx) (sigma0bCexFn φ))
  | _, .disj φ ψ => pairFn (sigma0bCexFn φ) (sigma0bCexFn ψ)
  | _, .impl _ ψ => sigma0bCexFn ψ
  | _, .allSharp t φ =>
      let jFn := findSharpTrueFn t (.neg φ)
      pairFn jFn (.comp (sigma0bCexFn φ) (Fin.cases jFn (fun i => .proj i)))
  | ctx, .exSharp t φ =>
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (pi1CexPoly φ).comp envP
      let wm : PV1Func false ctx := polyBoundFunc (b := false) ctx inner
      let entryFn : PV1Func false (ctx + 1) := sigma0bCexFn φ
      .comp canonSeqFunc (vec2 t.toFunc (buildSeqPV1Func t.toFunc wm entryFn))

/-- Correctness of `sigma0bCexFn`: when `evalSigma0b ρ φ = false`, `sigma0bCexFn φ` produces a valid
canonical `Π₁ᵇ` counterexample accepted by `pi1CexBool`. -/
theorem sigma0bCexFn_spec : ∀ {ctx : Nat} (φ : BussForm ctx),
    IsSigma0b φ = true → ∀ (ρ : Fin ctx → Nat),
    evalSigma0b ρ φ = false → pi1CexBool ρ (evalPV1Pure (sigma0bCexFn φ) ρ) φ = true
  | _, .bot, _, _, _ => rfl
  | _, .top, _, _, h => by cases h
  | _, .eq _ _, _, _, h => by
      simp only [evalSigma0b, decide_eq_false_iff_not] at h
      change ¬ (evalTermPure _ _ = evalTermPure _ _) at h
      simp [sigma0bCexFn, pi1CexBool, evalPV1Pure_zero, h]
  | _, .le _ _, _, _, h => by
      simp only [evalSigma0b, decide_eq_false_iff_not] at h
      change ¬ (evalTermPure _ _ ≤ evalTermPure _ _) at h
      simp [sigma0bCexFn, pi1CexBool, evalPV1Pure_zero, h]
  | _, .neg φ, h0, ρ, h => by
      simp only [IsSigma0b] at h0
      simp only [evalSigma0b, Bool.not_eq_false'] at h
      simp [sigma0bCexFn, pi1CexBool, evalPV1Pure_zero, h0, h]
  | _, .conj φ ψ, h0, ρ, h => by
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      simp only [evalSigma0b, Bool.and_eq_false_iff] at h
      simp only [sigma0bCexFn, evalPV1Pure_iteFn, evalPV1Pure_sigma0bFunc φ h0.1,
        evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_onePV1]
      cases hφ : evalSigma0b ρ φ with
      | true =>
          have hψ : evalSigma0b ρ ψ = false := h.elim (fun hc => by rw [hc] at hφ; cases hφ) id
          simp only [↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, pi1CexBool,
            fstNat_pairNat, sndNat_pairNat, decide_true, Bool.true_and]
          exact sigma0bCexFn_spec ψ h0.2 ρ hψ
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, pi1CexBool,
            fstNat_pairNat, sndNat_pairNat, decide_true, Bool.true_and]
          exact sigma0bCexFn_spec φ h0.1 ρ hφ
  | _, .disj φ ψ, h0, ρ, h => by
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      simp only [evalSigma0b, Bool.or_eq_false_iff] at h
      simp only [sigma0bCexFn, evalPV1Pure_pairFn, pi1CexBool, fstNat_pairNat, sndNat_pairNat,
        decide_true, Bool.true_and, Bool.and_eq_true]
      exact ⟨sigma0bCexFn_spec φ h0.1 ρ h.1, sigma0bCexFn_spec ψ h0.2 ρ h.2⟩
  | _, .impl φ ψ, h0, ρ, h => by
      simp only [IsSigma0b, Bool.and_eq_true] at h0
      simp only [evalSigma0b, Bool.or_eq_false_iff, Bool.not_eq_false'] at h
      simp only [sigma0bCexFn, pi1CexBool, h0.1, ↓reduceIte, h.1, Bool.true_and]
      exact sigma0bCexFn_spec ψ h0.2 ρ h.2
  | _, .allSharp t φ, h0, ρ, h => by
      simp only [IsSigma0b] at h0
      simp only [evalSigma0b] at h
      rcases list_all_eq_false_exists _ _ h with ⟨j0, hj0, hfj0⟩
      simp only [List.mem_range] at hj0
      obtain ⟨hj_le, hj_sat⟩ := evalPV1Pure_findSharpTrueFn t (.neg φ) h0 ρ
      have hsat_j : evalSigma0b (consEnv (evalPV1Pure (findSharpTrueFn t (.neg φ)) ρ) ρ) φ = false := by
        have hneg := hj_sat ⟨j0, Nat.lt_succ_iff.mp hj0, by simp [evalSigma0b, hfj0]⟩
        simpa [evalSigma0b] using hneg
      simp only [sigma0bCexFn, evalPV1Pure_pairFn, evalPV1Pure_comp, pi1CexBool,
        fstNat_pairNat, sndNat_pairNat, hj_le, decide_true, Bool.true_and]
      have harg : (fun i => evalPV1Pure (Fin.cases (findSharpTrueFn t (.neg φ)) (fun k => .proj k) i) ρ) =
          consEnv (evalPV1Pure (findSharpTrueFn t (.neg φ)) ρ) ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [harg]
      exact sigma0bCexFn_spec φ h0 _ hsat_j
  | ctx, .exSharp t φ, h0, ρ, h => by
      simp only [IsSigma0b] at h0
      simp only [evalSigma0b, Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range,
        not_exists, not_and] at h
      dsimp only [sigma0bCexFn]
      let envP := (lenPoly t.toFunc).max PolyBound.id
      let inner := (pi1CexPoly φ).comp envP
      let wm : PV1Func false ctx := polyBoundFunc (b := false) ctx inner
      let entryFn : PV1Func false (ctx + 1) := sigma0bCexFn φ
      have hcomp : evalPV1Pure (.comp canonSeqFunc (vec2 t.toFunc (buildSeqPV1Func t.toFunc wm entryFn))) ρ =
          canonSeqNat (evalTermPure ρ t) (evalPV1Pure (buildSeqPV1Func t.toFunc wm entryFn) ρ) := by
        rw [evalPV1Pure_comp]; simp only [canonSeqNat, vec2]
        congr 1; funext i; fin_cases i
        · exact evalPV1Pure_termToFunc_loc t ρ
        · rfl
      rw [hcomp]
      simp only [pi1CexBool, canonSeqNat_idem, decide_true, Bool.true_and, List.all_eq_true,
        List.mem_range]
      intro j hj
      have hjLe : j ≤ bitLen (evalTermPure ρ t) := Nat.lt_succ_iff.mp hj
      rw [seqGetNat_canonSeqNat (evalTermPure ρ t) _ j hjLe]
      have hfj : evalSigma0b (consEnv j ρ) φ = false := by
        cases hc : evalSigma0b (consEnv j ρ) φ with
        | false => rfl
        | true => exact False.elim (h j hj hc)
      have hok := sigma0bCexFn_spec φ h0 (consEnv j ρ) hfj
      have hfit : bitLen (evalPV1Pure entryFn (consEnv j ρ)) ≤ bitLen (evalPV1Pure wm ρ) := by
        have hb := pi1CexBool_bitLen_le φ (consEnv j ρ) _ hok
        have ht := pv1_poly_bitLen t.toFunc ρ; rw [evalPV1Pure_termToFunc_loc] at ht
        have hmb := maxBitLen_cons_le_poly_loc ρ j (lenPoly t.toFunc)
          (Nat.le_trans (Nat.le_trans (bitLen_le_self j) hjLe) ht)
        exact Nat.le_trans hb (Nat.le_trans (Nat.le_trans (PolyBound.eval_mono _ hmb)
          (PolyBound.le_eval_comp _ _ _)) (polyBound_le_bitLen_loc inner ρ))
      rw [seqGetNat_buildSeqPV1Func t.toFunc wm entryFn ρ j
        (by rw [evalPV1Pure_termToFunc_loc]; exact hjLe) hfit]
      exact hok
  | _, .allB _ _, h0, _, _ => by cases h0
  | _, .exB _ _, h0, _, _ => by cases h0

/-- Pure `PV₁` table lookup `lookupIdxFn idxs sFn`: maps index `s < idxs.length` to `idxs[s]`. -/
def lookupIdxFn {k : Nat} : List Nat → PV1Func false k → PV1Func false k
  | [], _ => .zero k
  | r :: rs, sFn => iteFn (eqBFn sFn (.zero k)) (constPV1 k r) (lookupIdxFn rs (predFn sFn))

/-- `lookupIdxFn idxs sFn` evaluates to `idxs[s]` whenever `s < idxs.length`. -/
theorem evalPV1Pure_lookupIdxFn {k : Nat} : ∀ (idxs : List Nat) (sFn : PV1Func false k)
    (xs : Fin k → Nat) (hs : evalPV1Pure sFn xs < idxs.length),
    evalPV1Pure (lookupIdxFn idxs sFn) xs = idxs[evalPV1Pure sFn xs]'hs
  | [], _, _, hs => by cases hs
  | r :: rs, sFn, xs, hs => by
      simp only [lookupIdxFn, evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
        evalPV1Pure_constPV1]
      revert hs
      cases hval : evalPV1Pure sFn xs with
      | zero => intro _; simp
      | succ s' =>
          intro hs
          simp only [Nat.succ_ne_zero, ↓reduceIte, ne_eq, not_true_eq_false]
          have hs' : evalPV1Pure (predFn sFn) xs < rs.length := by
            simp only [evalPV1Pure_predFn, hval, Nat.succ_sub_one]
            exact Nat.lt_of_succ_lt_succ hs
          rw [evalPV1Pure_lookupIdxFn rs (predFn sFn) xs hs']
          simp [evalPV1Pure_predFn, hval]

/-- Pure `PV₁` indexed `Δ`-witness trimmer `trimDeltaFn Δ`: given `(s, w, ρ)` with `s < Δ.length`,
returns `trimS2Wit (Δ[s]) (w, ρ)`. -/
def trimDeltaFn {ctx : Nat} : List (BussForm ctx) → PV1Func false (ctx + 2)
  | [] => .zero (ctx + 2)
  | φ :: Δ =>
      iteFn (eqBFn (.proj 0) (.zero (ctx + 2)))
        (.comp (trimS2Wit φ) (Fin.cases (.proj 1) (fun i => .proj i.succ.succ)))
        (.comp (trimDeltaFn Δ) (Fin.cases (predFn (.proj 0)) (fun i => .proj i.succ)))

/-- Specification of `trimDeltaFn Δ`: trims any candidate witness for `Δ[s]` into its exact
`s2WitPoly (Δ[s])` envelope while preserving `Cex(trim w) ⊆ Cex(w)`! -/
theorem evalPV1Pure_trimDeltaFn {ctx : Nat} : ∀ (Δ : List (BussForm ctx)),
    AllSigmaKb 2 Δ → ∀ (s : Nat) (hs : s < Δ.length) (ρ : Fin ctx → Nat) (w : Nat),
      bitLen (evalPV1Pure (trimDeltaFn Δ) (consEnv s (consEnv w ρ))) ≤
        (s2WitPoly (Δ[s]'hs)).eval (maxBitLen ρ) ∧
      ∀ y, s2CexBool ρ (evalPV1Pure (trimDeltaFn Δ) (consEnv s (consEnv w ρ))) y (Δ[s]'hs) = true →
        s2CexBool ρ w y (Δ[s]'hs) = true
  | [], _, _, hs, _, _ => by cases hs
  | φ :: Δ, hΔ, 0, _, ρ, w => by
      have hφ : IsSigma2b φ = true := by
        have := hΔ φ List.mem_cons_self; rwa [isSigmaKb_two] at this
      simp only [trimDeltaFn, evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_proj,
        consEnv_zero, evalPV1Pure_zero, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true,
        evalPV1Pure_comp, List.getElem_cons_zero]
      have harg : (fun i => evalPV1Pure (Fin.cases (.proj 1) (fun j => .proj j.succ.succ) i)
          (consEnv 0 (consEnv w ρ))) = consEnv w ρ := by
        funext i; cases i using Fin.cases <;> rfl
      rw [harg]
      exact trimS2Wit_spec φ ρ w hφ
  | φ :: Δ, hΔ, s + 1, hs, ρ, w => by
      have htail : AllSigmaKb 2 Δ := fun ψ hψ => hΔ ψ (List.mem_cons_of_mem _ hψ)
      simp only [trimDeltaFn, evalPV1Pure_iteFn, evalPV1Pure_eqBFn, evalPV1Pure_proj,
        consEnv_zero, evalPV1Pure_zero, Nat.succ_ne_zero, ↓reduceIte, ne_eq, not_true_eq_false,
        evalPV1Pure_comp, List.getElem_cons_succ]
      have harg : (fun i => evalPV1Pure (Fin.cases (predFn (.proj 0)) (fun j => .proj j.succ) i)
          (consEnv (s + 1) (consEnv w ρ))) = consEnv s (consEnv w ρ) := by
        funext i; cases i using Fin.cases with
        | zero => simp only [Fin.cases_zero, evalPV1Pure_predFn, evalPV1Pure_proj, consEnv_zero,
            Nat.succ_sub_one]
        | succ _ => rfl
      rw [harg]
      exact evalPV1Pure_trimDeltaFn Δ htail s (Nat.lt_of_succ_lt_succ hs) ρ w

/-! ### Direct Sequent `CPLS` Structure (`SeqCPLS Γ Δ`) -/

/-- Direct KST (2007) sequent-level unlevelled `CPLS` DAG `SeqCPLS Γ Δ` parameterized by a
candidate antecedent witness tuple `u` for `Γ` and parameters `ρ : Fin ctx → Nat`:
- Root node is `nodeBound(u, ρ)`; non-leaves step strictly downward via `next(x, u, ρ) < x`.
- Colors propagate backward along transitions (`colors(next x) ⊆ colors(x)`).
- Every color `y ≤ colorBound(u, ρ)` present at the root refutes `Γ` (`allΓCexBool Γ ρ u y = true`).
- Every leaf `x ≤ nodeBound(u, ρ)` is either a **helper leaf** (`leafKind = 0`, displaying a
  colored `helperCol ≤ colorBound`) or a **`Δ`-leaf** (`leafKind ≠ 0`, witnessing some `Δ[s]` with
  polynomial witness bit-length and every `s2CexBool` counterexample colored at `x`). -/
structure SeqCPLS {ctx : Nat} (Γ Δ : List (BussForm ctx)) where
  -- Root / maximum node bound `M(u, ρ)`.
  nodeBound : PV1Func false (ctx + 1)
  -- Maximum color bound `C(u, ρ)`.
  colorBound : PV1Func false (ctx + 1)
  -- Leaf indicator `isLeaf(x, u, ρ)` (`≠ 0` iff `x` is a leaf).
  isLeaf : PV1Func false (ctx + 2)
  -- Next-node pointer `next(x, u, ρ)`.
  next : PV1Func false (ctx + 2)
  -- Color membership predicate `hasColor(y, x, u, ρ)` (`≠ 0` iff node `x` has color `y`).
  hasColor : PV1Func false (ctx + 3)
  -- Leaf kind `leafKind(x, u, ρ)` (`= 0` helper leaf, `≠ 0` `Δ`-leaf).
  leafKind : PV1Func false (ctx + 2)
  -- Helper color `helperCol(x, u, ρ)` (for helper leaves).
  helperCol : PV1Func false (ctx + 2)
  -- Target succedent slot `leafIdx(x, u, ρ)` (for `Δ`-leaves).
  leafIdx : PV1Func false (ctx + 2)
  -- Candidate succedent witness `leafWit(x, u, ρ)` (for `Δ`-leaves).
  leafWit : PV1Func false (ctx + 2)
  -- Strict descent on every non-leaf node `x ≤ M(u, ρ)`.
  step_dec : ∀ (ρ : Fin ctx → Nat) (u x : Nat),
      x ≤ evalPV1Pure nodeBound (consEnv u ρ) →
      evalPV1Pure isLeaf (consEnv x (consEnv u ρ)) = 0 →
      evalPV1Pure next (consEnv x (consEnv u ρ)) < x
  -- Backward color monotonicity `colors(next x) ⊆ colors(x)`.
  col_mono : ∀ (ρ : Fin ctx → Nat) (u x y : Nat),
      x ≤ evalPV1Pure nodeBound (consEnv u ρ) →
      evalPV1Pure isLeaf (consEnv x (consEnv u ρ)) = 0 →
      evalPV1Pure hasColor (consEnv y (consEnv (evalPV1Pure next (consEnv x (consEnv u ρ))) (consEnv u ρ))) ≠ 0 →
      evalPV1Pure hasColor (consEnv y (consEnv x (consEnv u ρ))) ≠ 0
  -- Root colors are bounded by tag-free `allΓCexBool Γ ρ u`.
  root_ub : ∀ (ρ : Fin ctx → Nat) (u y : Nat),
      y ≤ evalPV1Pure colorBound (consEnv u ρ) →
      evalPV1Pure hasColor (consEnv y (consEnv (evalPV1Pure nodeBound (consEnv u ρ)) (consEnv u ρ))) ≠ 0 →
      allΓCexBool Γ ρ u y = true
  -- Helper leaves carry a colored counterexample `helperCol ≤ colorBound`.
  helper_ok : ∀ (ρ : Fin ctx → Nat) (u x : Nat),
      x ≤ evalPV1Pure nodeBound (consEnv u ρ) →
      evalPV1Pure isLeaf (consEnv x (consEnv u ρ)) ≠ 0 →
      evalPV1Pure leafKind (consEnv x (consEnv u ρ)) = 0 →
      evalPV1Pure helperCol (consEnv x (consEnv u ρ)) ≤ evalPV1Pure colorBound (consEnv u ρ) ∧
      evalPV1Pure hasColor
        (consEnv (evalPV1Pure helperCol (consEnv x (consEnv u ρ))) (consEnv x (consEnv u ρ))) ≠ 0
  -- `Δ`-leaves witness some `Δ[s]` with bounded witness bit-length and all counterexamples colored.
  delta_ok : ∀ (ρ : Fin ctx → Nat) (u x : Nat),
      x ≤ evalPV1Pure nodeBound (consEnv u ρ) →
      evalPV1Pure isLeaf (consEnv x (consEnv u ρ)) ≠ 0 →
      evalPV1Pure leafKind (consEnv x (consEnv u ρ)) ≠ 0 →
      ∃ hs : evalPV1Pure leafIdx (consEnv x (consEnv u ρ)) < Δ.length,
        bitLen (evalPV1Pure leafWit (consEnv x (consEnv u ρ))) ≤
          (s2WitPoly (Δ[evalPV1Pure leafIdx (consEnv x (consEnv u ρ))]'hs)).eval (maxBitLen ρ) ∧
        ∀ y, s2CexBool ρ (evalPV1Pure leafWit (consEnv x (consEnv u ρ))) y
            (Δ[evalPV1Pure leafIdx (consEnv x (consEnv u ρ))]'hs) = true →
          y ≤ evalPV1Pure colorBound (consEnv u ρ) ∧
          evalPV1Pure hasColor (consEnv y (consEnv x (consEnv u ρ))) ≠ 0

/-! ### Core Combinators: `scplsHelper`, `scplsLeaf`, `scplsWeaken`, `scplsBranch`, `scplsNegL`,
`scplsCut`, `scplsConjR` -/

/-- Combinator 1: 1-node helper-leaf `SeqCPLS` refuting `Γ` via `colFn(u, ρ)`. -/
def scplsHelper {ctx : Nat} {Γ Δ : List (BussForm ctx)} (colFn : PV1Func false (ctx + 1))
    (hcol : ∀ ρ u, allΓCexBool Γ ρ u (evalPV1Pure colFn (consEnv u ρ)) = true) :
    SeqCPLS Γ Δ where
  nodeBound := .zero (ctx + 1)
  colorBound := colFn
  isLeaf := onePV1 (ctx + 2)
  next := .zero (ctx + 2)
  hasColor := eqBFn (.proj 0) (.comp colFn (fun i => .proj i.succ.succ))
  leafKind := .zero (ctx + 2)
  helperCol := .comp colFn (fun i => .proj i.succ)
  leafIdx := .zero (ctx + 2)
  leafWit := .zero (ctx + 2)
  step_dec := fun _ _ _ _ hL => by simp at hL
  col_mono := fun _ _ _ _ _ hL => by simp at hL
  root_ub := fun ρ u y _ hC => by
    simp only [evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp] at hC
    have heq : y = evalPV1Pure colFn (consEnv u ρ) := by
      by_cases h : y = evalPV1Pure colFn (consEnv u ρ)
      · exact h
      · simp [h] at hC
    rw [heq]; exact hcol ρ u
  helper_ok := fun ρ u x _ _ _ => by
    simp only [evalPV1Pure_comp, evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero]
    exact ⟨Nat.le_refl _, by simp⟩
  delta_ok := fun _ _ _ _ _ hK => False.elim (hK (evalPV1Pure_zero _))

/-- Combinator 2: 1-node `Δ`-leaf `SeqCPLS` witnessing slot `s < Δ.length` via `witFn(u, ρ)`. -/
def scplsLeaf {ctx : Nat} {Γ Δ : List (BussForm ctx)} (s : Nat) (hs : s < Δ.length)
    (hΔs : IsSigma2b (Δ[s]'hs) = true) (witFn : PV1Func false (ctx + 1))
    (hWit : ∀ ρ u, bitLen (evalPV1Pure witFn (consEnv u ρ)) ≤
      (s2WitPoly (Δ[s]'hs)).eval (maxBitLen ρ))
    (hCex : ∀ ρ u y, s2CexBool ρ (evalPV1Pure witFn (consEnv u ρ)) y (Δ[s]'hs) = true →
      allΓCexBool Γ ρ u y = true) :
    SeqCPLS Γ Δ where
  nodeBound := .zero (ctx + 1)
  colorBound := .comp (polyBoundFunc (b := false) ctx (s2CexPoly (Δ[s]'hs))) (fun i => .proj i.succ)
  isLeaf := onePV1 (ctx + 2)
  next := .zero (ctx + 2)
  hasColor := .comp (s2CexFn (Δ[s]'hs))
    (Fin.cases (.proj 0)
      (Fin.cases (.comp witFn (fun i => .proj i.succ.succ)) (fun i => .proj i.succ.succ.succ)))
  leafKind := onePV1 (ctx + 2)
  helperCol := .zero (ctx + 2)
  leafIdx := constPV1 (ctx + 2) s
  leafWit := .comp witFn (fun i => .proj i.succ)
  step_dec := fun _ _ _ _ hL => by simp at hL
  col_mono := fun _ _ _ _ _ hL => by simp at hL
  root_ub := fun ρ u y _ hC => by
    rw [evalPV1Pure_comp] at hC
    have harg : (fun i => evalPV1Pure
        (Fin.cases (.proj 0)
          (Fin.cases (.comp witFn (fun j => .proj j.succ.succ)) (fun j => .proj j.succ.succ.succ)) i)
        (consEnv y (consEnv (evalPV1Pure (.zero (ctx + 1)) (consEnv u ρ)) (consEnv u ρ)))) =
        consEnv y (consEnv (evalPV1Pure witFn (consEnv u ρ)) ρ) := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ q => cases q using Fin.cases with
        | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_comp]; rfl
        | succ _ => rfl
    rw [harg, evalPV1Pure_s2CexFn (Δ[s]'hs) hΔs] at hC
    cases hc : s2CexBool ρ (evalPV1Pure witFn (consEnv u ρ)) y (Δ[s]'hs) with
    | true => exact hCex ρ u y hc
    | false => simp [hc] at hC
  helper_ok := fun _ _ _ _ _ hK => by simp at hK
  delta_ok := fun ρ u x _ _ _ => by
    simp only [evalPV1Pure_constPV1, evalPV1Pure_comp]
    refine ⟨hs, hWit ρ u, fun y hy => ?_⟩
    have harg : (fun i => evalPV1Pure
        (Fin.cases (.proj 0)
          (Fin.cases (.comp witFn (fun j => .proj j.succ.succ)) (fun j => .proj j.succ.succ.succ)) i)
        (consEnv y (consEnv x (consEnv u ρ)))) =
        consEnv y (consEnv (evalPV1Pure witFn (consEnv u ρ)) ρ) := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ q => cases q using Fin.cases with
        | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalPV1Pure_comp]; rfl
        | succ _ => rfl
    refine ⟨le_polyBoundFunc_loc (s2CexPoly (Δ[s]'hs)) ρ (s2CexBool_bitLen_le _ ρ _ y hy), ?_⟩
    rw [harg, evalPV1Pure_s2CexFn (Δ[s]'hs) hΔs]
    have hy' : s2CexBool ρ (evalPV1Pure witFn (consEnv u ρ)) y (Δ[s]'hs) = true := hy
    rw [hy']
    exact Nat.one_ne_zero

/-- Combinator 3: Structural weakening / repacking `scplsWeaken` mapping `Γ₁ ↦ Γ₂` (via `uMap`)
and `Δ₁ ↦ Δ₂` (via `outIdxs`). -/
def scplsWeaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)}
    (P : SeqCPLS Γ₁ Δ₁) (uMap : PV1Func false (ctx + 1)) (outIdxs : List Nat)
    (hΓ : ∀ ρ u y, allΓCexBool Γ₁ ρ (evalPV1Pure uMap (consEnv u ρ)) y = true →
      allΓCexBool Γ₂ ρ u y = true)
    (houtLen : outIdxs.length = Δ₁.length)
    (hΔ : ∀ (s : Nat) (hs : s < Δ₁.length),
      ∃ (hs' : outIdxs[s]'(by omega) < Δ₂.length), Δ₂[outIdxs[s]'(by omega)]'hs' = Δ₁[s]'hs) :
    SeqCPLS Γ₂ Δ₂ where
  nodeBound := .comp P.nodeBound (liftEnv1 uMap)
  colorBound := .comp P.colorBound (liftEnv1 uMap)
  isLeaf := .comp P.isLeaf (liftEnv2 uMap)
  next := .comp P.next (liftEnv2 uMap)
  hasColor := .comp P.hasColor (liftEnv3 uMap)
  leafKind := .comp P.leafKind (liftEnv2 uMap)
  helperCol := .comp P.helperCol (liftEnv2 uMap)
  leafIdx := lookupIdxFn outIdxs (.comp P.leafIdx (liftEnv2 uMap))
  leafWit := .comp P.leafWit (liftEnv2 uMap)
  step_dec := fun ρ u x hx hL => by
    simp only [evalPV1Pure_comp, eval_liftEnv1, eval_liftEnv2] at hx hL ⊢
    exact P.step_dec ρ _ x hx hL
  col_mono := fun ρ u x y hx hL hC => by
    simp only [evalPV1Pure_comp, eval_liftEnv1, eval_liftEnv2, eval_liftEnv3] at hx hL hC ⊢
    exact P.col_mono ρ _ x y hx hL hC
  root_ub := fun ρ u y hy hC => by
    simp only [evalPV1Pure_comp, eval_liftEnv1, eval_liftEnv3] at hy hC
    exact hΓ ρ u y (P.root_ub ρ _ y hy hC)
  helper_ok := fun ρ u x hx hL hK => by
    simp only [evalPV1Pure_comp, eval_liftEnv1, eval_liftEnv2, eval_liftEnv3] at hx hL hK ⊢
    exact P.helper_ok ρ _ x hx hL hK
  delta_ok := fun ρ u x hx hL hK => by
    simp only [evalPV1Pure_comp, eval_liftEnv1, eval_liftEnv2] at hx hL hK
    obtain ⟨hs, hwb, hcex⟩ := P.delta_ok ρ _ x hx hL hK
    have hs_out : evalPV1Pure (.comp P.leafIdx (liftEnv2 uMap)) (consEnv x (consEnv u ρ)) <
        outIdxs.length := by
      rw [evalPV1Pure_comp, eval_liftEnv2, houtLen]; exact hs
    have hlk := evalPV1Pure_lookupIdxFn outIdxs (.comp P.leafIdx (liftEnv2 uMap))
      (consEnv x (consEnv u ρ)) hs_out
    obtain ⟨hs', heq⟩ :=
      hΔ (evalPV1Pure P.leafIdx (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ))) hs
    have hidx_eq : evalPV1Pure (lookupIdxFn outIdxs (.comp P.leafIdx (liftEnv2 uMap)))
        (consEnv x (consEnv u ρ)) =
        outIdxs[evalPV1Pure P.leafIdx
          (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ))]'(by omega) := by
      rw [hlk]; congr 1; rw [evalPV1Pure_comp, eval_liftEnv2]
    refine ⟨by rw [hidx_eq]; exact hs', ?_, ?_⟩
    · simp only [evalPV1Pure_comp, eval_liftEnv2, hidx_eq, heq]; exact hwb
    · intro y hy
      simp only [evalPV1Pure_comp, eval_liftEnv1, eval_liftEnv2, eval_liftEnv3, hidx_eq, heq] at hy ⊢
      exact hcex y hy

/-- Combinator 4: Conditional `PV₁` branch `scplsBranch` selecting `P₁` (with witness map `u₁Fn`)
when `condFn(u, ρ) ≠ 0` and `P₂` (with witness map `u₂Fn`) when `condFn(u, ρ) = 0`. -/
def scplsBranch {ctx : Nat} {Γ Γ₁ Γ₂ Δ : List (BussForm ctx)}
    (condFn : PV1Func false (ctx + 1))
    (P₁ : SeqCPLS Γ₁ Δ) (u₁Fn : PV1Func false (ctx + 1))
    (h₁ : ∀ ρ u y, evalPV1Pure condFn (consEnv u ρ) ≠ 0 →
      allΓCexBool Γ₁ ρ (evalPV1Pure u₁Fn (consEnv u ρ)) y = true → allΓCexBool Γ ρ u y = true)
    (P₂ : SeqCPLS Γ₂ Δ) (u₂Fn : PV1Func false (ctx + 1))
    (h₂ : ∀ ρ u y, evalPV1Pure condFn (consEnv u ρ) = 0 →
      allΓCexBool Γ₂ ρ (evalPV1Pure u₂Fn (consEnv u ρ)) y = true → allΓCexBool Γ ρ u y = true) :
    SeqCPLS Γ Δ :=
  let c2 : PV1Func false (ctx + 2) := .comp condFn (fun i => .proj i.succ)
  let c3 : PV1Func false (ctx + 3) := .comp condFn (fun i => .proj i.succ.succ)
  { nodeBound := iteFn condFn (.comp P₁.nodeBound (liftEnv1 u₁Fn)) (.comp P₂.nodeBound (liftEnv1 u₂Fn))
    colorBound := iteFn condFn (.comp P₁.colorBound (liftEnv1 u₁Fn)) (.comp P₂.colorBound (liftEnv1 u₂Fn))
    isLeaf := iteFn c2 (.comp P₁.isLeaf (liftEnv2 u₁Fn)) (.comp P₂.isLeaf (liftEnv2 u₂Fn))
    next := iteFn c2 (.comp P₁.next (liftEnv2 u₁Fn)) (.comp P₂.next (liftEnv2 u₂Fn))
    hasColor := iteFn c3 (.comp P₁.hasColor (liftEnv3 u₁Fn)) (.comp P₂.hasColor (liftEnv3 u₂Fn))
    leafKind := iteFn c2 (.comp P₁.leafKind (liftEnv2 u₁Fn)) (.comp P₂.leafKind (liftEnv2 u₂Fn))
    helperCol := iteFn c2 (.comp P₁.helperCol (liftEnv2 u₁Fn)) (.comp P₂.helperCol (liftEnv2 u₂Fn))
    leafIdx := iteFn c2 (.comp P₁.leafIdx (liftEnv2 u₁Fn)) (.comp P₂.leafIdx (liftEnv2 u₂Fn))
    leafWit := iteFn c2 (.comp P₁.leafWit (liftEnv2 u₁Fn)) (.comp P₂.leafWit (liftEnv2 u₂Fn))
    step_dec := fun ρ u x hx hL => by
      have hc2 : evalPV1Pure c2 (consEnv x (consEnv u ρ)) = evalPV1Pure condFn (consEnv u ρ) := rfl
      by_cases hc : evalPV1Pure condFn (consEnv u ρ) ≠ 0
      · simp only [evalPV1Pure_iteFn, hc2, ne_eq, hc, not_false_eq_true, ite_true, evalPV1Pure_comp,
          eval_liftEnv1, eval_liftEnv2] at hx hL ⊢
        exact P₁.step_dec ρ _ x hx hL
      · simp only [evalPV1Pure_iteFn, hc2, hc, ite_false, evalPV1Pure_comp, eval_liftEnv1,
          eval_liftEnv2] at hx hL ⊢
        exact P₂.step_dec ρ _ x hx hL
    col_mono := fun ρ u x y hx hL hC => by
      have hc2 : evalPV1Pure c2 (consEnv x (consEnv u ρ)) = evalPV1Pure condFn (consEnv u ρ) := rfl
      have hc3 : ∀ z, evalPV1Pure c3 (consEnv y (consEnv z (consEnv u ρ))) =
          evalPV1Pure condFn (consEnv u ρ) := fun _ => rfl
      by_cases hc : evalPV1Pure condFn (consEnv u ρ) ≠ 0
      · simp only [evalPV1Pure_iteFn, hc2, hc3, ne_eq, hc, not_false_eq_true, ite_true, evalPV1Pure_comp,
          eval_liftEnv1, eval_liftEnv2, eval_liftEnv3] at hx hL hC ⊢
        exact P₁.col_mono ρ _ x y hx hL hC
      · simp only [evalPV1Pure_iteFn, hc2, hc3, hc, ite_false, evalPV1Pure_comp, eval_liftEnv1,
          eval_liftEnv2, eval_liftEnv3] at hx hL hC ⊢
        exact P₂.col_mono ρ _ x y hx hL hC
    root_ub := fun ρ u y hy hC => by
      have hc3 : ∀ z, evalPV1Pure c3 (consEnv y (consEnv z (consEnv u ρ))) =
          evalPV1Pure condFn (consEnv u ρ) := fun _ => rfl
      by_cases hc : evalPV1Pure condFn (consEnv u ρ) ≠ 0
      · simp only [evalPV1Pure_iteFn, hc3, ne_eq, hc, not_false_eq_true, ite_true, evalPV1Pure_comp,
          eval_liftEnv1, eval_liftEnv3] at hy hC
        exact h₁ ρ u y hc (P₁.root_ub ρ _ y hy hC)
      · have hc0 : evalPV1Pure condFn (consEnv u ρ) = 0 := by omega
        simp only [evalPV1Pure_iteFn, hc3, hc, ite_false, evalPV1Pure_comp, eval_liftEnv1,
          eval_liftEnv3] at hy hC
        exact h₂ ρ u y hc0 (P₂.root_ub ρ _ y hy hC)
    helper_ok := fun ρ u x hx hL hK => by
      have hc2 : evalPV1Pure c2 (consEnv x (consEnv u ρ)) = evalPV1Pure condFn (consEnv u ρ) := rfl
      have hc3 : ∀ y, evalPV1Pure c3 (consEnv y (consEnv x (consEnv u ρ))) =
          evalPV1Pure condFn (consEnv u ρ) := fun _ => rfl
      by_cases hc : evalPV1Pure condFn (consEnv u ρ) ≠ 0
      · simp only [evalPV1Pure_iteFn, hc2, hc3, ne_eq, hc, not_false_eq_true, ite_true, evalPV1Pure_comp,
          eval_liftEnv1, eval_liftEnv2, eval_liftEnv3] at hx hL hK ⊢
        exact P₁.helper_ok ρ _ x hx hL hK
      · simp only [evalPV1Pure_iteFn, hc2, hc3, hc, ite_false, evalPV1Pure_comp, eval_liftEnv1,
          eval_liftEnv2, eval_liftEnv3] at hx hL hK ⊢
        exact P₂.helper_ok ρ _ x hx hL hK
    delta_ok := fun ρ u x hx hL hK => by
      have hc2 : evalPV1Pure c2 (consEnv x (consEnv u ρ)) = evalPV1Pure condFn (consEnv u ρ) := rfl
      have hc3 : ∀ y, evalPV1Pure c3 (consEnv y (consEnv x (consEnv u ρ))) =
          evalPV1Pure condFn (consEnv u ρ) := fun _ => rfl
      by_cases hc : evalPV1Pure condFn (consEnv u ρ) ≠ 0
      · simp only [evalPV1Pure_iteFn, hc2, hc3, ne_eq, hc, not_false_eq_true, ite_true, evalPV1Pure_comp,
          eval_liftEnv1, eval_liftEnv2, eval_liftEnv3] at hx hL hK ⊢
        exact P₁.delta_ok ρ _ x hx hL hK
      · simp only [evalPV1Pure_iteFn, hc2, hc3, hc, ite_false, evalPV1Pure_comp, eval_liftEnv1,
          eval_liftEnv2, eval_liftEnv3] at hx hL hK ⊢
        exact P₂.delta_ok ρ _ x hx hL hK }

/-- Helper combinator: turns every slot-`0` (`φ`) leaf of `P : SeqCPLS Γ (φ :: Δ)` into a helper
leaf using a pure `PV₁` color refuter `refuteFn(x, u, ρ)` and unions `extraCol(y, u, ρ)` into
colors! Handles all 3 cases of `negL` and the false branch of `exBR`/`exSharpR`/`allBL`/`allSharpL`. -/
def scplsRefuteHead {ctx : Nat} {Γ Γ' Δ : List (BussForm ctx)} {φ : BussForm ctx}
    (P : SeqCPLS Γ (φ :: Δ)) (uMap : PV1Func false (ctx + 1))
    (extraCol : PV1Func false (ctx + 2)) (extraC : PV1Func false (ctx + 1))
    (refuteFn : PV1Func false (ctx + 2))
    (hΓ : ∀ ρ u y, allΓCexBool Γ ρ (evalPV1Pure uMap (consEnv u ρ)) y = true →
      allΓCexBool Γ' ρ u y = true)
    (hExtra : ∀ ρ u y, evalPV1Pure extraCol (consEnv y (consEnv u ρ)) ≠ 0 →
      allΓCexBool Γ' ρ u y = true)
    (hRef : ∀ ρ u x,
      x ≤ evalPV1Pure P.nodeBound (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ) →
      evalPV1Pure P.isLeaf (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) ≠ 0 →
      evalPV1Pure P.leafKind (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) ≠ 0 →
      evalPV1Pure P.leafIdx (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) = 0 →
      let c := evalPV1Pure refuteFn (consEnv x (consEnv u ρ))
      c ≤ max (evalPV1Pure P.colorBound (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ))
          (evalPV1Pure extraC (consEnv u ρ)) ∧
      ((c ≤ evalPV1Pure P.colorBound (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ) ∧
        evalPV1Pure P.hasColor (consEnv c (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ))) ≠ 0) ∨
        evalPV1Pure extraCol (consEnv c (consEnv u ρ)) ≠ 0)) :
    SeqCPLS Γ' Δ :=
  let cP3 : PV1Func false (ctx + 3) :=
    .comp (.comp P.colorBound (liftEnv1 uMap)) (fun i => .proj i.succ.succ)
  let pCol3 : PV1Func false (ctx + 3) :=
    andBoolFn (leBFn (.proj 0) cP3) (.comp P.hasColor (liftEnv3 uMap))
  let extCol3 : PV1Func false (ctx + 3) :=
    .comp extraCol (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  let isHead : PV1Func false (ctx + 2) :=
    andBoolFn (.comp P.leafKind (liftEnv2 uMap))
      (eqBFn (.comp P.leafIdx (liftEnv2 uMap)) (.zero (ctx + 2)))
  { nodeBound := .comp P.nodeBound (liftEnv1 uMap)
    colorBound := maxFn (.comp P.colorBound (liftEnv1 uMap)) extraC
    isLeaf := .comp P.isLeaf (liftEnv2 uMap)
    next := .comp P.next (liftEnv2 uMap)
    hasColor := orBoolFn pCol3 extCol3
    leafKind := iteFn isHead (.zero (ctx + 2)) (.comp P.leafKind (liftEnv2 uMap))
    helperCol := iteFn isHead refuteFn (.comp P.helperCol (liftEnv2 uMap))
    leafIdx := predFn (.comp P.leafIdx (liftEnv2 uMap))
    leafWit := .comp P.leafWit (liftEnv2 uMap)
    step_dec := fun ρ u x hx hL => by
      simp only [evalPV1Pure_comp, eval_liftEnv1, eval_liftEnv2] at hx hL ⊢
      exact P.step_dec ρ _ x hx hL
    col_mono := fun ρ u x y hx hL hC => by
      have hext : ∀ z, evalPV1Pure extCol3 (consEnv y (consEnv z (consEnv u ρ))) =
          evalPV1Pure extraCol (consEnv y (consEnv u ρ)) := by
        intro z; simp only [extCol3, evalPV1Pure_comp]
        congr 1; funext i; cases i using Fin.cases <;> rfl
      have hc3 : ∀ z, evalPV1Pure cP3 (consEnv y (consEnv z (consEnv u ρ))) =
          evalPV1Pure P.colorBound (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ) := by
        intro z
        have htail : (fun j : Fin (ctx + 1) =>
            evalPV1Pure (.proj j.succ.succ) (consEnv y (consEnv z (consEnv u ρ)))) = consEnv u ρ := by
          funext j; rfl
        simp only [cP3, evalPV1Pure_comp, htail, eval_liftEnv1]
      simp only [evalPV1Pure_comp, eval_liftEnv1, eval_liftEnv2] at hx hL
      simp only [evalPV1Pure_orBoolFn, pCol3, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp, eval_liftEnv2, eval_liftEnv3,
        hext, hc3] at hC ⊢
      by_cases hex : evalPV1Pure extraCol (consEnv y (consEnv u ρ)) ≠ 0
      · simp [hex]
      · simp only [hex, or_false] at hC ⊢
        by_cases hle : y ≤ evalPV1Pure P.colorBound (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)
        · simp only [hle, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and] at hC ⊢
          have hpn : evalPV1Pure P.hasColor (consEnv y (consEnv (evalPV1Pure P.next
              (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)))
              (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ))) ≠ 0 := by
            intro hz; simp [hz] at hC
          have hpx := P.col_mono ρ _ x y hx hL hpn
          simp [hpx]
        · simp [hle] at hC
    root_ub := fun ρ u y _ hC => by
      have hext : ∀ z, evalPV1Pure extCol3 (consEnv y (consEnv z (consEnv u ρ))) =
          evalPV1Pure extraCol (consEnv y (consEnv u ρ)) := by
        intro z; simp only [extCol3, evalPV1Pure_comp]
        congr 1; funext i; cases i using Fin.cases <;> rfl
      have hc3 : ∀ z, evalPV1Pure cP3 (consEnv y (consEnv z (consEnv u ρ))) =
          evalPV1Pure P.colorBound (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ) := by
        intro z
        have htail : (fun j : Fin (ctx + 1) =>
            evalPV1Pure (.proj j.succ.succ) (consEnv y (consEnv z (consEnv u ρ)))) = consEnv u ρ := by
          funext j; rfl
        simp only [cP3, evalPV1Pure_comp, htail, eval_liftEnv1]
      simp only [evalPV1Pure_orBoolFn, pCol3, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
        evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp, eval_liftEnv1, eval_liftEnv3,
        hext, hc3] at hC
      by_cases hex : evalPV1Pure extraCol (consEnv y (consEnv u ρ)) ≠ 0
      · exact hExtra ρ u y hex
      · simp only [hex, or_false] at hC
        by_cases hle : y ≤ evalPV1Pure P.colorBound (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)
        · simp only [hle, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and] at hC
          have hpr : evalPV1Pure P.hasColor (consEnv y (consEnv (evalPV1Pure P.nodeBound
              (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ))
              (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ))) ≠ 0 := by
            intro hz; simp [hz] at hC
          exact hΓ ρ u y (P.root_ub ρ _ y hle hpr)
        · simp [hle] at hC
    helper_ok := fun ρ u x hx hL hK => by
      have hext : ∀ y, evalPV1Pure extCol3 (consEnv y (consEnv x (consEnv u ρ))) =
          evalPV1Pure extraCol (consEnv y (consEnv u ρ)) := by
        intro y; simp only [extCol3, evalPV1Pure_comp]
        congr 1; funext i; cases i using Fin.cases <;> rfl
      have hc3 : ∀ y, evalPV1Pure cP3 (consEnv y (consEnv x (consEnv u ρ))) =
          evalPV1Pure P.colorBound (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ) := by
        intro y
        have htail : (fun j : Fin (ctx + 1) =>
            evalPV1Pure (.proj j.succ.succ) (consEnv y (consEnv x (consEnv u ρ)))) = consEnv u ρ := by
          funext j; rfl
        simp only [cP3, evalPV1Pure_comp, htail, eval_liftEnv1]
      simp only [evalPV1Pure_comp, eval_liftEnv1, eval_liftEnv2] at hx hL
      simp only [evalPV1Pure_iteFn, isHead, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn,
        evalPV1Pure_zero, evalPV1Pure_comp, eval_liftEnv2] at hK ⊢
      by_cases hhd : evalPV1Pure P.leafKind (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) ≠ 0 ∧
          evalPV1Pure P.leafIdx (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) = 0
      · simp only [hhd.1, hhd.2, ↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, and_self]
        obtain ⟨hleC, hcol⟩ := hRef ρ u x hx hL hhd.1 hhd.2
        simp only [evalPV1Pure_maxFn, evalPV1Pure_comp, eval_liftEnv1]
        refine ⟨hleC, ?_⟩
        simp only [evalPV1Pure_orBoolFn, pCol3, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
          evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp, eval_liftEnv3, hext, hc3]
        rcases hcol with ⟨h1c, h2c⟩ | hex
        · simp [h1c, h2c]
        · simp [hex]
      · have hnot : ¬ (evalPV1Pure P.leafKind (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) ≠ 0 ∧
            (if evalPV1Pure P.leafIdx (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) = 0
             then 1 else 0) ≠ 0) := by
          rintro ⟨h1a, h2a⟩
          by_cases hz : evalPV1Pure P.leafIdx (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) = 0
          · exact hhd ⟨h1a, hz⟩
          · simp [hz] at h2a
        simp only [hnot, ↓reduceIte, ne_eq, not_true_eq_false] at hK ⊢
        obtain ⟨hleC, hcol⟩ := P.helper_ok ρ _ x hx hL hK
        simp only [evalPV1Pure_maxFn, evalPV1Pure_comp, eval_liftEnv1]
        refine ⟨Nat.le_trans hleC (Nat.le_max_left _ _), ?_⟩
        simp only [evalPV1Pure_orBoolFn, pCol3, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
          evalPV1Pure_proj, consEnv_zero, evalPV1Pure_comp, eval_liftEnv3, hext, hc3]
        simp [hleC, hcol]
    delta_ok := fun ρ u x hx hL hK => by
      have hext : ∀ y, evalPV1Pure extCol3 (consEnv y (consEnv x (consEnv u ρ))) =
          evalPV1Pure extraCol (consEnv y (consEnv u ρ)) := by
        intro y; simp only [extCol3, evalPV1Pure_comp]
        congr 1; funext i; cases i using Fin.cases <;> rfl
      have hc3 : ∀ y, evalPV1Pure cP3 (consEnv y (consEnv x (consEnv u ρ))) =
          evalPV1Pure P.colorBound (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ) := by
        intro y
        have htail : (fun j : Fin (ctx + 1) =>
            evalPV1Pure (.proj j.succ.succ) (consEnv y (consEnv x (consEnv u ρ)))) = consEnv u ρ := by
          funext j; rfl
        simp only [cP3, evalPV1Pure_comp, htail, eval_liftEnv1]
      simp only [evalPV1Pure_comp, eval_liftEnv1, eval_liftEnv2] at hx hL
      simp only [evalPV1Pure_iteFn, isHead, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn,
        evalPV1Pure_zero, evalPV1Pure_comp, eval_liftEnv2] at hK
      have hnot_hd : ¬ (evalPV1Pure P.leafKind (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) ≠ 0 ∧
          (if evalPV1Pure P.leafIdx (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) = 0
           then 1 else 0) ≠ 0) := by
        intro h; simp [h] at hK
      simp only [hnot_hd, ↓reduceIte, ne_eq, not_true_eq_false] at hK
      have hidx_ne : evalPV1Pure P.leafIdx (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) ≠ 0 := by
        intro hz; exact hnot_hd ⟨hK, by simp [hz]⟩
      obtain ⟨hs, hwb, hcex⟩ := P.delta_ok ρ _ x hx hL hK
      have hs' : evalPV1Pure P.leafIdx (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) - 1 <
          Δ.length := by
        simp only [List.length_cons] at hs; omega
      let Δ' : List (BussForm ctx) := φ :: Δ
      have hget : Δ'[evalPV1Pure P.leafIdx
          (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ))]'hs =
          Δ[evalPV1Pure P.leafIdx
            (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) - 1]'hs' := by
        revert hs hs'
        cases hidx : evalPV1Pure P.leafIdx (consEnv x (consEnv (evalPV1Pure uMap (consEnv u ρ)) ρ)) with
        | zero => exact False.elim (hidx_ne hidx)
        | succ k => intro _ _; simp [Δ']
      simp only [evalPV1Pure_predFn, evalPV1Pure_comp, eval_liftEnv2]
      refine ⟨hs', by rw [← hget]; exact hwb, fun y hy => ?_⟩
      rw [← hget] at hy
      obtain ⟨hleC, hcol⟩ := hcex y hy
      simp only [evalPV1Pure_maxFn, evalPV1Pure_comp, eval_liftEnv1, evalPV1Pure_orBoolFn, pCol3,
        evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, eval_liftEnv3,
        hext, hc3]
      exact ⟨Nat.le_trans hleC (Nat.le_max_left _ _), by simp [hleC, hcol]⟩ }

/-- Combinator 5 (`negL`): handles all three `IsLowerKb 2 φ` regimes (`Σ₀ᵇ`, `Σ₁ᵇ \ Σ₀ᵇ`, `Π₁ᵇ \ Σ₁ᵇ`)
with ZERO color retagging via `scplsRefuteHead`! -/
def scplsNegL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx}
    (hlo : IsLowerKb 2 φ = true) (P : SeqCPLS Γ (φ :: Δ)) :
    SeqCPLS (.neg φ :: Γ) Δ :=
  let uSnd : PV1Func false (ctx + 1) := sndFn (.proj 0)
  let lift2 := liftEnv2 uSnd
  if h0 : IsSigma0b φ = true then
    scplsRefuteHead P uSnd
      (andBoolFn (eqBFn (.proj 0) (.zero (ctx + 2)))
        (.comp (sigma0bFunc φ) (fun i => .proj i.succ.succ)))
      (.zero (ctx + 1)) (.zero (ctx + 2))
      (fun ρ u y h => by
        simp only [uSnd, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero] at h
        simp [allΓCexBool, h])
      (fun ρ u y h => by
        simp only [evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj, consEnv_zero,
          evalPV1Pure_zero, evalPV1Pure_comp] at h
        have h0s : evalPV1Pure (sigma0bFunc φ) (fun i => consEnv y (consEnv u ρ) i.succ.succ) =
            if evalSigma0b ρ φ = true then 1 else 0 := evalPV1Pure_sigma0bFunc φ h0 ρ
        simp only [h0s] at h
        by_cases hy : y = 0
        · cases hs : evalSigma0b ρ φ with
          | true => simp [allΓCexBool, s2CexBool, h0, hy, hs]
          | false => simp [hy, hs] at h
        · simp [hy] at h)
      (fun ρ u x hx hL hK hI => by
        simp only [uSnd, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero] at hx hL hK hI ⊢
        simp only [evalPV1Pure_zero, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_proj,
          consEnv_zero, evalPV1Pure_comp, Nat.zero_le, true_and]
        have h0s : evalPV1Pure (sigma0bFunc φ) (fun i => consEnv 0 (consEnv u ρ) i.succ.succ) =
            if evalSigma0b ρ φ = true then 1 else 0 := evalPV1Pure_sigma0bFunc φ h0 ρ
        simp only [h0s]
        cases hs : evalSigma0b ρ φ with
        | true => right; simp
        | false =>
            left
            obtain ⟨hs_lt, _, hcex⟩ := P.delta_ok ρ (sndNat u) x hx hL hK
            let Δ' : List (BussForm ctx) := φ :: Δ
            have h0eq : Δ'[evalPV1Pure P.leafIdx (consEnv x (consEnv (sndNat u) ρ))]'hs_lt = φ := by
              simp [Δ', hI]
            have hcz := evalSigma0b_false_implies_s2Cex_zero φ h0 ρ
              (evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ))) hs
            have hcex0 := hcex 0
            rw [h0eq] at hcex0
            exact (hcex0 hcz).2)
  else if h1 : IsSigma1b φ = true then
    let wLeaf : PV1Func false (ctx + 2) := .comp P.leafWit lift2
    let isZeroCex : PV1Func false (ctx + 2) :=
      .comp (s2CexFn φ) (Fin.cases (.zero (ctx + 2)) (Fin.cases wLeaf (fun i => .proj i.succ.succ)))
    let canonLeaf : PV1Func false (ctx + 2) :=
      .comp (s1Canonize φ) (Fin.cases wLeaf (fun i => .proj i.succ.succ))
    scplsRefuteHead P uSnd
      (.comp (s1CanonFn φ) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      (.comp (polyBoundFunc (b := false) ctx (s1CanonPoly φ)) (fun i => .proj i.succ))
      (iteFn isZeroCex (.zero (ctx + 2)) canonLeaf)
      (fun ρ u y h => by
        simp only [uSnd, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero] at h
        simp [allΓCexBool, h])
      (fun ρ u y h => by
        rw [evalPV1Pure_comp] at h
        have harg : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ) i)
            (consEnv y (consEnv u ρ))) = consEnv y ρ := by
          funext i; cases i using Fin.cases <;> rfl
        rw [harg, evalPV1Pure_s1CanonFn φ h1] at h
        cases hc : s1CanonBool ρ y φ with
        | true => simp [allΓCexBool, s2CexBool, h0, h1, hc]
        | false => simp [hc] at h)
      (fun ρ u x hx hL hK hI => by
        simp only [uSnd, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero] at hx hL hK hI ⊢
        have hw_ev : evalPV1Pure wLeaf (consEnv x (consEnv u ρ)) =
            evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ)) := by
          simp only [wLeaf, lift2, evalPV1Pure_comp, eval_liftEnv2, uSnd, evalPV1Pure_sndFn,
            evalPV1Pure_proj, consEnv_zero]
        have h2φ : IsSigma2b φ = true := isSigma2b_of_isSigma1b h1
        have hzc_ev : evalPV1Pure isZeroCex (consEnv x (consEnv u ρ)) =
            if s2CexBool ρ (evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ))) 0 φ = true
            then 1 else 0 := by
          simp only [isZeroCex, evalPV1Pure_comp]
          have harg : (fun i => evalPV1Pure
              (Fin.cases (.zero (ctx + 2)) (Fin.cases wLeaf (fun j => .proj j.succ.succ)) i)
              (consEnv x (consEnv u ρ))) =
              consEnv 0 (consEnv (evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ))) ρ) := by
            funext i; cases i using Fin.cases with
            | zero => rfl
            | succ q => cases q using Fin.cases with
              | zero => exact hw_ev
              | succ _ => rfl
          rw [harg, evalPV1Pure_s2CexFn φ h2φ]
        have hcl_ev : evalPV1Pure canonLeaf (consEnv x (consEnv u ρ)) =
            evalPV1Pure (s1Canonize φ)
              (consEnv (evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ))) ρ) := by
          simp only [canonLeaf, evalPV1Pure_comp]
          congr 1; funext i; cases i using Fin.cases with
          | zero => exact hw_ev
          | succ _ => rfl
        simp only [evalPV1Pure_iteFn, evalPV1Pure_zero, hzc_ev, hcl_ev]
        cases hcz : s2CexBool ρ (evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ))) 0 φ with
        | true =>
            simp only [↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true, Nat.zero_le, true_and]
            left
            obtain ⟨hs_lt, _, hcex⟩ := P.delta_ok ρ (sndNat u) x hx hL hK
            let Δ' : List (BussForm ctx) := φ :: Δ
            have h0eq : Δ'[evalPV1Pure P.leafIdx (consEnv x (consEnv (sndNat u) ρ))]'hs_lt = φ := by
              simp [Δ', hI]
            have hcex0 := hcex 0
            rw [h0eq] at hcex0
            exact (hcex0 hcz).2
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false]
            have hcan := s1Canonize_of_no_s2Cex φ ρ _ h1 hcz
            have hle_c : evalPV1Pure (s1Canonize φ)
                (consEnv (evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ))) ρ) ≤
                evalPV1Pure (polyBoundFunc (b := false) ctx (s1CanonPoly φ)) ρ :=
              le_polyBoundFunc_loc (s1CanonPoly φ) ρ (s1CanonBool_bitLen_le φ ρ _ hcan)
            refine ⟨Nat.le_trans hle_c (Nat.le_max_right _ _), Or.inr ?_⟩
            rw [evalPV1Pure_comp]
            have harg : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ) i)
                (consEnv (evalPV1Pure (s1Canonize φ)
                  (consEnv (evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ))) ρ))
                  (consEnv u ρ))) =
                consEnv (evalPV1Pure (s1Canonize φ)
                  (consEnv (evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ))) ρ)) ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [harg, evalPV1Pure_s1CanonFn φ h1, hcan]
            exact Nat.one_ne_zero)
  else
    have hp1 : IsPi1b φ = true := by
      simp only [isLowerKb_two, IsSigma1bOrPi1b, Bool.or_eq_true] at hlo
      exact hlo.elim (fun hs => False.elim (h1 hs)) id
    let wLeaf : PV1Func false (ctx + 2) := .comp P.leafWit lift2
    let piCheck : PV1Func false (ctx + 2) :=
      .comp (pi1CexFn φ) (Fin.cases (fstFn (.proj 1)) (fun i => .proj i.succ.succ))
    let projCol : PV1Func false (ctx + 2) :=
      .comp (pi1ToS2Cex φ)
        (Fin.cases (fstFn (.proj 1)) (Fin.cases wLeaf (fun i => .proj i.succ.succ)))
    scplsRefuteHead P uSnd
      (andBoolFn (eqBFn (.proj 0) (.zero (ctx + 2))) (notBoolFn piCheck))
      (.zero (ctx + 1))
      (iteFn piCheck projCol (.zero (ctx + 2)))
      (fun ρ u y h => by
        simp only [uSnd, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero] at h
        simp [allΓCexBool, h])
      (fun ρ u y h => by
        simp only [evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_notBoolFn,
          evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, piCheck, evalPV1Pure_comp] at h
        have harg : (fun i => evalPV1Pure (Fin.cases (fstFn (.proj 1)) (fun j => .proj j.succ.succ) i)
            (consEnv y (consEnv u ρ))) = consEnv (fstNat u) ρ := by
          funext i; cases i using Fin.cases with
          | zero => exact evalPV1Pure_fstFn (.proj 1) (consEnv y (consEnv u ρ))
          | succ _ => rfl
        simp only [harg, evalPV1Pure_pi1CexFn φ hp1] at h
        by_cases hy : y = 0
        · cases hc : pi1CexBool ρ (fstNat u) φ with
          | false => simp [allΓCexBool, s2CexBool, h0, h1, hy, hc]
          | true => simp [hy, hc] at h
        · simp [hy] at h)
      (fun ρ u x hx hL hK hI => by
        simp only [uSnd, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero] at hx hL hK hI ⊢
        have hw_ev : evalPV1Pure wLeaf (consEnv x (consEnv u ρ)) =
            evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ)) := by
          simp only [wLeaf, lift2, evalPV1Pure_comp, eval_liftEnv2, uSnd, evalPV1Pure_sndFn,
            evalPV1Pure_proj, consEnv_zero]
        have hpi_ev : ∀ z, evalPV1Pure piCheck (consEnv z (consEnv u ρ)) =
            if pi1CexBool ρ (fstNat u) φ = true then 1 else 0 := by
          intro z; simp only [piCheck, evalPV1Pure_comp]
          have harg : (fun i => evalPV1Pure (Fin.cases (fstFn (.proj 1)) (fun j => .proj j.succ.succ) i)
              (consEnv z (consEnv u ρ))) = consEnv (fstNat u) ρ := by
            funext i; cases i using Fin.cases with
            | zero => exact evalPV1Pure_fstFn (.proj 1) (consEnv z (consEnv u ρ))
            | succ _ => rfl
          rw [harg, evalPV1Pure_pi1CexFn φ hp1]
        have hpr_ev : evalPV1Pure projCol (consEnv x (consEnv u ρ)) =
            evalPV1Pure (pi1ToS2Cex φ)
              (consEnv (fstNat u) (consEnv (evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ))) ρ)) := by
          simp only [projCol, evalPV1Pure_comp]
          congr 1; funext i; cases i using Fin.cases with
          | zero => exact evalPV1Pure_fstFn (.proj 1) (consEnv x (consEnv u ρ))
          | succ q => cases q using Fin.cases with
            | zero => exact hw_ev
            | succ _ => rfl
        simp only [evalPV1Pure_iteFn, evalPV1Pure_zero, hpi_ev, hpr_ev]
        cases hpi : pi1CexBool ρ (fstNat u) φ with
        | true =>
            simp only [↓reduceIte, ne_eq, Nat.one_ne_zero, not_false_eq_true]
            obtain ⟨hs_lt, _, hcex⟩ := P.delta_ok ρ (sndNat u) x hx hL hK
            let Δ' : List (BussForm ctx) := φ :: Δ
            have h0eq : Δ'[evalPV1Pure P.leafIdx (consEnv x (consEnv (sndNat u) ρ))]'hs_lt = φ := by
              simp [Δ', hI]
            have hcs := pi1ToS2Cex_spec φ hp1 ρ
              (evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ))) (fstNat u) hpi
            have hcex0 := hcex (evalPV1Pure (pi1ToS2Cex φ)
              (consEnv (fstNat u) (consEnv (evalPV1Pure P.leafWit (consEnv x (consEnv (sndNat u) ρ))) ρ)))
            rw [h0eq] at hcex0
            obtain ⟨hle, hcol⟩ := hcex0 hcs
            exact ⟨Nat.le_trans hle (Nat.le_max_left _ _), Or.inl ⟨hle, hcol⟩⟩
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false, Nat.zero_le, true_and]
            right
            simp [evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_notBoolFn,
              evalPV1Pure_proj, consEnv_zero, evalPV1Pure_zero, hpi_ev, hpi])

/-! ### Lexicographic Packing Helpers, `scplsCut`, & `scplsConjR` -/

attribute [local simp] evalPV1Pure_proj evalPV1Pure_zero consEnv_zero consEnv_succ

/-- Shifted-environment evaluation helper (`1` binder dropped, on `PV1Func.comp`). -/
@[simp] theorem evalPV1Pure_comp_shift1 {k : Nat} (f : PV1Func false k) (a : Nat)
    (xs : Fin k → Nat) :
    evalPV1Pure (.comp f (fun i => .proj i.succ)) (consEnv a xs) = evalPV1Pure f xs := rfl

/-- Shifted-environment evaluation helper (`2` binders dropped, on `PV1Func.comp`). -/
@[simp] theorem evalPV1Pure_comp_shift2 {k : Nat} (f : PV1Func false k) (a b : Nat)
    (xs : Fin k → Nat) :
    evalPV1Pure (.comp f (fun i => .proj i.succ.succ)) (consEnv a (consEnv b xs)) =
      evalPV1Pure f xs := rfl

/-- Evaluation of `consEnv a (consEnv b xs)` at index `1`. -/
@[simp] theorem consEnv_one {k : Nat} (a b : Nat) (xs : Fin k → Nat) :
    consEnv a (consEnv b xs) 1 = b := rfl

/-- Evaluation of `consEnv a (consEnv b (consEnv c xs))` at index `2`. -/
@[simp] theorem consEnv_two {k : Nat} (a b c : Nat) (xs : Fin k → Nat) :
    consEnv a (consEnv b (consEnv c xs)) 2 = c := rfl

/-- Unpacking evaluation for `lexInnerFn`. -/
@[simp] theorem evalPV1Pure_lexInnerFn {k : Nat} (mMask node : PV1Func false k) (xs : Fin k → Nat) :
    evalPV1Pure (lexInnerFn mMask node) xs =
      evalPV1Pure node xs % 2 ^ bitLen (evalPV1Pure mMask xs) := by
  simp only [lexInnerFn, evalPV1Pure_modPow2Fn, evalPV1Pure_bitLenFn]

/-- Unpacking evaluation for `lexWitFn`. -/
@[simp] theorem evalPV1Pure_lexWitFn {k : Nat} (wMask mMask node : PV1Func false k)
    (xs : Fin k → Nat) :
    evalPV1Pure (lexWitFn wMask mMask node) xs =
      (evalPV1Pure node xs / 2 ^ bitLen (evalPV1Pure mMask xs)) %
        2 ^ bitLen (evalPV1Pure wMask xs) := by
  simp only [lexWitFn, evalPV1Pure_modPow2Fn, evalPV1Pure_shrFn, evalPV1Pure_bitLenFn]

/-- Unpacking evaluation for `lexStageFn`. -/
@[simp] theorem evalPV1Pure_lexStageFn {k : Nat} (wMask mMask node : PV1Func false k)
    (xs : Fin k → Nat) :
    evalPV1Pure (lexStageFn wMask mMask node) xs =
      (evalPV1Pure node xs / 2 ^ bitLen (evalPV1Pure mMask xs)) /
        2 ^ bitLen (evalPV1Pure wMask xs) := by
  simp only [lexStageFn, evalPV1Pure_shrFn, evalPV1Pure_bitLenFn]

/-- Bound trichotomy for any node `x ≤ lexPackNat wMask mMask topStage 0 topInner` when
`bitLen topInner ≤ bitLen mMask`: either `stage = topStage`, `w = 0`, and `inner ≤ topInner`,
or `stage < topStage`. -/
theorem lexPackNat_le_root {wMask mMask topStage topInner x : Nat}
    (htop : bitLen topInner ≤ bitLen mMask)
    (hx : x ≤ lexPackNat wMask mMask topStage 0 topInner) :
    let Bm := bitLen mMask
    let Bw := bitLen wMask
    let inner := x % 2 ^ Bm
    let w := (x / 2 ^ Bm) % 2 ^ Bw
    let stage := (x / 2 ^ Bm) / 2 ^ Bw
    (stage = topStage ∧ w = 0 ∧ inner ≤ topInner) ∨ stage < topStage := by
  set Bm := bitLen mMask
  set Bw := bitLen wMask
  set inner := x % 2 ^ Bm
  set mid := x / 2 ^ Bm
  set w := mid % 2 ^ Bw
  set stage := mid / 2 ^ Bw
  have htop_lt : topInner < 2 ^ Bm := bitLen_le_iff_lt_two_pow.mp htop
  have hx_eq : x = (stage * 2 ^ Bw + w) * 2 ^ Bm + inner := by
    have h1 : stage * 2 ^ Bw + w = mid := by rw [Nat.mul_comm]; exact Nat.div_add_mod mid (2 ^ Bw)
    rw [h1, Nat.mul_comm]; exact (Nat.div_add_mod x (2 ^ Bm)).symm
  have hr_eq : lexPackNat wMask mMask topStage 0 topInner =
      (topStage * 2 ^ Bw) * 2 ^ Bm + topInner := by
    unfold lexPackNat padAppendNat; dsimp only
    rw [Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt htop_lt]
  rw [hx_eq, hr_eq] at hx
  rcases Nat.lt_trichotomy stage topStage with hlt | heq | hgt
  · exact Or.inr hlt
  · subst heq
    have hw0 : w = 0 := by
      cases hw : w with
      | zero => rfl
      | succ k =>
          rw [hw] at hx
          have h1 : (stage * 2 ^ Bw + 1) * 2 ^ Bm ≤ (stage * 2 ^ Bw + (k + 1)) * 2 ^ Bm :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
    rw [hw0, Nat.add_zero] at hx
    exact Or.inl ⟨rfl, hw0, by omega⟩
  · have hpos : 1 ≤ 2 ^ Bw := Nat.two_pow_pos Bw
    have h1 : (topStage + 1) * 2 ^ Bw ≤ stage * 2 ^ Bw := Nat.mul_le_mul_right _ hgt
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 : (topStage * 2 ^ Bw + 1) * 2 ^ Bm ≤ (stage * 2 ^ Bw + w) * 2 ^ Bm :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega

/-- Combinator 6 (`cut`): 2-stage lexicographic cut composition taking `P₁ : SeqCPLS Γ (A :: Δ)`
(Stage 1) and `P₂ : SeqCPLS (A :: Γ) Δ` (Stage 0) to `SeqCPLS Γ Δ`, with zero color retagging. -/
def scplsCut {ctx : Nat} {Γ Δ : List (BussForm ctx)} {A : BussForm ctx}
    (hΓ : AllSigmaKb 2 Γ)
    (P₁ : SeqCPLS Γ (A :: Δ)) (P₂ : SeqCPLS (A :: Γ) Δ) :
    SeqCPLS Γ Δ :=
  let wMask1 : PV1Func false (ctx + 1) :=
    .comp (polyBoundFunc (b := false) ctx (s2WitPoly A)) (fun i => .proj i.succ)
  let pPair : PolyBound := (pairPoly (lenPoly wMask1) PolyBound.id).max PolyBound.id
  let mPoly : PolyBound := (lenPoly P₁.nodeBound).max ((lenPoly P₂.nodeBound).comp pPair)
  let mMask1 : PV1Func false (ctx + 1) := polyBoundFunc (b := false) (ctx + 1) mPoly
  let c2Poly : PolyBound := (lenPoly P₂.colorBound).comp pPair
  let c2Max1 : PV1Func false (ctx + 1) := polyBoundFunc (b := false) (ctx + 1) c2Poly
  let wMask2 : PV1Func false (ctx + 2) := .comp wMask1 (fun i => .proj i.succ)
  let mMask2 : PV1Func false (ctx + 2) := .comp mMask1 (fun i => .proj i.succ)
  let st2 : PV1Func false (ctx + 2) := lexStageFn wMask2 mMask2 (.proj 0)
  let w2 : PV1Func false (ctx + 2) := lexWitFn wMask2 mMask2 (.proj 0)
  let in2 : PV1Func false (ctx + 2) := lexInnerFn mMask2 (.proj 0)
  let envP1_2 : Fin (ctx + 2) → PV1Func false (ctx + 2) := Fin.cases in2 (fun i => .proj i.succ)
  let u2_2 : PV1Func false (ctx + 2) := pairFn w2 (.proj 1)
  let envP2_1 : Fin (ctx + 1) → PV1Func false (ctx + 2) :=
    Fin.cases u2_2 (fun i => .proj i.succ.succ)
  let envP2_2 : Fin (ctx + 2) → PV1Func false (ctx + 2) := Fin.cases in2 envP2_1
  let isBridge : PV1Func false (ctx + 2) :=
    andBoolFn (.comp P₁.isLeaf envP1_2)
      (andBoolFn (.comp P₁.leafKind envP1_2)
        (eqBFn (.comp P₁.leafIdx envP1_2) (.zero (ctx + 2))))
  let wBridge : PV1Func false (ctx + 2) := .comp P₁.leafWit envP1_2
  let m2Bridge : PV1Func false (ctx + 2) :=
    .comp P₂.nodeBound (Fin.cases (pairFn wBridge (.proj 1)) (fun i => .proj i.succ.succ))
  let in2LeM2 : PV1Func false (ctx + 2) := leBFn in2 (.comp P₂.nodeBound envP2_1)
  let wMask3 : PV1Func false (ctx + 3) := .comp wMask1 (fun i => .proj i.succ.succ)
  let mMask3 : PV1Func false (ctx + 3) := .comp mMask1 (fun i => .proj i.succ.succ)
  let st3 : PV1Func false (ctx + 3) := lexStageFn wMask3 mMask3 (.proj 1)
  let w3 : PV1Func false (ctx + 3) := lexWitFn wMask3 mMask3 (.proj 1)
  let in3 : PV1Func false (ctx + 3) := lexInnerFn mMask3 (.proj 1)
  let envP1_3 : Fin (ctx + 3) → PV1Func false (ctx + 3) :=
    Fin.cases (.proj 0) (Fin.cases in3 (fun i => .proj i.succ.succ))
  let u2_3 : PV1Func false (ctx + 3) := pairFn w3 (.proj 2)
  let envP2_1_3 : Fin (ctx + 1) → PV1Func false (ctx + 3) :=
    Fin.cases u2_3 (fun i => .proj i.succ.succ.succ)
  let envP2_3 : Fin (ctx + 3) → PV1Func false (ctx + 3) :=
    Fin.cases (.proj 0) (Fin.cases in3 envP2_1_3)
  let c1_3 : PV1Func false (ctx + 3) := .comp P₁.colorBound (fun i => .proj i.succ.succ)
  let c2_3 : PV1Func false (ctx + 3) := .comp P₂.colorBound envP2_1_3
  let in3LeM2 : PV1Func false (ctx + 3) := leBFn in3 (.comp P₂.nodeBound envP2_1_3)
  let gam3 : PV1Func false (ctx + 3) :=
    .comp (allΓCexFn Γ) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  let colSt1 : PV1Func false (ctx + 3) :=
    orBoolFn (andBoolFn (leBFn (.proj 0) c1_3) (.comp P₁.hasColor envP1_3)) gam3
  let colSt0 : PV1Func false (ctx + 3) :=
    iteFn in3LeM2
      (orBoolFn (andBoolFn (leBFn (.proj 0) c2_3) (.comp P₂.hasColor envP2_3)) gam3)
      (onePV1 (ctx + 3))
  have hM1_bl : ∀ ρ u,
      bitLen (evalPV1Pure P₁.nodeBound (consEnv u ρ)) ≤
        bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := fun ρ u =>
    Nat.le_trans
      (Nat.le_trans (pv1_poly_bitLen P₁.nodeBound (consEnv u ρ))
        (PolyBound.le_eval_max_left _ _ _))
      (polyBound_le_bitLen_loc mPoly (consEnv u ρ))
  have hpair_mb : ∀ ρ u w, bitLen w ≤ bitLen (evalPV1Pure wMask1 (consEnv u ρ)) →
      maxBitLen (consEnv (pairNat w u) ρ) ≤ pPair.eval (maxBitLen (consEnv u ρ)) := by
    intro ρ u w hw
    have hw_poly : bitLen w ≤ (lenPoly wMask1).eval (maxBitLen (consEnv u ρ)) :=
      Nat.le_trans hw (pv1_poly_bitLen wMask1 (consEnv u ρ))
    have hu_poly : bitLen u ≤ PolyBound.id.eval (maxBitLen (consEnv u ρ)) := by
      rw [PolyBound.eval_id]
      exact Nat.le_trans (by rw [maxBitLen_consEnv]; exact Nat.le_max_left _ _) (Nat.le_succ _)
    have hp_bl : bitLen (pairNat w u) ≤
        (pairPoly (lenPoly wMask1) PolyBound.id).eval (maxBitLen (consEnv u ρ)) :=
      bitLen_pairNat_le_pairPoly hw_poly hu_poly
    rw [maxBitLen_consEnv]
    refine Nat.max_le.mpr ⟨Nat.le_trans hp_bl (PolyBound.le_eval_max_left _ _ _), ?_⟩
    have hρ : maxBitLen ρ ≤ maxBitLen (consEnv u ρ) := by
      rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _
    exact Nat.le_trans hρ
      (Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
        (PolyBound.le_eval_max_right _ _ _))
  have hM2_bl : ∀ ρ u w, bitLen w ≤ bitLen (evalPV1Pure wMask1 (consEnv u ρ)) →
      bitLen (evalPV1Pure P₂.nodeBound (consEnv (pairNat w u) ρ)) ≤
        bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := by
    intro ρ u w hw
    have h1 := pv1_poly_bitLen P₂.nodeBound (consEnv (pairNat w u) ρ)
    have h2 := PolyBound.eval_mono (lenPoly P₂.nodeBound) (hpair_mb ρ u w hw)
    have h3 := PolyBound.le_eval_comp (lenPoly P₂.nodeBound) pPair (maxBitLen (consEnv u ρ))
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans h1 h2)
      (Nat.le_trans h3 (PolyBound.le_eval_max_right _ _ _)))
      (polyBound_le_bitLen_loc mPoly (consEnv u ρ))
  have hC2_le : ∀ ρ u w, bitLen w ≤ bitLen (evalPV1Pure wMask1 (consEnv u ρ)) →
      evalPV1Pure P₂.colorBound (consEnv (pairNat w u) ρ) ≤
        evalPV1Pure c2Max1 (consEnv u ρ) := by
    intro ρ u w hw
    have h1 := pv1_poly_bitLen P₂.colorBound (consEnv (pairNat w u) ρ)
    have h2 := PolyBound.eval_mono (lenPoly P₂.colorBound) (hpair_mb ρ u w hw)
    have h3 := PolyBound.le_eval_comp (lenPoly P₂.colorBound) pPair (maxBitLen (consEnv u ρ))
    exact le_polyBoundFunc_loc c2Poly (consEnv u ρ) (Nat.le_trans (Nat.le_trans h1 h2) h3)
  have hEnv1_2 : ∀ ρ u x,
      (fun i => evalPV1Pure (envP1_2 i) (consEnv x (consEnv u ρ))) =
        consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) (consEnv u ρ) := by
    intro ρ u x; funext i; cases i using Fin.cases with
    | zero => simp [envP1_2, in2, mMask2]
    | succ _ => rfl
  have hEnv2_1 : ∀ ρ u x,
      (fun i => evalPV1Pure (envP2_1 i) (consEnv x (consEnv u ρ))) =
        consEnv (pairNat ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
          2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ))) u) ρ := by
    intro ρ u x; funext i; cases i using Fin.cases with
    | zero => simp [envP2_1, u2_2, w2, wMask2, mMask2]
    | succ _ => rfl
  have hEnv2_2 : ∀ ρ u x,
      (fun i => evalPV1Pure (envP2_2 i) (consEnv x (consEnv u ρ))) =
        consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)))
          (consEnv (pairNat ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
            2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ))) u) ρ) := by
    intro ρ u x; funext i; cases i using Fin.cases with
    | zero => simp [envP2_2, in2, mMask2]
    | succ q => exact congrFun (hEnv2_1 ρ u x) q
  have hEnv1_3 : ∀ ρ u x y,
      (fun i => evalPV1Pure (envP1_3 i) (consEnv y (consEnv x (consEnv u ρ)))) =
        consEnv y (consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) (consEnv u ρ)) := by
    intro ρ u x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => change evalPV1Pure in3 (consEnv y (consEnv x (consEnv u ρ))) = _; simp [in3, mMask3]
      | succ _ => rfl
  have hEnv2_1_3 : ∀ ρ u x y,
      (fun i => evalPV1Pure (envP2_1_3 i) (consEnv y (consEnv x (consEnv u ρ)))) =
        consEnv (pairNat ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
          2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ))) u) ρ := by
    intro ρ u x y; funext i; cases i using Fin.cases with
    | zero =>
        change evalPV1Pure u2_3 (consEnv y (consEnv x (consEnv u ρ))) = _
        simp [u2_3, w3, wMask3, mMask3]
    | succ _ => rfl
  have hEnv2_3 : ∀ ρ u x y,
      (fun i => evalPV1Pure (envP2_3 i) (consEnv y (consEnv x (consEnv u ρ)))) =
        consEnv y (consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)))
          (consEnv (pairNat ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
            2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ))) u) ρ)) := by
    intro ρ u x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => change evalPV1Pure in3 (consEnv y (consEnv x (consEnv u ρ))) = _; simp [in3, mMask3]
      | succ r => exact congrFun (hEnv2_1_3 ρ u x y) r
  have hGam3 : ∀ ρ u x y,
      evalPV1Pure gam3 (consEnv y (consEnv x (consEnv u ρ))) =
        if allΓCexBool Γ ρ u y then 1 else 0 := by
    intro ρ u x y; simp only [gam3, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ) i)
        (consEnv y (consEnv x (consEnv u ρ)))) = consEnv y (consEnv u ρ) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [harg, evalPV1Pure_allΓCexFn Γ hΓ]
  { nodeBound := lexPackFn wMask1 mMask1 (onePV1 (ctx + 1)) (.zero (ctx + 1)) P₁.nodeBound
    colorBound := maxFn P₁.colorBound c2Max1
    isLeaf := iteFn st2
      (andBoolFn (.comp P₁.isLeaf envP1_2) (notBoolFn isBridge))
      (andBoolFn in2LeM2 (.comp P₂.isLeaf envP2_2))
    next := iteFn st2
      (iteFn isBridge
        (lexPackFn wMask2 mMask2 (.zero (ctx + 2)) wBridge m2Bridge)
        (lexPackFn wMask2 mMask2 (onePV1 (ctx + 2)) (.zero (ctx + 2)) (.comp P₁.next envP1_2)))
      (iteFn in2LeM2
        (lexPackFn wMask2 mMask2 (.zero (ctx + 2)) w2 (.comp P₂.next envP2_2))
        (lexPackFn wMask2 mMask2 (.zero (ctx + 2)) w2 (predFn in2)))
    hasColor := iteFn st3 colSt1 colSt0
    leafKind := iteFn st2 (.comp P₁.leafKind envP1_2) (.comp P₂.leafKind envP2_2)
    helperCol := iteFn st2 (.comp P₁.helperCol envP1_2) (.comp P₂.helperCol envP2_2)
    leafIdx := iteFn st2 (predFn (.comp P₁.leafIdx envP1_2)) (.comp P₂.leafIdx envP2_2)
    leafWit := iteFn st2 (.comp P₁.leafWit envP1_2) (.comp P₂.leafWit envP2_2)
    step_dec := fun ρ u x hx hL => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask1 (consEnv u ρ)
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) = inn := rfl
      have hw_def : (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
          2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ)) = w := rfl
      have hin_m : x % 2 ^ bitLen mM = inn := rfl
      have hw_m : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = w := rfl
      have hrepack : x = lexPackNat wM mM st w inn := (lexPackNat_repack wM mM x).symm
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure P₁.nodeBound (consEnv u ρ)) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ u) hx
      have hst2 : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := by
        simp [st2, wMask2, mMask2, st, wM, mM]
      have hw2 : evalPV1Pure w2 (consEnv x (consEnv u ρ)) = w := by
        simp [w2, wMask2, mMask2, w, wM, mM]
      have hin2 : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := by
        simp [in2, mMask2, inn, mM]
      have hwm2 : evalPV1Pure wMask2 (consEnv x (consEnv u ρ)) = wM := rfl
      have hmm2 : evalPV1Pure mMask2 (consEnv x (consEnv u ρ)) = mM := rfl
      rcases htri with ⟨hst1, hw0, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, ne_eq, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_lexPackFn, hwm2, hmm2, evalPV1Pure_zero, evalPV1Pure_onePV1] at hL ⊢
        by_cases hbr : evalPV1Pure isBridge (consEnv x (consEnv u ρ)) ≠ 0
        · simp only [ne_eq, hbr, not_false_eq_true, ite_true]
          conv_rhs => rw [hrepack]
          exact lexPackNat_lt_stage (by omega)
        · simp only [hbr, ite_false]
          have hP1L0 : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) = 0 := by
            simp only [evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp,
              hEnv1_2, hin_def, hbr, ite_false, ne_eq, Nat.one_ne_zero, not_false_eq_true,
              and_true] at hL
            by_cases h1 : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) = 0
            · exact h1
            · simp [h1] at hL; exact False.elim (hbr hL)
          have hdec := P₁.step_dec ρ u inn hin_le hP1L0
          simp only [evalPV1Pure_comp, hEnv1_2, hin_def]
          conv_rhs => rw [hrepack, hst1, hw0]
          exact lexPackNat_lt_inner (Nat.le_trans (bitLen_mono hin_le) (hM1_bl ρ u)) hdec
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst_eq, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_lexPackFn, hwm2, hmm2, hw2, evalPV1Pure_zero] at hL ⊢
        have hin_bl : bitLen inn ≤ bitLen mM :=
          bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt x (Nat.two_pow_pos _))
        by_cases hle2 : inn ≤ evalPV1Pure P₂.nodeBound (consEnv (pairNat w u) ρ)
        · have hchk : evalPV1Pure in2LeM2 (consEnv x (consEnv u ρ)) ≠ 0 := by
            simp [in2LeM2, hin2, evalPV1Pure_comp, hEnv2_1, hw_def, hle2]
          simp only [ne_eq, hchk, not_false_eq_true, ite_true]
          have hP2L0 : evalPV1Pure P₂.isLeaf (consEnv inn (consEnv (pairNat w u) ρ)) = 0 := by
            simp only [evalPV1Pure_andBoolFn, hchk, true_and, evalPV1Pure_comp, hEnv2_2,
              hin_def, hw_def] at hL
            by_cases h2 : evalPV1Pure P₂.isLeaf (consEnv inn (consEnv (pairNat w u) ρ)) = 0
            · exact h2
            · simp [h2] at hL; exact False.elim (hchk hL)
          have hdec := P₂.step_dec ρ (pairNat w u) inn hle2 hP2L0
          simp only [evalPV1Pure_comp, hEnv2_2, hin_def, hw_def]
          conv_rhs => rw [hrepack, hst_eq]
          exact lexPackNat_lt_inner hin_bl hdec
        · have hchk : ¬ (evalPV1Pure in2LeM2 (consEnv x (consEnv u ρ)) ≠ 0) := by
            simp [in2LeM2, hin2, evalPV1Pure_comp, hEnv2_1, hw_def, hle2]
          simp only [hchk, ite_false, evalPV1Pure_predFn, hin2]
          conv_rhs => rw [hrepack, hst_eq]
          exact lexPackNat_lt_inner hin_bl (by omega)
    col_mono := fun ρ u x y hx hL hC => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask1 (consEnv u ρ)
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask1 (consEnv u ρ) = wM := rfl
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) = inn := rfl
      have hw_def : (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
          2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ)) = w := rfl
      have hin_m : x % 2 ^ bitLen mM = inn := rfl
      have hw_m : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = w := rfl
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure P₁.nodeBound (consEnv u ρ)) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ u) hx
      have hst2 : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := by
        simp [st2, wMask2, mMask2, st, wM, mM]
      have hst_def : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
      have hst3 : ∀ z, evalPV1Pure st3 (consEnv y (consEnv z (consEnv u ρ))) =
          (z / 2 ^ bitLen mM) / 2 ^ bitLen wM := by
        intro z; simp [st3, wMask3, mMask3, wM, mM]
      have hw2 : evalPV1Pure w2 (consEnv x (consEnv u ρ)) = w := by
        simp [w2, wMask2, mMask2, w, wM, mM]
      have hin2 : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := by
        simp [in2, mMask2, inn, mM]
      have hwm2 : evalPV1Pure wMask2 (consEnv x (consEnv u ρ)) = wM := rfl
      have hmm2 : evalPV1Pure mMask2 (consEnv x (consEnv u ρ)) = mM := rfl
      have hc1_3 : ∀ z, evalPV1Pure c1_3 (consEnv y (consEnv z (consEnv u ρ))) =
          evalPV1Pure P₁.colorBound (consEnv u ρ) := fun _ => rfl
      rcases htri with ⟨hst1, hw0, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst3, hst_def, ne_eq, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_lexPackFn, hwm2, hmm2, evalPV1Pure_zero, evalPV1Pure_onePV1] at hL hC ⊢
        by_cases hbr : evalPV1Pure isBridge (consEnv x (consEnv u ρ)) ≠ 0
        · simp only [ne_eq, hbr, not_false_eq_true, ite_true] at hC
          have hbr_parts : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) ≠ 0 ∧
              evalPV1Pure P₁.leafKind (consEnv inn (consEnv u ρ)) ≠ 0 ∧
              evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ)) = 0 := by
            simp only [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
              evalPV1Pure_comp, hEnv1_2, hin_def] at hbr
            refine ⟨?_, ?_, ?_⟩
            · intro h; simp [h] at hbr
            · intro h; simp [h] at hbr
            · by_cases h : evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ)) = 0
              · exact h
              · simp [h] at hbr
          obtain ⟨hs_lt, hwb, hcex⟩ := P₁.delta_ok ρ u inn hin_le hbr_parts.1 hbr_parts.2.1
          let Δ' : List (BussForm ctx) := A :: Δ
          have h0eq : Δ'[evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ))]'hs_lt = A := by
            simp [Δ', hbr_parts.2.2]
          rw [h0eq] at hwb
          let wB := evalPV1Pure P₁.leafWit (consEnv inn (consEnv u ρ))
          have hwB_ev : evalPV1Pure wBridge (consEnv x (consEnv u ρ)) = wB := by
            simp [wBridge, evalPV1Pure_comp, hEnv1_2, hin_def, wB]
          have hm2B_ev : evalPV1Pure m2Bridge (consEnv x (consEnv u ρ)) =
              evalPV1Pure P₂.nodeBound (consEnv (pairNat wB u) ρ) := by
            simp only [m2Bridge, evalPV1Pure_comp]
            congr 1; funext i; cases i using Fin.cases with
            | zero => simp [evalPV1Pure_pairFn, hwB_ev]
            | succ _ => rfl
          have hwB_bl : bitLen wB ≤ bitLen wM :=
            Nat.le_trans hwb (polyBound_le_bitLen_loc (s2WitPoly A) ρ)
          have hm2B_bl : bitLen (evalPV1Pure P₂.nodeBound (consEnv (pairNat wB u) ρ)) ≤ bitLen mM :=
            hM2_bl ρ u wB hwB_bl
          rw [hwB_ev, hm2B_ev] at hC
          obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 0) hwB_bl hm2B_bl
          simp only [hu3, ne_eq, not_true_eq_false, ite_false] at hC
          have hin3_ev : evalPV1Pure in3 (consEnv y (consEnv (lexPackNat wM mM 0 wB
              (evalPV1Pure P₂.nodeBound (consEnv (pairNat wB u) ρ))) (consEnv u ρ))) =
              evalPV1Pure P₂.nodeBound (consEnv (pairNat wB u) ρ) := by
            simp only [in3, mMask3, evalPV1Pure_lexInnerFn, evalPV1Pure_proj, consEnv_one,
              evalPV1Pure_comp_shift2, hmM]; exact hu1
          have hchk3 : evalPV1Pure in3LeM2 (consEnv y (consEnv (lexPackNat wM mM 0 wB
              (evalPV1Pure P₂.nodeBound (consEnv (pairNat wB u) ρ))) (consEnv u ρ))) ≠ 0 := by
            simp only [in3LeM2, evalPV1Pure_leBFn, hin3_ev, evalPV1Pure_comp, hEnv2_1_3,
              hmM, hwM, hu2]
            simp
          simp only [colSt0, evalPV1Pure_iteFn, ne_eq, hchk3, not_false_eq_true, ite_true,
            evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
            consEnv_zero, c2_3, evalPV1Pure_comp, hEnv2_1_3, hEnv2_3, hmM, hwM, hu1, hu2,
            hGam3] at hC
          simp only [colSt1, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
            evalPV1Pure_proj, consEnv_zero, hc1_3, evalPV1Pure_comp, hEnv1_3, hin_def, hGam3]
          cases hgy : allΓCexBool Γ ρ u y with
          | true => simp
          | false =>
              simp only [hgy, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false,
                or_false] at hC
              by_cases hle2 : y ≤ evalPV1Pure P₂.colorBound (consEnv (pairNat wB u) ρ)
              · simp only [hle2, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                  true_and] at hC
                have hpc2 : evalPV1Pure P₂.hasColor (consEnv y (consEnv
                    (evalPV1Pure P₂.nodeBound (consEnv (pairNat wB u) ρ))
                    (consEnv (pairNat wB u) ρ))) ≠ 0 := by
                  intro hz; simp [hz] at hC
                have hroot := P₂.root_ub ρ (pairNat wB u) y hle2 hpc2
                simp only [allΓCexBool, fstNat_pairNat, sndNat_pairNat, hgy, Bool.or_false] at hroot
                have hcex0 := hcex y
                rw [h0eq] at hcex0
                obtain ⟨hle1, hpc1⟩ := hcex0 hroot
                simp [hle1, hpc1]
              · simp [hle2] at hC
        · simp only [hbr, ite_false] at hC
          have hP1L0 : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) = 0 := by
            simp only [evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp,
              hEnv1_2, hin_def, hbr, ite_false, ne_eq, Nat.one_ne_zero, not_false_eq_true,
              and_true] at hL
            by_cases h1 : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) = 0
            · exact h1
            · simp [h1] at hL; exact False.elim (hbr hL)
          have hdec := P₁.step_dec ρ u inn hin_le hP1L0
          have hnxt_bl : bitLen (evalPV1Pure P₁.next (consEnv inn (consEnv u ρ))) ≤ bitLen mM :=
            Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hin_le)) (hM1_bl ρ u)
          simp only [evalPV1Pure_comp, hEnv1_2, hin_def] at hC
          obtain ⟨hu1, _, hu3⟩ :=
            lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 1)
              (by rw [bitLen_zero]; exact Nat.zero_le _) hnxt_bl
          simp only [hu3, ne_eq, Nat.one_ne_zero, not_false_eq_true, ite_true, colSt1,
            evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
            consEnv_zero, hc1_3, evalPV1Pure_comp, hEnv1_3, hmM, hwM, hu1, hin_def, hin_m, hGam3] at hC ⊢
          cases hgy : allΓCexBool Γ ρ u y with
          | true => simp
          | false =>
              simp only [hgy, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false,
                or_false] at hC ⊢
              by_cases hle1 : y ≤ evalPV1Pure P₁.colorBound (consEnv u ρ)
              · simp only [hle1, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                  true_and] at hC ⊢
                have hpn : evalPV1Pure P₁.hasColor (consEnv y (consEnv
                    (evalPV1Pure P₁.next (consEnv inn (consEnv u ρ))) (consEnv u ρ))) ≠ 0 := by
                  intro hz; simp [hz] at hC
                have hpm := P₁.col_mono ρ u inn y hin_le hP1L0 hpn
                simp [hpm]
              · simp [hle1] at hC
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst3, hst_def, hst_eq, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_lexPackFn, hwm2, hmm2, hw2, evalPV1Pure_zero] at hL hC ⊢
        by_cases hle2 : inn ≤ evalPV1Pure P₂.nodeBound (consEnv (pairNat w u) ρ)
        · have hchk2 : evalPV1Pure in2LeM2 (consEnv x (consEnv u ρ)) ≠ 0 := by
            simp [in2LeM2, hin2, evalPV1Pure_comp, hEnv2_1, hw_def, hle2]
          have hchk3_x : evalPV1Pure in3LeM2 (consEnv y (consEnv x (consEnv u ρ))) ≠ 0 := by
            simp [in3LeM2, in3, mMask3, evalPV1Pure_comp, hEnv2_1_3, hin_def, hw_def, hle2]
          simp only [ne_eq, hchk2, not_false_eq_true, ite_true] at hC
          have hP2L0 : evalPV1Pure P₂.isLeaf (consEnv inn (consEnv (pairNat w u) ρ)) = 0 := by
            simp only [evalPV1Pure_andBoolFn, hchk2, true_and, evalPV1Pure_comp, hEnv2_2,
              hin_def, hw_def] at hL
            by_cases h2 : evalPV1Pure P₂.isLeaf (consEnv inn (consEnv (pairNat w u) ρ)) = 0
            · exact h2
            · simp [h2] at hL; exact False.elim (hchk2 hL)
          have hdec := P₂.step_dec ρ (pairNat w u) inn hle2 hP2L0
          have hw_bl : bitLen w ≤ bitLen wM :=
            bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
          have hnxt_bl : bitLen (evalPV1Pure P₂.next (consEnv inn (consEnv (pairNat w u) ρ))) ≤
              bitLen mM :=
            Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hle2)) (hM2_bl ρ u w hw_bl)
          simp only [evalPV1Pure_comp, hEnv2_2, hin_def, hw_def] at hC
          obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 0) hw_bl hnxt_bl
          have hchk3_nxt : evalPV1Pure in3LeM2 (consEnv y (consEnv (lexPackNat wM mM 0 w
              (evalPV1Pure P₂.next (consEnv inn (consEnv (pairNat w u) ρ)))) (consEnv u ρ))) ≠ 0 := by
            have hin3_n : evalPV1Pure in3 (consEnv y (consEnv (lexPackNat wM mM 0 w
                (evalPV1Pure P₂.next (consEnv inn (consEnv (pairNat w u) ρ)))) (consEnv u ρ))) =
                evalPV1Pure P₂.next (consEnv inn (consEnv (pairNat w u) ρ)) := by
              simp only [in3, mMask3, evalPV1Pure_lexInnerFn, evalPV1Pure_proj, consEnv_one,
                evalPV1Pure_comp_shift2, hmM]; exact hu1
            simp only [in3LeM2, evalPV1Pure_leBFn, hin3_n, evalPV1Pure_comp, hEnv2_1_3,
              hmM, hwM, hu2]
            have hle_n : evalPV1Pure P₂.next (consEnv inn (consEnv (pairNat w u) ρ)) ≤
                evalPV1Pure P₂.nodeBound (consEnv (pairNat w u) ρ) :=
              Nat.le_trans (Nat.le_of_lt hdec) hle2
            simp [hle_n]
          simp only [hu3, ne_eq, not_true_eq_false, ite_false, colSt0, evalPV1Pure_iteFn,
            ne_eq, hchk3_nxt, hchk3_x, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn,
            evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero,
            c2_3, evalPV1Pure_comp, hEnv2_1_3, hEnv2_3, hmM, hwM, hu1, hu2, hin_def, hw_def,
            hin_m, hw_m, hGam3] at hC ⊢
          cases hgy : allΓCexBool Γ ρ u y with
          | true => simp
          | false =>
              simp only [hgy, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false,
                or_false] at hC ⊢
              by_cases hlc : y ≤ evalPV1Pure P₂.colorBound (consEnv (pairNat w u) ρ)
              · simp only [hlc, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                  true_and] at hC ⊢
                have hpn : evalPV1Pure P₂.hasColor (consEnv y (consEnv
                    (evalPV1Pure P₂.next (consEnv inn (consEnv (pairNat w u) ρ)))
                    (consEnv (pairNat w u) ρ))) ≠ 0 := by
                  intro hz; simp [hz] at hC
                have hpm := P₂.col_mono ρ (pairNat w u) inn y hle2 hP2L0 hpn
                simp [hpm]
              · simp [hlc] at hC
        · have hchk3_x : ¬ (evalPV1Pure in3LeM2 (consEnv y (consEnv x (consEnv u ρ))) ≠ 0) := by
            simp [in3LeM2, in3, mMask3, evalPV1Pure_comp, hEnv2_1_3, hin_def, hw_def, hle2]
          simp only [colSt0, evalPV1Pure_iteFn, hchk3_x, ite_false, evalPV1Pure_onePV1]
          exact Nat.one_ne_zero
    root_ub := fun ρ u y _ hC => by
      let wM := evalPV1Pure wMask1 (consEnv u ρ)
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask1 (consEnv u ρ) = wM := rfl
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hC
      obtain ⟨hu1, _, hu3⟩ :=
        lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 1)
          (by rw [bitLen_zero]; exact Nat.zero_le _) (hM1_bl ρ u)
      have hst3 : evalPV1Pure st3 (consEnv y (consEnv (lexPackNat wM mM 1 0
          (evalPV1Pure P₁.nodeBound (consEnv u ρ))) (consEnv u ρ))) = 1 := by
        simp only [st3, wMask3, mMask3, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_one,
          evalPV1Pure_comp_shift2, hmM, hwM]; exact hu3
      have hc1_3 : evalPV1Pure c1_3 (consEnv y (consEnv (lexPackNat wM mM 1 0
          (evalPV1Pure P₁.nodeBound (consEnv u ρ))) (consEnv u ρ))) =
          evalPV1Pure P₁.colorBound (consEnv u ρ) := rfl
      simp only [evalPV1Pure_iteFn, hst3, ne_eq, Nat.one_ne_zero, not_false_eq_true, ite_true,
        colSt1, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
        consEnv_zero, hc1_3, evalPV1Pure_comp, hEnv1_3, hmM, hwM, hu1, hGam3] at hC
      cases hgy : allΓCexBool Γ ρ u y with
      | true => rfl
      | false =>
          simp only [hgy, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, or_false] at hC
          by_cases hle1 : y ≤ evalPV1Pure P₁.colorBound (consEnv u ρ)
          · simp only [hle1, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and] at hC
            have hpr : evalPV1Pure P₁.hasColor (consEnv y (consEnv
                (evalPV1Pure P₁.nodeBound (consEnv u ρ)) (consEnv u ρ))) ≠ 0 := by
              intro hz; simp [hz] at hC
            have hbad := P₁.root_ub ρ u y hle1 hpr
            rw [hbad] at hgy; cases hgy
          · simp [hle1] at hC
    helper_ok := fun ρ u x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask1 (consEnv u ρ)
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) = inn := rfl
      have hw_def : (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
          2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ)) = w := rfl
      have hin_m : x % 2 ^ bitLen mM = inn := rfl
      have hw_m : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = w := rfl
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure P₁.nodeBound (consEnv u ρ)) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ u) hx
      have hst2 : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := by
        simp [st2, wMask2, mMask2, st, wM, mM]
      have hst3 : ∀ y, evalPV1Pure st3 (consEnv y (consEnv x (consEnv u ρ))) = st := by
        intro y; simp [st3, wMask3, mMask3, st, wM, mM]
      rcases htri with ⟨hst1, _, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst3, ne_eq, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnv1_2, hin_def, evalPV1Pure_maxFn] at hL hK ⊢
        have hP1L : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) ≠ 0 := by
          intro hz; simp [hz] at hL
        obtain ⟨hle1, hpc1⟩ := P₁.helper_ok ρ u inn hin_le hP1L hK
        refine ⟨Nat.le_trans hle1 (Nat.le_max_left _ _), ?_⟩
        simp only [colSt1, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
          evalPV1Pure_proj, consEnv_zero, c1_3, evalPV1Pure_comp, evalPV1Pure_comp_shift2,
          hEnv1_3, hin_def]
        simp [hle1, hpc1]
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst3, hst_eq, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnv2_2, hin_def, hw_def,
          evalPV1Pure_maxFn] at hL hK ⊢
        have hle2 : inn ≤ evalPV1Pure P₂.nodeBound (consEnv (pairNat w u) ρ) := by
          by_cases h : inn ≤ evalPV1Pure P₂.nodeBound (consEnv (pairNat w u) ρ)
          · exact h
          · simp [in2LeM2, in2, mMask2, evalPV1Pure_comp, hEnv2_1, hin_def, hw_def, h] at hL
        have hP2L : evalPV1Pure P₂.isLeaf (consEnv inn (consEnv (pairNat w u) ρ)) ≠ 0 := by
          intro hz; simp [hz] at hL
        have hw_bl : bitLen w ≤ bitLen wM :=
          bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
        obtain ⟨hleC2, hpc2⟩ := P₂.helper_ok ρ (pairNat w u) inn hle2 hP2L hK
        have hchk3 : evalPV1Pure in3LeM2 (consEnv (evalPV1Pure P₂.helperCol
            (consEnv inn (consEnv (pairNat w u) ρ))) (consEnv x (consEnv u ρ))) ≠ 0 := by
          simp [in3LeM2, in3, mMask3, evalPV1Pure_comp, hEnv2_1_3, hin_def, hw_def, hle2]
        refine ⟨Nat.le_trans (Nat.le_trans hleC2 (hC2_le ρ u w hw_bl)) (Nat.le_max_right _ _), ?_⟩
        simp only [colSt0, evalPV1Pure_iteFn, ne_eq, hchk3, not_false_eq_true, ite_true,
          evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
          consEnv_zero, c2_3, evalPV1Pure_comp, hEnv2_1_3, hEnv2_3, hin_def, hw_def]
        simp [hleC2, hpc2]
    delta_ok := fun ρ u x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask1 (consEnv u ρ)
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) = inn := rfl
      have hw_def : (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
          2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ)) = w := rfl
      have hin_m : x % 2 ^ bitLen mM = inn := rfl
      have hw_m : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = w := rfl
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure P₁.nodeBound (consEnv u ρ)) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ u) hx
      have hst2 : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := by
        simp [st2, wMask2, mMask2, st, wM, mM]
      have hst3 : ∀ y, evalPV1Pure st3 (consEnv y (consEnv x (consEnv u ρ))) = st := by
        intro y; simp [st3, wMask3, mMask3, st, wM, mM]
      rcases htri with ⟨hst1, _, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst3, ne_eq, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_predFn, evalPV1Pure_comp,
          hEnv1_2, hin_def, evalPV1Pure_maxFn] at hL hK ⊢
        have hP1L : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) ≠ 0 := by
          intro hz; simp [hz] at hL
        have hnot_br : evalPV1Pure isBridge (consEnv x (consEnv u ρ)) = 0 := by
          by_cases h : evalPV1Pure isBridge (consEnv x (consEnv u ρ)) = 0
          · exact h
          · simp [h] at hL
        have hidx_ne : evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ)) ≠ 0 := by
          intro hz
          have hbr1 : evalPV1Pure isBridge (consEnv x (consEnv u ρ)) = 1 := by
            simp [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
              evalPV1Pure_comp, hEnv1_2, hin_def, hP1L, hK, hz]
          omega
        obtain ⟨hs, hwb, hcex⟩ := P₁.delta_ok ρ u inn hin_le hP1L hK
        have hs' : evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ)) - 1 < Δ.length := by
          simp only [List.length_cons] at hs; omega
        let Δ' : List (BussForm ctx) := A :: Δ
        have hget : Δ'[evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ))]'hs =
            Δ[evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ)) - 1]'hs' := by
          revert hs hs'
          cases hidx : evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ)) with
          | zero => exact False.elim (hidx_ne hidx)
          | succ k => intro _ _; simp [Δ']
        refine ⟨hs', by rw [← hget]; exact hwb, fun y hy => ?_⟩
        rw [← hget] at hy
        obtain ⟨hle1, hpc1⟩ := hcex y hy
        refine ⟨Nat.le_trans hle1 (Nat.le_max_left _ _), ?_⟩
        simp only [colSt1, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
          evalPV1Pure_proj, consEnv_zero, c1_3, evalPV1Pure_comp, evalPV1Pure_comp_shift2,
          hEnv1_3, hin_def]
        simp [hle1, hpc1]
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst3, hst_eq, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnv2_2, hin_def, hw_def,
          evalPV1Pure_maxFn] at hL hK ⊢
        have hle2 : inn ≤ evalPV1Pure P₂.nodeBound (consEnv (pairNat w u) ρ) := by
          by_cases h : inn ≤ evalPV1Pure P₂.nodeBound (consEnv (pairNat w u) ρ)
          · exact h
          · simp [in2LeM2, in2, mMask2, evalPV1Pure_comp, hEnv2_1, hin_def, hw_def, h] at hL
        have hP2L : evalPV1Pure P₂.isLeaf (consEnv inn (consEnv (pairNat w u) ρ)) ≠ 0 := by
          intro hz; simp [hz] at hL
        have hw_bl : bitLen w ≤ bitLen wM :=
          bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
        obtain ⟨hs, hwb, hcex⟩ := P₂.delta_ok ρ (pairNat w u) inn hle2 hP2L hK
        refine ⟨hs, hwb, fun y hy => ?_⟩
        obtain ⟨hleC2, hpc2⟩ := hcex y hy
        have hchk3 : evalPV1Pure in3LeM2 (consEnv y (consEnv x (consEnv u ρ))) ≠ 0 := by
          simp [in3LeM2, in3, mMask3, evalPV1Pure_comp, hEnv2_1_3, hin_def, hw_def, hle2]
        refine ⟨Nat.le_trans (Nat.le_trans hleC2 (hC2_le ρ u w hw_bl)) (Nat.le_max_right _ _), ?_⟩
        simp only [colSt0, evalPV1Pure_iteFn, ne_eq, hchk3, not_false_eq_true, ite_true,
          evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
          consEnv_zero, c2_3, evalPV1Pure_comp, hEnv2_1_3, hEnv2_3, hin_def, hw_def]
        simp [hleC2, hpc2] }

/-- Combinator 7 (`conjR`): 2-stage lexicographic conjunction introduction taking
`P₁ : SeqCPLS Γ (A :: Δ)` (Stage 1) and `P₂ : SeqCPLS Γ (B :: Δ)` (Stage 0) to
`SeqCPLS Γ (.conj A B :: Δ)`, trimming `wA` via `trimS2Wit A` on Stage 0. -/
def scplsConjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {A B : BussForm ctx}
    (hΓ : AllSigmaKb 2 Γ) (hA : IsSigma2b A = true)
    (P₁ : SeqCPLS Γ (A :: Δ)) (P₂ : SeqCPLS Γ (B :: Δ)) :
    SeqCPLS Γ (.conj A B :: Δ) :=
  let wMask1 : PV1Func false (ctx + 1) :=
    .comp (polyBoundFunc (b := false) ctx (s2WitPoly A)) (fun i => .proj i.succ)
  let mMask1 : PV1Func false (ctx + 1) := maxFn P₁.nodeBound P₂.nodeBound
  let cA1 : PV1Func false (ctx + 1) :=
    .comp (polyBoundFunc (b := false) ctx (s2CexPoly A)) (fun i => .proj i.succ)
  let wMask2 : PV1Func false (ctx + 2) := .comp wMask1 (fun i => .proj i.succ)
  let mMask2 : PV1Func false (ctx + 2) := .comp mMask1 (fun i => .proj i.succ)
  let st2 : PV1Func false (ctx + 2) := lexStageFn wMask2 mMask2 (.proj 0)
  let w2 : PV1Func false (ctx + 2) := lexWitFn wMask2 mMask2 (.proj 0)
  let in2 : PV1Func false (ctx + 2) := lexInnerFn mMask2 (.proj 0)
  let envP2 : Fin (ctx + 2) → PV1Func false (ctx + 2) := Fin.cases in2 (fun i => .proj i.succ)
  let isBridge : PV1Func false (ctx + 2) :=
    andBoolFn (.comp P₁.isLeaf envP2)
      (andBoolFn (.comp P₁.leafKind envP2)
        (eqBFn (.comp P₁.leafIdx envP2) (.zero (ctx + 2))))
  let isBLeaf : PV1Func false (ctx + 2) :=
    andBoolFn (.comp P₂.leafKind envP2)
      (eqBFn (.comp P₂.leafIdx envP2) (.zero (ctx + 2)))
  let in2LeM2 : PV1Func false (ctx + 2) :=
    leBFn in2 (.comp P₂.nodeBound (fun i => .proj i.succ))
  let w2Trim : PV1Func false (ctx + 2) :=
    .comp (trimS2Wit A) (Fin.cases w2 (fun i => .proj i.succ.succ))
  let wMask3 : PV1Func false (ctx + 3) := .comp wMask1 (fun i => .proj i.succ.succ)
  let mMask3 : PV1Func false (ctx + 3) := .comp mMask1 (fun i => .proj i.succ.succ)
  let st3 : PV1Func false (ctx + 3) := lexStageFn wMask3 mMask3 (.proj 1)
  let w3 : PV1Func false (ctx + 3) := lexWitFn wMask3 mMask3 (.proj 1)
  let in3 : PV1Func false (ctx + 3) := lexInnerFn mMask3 (.proj 1)
  let envP3 : Fin (ctx + 3) → PV1Func false (ctx + 3) :=
    Fin.cases (.proj 0) (Fin.cases in3 (fun i => .proj i.succ.succ))
  let c1_3 : PV1Func false (ctx + 3) := .comp P₁.colorBound (fun i => .proj i.succ.succ)
  let c2_3 : PV1Func false (ctx + 3) := .comp P₂.colorBound (fun i => .proj i.succ.succ)
  let in3LeM2 : PV1Func false (ctx + 3) :=
    leBFn in3 (.comp P₂.nodeBound (fun i => .proj i.succ.succ))
  let gam3 : PV1Func false (ctx + 3) :=
    .comp (allΓCexFn Γ) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
  let w3Trim : PV1Func false (ctx + 3) :=
    .comp (trimS2Wit A) (Fin.cases w3 (fun i => .proj i.succ.succ.succ))
  let aCex3 : PV1Func false (ctx + 3) :=
    .comp (s2CexFn A) (Fin.cases (.proj 0) (Fin.cases w3Trim (fun i => .proj i.succ.succ.succ)))
  let colSt1 : PV1Func false (ctx + 3) :=
    orBoolFn (andBoolFn (leBFn (.proj 0) c1_3) (.comp P₁.hasColor envP3)) gam3
  let colSt0 : PV1Func false (ctx + 3) :=
    iteFn in3LeM2
      (orBoolFn (orBoolFn (andBoolFn (leBFn (.proj 0) c2_3) (.comp P₂.hasColor envP3)) aCex3) gam3)
      (onePV1 (ctx + 3))
  have hM1_bl : ∀ ρ u,
      bitLen (evalPV1Pure P₁.nodeBound (consEnv u ρ)) ≤
        bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := fun ρ u => by
    simp only [mMask1, evalPV1Pure_maxFn]; exact bitLen_mono (Nat.le_max_left _ _)
  have hM2_bl : ∀ ρ u,
      bitLen (evalPV1Pure P₂.nodeBound (consEnv u ρ)) ≤
        bitLen (evalPV1Pure mMask1 (consEnv u ρ)) := fun ρ u => by
    simp only [mMask1, evalPV1Pure_maxFn]; exact bitLen_mono (Nat.le_max_right _ _)
  have hEnv2 : ∀ ρ u x,
      (fun i => evalPV1Pure (envP2 i) (consEnv x (consEnv u ρ))) =
        consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) (consEnv u ρ) := by
    intro ρ u x; funext i; cases i using Fin.cases with
    | zero => simp [envP2, in2, mMask2]
    | succ _ => rfl
  have hEnv3 : ∀ ρ u x y,
      (fun i => evalPV1Pure (envP3 i) (consEnv y (consEnv x (consEnv u ρ)))) =
        consEnv y (consEnv (x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) (consEnv u ρ)) := by
    intro ρ u x y; funext i; cases i using Fin.cases with
    | zero => rfl
    | succ q => cases q using Fin.cases with
      | zero => change evalPV1Pure in3 (consEnv y (consEnv x (consEnv u ρ))) = _; simp [in3, mMask3]
      | succ _ => rfl
  have hGam3 : ∀ ρ u x y,
      evalPV1Pure gam3 (consEnv y (consEnv x (consEnv u ρ))) =
        if allΓCexBool Γ ρ u y then 1 else 0 := by
    intro ρ u x y; simp only [gam3, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure (Fin.cases (.proj 0) (fun j => .proj j.succ.succ) i)
        (consEnv y (consEnv x (consEnv u ρ)))) = consEnv y (consEnv u ρ) := by
      funext i; cases i using Fin.cases <;> rfl
    rw [harg, evalPV1Pure_allΓCexFn Γ hΓ]
  have hTrim2 : ∀ ρ u x,
      evalPV1Pure w2Trim (consEnv x (consEnv u ρ)) =
        evalPV1Pure (trimS2Wit A)
          (consEnv ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
            2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ))) ρ) := by
    intro ρ u x; simp only [w2Trim, evalPV1Pure_comp]
    congr 1; funext i; cases i using Fin.cases with
    | zero => simp [w2, wMask2, mMask2]
    | succ _ => rfl
  have hACex3 : ∀ ρ u x y,
      evalPV1Pure aCex3 (consEnv y (consEnv x (consEnv u ρ))) =
        if s2CexBool ρ (evalPV1Pure (trimS2Wit A)
          (consEnv ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
            2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ))) ρ)) y A then 1 else 0 := by
    intro ρ u x y; simp only [aCex3, evalPV1Pure_comp]
    have harg : (fun i => evalPV1Pure
        (Fin.cases (.proj 0) (Fin.cases w3Trim (fun j => .proj j.succ.succ.succ)) i)
        (consEnv y (consEnv x (consEnv u ρ)))) =
        consEnv y (consEnv (evalPV1Pure (trimS2Wit A)
          (consEnv ((x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
            2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ))) ρ)) ρ) := by
      funext i; cases i using Fin.cases with
      | zero => rfl
      | succ q => cases q using Fin.cases with
        | zero =>
            simp only [Fin.cases_succ, Fin.cases_zero, w3Trim, evalPV1Pure_comp]
            congr 1; funext j; cases j using Fin.cases with
            | zero => simp [w3, wMask3, mMask3]
            | succ _ => rfl
        | succ _ => rfl
    rw [harg, evalPV1Pure_s2CexFn A hA]
  { nodeBound := lexPackFn wMask1 mMask1 (onePV1 (ctx + 1)) (.zero (ctx + 1)) P₁.nodeBound
    colorBound := maxFn (maxFn P₁.colorBound P₂.colorBound) cA1
    isLeaf := iteFn st2
      (andBoolFn (.comp P₁.isLeaf envP2) (notBoolFn isBridge))
      (andBoolFn in2LeM2 (.comp P₂.isLeaf envP2))
    next := iteFn st2
      (iteFn isBridge
        (lexPackFn wMask2 mMask2 (.zero (ctx + 2)) (.comp P₁.leafWit envP2)
          (.comp P₂.nodeBound (fun i => .proj i.succ)))
        (lexPackFn wMask2 mMask2 (onePV1 (ctx + 2)) (.zero (ctx + 2)) (.comp P₁.next envP2)))
      (iteFn in2LeM2
        (lexPackFn wMask2 mMask2 (.zero (ctx + 2)) w2 (.comp P₂.next envP2))
        (lexPackFn wMask2 mMask2 (.zero (ctx + 2)) w2 (predFn in2)))
    hasColor := iteFn st3 colSt1 colSt0
    leafKind := iteFn st2 (.comp P₁.leafKind envP2) (.comp P₂.leafKind envP2)
    helperCol := iteFn st2 (.comp P₁.helperCol envP2) (.comp P₂.helperCol envP2)
    leafIdx := iteFn st2 (.comp P₁.leafIdx envP2) (.comp P₂.leafIdx envP2)
    leafWit := iteFn st2 (.comp P₁.leafWit envP2)
      (iteFn isBLeaf (pairFn w2Trim (.comp P₂.leafWit envP2)) (.comp P₂.leafWit envP2))
    step_dec := fun ρ u x hx hL => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask1 (consEnv u ρ)
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) = inn := rfl
      have hrepack : x = lexPackNat wM mM st w inn := (lexPackNat_repack wM mM x).symm
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure P₁.nodeBound (consEnv u ρ)) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ u) hx
      have hst2 : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := by
        simp [st2, wMask2, mMask2, st, wM, mM]
      have hw2 : evalPV1Pure w2 (consEnv x (consEnv u ρ)) = w := by
        simp [w2, wMask2, mMask2, w, wM, mM]
      have hin2 : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := by
        simp [in2, mMask2, inn, mM]
      have hwm2 : evalPV1Pure wMask2 (consEnv x (consEnv u ρ)) = wM := rfl
      have hmm2 : evalPV1Pure mMask2 (consEnv x (consEnv u ρ)) = mM := rfl
      rcases htri with ⟨hst1, hw0, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, ne_eq, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_lexPackFn, hwm2, hmm2, evalPV1Pure_zero, evalPV1Pure_onePV1] at hL ⊢
        by_cases hbr : evalPV1Pure isBridge (consEnv x (consEnv u ρ)) ≠ 0
        · simp only [ne_eq, hbr, not_false_eq_true, ite_true]
          conv_rhs => rw [hrepack]
          exact lexPackNat_lt_stage (by omega)
        · simp only [hbr, ite_false]
          have hP1L0 : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) = 0 := by
            simp only [evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp,
              hEnv2, hin_def, hbr, ite_false, ne_eq, Nat.one_ne_zero, not_false_eq_true,
              and_true] at hL
            by_cases h1 : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) = 0
            · exact h1
            · simp [h1] at hL; exact False.elim (hbr hL)
          have hdec := P₁.step_dec ρ u inn hin_le hP1L0
          simp only [evalPV1Pure_comp, hEnv2, hin_def]
          conv_rhs => rw [hrepack, hst1, hw0]
          exact lexPackNat_lt_inner (Nat.le_trans (bitLen_mono hin_le) (hM1_bl ρ u)) hdec
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst_eq, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_lexPackFn, hwm2, hmm2, hw2, evalPV1Pure_zero] at hL ⊢
        have hin_bl : bitLen inn ≤ bitLen mM :=
          bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt x (Nat.two_pow_pos _))
        by_cases hle2 : inn ≤ evalPV1Pure P₂.nodeBound (consEnv u ρ)
        · have hchk : evalPV1Pure in2LeM2 (consEnv x (consEnv u ρ)) ≠ 0 := by
            simp [in2LeM2, hin2, evalPV1Pure_comp_shift1, hle2]
          simp only [ne_eq, hchk, not_false_eq_true, ite_true]
          have hP2L0 : evalPV1Pure P₂.isLeaf (consEnv inn (consEnv u ρ)) = 0 := by
            simp only [evalPV1Pure_andBoolFn, hchk, true_and, evalPV1Pure_comp, hEnv2,
              hin_def] at hL
            by_cases h2 : evalPV1Pure P₂.isLeaf (consEnv inn (consEnv u ρ)) = 0
            · exact h2
            · simp [h2] at hL; exact False.elim (hchk hL)
          have hdec := P₂.step_dec ρ u inn hle2 hP2L0
          simp only [evalPV1Pure_comp, hEnv2, hin_def]
          conv_rhs => rw [hrepack, hst_eq]
          exact lexPackNat_lt_inner hin_bl hdec
        · have hchk : ¬ (evalPV1Pure in2LeM2 (consEnv x (consEnv u ρ)) ≠ 0) := by
            simp [in2LeM2, hin2, evalPV1Pure_comp_shift1, hle2]
          simp only [hchk, ite_false, evalPV1Pure_predFn, hin2]
          conv_rhs => rw [hrepack, hst_eq]
          exact lexPackNat_lt_inner hin_bl (by omega)
    col_mono := fun ρ u x y hx hL hC => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask1 (consEnv u ρ)
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask1 (consEnv u ρ) = wM := rfl
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) = inn := rfl
      have hw_def : (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
          2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ)) = w := rfl
      have hin_m : x % 2 ^ bitLen mM = inn := rfl
      have hw_m : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = w := rfl
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure P₁.nodeBound (consEnv u ρ)) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ u) hx
      have hst2 : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := by
        simp [st2, wMask2, mMask2, st, wM, mM]
      have hst_def : (x / 2 ^ bitLen mM) / 2 ^ bitLen wM = st := rfl
      have hst3 : ∀ z, evalPV1Pure st3 (consEnv y (consEnv z (consEnv u ρ))) =
          (z / 2 ^ bitLen mM) / 2 ^ bitLen wM := by
        intro z; simp [st3, wMask3, mMask3, wM, mM]
      have hw2 : evalPV1Pure w2 (consEnv x (consEnv u ρ)) = w := by
        simp [w2, wMask2, mMask2, w, wM, mM]
      have hin2 : evalPV1Pure in2 (consEnv x (consEnv u ρ)) = inn := by
        simp [in2, mMask2, inn, mM]
      have hwm2 : evalPV1Pure wMask2 (consEnv x (consEnv u ρ)) = wM := rfl
      have hmm2 : evalPV1Pure mMask2 (consEnv x (consEnv u ρ)) = mM := rfl
      have hc1_3 : ∀ z, evalPV1Pure c1_3 (consEnv y (consEnv z (consEnv u ρ))) =
          evalPV1Pure P₁.colorBound (consEnv u ρ) := fun _ => rfl
      have hc2_3 : ∀ z, evalPV1Pure c2_3 (consEnv y (consEnv z (consEnv u ρ))) =
          evalPV1Pure P₂.colorBound (consEnv u ρ) := fun _ => rfl
      rcases htri with ⟨hst1, hw0, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst3, hst_def, ne_eq, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_lexPackFn, hwm2, hmm2, evalPV1Pure_zero, evalPV1Pure_onePV1] at hL hC ⊢
        by_cases hbr : evalPV1Pure isBridge (consEnv x (consEnv u ρ)) ≠ 0
        · simp only [ne_eq, hbr, not_false_eq_true, ite_true] at hC
          have hbr_parts : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) ≠ 0 ∧
              evalPV1Pure P₁.leafKind (consEnv inn (consEnv u ρ)) ≠ 0 ∧
              evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ)) = 0 := by
            simp only [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
              evalPV1Pure_comp, hEnv2, hin_def] at hbr
            refine ⟨?_, ?_, ?_⟩
            · intro h; simp [h] at hbr
            · intro h; simp [h] at hbr
            · by_cases h : evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ)) = 0
              · exact h
              · simp [h] at hbr
          obtain ⟨hs_lt, hwb, hcex⟩ := P₁.delta_ok ρ u inn hin_le hbr_parts.1 hbr_parts.2.1
          let Δ' : List (BussForm ctx) := A :: Δ
          have h0eq : Δ'[evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ))]'hs_lt = A := by
            simp [Δ', hbr_parts.2.2]
          rw [h0eq] at hwb
          let wB := evalPV1Pure P₁.leafWit (consEnv inn (consEnv u ρ))
          have hwB_def : evalPV1Pure P₁.leafWit (consEnv inn (consEnv u ρ)) = wB := rfl
          have hwB_bl : bitLen wB ≤ bitLen wM :=
            Nat.le_trans hwb (polyBound_le_bitLen_loc (s2WitPoly A) ρ)
          have hm2_ev : evalPV1Pure (.comp P₂.nodeBound (fun i => .proj i.succ))
              (consEnv x (consEnv u ρ)) = evalPV1Pure P₂.nodeBound (consEnv u ρ) := rfl
          rw [hm2_ev] at hC
          simp only [evalPV1Pure_comp, hEnv2, hin_def, hwB_def] at hC
          obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 0) hwB_bl (hM2_bl ρ u)
          have hchk3 : evalPV1Pure in3LeM2 (consEnv y (consEnv (lexPackNat wM mM 0 wB
              (evalPV1Pure P₂.nodeBound (consEnv u ρ))) (consEnv u ρ))) ≠ 0 := by
            simp only [in3LeM2, evalPV1Pure_leBFn, in3, mMask3, evalPV1Pure_lexInnerFn,
              evalPV1Pure_proj, consEnv_one, evalPV1Pure_comp_shift2, hmM, hu1]
            simp
          simp only [hu3, ne_eq, not_true_eq_false, ite_false, colSt0, evalPV1Pure_iteFn,
            ne_eq, hchk3, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn,
            evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero, hc2_3, evalPV1Pure_comp,
            hEnv3, hmM, hwM, hu1, hACex3, hu2, hGam3] at hC
          simp only [colSt1, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
            evalPV1Pure_proj, consEnv_zero, hc1_3, evalPV1Pure_comp, hEnv3, hin_def, hGam3]
          cases hgy : allΓCexBool Γ ρ u y with
          | true => simp
          | false =>
              simp only [hgy, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false,
                or_false] at hC
              cases ha : s2CexBool ρ (evalPV1Pure (trimS2Wit A) (consEnv wB ρ)) y A with
              | true =>
                  have ha_raw := (trimS2Wit_spec A ρ wB hA).2 y ha
                  have hcex0 := hcex y
                  rw [h0eq] at hcex0
                  obtain ⟨hle1, hpc1⟩ := hcex0 ha_raw
                  simp [hle1, hpc1]
              | false =>
                  simp only [ha, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false,
                    or_false] at hC
                  by_cases hle2 : y ≤ evalPV1Pure P₂.colorBound (consEnv u ρ)
                  · simp only [hle2, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                      true_and] at hC
                    have hpr : evalPV1Pure P₂.hasColor (consEnv y (consEnv
                        (evalPV1Pure P₂.nodeBound (consEnv u ρ)) (consEnv u ρ))) ≠ 0 := by
                      intro hz; simp [hz] at hC
                    have hbad := P₂.root_ub ρ u y hle2 hpr
                    rw [hbad] at hgy; cases hgy
                  · simp [hle2] at hC
        · simp only [hbr, ite_false] at hC
          have hP1L0 : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) = 0 := by
            simp only [evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp,
              hEnv2, hin_def, hbr, ite_false, ne_eq, Nat.one_ne_zero, not_false_eq_true,
              and_true] at hL
            by_cases h1 : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) = 0
            · exact h1
            · simp [h1] at hL; exact False.elim (hbr hL)
          have hdec := P₁.step_dec ρ u inn hin_le hP1L0
          have hnxt_bl : bitLen (evalPV1Pure P₁.next (consEnv inn (consEnv u ρ))) ≤ bitLen mM :=
            Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hin_le)) (hM1_bl ρ u)
          simp only [evalPV1Pure_comp, hEnv2, hin_def] at hC
          obtain ⟨hu1, _, hu3⟩ :=
            lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 1)
              (by rw [bitLen_zero]; exact Nat.zero_le _) hnxt_bl
          simp only [hu3, ne_eq, Nat.one_ne_zero, not_false_eq_true, ite_true, colSt1,
            evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
            consEnv_zero, hc1_3, evalPV1Pure_comp, hEnv3, hmM, hwM, hu1, hin_def, hin_m, hGam3] at hC ⊢
          cases hgy : allΓCexBool Γ ρ u y with
          | true => simp
          | false =>
              simp only [hgy, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false,
                or_false] at hC ⊢
              by_cases hle1 : y ≤ evalPV1Pure P₁.colorBound (consEnv u ρ)
              · simp only [hle1, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                  true_and] at hC ⊢
                have hpn : evalPV1Pure P₁.hasColor (consEnv y (consEnv
                    (evalPV1Pure P₁.next (consEnv inn (consEnv u ρ))) (consEnv u ρ))) ≠ 0 := by
                  intro hz; simp [hz] at hC
                have hpm := P₁.col_mono ρ u inn y hin_le hP1L0 hpn
                simp [hpm]
              · simp [hle1] at hC
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst3, hst_def, hst_eq, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_lexPackFn, hwm2, hmm2, hw2, evalPV1Pure_zero] at hL hC ⊢
        by_cases hle2 : inn ≤ evalPV1Pure P₂.nodeBound (consEnv u ρ)
        · have hchk2 : evalPV1Pure in2LeM2 (consEnv x (consEnv u ρ)) ≠ 0 := by
            simp [in2LeM2, hin2, evalPV1Pure_comp_shift1, hle2]
          have hchk3_x : evalPV1Pure in3LeM2 (consEnv y (consEnv x (consEnv u ρ))) ≠ 0 := by
            simp [in3LeM2, in3, mMask3, evalPV1Pure_comp_shift2, hin_def, hle2]
          simp only [ne_eq, hchk2, not_false_eq_true, ite_true] at hC
          have hP2L0 : evalPV1Pure P₂.isLeaf (consEnv inn (consEnv u ρ)) = 0 := by
            simp only [evalPV1Pure_andBoolFn, hchk2, true_and, evalPV1Pure_comp, hEnv2,
              hin_def] at hL
            by_cases h2 : evalPV1Pure P₂.isLeaf (consEnv inn (consEnv u ρ)) = 0
            · exact h2
            · simp [h2] at hL; exact False.elim (hchk2 hL)
          have hdec := P₂.step_dec ρ u inn hle2 hP2L0
          have hw_bl : bitLen w ≤ bitLen wM :=
            bitLen_le_iff_lt_two_pow.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
          have hnxt_bl : bitLen (evalPV1Pure P₂.next (consEnv inn (consEnv u ρ))) ≤ bitLen mM :=
            Nat.le_trans (bitLen_mono (Nat.le_trans (Nat.le_of_lt hdec) hle2)) (hM2_bl ρ u)
          simp only [evalPV1Pure_comp, hEnv2, hin_def] at hC
          obtain ⟨hu1, hu2, hu3⟩ := lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 0) hw_bl hnxt_bl
          have hchk3_nxt : evalPV1Pure in3LeM2 (consEnv y (consEnv (lexPackNat wM mM 0 w
              (evalPV1Pure P₂.next (consEnv inn (consEnv u ρ)))) (consEnv u ρ))) ≠ 0 := by
            simp only [in3LeM2, evalPV1Pure_leBFn, in3, mMask3, evalPV1Pure_lexInnerFn,
              evalPV1Pure_proj, consEnv_one, evalPV1Pure_comp_shift2, hmM, hu1]
            have hle_n : evalPV1Pure P₂.next (consEnv inn (consEnv u ρ)) ≤
                evalPV1Pure P₂.nodeBound (consEnv u ρ) :=
              Nat.le_trans (Nat.le_of_lt hdec) hle2
            simp [hle_n]
          simp only [hu3, ne_eq, not_true_eq_false, ite_false, colSt0, evalPV1Pure_iteFn,
            ne_eq, hchk3_nxt, hchk3_x, not_false_eq_true, ite_true, evalPV1Pure_orBoolFn,
            evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj, consEnv_zero,
            hc2_3, evalPV1Pure_comp, hEnv3, hmM, hwM, hu1, hACex3, hu2, hin_def, hw_def,
            hin_m, hw_m, hGam3] at hC ⊢
          cases hgy : allΓCexBool Γ ρ u y with
          | true => simp
          | false =>
              cases ha : s2CexBool ρ (evalPV1Pure (trimS2Wit A) (consEnv w ρ)) y A with
              | true => simp
              | false =>
                  simp only [hgy, ha, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false,
                    or_false] at hC ⊢
                  by_cases hlc : y ≤ evalPV1Pure P₂.colorBound (consEnv u ρ)
                  · simp only [hlc, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true,
                      true_and] at hC ⊢
                    have hpn : evalPV1Pure P₂.hasColor (consEnv y (consEnv
                        (evalPV1Pure P₂.next (consEnv inn (consEnv u ρ))) (consEnv u ρ))) ≠ 0 := by
                      intro hz; simp [hz] at hC
                    have hpm := P₂.col_mono ρ u inn y hle2 hP2L0 hpn
                    simp [hpm]
                  · simp [hlc] at hC
        · have hchk3_x : ¬ (evalPV1Pure in3LeM2 (consEnv y (consEnv x (consEnv u ρ))) ≠ 0) := by
            simp [in3LeM2, in3, mMask3, evalPV1Pure_comp_shift2, hin_def, hle2]
          simp only [colSt0, evalPV1Pure_iteFn, hchk3_x, ite_false, evalPV1Pure_onePV1]
          exact Nat.one_ne_zero
    root_ub := fun ρ u y _ hC => by
      let wM := evalPV1Pure wMask1 (consEnv u ρ)
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      have hmM : evalPV1Pure mMask1 (consEnv u ρ) = mM := rfl
      have hwM : evalPV1Pure wMask1 (consEnv u ρ) = wM := rfl
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hC
      obtain ⟨hu1, _, hu3⟩ :=
        lexPackNat_unpack (wMask := wM) (mMask := mM) (stage := 1)
          (by rw [bitLen_zero]; exact Nat.zero_le _) (hM1_bl ρ u)
      have hst3 : evalPV1Pure st3 (consEnv y (consEnv (lexPackNat wM mM 1 0
          (evalPV1Pure P₁.nodeBound (consEnv u ρ))) (consEnv u ρ))) = 1 := by
        simp only [st3, wMask3, mMask3, evalPV1Pure_lexStageFn, evalPV1Pure_proj, consEnv_one,
          evalPV1Pure_comp_shift2, hmM, hwM]; exact hu3
      have hc1_3 : evalPV1Pure c1_3 (consEnv y (consEnv (lexPackNat wM mM 1 0
          (evalPV1Pure P₁.nodeBound (consEnv u ρ))) (consEnv u ρ))) =
          evalPV1Pure P₁.colorBound (consEnv u ρ) := rfl
      simp only [evalPV1Pure_iteFn, hst3, ne_eq, Nat.one_ne_zero, not_false_eq_true, ite_true,
        colSt1, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
        consEnv_zero, hc1_3, evalPV1Pure_comp, hEnv3, hmM, hwM, hu1, hGam3] at hC
      cases hgy : allΓCexBool Γ ρ u y with
      | true => rfl
      | false =>
          simp only [hgy, Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false, or_false] at hC
          by_cases hle1 : y ≤ evalPV1Pure P₁.colorBound (consEnv u ρ)
          · simp only [hle1, ite_true, ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and] at hC
            have hpr : evalPV1Pure P₁.hasColor (consEnv y (consEnv
                (evalPV1Pure P₁.nodeBound (consEnv u ρ)) (consEnv u ρ))) ≠ 0 := by
              intro hz; simp [hz] at hC
            have hbad := P₁.root_ub ρ u y hle1 hpr
            rw [hbad] at hgy; cases hgy
          · simp [hle1] at hC
    helper_ok := fun ρ u x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask1 (consEnv u ρ)
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) = inn := rfl
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure P₁.nodeBound (consEnv u ρ)) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ u) hx
      have hst2 : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := by
        simp [st2, wMask2, mMask2, st, wM, mM]
      have hst3 : ∀ y, evalPV1Pure st3 (consEnv y (consEnv x (consEnv u ρ))) = st := by
        intro y; simp [st3, wMask3, mMask3, st, wM, mM]
      rcases htri with ⟨hst1, _, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst3, ne_eq, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnv2, hin_def, evalPV1Pure_maxFn] at hL hK ⊢
        have hP1L : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) ≠ 0 := by
          intro hz; simp [hz] at hL
        obtain ⟨hle1, hpc1⟩ := P₁.helper_ok ρ u inn hin_le hP1L hK
        refine ⟨Nat.le_trans hle1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)), ?_⟩
        simp only [colSt1, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
          evalPV1Pure_proj, consEnv_zero, c1_3, evalPV1Pure_comp, evalPV1Pure_comp_shift2,
          hEnv3, hin_def]
        simp [hle1, hpc1]
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst3, hst_eq, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnv2, hin_def, evalPV1Pure_maxFn] at hL hK ⊢
        have hle2 : inn ≤ evalPV1Pure P₂.nodeBound (consEnv u ρ) := by
          by_cases h : inn ≤ evalPV1Pure P₂.nodeBound (consEnv u ρ)
          · exact h
          · simp [in2LeM2, in2, mMask2, evalPV1Pure_comp_shift1, hin_def, h] at hL
        have hP2L : evalPV1Pure P₂.isLeaf (consEnv inn (consEnv u ρ)) ≠ 0 := by
          intro hz; simp [hz] at hL
        obtain ⟨hle2C, hpc2⟩ := P₂.helper_ok ρ u inn hle2 hP2L hK
        have hchk3 : evalPV1Pure in3LeM2 (consEnv (evalPV1Pure P₂.helperCol
            (consEnv inn (consEnv u ρ))) (consEnv x (consEnv u ρ))) ≠ 0 := by
          simp [in3LeM2, in3, mMask3, evalPV1Pure_comp_shift2, hin_def, hle2]
        refine ⟨Nat.le_trans hle2C (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)), ?_⟩
        simp only [colSt0, evalPV1Pure_iteFn, ne_eq, hchk3, not_false_eq_true, ite_true,
          evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
          consEnv_zero, c2_3, evalPV1Pure_comp, evalPV1Pure_comp_shift2, hEnv3, hin_def]
        simp [hle2C, hpc2]
    delta_ok := fun ρ u x hx hL hK => by
      simp only [evalPV1Pure_lexPackFn, evalPV1Pure_onePV1, evalPV1Pure_zero] at hx
      let wM := evalPV1Pure wMask1 (consEnv u ρ)
      let mM := evalPV1Pure mMask1 (consEnv u ρ)
      let inn := x % 2 ^ bitLen mM
      let w := (x / 2 ^ bitLen mM) % 2 ^ bitLen wM
      let st := (x / 2 ^ bitLen mM) / 2 ^ bitLen wM
      have hin_def : x % 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ)) = inn := rfl
      have hw_def : (x / 2 ^ bitLen (evalPV1Pure mMask1 (consEnv u ρ))) %
          2 ^ bitLen (evalPV1Pure wMask1 (consEnv u ρ)) = w := rfl
      have hin_m : x % 2 ^ bitLen mM = inn := rfl
      have hw_m : (x / 2 ^ bitLen mM) % 2 ^ bitLen wM = w := rfl
      have htri : (st = 1 ∧ w = 0 ∧ inn ≤ evalPV1Pure P₁.nodeBound (consEnv u ρ)) ∨ st < 1 :=
        lexPackNat_le_root (hM1_bl ρ u) hx
      have hst2 : evalPV1Pure st2 (consEnv x (consEnv u ρ)) = st := by
        simp [st2, wMask2, mMask2, st, wM, mM]
      have hst3 : ∀ y, evalPV1Pure st3 (consEnv y (consEnv x (consEnv u ρ))) = st := by
        intro y; simp [st3, wMask3, mMask3, st, wM, mM]
      rcases htri with ⟨hst1, _, hin_le⟩ | hst0
      · have hst_ne : st ≠ 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst3, ne_eq, hst_ne, not_false_eq_true, ite_true,
          evalPV1Pure_andBoolFn, evalPV1Pure_notBoolFn, evalPV1Pure_comp,
          hEnv2, hin_def, evalPV1Pure_maxFn] at hL hK ⊢
        have hP1L : evalPV1Pure P₁.isLeaf (consEnv inn (consEnv u ρ)) ≠ 0 := by
          intro hz; simp [hz] at hL
        have hnot_br : evalPV1Pure isBridge (consEnv x (consEnv u ρ)) = 0 := by
          by_cases h : evalPV1Pure isBridge (consEnv x (consEnv u ρ)) = 0
          · exact h
          · simp [h] at hL
        have hidx_ne : evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ)) ≠ 0 := by
          intro hz
          have hbr1 : evalPV1Pure isBridge (consEnv x (consEnv u ρ)) = 1 := by
            simp [isBridge, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
              evalPV1Pure_comp, hEnv2, hin_def, hP1L, hK, hz]
          omega
        obtain ⟨hs, hwb, hcex⟩ := P₁.delta_ok ρ u inn hin_le hP1L hK
        let Δ1 : List (BussForm ctx) := A :: Δ
        let Δout : List (BussForm ctx) := .conj A B :: Δ
        have hget : Δout[evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ))]'hs =
            Δ1[evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ))]'hs := by
          revert hs
          cases hidx : evalPV1Pure P₁.leafIdx (consEnv inn (consEnv u ρ)) with
          | zero => exact False.elim (hidx_ne hidx)
          | succ k => intro _; simp [Δout, Δ1]
        refine ⟨hs, by rw [hget]; exact hwb, fun y hy => ?_⟩
        rw [hget] at hy
        obtain ⟨hle1, hpc1⟩ := hcex y hy
        refine ⟨Nat.le_trans hle1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)), ?_⟩
        simp only [colSt1, evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn,
          evalPV1Pure_proj, consEnv_zero, c1_3, evalPV1Pure_comp, evalPV1Pure_comp_shift2,
          hEnv3, hin_def]
        simp [hle1, hpc1]
      · have hst_eq : st = 0 := by omega
        simp only [evalPV1Pure_iteFn, hst2, hst3, hst_eq, ne_eq, not_true_eq_false, ite_false,
          evalPV1Pure_andBoolFn, evalPV1Pure_comp, hEnv2, hin_def, evalPV1Pure_maxFn] at hL hK ⊢
        have hle2 : inn ≤ evalPV1Pure P₂.nodeBound (consEnv u ρ) := by
          by_cases h : inn ≤ evalPV1Pure P₂.nodeBound (consEnv u ρ)
          · exact h
          · simp [in2LeM2, in2, mMask2, evalPV1Pure_comp_shift1, hin_def, h] at hL
        have hP2L : evalPV1Pure P₂.isLeaf (consEnv inn (consEnv u ρ)) ≠ 0 := by
          intro hz; simp [hz] at hL
        obtain ⟨hs, hwb, hcex⟩ := P₂.delta_ok ρ u inn hle2 hP2L hK
        have hchk3 : ∀ y, evalPV1Pure in3LeM2 (consEnv y (consEnv x (consEnv u ρ))) ≠ 0 := by
          intro y; simp [in3LeM2, in3, mMask3, evalPV1Pure_comp_shift2, hin_def, hle2]
        by_cases hidx0 : evalPV1Pure P₂.leafIdx (consEnv inn (consEnv u ρ)) = 0
        · have hbLeaf : evalPV1Pure isBLeaf (consEnv x (consEnv u ρ)) ≠ 0 := by
            simp [isBLeaf, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
              evalPV1Pure_comp, hEnv2, hin_def, hK, hidx0]
          simp only [ne_eq, hbLeaf, not_false_eq_true, ite_true, evalPV1Pure_pairFn, hTrim2,
            hw_def, evalPV1Pure_comp, hEnv2, hin_def]
          let Δ2 : List (BussForm ctx) := B :: Δ
          let Δout : List (BussForm ctx) := .conj A B :: Δ
          have h2eq : Δ2[evalPV1Pure P₂.leafIdx (consEnv inn (consEnv u ρ))]'hs = B := by
            simp [Δ2, hidx0]
          have houteq : Δout[evalPV1Pure P₂.leafIdx (consEnv inn (consEnv u ρ))]'hs = .conj A B := by
            simp [Δout, hidx0]
          rw [h2eq] at hwb
          refine ⟨hs, ?_, fun y hy => ?_⟩
          · rw [houteq]
            exact bitLen_pairNat_le_pairPoly (trimS2Wit_spec A ρ w hA).1 hwb
          · rw [houteq] at hy
            simp only [s2CexBool, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hy
            rcases hy with ha | hb
            · have ha_le : y ≤ evalPV1Pure cA1 (consEnv u ρ) :=
                le_polyBoundFunc_loc (s2CexPoly A) ρ (s2CexBool_bitLen_le A ρ _ y ha)
              refine ⟨Nat.le_trans ha_le (Nat.le_max_right _ _), ?_⟩
              simp only [colSt0, evalPV1Pure_iteFn, ne_eq, hchk3, not_false_eq_true, ite_true,
                evalPV1Pure_orBoolFn, hACex3, hw_def, ha]
              simp
            · have hcex0 := hcex y
              rw [h2eq] at hcex0
              obtain ⟨hle2C, hpc2⟩ := hcex0 hb
              refine ⟨Nat.le_trans hle2C (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_max_left _ _)), ?_⟩
              simp only [colSt0, evalPV1Pure_iteFn, ne_eq, hchk3, not_false_eq_true, ite_true,
                evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
                consEnv_zero, c2_3, evalPV1Pure_comp, evalPV1Pure_comp_shift2, hEnv3, hin_def]
              simp [hle2C, hpc2]
        · have hbLeaf : ¬ (evalPV1Pure isBLeaf (consEnv x (consEnv u ρ)) ≠ 0) := by
            simp [isBLeaf, evalPV1Pure_andBoolFn, evalPV1Pure_eqBFn, evalPV1Pure_zero,
              evalPV1Pure_comp, hEnv2, hin_def, hidx0]
          simp only [hbLeaf, ite_false, evalPV1Pure_comp, hEnv2, hin_def]
          let Δ2 : List (BussForm ctx) := B :: Δ
          let Δout : List (BussForm ctx) := .conj A B :: Δ
          have hget : Δout[evalPV1Pure P₂.leafIdx (consEnv inn (consEnv u ρ))]'hs =
              Δ2[evalPV1Pure P₂.leafIdx (consEnv inn (consEnv u ρ))]'hs := by
            revert hs
            cases hidx : evalPV1Pure P₂.leafIdx (consEnv inn (consEnv u ρ)) with
            | zero => exact False.elim (hidx0 hidx)
            | succ k => intro _; simp [Δout, Δ2]
          refine ⟨hs, by rw [hget]; exact hwb, fun y hy => ?_⟩
          rw [hget] at hy
          obtain ⟨hle2C, hpc2⟩ := hcex y hy
          refine ⟨Nat.le_trans hle2C (Nat.le_trans (Nat.le_max_right _ _)
            (Nat.le_max_left _ _)), ?_⟩
          simp only [colSt0, evalPV1Pure_iteFn, ne_eq, hchk3, not_false_eq_true, ite_true,
            evalPV1Pure_orBoolFn, evalPV1Pure_andBoolFn, evalPV1Pure_leBFn, evalPV1Pure_proj,
            consEnv_zero, c2_3, evalPV1Pure_comp, evalPV1Pure_comp_shift2, hEnv3, hin_def]
          simp [hle2C, hpc2] }


end PNP.SeqCPLSCombinators
