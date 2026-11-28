/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedArithHierarchyCore
import PNP.BoundedArithHierarchyWitnessing

/-!
# Arbitrary-Level `Tⁱ₂ ↔ PLS^{Σᵖ_{i-1}}` Witnessing (Theorem 3)

This module proves **Theorem 3** (Buss–Krajíček / KPT arbitrary-level `Tⁱ₂ ↔ PLS^{Σᵖ_{i-1}}`
characterization) across every level `i ≥ 1` simultaneously, building directly on
`PNP.BoundedArithHierarchyCore` and `PNP.BoundedArithHierarchyWitnessing` (with Buss 1990
`∀Σᵢ₊₁ᵇ`-conservativity, arbitrary-level KPT collapses, and the unified hierarchy synthesis
continuing in `PNP.BoundedArithHierarchyConservativity`):

1. **Polynomial Bit-Length Bounds (`opv1LenPoly`, `opv1_poly_bitLen`):**
   Every `OraclePV1Func_i lvl k` (`FP^{Σᵖ_{lvl}}`) has polynomially bounded output bit-length.
2. **Direction 1 (`pls_i_totality_in_ti2` & `toOraclePLS_i`):**
   Every `SyntacticPLSInstance i ctx` (`i ≥ 1`) has a formal `Ti2Proof i` totality derivation
   `Ti2Proof i [] [.exB inst.solBound inst.localOpt]` via linear `Σᵢᵇ-IND` and compiles cleanly
   to a semantic `OraclePLSInstance (i - 1) ctx` (`PLS^{Σᵖ_{i-1}}`).
3. **Direction 2 (`ti2_sequent_witnessing_pls_i`, `ti2_witnessing_in_pls_i`):**
   Uniform `OraclePLSInstance lvl` combinators (`oplsOfFunc`, `oplsPrecomp`, `oplsMap`,
   `oplsBranch`, `oplsSeqCompose`, and `oplsIndCompose`) constructively witness every
   `Ti2Proof (lvl + 1) Γ Δ` derivation in `PLS^{Σᵖ_{lvl}}`, yielding the full bidirectional
   characterization `ti2_sigma_i_b_witnessing_pls_sigmaP` for every `i ≥ 1`.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedArithHierarchyPLSWitnessing

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.BoundedArithmeticCollapseCore
open PNP.BoundedArithmeticCollapseWitnessing
open PNP.BoundedArithHierarchyCore
open PNP.BoundedArithHierarchyWitnessing
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice

/-! ## Section 1: Polynomial Bounds & Theorem 3 (Arbitrary-Level `Tⁱ₂ ↔ PLS^{Σᵖ_{i-1}}`) -/

@[simp] private theorem consEnv_one' {k : Nat} (a b : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b ρ) 1 = b := rfl

@[simp] private theorem consEnv_two' {k : Nat} (a b c : Nat) (ρ : Fin k → Nat) :
    consEnv a (consEnv b (consEnv c ρ)) 2 = c := rfl

private theorem evalOPV1_i_comp_fst_shift' {lvl ctx : Nat} (f : OraclePV1Func_i lvl (ctx + 1))
    (w : Nat) (ρ : Fin ctx → Nat) :
    evalOPV1_i (.comp f (Fin.cases (fstOPV1_i (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
      evalOPV1_i f (consEnv (fstNat w) ρ) := by
  rw [evalOPV1_i]; congr 1; funext j; cases j using Fin.cases <;>
    simp [evalOPV1_i_fst, evalOPV1_i]

private theorem evalOPV1_i_comp_snd_shift' {lvl ctx : Nat} (f : OraclePV1Func_i lvl (ctx + 1))
    (w : Nat) (ρ : Fin ctx → Nat) :
    evalOPV1_i (.comp f (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ))) (consEnv w ρ) =
      evalOPV1_i f (consEnv (sndNat w) ρ) := by
  rw [evalOPV1_i]; congr 1; funext j; cases j using Fin.cases <;>
    simp [evalOPV1_i_snd, evalOPV1_i]

/-- Polynomial bit-length bound `opv1LenPoly f` for any `OraclePV1Func_i lvl k` (`FP^{Σᵖ_{lvl}}`). -/
def opv1LenPoly : ∀ {lvl k : Nat}, OraclePV1Func_i lvl k → PolyBound
  | _, _, .zero _ => PolyBound.const 0
  | _, _, .proj _ => PolyBound.id
  | _, _, .s0 => PolyBound.id.add (PolyBound.const 1)
  | _, _, .s1 => PolyBound.id.add (PolyBound.const 1)
  | _, _, .half => PolyBound.id
  | _, _, .smash => (PolyBound.id.mul PolyBound.id).add (PolyBound.const 1)
  | _, _, .cond => PolyBound.id
  | _, _, .eqB => PolyBound.const 1
  | _, _, .leB => PolyBound.const 1
  | _, _, .comp f args => (opv1LenPoly f).comp (maxPolyFin (fun j => opv1LenPoly (args j)))
  | _, _, .lrn base _ _ bd => (opv1LenPoly base).max (opv1LenPoly bd)
  | _, _, .sigmaOracle _ _ => PolyBound.const 1

/-- Every `OraclePV1Func_i lvl k` has polynomially bounded output bit-length
`bitLen (evalOPV1_i f xs) ≤ (opv1LenPoly f).eval (maxBitLen xs)`. -/
theorem opv1_poly_bitLen : ∀ {lvl k : Nat} (f : OraclePV1Func_i lvl k) (xs : Fin k → Nat),
    bitLen (evalOPV1_i f xs) ≤ (opv1LenPoly f).eval (maxBitLen xs)
  | _, _, .zero _, _ => by simp [evalOPV1_i, bitLen_zero]
  | _, _, .proj i, xs => by
      simp only [evalOPV1_i, opv1LenPoly, PolyBound.eval_id]
      exact Nat.le_trans (bitLen_le_maxBitLen xs i) (Nat.le_succ _)
  | _, _, .s0, xs => by
      simp only [evalOPV1_i, opv1LenPoly]
      have h1 : bitLen (2 * xs 0) ≤ bitLen (xs 0) + 1 := by
        cases hx0 : xs 0 with
        | zero => simp [bitLen_zero]
        | succ m =>
            rw [bitLen_pos (by omega)]
            have hdiv : (2 * (m + 1)) / 2 = m + 1 := by omega
            rw [hdiv]
      have h2 : bitLen (xs 0) ≤ maxBitLen xs := bitLen_le_maxBitLen xs 0
      have h3 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) (maxBitLen xs)
      simp only [PolyBound.eval_id, PolyBound.eval_const] at h3; omega
  | _, _, .s1, xs => by
      simp only [evalOPV1_i, opv1LenPoly]
      have h1 : bitLen (2 * xs 0 + 1) ≤ bitLen (xs 0) + 1 := by
        rw [bitLen_pos (by omega)]
        have hdiv : (2 * xs 0 + 1) / 2 = xs 0 := by omega
        rw [hdiv]
      have h2 : bitLen (xs 0) ≤ maxBitLen xs := bitLen_le_maxBitLen xs 0
      have h3 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) (maxBitLen xs)
      simp only [PolyBound.eval_id, PolyBound.eval_const] at h3; omega
  | _, _, .half, xs => by
      simp only [evalOPV1_i, opv1LenPoly, PolyBound.eval_id]
      exact Nat.le_trans (bitLen_mono (Nat.div_le_self _ 2))
        (Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _))
  | _, _, .smash, xs => by
      simp only [evalOPV1_i, smash, opv1LenPoly]
      have h1 : bitLen (2 ^ (bitLen (xs 0) * bitLen (xs 1))) = bitLen (xs 0) * bitLen (xs 1) + 1 := by
        have hp : ∀ n : Nat, bitLen (2 ^ n) = n + 1 := by
          intro n; induction n with
          | zero => simp [bitLen_one]
          | succ n ih =>
              rw [bitLen_pos (Nat.ne_of_gt (Nat.two_pow_pos (n + 1))), Nat.pow_succ,
                Nat.mul_div_left _ (by omega : 0 < 2), ih]
        exact hp _
      rw [h1]
      have h2 : bitLen (xs 0) ≤ maxBitLen xs := bitLen_le_maxBitLen xs 0
      have h3 : bitLen (xs 1) ≤ maxBitLen xs := bitLen_le_maxBitLen xs 1
      have h4 : bitLen (xs 0) * bitLen (xs 1) ≤ (maxBitLen xs + 1) * (maxBitLen xs + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h5 := PolyBound.le_eval_add (PolyBound.id.mul PolyBound.id) (PolyBound.const 1) (maxBitLen xs)
      rw [PolyBound.eval_mul, PolyBound.eval_id, PolyBound.eval_const] at h5
      omega
  | _, _, .cond, xs => by
      simp only [evalOPV1_i, opv1LenPoly, PolyBound.eval_id]
      split
      · exact Nat.le_trans (bitLen_le_maxBitLen xs 2) (Nat.le_succ _)
      · exact Nat.le_trans (bitLen_le_maxBitLen xs 1) (Nat.le_succ _)
  | _, _, .eqB, xs => by
      simp only [evalOPV1_i, opv1LenPoly, PolyBound.eval_const]
      split <;> simp [bitLen_one, bitLen_zero]
  | _, _, .leB, xs => by
      simp only [evalOPV1_i, opv1LenPoly, PolyBound.eval_const]
      split <;> simp [bitLen_one, bitLen_zero]
  | _, _, .comp f args, xs => by
      simp only [evalOPV1_i, opv1LenPoly]
      have hargs : maxBitLen (fun j => evalOPV1_i (args j) xs) ≤
          (maxPolyFin (fun j => opv1LenPoly (args j))).eval (maxBitLen xs) :=
        maxBitLen_le fun j =>
          Nat.le_trans (opv1_poly_bitLen (args j) xs)
            (le_eval_maxPolyFin (fun j => opv1LenPoly (args j)) j (maxBitLen xs))
      exact Nat.le_trans (opv1_poly_bitLen f _)
        (Nat.le_trans (PolyBound.eval_mono _ hargs) (PolyBound.le_eval_comp _ _ _))
  | _, _, .lrn base h0 h1 bd, xs => by
      simp only [evalOPV1_i, opv1LenPoly]
      cases hx : xs 0 with
      | zero =>
          rw [evalLRN]
          exact Nat.le_trans (opv1_poly_bitLen base (tailEnv xs))
            (Nat.le_trans (PolyBound.eval_mono _ (maxBitLen_tailEnv_le xs))
              (PolyBound.le_eval_max_left _ _ _))
      | succ m =>
          have hcons : consEnv (m + 1) (tailEnv xs) = xs := by
            funext i; cases i using Fin.cases with
            | zero => simp [consEnv_zero, hx]
            | succ _ => rfl
          rw [evalLRN]
          exact Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
            (by rw [hcons]; exact Nat.le_trans (opv1_poly_bitLen bd xs) (PolyBound.le_eval_max_right _ _ _))
  | _, _, .sigmaOracle bd body, xs => by
      simp only [opv1LenPoly, PolyBound.eval_const]
      have h1 := evalOPV1_i_sigmaOracle_le_one bd body xs
      have h2 := bitLen_mono h1
      rw [bitLen_one] at h2; omega

/-- Helper: `min(a, b)` in `OraclePV1Func_i lvl k`. -/
def minOPV1_i {lvl k : Nat} (a b : OraclePV1Func_i lvl k) : OraclePV1Func_i lvl k :=
  iteOPV1_i (.comp .leB (vec2 a b)) a b

/-- Evaluation equation for `minOPV1_i`. -/
@[simp] theorem evalOPV1_i_min {lvl k : Nat} (a b : OraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalOPV1_i (minOPV1_i a b) xs = min (evalOPV1_i a xs) (evalOPV1_i b xs) := by
  simp only [minOPV1_i, evalOPV1_i_ite, evalOPV1_i, vec2_zero, vec2_one]
  by_cases h : evalOPV1_i a xs ≤ evalOPV1_i b xs
  · simp [h, Nat.min_eq_left h]
  · simp [h, Nat.min_eq_right (by omega : evalOPV1_i b xs ≤ evalOPV1_i a xs)]

/-- Helper: strict less-than `a < b` (`succ a ≤ b`) as a `0/1` `OraclePV1Func_i lvl k`. -/
def ltOPV1_i {lvl k : Nat} (a b : OraclePV1Func_i lvl k) : OraclePV1Func_i lvl k :=
  .comp .leB (vec2 (.comp (.ofPV1 lvl succFunc) (fun _ => a)) b)

/-- Evaluation equation for `ltOPV1_i`. -/
@[simp] theorem evalOPV1_i_lt {lvl k : Nat} (a b : OraclePV1Func_i lvl k) (xs : Fin k → Nat) :
    evalOPV1_i (ltOPV1_i a b) xs = if evalOPV1_i a xs < evalOPV1_i b xs then 1 else 0 := by
  simp only [ltOPV1_i, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_succFunc, vec2_zero, vec2_one]
  by_cases h : evalOPV1_i a xs < evalOPV1_i b xs <;>
    simp [h, show evalOPV1_i a xs + 1 ≤ evalOPV1_i b xs ↔ evalOPV1_i a xs < evalOPV1_i b xs by omega]

/-! ### Theorem 3 Direction 1: Formal `Tⁱ₂` Totality of `SyntacticPLSInstance i` & Compilation to `PLS^{Σᵖ_{i-1}}` -/

private theorem ti2_add_succ_right {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ) (a b : PV1Term false ctx) :
    LKBProof mode fLvl indLvl Γ (.eq (addTerm a (succTerm b)) (addTerm (succTerm a) b) :: Δ) := by
  -- `a + succ b = a + (b + 1) = a + (1 + b) = (a + 1) + b = succ a + b`
  have h1 : LKBProof mode fLvl indLvl Γ (.eq (addTerm b oneTerm) (succTerm b) :: Δ) :=
    .arithAx (.addOneSucc b) List.mem_cons_self
  have h1s : LKBProof mode fLvl indLvl Γ (.eq (succTerm b) (addTerm b oneTerm) :: Δ) :=
    lkb_eqSymm hΔ (addTerm b oneTerm) (succTerm b) h1
  have hsubR : ∀ u : PV1Term false ctx,
      (addTerm (a.rename Fin.succ) (.var 0)).subst (substOne u) = addTerm a u := by
    intro u; simp only [addTerm, PV1Term.subst]; congr 1
    funext j; cases j using Fin.cases with
    | zero => exact pv1Term_substOne_rename_pub a u
    | succ q => rw [Subsingleton.elim q 0]; rfl
  have hsubL : ∀ u : PV1Term false ctx,
      (addTerm (.var 0) (b.rename Fin.succ)).subst (substOne u) = addTerm u b := by
    intro u; simp only [addTerm, PV1Term.subst]; congr 1
    funext j; cases j using Fin.cases with
    | zero => rfl
    | succ q => rw [Subsingleton.elim q 0]; exact pv1Term_substOne_rename_pub b u
  have h2 : LKBProof mode fLvl indLvl Γ
      (.eq (addTerm a (succTerm b)) (addTerm a (addTerm b oneTerm)) :: Δ) := by
    have h := lkb_eqCongr hΔ (succTerm b) (addTerm b oneTerm) (addTerm (a.rename Fin.succ) (.var 0)) h1s
    rwa [hsubR, hsubR] at h
  have h3 : LKBProof mode fLvl indLvl Γ
      (.eq (addTerm a (addTerm b oneTerm)) (addTerm a (addTerm oneTerm b)) :: Δ) := by
    have h : LKBProof mode fLvl indLvl Γ
        (.eq ((addTerm (a.rename Fin.succ) (.var 0)).subst (substOne (addTerm b oneTerm)))
          ((addTerm (a.rename Fin.succ) (.var 0)).subst (substOne (addTerm oneTerm b))) :: Δ) :=
      lkb_eqCongr hΔ (addTerm b oneTerm) (addTerm oneTerm b)
        (addTerm (a.rename Fin.succ) (.var 0)) (.arithAx (.addComm b oneTerm) List.mem_cons_self)
    rwa [hsubR, hsubR] at h
  have h4 : LKBProof mode fLvl indLvl Γ
      (.eq (addTerm a (addTerm oneTerm b)) (addTerm (addTerm a oneTerm) b) :: Δ) :=
    lkb_eqSymm hΔ (addTerm (addTerm a oneTerm) b) (addTerm a (addTerm oneTerm b))
      (.arithAx (.addAssoc a oneTerm b) List.mem_cons_self)
  have h5 : LKBProof mode fLvl indLvl Γ
      (.eq (addTerm (addTerm a oneTerm) b) (addTerm (succTerm a) b) :: Δ) := by
    have h : LKBProof mode fLvl indLvl Γ
        (.eq ((addTerm (.var 0) (b.rename Fin.succ)).subst (substOne (addTerm a oneTerm)))
          ((addTerm (.var 0) (b.rename Fin.succ)).subst (substOne (succTerm a))) :: Δ) :=
      lkb_eqCongr hΔ (addTerm a oneTerm) (succTerm a)
        (addTerm (.var 0) (b.rename Fin.succ)) (.arithAx (.addOneSucc a) List.mem_cons_self)
    rwa [hsubL, hsubL] at h
  exact lkb_eqTrans hΔ _ _ _ h2 (lkb_eqTrans hΔ _ _ _ h3 (lkb_eqTrans hΔ _ _ _ h4 h5))

private theorem lkb_le_of_eq_left {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ) {a b c : PV1Term false ctx}
    (heq : LKBProof mode fLvl indLvl Γ (.eq a b :: Δ))
    (hle : LKBProof mode fLvl indLvl Γ (.le b c :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.le a c :: Δ) := by
  have hsym := lkb_eqSymm hΔ a b heq
  have hsub : LKBProof mode fLvl indLvl Γ
      ((BussForm.le (.var 0) (c.rename Fin.succ)).subst (substOne a) :: Δ) :=
    lkb_cutEqSubstR hΔ b a (BussForm.le (.var 0) (c.rename Fin.succ)) (isSigmaKb_of_isSigma0b fLvl rfl)
      hsym (by
        have hce : (BussForm.le (.var 0) (c.rename Fin.succ)).subst (substOne b) = .le b c := by
          simp only [BussForm.subst, PV1Term.subst, substOne, Fin.cases_zero, pv1Term_substOne_rename_pub]
        rw [hce]; exact hle)
  have hce : (BussForm.le (.var 0) (c.rename Fin.succ)).subst (substOne a) = .le a c := by
    simp only [BussForm.subst, PV1Term.subst, substOne, Fin.cases_zero, pv1Term_substOne_rename_pub]
  rwa [hce] at hsub

private theorem lkb_le_of_eq_right {mode : IndMode} {fLvl indLvl ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (hΔ : AllSigmaKb fLvl Δ) {a b c : PV1Term false ctx}
    (heq : LKBProof mode fLvl indLvl Γ (.eq b c :: Δ))
    (hle : LKBProof mode fLvl indLvl Γ (.le a b :: Δ)) :
    LKBProof mode fLvl indLvl Γ (.le a c :: Δ) := by
  have hsub : LKBProof mode fLvl indLvl Γ
      ((BussForm.le (a.rename Fin.succ) (.var 0)).subst (substOne c) :: Δ) :=
    lkb_cutEqSubstR hΔ b c (BussForm.le (a.rename Fin.succ) (.var 0)) (isSigmaKb_of_isSigma0b fLvl rfl)
      heq (by
        have hce : (BussForm.le (a.rename Fin.succ) (.var 0)).subst (substOne b) = .le a b := by
          simp only [BussForm.subst, PV1Term.subst, substOne, Fin.cases_zero, pv1Term_substOne_rename_pub]
        rw [hce]; exact hle)
  have hce : (BussForm.le (a.rename Fin.succ) (.var 0)).subst (substOne c) = .le a c := by
    simp only [BussForm.subst, PV1Term.subst, substOne, Fin.cases_zero, pv1Term_substOne_rename_pub]
  rwa [hce] at hsub

/-- Rename variable `0` to `0` and shift variables `j + 1` to `j + 2` (inserting a fresh variable at
index `1`). -/
def shift1Ren {ctx : Nat} : Fin (ctx + 1) → Fin (ctx + 2) :=
  Fin.cases 0 (fun j => j.succ.succ)

private theorem pv1Term_subst_liftSubst_shift1 {ctx : Nat} (u : PV1Term false ctx)
    (t : PV1Term false (ctx + 1)) :
    (t.rename shift1Ren).subst (liftSubst (substOne u)) = t := by
  rw [pv1Term_subst_rename_pub]
  have h : (liftSubst (substOne u) ∘ shift1Ren) = PV1Term.var := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [h, pv1Term_subst_id_pub]

private theorem bussForm_subst_liftSubst_shift1 {ctx : Nat} (u : PV1Term false ctx)
    (φ : BussForm (ctx + 1)) :
    (φ.rename shift1Ren).subst (liftSubst (substOne u)) = φ := by
  rw [bussForm_subst_rename_pub]
  have h : (liftSubst (substOne u) ∘ shift1Ren) = PV1Term.var := by
    funext i; cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  rw [h, bussForm_subst_id_pub]

private theorem pv1Term_subst_liftSubst_succ0_shift1 {ctx : Nat} (t : PV1Term false (ctx + 1)) :
    (t.rename shift1Ren).subst (liftSubst (substZeroInPlace (succTerm (.var 0)))) =
      t.rename shift1Ren := by
  rw [pv1Term_subst_rename_pub]
  have h : (liftSubst (substZeroInPlace (succTerm (PV1Term.var (b := false) (ctx := ctx + 1) 0))) ∘
      shift1Ren) = fun i => PV1Term.var (b := false) (shift1Ren i) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h, pv1Term_subst_var_pub]

private theorem bussForm_subst_liftSubst_succ0_shift1 {ctx : Nat} (φ : BussForm (ctx + 1)) :
    (φ.rename shift1Ren).subst (liftSubst (substZeroInPlace (succTerm (.var 0)))) =
      φ.rename shift1Ren := by
  rw [bussForm_subst_rename_pub]
  have h : (liftSubst (substZeroInPlace (succTerm (PV1Term.var (b := false) (ctx := ctx + 1) 0))) ∘
      shift1Ren) = fun i => PV1Term.var (b := false) (shift1Ren i) := by
    funext i; cases i using Fin.cases <;> rfl
  rw [h, bussForm_subst_var_pub]

private theorem pv1Term_substOne_lift_shift1 {ctx : Nat} (t : PV1Term false (ctx + 1))
    (u : PV1Term false (ctx + 1)) :
    (t.rename shift1Ren).subst (substOne u) =
      t.subst (Fin.cases u (fun j => .var j.succ)) := by
  rw [pv1Term_subst_rename_pub]; congr 1; funext i; cases i using Fin.cases <;> rfl

private theorem bussForm_substOne_lift_shift1 {ctx : Nat} (φ : BussForm (ctx + 1))
    (u : PV1Term false (ctx + 1)) :
    (φ.rename shift1Ren).subst (substOne u) =
      φ.subst (Fin.cases u (fun j => .var j.succ)) := by
  rw [bussForm_subst_rename_pub]; congr 1; funext i; cases i using Fin.cases <;> rfl

private theorem pv1Term_subst_next_shift1 {ctx : Nat} (t nextT : PV1Term false (ctx + 1)) :
    (t.subst (substZeroInPlace nextT)).rename shift1Ren =
      (t.rename shift1Ren).subst (substZeroInPlace (nextT.rename shift1Ren)) := by
  rw [pv1Term_rename_subst_pub, pv1Term_subst_rename_pub]
  congr 1; funext i; cases i using Fin.cases <;> rfl

private theorem bussForm_subst_next_shift1 {ctx : Nat} (φ : BussForm (ctx + 1))
    (nextT : PV1Term false (ctx + 1)) :
    (φ.subst (substZeroInPlace nextT)).rename shift1Ren =
      (φ.rename shift1Ren).subst (substZeroInPlace (nextT.rename shift1Ren)) := by
  rw [bussForm_rename_subst_pub, bussForm_subst_rename_pub]
  congr 1; funext i; cases i using Fin.cases <;> rfl

private theorem pv1Term_rename_succ_shift1 {ctx : Nat} (u : PV1Term false ctx) :
    (u.rename Fin.succ).rename shift1Ren = (u.rename Fin.succ).rename Fin.succ := by
  rw [pv1Term_rename_rename_pub, pv1Term_rename_rename_pub]; rfl

/-- **Theorem 3 Direction 1 (`pls_i_totality_in_ti2`):** For EVERY level `i ≥ 1` and EVERY
`SyntacticPLSInstance i ctx`, `Tⁱ₂` formally proves the existence of a local optimum
`∃ s ≤ solBound, localOpt(s)` via linear `Σᵢᵇ-IND`. -/
theorem pls_i_totality_in_ti2 {i ctx : Nat} (hi : 1 ≤ i) (inst : SyntacticPLSInstance i ctx) :
    Ti2Proof i [] [.exB inst.solBound inst.localOpt] := by
  let B1 : PV1Term false (ctx + 1) := inst.solBound.rename Fin.succ
  let C1 : PV1Term false (ctx + 1) := inst.costBound.rename Fin.succ
  let B2 : PV1Term false (ctx + 2) := B1.rename Fin.succ
  let C2 : PV1Term false (ctx + 2) := C1.rename Fin.succ
  let feas2 : BussForm (ctx + 2) := inst.feasible.rename shift1Ren
  let cost2 : PV1Term false (ctx + 2) := inst.costTerm.rename shift1Ren
  let next2 : PV1Term false (ctx + 2) := inst.nextTerm.rename shift1Ren
  let opt2 : BussForm (ctx + 2) := inst.localOpt.rename shift1Ren
  -- `inv(k) := ∃ s ≤ B, feasible(s) ∧ (cost(s) + k ≤ C ∨ localOpt(s))`
  let inv : BussForm (ctx + 1) :=
    .exB B1 (.conj feas2 (.disj (.le (addTerm cost2 (.var 1)) C2) opt2))
  have hinv_sig : IsSigmaKb i inv = true := by
    cases i with
    | zero => omega
    | succ lvl =>
        dsimp only [inv]
        rw [isSigmaKb_exB_succ_eq, isSigmaKb_conj_eq, isSigmaKb_disj_eq, Bool.and_eq_true,
          Bool.and_eq_true]
        refine ⟨isSigmaKb_of_isLowerKb (by rw [isLowerKb_rename]; exact inst.hFeas),
          isSigmaKb_of_isSigma0b (lvl + 1) rfl, ?_⟩
        rw [isSigmaKb_rename]; exact inst.isSigmaKb_localOpt
  have hinv_sub_term : ∀ (u : PV1Term false ctx),
      inv.subst (substOne u) =
        .exB inst.solBound
          (.conj inst.feasible (.disj (.le (addTerm inst.costTerm (u.rename Fin.succ))
            (inst.costBound.rename Fin.succ)) inst.localOpt)) := by
    intro u
    simp only [inv, BussForm.subst, B1, C1, C2, feas2, cost2, opt2, addTerm,
      pv1Term_substOne_rename_pub, bussForm_subst_liftSubst_shift1, pv1Term_subst_liftSubst_shift1]
    congr 1; congr 1; congr 1; congr 1
    · simp only [PV1Term.subst]; congr 1; funext j; cases j using Fin.cases with
      | zero => exact pv1Term_subst_liftSubst_shift1 u inst.costTerm
      | succ q => rw [Subsingleton.elim q 0]; rfl
    · rw [pv1Term_subst_rename_pub]
      have h : (liftSubst (substOne u) ∘ Fin.succ) = fun j => ((substOne u) j).rename Fin.succ := rfl
      rw [h, pv1Term_subst_rename_pub]
      have h2 : ((fun j => (substOne u j).rename Fin.succ) ∘ Fin.succ) =
          fun j => PV1Term.var (b := false) j.succ := rfl
      rw [h2, pv1Term_subst_var_pub]
  have hinv_sub_succ : inv.subst (substZeroInPlace (succTerm (.var 0))) =
      .exB B1 (.conj feas2 (.disj (.le (addTerm cost2 (succTerm (.var 1))) C2) opt2)) := by
    simp only [inv, BussForm.subst, B1, C1, C2, feas2, cost2, opt2, addTerm,
      bussForm_subst_liftSubst_succ0_shift1, pv1Term_subst_liftSubst_succ0_shift1]
    have hB1 : B1.subst (substZeroInPlace (succTerm (.var 0))) = B1 := by
      simp only [B1, pv1Term_subst_rename_pub]; exact pv1Term_subst_var_pub Fin.succ _
    have hC2 : C2.subst (liftSubst (substZeroInPlace (succTerm (.var 0)))) = C2 := by
      simp only [C2, C1, pv1Term_subst_rename_pub]
      have h : ((liftSubst (substZeroInPlace (succTerm (PV1Term.var (b := false) (ctx := ctx + 1) 0))) ∘
          Fin.succ) ∘ Fin.succ) = fun j => PV1Term.var (b := false) j.succ.succ := rfl
      rw [h, pv1Term_subst_var_pub, pv1Term_rename_rename_pub]; rfl
    rw [hB1, hC2]
    simp only [BussForm.exB.injEq, BussForm.conj.injEq, BussForm.disj.injEq, BussForm.le.injEq,
      true_and, and_true, PV1Term.subst]
    refine ⟨rfl, ?_, rfl⟩
    apply congrArg (PV1Term.app addFunc)
    funext j; cases j using Fin.cases with
    | zero => exact pv1Term_subst_liftSubst_succ0_shift1 inst.costTerm
    | succ q =>
        rw [Subsingleton.elim q 0]
        simp only [vec2_one, PV1Term.subst, liftSubst, Fin.cases_succ, substZeroInPlace,
          Fin.cases_zero, succTerm, PV1Term.rename]
        apply congrArg (PV1Term.app succFunc); funext r; rw [Subsingleton.elim r 0]; rfl
  -- Base case: `inv(0)` witnessed by `s := inst.initTerm`.
  have hBase : Ti2Proof i [] [inv.subst (substOne zeroTerm)] := by
    rw [hinv_sub_term zeroTerm]
    apply LKBProof.exBR inst.initTerm hi (fun _ h => by cases h) inst.hInitBound
    have hsub0 : (BussForm.conj inst.feasible (.disj (.le (addTerm inst.costTerm (zeroTerm.rename Fin.succ))
        (inst.costBound.rename Fin.succ)) inst.localOpt)).subst (substOne inst.initTerm) =
        BussForm.conj (inst.feasible.subst (substOne inst.initTerm))
          (.disj (.le (addTerm (inst.costTerm.subst (substOne inst.initTerm)) zeroTerm) inst.costBound)
            (inst.localOpt.subst (substOne inst.initTerm))) := by
      simp only [BussForm.subst, BussForm.conj.injEq, BussForm.disj.injEq, BussForm.le.injEq,
        true_and, and_true, addTerm, PV1Term.subst, zeroTerm, pv1Term_substOne_rename_pub]
      apply congrArg (PV1Term.app addFunc)
      funext j; cases j using Fin.cases with
      | zero => rfl
      | succ q =>
          rw [Subsingleton.elim q 0]
          simp only [vec2_one, PV1Term.subst, PV1Term.rename]
          apply congrArg (PV1Term.app (PV1Func.zero 0)); funext r; exact r.elim0
    rw [hsub0]
    apply LKBProof.conjR (fun _ h => by cases h) inst.hInitFeas
    apply LKBProof.disjR
    have hΔ0 : AllSigmaKb i [inst.localOpt.subst (substOne inst.initTerm)] := fun δ hδ => by
      rcases List.mem_cons.mp hδ with rfl | h'
      · rw [isSigmaKb_subst]; exact inst.isSigmaKb_localOpt
      · cases h'
    exact lkb_le_of_eq_left hΔ0
      (.arithAx (.addZeroRight (inst.costTerm.subst (substOne inst.initTerm))) List.mem_cons_self)
      (LKBProof.weaken (fun _ h => h) (fun _ h => by
          rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_self
          · cases h')
        (fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | h'
          · exact isSigmaKb_of_isSigma0b i rfl
          · cases h') inst.hInitCost)
  -- Step case: `inv(k), succ k ≤ succ C ⊢ inv(succ k)`.
  have hStep : Ti2Proof i
      [inv, .le (succTerm (.var 0)) ((succTerm inst.costBound).rename Fin.succ)]
      [inv.subst (substZeroInPlace (succTerm (.var 0)))] := by
    apply LKBProof.exBL hi
    rw [List.map_cons, List.map_nil, List.map_cons, List.map_nil]
    have hGoal_ren : (inv.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ =
        .exB B2 (.conj (feas2.rename (liftRen Fin.succ))
          (.disj (.le (addTerm (cost2.rename (liftRen Fin.succ)) (succTerm (.var 2))) (C2.rename Fin.succ))
            (opt2.rename (liftRen Fin.succ)))) := by
      rw [hinv_sub_succ]
      simp only [BussForm.rename, BussForm.exB.injEq, BussForm.conj.injEq, BussForm.disj.injEq,
        BussForm.le.injEq, true_and, and_true, addTerm, succTerm, PV1Term.rename]
      refine ⟨rfl, ?_, ?_⟩
      · apply congrArg (PV1Term.app addFunc); funext j; cases j using Fin.cases with
        | zero => rfl
        | succ q =>
            rw [Subsingleton.elim q 0]
            apply congrArg (PV1Term.app succFunc); funext r; rw [Subsingleton.elim r 0]; rfl
      · simp only [C2, C1, pv1Term_rename_rename_pub]; rfl
    set goal := (inv.subst (substZeroInPlace (succTerm (.var 0)))).rename Fin.succ
    have hgoal_sig : IsSigmaKb i goal = true := by
      rw [isSigmaKb_rename, isSigmaKb_subst]; exact hinv_sig
    -- Instantiate `goal` with any term `u : PV1Term false (ctx + 2)` (replaces `var 0` by `u`).
    have hGoal_sub : ∀ (u : PV1Term false (ctx + 2)),
        (BussForm.conj (feas2.rename (liftRen Fin.succ))
          (.disj (.le (addTerm (cost2.rename (liftRen Fin.succ)) (succTerm (.var 2))) (C2.rename Fin.succ))
            (opt2.rename (liftRen Fin.succ)))).subst (substOne u) =
        BussForm.conj (feas2.subst (substZeroInPlace u))
          (.disj (.le (addTerm (cost2.subst (substZeroInPlace u)) (succTerm (.var 1))) C2)
            (opt2.subst (substZeroInPlace u))) := by
      intro u
      have hren : ∀ (t : PV1Term false (ctx + 2)),
          (t.rename (liftRen Fin.succ)).subst (substOne u) = t.subst (substZeroInPlace u) := by
        intro t; rw [pv1Term_subst_rename_pub]; congr 1; funext j; cases j using Fin.cases <;> rfl
      have hrenF : ∀ (ψ : BussForm (ctx + 2)),
          (ψ.rename (liftRen Fin.succ)).subst (substOne u) = ψ.subst (substZeroInPlace u) := by
        intro ψ; rw [bussForm_subst_rename_pub]; congr 1; funext j; cases j using Fin.cases <;> rfl
      simp only [BussForm.subst, BussForm.conj.injEq, BussForm.disj.injEq, BussForm.le.injEq,
        true_and, and_true, hrenF, addTerm, succTerm, PV1Term.subst, pv1Term_substOne_rename_pub]
      apply congrArg (PV1Term.app addFunc)
      funext j; cases j using Fin.cases with
      | zero => exact hren cost2
      | succ q =>
          rw [Subsingleton.elim q 0]
          apply congrArg (PV1Term.app succFunc); funext r; rw [Subsingleton.elim r 0]; rfl
    -- Reorder antecedent to expose `conj feas2 (disj ... opt2)` at head.
    let γ0 := BussForm.le (.var 0) B2
    let γ1 := BussForm.conj feas2 (.disj (.le (addTerm cost2 (.var 1)) C2) opt2)
    let γ2 := (BussForm.le (succTerm (.var 0)) ((succTerm inst.costBound).rename Fin.succ)).rename Fin.succ
    apply LKBProof.weaken (Γ₁ := [γ1, γ0]) (Δ₁ := [goal])
      (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hg' with rfl | h'
          · exact List.mem_cons_self
          · cases h')
      (fun d hd => hd) (fun d hd => by
        rcases List.mem_cons.mp hd with rfl | h'
        · exact hgoal_sig
        · cases h')
    apply LKBProof.conjL
    -- Reorder to expose the disjunction at head.
    apply LKBProof.weaken (Γ₁ := [.disj (.le (addTerm cost2 (.var 1)) C2) opt2, feas2, γ0]) (Δ₁ := [goal])
      (fun g hg => by
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp hg' with rfl | hg''
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp hg'' with rfl | h'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · cases h')
      (fun d hd => hd) (fun d hd => by
        rcases List.mem_cons.mp hd with rfl | h'
        · exact hgoal_sig
        · cases h')
    have hopt2_sig : IsSigmaKb i opt2 = true := by rw [isSigmaKb_rename]; exact inst.isSigmaKb_localOpt
    apply LKBProof.disjL (isSigmaKb_of_isSigma0b i rfl) hopt2_sig
    · -- Case 1: `cost(s) + k ≤ C` holds! Either `s` is already a local opt, or `next(s)` lowers cost!
      have hfeas2_sig : IsSigmaKb i feas2 = true :=
        isSigmaKb_of_isLowerKb (by rw [isLowerKb_rename]; exact inst.hFeas)
      have hsub_var0 : ∀ (ψ : BussForm (ctx + 2)), ψ.subst (substZeroInPlace (.var 0)) = ψ := by
        intro ψ
        have h : substZeroInPlace (.var 0 : PV1Term false (ctx + 2)) = PV1Term.var := by
          funext j; cases j using Fin.cases <;> rfl
        rw [h, bussForm_subst_id_pub]
      -- First derive `goal` from `s` assuming `opt2` fails (i.e., keep `goal` in Δ while trying `opt2`!).
      have htryS : Ti2Proof i [.le (addTerm cost2 (.var 1)) C2, feas2, γ0] [opt2, goal] := by
        have hopt2_eq : opt2 = .conj feas2
            (.impl (feas2.subst (substZeroInPlace next2))
              (.impl (.le next2 B2) (.le cost2 (cost2.subst (substZeroInPlace next2))))) := by
          simp only [opt2, SyntacticPLSInstance.localOpt, BussForm.rename, feas2, cost2, next2, B2, B1,
            bussForm_subst_next_shift1, pv1Term_subst_next_shift1, pv1Term_rename_succ_shift1]
        rw [hopt2_eq]
        apply LKBProof.conjR (fun d hd => by
            rcases List.mem_cons.mp hd with rfl | h'; exact hgoal_sig; cases h')
        · exact .ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hfeas2_sig
        · apply LKBProof.implR (by rw [isLowerKb_subst, isLowerKb_rename]; exact inst.hFeas)
          apply LKBProof.implR (isLowerKb_of_isSigma0b i rfl)
          -- Now in `Γ`: `next2 ≤ B2`, `feas2(next2)`, `cost2 + k ≤ C2`, `feas2`, `γ0`
          -- Cut on `ArithBasicAx.ltSucc cost2 (cost2(next2))`: `cost2 ≤ cost2(next2) ∨ succ(cost2(next2)) ≤ cost2`.
          apply LKBProof.cut (.disj (.le cost2 (cost2.subst (substZeroInPlace next2)))
              (.le (succTerm (cost2.subst (substZeroInPlace next2))) cost2))
            (isSigmaKb_of_isSigma0b i rfl)
          · exact .arithAx (.ltSucc cost2 (cost2.subst (substZeroInPlace next2))) List.mem_cons_self
          · apply LKBProof.disjL (isSigmaKb_of_isSigma0b i rfl) (isSigmaKb_of_isSigma0b i rfl)
            · exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b i rfl)
            · -- `succ(cost(next s)) ≤ cost(s)`: witness `goal` with `next2`!
              apply LKBProof.weaken (Δ₁ := [goal]) (fun g hg => hg)
                (fun d hd => by
                  rcases List.mem_cons.mp hd with rfl | h'
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · cases h')
                (fun d hd => by rcases List.mem_cons.mp hd with rfl | h'; exact hgoal_sig; cases h')
              rw [hGoal_ren]
              apply LKBProof.exBR next2 hi (fun _ h => by cases h)
                (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self (isSigmaKb_of_isSigma0b i rfl))
              rw [hGoal_sub next2]
              apply LKBProof.conjR (fun _ h => by cases h)
                (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
                  (isSigmaKb_of_isLowerKb (by rw [isLowerKb_subst, isLowerKb_rename]; exact inst.hFeas)))
              apply LKBProof.disjR
              -- Goal: `cost2(next2) + succ k ≤ C2`!
              have hΔ1 : AllSigmaKb i [opt2.subst (substZeroInPlace next2)] := fun d hd => by
                rcases List.mem_cons.mp hd with rfl | h'; rw [isSigmaKb_subst]; exact hopt2_sig; cases h'
              apply lkb_leTrans hΔ1 _ (addTerm cost2 (.var 1)) _
              · exact lkb_le_of_eq_left hΔ1
                  (ti2_add_succ_right hΔ1 (cost2.subst (substZeroInPlace next2)) (.var 1))
                  (lkb_arithImpl hΔ1 rfl rfl
                    (.addMonoLeft (succTerm (cost2.subst (substZeroInPlace next2))) cost2 (.var 1))
                    (.ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b i rfl)))
              · exact .ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                  List.mem_cons_self (isSigmaKb_of_isSigma0b i rfl)
      -- Now cut `opt2` from `htryS` to prove `goal` unconditionally!
      apply LKBProof.cut opt2 hopt2_sig htryS
      rw [hGoal_ren]
      apply LKBProof.exBR (.var 0) hi (fun _ h => by cases h)
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          List.mem_cons_self (isSigmaKb_of_isSigma0b i rfl))
      rw [hGoal_sub (.var 0), hsub_var0 feas2, hsub_var0 opt2]
      apply LKBProof.conjR (fun _ h => by cases h)
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self hfeas2_sig)
      apply LKBProof.disjR
      exact .ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hopt2_sig
    · -- Case 2: `opt2` already holds! Witness `goal` with `var 0` (`s`)!
      have hfeas2_sig : IsSigmaKb i feas2 = true :=
        isSigmaKb_of_isLowerKb (by rw [isLowerKb_rename]; exact inst.hFeas)
      have hsub_var0 : ∀ (ψ : BussForm (ctx + 2)), ψ.subst (substZeroInPlace (.var 0)) = ψ := by
        intro ψ
        have h : substZeroInPlace (.var 0 : PV1Term false (ctx + 2)) = PV1Term.var := by
          funext j; cases j using Fin.cases <;> rfl
        rw [h, bussForm_subst_id_pub]
      rw [hGoal_ren]
      apply LKBProof.exBR (.var 0) hi (fun _ h => by cases h)
        (.ax (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          List.mem_cons_self (isSigmaKb_of_isSigma0b i rfl))
      rw [hGoal_sub (.var 0), hsub_var0 feas2, hsub_var0 opt2]
      apply LKBProof.conjR (fun _ h => by cases h)
        (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self hfeas2_sig)
      apply LKBProof.disjR
      exact .ax List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) hopt2_sig
  -- Combine Base + Step via linear `Σᵢᵇ-IND` up to `succTerm inst.costBound`!
  have hInd : Ti2Proof i [] [inv.subst (substOne (succTerm inst.costBound))] :=
    LKBProof.ind inv (succTerm inst.costBound) rfl hinv_sig (fun _ h => by cases h) hBase hStep
  -- Cut `inv(succTerm inst.costBound)` to conclude `∃ s ≤ B, localOpt(s)`!
  apply LKBProof.cut (inv.subst (substOne (succTerm inst.costBound)))
    (by rw [isSigmaKb_subst]; exact hinv_sig)
    (LKBProof.weaken (fun _ h => h) (fun d hd => by
        rcases List.mem_cons.mp hd with rfl | h'; exact List.mem_cons_self; cases h')
      (fun d hd => by
        rcases List.mem_cons.mp hd with rfl | h'; rw [isSigmaKb_subst]; exact hinv_sig; cases h') hInd)
  rw [hinv_sub_term (succTerm inst.costBound)]
  apply LKBProof.exBL hi
  rw [List.map_nil, List.map_cons, List.map_nil]
  have hGoal_ren : (BussForm.exB inst.solBound inst.localOpt).rename Fin.succ =
      .exB B1 (inst.localOpt.rename (liftRen Fin.succ)) := rfl
  have hGoal_sig : IsSigmaKb i ((BussForm.exB inst.solBound inst.localOpt).rename Fin.succ) = true := by
    rw [isSigmaKb_rename]
    cases i with
    | zero => omega
    | succ lvl => rw [isSigmaKb_exB_succ_eq]; exact inst.isSigmaKb_localOpt
  apply LKBProof.weaken
    (Γ₁ := [.conj inst.feasible (.disj (.le (addTerm inst.costTerm ((succTerm inst.costBound).rename Fin.succ))
      (inst.costBound.rename Fin.succ)) inst.localOpt), .le (.var 0) B1])
    (Δ₁ := [(BussForm.exB inst.solBound inst.localOpt).rename Fin.succ])
    (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hg' with rfl | h'; exact List.mem_cons_self; cases h')
    (fun d hd => hd) (fun d hd => by
      rcases List.mem_cons.mp hd with rfl | h'; exact hGoal_sig; cases h')
  apply LKBProof.conjL
  apply LKBProof.weaken
    (Γ₁ := [.disj (.le (addTerm inst.costTerm ((succTerm inst.costBound).rename Fin.succ)) C1)
      inst.localOpt, .le (.var 0) B1])
    (Δ₁ := [(BussForm.exB inst.solBound inst.localOpt).rename Fin.succ])
    (fun g hg => by
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp hg' with rfl | h'
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · cases h')
    (fun d hd => hd) (fun d hd => by
      rcases List.mem_cons.mp hd with rfl | h'; exact hGoal_sig; cases h')
  apply LKBProof.disjL (isSigmaKb_of_isSigma0b i rfl) inst.isSigmaKb_localOpt
  · -- Impossible branch: `cost(s) + succ(C) ≤ C` contradicts `ArithBasicAx.succGtSelf C1`!
    have hsucc_eq : (succTerm inst.costBound).rename Fin.succ = succTerm C1 := by
      simp only [succTerm, C1, PV1Term.rename]
    have hΔG : AllSigmaKb i [(BussForm.exB inst.solBound inst.localOpt).rename Fin.succ] := fun d hd => by
      rcases List.mem_cons.mp hd with rfl | h'; exact hGoal_sig; cases h'
    exact LKBProof.cut (.neg (.le (succTerm C1) C1)) (isSigmaKb_of_isSigma0b i rfl)
      (.arithAx (.succGtSelf C1) List.mem_cons_self)
      (.negL (isLowerKb_of_isSigma0b i rfl)
        (lkb_leTrans hΔG _ (addTerm inst.costTerm (succTerm C1)) _
          (lkb_le_of_eq_right hΔG
            (.arithAx (.addComm (succTerm C1) inst.costTerm) List.mem_cons_self)
            (.arithAx (.addLeLeft (succTerm C1) inst.costTerm) List.mem_cons_self))
          (by rw [← hsucc_eq]; exact .ax List.mem_cons_self List.mem_cons_self (isSigmaKb_of_isSigma0b i rfl))))
  · -- Local-optimum branch: witness `∃ s ≤ B, localOpt(s)` with `var 0`!
    rw [hGoal_ren]
    apply LKBProof.exBR (.var 0) hi (fun _ h => by cases h)
      (.ax (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self (isSigmaKb_of_isSigma0b i rfl))
    have hsub : (inst.localOpt.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = inst.localOpt := by
      rw [bussForm_subst_rename_pub]
      have h : (substOne (.var 0 : PV1Term false (ctx + 1)) ∘ liftRen Fin.succ) = PV1Term.var := by
        funext j; cases j using Fin.cases <;> rfl
      rw [h, bussForm_subst_id_pub]
    rw [hsub]
    exact .ax List.mem_cons_self List.mem_cons_self inst.isSigmaKb_localOpt

/-- Compile any `SyntacticPLSInstance (lvl + 1) ctx` into a semantic `OraclePLSInstance lvl ctx`
(`PLS^{Σᵖ_{lvl}}`) using `lowerKbDecider lvl inst.feasible`. -/
def toOraclePLS_i {lvl ctx : Nat}
    (inst : SyntacticPLSInstance (lvl + 1) ctx) : OraclePLSInstance lvl ctx where
  solBound := .ofPV1 lvl inst.solBound.toFunc
  costBound := .ofPV1 lvl (succTerm inst.costBound).toFunc
  init := .ofPV1 lvl inst.initTerm.toFunc
  cost :=
    iteOPV1_i (lowerKbDecider lvl inst.feasible)
      (.ofPV1 lvl inst.costTerm.toFunc)
      (.comp (.ofPV1 lvl (succTerm inst.costBound).toFunc) (fun i => .proj i.succ))
  next :=
    let nxt : OraclePV1Func_i lvl (ctx + 1) := .ofPV1 lvl inst.nextTerm.toFunc
    let feasNxt : OraclePV1Func_i lvl (ctx + 1) :=
      .comp (lowerKbDecider lvl inst.feasible) (Fin.cases nxt (fun i => .proj i.succ))
    let inBnd : OraclePV1Func_i lvl (ctx + 1) :=
      .comp .leB (vec2 nxt (.comp (.ofPV1 lvl inst.solBound.toFunc) (fun i => .proj i.succ)))
    iteOPV1_i (andBoolOPV1_i feasNxt inBnd) nxt (.proj 0)
  proj := .proj 0

/-- Every feasible local optimum of `toOraclePLS_i inst` (in particular, any local optimum with cost
`≤ costBound`, reachable by descent from `initTerm`) satisfies `inst.IsLocalOptimum`. -/
theorem toOraclePLS_i_localOpt_spec {lvl ctx : Nat}
    (inst : SyntacticPLSInstance (lvl + 1) ctx) (ρ : Fin ctx → Nat) (s : Nat)
    (hopt : (toOraclePLS_i inst).IsLocalOpt ρ s)
    (hfeas : Sat (consEnv s ρ) inst.feasible)
    (hcost : evalTermPure (consEnv s ρ) inst.costTerm ≤ evalTermPure ρ inst.costBound) :
    inst.IsLocalOptimum ρ s := by
  have hs_le : s ≤ evalTermPure ρ inst.solBound := by
    simpa only [toOraclePLS_i, evalOPV1_i_ofPV1, evalPV1Pure_termToFunc] using hopt.1
  refine ⟨hs_le, hfeas, fun hfnxt hnle => ?_⟩
  have hfnxt' : Sat (consEnv (evalTermPure (consEnv s ρ) inst.nextTerm) ρ) inst.feasible :=
    (sat_substZeroInPlace_pub s ρ inst.nextTerm inst.feasible).mp hfnxt
  have hnle' : evalTermPure (consEnv s ρ) inst.nextTerm ≤ evalTermPure ρ inst.solBound := by
    simpa only [Sat, evalTermPure, evalTerm_rename, consEnv_succ] using hnle
  have hnext_eq : (toOraclePLS_i inst).evalNext ρ s = evalTermPure (consEnv s ρ) inst.nextTerm := by
    dsimp only [OraclePLSInstance.evalNext, toOraclePLS_i]
    have harg : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (.ofPV1 lvl inst.nextTerm.toFunc)
        (fun i => .proj i.succ) j) (consEnv s ρ)) =
        consEnv (evalTermPure (consEnv s ρ) inst.nextTerm) ρ := by
      funext j; cases j using Fin.cases with
      | zero => simp [evalOPV1_i_ofPV1, evalPV1Pure_termToFunc]
      | succ _ => rfl
    simp only [evalOPV1_i_ite, evalOPV1_i_andBool, evalOPV1_i, harg, evalOPV1_i_ofPV1,
      evalPV1Pure_termToFunc, vec2_zero, vec2_one, consEnv_succ,
      (oracleCheckers_correct lvl).2.2.1 inst.feasible _ inst.hFeas,
      (evalBussFormBool_iff_sat _ inst.feasible).mpr hfnxt', hnle', ↓reduceIte, Nat.one_ne_zero]
    exact Nat.min_eq_left hnle'
  have hc_s : (toOraclePLS_i inst).evalCost ρ s = evalTermPure (consEnv s ρ) inst.costTerm := by
    dsimp only [OraclePLSInstance.evalCost, toOraclePLS_i]
    simp only [evalOPV1_i_ite, (oracleCheckers_correct lvl).2.2.1 inst.feasible _ inst.hFeas,
      (evalBussFormBool_iff_sat _ inst.feasible).mpr hfeas, ↓reduceIte, Nat.one_ne_zero,
      evalOPV1_i_ofPV1, evalPV1Pure_termToFunc, evalTermPure_succTerm]
    exact Nat.min_eq_left (by omega)
  have hc_n : (toOraclePLS_i inst).evalCost ρ (evalTermPure (consEnv s ρ) inst.nextTerm) ≤
      evalTermPure (consEnv (evalTermPure (consEnv s ρ) inst.nextTerm) ρ) inst.costTerm := by
    dsimp only [OraclePLSInstance.evalCost, toOraclePLS_i]
    simp only [evalOPV1_i_ite, (oracleCheckers_correct lvl).2.2.1 inst.feasible _ inst.hFeas,
      (evalBussFormBool_iff_sat _ inst.feasible).mpr hfnxt', ↓reduceIte, Nat.one_ne_zero,
      evalOPV1_i_ofPV1, evalPV1Pure_termToFunc]
    exact Nat.min_le_left _ _
  have hle_opt := hopt.2
  rw [hnext_eq, hc_s] at hle_opt
  have hsub_cost : evalTermPure (consEnv s ρ) (inst.costTerm.subst (substZeroInPlace inst.nextTerm)) =
      evalTermPure (consEnv (evalTermPure (consEnv s ρ) inst.nextTerm) ρ) inst.costTerm := by
    rw [evalTermPure, evalTerm_subst]; congr 1; funext j; cases j using Fin.cases <;> rfl
  change evalTermPure (consEnv s ρ) inst.costTerm ≤
    evalTermPure (consEnv s ρ) (inst.costTerm.subst (substZeroInPlace inst.nextTerm))
  rw [hsub_cost]
  exact Nat.le_trans hle_opt hc_n

/-! ### Theorem 3 Direction 2: Uniform `OraclePLSInstance lvl` Combinators & `Tⁱ₂ → PLS^{Σᵖ_{i-1}}` Witnessing -/

/-- Sequent-witnessing specification for an `OraclePLSInstance lvl (ctx + 1)` (`PLS^{Σᵖ_{lvl}}`):
every local optimum `s` at `(w, ρ)` with `witnessAllK ρ w Γ = true` projects to a valid
`witnessAnyK ρ · Δ = true` witness. -/
def IsPLSSeqWitness {lvl ctx : Nat} (Γ Δ : List (BussForm ctx))
    (P : OraclePLSInstance lvl (ctx + 1)) : Prop :=
  ∀ (ρ : Fin ctx → Nat) (w s : Nat),
    witnessAllK ρ w Γ = true →
    P.IsLocalOpt (consEnv w ρ) s →
    witnessAnyK ρ (evalOPV1_i P.proj (consEnv s (consEnv w ρ))) Δ = true

/-- Lift any `OraclePV1Func_i lvl k` function to a trivial 0-step `OraclePLSInstance lvl k`. -/
def oplsOfFunc {lvl k : Nat} (f : OraclePV1Func_i lvl k) : OraclePLSInstance lvl k where
  solBound := .zero k
  costBound := .zero k
  init := .zero k
  cost := .zero (k + 1)
  next := .zero (k + 1)
  proj := .comp f (fun i => .proj i.succ)

/-- Every local optimum of `oplsOfFunc f` projects to `evalOPV1_i f xs`. -/
theorem evalOPV1_i_oplsOfFunc_proj {lvl k : Nat} (f : OraclePV1Func_i lvl k)
    (xs : Fin k → Nat) (s : Nat) :
    evalOPV1_i (oplsOfFunc f).proj (consEnv s xs) = evalOPV1_i f xs := by
  simp only [oplsOfFunc, evalOPV1_i, consEnv_succ]

/-- Post-compose the projection of an `OraclePLSInstance lvl k` with `g(y, xs)`. -/
def oplsMap {lvl k : Nat} (g : OraclePV1Func_i lvl (k + 1))
    (P : OraclePLSInstance lvl k) : OraclePLSInstance lvl k where
  solBound := P.solBound
  costBound := P.costBound
  init := P.init
  cost := P.cost
  next := P.next
  proj := .comp g (Fin.cases P.proj (fun i => .proj i.succ))

/-- Local optima of `oplsMap g P` coincide with local optima of `P`, with transformed projection. -/
theorem oplsMap_spec {lvl k : Nat} (g : OraclePV1Func_i lvl (k + 1))
    (P : OraclePLSInstance lvl k) (xs : Fin k → Nat) (s : Nat) :
    ((oplsMap g P).IsLocalOpt xs s ↔ P.IsLocalOpt xs s) ∧
    evalOPV1_i (oplsMap g P).proj (consEnv s xs) =
      evalOPV1_i g (consEnv (evalOPV1_i P.proj (consEnv s xs)) xs) := by
  refine ⟨Iff.rfl, ?_⟩
  dsimp only [oplsMap]; rw [evalOPV1_i]; congr 1; funext j; cases j using Fin.cases <;> rfl

/-- Pre-compose all components of an `OraclePLSInstance lvl m` with argument map `args`. -/
def oplsPrecomp {lvl k m : Nat} (args : Fin m → OraclePV1Func_i lvl k)
    (P : OraclePLSInstance lvl m) : OraclePLSInstance lvl k where
  solBound := .comp P.solBound args
  costBound := .comp P.costBound args
  init := .comp P.init args
  cost := .comp P.cost (Fin.cases (.proj 0) (fun j => .comp (args j) (fun i => .proj i.succ)))
  next := .comp P.next (Fin.cases (.proj 0) (fun j => .comp (args j) (fun i => .proj i.succ)))
  proj := .comp P.proj (Fin.cases (.proj 0) (fun j => .comp (args j) (fun i => .proj i.succ)))

/-- Local optima and projections of `oplsPrecomp args P` evaluate `P` at `fun j => evalOPV1_i (args j) xs`. -/
theorem oplsPrecomp_spec {lvl k m : Nat} (args : Fin m → OraclePV1Func_i lvl k)
    (P : OraclePLSInstance lvl m) (xs : Fin k → Nat) (s : Nat) :
    let ys := fun j => evalOPV1_i (args j) xs
    ((oplsPrecomp args P).IsLocalOpt xs s ↔ P.IsLocalOpt ys s) ∧
    evalOPV1_i (oplsPrecomp args P).proj (consEnv s xs) = evalOPV1_i P.proj (consEnv s ys) := by
  intro ys
  have harg : ∀ (t : Nat), (fun j => evalOPV1_i (lvl := lvl)
      (Fin.cases (.proj 0) (fun q => .comp (args q) (fun i => .proj i.succ)) j) (consEnv t xs)) =
      consEnv t ys := by
    intro t; funext j; cases j using Fin.cases with
    | zero => rfl
    | succ q => simp only [Fin.cases_succ, consEnv_succ, evalOPV1_i, ys]
  have hc : ∀ t, (oplsPrecomp args P).evalCost xs t = P.evalCost ys t := fun t => by
    simp only [OraclePLSInstance.evalCost, oplsPrecomp, evalOPV1_i, harg t]; rfl
  have hn : (oplsPrecomp args P).evalNext xs s = P.evalNext ys s := by
    simp only [OraclePLSInstance.evalNext, oplsPrecomp, evalOPV1_i, harg s]; rfl
  refine ⟨?_, ?_⟩
  · simp only [OraclePLSInstance.IsLocalOpt, hc, hn]; rfl
  · simp only [oplsPrecomp, evalOPV1_i, harg s]

/-- Conditional branch between two `OraclePLSInstance lvl k` instances on a guard `cond`. -/
def oplsBranch {lvl k : Nat} (cond : OraclePV1Func_i lvl k)
    (P₁ P₂ : OraclePLSInstance lvl k) : OraclePLSInstance lvl k where
  solBound := iteOPV1_i cond P₁.solBound P₂.solBound
  costBound := iteOPV1_i cond P₁.costBound P₂.costBound
  init := iteOPV1_i cond P₁.init P₂.init
  cost := iteOPV1_i (.comp cond (fun i => .proj i.succ)) P₁.cost P₂.cost
  next := iteOPV1_i (.comp cond (fun i => .proj i.succ)) P₁.next P₂.next
  proj := iteOPV1_i (.comp cond (fun i => .proj i.succ)) P₁.proj P₂.proj

/-- Exact specification of `oplsBranch cond P₁ P₂` in both the `cond ≠ 0` and `cond = 0` cases. -/
theorem oplsBranch_spec {lvl k : Nat} (cond : OraclePV1Func_i lvl k)
    (P₁ P₂ : OraclePLSInstance lvl k) (xs : Fin k → Nat) (s : Nat) :
    (evalOPV1_i cond xs ≠ 0 →
      ((oplsBranch cond P₁ P₂).IsLocalOpt xs s ↔ P₁.IsLocalOpt xs s) ∧
      evalOPV1_i (oplsBranch cond P₁ P₂).proj (consEnv s xs) = evalOPV1_i P₁.proj (consEnv s xs)) ∧
    (evalOPV1_i cond xs = 0 →
      ((oplsBranch cond P₁ P₂).IsLocalOpt xs s ↔ P₂.IsLocalOpt xs s) ∧
      evalOPV1_i (oplsBranch cond P₁ P₂).proj (consEnv s xs) = evalOPV1_i P₂.proj (consEnv s xs)) := by
  constructor
  · intro hne
    have hc : ∀ t, (oplsBranch cond P₁ P₂).evalCost xs t = P₁.evalCost xs t := fun t => by
      simp only [OraclePLSInstance.evalCost, oplsBranch, evalOPV1_i_ite, evalOPV1_i, consEnv_succ,
        hne, ↓reduceIte]
    have hn : (oplsBranch cond P₁ P₂).evalNext xs s = P₁.evalNext xs s := by
      simp only [OraclePLSInstance.evalNext, oplsBranch, evalOPV1_i_ite, evalOPV1_i, consEnv_succ,
        hne, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [OraclePLSInstance.IsLocalOpt, OraclePLSInstance.IsLocalOpt, hc, hc, hn]
      simp only [oplsBranch, evalOPV1_i_ite, hne, ↓reduceIte]
    · simp only [oplsBranch, evalOPV1_i_ite, evalOPV1_i, consEnv_succ, hne, ↓reduceIte]
  · intro h0
    have hc : ∀ t, (oplsBranch cond P₁ P₂).evalCost xs t = P₂.evalCost xs t := fun t => by
      simp only [OraclePLSInstance.evalCost, oplsBranch, evalOPV1_i_ite, evalOPV1_i, consEnv_succ,
        h0, ↓reduceIte]
    have hn : (oplsBranch cond P₁ P₂).evalNext xs s = P₂.evalNext xs s := by
      simp only [OraclePLSInstance.evalNext, oplsBranch, evalOPV1_i_ite, evalOPV1_i, consEnv_succ,
        h0, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [OraclePLSInstance.IsLocalOpt, OraclePLSInstance.IsLocalOpt, hc, hc, hn]
      simp only [oplsBranch, evalOPV1_i_ite, h0, ↓reduceIte]
    · simp only [oplsBranch, evalOPV1_i_ite, evalOPV1_i, consEnv_succ, h0, ↓reduceIte]

private theorem padAppendNat_lt_of_hi_lt {wm a₁ b₁ a₂ b₂ : Nat}
    (ha : a₁ < a₂) (hb1 : bitLen b₁ ≤ bitLen wm) (hb2 : bitLen b₂ ≤ bitLen wm) :
    padAppendNat wm a₁ b₁ < padAppendNat wm a₂ b₂ := by
  unfold padAppendNat; dsimp only
  have h1 : b₁ < 2 ^ bitLen wm := bitLen_le_iff_lt_two_pow.mp hb1
  have h2 : b₂ < 2 ^ bitLen wm := bitLen_le_iff_lt_two_pow.mp hb2
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hmul : (a₁ + 1) * 2 ^ bitLen wm ≤ a₂ * 2 ^ bitLen wm := Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private theorem padAppendNat_lt_of_lo_lt {wm a b₁ b₂ : Nat}
    (hb : b₁ < b₂) (hb2 : bitLen b₂ ≤ bitLen wm) :
    padAppendNat wm a b₁ < padAppendNat wm a b₂ := by
  unfold padAppendNat; dsimp only
  have h1 : b₁ < 2 ^ bitLen wm := Nat.lt_trans hb (bitLen_le_iff_lt_two_pow.mp hb2)
  have h2 : b₂ < 2 ^ bitLen wm := bitLen_le_iff_lt_two_pow.mp hb2
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]; omega

private theorem padAppendNat_le_of_le {wm a₁ b₁ a₂ b₂ : Nat}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hb2 : bitLen b₂ ≤ bitLen wm) :
    padAppendNat wm a₁ b₁ ≤ padAppendNat wm a₂ b₂ := by
  unfold padAppendNat; dsimp only
  have h1 : b₁ < 2 ^ bitLen wm := Nat.lt_of_le_of_lt hb (bitLen_le_iff_lt_two_pow.mp hb2)
  have h2 : b₂ < 2 ^ bitLen wm := bitLen_le_iff_lt_two_pow.mp hb2
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  have hmul := Nat.mul_le_mul_right (2 ^ bitLen wm) ha
  omega

/-- Polynomial upper envelope on `bitLen (evalOPV1_i f (consEnv y xs))` given `bitLen y ≤ py.eval (maxBitLen xs)`. -/
private theorem opv1_bitLen_cons_poly {lvl k : Nat} (f : OraclePV1Func_i lvl (k + 1))
    (py : PolyBound) (y : Nat) (xs : Fin k → Nat) (hy : bitLen y ≤ py.eval (maxBitLen xs)) :
    bitLen (evalOPV1_i f (consEnv y xs)) ≤ ((opv1LenPoly f).comp (py.max PolyBound.id)).eval (maxBitLen xs) := by
  have hmb : maxBitLen (consEnv y xs) ≤ (py.max PolyBound.id).eval (maxBitLen xs) := by
    rw [maxBitLen_consEnv]
    exact Nat.max_le.mpr ⟨Nat.le_trans hy (PolyBound.le_eval_max_left _ _ _),
      Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _) (PolyBound.le_eval_max_right _ _ _)⟩
  exact Nat.le_trans (opv1_poly_bitLen f (consEnv y xs))
    (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))

/-- Sequential composition `oplsSeqCompose P₁ P₂` of two `OraclePLSInstance lvl` problems where
`P₂` receives `(P₁.proj(s₁, xs), xs)`. Any local optimum `s` yields a local optimum `s₁` of `P₁`
AND a local optimum `s₂` of `P₂` at `y = P₁.proj(s₁, xs)`, with output `pairNat y (P₂.proj(s₂, y, xs))`. -/
def oplsSeqCompose {lvl k : Nat} (P₁ : OraclePLSInstance lvl k)
    (P₂ : OraclePLSInstance lvl (k + 1)) : OraclePLSInstance lvl k :=
  let pS1 := opv1LenPoly P₁.solBound
  let pY := (opv1LenPoly P₁.proj).comp (pS1.max PolyBound.id)
  let pS2 := (opv1LenPoly P₂.solBound).comp (pY.max PolyBound.id)
  let pC2 := (opv1LenPoly P₂.costBound).comp (pY.max PolyBound.id)
  let pSol := (((pS1.max pS2).add (pS1.max pS2)).add (PolyBound.const 1))
  let solBd : OraclePV1Func_i lvl k := .ofPV1 lvl (polyBoundFunc k pSol)
  let c2Max : OraclePV1Func_i lvl k := .ofPV1 lvl (polyBoundFunc k pC2)
  let c2Max1 : OraclePV1Func_i lvl (k + 1) := .comp c2Max (fun i => .proj i.succ)
  let b1_1 : OraclePV1Func_i lvl (k + 1) := .comp P₁.solBound (fun i => .proj i.succ)
  let cb1_1 : OraclePV1Func_i lvl (k + 1) := .comp P₁.costBound (fun i => .proj i.succ)
  let s1 : OraclePV1Func_i lvl (k + 1) := minOPV1_i (fstOPV1_i (.proj 0)) b1_1
  let y1 : OraclePV1Func_i lvl (k + 1) := .comp P₁.proj (Fin.cases s1 (fun i => .proj i.succ))
  let b2 : OraclePV1Func_i lvl (k + 1) := .comp P₂.solBound (Fin.cases y1 (fun i => .proj i.succ))
  let cb2 : OraclePV1Func_i lvl (k + 1) := .comp P₂.costBound (Fin.cases y1 (fun i => .proj i.succ))
  let s2 : OraclePV1Func_i lvl (k + 1) := minOPV1_i (sndOPV1_i (.proj 0)) b2
  let c1 : OraclePV1Func_i lvl (k + 1) :=
    minOPV1_i (.comp P₁.cost (Fin.cases s1 (fun i => .proj i.succ))) cb1_1
  let c2 : OraclePV1Func_i lvl (k + 1) :=
    minOPV1_i (.comp P₂.cost (Fin.cases s2 (Fin.cases y1 (fun i => .proj i.succ)))) cb2
  let n1 : OraclePV1Func_i lvl (k + 1) :=
    minOPV1_i (.comp P₁.next (Fin.cases s1 (fun i => .proj i.succ))) b1_1
  let cn1 : OraclePV1Func_i lvl (k + 1) :=
    minOPV1_i (.comp P₁.cost (Fin.cases n1 (fun i => .proj i.succ))) cb1_1
  let n2 : OraclePV1Func_i lvl (k + 1) :=
    minOPV1_i (.comp P₂.next (Fin.cases s2 (Fin.cases y1 (fun i => .proj i.succ)))) b2
  let y1N : OraclePV1Func_i lvl (k + 1) := .comp P₁.proj (Fin.cases n1 (fun i => .proj i.succ))
  let init2N : OraclePV1Func_i lvl (k + 1) :=
    minOPV1_i (.comp P₂.init (Fin.cases y1N (fun i => .proj i.succ)))
      (.comp P₂.solBound (Fin.cases y1N (fun i => .proj i.succ)))
  let costFn : OraclePV1Func_i lvl (k + 1) :=
    .comp (.ofPV1 lvl padAppendPV1Func) (vec3 c2Max1 c1 c2)
  let costBd : OraclePV1Func_i lvl k :=
    .comp (.ofPV1 lvl padAppendPV1Func) (vec3 c2Max P₁.costBound c2Max)
  let nextFn : OraclePV1Func_i lvl (k + 1) :=
    iteOPV1_i (ltOPV1_i cn1 c1) (pairOPV1_i n1 init2N) (pairOPV1_i s1 n2)
  let projFn : OraclePV1Func_i lvl (k + 1) :=
    pairOPV1_i y1 (.comp P₂.proj (Fin.cases s2 (Fin.cases y1 (fun i => .proj i.succ))))
  { solBound := solBd, costBound := costBd, init := .zero k,
    cost := costFn, next := nextFn, proj := projFn }

/-- Exact specification of `oplsSeqCompose P₁ P₂`: every local optimum `s` produces a local
optimum `s₁` of `P₁` and a local optimum `s₂` of `P₂` at `y = P₁.proj(s₁, xs)` whose outputs are
paired in `proj(s, xs)`. -/
theorem oplsSeqCompose_spec {lvl k : Nat} (P₁ : OraclePLSInstance lvl k)
    (P₂ : OraclePLSInstance lvl (k + 1)) (xs : Fin k → Nat) (s : Nat)
    (hopt : (oplsSeqCompose P₁ P₂).IsLocalOpt xs s) :
    ∃ s₁ s₂ : Nat,
      P₁.IsLocalOpt xs s₁ ∧
      P₂.IsLocalOpt (consEnv (evalOPV1_i P₁.proj (consEnv s₁ xs)) xs) s₂ ∧
      evalOPV1_i (oplsSeqCompose P₁ P₂).proj (consEnv s xs) =
        pairNat (evalOPV1_i P₁.proj (consEnv s₁ xs))
          (evalOPV1_i P₂.proj (consEnv s₂ (consEnv (evalOPV1_i P₁.proj (consEnv s₁ xs)) xs))) := by
  let pS1 := opv1LenPoly P₁.solBound
  let pY := (opv1LenPoly P₁.proj).comp (pS1.max PolyBound.id)
  let pS2 := (opv1LenPoly P₂.solBound).comp (pY.max PolyBound.id)
  let pC2 := (opv1LenPoly P₂.costBound).comp (pY.max PolyBound.id)
  let pSol := (((pS1.max pS2).add (pS1.max pS2)).add (PolyBound.const 1))
  let solBdV := evalPV1Pure (polyBoundFunc k pSol) xs
  let c2MaxV := evalPV1Pure (polyBoundFunc k pC2) xs
  have hfit_c2 : ∀ (t₁ t₂ : Nat), t₁ ≤ evalOPV1_i P₁.solBound xs →
      P₂.evalCost (consEnv (evalOPV1_i P₁.proj (consEnv t₁ xs)) xs) t₂ ≤ c2MaxV ∧
      bitLen (P₂.evalCost (consEnv (evalOPV1_i P₁.proj (consEnv t₁ xs)) xs) t₂) ≤ bitLen c2MaxV := by
    intro t₁ t₂ ht1
    have ht1_bl : bitLen t₁ ≤ pS1.eval (maxBitLen xs) :=
      Nat.le_trans (bitLen_mono ht1) (opv1_poly_bitLen P₁.solBound xs)
    have hy_bl : bitLen (evalOPV1_i P₁.proj (consEnv t₁ xs)) ≤ pY.eval (maxBitLen xs) :=
      opv1_bitLen_cons_poly P₁.proj pS1 t₁ xs ht1_bl
    have hcb_bl : bitLen (P₂.evalCost (consEnv (evalOPV1_i P₁.proj (consEnv t₁ xs)) xs) t₂) ≤
        pC2.eval (maxBitLen xs) :=
      Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
        (opv1_bitLen_cons_poly P₂.costBound pY _ xs hy_bl)
    have hle : P₂.evalCost (consEnv (evalOPV1_i P₁.proj (consEnv t₁ xs)) xs) t₂ ≤ c2MaxV :=
      le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily pC2 hcb_bl
    exact ⟨hle, bitLen_mono hle⟩
  have hfit_pair : ∀ (t₁ t₂ : Nat), t₁ ≤ evalOPV1_i P₁.solBound xs →
      t₂ ≤ evalOPV1_i P₂.solBound (consEnv (evalOPV1_i P₁.proj (consEnv t₁ xs)) xs) →
      pairNat t₁ t₂ ≤ solBdV := by
    intro t₁ t₂ ht1 ht2
    have ht1_bl : bitLen t₁ ≤ pS1.eval (maxBitLen xs) :=
      Nat.le_trans (bitLen_mono ht1) (opv1_poly_bitLen P₁.solBound xs)
    have hy_bl : bitLen (evalOPV1_i P₁.proj (consEnv t₁ xs)) ≤ pY.eval (maxBitLen xs) :=
      opv1_bitLen_cons_poly P₁.proj pS1 t₁ xs ht1_bl
    have ht2_bl : bitLen t₂ ≤ pS2.eval (maxBitLen xs) :=
      Nat.le_trans (bitLen_mono ht2) (opv1_bitLen_cons_poly P₂.solBound pY _ xs hy_bl)
    exact le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily pSol
      (pair_bitLen_poly_bound ht1_bl ht2_bl)
  have hcost_at : ∀ u : Nat,
      let u1 := min (fstNat u) (evalOPV1_i P₁.solBound xs)
      let uy := evalOPV1_i P₁.proj (consEnv u1 xs)
      let u2 := min (sndNat u) (evalOPV1_i P₂.solBound (consEnv uy xs))
      (oplsSeqCompose P₁ P₂).evalCost xs u =
        padAppendNat c2MaxV (P₁.evalCost xs u1) (P₂.evalCost (consEnv uy xs) u2) := by
    intro u
    set u1 := min (fstNat u) (evalOPV1_i P₁.solBound xs)
    set uy := evalOPV1_i P₁.proj (consEnv u1 xs)
    set u2 := min (sndNat u) (evalOPV1_i P₂.solBound (consEnv uy xs))
    have hu1_le : u1 ≤ evalOPV1_i P₁.solBound xs := Nat.min_le_right _ _
    have hc2_fit := hfit_c2 u1 u2 hu1_le
    have hcb : padAppendNat c2MaxV (P₁.evalCost xs u1) (P₂.evalCost (consEnv uy xs) u2) ≤
        padAppendNat c2MaxV (evalOPV1_i P₁.costBound xs) c2MaxV :=
      padAppendNat_le_of_le (Nat.min_le_right _ _) hc2_fit.1 (Nat.le_refl _)
    dsimp only [OraclePLSInstance.evalCost, oplsSeqCompose]
    have hraw : evalOPV1_i (.comp (.ofPV1 lvl padAppendPV1Func) (vec3
        (.comp (.ofPV1 lvl (polyBoundFunc k pC2)) (fun i => .proj i.succ))
        (minOPV1_i (.comp P₁.cost (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
          (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
          (.comp P₁.costBound (fun i => .proj i.succ)))
        (minOPV1_i (.comp P₂.cost (Fin.cases (minOPV1_i (sndOPV1_i (.proj 0))
          (.comp P₂.solBound (Fin.cases (.comp P₁.proj (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
            (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (fun i => .proj i.succ))))
          (Fin.cases (.comp P₁.proj (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
            (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (fun i => .proj i.succ))))
          (.comp P₂.costBound (Fin.cases (.comp P₁.proj (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
            (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (fun i => .proj i.succ)))))) (consEnv u xs) =
        padAppendNat c2MaxV (P₁.evalCost xs u1) (P₂.evalCost (consEnv uy xs) u2) := by
      have ha1 : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
          (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ) j) (consEnv u xs)) =
          consEnv u1 xs := by
        funext j; cases j using Fin.cases with
        | zero => simp [evalOPV1_i_min, evalOPV1_i_fst, evalOPV1_i, u1]
        | succ _ => rfl
      have ha2 : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (sndOPV1_i (.proj 0))
          (.comp P₂.solBound (Fin.cases (.comp P₁.proj (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
            (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (fun i => .proj i.succ))))
          (Fin.cases (.comp P₁.proj (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
            (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (fun i => .proj i.succ)) j) (consEnv u xs)) = consEnv u2 (consEnv uy xs) := by
        funext j; cases j using Fin.cases with
        | zero =>
            simp only [Fin.cases_zero, evalOPV1_i_min, evalOPV1_i_snd, evalOPV1_i, consEnv_zero, u2]
            congr 1; congr 1; funext q; cases q using Fin.cases with
            | zero => simp only [Fin.cases_zero, evalOPV1_i, ha1, uy]; rfl
            | succ _ => rfl
        | succ q => cases q using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalOPV1_i, ha1, uy]; rfl
          | succ _ => rfl
      have haY : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (.comp P₁.proj (Fin.cases
          (minOPV1_i (fstOPV1_i (.proj 0)) (.comp P₁.solBound (fun i => .proj i.succ)))
          (fun i => .proj i.succ))) (fun i => .proj i.succ) j) (consEnv u xs)) = consEnv uy xs := by
        funext j; cases j using Fin.cases with
        | zero => simp only [Fin.cases_zero, evalOPV1_i, ha1, uy]; rfl
        | succ _ => rfl
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_padAppendPV1Func, vec3_zero, vec3_one,
        vec3_two, evalOPV1_i_min, ha1, ha2, haY, consEnv_succ, c2MaxV, OraclePLSInstance.evalCost]
    have hbd_ev : evalOPV1_i (.comp (.ofPV1 lvl padAppendPV1Func)
        (vec3 (.ofPV1 lvl (polyBoundFunc k pC2)) P₁.costBound (.ofPV1 lvl (polyBoundFunc k pC2)))) xs =
        padAppendNat c2MaxV (evalOPV1_i P₁.costBound xs) c2MaxV := by
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_padAppendPV1Func, vec3_zero, vec3_one,
        vec3_two, c2MaxV]
    rw [hraw, hbd_ev]
    exact Nat.min_eq_left hcb
  set s₁ := min (fstNat s) (evalOPV1_i P₁.solBound xs)
  set y := evalOPV1_i P₁.proj (consEnv s₁ xs)
  set s₂ := min (sndNat s) (evalOPV1_i P₂.solBound (consEnv y xs))
  have hs1_le : s₁ ≤ evalOPV1_i P₁.solBound xs := Nat.min_le_right _ _
  have hs2_le : s₂ ≤ evalOPV1_i P₂.solBound (consEnv y xs) := Nat.min_le_right _ _
  have hproj_eq : evalOPV1_i (oplsSeqCompose P₁ P₂).proj (consEnv s xs) =
      pairNat y (evalOPV1_i P₂.proj (consEnv s₂ (consEnv y xs))) := by
    have ha1 : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
        (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ) j) (consEnv s xs)) =
        consEnv s₁ xs := by
      funext j; cases j using Fin.cases with
      | zero => simp [evalOPV1_i_min, evalOPV1_i_fst, evalOPV1_i, s₁]
      | succ _ => rfl
    have ha2 : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (sndOPV1_i (.proj 0))
        (.comp P₂.solBound (Fin.cases (.comp P₁.proj (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
          (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
          (fun i => .proj i.succ))))
        (Fin.cases (.comp P₁.proj (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
          (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
          (fun i => .proj i.succ)) j) (consEnv s xs)) = consEnv s₂ (consEnv y xs) := by
      funext j; cases j using Fin.cases with
      | zero =>
          simp only [Fin.cases_zero, evalOPV1_i_min, evalOPV1_i_snd, evalOPV1_i, consEnv_zero, s₂]
          congr 1; congr 1; funext q; cases q using Fin.cases with
          | zero => simp only [Fin.cases_zero, evalOPV1_i, ha1, y]; rfl
          | succ _ => rfl
      | succ q => cases q using Fin.cases with
        | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalOPV1_i, ha1, y]; rfl
        | succ _ => rfl
    simp only [oplsSeqCompose, evalOPV1_i_pair, evalOPV1_i, ha1, ha2, y]
  have hnext_raw : evalOPV1_i (oplsSeqCompose P₁ P₂).next (consEnv s xs) =
      if P₁.evalCost xs (P₁.evalNext xs s₁) < P₁.evalCost xs s₁ then
        let n1 := P₁.evalNext xs s₁
        let yN := evalOPV1_i P₁.proj (consEnv n1 xs)
        pairNat n1 (min (evalOPV1_i P₂.init (consEnv yN xs)) (evalOPV1_i P₂.solBound (consEnv yN xs)))
      else pairNat s₁ (P₂.evalNext (consEnv y xs) s₂) := by
    have ha1 : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
        (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ) j) (consEnv s xs)) =
        consEnv s₁ xs := by
      funext j; cases j using Fin.cases with
      | zero => simp [evalOPV1_i_min, evalOPV1_i_fst, evalOPV1_i, s₁]
      | succ _ => rfl
    have hn1_ev : evalOPV1_i (minOPV1_i (.comp P₁.next (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
        (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
        (.comp P₁.solBound (fun i => .proj i.succ))) (consEnv s xs) = P₁.evalNext xs s₁ := by
      simp only [evalOPV1_i_min, evalOPV1_i, ha1, consEnv_succ, OraclePLSInstance.evalNext]
    have haN1 : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (.comp P₁.next
        (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0)) (.comp P₁.solBound (fun i => .proj i.succ)))
          (fun i => .proj i.succ))) (.comp P₁.solBound (fun i => .proj i.succ)))
        (fun i => .proj i.succ) j) (consEnv s xs)) = consEnv (P₁.evalNext xs s₁) xs := by
      funext j; cases j using Fin.cases with
      | zero => exact hn1_ev
      | succ _ => rfl
    have haYN : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (.comp P₁.proj (Fin.cases (minOPV1_i (.comp P₁.next
        (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0)) (.comp P₁.solBound (fun i => .proj i.succ)))
          (fun i => .proj i.succ))) (.comp P₁.solBound (fun i => .proj i.succ)))
        (fun i => .proj i.succ))) (fun i => .proj i.succ) j) (consEnv s xs)) =
        consEnv (evalOPV1_i P₁.proj (consEnv (P₁.evalNext xs s₁) xs)) xs := by
      funext j; cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero, evalOPV1_i, haN1]; rfl
      | succ _ => rfl
    have ha2 : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (sndOPV1_i (.proj 0))
        (.comp P₂.solBound (Fin.cases (.comp P₁.proj (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
          (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
          (fun i => .proj i.succ))))
        (Fin.cases (.comp P₁.proj (Fin.cases (minOPV1_i (fstOPV1_i (.proj 0))
          (.comp P₁.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
          (fun i => .proj i.succ)) j) (consEnv s xs)) = consEnv s₂ (consEnv y xs) := by
      funext j; cases j using Fin.cases with
      | zero =>
          simp only [Fin.cases_zero, evalOPV1_i_min, evalOPV1_i_snd, evalOPV1_i, consEnv_zero, s₂]
          congr 1; congr 1; funext q; cases q using Fin.cases with
          | zero => simp only [Fin.cases_zero, evalOPV1_i, ha1, y]; rfl
          | succ _ => rfl
      | succ q => cases q using Fin.cases with
        | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalOPV1_i, ha1, y]; rfl
        | succ _ => rfl
    have haY : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (.comp P₁.proj (Fin.cases
        (minOPV1_i (fstOPV1_i (.proj 0)) (.comp P₁.solBound (fun i => .proj i.succ)))
        (fun i => .proj i.succ))) (fun i => .proj i.succ) j) (consEnv s xs)) = consEnv y xs := by
      funext j; cases j using Fin.cases with
      | zero => simp only [Fin.cases_zero, evalOPV1_i, ha1, y]; rfl
      | succ _ => rfl
    dsimp only [oplsSeqCompose]
    rw [evalOPV1_i_ite]
    simp only [evalOPV1_i_lt, evalOPV1_i_min, evalOPV1_i, ha1, haN1, consEnv_succ]
    change (if (if P₁.evalCost xs (P₁.evalNext xs s₁) < P₁.evalCost xs s₁ then 1 else 0) = 0 then _ else _) = _
    by_cases hlt : P₁.evalCost xs (P₁.evalNext xs s₁) < P₁.evalCost xs s₁
    · simp only [hlt, ↓reduceIte, Nat.one_ne_zero, evalOPV1_i_pair, evalOPV1_i_min, evalOPV1_i,
        hn1_ev, haYN]
    · simp only [hlt, ↓reduceIte]
      simp only [evalOPV1_i_pair, evalOPV1_i_min, evalOPV1_i,
        ha1, ha2, haY, evalOPV1_i_fst, consEnv_zero, consEnv_succ, OraclePLSInstance.evalNext, s₁]
  have hopt1 : P₁.evalCost xs s₁ ≤ P₁.evalCost xs (P₁.evalNext xs s₁) := by
    by_contra hlt
    have hlt' : P₁.evalCost xs (P₁.evalNext xs s₁) < P₁.evalCost xs s₁ := by omega
    set n1 := P₁.evalNext xs s₁
    set yN := evalOPV1_i P₁.proj (consEnv n1 xs)
    set i2 := min (evalOPV1_i P₂.init (consEnv yN xs)) (evalOPV1_i P₂.solBound (consEnv yN xs))
    have hn_le : pairNat n1 i2 ≤ evalOPV1_i (oplsSeqCompose P₁ P₂).solBound xs := by
      simpa only [oplsSeqCompose, evalOPV1_i_ofPV1] using
        hfit_pair n1 i2 (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    have hevalNext : (oplsSeqCompose P₁ P₂).evalNext xs s = pairNat n1 i2 := by
      dsimp only [OraclePLSInstance.evalNext]
      rw [hnext_raw]; simp only [hlt', ↓reduceIte]
      exact Nat.min_eq_left hn_le
    have hle_opt := hopt.2
    rw [hevalNext, hcost_at s, hcost_at (pairNat n1 i2)] at hle_opt
    simp only [fstNat_pairNat, sndNat_pairNat] at hle_opt
    have hn1_min : min n1 (evalOPV1_i P₁.solBound xs) = n1 := Nat.min_eq_left (Nat.min_le_right _ _)
    have hi2_min : min i2 (evalOPV1_i P₂.solBound (consEnv yN xs)) = i2 := Nat.min_eq_left (Nat.min_le_right _ _)
    rw [hn1_min, hi2_min] at hle_opt
    have hstrict := padAppendNat_lt_of_hi_lt hlt'
      (hfit_c2 n1 i2 (Nat.min_le_right _ _)).2 (hfit_c2 s₁ s₂ hs1_le).2
    exact False.elim (Nat.not_lt.mpr hle_opt hstrict)
  have hopt2 : P₂.evalCost (consEnv y xs) s₂ ≤ P₂.evalCost (consEnv y xs) (P₂.evalNext (consEnv y xs) s₂) := by
    by_contra hlt
    have hlt' : P₂.evalCost (consEnv y xs) (P₂.evalNext (consEnv y xs) s₂) < P₂.evalCost (consEnv y xs) s₂ := by omega
    have hnot1 : ¬ (P₁.evalCost xs (P₁.evalNext xs s₁) < P₁.evalCost xs s₁) := by omega
    set n2 := P₂.evalNext (consEnv y xs) s₂
    have hn_le : pairNat s₁ n2 ≤ evalOPV1_i (oplsSeqCompose P₁ P₂).solBound xs := by
      simpa only [oplsSeqCompose, evalOPV1_i_ofPV1] using
        hfit_pair s₁ n2 hs1_le (Nat.min_le_right _ _)
    have hevalNext : (oplsSeqCompose P₁ P₂).evalNext xs s = pairNat s₁ n2 := by
      dsimp only [OraclePLSInstance.evalNext]
      rw [hnext_raw]; simp only [hnot1, ↓reduceIte]
      exact Nat.min_eq_left hn_le
    have hle_opt := hopt.2
    rw [hevalNext, hcost_at s, hcost_at (pairNat s₁ n2)] at hle_opt
    simp only [fstNat_pairNat, sndNat_pairNat] at hle_opt
    have hs1_min : min s₁ (evalOPV1_i P₁.solBound xs) = s₁ := Nat.min_eq_left hs1_le
    have hn2_min : min n2 (evalOPV1_i P₂.solBound (consEnv y xs)) = n2 := Nat.min_eq_left (Nat.min_le_right _ _)
    rw [hs1_min, hn2_min] at hle_opt
    have hstrict := padAppendNat_lt_of_lo_lt (a := P₁.evalCost xs s₁) hlt' (hfit_c2 s₁ s₂ hs1_le).2
    exact False.elim (Nat.not_lt.mpr hle_opt hstrict)
  exact ⟨s₁, s₂, ⟨hs1_le, hopt1⟩, ⟨hs2_le, hopt2⟩, hproj_eq⟩

/-- Linear `Σ_{lvl+1}ᵇ-IND` `PLS^{Σᵖ_{lvl}}` composition combinator `oplsIndCompose`:
given a target term `t`, base instance `PBase` witnessing `φ(0) :: Δ`, and step instance `PStep`
taking `(pairNat wH wΓ, k, ρ)` and witnessing `φ(k + 1) :: Δ`, builds a single
`OraclePLSInstance lvl (ctx + 1)` whose every local optimum projects to a witness of
`φ(t) :: Δ`. -/
def oplsIndCompose {lvl ctx : Nat} (φ : BussForm (ctx + 1)) (Δ : List (BussForm ctx))
    (t : PV1Term false ctx)
    (PBase : OraclePLSInstance lvl (ctx + 1))
    (PStep : OraclePLSInstance lvl (ctx + 2)) : OraclePLSInstance lvl (ctx + 1) :=
  let tFn : OraclePV1Func_i lvl (ctx + 1) := .comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ)
  let tFn1 : OraclePV1Func_i lvl (ctx + 2) := .comp tFn (fun i => .proj i.succ)
  -- Polynomial envelopes over `(wΓ, ρ)` (`ctx + 1` variables):
  let pT := (lenPoly t.toFunc).comp PolyBound.id
  let pW := ((witBoundPoly2 φ).max ((anyWitBoundPolyK Δ).comp PolyBound.id)).comp (pT.max PolyBound.id)
  let pWT := ((pW.add pW).add (PolyBound.const 1))
  let wkBd : OraclePV1Func_i lvl (ctx + 1) := .ofPV1 lvl (polyBoundFunc (ctx + 1) pWT)
  let wkBd1 : OraclePV1Func_i lvl (ctx + 2) := .comp wkBd (fun i => .proj i.succ)
  let pWTCap := lenPoly (polyBoundFunc (b := false) (ctx + 1) pWT)
  let pPairW := ((pWTCap.max PolyBound.id).add (pWTCap.max PolyBound.id)).add (PolyBound.const 1)
  let pStepArg := pPairW.max (pT.max PolyBound.id)
  let pSB := opv1LenPoly PBase.solBound
  let pSS := (opv1LenPoly PStep.solBound).comp pStepArg
  let pSIn := pSB.max pSS
  let pCB := opv1LenPoly PBase.costBound
  let pCS := (opv1LenPoly PStep.costBound).comp pStepArg
  let pCMax := ((pCB.max pCS).add (PolyBound.const 1))
  let pT1 := pT.add (PolyBound.const 1)
  let pKR := ((pT1.add pT1).add (PolyBound.const 1))
  let pWI := (((pWTCap.max pSIn).add (pWTCap.max pSIn)).add (PolyBound.const 1))
  let pSol := (((pKR.max pWI).add (pKR.max pWI)).add (PolyBound.const 1))
  let solBd : OraclePV1Func_i lvl (ctx + 1) := .ofPV1 lvl (polyBoundFunc (ctx + 1) pSol)
  let wm : OraclePV1Func_i lvl (ctx + 1) := .ofPV1 lvl (polyBoundFunc (ctx + 1) pCMax)
  let wm1 : OraclePV1Func_i lvl (ctx + 2) := .comp wm (fun i => .proj i.succ)
  -- Trim `(φ(k), Δ)` pair helper at `(out, k, wΓ, ρ)` (`ctx + 3` vars):
  let trimPair : OraclePV1Func_i lvl (ctx + 3) :=
    pairOPV1_i
      (.comp (.ofPV1 lvl (trimWitnessFunc2 φ))
        (Fin.cases (fstOPV1_i (.proj 0)) (Fin.cases (.proj 1) (fun i => .proj i.succ.succ.succ))))
      (.comp (.ofPV1 lvl (trimAnyFuncK Δ))
        (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ.succ.succ)))
  -- Unpack state `s = pairNat (pairNat k rem) (pairNat wk sIn)` in `ctx + 2` vars `(s, wΓ, ρ)`:
  let kV : OraclePV1Func_i lvl (ctx + 2) := fstOPV1_i (fstOPV1_i (.proj 0))
  let remV : OraclePV1Func_i lvl (ctx + 2) := sndOPV1_i (fstOPV1_i (.proj 0))
  let wkV : OraclePV1Func_i lvl (ctx + 2) := fstOPV1_i (sndOPV1_i (.proj 0))
  let sInV : OraclePV1Func_i lvl (ctx + 2) := sndOPV1_i (sndOPV1_i (.proj 0))
  let sumEqT : OraclePV1Func_i lvl (ctx + 2) :=
    .comp .eqB (vec2 (.comp (.ofPV1 lvl addFunc) (vec2 kV remV)) tFn1)
  let remZero : OraclePV1Func_i lvl (ctx + 2) := .comp .eqB (vec2 remV (.zero (ctx + 2)))
  let wkOk : OraclePV1Func_i lvl (ctx + 2) := .comp .leB (vec2 wkV wkBd1)
  let hasΔ : OraclePV1Func_i lvl (ctx + 2) :=
    .comp (witnessAnyCheckOPV1_i lvl Δ) (Fin.cases (sndOPV1_i wkV) (fun i => .proj i.succ.succ))
  let hasΦ : OraclePV1Func_i lvl (ctx + 2) :=
    .comp (witnessCheckOPV1_i lvl φ)
      (Fin.cases (fstOPV1_i wkV) (Fin.cases kV (fun i => .proj i.succ.succ)))
  let isDone : OraclePV1Func_i lvl (ctx + 2) :=
    orBoolOPV1_i hasΔ (andBoolOPV1_i sumEqT (andBoolOPV1_i remZero hasΦ))
  let isMid : OraclePV1Func_i lvl (ctx + 2) :=
    andBoolOPV1_i sumEqT (andBoolOPV1_i (notBoolOPV1_i remZero) (andBoolOPV1_i wkOk hasΦ))
  -- Base sub-instance quantities (at `wΓ, ρ`):
  let bB : OraclePV1Func_i lvl (ctx + 2) := .comp PBase.solBound (fun i => .proj i.succ)
  let cbB : OraclePV1Func_i lvl (ctx + 2) := .comp PBase.costBound (fun i => .proj i.succ)
  let sB : OraclePV1Func_i lvl (ctx + 2) := minOPV1_i sInV bB
  let cB : OraclePV1Func_i lvl (ctx + 2) :=
    minOPV1_i (.comp PBase.cost (Fin.cases sB (fun i => .proj i.succ))) cbB
  let nB : OraclePV1Func_i lvl (ctx + 2) :=
    minOPV1_i (.comp PBase.next (Fin.cases sB (fun i => .proj i.succ))) bB
  let cnB : OraclePV1Func_i lvl (ctx + 2) :=
    minOPV1_i (.comp PBase.cost (Fin.cases nB (fun i => .proj i.succ))) cbB
  let projB : OraclePV1Func_i lvl (ctx + 2) :=
    .comp PBase.proj (Fin.cases sB (fun i => .proj i.succ))
  let w0Trim : OraclePV1Func_i lvl (ctx + 2) :=
    .comp trimPair (Fin.cases projB (Fin.cases (.zero (ctx + 2)) (fun i => .proj i.succ)))
  -- Step sub-instance quantities (at `pairNat (fstNat wkV) wΓ, kV, ρ`):
  let stepEnv : Fin (ctx + 2) → OraclePV1Func_i lvl (ctx + 2) :=
    Fin.cases (pairOPV1_i (fstOPV1_i wkV) (.proj 1)) (Fin.cases kV (fun i => .proj i.succ.succ))
  let bS : OraclePV1Func_i lvl (ctx + 2) := .comp PStep.solBound stepEnv
  let cbS : OraclePV1Func_i lvl (ctx + 2) := .comp PStep.costBound stepEnv
  let sS : OraclePV1Func_i lvl (ctx + 2) := minOPV1_i sInV bS
  let cS : OraclePV1Func_i lvl (ctx + 2) := .comp PStep.cost (Fin.cases sS stepEnv) |> (minOPV1_i · cbS)
  let nS : OraclePV1Func_i lvl (ctx + 2) := .comp PStep.next (Fin.cases sS stepEnv) |> (minOPV1_i · bS)
  let cnS : OraclePV1Func_i lvl (ctx + 2) := .comp PStep.cost (Fin.cases nS stepEnv) |> (minOPV1_i · cbS)
  let projS : OraclePV1Func_i lvl (ctx + 2) := .comp PStep.proj (Fin.cases sS stepEnv)
  let kNext : OraclePV1Func_i lvl (ctx + 2) := .comp (.ofPV1 lvl succFunc) (fun _ => kV)
  let remNext : OraclePV1Func_i lvl (ctx + 2) := .comp (.ofPV1 lvl predFunc) (fun _ => remV)
  let wNextTrim : OraclePV1Func_i lvl (ctx + 2) :=
    .comp trimPair (Fin.cases projS (Fin.cases kNext (fun i => .proj i.succ)))
  let succT1 : OraclePV1Func_i lvl (ctx + 2) := .comp (.ofPV1 lvl succFunc) (fun _ => tFn1)
  let succCS : OraclePV1Func_i lvl (ctx + 2) := .comp (.ofPV1 lvl succFunc) (fun _ => cS)
  let succCB : OraclePV1Func_i lvl (ctx + 2) := .comp (.ofPV1 lvl succFunc) (fun _ => cB)
  let costMid : OraclePV1Func_i lvl (ctx + 2) :=
    .comp (.ofPV1 lvl padAppendPV1Func) (vec3 wm1 remV succCS)
  let costBad : OraclePV1Func_i lvl (ctx + 2) :=
    .comp (.ofPV1 lvl padAppendPV1Func) (vec3 wm1 succT1 succCB)
  let costFn : OraclePV1Func_i lvl (ctx + 2) :=
    iteOPV1_i isDone (.zero (ctx + 2)) (iteOPV1_i isMid costMid costBad)
  let costBd : OraclePV1Func_i lvl (ctx + 1) :=
    .comp (.ofPV1 lvl padAppendPV1Func)
      (vec3 wm (.comp (.ofPV1 lvl succFunc) (fun _ => tFn)) wm)
  -- Next state transitions:
  let nextMid : OraclePV1Func_i lvl (ctx + 2) :=
    iteOPV1_i (ltOPV1_i cnS cS)
      (pairOPV1_i (pairOPV1_i kV remV) (pairOPV1_i wkV nS))
      (pairOPV1_i (pairOPV1_i kNext remNext) (pairOPV1_i wNextTrim (.zero (ctx + 2))))
  let nextBad : OraclePV1Func_i lvl (ctx + 2) :=
    iteOPV1_i (ltOPV1_i cnB cB)
      (pairOPV1_i (pairOPV1_i succT1 (.zero (ctx + 2))) (pairOPV1_i (.zero (ctx + 2)) nB))
      (pairOPV1_i (pairOPV1_i (.zero (ctx + 2)) tFn1) (pairOPV1_i w0Trim (.zero (ctx + 2))))
  let nextFn : OraclePV1Func_i lvl (ctx + 2) :=
    iteOPV1_i isDone (.proj 0) (iteOPV1_i isMid nextMid nextBad)
  { solBound := solBd, costBound := costBd, init := .zero (ctx + 1),
    cost := costFn, next := nextFn, proj := wkV }

/-- Exact correctness of `oplsIndCompose`: every local optimum projects to a valid witness of
`φ(t) :: Δ`. -/
theorem oplsIndCompose_spec {lvl ctx : Nat} (φ : BussForm (ctx + 1)) (Δ : List (BussForm ctx))
    (t : PV1Term false ctx) (hφ : IsSigmaKb (lvl + 1) φ = true) (hΔ : AllSigmaKb (lvl + 1) Δ)
    (PBase : OraclePLSInstance lvl (ctx + 1)) (PStep : OraclePLSInstance lvl (ctx + 2))
    (ρ : Fin ctx → Nat) (wΓ : Nat)
    (hB : ∀ s, PBase.IsLocalOpt (consEnv wΓ ρ) s →
      witnessAnyK ρ (evalOPV1_i PBase.proj (consEnv s (consEnv wΓ ρ)))
        (φ.subst (substOne zeroTerm) :: Δ) = true)
    (hS : ∀ (k wH s : Nat),
      k + 1 ≤ evalTermPure ρ t →
      witnessBoolK (consEnv k ρ) wH φ = true →
      PStep.IsLocalOpt (consEnv (pairNat wH wΓ) (consEnv k ρ)) s →
      witnessAnyK (consEnv k ρ) (evalOPV1_i PStep.proj (consEnv s (consEnv (pairNat wH wΓ) (consEnv k ρ))))
        (φ.subst (substZeroInPlace (succTerm (.var 0))) :: Δ.map (·.rename Fin.succ)) = true) :
    ∀ s : Nat, (oplsIndCompose φ Δ t PBase PStep).IsLocalOpt (consEnv wΓ ρ) s →
      witnessAnyK ρ (evalOPV1_i (oplsIndCompose φ Δ t PBase PStep).proj (consEnv s (consEnv wΓ ρ)))
        (φ.subst (substOne t) :: Δ) = true := by
  let P := oplsIndCompose φ Δ t PBase PStep
  let xs := consEnv wΓ ρ
  let T := evalTermPure ρ t
  let pT := (lenPoly t.toFunc).comp PolyBound.id
  let pW := ((witBoundPoly2 φ).max ((anyWitBoundPolyK Δ).comp PolyBound.id)).comp (pT.max PolyBound.id)
  let pWT := ((pW.add pW).add (PolyBound.const 1))
  let wkBdV := evalPV1Pure (polyBoundFunc (ctx + 1) pWT) xs
  let pWTCap := lenPoly (polyBoundFunc (b := false) (ctx + 1) pWT)
  let pPairW := ((pWTCap.max PolyBound.id).add (pWTCap.max PolyBound.id)).add (PolyBound.const 1)
  let pStepArg := pPairW.max (pT.max PolyBound.id)
  let pSB := opv1LenPoly PBase.solBound
  let pSS := (opv1LenPoly PStep.solBound).comp pStepArg
  let pSIn := pSB.max pSS
  let pCB := opv1LenPoly PBase.costBound
  let pCS := (opv1LenPoly PStep.costBound).comp pStepArg
  let pCMax := ((pCB.max pCS).add (PolyBound.const 1))
  let pT1 := pT.add (PolyBound.const 1)
  let pKR := ((pT1.add pT1).add (PolyBound.const 1))
  let pWI := (((pWTCap.max pSIn).add (pWTCap.max pSIn)).add (PolyBound.const 1))
  let pSol := (((pKR.max pWI).add (pKR.max pWI)).add (PolyBound.const 1))
  let solBdV := evalPV1Pure (polyBoundFunc (ctx + 1) pSol) xs
  let wmV := evalPV1Pure (polyBoundFunc (ctx + 1) pCMax) xs
  have hT_bl : bitLen T ≤ pT.eval (maxBitLen xs) := by
    have hm : maxBitLen ρ ≤ PolyBound.id.eval (maxBitLen xs) := by
      rw [PolyBound.eval_id, maxBitLen_consEnv]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
    have ht0 : bitLen T ≤ (lenPoly t.toFunc).eval (maxBitLen ρ) := by
      dsimp only [T]; rw [← evalPV1Pure_termToFunc]; exact pv1_poly_bitLen t.toFunc ρ
    exact Nat.le_trans ht0 (Nat.le_trans (PolyBound.eval_mono _ hm) (PolyBound.le_eval_comp _ _ _))
  have hT1_bl : ∀ n : Nat, n ≤ T + 1 → bitLen n ≤ pT1.eval (maxBitLen xs) := by
    intro n hn
    have h1 : bitLen n ≤ bitLen (T + 1) := bitLen_mono hn
    have h2 : bitLen (T + 1) ≤ bitLen T + 1 := by
      have hp : T + 1 ≤ 2 * T + 1 := by omega
      have ha := bitLen_mono hp
      have hb : bitLen (2 * T + 1) ≤ bitLen T + 1 := by
        rw [bitLen_pos (by omega)]
        have hdiv : (2 * T + 1) / 2 = T := by omega
        rw [hdiv]
      exact Nat.le_trans ha hb
    have h3 := PolyBound.le_eval_add pT (PolyBound.const 1) (maxBitLen xs)
    simp only [PolyBound.eval_const] at h3
    dsimp only [pT1]
    exact Nat.le_trans h1 (Nat.le_trans h2 (by omega))
  have hwk_cap_bl : ∀ w : Nat, w ≤ wkBdV → bitLen w ≤ pWTCap.eval (maxBitLen xs) := fun w hw =>
    Nat.le_trans (bitLen_mono hw) (pv1_poly_bitLen (polyBoundFunc (b := false) (ctx + 1) pWT) xs)
  have htrim_fit : ∀ (out k : Nat), k ≤ T →
      let w1 := evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat out) (consEnv k ρ))
      let w2 := evalPV1Pure (trimAnyFuncK Δ) (consEnv (sndNat out) ρ)
      pairNat w1 w2 ≤ wkBdV ∧
      (witnessBoolK (consEnv k ρ) (fstNat out) φ = true → witnessBoolK (consEnv k ρ) w1 φ = true) ∧
      (witnessAnyK ρ (sndNat out) Δ = true → witnessAnyK ρ w2 Δ = true) := by
    intro out k hk
    have hk_bl : bitLen k ≤ pT.eval (maxBitLen xs) := Nat.le_trans (bitLen_mono hk) hT_bl
    have hmb : maxBitLen (consEnv k ρ) ≤ (pT.max PolyBound.id).eval (maxBitLen xs) := by
      rw [maxBitLen_consEnv]
      exact Nat.max_le.mpr ⟨Nat.le_trans hk_bl (PolyBound.le_eval_max_left _ _ _),
        Nat.le_trans
          (by rw [PolyBound.eval_id, maxBitLen_consEnv]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
          (PolyBound.le_eval_max_right _ _ _)⟩
    have h1 := trimWitnessFunc2_spec_K φ (consEnv k ρ) (fstNat out)
    have h2 := trimAnyFuncK_spec Δ ρ (sndNat out)
    have h1_bl : bitLen (evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat out) (consEnv k ρ))) ≤
        pW.eval (maxBitLen xs) :=
      Nat.le_trans h1.1 (Nat.le_trans (PolyBound.le_eval_max_left _ _ _)
        (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _)))
    have h2_bl : bitLen (evalPV1Pure (trimAnyFuncK Δ) (consEnv (sndNat out) ρ)) ≤
        pW.eval (maxBitLen xs) := by
      have hm2 : maxBitLen ρ ≤ PolyBound.id.eval (maxBitLen (consEnv k ρ)) := by
        rw [PolyBound.eval_id, maxBitLen_consEnv]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _)
      exact Nat.le_trans h2.1 (Nat.le_trans (PolyBound.eval_mono _ hm2)
        (Nat.le_trans (PolyBound.le_eval_comp _ _ _)
          (Nat.le_trans (PolyBound.le_eval_max_right _ _ _)
            (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _)))))
    refine ⟨le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily pWT ?_, h1.2, h2.2⟩
    have ha1 := PolyBound.le_eval_add (pW.add pW) (PolyBound.const 1) (maxBitLen xs)
    have ha2 := PolyBound.le_eval_add pW pW (maxBitLen xs)
    simp only [PolyBound.eval_const] at ha1
    rw [bitLen_pairNat_eq_max]
    have hmx : max (bitLen (evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat out) (consEnv k ρ))))
        (bitLen (evalPV1Pure (trimAnyFuncK Δ) (consEnv (sndNat out) ρ))) ≤ pW.eval (maxBitLen xs) :=
      Nat.max_le.mpr ⟨h1_bl, h2_bl⟩
    dsimp only [pWT]
    exact Nat.le_trans (by omega : 2 * max _ _ + 1 ≤ pW.eval (maxBitLen xs) + pW.eval (maxBitLen xs) + 1) (by omega)
  have hstep_mb : ∀ (k wH : Nat), k ≤ T → bitLen wH ≤ pWTCap.eval (maxBitLen xs) →
      maxBitLen (consEnv (pairNat wH wΓ) (consEnv k ρ)) ≤ pStepArg.eval (maxBitLen xs) := by
    intro k wH hk hwH
    have hwΓ_bl : bitLen wΓ ≤ PolyBound.id.eval (maxBitLen xs) := by
      rw [PolyBound.eval_id, maxBitLen_consEnv]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _)
    have hp_bl : bitLen (pairNat wH wΓ) ≤ pPairW.eval (maxBitLen xs) :=
      pair_bitLen_poly_bound hwH hwΓ_bl
    have hk_bl : bitLen k ≤ pT.eval (maxBitLen xs) := Nat.le_trans (bitLen_mono hk) hT_bl
    rw [maxBitLen_consEnv, maxBitLen_consEnv]
    exact Nat.max_le.mpr ⟨Nat.le_trans hp_bl (PolyBound.le_eval_max_left _ _ _),
      Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_trans hk_bl (PolyBound.le_eval_max_left _ _ _),
        Nat.le_trans
          (by rw [PolyBound.eval_id, maxBitLen_consEnv]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
          (PolyBound.le_eval_max_right _ _ _)⟩)
        (PolyBound.le_eval_max_right _ _ _)⟩
  have hbase_c_fit : ∀ sIn : Nat, PBase.evalCost xs sIn + 1 ≤ wmV ∧
      bitLen (PBase.evalCost xs sIn + 1) ≤ bitLen wmV := by
    intro sIn
    have hbl : bitLen (PBase.evalCost xs sIn + 1) ≤ pCMax.eval (maxBitLen xs) := by
      have h1 : bitLen (PBase.evalCost xs sIn + 1) ≤ bitLen (PBase.evalCost xs sIn) + 1 := by
        have hp : PBase.evalCost xs sIn + 1 ≤ 2 * (PBase.evalCost xs sIn) + 1 := by omega
        have h2 := bitLen_mono hp
        have h3 : bitLen (2 * (PBase.evalCost xs sIn) + 1) ≤ bitLen (PBase.evalCost xs sIn) + 1 := by
          rw [bitLen_pos (by omega)]
          have hdiv : (2 * PBase.evalCost xs sIn + 1) / 2 = PBase.evalCost xs sIn := by omega
          rw [hdiv]
        exact Nat.le_trans h2 h3
      have h2 := Nat.le_trans (bitLen_mono (Nat.min_le_right (evalOPV1_i PBase.cost (consEnv sIn xs))
        (evalOPV1_i PBase.costBound xs))) (opv1_poly_bitLen PBase.costBound xs)
      have h3 := PolyBound.le_eval_add (pCB.max pCS) (PolyBound.const 1) (maxBitLen xs)
      have h4 := PolyBound.le_eval_max_left pCB pCS (maxBitLen xs)
      simp only [PolyBound.eval_const] at h3
      dsimp only [pCMax, pCB, OraclePLSInstance.evalCost] at *; omega
    have hle : PBase.evalCost xs sIn + 1 ≤ wmV :=
      le_evalPV1_polyBoundFunc_of_bitLen (b := false) defaultOracleFamily pCMax hbl
    exact ⟨hle, bitLen_mono hle⟩
  have hstep_c_fit : ∀ (k wH sIn : Nat), k ≤ T → bitLen wH ≤ pWTCap.eval (maxBitLen xs) →
      PStep.evalCost (consEnv (pairNat wH wΓ) (consEnv k ρ)) sIn + 1 ≤ wmV ∧
      bitLen (PStep.evalCost (consEnv (pairNat wH wΓ) (consEnv k ρ)) sIn + 1) ≤ bitLen wmV := by
    intro k wH sIn hk hwH
    have hmb := hstep_mb k wH hk hwH
    have hbl : bitLen (PStep.evalCost (consEnv (pairNat wH wΓ) (consEnv k ρ)) sIn + 1) ≤
        pCMax.eval (maxBitLen xs) := by
      have h1 : bitLen (PStep.evalCost (consEnv (pairNat wH wΓ) (consEnv k ρ)) sIn + 1) ≤
          bitLen (PStep.evalCost (consEnv (pairNat wH wΓ) (consEnv k ρ)) sIn) + 1 := by
        have hp : PStep.evalCost (consEnv (pairNat wH wΓ) (consEnv k ρ)) sIn + 1 ≤
            2 * PStep.evalCost (consEnv (pairNat wH wΓ) (consEnv k ρ)) sIn + 1 := by omega
        have h2 := bitLen_mono hp
        have h3 : bitLen (2 * PStep.evalCost (consEnv (pairNat wH wΓ) (consEnv k ρ)) sIn + 1) ≤
            bitLen (PStep.evalCost (consEnv (pairNat wH wΓ) (consEnv k ρ)) sIn) + 1 := by
          rw [bitLen_pos (by omega)]
          have hdiv : (2 * PStep.evalCost (consEnv (pairNat wH wΓ) (consEnv k ρ)) sIn + 1) / 2 =
              PStep.evalCost (consEnv (pairNat wH wΓ) (consEnv k ρ)) sIn := by omega
          rw [hdiv]
        exact Nat.le_trans h2 h3
      have h2 := Nat.le_trans (bitLen_mono (Nat.min_le_right
          (evalOPV1_i PStep.cost (consEnv sIn (consEnv (pairNat wH wΓ) (consEnv k ρ))))
          (evalOPV1_i PStep.costBound (consEnv (pairNat wH wΓ) (consEnv k ρ)))))
        (Nat.le_trans (opv1_poly_bitLen PStep.costBound _)
          (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _)))
      have h3 := PolyBound.le_eval_add (pCB.max pCS) (PolyBound.const 1) (maxBitLen xs)
      have h4 := PolyBound.le_eval_max_right pCB pCS (maxBitLen xs)
      simp only [PolyBound.eval_const] at h3
      dsimp only [pCMax, pCS, OraclePLSInstance.evalCost] at *; omega
    have hle : PStep.evalCost (consEnv (pairNat wH wΓ) (consEnv k ρ)) sIn + 1 ≤ wmV :=
      le_evalPV1_polyBoundFunc_of_bitLen (b := false) defaultOracleFamily pCMax hbl
    exact ⟨hle, bitLen_mono hle⟩
  have hstate_fit : ∀ (k rem wk sIn : Nat),
      k ≤ T + 1 → rem ≤ T + 1 → wk ≤ wkBdV → bitLen sIn ≤ pSIn.eval (maxBitLen xs) →
      pairNat (pairNat k rem) (pairNat wk sIn) ≤ solBdV := by
    intro k rem wk sIn hk hrem hwk hsIn
    have hkr : bitLen (pairNat k rem) ≤ pKR.eval (maxBitLen xs) := by
      have ha1 := PolyBound.le_eval_add (pT1.add pT1) (PolyBound.const 1) (maxBitLen xs)
      have ha2 := PolyBound.le_eval_add pT1 pT1 (maxBitLen xs)
      simp only [PolyBound.eval_const] at ha1
      have hkb := hT1_bl k hk; have hrb := hT1_bl rem hrem
      rw [bitLen_pairNat_eq_max]
      have hmx : max (bitLen k) (bitLen rem) ≤ pT1.eval (maxBitLen xs) := Nat.max_le.mpr ⟨hkb, hrb⟩
      dsimp only [pKR]
      exact Nat.le_trans
        (by omega : 2 * max (bitLen k) (bitLen rem) + 1 ≤
          pT1.eval (maxBitLen xs) + pT1.eval (maxBitLen xs) + 1) (by omega)
    have hwi : bitLen (pairNat wk sIn) ≤ pWI.eval (maxBitLen xs) :=
      pair_bitLen_poly_bound (hwk_cap_bl wk hwk) hsIn
    exact le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily pSol (pair_bitLen_poly_bound hkr hwi)
  -- Helper: evaluate `P.evalCost xs u` for any state `u`!
  have hcost_eq : ∀ u : Nat,
      let k := fstNat (fstNat u); let rem := sndNat (fstNat u)
      let wk := fstNat (sndNat u); let sIn := sndNat (sndNat u)
      let done := witnessAnyK ρ (sndNat wk) Δ = true ∨
        (k + rem = T ∧ rem = 0 ∧ witnessBoolK (consEnv k ρ) (fstNat wk) φ = true)
      let mid := k + rem = T ∧ rem ≠ 0 ∧ wk ≤ wkBdV ∧ witnessBoolK (consEnv k ρ) (fstNat wk) φ = true
      P.evalCost xs u =
        min (if done then 0
          else if mid then
            padAppendNat wmV rem
              (PStep.evalCost (consEnv (pairNat (fstNat wk) wΓ) (consEnv k ρ))
                (min sIn (evalOPV1_i PStep.solBound (consEnv (pairNat (fstNat wk) wΓ) (consEnv k ρ)))) + 1)
          else
            padAppendNat wmV (T + 1) (PBase.evalCost xs (min sIn (evalOPV1_i PBase.solBound xs)) + 1))
          (padAppendNat wmV (T + 1) wmV) := by
    intro u
    set k := fstNat (fstNat u); set rem := sndNat (fstNat u)
    set wk := fstNat (sndNat u); set sIn := sndNat (sndNat u)
    dsimp only [OraclePLSInstance.evalCost, P, oplsIndCompose]
    have hbd_ev : evalOPV1_i (.comp (.ofPV1 lvl padAppendPV1Func)
        (vec3 (.ofPV1 lvl (polyBoundFunc (ctx + 1) pCMax))
          (.comp (.ofPV1 lvl succFunc) (fun _ => .comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ)))
          (.ofPV1 lvl (polyBoundFunc (ctx + 1) pCMax)))) xs = padAppendNat wmV (T + 1) wmV := by
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_padAppendPV1Func, evalPV1Pure_succFunc,
        vec3_zero, vec3_one, vec3_two, consEnv_succ, evalPV1Pure_termToFunc, wmV, T, xs]
    rw [hbd_ev]
    congr 1
    have hΔ_ev : evalOPV1_i (.comp (witnessAnyCheckOPV1_i lvl Δ)
        (Fin.cases (sndOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (fun i => .proj i.succ.succ)))
        (consEnv u xs) = if witnessAnyK ρ (sndNat wk) Δ then 1 else 0 := by
      have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (sndOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0))))
          (fun i => .proj i.succ.succ) j) (consEnv u xs)) = consEnv (sndNat wk) ρ := by
        funext j; cases j using Fin.cases with
        | zero => simp [evalOPV1_i_snd, evalOPV1_i_fst, evalOPV1_i, wk]
        | succ _ => rfl
      rw [evalOPV1_i, ha]; exact evalOPV1_i_witnessAnyCheckOPV1_i lvl hΔ ρ (sndNat wk)
    have hΦ_ev : evalOPV1_i (.comp (witnessCheckOPV1_i lvl φ)
        (Fin.cases (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0))))
          (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ))))
        (consEnv u xs) = if witnessBoolK (consEnv k ρ) (fstNat wk) φ then 1 else 0 := by
      have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0))))
          (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)) j) (consEnv u xs)) =
          consEnv (fstNat wk) (consEnv k ρ) := by
        funext j; cases j using Fin.cases with
        | zero => simp [evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i, wk]
        | succ q => cases q using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalOPV1_i_fst, evalOPV1_i, consEnv_zero, k]; rfl
          | succ _ => rfl
      rw [evalOPV1_i, ha]; exact (oracleCheckers_correct lvl).2.2.2 φ (consEnv k ρ) (fstNat wk) hφ
    have hsum_ev : evalOPV1_i (.comp .eqB (vec2 (.comp (.ofPV1 lvl addFunc)
        (vec2 (fstOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (fstOPV1_i (.proj 0)))))
        (.comp (.comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ)) (fun i => .proj i.succ))))
        (consEnv u xs) = if k + rem = T then 1 else 0 := by
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_addFunc, evalOPV1_i_fst, evalOPV1_i_snd,
        vec2_zero, vec2_one, consEnv_zero, consEnv_succ, evalPV1Pure_termToFunc, k, rem, T, xs]
    have hrz_ev : evalOPV1_i (lvl := lvl) (.comp .eqB (vec2 (sndOPV1_i (fstOPV1_i (.proj 0))) (.zero (ctx + 2))))
        (consEnv u xs) = if rem = 0 then 1 else 0 := by
      simp only [evalOPV1_i, evalOPV1_i_snd, evalOPV1_i_fst, vec2_zero, vec2_one, consEnv_zero, rem]
    have hwk_ev : evalOPV1_i (.comp .leB (vec2 (fstOPV1_i (sndOPV1_i (.proj 0)))
        (.comp (.ofPV1 lvl (polyBoundFunc (ctx + 1) pWT)) (fun i => .proj i.succ)))) (consEnv u xs) =
        if wk ≤ wkBdV then 1 else 0 := by
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, evalOPV1_i_fst, evalOPV1_i_snd, vec2_zero, vec2_one,
        consEnv_zero, consEnv_succ, wk, wkBdV]
    dsimp only [pWT, pW, pT] at hwk_ev
    have hse_arg : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases
        (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
        (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)) j) (consEnv u xs)) =
        consEnv (pairNat (fstNat wk) wΓ) (consEnv k ρ) := by
      funext j; cases j using Fin.cases with
      | zero => simp [evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i, wk, xs]
      | succ q => cases q using Fin.cases with
        | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalOPV1_i_fst, evalOPV1_i, consEnv_zero, k]; rfl
        | succ _ => rfl
    have hcS_ev : evalOPV1_i (minOPV1_i (.comp PStep.cost (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
        (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
          (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
        (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
          (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
        (.comp PStep.costBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
          (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ))))) (consEnv u xs) =
        PStep.evalCost (consEnv (pairNat (fstNat wk) wΓ) (consEnv k ρ))
          (min sIn (evalOPV1_i PStep.solBound (consEnv (pairNat (fstNat wk) wΓ) (consEnv k ρ)))) := by
      have haS : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
          (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
            (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
          (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
            (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ))) j) (consEnv u xs)) =
          consEnv (min sIn (evalOPV1_i PStep.solBound (consEnv (pairNat (fstNat wk) wΓ) (consEnv k ρ))))
            (consEnv (pairNat (fstNat wk) wΓ) (consEnv k ρ)) := by
        funext j; cases j using Fin.cases with
        | zero => simp only [Fin.cases_zero, evalOPV1_i_min, evalOPV1_i_snd, evalOPV1_i, hse_arg, consEnv_zero, sIn]
        | succ q => exact congrFun hse_arg q
      simp only [evalOPV1_i_min, evalOPV1_i, haS, hse_arg, OraclePLSInstance.evalCost]
    have hcB_ev : evalOPV1_i (minOPV1_i (.comp PBase.cost (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
        (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
        (.comp PBase.costBound (fun i => .proj i.succ))) (consEnv u xs) =
        PBase.evalCost xs (min sIn (evalOPV1_i PBase.solBound xs)) := by
      have haB : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
          (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ) j) (consEnv u xs)) =
          consEnv (min sIn (evalOPV1_i PBase.solBound xs)) xs := by
        funext j; cases j using Fin.cases with
        | zero => simp [evalOPV1_i_min, evalOPV1_i_snd, evalOPV1_i, sIn]
        | succ _ => rfl
      simp only [evalOPV1_i_min, evalOPV1_i, haB, consEnv_succ, OraclePLSInstance.evalCost]
    rw [evalOPV1_i_ite]
    simp only [evalOPV1_i_orBool, evalOPV1_i_andBool, evalOPV1_i_notBool, hΔ_ev, hsum_ev, hrz_ev,
      hwk_ev, hΦ_ev]
    by_cases hD : witnessAnyK ρ (sndNat wk) Δ = true ∨
        (k + rem = T ∧ rem = 0 ∧ witnessBoolK (consEnv k ρ) (fstNat wk) φ = true)
    · have hcond : ((if witnessAnyK ρ (sndNat wk) Δ = true then 1 else 0) ≠ 0 ∨
          (if (if k + rem = T then 1 else 0) ≠ 0 ∧
            (if (if rem = 0 then 1 else 0) ≠ 0 ∧
              (if witnessBoolK (consEnv k ρ) (fstNat wk) φ = true then 1 else 0) ≠ 0
              then 1 else 0) ≠ 0 then 1 else 0) ≠ 0) := by
        rcases hD with h1 | ⟨h1, h2, h3⟩
        · exact Or.inl (by simp [h1])
        · exact Or.inr (by rw [h1, h2, h3]; simp)
      simp [hD, hcond, evalOPV1_i]
    · have hcond : ¬ ((if witnessAnyK ρ (sndNat wk) Δ = true then 1 else 0) ≠ 0 ∨
          (if (if k + rem = T then 1 else 0) ≠ 0 ∧
            (if (if rem = 0 then 1 else 0) ≠ 0 ∧
              (if witnessBoolK (consEnv k ρ) (fstNat wk) φ = true then 1 else 0) ≠ 0
              then 1 else 0) ≠ 0 then 1 else 0) ≠ 0) := by
        intro hc; apply hD; simp at hc; exact hc
      simp only [hD, hcond, ↓reduceIte, evalOPV1_i_ite, evalOPV1_i_andBool, evalOPV1_i_notBool,
        hsum_ev, hrz_ev, hwk_ev, hΦ_ev]
      by_cases hM : k + rem = T ∧ rem ≠ 0 ∧ wk ≤ wkBdV ∧ witnessBoolK (consEnv k ρ) (fstNat wk) φ = true
      · have hm1 : (if k + rem = T then 1 else 0) ≠ 0 ∧
            (if (if (if rem = 0 then 1 else 0) = 0 then 1 else 0) ≠ 0 ∧
              (if (if wk ≤ wkBdV then 1 else 0) ≠ 0 ∧
                (if witnessBoolK (consEnv k ρ) (fstNat wk) φ = true then 1 else 0) ≠ 0
                then 1 else 0) ≠ 0 then 1 else 0) ≠ 0 := by
          rw [hM.1, hM.2.2.2]; simp [hM.2.1, hM.2.2.1]
        simp only [eq_true hm1, eq_true hM, Nat.one_ne_zero, ↓reduceIte]
        change evalOPV1_i (.comp (.ofPV1 lvl padAppendPV1Func) (vec3
          (.comp (.ofPV1 lvl (polyBoundFunc (ctx + 1) pCMax)) (fun i => .proj i.succ))
          (sndOPV1_i (fstOPV1_i (.proj 0)))
          (.comp (.ofPV1 lvl succFunc) (fun _ =>
            minOPV1_i (.comp PStep.cost (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
              (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
                (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
              (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
                (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
              (.comp PStep.costBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
                (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))))) (consEnv u xs) = _
        rw [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_padAppendPV1Func]
        simp only [vec3_zero, vec3_one, vec3_two]
        congr 1
        · simp only [evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ, wmV]
        · simp only [evalOPV1_i_snd, evalOPV1_i_fst, evalOPV1_i, consEnv_zero, rem]
        · rw [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_succFunc, hcS_ev]; rfl
      · have hm0 : ¬ ((if k + rem = T then 1 else 0) ≠ 0 ∧
            (if (if (if rem = 0 then 1 else 0) = 0 then 1 else 0) ≠ 0 ∧
              (if (if wk ≤ wkBdV then 1 else 0) ≠ 0 ∧
                (if witnessBoolK (consEnv k ρ) (fstNat wk) φ = true then 1 else 0) ≠ 0
                then 1 else 0) ≠ 0 then 1 else 0) ≠ 0) := by
          intro hc; apply hM; simp at hc; exact hc
        simp only [hM, hm0, ↓reduceIte, not_true_eq_false]
        change evalOPV1_i (.comp (.ofPV1 lvl padAppendPV1Func) (vec3
          (.comp (.ofPV1 lvl (polyBoundFunc (ctx + 1) pCMax)) (fun i => .proj i.succ))
          (.comp (.ofPV1 lvl succFunc) (fun _ =>
            .comp (.comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ)) (fun i => .proj i.succ)))
          (.comp (.ofPV1 lvl succFunc) (fun _ =>
            minOPV1_i (.comp PBase.cost (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
              (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
              (.comp PBase.costBound (fun i => .proj i.succ)))))) (consEnv u xs) = _
        rw [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_padAppendPV1Func]
        simp only [vec3_zero, vec3_one, vec3_two]
        congr 1
        · simp only [evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ, wmV]
        · simp only [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_succFunc, consEnv_succ,
            evalPV1Pure_termToFunc]; rfl
        · rw [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_succFunc, hcB_ev]; rfl
  -- Now prove every local optimum `s` MUST satisfy `done`!
  intro s hopt
  set k := fstNat (fstNat s); set rem := sndNat (fstNat s)
  set wk := fstNat (sndNat s); set sIn := sndNat (sndNat s)
  have hproj : evalOPV1_i P.proj (consEnv s xs) = wk := by
    simp only [P, oplsIndCompose, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i, consEnv_zero, wk]
  rw [hproj]
  by_cases hDone : witnessAnyK ρ (sndNat wk) Δ = true ∨
      (k + rem = T ∧ rem = 0 ∧ witnessBoolK (consEnv k ρ) (fstNat wk) φ = true)
  · simp only [witnessAnyK, Bool.or_eq_true]
    rcases hDone with hΔw | ⟨hsum, hrem0, hφk⟩
    · exact Or.inr hΔw
    · left; rw [witnessBoolK_subst]
      have hce : (fun i => evalTermPure ρ (substOne t i)) = consEnv k ρ := by
        funext i; cases i using Fin.cases with
        | zero => simp only [substOne, Fin.cases_zero, consEnv_zero]; dsimp only [T] at hsum; omega
        | succ _ => rfl
      rwa [hce]
  · exfalso
    have hle_opt : P.evalCost xs s ≤ P.evalCost xs (P.evalNext xs s) := hopt.2
    -- Shared evaluator for `nextFn` conditions at `s`:
    have hΔ_ev : evalOPV1_i (.comp (witnessAnyCheckOPV1_i lvl Δ)
        (Fin.cases (sndOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (fun i => .proj i.succ.succ)))
        (consEnv s xs) = if witnessAnyK ρ (sndNat wk) Δ then 1 else 0 := by
      have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (sndOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0))))
          (fun i => .proj i.succ.succ) j) (consEnv s xs)) = consEnv (sndNat wk) ρ := by
        funext j; cases j using Fin.cases with
        | zero => simp [evalOPV1_i_snd, evalOPV1_i_fst, evalOPV1_i, wk]
        | succ _ => rfl
      rw [evalOPV1_i, ha]; exact evalOPV1_i_witnessAnyCheckOPV1_i lvl hΔ ρ (sndNat wk)
    have hΦ_ev : evalOPV1_i (.comp (witnessCheckOPV1_i lvl φ)
        (Fin.cases (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0))))
          (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ))))
        (consEnv s xs) = if witnessBoolK (consEnv k ρ) (fstNat wk) φ then 1 else 0 := by
      have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0))))
          (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)) j) (consEnv s xs)) =
          consEnv (fstNat wk) (consEnv k ρ) := by
        funext j; cases j using Fin.cases with
        | zero => simp [evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i, wk]
        | succ q => cases q using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalOPV1_i_fst, evalOPV1_i, consEnv_zero, k]; rfl
          | succ _ => rfl
      rw [evalOPV1_i, ha]; exact (oracleCheckers_correct lvl).2.2.2 φ (consEnv k ρ) (fstNat wk) hφ
    have hsum_ev : evalOPV1_i (.comp .eqB (vec2 (.comp (.ofPV1 lvl addFunc)
        (vec2 (fstOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (fstOPV1_i (.proj 0)))))
        (.comp (.comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ)) (fun i => .proj i.succ))))
        (consEnv s xs) = if k + rem = T then 1 else 0 := by
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_addFunc, evalOPV1_i_fst, evalOPV1_i_snd,
        vec2_zero, vec2_one, consEnv_zero, consEnv_succ, evalPV1Pure_termToFunc, k, rem, T, xs]
    have hrz_ev : evalOPV1_i (lvl := lvl) (.comp .eqB (vec2 (sndOPV1_i (fstOPV1_i (.proj 0))) (.zero (ctx + 2))))
        (consEnv s xs) = if rem = 0 then 1 else 0 := by
      simp only [evalOPV1_i, evalOPV1_i_snd, evalOPV1_i_fst, vec2_zero, vec2_one, consEnv_zero, rem]
    have hwk_ev : evalOPV1_i (.comp .leB (vec2 (fstOPV1_i (sndOPV1_i (.proj 0)))
        (.comp (.ofPV1 lvl (polyBoundFunc (ctx + 1) pWT)) (fun i => .proj i.succ)))) (consEnv s xs) =
        if wk ≤ wkBdV then 1 else 0 := by
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, evalOPV1_i_fst, evalOPV1_i_snd, vec2_zero, vec2_one,
        consEnv_zero, consEnv_succ, wk, wkBdV]
    dsimp only [pWT, pW, pT] at hwk_ev
    have hnotDone : ¬ ((if witnessAnyK ρ (sndNat wk) Δ = true then 1 else 0) ≠ 0 ∨
        (if (if k + rem = T then 1 else 0) ≠ 0 ∧
          (if (if rem = 0 then 1 else 0) ≠ 0 ∧
            (if witnessBoolK (consEnv k ρ) (fstNat wk) φ = true then 1 else 0) ≠ 0
            then 1 else 0) ≠ 0 then 1 else 0) ≠ 0) := by
      intro hc; apply hDone; simp at hc; exact hc
    by_cases hMid : k + rem = T ∧ rem ≠ 0 ∧ wk ≤ wkBdV ∧ witnessBoolK (consEnv k ρ) (fstNat wk) φ = true
    · -- Mid state! Either `PStep` steps to lower cost, or advances `(k, rem) → (k + 1, rem - 1)`!
      set yS := consEnv (pairNat (fstNat wk) wΓ) (consEnv k ρ)
      set sS := min sIn (evalOPV1_i PStep.solBound yS)
      have hk_le : k ≤ T := by omega
      have hfst_bl : bitLen (fstNat wk) ≤ pWTCap.eval (maxBitLen xs) :=
        Nat.le_trans (bitLen_mono (fstNat_le wk)) (hwk_cap_bl wk hMid.2.2.1)
      have hsc_fit := hstep_c_fit k (fstNat wk) sS hk_le hfst_bl
      have hcs_eq : P.evalCost xs s = padAppendNat wmV rem (PStep.evalCost yS sS + 1) := by
        rw [hcost_eq s]
        split_ifs
        · exact False.elim (hDone ‹_›)
        · exact Nat.min_eq_left (padAppendNat_le_of_le (by omega) hsc_fit.1 (Nat.le_refl _))
      have hse_arg : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases
          (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
          (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)) j) (consEnv s xs)) = yS := by
        funext j; cases j using Fin.cases with
        | zero => simp [evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i, wk, xs, yS]
        | succ q => cases q using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, evalOPV1_i_fst, evalOPV1_i, consEnv_zero, k, yS]; rfl
          | succ _ => rfl
      have hns_ev : evalOPV1_i (minOPV1_i (.comp PStep.next (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
          (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
            (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
          (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
            (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
          (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
            (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ))))) (consEnv s xs) =
          PStep.evalNext yS sS := by
        have haS : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ))) j) (consEnv s xs)) =
            consEnv sS yS := by
          funext j; cases j using Fin.cases with
          | zero =>
              simp only [Fin.cases_zero, evalOPV1_i_min, evalOPV1_i_snd, evalOPV1_i,
                hse_arg, consEnv_zero, sIn, sS]
          | succ q => exact congrFun hse_arg q
        simp only [evalOPV1_i_min, evalOPV1_i, haS, hse_arg, OraclePLSInstance.evalNext]
      have hprojS_ev : evalOPV1_i (.comp PStep.proj (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
          (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
            (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
          (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
            (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ))))) (consEnv s xs) =
          evalOPV1_i PStep.proj (consEnv sS yS) := by
        have haS : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ))) j) (consEnv s xs)) =
            consEnv sS yS := by
          funext j; cases j using Fin.cases with
          | zero =>
              simp only [Fin.cases_zero, evalOPV1_i_min, evalOPV1_i_snd, evalOPV1_i,
                hse_arg, consEnv_zero, sIn, sS]
          | succ q => exact congrFun hse_arg q
        rw [evalOPV1_i, haS]
      have hlt_ev : evalOPV1_i (ltOPV1_i
          (minOPV1_i (.comp PStep.cost (Fin.cases (minOPV1_i (.comp PStep.next
            (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (.comp PStep.costBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
          (minOPV1_i (.comp PStep.cost (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (.comp PStep.costBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))) (consEnv s xs) =
          if PStep.evalCost yS (PStep.evalNext yS sS) < PStep.evalCost yS sS then 1 else 0 := by
        have haN : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (.comp PStep.next
            (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ))) j) (consEnv s xs)) =
            consEnv (PStep.evalNext yS sS) yS := by
          funext j; cases j using Fin.cases with
          | zero => exact hns_ev
          | succ q => exact congrFun hse_arg q
        have haS : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ))) j) (consEnv s xs)) =
            consEnv sS yS := by
          funext j; cases j using Fin.cases with
          | zero =>
              simp only [Fin.cases_zero, evalOPV1_i_min, evalOPV1_i_snd, evalOPV1_i,
                hse_arg, consEnv_zero, sIn, sS]
          | succ q => exact congrFun hse_arg q
        rw [evalOPV1_i_lt]
        have hcN : evalOPV1_i (minOPV1_i (.comp PStep.cost (Fin.cases (minOPV1_i (.comp PStep.next
            (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (.comp PStep.costBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ))))) (consEnv s xs) =
            PStep.evalCost yS (PStep.evalNext yS sS) := by
          rw [evalOPV1_i_min, evalOPV1_i, haN, evalOPV1_i, hse_arg]; rfl
        have hcS : evalOPV1_i (minOPV1_i (.comp PStep.cost (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
            (.comp PStep.costBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
              (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ))))) (consEnv s xs) =
            PStep.evalCost yS sS := by
          rw [evalOPV1_i_min, evalOPV1_i, haS, evalOPV1_i, hse_arg]; rfl
        rw [hcN, hcS]
      have hm1 : (if k + rem = T then 1 else 0) ≠ 0 ∧
          (if (if (if rem = 0 then 1 else 0) = 0 then 1 else 0) ≠ 0 ∧
            (if (if wk ≤ wkBdV then 1 else 0) ≠ 0 ∧
              (if witnessBoolK (consEnv k ρ) (fstNat wk) φ = true then 1 else 0) ≠ 0
              then 1 else 0) ≠ 0 then 1 else 0) ≠ 0 := by simp [hMid.1, hMid.2.1, hMid.2.2.1, hMid.2.2.2]
      by_cases hltS : PStep.evalCost yS (PStep.evalNext yS sS) < PStep.evalCost yS sS
      · -- Subcase 1a: `PStep` steps to `nS := PStep.evalNext yS sS`!
        set nS := PStep.evalNext yS sS
        have hnS_bl : bitLen nS ≤ pSIn.eval (maxBitLen xs) :=
          Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
            (Nat.le_trans (opv1_poly_bitLen PStep.solBound yS)
              (Nat.le_trans (PolyBound.eval_mono _ (hstep_mb k (fstNat wk) hk_le hfst_bl))
                (Nat.le_trans (PolyBound.le_eval_comp _ _ _) (PolyBound.le_eval_max_right _ _ _))))
        set uNext := pairNat (pairNat k rem) (pairNat wk nS)
        have hu_le : uNext ≤ solBdV := hstate_fit k rem wk nS (by omega) (by omega) hMid.2.2.1 hnS_bl
        have hnext_eq : P.evalNext xs s = uNext := by
          dsimp only [OraclePLSInstance.evalNext, P, oplsIndCompose]
          simp only [evalOPV1_i_ite, evalOPV1_i_orBool, evalOPV1_i_andBool, evalOPV1_i_notBool,
            hΔ_ev, hsum_ev, hrz_ev, hwk_ev, hΦ_ev, hlt_ev]
          simp only [hnotDone, eq_true hm1, hltS, ↓reduceIte, Nat.one_ne_zero]
          simp only [evalOPV1_i_pair, hns_ev]
          simp only [evalOPV1_i_ofPV1, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i, consEnv_zero]
          exact Nat.min_eq_left hu_le
        have hcN_le : P.evalCost xs uNext ≤ padAppendNat wmV rem (PStep.evalCost yS nS + 1) := by
          rw [hcost_eq uNext]
          simp only [uNext, fstNat_pairNat, sndNat_pairNat]
          split_ifs
          · have hnS_min : min nS (evalOPV1_i PStep.solBound yS) = nS := Nat.min_eq_left (Nat.min_le_right _ _)
            rw [hnS_min]; exact Nat.min_le_left _ _
        have hstrict := padAppendNat_lt_of_lo_lt (a := rem)
          (by omega : PStep.evalCost yS nS + 1 < PStep.evalCost yS sS + 1) hsc_fit.2
        rw [hcs_eq, hnext_eq] at hle_opt; omega
      · -- Subcase 1b: `sS` IS a local optimum of `PStep`! Advance `k → k + 1, rem → rem - 1`!
        have hoptS : PStep.IsLocalOpt yS sS := ⟨Nat.min_le_right _ _, by omega⟩
        have houtS := hS k (fstNat wk) sS (by omega) hMid.2.2.2 hoptS
        set rawNext := evalOPV1_i PStep.proj (consEnv sS yS)
        set w1 := evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat rawNext) (consEnv (k + 1) ρ))
        set w2 := evalPV1Pure (trimAnyFuncK Δ) (consEnv (sndNat rawNext) ρ)
        set wNext := pairNat w1 w2
        have htf := htrim_fit rawNext (k + 1) (by omega)
        have hok_next : witnessBoolK (consEnv (k + 1) ρ) w1 φ = true ∨ witnessAnyK ρ w2 Δ = true := by
          simp only [witnessAnyK, witnessAnyK_map_rename_succ, Bool.or_eq_true] at houtS
          rcases houtS with h1 | h2
          · rw [witnessBoolK_subst] at h1
            have hce : (fun i => evalTermPure (consEnv k ρ) (substZeroInPlace (succTerm (.var 0)) i)) =
                consEnv (k + 1) ρ := by
              funext i; cases i using Fin.cases with
              | zero => simp only [substZeroInPlace, Fin.cases_zero, evalTermPure_succTerm]; rfl
              | succ _ => rfl
            rw [hce] at h1
            exact Or.inl (htf.2.1 h1)
          · exact Or.inr (htf.2.2 h2)
        set uNext := pairNat (pairNat (k + 1) (rem - 1)) (pairNat wNext 0)
        have hu_le : uNext ≤ solBdV :=
          hstate_fit (k + 1) (rem - 1) wNext 0 (by omega) (by omega) htf.1 (by simp [bitLen_zero])
        have hnext_eq : P.evalNext xs s = uNext := by
          have htr_ev : evalOPV1_i (.comp (pairOPV1_i
              (.comp (.ofPV1 lvl (trimWitnessFunc2 φ)) (Fin.cases (fstOPV1_i (.proj 0))
                (Fin.cases (.proj 1) (fun i => .proj i.succ.succ.succ))))
              (.comp (.ofPV1 lvl (trimAnyFuncK Δ)) (Fin.cases (sndOPV1_i (.proj 0))
                (fun i => .proj i.succ.succ.succ))))
              (Fin.cases (.comp PStep.proj (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
                (.comp PStep.solBound (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
                  (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
                (Fin.cases (pairOPV1_i (fstOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0)))) (.proj 1))
                  (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))))
                (Fin.cases (.comp (.ofPV1 lvl succFunc) (fun _ => fstOPV1_i (fstOPV1_i (.proj 0))))
                  (fun i => .proj i.succ)))) (consEnv s xs) = wNext := by
            rw [evalOPV1_i, evalOPV1_i_pair]
            congr 1
            · rw [evalOPV1_i, evalOPV1_i_ofPV1]; congr 1; funext j; cases j using Fin.cases with
              | zero =>
                  dsimp only [Fin.cases_zero]
                  rw [evalOPV1_i_fst, evalOPV1_i]; dsimp only [Fin.cases_zero]; rw [hprojS_ev]; rfl
              | succ q => cases q using Fin.cases with
                | zero =>
                    change evalOPV1_i (.comp (.ofPV1 lvl succFunc)
                      (fun _ => fstOPV1_i (fstOPV1_i (.proj 0)))) (consEnv s xs) = k + 1
                    rw [evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_succFunc, evalOPV1_i_fst,
                      evalOPV1_i_fst, evalOPV1_i]
                    rfl
                | succ _ => rfl
            · rw [evalOPV1_i, evalOPV1_i_ofPV1]; congr 1; funext j; cases j using Fin.cases with
              | zero =>
                  dsimp only [Fin.cases_zero]
                  rw [evalOPV1_i_snd, evalOPV1_i]; dsimp only [Fin.cases_zero]; rw [hprojS_ev]; rfl
              | succ _ => rfl
          dsimp only [OraclePLSInstance.evalNext, P, oplsIndCompose]
          simp only [evalOPV1_i_ite, evalOPV1_i_orBool, evalOPV1_i_andBool, evalOPV1_i_notBool,
            hΔ_ev, hsum_ev, hrz_ev, hwk_ev, hΦ_ev, hlt_ev]
          simp only [hnotDone, eq_true hm1, hltS, ↓reduceIte, Nat.one_ne_zero]
          simp only [evalOPV1_i_pair, htr_ev]
          simp only [evalOPV1_i_ofPV1, evalPV1Pure_succFunc, evalPV1Pure_predFunc,
            evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i, consEnv_zero]
          exact Nat.min_eq_left hu_le
        have hcost_lt : P.evalCost xs uNext < padAppendNat wmV rem (PStep.evalCost yS sS + 1) := by
          rw [hcost_eq uNext]
          simp only [uNext, fstNat_pairNat, sndNat_pairNat]
          have hwf : fstNat wNext = w1 := fstNat_pairNat w1 w2
          have hws : sndNat wNext = w2 := sndNat_pairNat w1 w2
          rw [hwf, hws]
          split_ifs with hDN hMN
          · rw [Nat.zero_min]
            have h := padAppendNat_lt_of_hi_lt (wm := wmV) (a₁ := 0) (b₁ := 0)
              (by omega : 0 < rem) (by simp [bitLen_zero]) hsc_fit.2
            have hz : padAppendNat wmV 0 0 = 0 := by unfold padAppendNat; simp
            rw [hz] at h; exact h
          · have hnext_fit := hstep_c_fit (k + 1) w1
              (min 0 (evalOPV1_i PStep.solBound (consEnv (pairNat w1 wΓ) (consEnv (k + 1) ρ))))
              (by omega)
              (Nat.le_trans (bitLen_mono (by simpa only [wNext, fstNat_pairNat] using fstNat_le wNext))
                (hwk_cap_bl wNext htf.1))
            exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
              (padAppendNat_lt_of_hi_lt (by omega : rem - 1 < rem) hnext_fit.2 hsc_fit.2)
          · exfalso; apply hMN
            refine ⟨by omega, ?_, htf.1, ?_⟩
            · intro hr0; apply hDN
              rcases hok_next with h1 | h2
              · exact Or.inr ⟨by omega, hr0, h1⟩
              · exact Or.inl h2
            · exact hok_next.elim id (fun h2 => False.elim (hDN (Or.inl h2)))
        rw [hcs_eq, hnext_eq] at hle_opt; omega
    · -- Invalid state! Either `PBase` steps to lower cost, or initializes `(0, T, w0Trim, 0)`!
      set sB := min sIn (evalOPV1_i PBase.solBound xs)
      have hbc_fit := hbase_c_fit sB
      have hcs_eq : P.evalCost xs s = padAppendNat wmV (T + 1) (PBase.evalCost xs sB + 1) := by
        rw [hcost_eq s]
        split_ifs
        · exact False.elim (hDone ‹_›)
        · exact Nat.min_eq_left (padAppendNat_le_of_le (Nat.le_refl _) hbc_fit.1 (Nat.le_refl _))
      have hm0 : ¬ ((if k + rem = T then 1 else 0) ≠ 0 ∧
          (if (if (if rem = 0 then 1 else 0) = 0 then 1 else 0) ≠ 0 ∧
            (if (if wk ≤ wkBdV then 1 else 0) ≠ 0 ∧
              (if witnessBoolK (consEnv k ρ) (fstNat wk) φ = true then 1 else 0) ≠ 0
              then 1 else 0) ≠ 0 then 1 else 0) ≠ 0) := by
        intro hc; apply hMid; simp at hc; exact hc
      have haB : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
          (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ) j) (consEnv s xs)) =
          consEnv sB xs := by
        funext j; cases j using Fin.cases with
        | zero => simp [evalOPV1_i_min, evalOPV1_i_snd, evalOPV1_i, sIn, sB]
        | succ _ => rfl
      have hnb_ev : evalOPV1_i (minOPV1_i (.comp PBase.next (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
          (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
          (.comp PBase.solBound (fun i => .proj i.succ))) (consEnv s xs) = PBase.evalNext xs sB := by
        simp only [evalOPV1_i_min, evalOPV1_i, haB, consEnv_succ, OraclePLSInstance.evalNext]
      have hltB_ev : evalOPV1_i (ltOPV1_i
          (minOPV1_i (.comp PBase.cost (Fin.cases (minOPV1_i (.comp PBase.next
            (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (.comp PBase.costBound (fun i => .proj i.succ)))
          (minOPV1_i (.comp PBase.cost (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (.comp PBase.costBound (fun i => .proj i.succ)))) (consEnv s xs) =
          if PBase.evalCost xs (PBase.evalNext xs sB) < PBase.evalCost xs sB then 1 else 0 := by
        have haNB : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (minOPV1_i (.comp PBase.next
            (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ) j) (consEnv s xs)) =
            consEnv (PBase.evalNext xs sB) xs := by
          funext j; cases j using Fin.cases with
          | zero => exact hnb_ev
          | succ _ => rfl
        rw [evalOPV1_i_lt]
        have hcNB : evalOPV1_i (minOPV1_i (.comp PBase.cost (Fin.cases (minOPV1_i (.comp PBase.next
            (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (.comp PBase.costBound (fun i => .proj i.succ))) (consEnv s xs) =
            PBase.evalCost xs (PBase.evalNext xs sB) := by
          rw [evalOPV1_i_min, evalOPV1_i, haNB, evalOPV1_i]; rfl
        have hcB : evalOPV1_i (minOPV1_i (.comp PBase.cost (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
            (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
            (.comp PBase.costBound (fun i => .proj i.succ))) (consEnv s xs) =
            PBase.evalCost xs sB := by
          rw [evalOPV1_i_min, evalOPV1_i, haB, evalOPV1_i]; rfl
        rw [hcNB, hcB]
      by_cases hltB : PBase.evalCost xs (PBase.evalNext xs sB) < PBase.evalCost xs sB
      · -- Subcase 2a: `PBase` steps to `nB := PBase.evalNext xs sB`!
        set nB := PBase.evalNext xs sB
        have hnB_bl : bitLen nB ≤ pSIn.eval (maxBitLen xs) :=
          Nat.le_trans (bitLen_mono (Nat.min_le_right _ _))
            (Nat.le_trans (opv1_poly_bitLen PBase.solBound xs) (PolyBound.le_eval_max_left _ _ _))
        set uNext := pairNat (pairNat (T + 1) 0) (pairNat 0 nB)
        have hu_le : uNext ≤ solBdV :=
          hstate_fit (T + 1) 0 0 nB (Nat.le_refl _) (Nat.zero_le _) (Nat.zero_le _) hnB_bl
        have hnext_eq : P.evalNext xs s = uNext := by
          dsimp only [OraclePLSInstance.evalNext, P, oplsIndCompose]
          simp only [evalOPV1_i_ite, evalOPV1_i_orBool, evalOPV1_i_andBool, evalOPV1_i_notBool,
            hΔ_ev, hsum_ev, hrz_ev, hwk_ev, hΦ_ev, hltB_ev]
          simp only [hnotDone, hm0, hltB, and_self, ↓reduceIte, Nat.one_ne_zero]
          simp only [evalOPV1_i_pair, hnb_ev, evalOPV1_i_ofPV1, evalPV1Pure_succFunc, evalOPV1_i,
            consEnv_succ, evalPV1Pure_termToFunc]
          exact Nat.min_eq_left hu_le
        have hcost_lt : P.evalCost xs uNext < padAppendNat wmV (T + 1) (PBase.evalCost xs sB + 1) := by
          rw [hcost_eq uNext]
          simp only [uNext, fstNat_pairNat, sndNat_pairNat]
          split_ifs with hDN hMN
          · rw [Nat.zero_min]
            have h := padAppendNat_lt_of_hi_lt (wm := wmV) (a₁ := 0) (b₁ := 0)
              (by omega : 0 < T + 1) (by simp [bitLen_zero]) hbc_fit.2
            have hz : padAppendNat wmV 0 0 = 0 := by unfold padAppendNat; simp
            rw [hz] at h; exact h
          · exfalso; omega
          · have hnB_min : min nB (evalOPV1_i PBase.solBound xs) = nB := Nat.min_eq_left (Nat.min_le_right _ _)
            rw [hnB_min]
            exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
              (padAppendNat_lt_of_lo_lt (a := T + 1)
                (by omega : PBase.evalCost xs nB + 1 < PBase.evalCost xs sB + 1) hbc_fit.2)
        rw [hcs_eq, hnext_eq] at hle_opt; omega
      · -- Subcase 2b: `sB` IS a local optimum of `PBase`! Move to `(0, T, w0Trim, 0)`!
        have hoptB : PBase.IsLocalOpt xs sB := ⟨Nat.min_le_right _ _, by omega⟩
        have houtB := hB sB hoptB
        set raw0 := evalOPV1_i PBase.proj (consEnv sB xs)
        set w1 := evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat raw0) (consEnv 0 ρ))
        set w2 := evalPV1Pure (trimAnyFuncK Δ) (consEnv (sndNat raw0) ρ)
        set w0 := pairNat w1 w2
        have htf := htrim_fit raw0 0 (Nat.zero_le T)
        have hok0 : witnessBoolK (consEnv 0 ρ) w1 φ = true ∨ witnessAnyK ρ w2 Δ = true := by
          simp only [witnessAnyK, Bool.or_eq_true] at houtB
          rcases houtB with h1 | h2
          · rw [witnessBoolK_subst] at h1
            have hce : (fun i => evalTermPure ρ (substOne zeroTerm i)) = consEnv 0 ρ := by
              funext i; cases i using Fin.cases <;> rfl
            rw [hce] at h1
            exact Or.inl (htf.2.1 h1)
          · exact Or.inr (htf.2.2 h2)
        set uNext := pairNat (pairNat 0 T) (pairNat w0 0)
        have hu_le : uNext ≤ solBdV :=
          hstate_fit 0 T w0 0 (Nat.zero_le _) (by omega) htf.1 (by simp [bitLen_zero])
        have hnext_eq : P.evalNext xs s = uNext := by
          have htr_ev : evalOPV1_i (.comp (pairOPV1_i
              (.comp (.ofPV1 lvl (trimWitnessFunc2 φ)) (Fin.cases (fstOPV1_i (.proj 0))
                (Fin.cases (.proj 1) (fun i => .proj i.succ.succ.succ))))
              (.comp (.ofPV1 lvl (trimAnyFuncK Δ)) (Fin.cases (sndOPV1_i (.proj 0))
                (fun i => .proj i.succ.succ.succ))))
              (Fin.cases (.comp PBase.proj (Fin.cases (minOPV1_i (sndOPV1_i (sndOPV1_i (.proj 0)))
                (.comp PBase.solBound (fun i => .proj i.succ))) (fun i => .proj i.succ)))
                (Fin.cases (.zero (ctx + 2)) (fun i => .proj i.succ)))) (consEnv s xs) = w0 := by
            rw [evalOPV1_i, evalOPV1_i_pair]
            congr 1
            · rw [evalOPV1_i, evalOPV1_i_ofPV1]; congr 1; funext j; cases j using Fin.cases with
              | zero =>
                  dsimp only [Fin.cases_zero]
                  rw [evalOPV1_i_fst, evalOPV1_i]; dsimp only [Fin.cases_zero]; rw [evalOPV1_i, haB]; rfl
              | succ q => cases q using Fin.cases <;> rfl
            · rw [evalOPV1_i, evalOPV1_i_ofPV1]; congr 1; funext j; cases j using Fin.cases with
              | zero =>
                  dsimp only [Fin.cases_zero]
                  rw [evalOPV1_i_snd, evalOPV1_i]; dsimp only [Fin.cases_zero]; rw [evalOPV1_i, haB]; rfl
              | succ _ => rfl
          dsimp only [OraclePLSInstance.evalNext, P, oplsIndCompose]
          simp only [evalOPV1_i_ite, evalOPV1_i_orBool, evalOPV1_i_andBool, evalOPV1_i_notBool,
            hΔ_ev, hsum_ev, hrz_ev, hwk_ev, hΦ_ev, hltB_ev]
          simp only [hnotDone, hm0, hltB, and_self, ↓reduceIte, Nat.one_ne_zero]
          simp only [evalOPV1_i_pair, htr_ev]
          simp only [evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ, evalPV1Pure_termToFunc]
          exact Nat.min_eq_left hu_le
        have hcost_lt : P.evalCost xs uNext < padAppendNat wmV (T + 1) (PBase.evalCost xs sB + 1) := by
          rw [hcost_eq uNext]
          simp only [uNext, fstNat_pairNat, sndNat_pairNat]
          have hwf : fstNat w0 = w1 := fstNat_pairNat w1 w2
          have hws : sndNat w0 = w2 := sndNat_pairNat w1 w2
          rw [hwf, hws]
          split_ifs with hDN hMN
          · rw [Nat.zero_min]
            have h := padAppendNat_lt_of_hi_lt (wm := wmV) (a₁ := 0) (b₁ := 0)
              (by omega : 0 < T + 1) (by simp [bitLen_zero]) hbc_fit.2
            have hz : padAppendNat wmV 0 0 = 0 := by unfold padAppendNat; simp
            rw [hz] at h; exact h
          · have h0_fit := hstep_c_fit 0 w1
              (min 0 (evalOPV1_i PStep.solBound (consEnv (pairNat w1 wΓ) (consEnv 0 ρ))))
              (Nat.zero_le T)
              (Nat.le_trans (bitLen_mono (by simpa only [w0, fstNat_pairNat] using fstNat_le w0))
                (hwk_cap_bl w0 htf.1))
            exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _)
              (padAppendNat_lt_of_hi_lt (by omega : T < T + 1) h0_fit.2 hbc_fit.2)
          · exfalso; apply hMN
            refine ⟨Nat.zero_add T, ?_, htf.1, ?_⟩
            · intro hT0; apply hDN
              rcases hok0 with h1 | h2
              · exact Or.inr ⟨Nat.zero_add T, hT0, h1⟩
              · exact Or.inl h2
            · exact hok0.elim id (fun h2 => False.elim (hDN (Or.inl h2)))
        rw [hcs_eq, hnext_eq] at hle_opt; omega

/-- **Buss–Krajíček / KPT Arbitrary-Level `Tⁱ₂` Sequent Witnessing (`ti2_sequent_witnessing_pls_i`):**
For EVERY level `lvl : Nat` simultaneously, every `Ti2Proof (lvl + 1) Γ Δ` derivation is
constructively witnessed by an `OraclePLSInstance lvl (ctx + 1)` (`PLS^{Σᵖ_{lvl}}`) whose every
local optimum projects to a valid `witnessAnyK ρ · Δ = true` witness. -/
theorem ti2_sequent_witnessing_pls_i (lvl : Nat) {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : Ti2Proof (lvl + 1) Γ Δ) :
    ∃ P : OraclePLSInstance lvl (ctx + 1), IsPLSSeqWitness Γ Δ P := by
  induction π with
  | ax h1 h2 _ =>
      rcases exists_projAllOPV1_i (lvl := lvl) h1 with ⟨p, hp⟩
      rcases exists_injAnyOPV1_i h2 p with ⟨g, hg⟩
      exact ⟨oplsOfFunc g, fun ρ w s hall _ => by
        rw [evalOPV1_i_oplsOfFunc_proj]; exact hg ρ (consEnv w ρ) (hp ρ w hall)⟩
  | @basicAx c _ _ φ hax hm =>
      have h0 : IsSigma0b φ = true := bussBasicAx_isSigma0b hax
      rcases exists_injAnyOPV1_i hm
        (.comp (.ofPV1 lvl (sigma0bWitnessFunc φ)) (fun i => .proj i.succ)) with ⟨g, hg⟩
      refine ⟨oplsOfFunc g, fun ρ w s _ _ => ?_⟩
      rw [evalOPV1_i_oplsOfFunc_proj]
      apply hg ρ (consEnv w ρ)
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ]
      rw [witnessBoolK_eq_witnessBool ρ _ (isSigma1b_of_isSigma0b h0)]
      exact witnessBool_sigma0bWitnessFunc φ h0 ρ (bussBasicAx_sound ρ hax)
  | @arithAx c _ _ φ hax hm =>
      have h0 : IsSigma0b φ = true := arithBasicAx_isSigma0b hax
      rcases exists_injAnyOPV1_i hm
        (.comp (.ofPV1 lvl (sigma0bWitnessFunc φ)) (fun i => .proj i.succ)) with ⟨g, hg⟩
      refine ⟨oplsOfFunc g, fun ρ w s _ _ => ?_⟩
      rw [evalOPV1_i_oplsOfFunc_proj]
      apply hg ρ (consEnv w ρ)
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ]
      rw [witnessBoolK_eq_witnessBool ρ _ (isSigma1b_of_isSigma0b h0)]
      exact witnessBool_sigma0bWitnessFunc φ h0 ρ (arithBasicAx_sound ρ hax)
  | @hierAx c _ _ φ hax hm =>
      have h0 : IsSigma0b φ = true := hierBasicAx_isSigma0b hax
      rcases exists_injAnyOPV1_i hm
        (.comp (.ofPV1 lvl (sigma0bWitnessFunc φ)) (fun i => .proj i.succ)) with ⟨g, hg⟩
      refine ⟨oplsOfFunc g, fun ρ w s _ _ => ?_⟩
      rw [evalOPV1_i_oplsOfFunc_proj]
      apply hg ρ (consEnv w ρ)
      simp only [evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ]
      rw [witnessBoolK_eq_witnessBool ρ _ (isSigma1b_of_isSigma0b h0)]
      exact witnessBool_sigma0bWitnessFunc φ h0 ρ
        ((evalSigma0b_iff_sat ρ h0).mpr (hierBasicAx_sound ρ hax))
  | botL h =>
      rcases exists_projAllOPV1_i (lvl := lvl) h with ⟨p, hp⟩
      exact ⟨oplsOfFunc (.zero _), fun ρ w _ hall _ => by have hb := hp ρ w hall; cases hb⟩
  | topR h =>
      rcases exists_injAnyOPV1_i (lvl := lvl) h (.zero _) with ⟨g, hg⟩
      exact ⟨oplsOfFunc g, fun ρ w s _ _ => by
        rw [evalOPV1_i_oplsOfFunc_proj]; exact hg ρ (consEnv w ρ) rfl⟩
  | @weaken _ Γ₁ Γ₂ Δ₁ Δ₂ h1 h2 hΔ₁ _ ih =>
      rcases ih with ⟨P, hP⟩
      rcases exists_repackAllOPV1_i (lvl := lvl) Γ₁ h1 with ⟨rA, hrA⟩
      rcases exists_repackAnyOPV1_i lvl Δ₁ h2 hΔ₁ with ⟨rB, hrB⟩
      let P1 := oplsPrecomp (Fin.cases rA (fun i => .proj i.succ)) P
      let gMap : OraclePV1Func_i lvl (_ + 2) :=
        .comp rB (Fin.cases (.proj 0) (fun i => .proj i.succ.succ))
      refine ⟨oplsMap gMap P1, fun ρ w s hall hopt => ?_⟩
      have hm := oplsMap_spec gMap P1 (consEnv w ρ) s
      have hp := oplsPrecomp_spec (Fin.cases rA (fun i => .proj i.succ)) P (consEnv w ρ) s
      have ha : (fun j => evalOPV1_i (Fin.cases rA (fun i => .proj i.succ) j) (consEnv w ρ)) =
          consEnv (evalOPV1_i rA (consEnv w ρ)) ρ := by funext j; cases j using Fin.cases <;> rfl
      have hoptP : P.IsLocalOpt (consEnv (evalOPV1_i rA (consEnv w ρ)) ρ) s := by
        rw [← ha]; exact hp.1.mp (hm.1.mp hopt)
      have hout := hP ρ _ s (hrA ρ w hall) hoptP
      rw [hm.2, hp.2]
      have ha2 : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ) j)
          (consEnv (evalOPV1_i P.proj (consEnv s
            (fun j => evalOPV1_i (Fin.cases rA (fun i => .proj i.succ) j) (consEnv w ρ))))
            (consEnv w ρ))) =
          consEnv (evalOPV1_i P.proj (consEnv s (consEnv (evalOPV1_i rA (consEnv w ρ)) ρ))) ρ := by
        funext j; cases j using Fin.cases with
        | zero => simp only [Fin.cases_zero, evalOPV1_i, consEnv_zero, ha]
        | succ _ => rfl
      simp only [gMap, evalOPV1_i, ha2]
      exact hrB ρ _ hout
  | eqRefl t hm =>
      rcases exists_injAnyOPV1_i (lvl := lvl) hm (.zero _) with ⟨g, hg⟩
      exact ⟨oplsOfFunc g, fun ρ w s _ _ => by
        rw [evalOPV1_i_oplsOfFunc_proj]; exact hg ρ (consEnv w ρ) (by simp [witnessBoolK])⟩
  | eqSubst t₁ t₂ φ _ =>
      refine ⟨oplsOfFunc (pairOPV1_i (fstOPV1_i (sndOPV1_i (.proj 0))) (.zero _)), fun ρ w s hall _ => ?_⟩
      rw [evalOPV1_i_oplsOfFunc_proj]
      simp only [witnessAllK, Bool.and_eq_true] at hall
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := by
        have h := hall.1; simp only [witnessBoolK, decide_eq_true_eq] at h; exact h
      simp only [evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i, consEnv_zero,
        witnessAnyK, fstNat_pairNat, Bool.or_eq_true]
      left; have hφ1 := hall.2.1; rw [witnessBoolK_subst] at hφ1 ⊢
      have hfn : (fun i => evalTermPure ρ (substOne t₁ i)) = (fun i => evalTermPure ρ (substOne t₂ i)) := by
        funext i; cases i using Fin.cases with
        | zero => exact heq
        | succ _ => rfl
      rwa [← hfn]
  | @negL _ _ _ φ _ _ ih =>
      rcases ih with ⟨P, hP⟩
      let P1 := oplsPrecomp (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)) P
      refine ⟨oplsMap (sndOPV1_i (.proj 0)) P1, fun ρ w s hall hopt => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true, Bool.not_eq_true'] at hall
      have hm := oplsMap_spec (sndOPV1_i (.proj 0)) P1 (consEnv w ρ) s
      have hp := oplsPrecomp_spec (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)) P (consEnv w ρ) s
      have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ) j)
          (consEnv w ρ)) = consEnv (sndNat w) ρ := by
        funext j; cases j using Fin.cases <;> simp [evalOPV1_i_snd, evalOPV1_i]
      have hout := hP ρ (sndNat w) s hall.2 (by rw [← ha]; exact hp.1.mp (hm.1.mp hopt))
      simp only [witnessAnyK, Bool.or_eq_true] at hout
      rw [hm.2, hp.2, ha]; simp only [evalOPV1_i_snd, evalOPV1_i, consEnv_zero]
      exact hout.elim (fun hφ => False.elim ((evalBussFormBool_eq_false_iff_not_sat ρ φ).mp hall.1
        (witnessBoolK_implies_sat ρ _ φ hφ))) id
  | @negR c _ _ φ hlo _ ih =>
      rcases ih with ⟨P, hP⟩
      let dec : OraclePV1Func_i lvl (c + 1) := .comp (lowerKbDecider lvl φ) (fun i => .proj i.succ)
      let wφ : OraclePV1Func_i lvl (c + 1) := .comp (lowerKbWitnessFinder lvl φ) (fun i => .proj i.succ)
      let P1 := oplsMap (pairOPV1_i (.zero _) (.proj 0))
        (oplsPrecomp (Fin.cases (pairOPV1_i wφ (.proj 0)) (fun i => .proj i.succ)) P)
      refine ⟨oplsBranch dec P1 (oplsOfFunc (.zero _)), fun ρ w s hall hopt => ?_⟩
      have hdec : evalOPV1_i dec (consEnv w ρ) = if evalBussFormBool ρ φ then 1 else 0 := by
        simp only [dec, evalOPV1_i, consEnv_succ]; exact (oracleCheckers_correct lvl).2.2.1 φ ρ hlo
      have hbr := oplsBranch_spec dec P1 (oplsOfFunc (.zero _)) (consEnv w ρ) s
      cases hb : evalBussFormBool ρ φ with
      | false =>
          have h0 : evalOPV1_i dec (consEnv w ρ) = 0 := by simp [hdec, hb]
          rw [(hbr.2 h0).2, evalOPV1_i_oplsOfFunc_proj]
          simp only [witnessAnyK, witnessBoolK, hb, Bool.not_false, Bool.true_or]
      | true =>
          have hne : evalOPV1_i dec (consEnv w ρ) ≠ 0 := by simp [hdec, hb]
          have hopt1 := (hbr.1 hne).1.mp hopt
          rw [(hbr.1 hne).2]
          have hm := oplsMap_spec (pairOPV1_i (.zero (c + 2)) (.proj 0))
            (oplsPrecomp (Fin.cases (pairOPV1_i wφ (.proj 0)) (fun i => .proj i.succ)) P) (consEnv w ρ) s
          have hp := oplsPrecomp_spec (Fin.cases (pairOPV1_i wφ (.proj 0)) (fun i => .proj i.succ)) P (consEnv w ρ) s
          have ha : (fun j => evalOPV1_i (Fin.cases (pairOPV1_i wφ (.proj 0)) (fun i => .proj i.succ) j)
              (consEnv w ρ)) = consEnv (pairNat (evalOPV1_i wφ (consEnv w ρ)) w) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_pair, evalOPV1_i]
            | succ _ => rfl
          have hwφ : witnessBoolK ρ (evalOPV1_i wφ (consEnv w ρ)) φ = true := by
            simp only [wφ, evalOPV1_i, consEnv_succ]
            exact witnessBoolK_lowerKbWitnessFinder lvl φ ρ hlo ((evalBussFormBool_iff_sat ρ φ).mp hb)
          have hout := hP ρ (pairNat (evalOPV1_i wφ (consEnv w ρ)) w) s
            (by simp [witnessAllK, hwφ, hall]) (by rw [← ha]; exact hp.1.mp (hm.1.mp hopt1))
          rw [hm.2, hp.2, ha]
          simp only [evalOPV1_i_pair, evalOPV1_i, consEnv_zero, witnessAnyK, sndNat_pairNat,
            Bool.or_eq_true]
          exact Or.inr hout
  | @conjL c _ _ _ _ _ ih =>
      rcases ih with ⟨P, hP⟩
      let w' : OraclePV1Func_i lvl (c + 1) :=
        pairOPV1_i (fstOPV1_i (fstOPV1_i (.proj 0)))
          (pairOPV1_i (sndOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (.proj 0)))
      refine ⟨oplsPrecomp (Fin.cases w' (fun i => .proj i.succ)) P, fun ρ w s hall hopt => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true] at hall
      have hp := oplsPrecomp_spec (Fin.cases w' (fun i => .proj i.succ)) P (consEnv w ρ) s
      have ha : (fun j => evalOPV1_i (Fin.cases w' (fun i => .proj i.succ) j) (consEnv w ρ)) =
          consEnv (pairNat (fstNat (fstNat w)) (pairNat (sndNat (fstNat w)) (sndNat w))) ρ := by
        funext j; cases j using Fin.cases with
        | zero => simp [w', evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
        | succ _ => rfl
      rw [hp.2, ha]
      exact hP ρ _ s (by simp [witnessAllK, hall.1.1, hall.1.2, hall.2]) (by rw [← ha]; exact hp.1.mp hopt)
  | @conjR c _ Δ _ _ hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨P1, hP1⟩; rcases ih2 with ⟨P2, hP2⟩
      let P2S := oplsPrecomp (fun i => .proj i.succ) P2
      let Pseq := oplsSeqCompose P1 P2S
      let dSel : OraclePV1Func_i lvl (c + 2) :=
        selectAnyOPV1_i Δ (fun i => .proj i.succ.succ)
          (sndOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (sndOPV1_i (.proj 0)))
      let gMap : OraclePV1Func_i lvl (c + 2) :=
        pairOPV1_i (pairOPV1_i (fstOPV1_i (fstOPV1_i (.proj 0))) (fstOPV1_i (sndOPV1_i (.proj 0)))) dSel
      refine ⟨oplsMap gMap Pseq, fun ρ w s hall hopt => ?_⟩
      have hm := oplsMap_spec gMap Pseq (consEnv w ρ) s
      obtain ⟨s₁, s₂, ho1, ho2, hproj⟩ := oplsSeqCompose_spec P1 P2S (consEnv w ρ) s (hm.1.mp hopt)
      have hp2 := oplsPrecomp_spec (fun i => .proj i.succ) P2
        (consEnv (evalOPV1_i P1.proj (consEnv s₁ (consEnv w ρ))) (consEnv w ρ)) s₂
      have h1 := hP1 ρ w s₁ hall ho1
      have h2 := hP2 ρ w s₂ hall (hp2.1.mp ho2)
      simp only [witnessAnyK, Bool.or_eq_true] at h1 h2
      rw [hm.2, hproj, hp2.2]
      set y1 := evalOPV1_i P1.proj (consEnv s₁ (consEnv w ρ))
      set y2 := evalOPV1_i P2.proj (consEnv s₂ (consEnv w ρ))
      have haSel : ∀ b1 b2 : Bool,
          (b1 = true ∨ b2 = true) → True := fun _ _ _ => trivial
      have hsel : witnessAnyK ρ (sndNat y1) Δ = true ∨ witnessAnyK ρ (sndNat y2) Δ = true →
          witnessAnyK ρ (evalOPV1_i dSel (consEnv (pairNat y1 y2) (consEnv w ρ))) Δ = true := by
        intro hor
        have hch : evalOPV1_i (.comp (witnessAnyCheckOPV1_i lvl Δ)
            (Fin.cases (sndOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))
            (consEnv (pairNat y1 y2) (consEnv w ρ)) = if witnessAnyK ρ (sndNat y1) Δ then 1 else 0 := by
          have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (sndOPV1_i (fstOPV1_i (.proj 0)))
              (fun i => .proj i.succ.succ) j) (consEnv (pairNat y1 y2) (consEnv w ρ))) =
              consEnv (sndNat y1) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_snd, evalOPV1_i_fst, evalOPV1_i]
            | succ _ => rfl
          rw [evalOPV1_i, ha]; exact evalOPV1_i_witnessAnyCheckOPV1_i lvl hΔ ρ (sndNat y1)
        dsimp only [dSel, selectAnyOPV1_i]
        rw [evalOPV1_i_ite, hch]
        simp only [evalOPV1_i_snd, evalOPV1_i_fst, evalOPV1_i, consEnv_zero, fstNat_pairNat, sndNat_pairNat]
        cases hb : witnessAnyK ρ (sndNat y1) Δ with
        | true => simp only [↓reduceIte, Nat.one_ne_zero, hb]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, not_true_eq_false]
            exact hor.elim (fun h => by rw [hb] at h; cases h) id
      simp only [gMap, evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i, consEnv_zero,
        fstNat_pairNat, sndNat_pairNat, witnessAnyK, witnessBoolK, Bool.or_eq_true, Bool.and_eq_true]
      rcases h1 with hφ | hΔ1
      · rcases h2 with hψ | hΔ2
        · exact Or.inl ⟨hφ, hψ⟩
        · exact Or.inr (hsel (Or.inr hΔ2))
      · exact Or.inr (hsel (Or.inl hΔ1))
  | @disjL c _ _ φ _ hφ _ _ _ ih1 ih2 =>
      rcases ih1 with ⟨P1, hP1⟩; rcases ih2 with ⟨P2, hP2⟩
      let chk : OraclePV1Func_i lvl (c + 1) := .comp (witnessCheckOPV1_i lvl φ)
        (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ))
      let w1 : OraclePV1Func_i lvl (c + 1) := pairOPV1_i (fstOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (.proj 0))
      let w2 : OraclePV1Func_i lvl (c + 1) := pairOPV1_i (sndOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (.proj 0))
      let Q1 := oplsPrecomp (Fin.cases w1 (fun i => .proj i.succ)) P1
      let Q2 := oplsPrecomp (Fin.cases w2 (fun i => .proj i.succ)) P2
      refine ⟨oplsBranch chk Q1 Q2, fun ρ w s hall hopt => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true, Bool.or_eq_true] at hall
      have hchk : evalOPV1_i chk (consEnv w ρ) = if witnessBoolK ρ (fstNat (fstNat w)) φ then 1 else 0 := by
        have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (fstOPV1_i (fstOPV1_i (.proj 0)))
            (fun i => .proj i.succ) j) (consEnv w ρ)) = consEnv (fstNat (fstNat w)) ρ := by
          funext j; cases j using Fin.cases <;> simp [evalOPV1_i_fst, evalOPV1_i]
        rw [evalOPV1_i, ha]; exact (oracleCheckers_correct lvl).2.2.2 φ ρ _ hφ
      have hbr := oplsBranch_spec chk Q1 Q2 (consEnv w ρ) s
      cases hb : witnessBoolK ρ (fstNat (fstNat w)) φ with
      | true =>
          have hne : evalOPV1_i chk (consEnv w ρ) ≠ 0 := by simp [hchk, hb]
          have hp := oplsPrecomp_spec (Fin.cases w1 (fun i => .proj i.succ)) P1 (consEnv w ρ) s
          have ha : (fun j => evalOPV1_i (Fin.cases w1 (fun i => .proj i.succ) j) (consEnv w ρ)) =
              consEnv (pairNat (fstNat (fstNat w)) (sndNat w)) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [w1, evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
            | succ _ => rfl
          rw [(hbr.1 hne).2, hp.2, ha]
          exact hP1 ρ _ s (by simp [witnessAllK, hb, hall.2]) (by rw [← ha]; exact hp.1.mp ((hbr.1 hne).1.mp hopt))
      | false =>
          have h0 : evalOPV1_i chk (consEnv w ρ) = 0 := by simp [hchk, hb]
          have hψ : witnessBoolK ρ (sndNat (fstNat w)) _ = true := hall.1.elim (fun h => by rw [hb] at h; cases h) id
          have hp := oplsPrecomp_spec (Fin.cases w2 (fun i => .proj i.succ)) P2 (consEnv w ρ) s
          have ha : (fun j => evalOPV1_i (Fin.cases w2 (fun i => .proj i.succ) j) (consEnv w ρ)) =
              consEnv (pairNat (sndNat (fstNat w)) (sndNat w)) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [w2, evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
            | succ _ => rfl
          rw [(hbr.2 h0).2, hp.2, ha]
          exact hP2 ρ _ s (by simp [witnessAllK, hψ, hall.2]) (by rw [← ha]; exact hp.1.mp ((hbr.2 h0).1.mp hopt))
  | @disjR c _ _ _ _ _ ih =>
      rcases ih with ⟨P, hP⟩
      let gMap : OraclePV1Func_i lvl (c + 2) :=
        pairOPV1_i (pairOPV1_i (fstOPV1_i (.proj 0)) (fstOPV1_i (sndOPV1_i (.proj 0))))
          (sndOPV1_i (sndOPV1_i (.proj 0)))
      refine ⟨oplsMap gMap P, fun ρ w s hall hopt => ?_⟩
      have hm := oplsMap_spec gMap P (consEnv w ρ) s
      have hout := hP ρ w s hall (hm.1.mp hopt)
      rw [hm.2]
      simp only [gMap, evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i, consEnv_zero,
        witnessAnyK, witnessBoolK, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hout ⊢
      rcases hout with hφ | hψ | hΔ
      · exact Or.inl (Or.inl hφ)
      · exact Or.inl (Or.inr hψ)
      · exact Or.inr hΔ
  | @implL c _ _ φ _ hlo _ _ ih1 ih2 =>
      rcases ih1 with ⟨P1, hP1⟩; rcases ih2 with ⟨P2, hP2⟩
      let dec : OraclePV1Func_i lvl (c + 1) := .comp (lowerKbDecider lvl φ) (fun i => .proj i.succ)
      let Q1 := oplsMap (sndOPV1_i (.proj 0))
        (oplsPrecomp (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)) P1)
      let w2 : OraclePV1Func_i lvl (c + 1) := pairOPV1_i (fstOPV1_i (.proj 0)) (sndOPV1_i (.proj 0))
      let Q2 := oplsPrecomp (Fin.cases w2 (fun i => .proj i.succ)) P2
      refine ⟨oplsBranch dec Q2 Q1, fun ρ w s hall hopt => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall
      have hdec : evalOPV1_i dec (consEnv w ρ) = if evalBussFormBool ρ φ then 1 else 0 := by
        simp only [dec, evalOPV1_i, consEnv_succ]; exact (oracleCheckers_correct lvl).2.2.1 φ ρ hlo
      have hbr := oplsBranch_spec dec Q2 Q1 (consEnv w ρ) s
      cases hb : evalBussFormBool ρ φ with
      | true =>
          have hne : evalOPV1_i dec (consEnv w ρ) ≠ 0 := by simp [hdec, hb]
          have hψ : witnessBoolK ρ (fstNat w) _ = true := hall.1.elim (fun hf => by rw [hb] at hf; cases hf) id
          have hp := oplsPrecomp_spec (Fin.cases w2 (fun i => .proj i.succ)) P2 (consEnv w ρ) s
          have ha : (fun j => evalOPV1_i (Fin.cases w2 (fun i => .proj i.succ) j) (consEnv w ρ)) =
              consEnv (pairNat (fstNat w) (sndNat w)) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [w2, evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
            | succ _ => rfl
          rw [(hbr.1 hne).2, hp.2, ha]
          exact hP2 ρ _ s (by simp [witnessAllK, hψ, hall.2]) (by rw [← ha]; exact hp.1.mp ((hbr.1 hne).1.mp hopt))
      | false =>
          have h0 : evalOPV1_i dec (consEnv w ρ) = 0 := by simp [hdec, hb]
          have hm := oplsMap_spec (sndOPV1_i (.proj 0))
            (oplsPrecomp (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)) P1) (consEnv w ρ) s
          have hp := oplsPrecomp_spec (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)) P1 (consEnv w ρ) s
          have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ) j)
              (consEnv w ρ)) = consEnv (sndNat w) ρ := by
            funext j; cases j using Fin.cases <;> simp [evalOPV1_i_snd, evalOPV1_i]
          have hout := hP1 ρ (sndNat w) s hall.2 (by rw [← ha]; exact hp.1.mp (hm.1.mp ((hbr.2 h0).1.mp hopt)))
          simp only [witnessAnyK, Bool.or_eq_true] at hout
          rw [(hbr.2 h0).2, hm.2, hp.2, ha]; simp only [evalOPV1_i_snd, evalOPV1_i, consEnv_zero]
          exact hout.elim (fun hφ => False.elim ((evalBussFormBool_eq_false_iff_not_sat ρ φ).mp hb
            (witnessBoolK_implies_sat ρ _ φ hφ))) id
  | @implR c _ _ φ _ hlo _ ih =>
      rcases ih with ⟨P, hP⟩
      let dec : OraclePV1Func_i lvl (c + 1) := .comp (lowerKbDecider lvl φ) (fun i => .proj i.succ)
      let wφ : OraclePV1Func_i lvl (c + 1) := .comp (lowerKbWitnessFinder lvl φ) (fun i => .proj i.succ)
      let Q1 := oplsPrecomp (Fin.cases (pairOPV1_i wφ (.proj 0)) (fun i => .proj i.succ)) P
      refine ⟨oplsBranch dec Q1 (oplsOfFunc (.zero _)), fun ρ w s hall hopt => ?_⟩
      have hdec : evalOPV1_i dec (consEnv w ρ) = if evalBussFormBool ρ φ then 1 else 0 := by
        simp only [dec, evalOPV1_i, consEnv_succ]; exact (oracleCheckers_correct lvl).2.2.1 φ ρ hlo
      have hbr := oplsBranch_spec dec Q1 (oplsOfFunc (.zero _)) (consEnv w ρ) s
      cases hb : evalBussFormBool ρ φ with
      | false =>
          have h0 : evalOPV1_i dec (consEnv w ρ) = 0 := by simp [hdec, hb]
          rw [(hbr.2 h0).2, evalOPV1_i_oplsOfFunc_proj]
          simp only [witnessAnyK, witnessBoolK, hb, Bool.not_false, Bool.true_or]
      | true =>
          have hne : evalOPV1_i dec (consEnv w ρ) ≠ 0 := by simp [hdec, hb]
          have hwφ : witnessBoolK ρ (evalOPV1_i wφ (consEnv w ρ)) φ = true := by
            simp only [wφ, evalOPV1_i, consEnv_succ]
            exact witnessBoolK_lowerKbWitnessFinder lvl φ ρ hlo ((evalBussFormBool_iff_sat ρ φ).mp hb)
          have hp := oplsPrecomp_spec (Fin.cases (pairOPV1_i wφ (.proj 0)) (fun i => .proj i.succ)) P (consEnv w ρ) s
          have ha : (fun j => evalOPV1_i (Fin.cases (pairOPV1_i wφ (.proj 0)) (fun i => .proj i.succ) j)
              (consEnv w ρ)) = consEnv (pairNat (evalOPV1_i wφ (consEnv w ρ)) w) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_pair, evalOPV1_i]
            | succ _ => rfl
          have hout := hP ρ (pairNat (evalOPV1_i wφ (consEnv w ρ)) w) s
            (by simp [witnessAllK, hwφ, hall]) (by rw [← ha]; exact hp.1.mp ((hbr.1 hne).1.mp hopt))
          rw [(hbr.1 hne).2, hp.2, ha]
          simp only [witnessAnyK, witnessBoolK, Bool.or_eq_true] at hout ⊢
          exact hout.elim (fun hψ => Or.inl (Or.inr hψ)) Or.inr
  | @cut c _ _ A hA _ _ ih1 ih2 =>
      rcases ih1 with ⟨P1, hP1⟩; rcases ih2 with ⟨P2, hP2⟩
      -- `P2` wrapped in `oplsBranch` on `witnessCheck A (fst y1)`: if `A` witnessed run `P2`, else output `snd y1`!
      let chkA : OraclePV1Func_i lvl (c + 2) :=
        .comp (witnessCheckOPV1_i lvl A) (Fin.cases (fstOPV1_i (.proj 0)) (fun i => .proj i.succ.succ))
      let P2Call := oplsPrecomp
        (Fin.cases (pairOPV1_i (fstOPV1_i (.proj 0)) (.proj 1)) (fun i => .proj i.succ.succ)) P2
      let P2Br := oplsBranch chkA P2Call (oplsOfFunc (sndOPV1_i (.proj 0)))
      refine ⟨oplsMap (sndOPV1_i (.proj 0)) (oplsSeqCompose P1 P2Br), fun ρ w s hall hopt => ?_⟩
      have hm := oplsMap_spec (sndOPV1_i (.proj 0)) (oplsSeqCompose P1 P2Br) (consEnv w ρ) s
      obtain ⟨s₁, s₂, ho1, ho2, hproj⟩ := oplsSeqCompose_spec P1 P2Br (consEnv w ρ) s (hm.1.mp hopt)
      set y1 := evalOPV1_i P1.proj (consEnv s₁ (consEnv w ρ))
      have h1 := hP1 ρ w s₁ hall ho1
      simp only [witnessAnyK, Bool.or_eq_true] at h1
      have hchk : evalOPV1_i chkA (consEnv y1 (consEnv w ρ)) = if witnessBoolK ρ (fstNat y1) A then 1 else 0 := by
        have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (fstOPV1_i (.proj 0))
            (fun i => .proj i.succ.succ) j) (consEnv y1 (consEnv w ρ))) = consEnv (fstNat y1) ρ := by
          funext j; cases j using Fin.cases with
          | zero => simp [evalOPV1_i_fst, evalOPV1_i]
          | succ _ => rfl
        rw [evalOPV1_i, ha]; exact (oracleCheckers_correct lvl).2.2.2 A ρ (fstNat y1) hA
      have hbr := oplsBranch_spec chkA P2Call (oplsOfFunc (sndOPV1_i (.proj 0))) (consEnv y1 (consEnv w ρ)) s₂
      rw [hm.2, hproj]; simp only [evalOPV1_i_snd, evalOPV1_i, consEnv_zero, sndNat_pairNat]
      cases hb : witnessBoolK ρ (fstNat y1) A with
      | true =>
          have hne : evalOPV1_i chkA (consEnv y1 (consEnv w ρ)) ≠ 0 := by simp [hchk, hb]
          have hp := oplsPrecomp_spec
            (Fin.cases (pairOPV1_i (fstOPV1_i (.proj 0)) (.proj 1)) (fun i => .proj i.succ.succ))
            P2 (consEnv y1 (consEnv w ρ)) s₂
          have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (pairOPV1_i (fstOPV1_i (.proj 0)) (.proj 1))
              (fun i => .proj i.succ.succ) j) (consEnv y1 (consEnv w ρ))) =
              consEnv (pairNat (fstNat y1) w) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i]
            | succ _ => rfl
          rw [(hbr.1 hne).2, hp.2, ha]
          exact hP2 ρ (pairNat (fstNat y1) w) s₂ (by simp [witnessAllK, hb, hall])
            (by rw [← ha]; exact hp.1.mp ((hbr.1 hne).1.mp ho2))
      | false =>
          have h0 : evalOPV1_i chkA (consEnv y1 (consEnv w ρ)) = 0 := by simp [hchk, hb]
          rw [(hbr.2 h0).2, evalOPV1_i_oplsOfFunc_proj]
          simp only [evalOPV1_i_snd, evalOPV1_i, consEnv_zero]
          exact h1.elim (fun h => by rw [hb] at h; cases h) id
  | @exBL c _ _ t φ _ _ ih =>
      rcases ih with ⟨P, hP⟩
      let yFn : OraclePV1Func_i lvl (c + 1) := fstOPV1_i (fstOPV1_i (.proj 0))
      let w' : OraclePV1Func_i lvl (c + 1) :=
        pairOPV1_i (.zero _) (pairOPV1_i (sndOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (.proj 0)))
      refine ⟨oplsPrecomp (Fin.cases w' (Fin.cases yFn (fun i => .proj i.succ))) P, fun ρ w s hall hopt => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at hall
      have hp := oplsPrecomp_spec (Fin.cases w' (Fin.cases yFn (fun i => .proj i.succ))) P (consEnv w ρ) s
      have ha : (fun j => evalOPV1_i (Fin.cases w' (Fin.cases yFn (fun i => .proj i.succ)) j) (consEnv w ρ)) =
          consEnv (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w))) (consEnv (fstNat (fstNat w)) ρ) := by
        funext j; cases j using Fin.cases with
        | zero => simp [w', evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
        | succ q => cases q using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, yFn, evalOPV1_i_fst, evalOPV1_i, consEnv_zero]; rfl
          | succ _ => rfl
      have hout := hP (consEnv (fstNat (fstNat w)) ρ) (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w))) s (by
        simp only [witnessAllK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
          witnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, hall.1.2, hall.2⟩
        simpa only [evalTermPure, evalTerm, evalTerm_rename, consEnv_zero, consEnv_succ] using hall.1.1)
        (by rw [← ha]; exact hp.1.mp hopt)
      rw [witnessAnyK_map_rename_succ] at hout
      rwa [hp.2, ha]
  | @exBR c _ Δ t φ u _ hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨P1, hP1⟩; rcases ih2 with ⟨P2, hP2⟩
      let uFn : OraclePV1Func_i lvl (c + 2) := .comp (.ofPV1 lvl u.toFunc) (fun i => .proj i.succ.succ)
      let P2S := oplsPrecomp (fun i => .proj i.succ) P2
      let dSel : OraclePV1Func_i lvl (c + 2) :=
        selectAnyOPV1_i Δ (fun i => .proj i.succ.succ)
          (sndOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (sndOPV1_i (.proj 0)))
      let gMap : OraclePV1Func_i lvl (c + 2) :=
        pairOPV1_i (pairOPV1_i uFn (fstOPV1_i (sndOPV1_i (.proj 0)))) dSel
      refine ⟨oplsMap gMap (oplsSeqCompose P1 P2S), fun ρ w s hall hopt => ?_⟩
      have hm := oplsMap_spec gMap (oplsSeqCompose P1 P2S) (consEnv w ρ) s
      obtain ⟨s₁, s₂, ho1, ho2, hproj⟩ := oplsSeqCompose_spec P1 P2S (consEnv w ρ) s (hm.1.mp hopt)
      have hp2 := oplsPrecomp_spec (fun i => .proj i.succ) P2
        (consEnv (evalOPV1_i P1.proj (consEnv s₁ (consEnv w ρ))) (consEnv w ρ)) s₂
      have h1 := hP1 ρ w s₁ hall ho1; have h2 := hP2 ρ w s₂ hall (hp2.1.mp ho2)
      simp only [witnessAnyK, witnessBoolK, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
      rw [hm.2, hproj, hp2.2]
      set y1 := evalOPV1_i P1.proj (consEnv s₁ (consEnv w ρ))
      set y2 := evalOPV1_i P2.proj (consEnv s₂ (consEnv w ρ))
      have hsel : witnessAnyK ρ (sndNat y1) Δ = true ∨ witnessAnyK ρ (sndNat y2) Δ = true →
          witnessAnyK ρ (evalOPV1_i dSel (consEnv (pairNat y1 y2) (consEnv w ρ))) Δ = true := by
        intro hor
        have hch : evalOPV1_i (.comp (witnessAnyCheckOPV1_i lvl Δ)
            (Fin.cases (sndOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))
            (consEnv (pairNat y1 y2) (consEnv w ρ)) = if witnessAnyK ρ (sndNat y1) Δ then 1 else 0 := by
          have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (sndOPV1_i (fstOPV1_i (.proj 0)))
              (fun i => .proj i.succ.succ) j) (consEnv (pairNat y1 y2) (consEnv w ρ))) =
              consEnv (sndNat y1) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_snd, evalOPV1_i_fst, evalOPV1_i]
            | succ _ => rfl
          rw [evalOPV1_i, ha]; exact evalOPV1_i_witnessAnyCheckOPV1_i lvl hΔ ρ (sndNat y1)
        dsimp only [dSel, selectAnyOPV1_i]
        rw [evalOPV1_i_ite, hch]
        simp only [evalOPV1_i_snd, evalOPV1_i_fst, evalOPV1_i, consEnv_zero, fstNat_pairNat, sndNat_pairNat]
        cases hb : witnessAnyK ρ (sndNat y1) Δ with
        | true => simp only [↓reduceIte, Nat.one_ne_zero, hb]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, not_true_eq_false]
            exact hor.elim (fun h => by rw [hb] at h; cases h) id
      simp only [gMap, uFn, evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i,
        evalOPV1_i_ofPV1, consEnv_zero, consEnv_succ, evalPV1Pure_termToFunc,
        fstNat_pairNat, sndNat_pairNat, witnessAnyK, witnessBoolK, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      rcases h1 with hle | hΔ1
      · rcases h2 with hφ | hΔ2
        · left; refine ⟨hle, ?_⟩
          rw [witnessBoolK_subst] at hφ
          have hce : (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rwa [hce] at hφ
        · exact Or.inr (hsel (Or.inr hΔ2))
      · exact Or.inr (hsel (Or.inl hΔ1))
  | @allBL c _ Δ t φ u h2 hp hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨P1, hP1⟩; rcases ih2 with ⟨P2, hP2⟩
      have hp' : IsPiKb lvl φ = true := by simpa only [Nat.add_sub_cancel] using hp
      let uFn : OraclePV1Func_i lvl (c + 1) := .comp (.ofPV1 lvl u.toFunc) (fun i => .proj i.succ)
      let wφ : OraclePV1Func_i lvl (c + 1) := .comp (piKbWitnessFinder lvl φ) (Fin.cases uFn (fun i => .proj i.succ))
      let Q1 := oplsMap (sndOPV1_i (.proj 0))
        (oplsPrecomp (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)) P1)
      let Q2 := oplsPrecomp (Fin.cases (pairOPV1_i wφ (sndOPV1_i (.proj 0))) (fun i => .proj i.succ)) P2
      let chkLe : OraclePV1Func_i lvl (c + 1) :=
        .comp .leB (vec2 uFn (.comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ)))
      refine ⟨oplsBranch chkLe Q2 Q1, fun ρ w s hall hopt => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true] at hall
      have hle_ev : evalOPV1_i chkLe (consEnv w ρ) = if evalTermPure ρ u ≤ evalTermPure ρ t then 1 else 0 := by
        simp only [chkLe, uFn, evalOPV1_i, evalOPV1_i_ofPV1, vec2_zero, vec2_one, consEnv_succ,
          evalPV1Pure_termToFunc]
      have hbr := oplsBranch_spec chkLe Q2 Q1 (consEnv w ρ) s
      by_cases hle : evalTermPure ρ u ≤ evalTermPure ρ t
      · have hne : evalOPV1_i chkLe (consEnv w ρ) ≠ 0 := by simp [hle_ev, hle]
        have hsat_u : Sat (consEnv (evalTermPure ρ u) ρ) φ :=
          ((evalBussFormBool_iff_sat ρ (.allB t φ)).mp hall.1) (evalTermPure ρ u) hle
        have hwφ_ok : witnessBoolK ρ (evalOPV1_i wφ (consEnv w ρ)) (φ.subst (substOne u)) = true := by
          rw [witnessBoolK_subst]
          have hce : (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hce]
          have ha : (fun j => evalOPV1_i (Fin.cases uFn (fun i => .proj i.succ) j) (consEnv w ρ)) =
              consEnv (evalTermPure ρ u) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [uFn, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_termToFunc]
            | succ _ => rfl
          simp only [wφ, evalOPV1_i, ha]
          exact witnessBoolK_piKbWitnessFinder lvl φ (consEnv (evalTermPure ρ u) ρ) hp' hsat_u
        have hp := oplsPrecomp_spec (Fin.cases (pairOPV1_i wφ (sndOPV1_i (.proj 0))) (fun i => .proj i.succ))
          P2 (consEnv w ρ) s
        have ha : (fun j => evalOPV1_i (Fin.cases (pairOPV1_i wφ (sndOPV1_i (.proj 0))) (fun i => .proj i.succ) j)
            (consEnv w ρ)) = consEnv (pairNat (evalOPV1_i wφ (consEnv w ρ)) (sndNat w)) ρ := by
          funext j; cases j using Fin.cases with
          | zero => simp [evalOPV1_i_pair, evalOPV1_i_snd, evalOPV1_i]
          | succ _ => rfl
        rw [(hbr.1 hne).2, hp.2, ha]
        exact hP2 ρ _ s (by simp [witnessAllK, hwφ_ok, hall.2]) (by rw [← ha]; exact hp.1.mp ((hbr.1 hne).1.mp hopt))
      · have h0 : evalOPV1_i chkLe (consEnv w ρ) = 0 := by simp [hle_ev, hle]
        have hm := oplsMap_spec (sndOPV1_i (.proj 0))
          (oplsPrecomp (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)) P1) (consEnv w ρ) s
        have hp := oplsPrecomp_spec (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)) P1 (consEnv w ρ) s
        have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ) j)
            (consEnv w ρ)) = consEnv (sndNat w) ρ := by
          funext j; cases j using Fin.cases <;> simp [evalOPV1_i_snd, evalOPV1_i]
        have hout := hP1 ρ (sndNat w) s hall.2 (by rw [← ha]; exact hp.1.mp (hm.1.mp ((hbr.2 h0).1.mp hopt)))
        simp only [witnessAnyK, witnessBoolK, Bool.or_eq_true, decide_eq_true_eq] at hout
        rw [(hbr.2 h0).2, hm.2, hp.2, ha]; simp only [evalOPV1_i_snd, evalOPV1_i, consEnv_zero]
        exact hout.elim (fun h => False.elim (hle h)) id
  | @allBR c _ Δ t φ h2 hp hΔ _ ih =>
      rcases ih with ⟨P, hP⟩
      cases lvl with
      | zero => omega
      | succ j =>
          have hp' : IsPiKb (j + 1) φ = true := by simpa only [Nat.add_sub_cancel] using hp
          have hallP : IsPiKb (j + 1) (.allB t φ) = true := by rw [isPiKb_allB_succ_eq]; exact hp'
          let dec : OraclePV1Func_i (j + 1) (c + 1) :=
            .comp (piKbDecider (j + 1) (.allB t φ)) (fun i => .proj i.succ)
          let cexForm : BussForm c := .exB t (dualNegK φ)
          have hcex_sig : IsSigmaKb (j + 1) cexForm = true := by
            rw [isSigmaKb_exB_succ_eq]; exact isSigmaKb_dualNegK j φ hp'
          let yvFn : OraclePV1Func_i (j + 1) (c + 1) :=
            .comp (binSearchMax_i (.ofPV1 (j + 1) (polyBoundFunc c (witBoundPoly2 cexForm)))
              (witnessCheckOPV1_i j cexForm)) (fun i => .proj i.succ)
          let yFn : OraclePV1Func_i (j + 1) (c + 1) := fstOPV1_i yvFn
          let Q2 := oplsMap (pairOPV1_i (.zero _) (sndOPV1_i (.proj 0)))
            (oplsPrecomp (Fin.cases (pairOPV1_i (.zero _) (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ))) P)
          refine ⟨oplsBranch dec (oplsOfFunc (.zero _)) Q2, fun ρ w s hall hopt => ?_⟩
          have hdec : evalOPV1_i dec (consEnv w ρ) = if evalBussFormBool ρ (.allB t φ) then 1 else 0 := by
            simp only [dec, evalOPV1_i, consEnv_succ]; exact (oracleCheckers_correct (j + 1)).2.1 (.allB t φ) ρ hallP
          have hbr := oplsBranch_spec dec (oplsOfFunc (.zero _)) Q2 (consEnv w ρ) s
          cases hb : evalBussFormBool ρ (.allB t φ) with
          | true =>
              have hne : evalOPV1_i dec (consEnv w ρ) ≠ 0 := by simp [hdec, hb]
              rw [(hbr.1 hne).2, evalOPV1_i_oplsOfFunc_proj]
              simp only [witnessAnyK, witnessBoolK, hb, Bool.true_or]
          | false =>
              have h0 : evalOPV1_i dec (consEnv w ρ) = 0 := by simp [hdec, hb]
              have hnotAll : ¬ Sat ρ (.allB t φ) := (evalBussFormBool_eq_false_iff_not_sat ρ (.allB t φ)).mp hb
              have hcex_sat : Sat ρ cexForm := by
                by_contra hno
                apply hnotAll; intro y hy
                by_contra hnf
                exact hno ⟨y, hy, (sat_dualNegK_iff (consEnv y ρ) φ).mpr hnf⟩
              obtain ⟨w0, hw0_lt, hw0_ok⟩ := sat_implies_bounded_witnessBoolK cexForm ρ hcex_sat
              have hex : ∃ v ≤ evalOPV1_i (.ofPV1 (j + 1) (polyBoundFunc c (witBoundPoly2 cexForm))) ρ,
                  evalOPV1_i (witnessCheckOPV1_i j cexForm) (consEnv v ρ) ≠ 0 := by
                refine ⟨w0, Nat.le_trans (Nat.le_of_lt hw0_lt) ?_, ?_⟩
                · simp only [evalOPV1_i_ofPV1]
                  exact two_pow_le_evalPV1_polyBoundFunc defaultOracleFamily c _ ρ
                · rw [(oracleCheckers_correct j).2.2.2 cexForm ρ w0 hcex_sig, hw0_ok]; exact Nat.one_ne_zero
              have hmax := (evalOPV1_i_binSearchMax_i _ _ ρ hex).2.1
              rw [(oracleCheckers_correct j).2.2.2 cexForm ρ _ hcex_sig] at hmax
              have hyv_ok : witnessBoolK ρ (evalOPV1_i yvFn (consEnv w ρ)) cexForm = true := by
                have hyev : evalOPV1_i yvFn (consEnv w ρ) =
                    evalOPV1_i (binSearchMax_i (.ofPV1 (j + 1) (polyBoundFunc c (witBoundPoly2 cexForm)))
                      (witnessCheckOPV1_i j cexForm)) ρ := by simp only [yvFn, evalOPV1_i, consEnv_succ]
                rw [hyev]
                cases hbw : witnessBoolK ρ _ cexForm with
                | true => rfl
                | false => rw [hbw] at hmax; exact False.elim (hmax rfl)
              simp only [cexForm, witnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at hyv_ok
              set y0 := fstNat (evalOPV1_i yvFn (consEnv w ρ))
              have hny0 : ¬ Sat (consEnv y0 ρ) φ :=
                (sat_dualNegK_iff (consEnv y0 ρ) φ).mp (witnessBoolK_implies_sat _ _ _ hyv_ok.2)
              have hm := oplsMap_spec (pairOPV1_i (.zero (c + 2)) (sndOPV1_i (.proj 0)))
                (oplsPrecomp (Fin.cases (pairOPV1_i (.zero (c + 1)) (.proj 0))
                  (Fin.cases yFn (fun i => .proj i.succ))) P) (consEnv w ρ) s
              have hp := oplsPrecomp_spec
                (Fin.cases (pairOPV1_i (.zero (c + 1)) (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ)))
                P (consEnv w ρ) s
              have ha : (fun q => evalOPV1_i (lvl := j + 1)
                  (Fin.cases (pairOPV1_i (.zero (c + 1)) (.proj 0)) (Fin.cases yFn (fun i => .proj i.succ)) q)
                  (consEnv w ρ)) = consEnv (pairNat 0 w) (consEnv y0 ρ) := by
                funext q; cases q using Fin.cases with
                | zero => simp [evalOPV1_i_pair, evalOPV1_i]
                | succ r => cases r using Fin.cases with
                  | zero => simp only [Fin.cases_succ, Fin.cases_zero, yFn, evalOPV1_i_fst, y0]; rfl
                  | succ _ => rfl
              have hout := hP (consEnv y0 ρ) (pairNat 0 w) s (by
                simp only [witnessAllK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
                  witnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨?_, hall⟩
                simpa only [evalTermPure, evalTerm, evalTerm_rename, consEnv_zero, consEnv_succ] using hyv_ok.1)
                (by rw [← ha]; exact hp.1.mp (hm.1.mp ((hbr.2 h0).1.mp hopt)))
              simp only [witnessAnyK, witnessAnyK_map_rename_succ, Bool.or_eq_true] at hout
              rw [(hbr.2 h0).2, hm.2, hp.2, ha]
              simp only [evalOPV1_i_pair, evalOPV1_i_snd, evalOPV1_i, consEnv_zero, witnessAnyK,
                sndNat_pairNat, Bool.or_eq_true]
              exact Or.inr (hout.elim (fun hφ => False.elim (hny0 (witnessBoolK_implies_sat _ _ φ hφ))) id)
  | @exSharpL c _ _ t φ _ ih =>
      rcases ih with ⟨P, hP⟩
      let yFn : OraclePV1Func_i lvl (c + 1) := fstOPV1_i (fstOPV1_i (.proj 0))
      let w' : OraclePV1Func_i lvl (c + 1) :=
        pairOPV1_i (.zero _) (pairOPV1_i (sndOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (.proj 0)))
      refine ⟨oplsPrecomp (Fin.cases w' (Fin.cases yFn (fun i => .proj i.succ))) P, fun ρ w s hall hopt => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at hall
      have hp := oplsPrecomp_spec (Fin.cases w' (Fin.cases yFn (fun i => .proj i.succ))) P (consEnv w ρ) s
      have ha : (fun j => evalOPV1_i (Fin.cases w' (Fin.cases yFn (fun i => .proj i.succ)) j) (consEnv w ρ)) =
          consEnv (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w))) (consEnv (fstNat (fstNat w)) ρ) := by
        funext j; cases j using Fin.cases with
        | zero => simp [w', evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
        | succ q => cases q using Fin.cases with
          | zero => simp only [Fin.cases_succ, Fin.cases_zero, yFn, evalOPV1_i_fst, evalOPV1_i, consEnv_zero]; rfl
          | succ _ => rfl
      have hout := hP (consEnv (fstNat (fstNat w)) ρ) (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w))) s (by
        simp only [witnessAllK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
          witnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, hall.1.2, hall.2⟩
        change fstNat (fstNat w) ≤ evalTermPure (consEnv (fstNat (fstNat w)) ρ) (bitLenTerm (t.rename Fin.succ))
        rw [evalTermPure_bitLenTerm]
        simpa only [evalTermPure, evalTerm_rename, consEnv_succ] using hall.1.1)
        (by rw [← ha]; exact hp.1.mp hopt)
      rw [witnessAnyK_map_rename_succ] at hout
      rwa [hp.2, ha]
  | @exSharpR c _ Δ t φ u hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨P1, hP1⟩; rcases ih2 with ⟨P2, hP2⟩
      let uFn : OraclePV1Func_i lvl (c + 2) := .comp (.ofPV1 lvl u.toFunc) (fun i => .proj i.succ.succ)
      let P2S := oplsPrecomp (fun i => .proj i.succ) P2
      let dSel : OraclePV1Func_i lvl (c + 2) :=
        selectAnyOPV1_i Δ (fun i => .proj i.succ.succ)
          (sndOPV1_i (fstOPV1_i (.proj 0))) (sndOPV1_i (sndOPV1_i (.proj 0)))
      let gMap : OraclePV1Func_i lvl (c + 2) :=
        pairOPV1_i (pairOPV1_i uFn (fstOPV1_i (sndOPV1_i (.proj 0)))) dSel
      refine ⟨oplsMap gMap (oplsSeqCompose P1 P2S), fun ρ w s hall hopt => ?_⟩
      have hm := oplsMap_spec gMap (oplsSeqCompose P1 P2S) (consEnv w ρ) s
      obtain ⟨s₁, s₂, ho1, ho2, hproj⟩ := oplsSeqCompose_spec P1 P2S (consEnv w ρ) s (hm.1.mp hopt)
      have hp2 := oplsPrecomp_spec (fun i => .proj i.succ) P2
        (consEnv (evalOPV1_i P1.proj (consEnv s₁ (consEnv w ρ))) (consEnv w ρ)) s₂
      have h1 := hP1 ρ w s₁ hall ho1; have h2 := hP2 ρ w s₂ hall (hp2.1.mp ho2)
      simp only [witnessAnyK, witnessBoolK, Bool.or_eq_true, decide_eq_true_eq,
        evalTermPure_bitLenTerm] at h1 h2
      rw [hm.2, hproj, hp2.2]
      set y1 := evalOPV1_i P1.proj (consEnv s₁ (consEnv w ρ))
      set y2 := evalOPV1_i P2.proj (consEnv s₂ (consEnv w ρ))
      have hsel : witnessAnyK ρ (sndNat y1) Δ = true ∨ witnessAnyK ρ (sndNat y2) Δ = true →
          witnessAnyK ρ (evalOPV1_i dSel (consEnv (pairNat y1 y2) (consEnv w ρ))) Δ = true := by
        intro hor
        have hch : evalOPV1_i (.comp (witnessAnyCheckOPV1_i lvl Δ)
            (Fin.cases (sndOPV1_i (fstOPV1_i (.proj 0))) (fun i => .proj i.succ.succ)))
            (consEnv (pairNat y1 y2) (consEnv w ρ)) = if witnessAnyK ρ (sndNat y1) Δ then 1 else 0 := by
          have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (sndOPV1_i (fstOPV1_i (.proj 0)))
              (fun i => .proj i.succ.succ) j) (consEnv (pairNat y1 y2) (consEnv w ρ))) =
              consEnv (sndNat y1) ρ := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_snd, evalOPV1_i_fst, evalOPV1_i]
            | succ _ => rfl
          rw [evalOPV1_i, ha]; exact evalOPV1_i_witnessAnyCheckOPV1_i lvl hΔ ρ (sndNat y1)
        dsimp only [dSel, selectAnyOPV1_i]
        rw [evalOPV1_i_ite, hch]
        simp only [evalOPV1_i_snd, evalOPV1_i_fst, evalOPV1_i, consEnv_zero, fstNat_pairNat, sndNat_pairNat]
        cases hb : witnessAnyK ρ (sndNat y1) Δ with
        | true => simp only [↓reduceIte, Nat.one_ne_zero, hb]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, not_true_eq_false]
            exact hor.elim (fun h => by rw [hb] at h; cases h) id
      simp only [gMap, uFn, evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i,
        evalOPV1_i_ofPV1, consEnv_zero, consEnv_succ, evalPV1Pure_termToFunc,
        fstNat_pairNat, sndNat_pairNat, witnessAnyK, witnessBoolK, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq]
      rcases h1 with hle | hΔ1
      · rcases h2 with hφ | hΔ2
        · left; refine ⟨hle, ?_⟩
          rw [witnessBoolK_subst] at hφ
          have hce : (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rwa [hce] at hφ
        · exact Or.inr (hsel (Or.inr hΔ2))
      · exact Or.inr (hsel (Or.inl hΔ1))
  | @allSharpL c _ Δ t φ u hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨P1, hP1⟩; rcases ih2 with ⟨P2, hP2⟩
      let uFn : OraclePV1Func_i lvl (c + 1) := .comp (.ofPV1 lvl u.toFunc) (fun i => .proj i.succ)
      let tLen : OraclePV1Func_i lvl (c + 1) :=
        .comp (.ofPV1 lvl bitLenFunc) (fun _ => .comp (.ofPV1 lvl t.toFunc) (fun i => .proj i.succ))
      let chkLe : OraclePV1Func_i lvl (c + 1) := .comp .leB (vec2 uFn tLen)
      let wEntry : OraclePV1Func_i lvl (c + 1) :=
        .comp (.ofPV1 lvl seqGetPV1Func) (vec2 (fstOPV1_i (.proj 0)) uFn)
      let Q1 := oplsMap (sndOPV1_i (.proj 0))
        (oplsPrecomp (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)) P1)
      let Q2 := oplsPrecomp (Fin.cases (pairOPV1_i wEntry (sndOPV1_i (.proj 0))) (fun i => .proj i.succ)) P2
      refine ⟨oplsBranch chkLe Q2 Q1, fun ρ w s hall hopt => ?_⟩
      simp only [witnessAllK, witnessBoolK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hall
      have hle_ev : evalOPV1_i chkLe (consEnv w ρ) =
          if evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) then 1 else 0 := by
        simp only [chkLe, uFn, tLen, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_bitLenFunc,
          vec2_zero, vec2_one, consEnv_succ, evalPV1Pure_termToFunc]
      have hbr := oplsBranch_spec chkLe Q2 Q1 (consEnv w ρ) s
      by_cases hle : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t)
      · have hne : evalOPV1_i chkLe (consEnv w ρ) ≠ 0 := by simp [hle_ev, hle]
        have hw_ok : witnessBoolK ρ (seqGetNat (fstNat w) (evalTermPure ρ u)) (φ.subst (substOne u)) = true := by
          rw [witnessBoolK_subst]
          have hce : (fun i => evalTermPure ρ (substOne u i)) = consEnv (evalTermPure ρ u) ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hce]; exact hall.1 (evalTermPure ρ u) (by omega)
        have hp := oplsPrecomp_spec (Fin.cases (pairOPV1_i wEntry (sndOPV1_i (.proj 0))) (fun i => .proj i.succ))
          P2 (consEnv w ρ) s
        have ha : (fun j => evalOPV1_i (Fin.cases (pairOPV1_i wEntry (sndOPV1_i (.proj 0))) (fun i => .proj i.succ) j)
            (consEnv w ρ)) = consEnv (pairNat (seqGetNat (fstNat w) (evalTermPure ρ u)) (sndNat w)) ρ := by
          funext j; cases j using Fin.cases with
          | zero =>
              simp only [Fin.cases_zero, evalOPV1_i_pair, evalOPV1_i_snd, wEntry, uFn, evalOPV1_i,
                evalOPV1_i_ofPV1, evalPV1Pure_seqGetPV1Func, evalOPV1_i_fst, vec2_zero, vec2_one,
                consEnv_zero, consEnv_succ, evalPV1Pure_termToFunc]
          | succ _ => rfl
        rw [(hbr.1 hne).2, hp.2, ha]
        exact hP2 ρ _ s (by simp [witnessAllK, hw_ok, hall.2]) (by rw [← ha]; exact hp.1.mp ((hbr.1 hne).1.mp hopt))
      · have h0 : evalOPV1_i chkLe (consEnv w ρ) = 0 := by simp [hle_ev, hle]
        have hm := oplsMap_spec (sndOPV1_i (.proj 0))
          (oplsPrecomp (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)) P1) (consEnv w ρ) s
        have hp := oplsPrecomp_spec (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ)) P1 (consEnv w ρ) s
        have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (sndOPV1_i (.proj 0)) (fun i => .proj i.succ) j)
            (consEnv w ρ)) = consEnv (sndNat w) ρ := by
          funext j; cases j using Fin.cases <;> simp [evalOPV1_i_snd, evalOPV1_i]
        have hout := hP1 ρ (sndNat w) s hall.2 (by rw [← ha]; exact hp.1.mp (hm.1.mp ((hbr.2 h0).1.mp hopt)))
        simp only [witnessAnyK, witnessBoolK, Bool.or_eq_true, decide_eq_true_eq,
          evalTermPure_bitLenTerm] at hout
        rw [(hbr.2 h0).2, hm.2, hp.2, ha]; simp only [evalOPV1_i_snd, evalOPV1_i, consEnv_zero]
        exact hout.elim (fun h => False.elim (hle h)) id
  | @allSharpR c _ Δ t φ hφ hΔ _ ih =>
      -- Reduce `allSharpR` directly to `oplsIndCompose` on `ψ(k) := ∀ y ≤ |k|, φ(y, ρ)`!
      rcases ih with ⟨P, hP⟩
      let ψ : BussForm (c + 1) := .allSharp (.var 0) (φ.rename shift1Ren)
      have hψ_sig : IsSigmaKb (lvl + 1) ψ = true := by
        dsimp only [ψ]; rw [isSigmaKb_allSharp_eq, isSigmaKb_rename]; exact hφ
      have hψ_sub : ∀ (u : PV1Term false c), ψ.subst (substOne u) = .allSharp u φ := by
        intro u; simp only [ψ, BussForm.subst, PV1Term.subst, substOne, Fin.cases_zero, bussForm_subst_liftSubst_shift1]
      have hψ_wit : ∀ (ρ : Fin c → Nat) (k w : Nat),
          witnessBoolK (consEnv k ρ) w ψ = true ↔
          ∀ y ≤ bitLen k, witnessBoolK (consEnv y ρ) (seqGetNat w y) φ = true := by
        intro ρ k w
        simp only [ψ, witnessBoolK, evalTermPure, evalTerm, consEnv_zero, List.all_eq_true,
          List.mem_range, witnessBoolK_rename]
        constructor
        · intro h y hy
          have h' := h y (by omega)
          have hfn : (fun i => consEnv y (consEnv k ρ) (shift1Ren i)) = consEnv y ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rwa [hfn] at h'
        · intro h y hy
          have hfn : (fun i => consEnv y (consEnv k ρ) (shift1Ren i)) = consEnv y ρ := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hfn]; exact h y (by omega)
      -- Base (`k = 0`): run `P` at `y = 0`, pack single-entry sequence!
      let envP0 := (lenPoly (zeroTerm (b := false) (ctx := c)).toFunc).max PolyBound.id
      let inner0 := (witBoundPoly2 φ).comp envP0
      let wm0 : OraclePV1Func_i lvl (c + 2) :=
        .comp (.ofPV1 lvl (polyBoundFunc c inner0)) (fun i => .proj i.succ.succ)
      let v0Trim : OraclePV1Func_i lvl (c + 2) :=
        .comp (.ofPV1 lvl (trimWitnessFunc2 φ))
          (Fin.cases (fstOPV1_i (.proj 0)) (Fin.cases (.zero (c + 2)) (fun i => .proj i.succ.succ)))
      let PBase := oplsMap
        (pairOPV1_i (pairOPV1_i (pairOPV1_i wm0 (.zero (c + 2))) v0Trim) (sndOPV1_i (.proj 0)))
        (oplsPrecomp (Fin.cases (pairOPV1_i (.zero (c + 1)) (.proj 0))
          (Fin.cases (.zero (c + 1)) (fun i => .proj i.succ))) P)
      -- Step (`k → k + 1`): run `P` at `y = bitLen (k + 1)`, rebuild sequence up to `k + 1` via `buildSeqOPV1_i`!
      let kPlus1 : OraclePV1Func_i lvl (c + 3) :=
        .comp (.ofPV1 lvl succFunc) (fun _ => .proj 2)
      let yNext : OraclePV1Func_i lvl (c + 3) :=
        .comp (.ofPV1 lvl bitLenFunc) (fun _ => kPlus1)
      let innerS := (witBoundPoly2 φ).comp ((PolyBound.id.add (PolyBound.const 1)).max PolyBound.id)
      let wmS : OraclePV1Func_i lvl (c + 3) :=
        .comp (.ofPV1 lvl (polyBoundFunc (c + 1) innerS))
          (Fin.cases kPlus1 (fun i => .proj i.succ.succ.succ))
      let entryS : OraclePV1Func_i lvl (c + 4) :=
        let isLast := .comp .eqB (vec2 (.proj 0) (.comp yNext (fun i => .proj i.succ)))
        let rawVal := iteOPV1_i isLast (fstOPV1_i (.proj 1))
          (.comp (.ofPV1 lvl seqGetPV1Func) (vec2 (fstOPV1_i (.proj 2)) (.proj 0)))
        .comp (.ofPV1 lvl (trimWitnessFunc2 φ))
          (Fin.cases rawVal (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ.succ)))
      let seqS := buildSeqOPV1_i kPlus1 wmS entryS
      let yNext2 : OraclePV1Func_i lvl (c + 2) :=
        .comp (.ofPV1 lvl bitLenFunc) (fun _ => .comp (.ofPV1 lvl succFunc) (fun _ => .proj 1))
      let PStep := oplsMap (pairOPV1_i seqS (sndOPV1_i (.proj 0)))
        (oplsPrecomp (Fin.cases (pairOPV1_i (.zero (c + 2)) (sndOPV1_i (.proj 0)))
          (Fin.cases yNext2 (fun i => .proj i.succ.succ))) P)
      refine ⟨oplsIndCompose ψ Δ t PBase PStep, fun ρ w s hall hopt => ?_⟩
      have hfin := oplsIndCompose_spec ψ Δ t hψ_sig hΔ PBase PStep ρ w (fun s0 ho0 => ?_)
        (fun k wH sk hkle hwH hos => ?_) s hopt
      · rw [hψ_sub t] at hfin; exact hfin
      · -- Base verification:
        have hm := oplsMap_spec
          (pairOPV1_i (pairOPV1_i (pairOPV1_i wm0 (.zero (c + 2))) v0Trim) (sndOPV1_i (.proj 0)))
          (oplsPrecomp (Fin.cases (pairOPV1_i (.zero (c + 1)) (.proj 0))
            (Fin.cases (.zero (c + 1)) (fun i => .proj i.succ))) P) (consEnv w ρ) s0
        have hp := oplsPrecomp_spec
          (Fin.cases (pairOPV1_i (.zero (c + 1)) (.proj 0)) (Fin.cases (.zero (c + 1)) (fun i => .proj i.succ)))
          P (consEnv w ρ) s0
        have ha : (fun j => evalOPV1_i (lvl := lvl)
            (Fin.cases (pairOPV1_i (.zero (c + 1)) (.proj 0)) (Fin.cases (.zero (c + 1)) (fun i => .proj i.succ)) j)
            (consEnv w ρ)) = consEnv (pairNat 0 w) (consEnv 0 ρ) := by
          funext j; cases j using Fin.cases with
          | zero => simp [evalOPV1_i_pair, evalOPV1_i]
          | succ q => cases q using Fin.cases <;> rfl
        have hout := hP (consEnv 0 ρ) (pairNat 0 w) s0 (by
          simp only [witnessAllK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
            witnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨Nat.zero_le _, hall⟩) (by rw [← ha]; exact hp.1.mp (hm.1.mp ho0))
        simp only [witnessAnyK, witnessAnyK_map_rename_succ, Bool.or_eq_true] at hout
        rw [hm.2, hp.2, ha]
        set y0 := evalOPV1_i P.proj (consEnv s0 (consEnv (pairNat 0 w) (consEnv 0 ρ)))
        simp only [evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i, consEnv_zero,
          witnessAnyK, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true]
        rcases hout with hφ0 | hΔ0
        · left; rw [hψ_sub zeroTerm]
          simp only [witnessBoolK, evalTermPure_zeroTerm_pub, bitLen_zero, List.all_eq_true, List.mem_range]
          intro y hy
          have hy0 : y = 0 := by omega
          subst hy0
          have hv0_eq : evalOPV1_i v0Trim (consEnv y0 (consEnv w ρ)) =
              evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat y0) (consEnv 0 ρ)) := by
            simp only [v0Trim, evalOPV1_i, evalOPV1_i_ofPV1]
            congr 1; funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_fst, evalOPV1_i]
            | succ q => cases q using Fin.cases <;> rfl
          have hwm0_eq : evalOPV1_i wm0 (consEnv y0 (consEnv w ρ)) = evalPV1Pure (polyBoundFunc c inner0) ρ := by
            simp only [wm0, evalOPV1_i, evalOPV1_i_ofPV1, consEnv_succ]
          rw [hv0_eq, hwm0_eq]
          have hfit0 : bitLen (evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat y0) (consEnv 0 ρ))) ≤
              bitLen (evalPV1Pure (polyBoundFunc c inner0) ρ) := by
            apply bitLen_mono; apply le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily
            have hmb : maxBitLen (consEnv 0 ρ) ≤ envP0.eval (maxBitLen ρ) := by
              rw [maxBitLen_consEnv, bitLen_zero]
              exact Nat.max_le.mpr ⟨Nat.zero_le _,
                Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _) (PolyBound.le_eval_max_right _ _ _)⟩
            exact Nat.le_trans (trimWitnessFunc2_spec_K φ (consEnv 0 ρ) (fstNat y0)).1
              (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
          have hget : seqGetNat (pairNat (pairNat (evalPV1Pure (polyBoundFunc c inner0) ρ) 0)
              (evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat y0) (consEnv 0 ρ)))) 0 =
              evalPV1Pure (trimWitnessFunc2 φ) (consEnv (fstNat y0) (consEnv 0 ρ)) := by
            simp only [seqGetNat, fstNat_pairNat, sndNat_pairNat, bitLen_zero, Nat.sub_self,
              Nat.zero_mul, Nat.pow_zero, Nat.div_one]
            exact Nat.mod_eq_of_lt (bitLen_le_iff_lt_two_pow.mp hfit0)
          rw [hget]; exact (trimWitnessFunc2_spec_K φ (consEnv 0 ρ) (fstNat y0)).2 hφ0
        · exact Or.inr hΔ0
      · -- Step verification (`k → k + 1`):
        have hm := oplsMap_spec (pairOPV1_i seqS (sndOPV1_i (.proj 0)))
          (oplsPrecomp (Fin.cases (pairOPV1_i (.zero (c + 2)) (sndOPV1_i (.proj 0)))
            (Fin.cases yNext2 (fun i => .proj i.succ.succ))) P)
          (consEnv (pairNat wH w) (consEnv k ρ)) sk
        have hp := oplsPrecomp_spec
          (Fin.cases (pairOPV1_i (.zero (c + 2)) (sndOPV1_i (.proj 0)))
            (Fin.cases yNext2 (fun i => .proj i.succ.succ)))
          P (consEnv (pairNat wH w) (consEnv k ρ)) sk
        have ha : (fun j => evalOPV1_i (lvl := lvl)
            (Fin.cases (pairOPV1_i (.zero (c + 2)) (sndOPV1_i (.proj 0)))
              (Fin.cases yNext2 (fun i => .proj i.succ.succ)) j) (consEnv (pairNat wH w) (consEnv k ρ))) =
            consEnv (pairNat 0 w) (consEnv (bitLen (k + 1)) ρ) := by
          funext j; cases j using Fin.cases with
          | zero => simp [evalOPV1_i_pair, evalOPV1_i_snd, evalOPV1_i]
          | succ q => cases q using Fin.cases with
            | zero => simp only [Fin.cases_succ, Fin.cases_zero, yNext2, evalOPV1_i, evalOPV1_i_ofPV1,
                evalPV1Pure_bitLenFunc, evalPV1Pure_succFunc, consEnv_one']; rfl
            | succ _ => rfl
        have hout := hP (consEnv (bitLen (k + 1)) ρ) (pairNat 0 w) sk (by
          simp only [witnessAllK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
            witnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨?_, hall⟩
          change bitLen (k + 1) ≤ evalTermPure (consEnv (bitLen (k + 1)) ρ) (bitLenTerm (t.rename Fin.succ))
          rw [evalTermPure_bitLenTerm]
          have htr : evalTermPure (consEnv (bitLen (k + 1)) ρ) (t.rename Fin.succ) = evalTermPure ρ t := by
            simp only [evalTermPure, evalTerm_rename, consEnv_succ]
          rw [htr]; exact bitLen_mono hkle) (by rw [← ha]; exact hp.1.mp (hm.1.mp hos))
        simp only [witnessAnyK, witnessAnyK_map_rename_succ, Bool.or_eq_true] at hout
        rw [hm.2, hp.2, ha]
        set yOut := evalOPV1_i P.proj (consEnv sk (consEnv (pairNat 0 w) (consEnv (bitLen (k + 1)) ρ)))
        set envSt := consEnv yOut (consEnv (pairNat wH w) (consEnv k ρ))
        simp only [evalOPV1_i_pair, evalOPV1_i_snd, evalOPV1_i, consEnv_zero, witnessAnyK,
          witnessAnyK_map_rename_succ, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true]
        rcases hout with hφS | hΔS
        · left
          rw [witnessBoolK_subst]
          have hce : (fun i => evalTermPure (consEnv k ρ) (substZeroInPlace (succTerm (.var 0)) i)) =
              consEnv (k + 1) ρ := by
            funext i; cases i using Fin.cases with
            | zero => simp only [substZeroInPlace, Fin.cases_zero, evalTermPure_succTerm]; rfl
            | succ _ => rfl
          rw [hce, hψ_wit]
          have hk1_ev : evalOPV1_i kPlus1 envSt = k + 1 := by
            simp only [kPlus1, envSt, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_succFunc, consEnv_two']
          have hwmS_ev : evalOPV1_i wmS envSt = evalPV1Pure (polyBoundFunc (c + 1) innerS) (consEnv (k + 1) ρ) := by
            simp only [wmS, evalOPV1_i, evalOPV1_i_ofPV1]
            congr 1; funext j; cases j using Fin.cases with
            | zero => exact hk1_ev
            | succ _ => rfl
          have hent_ev : ∀ y : Nat, evalOPV1_i entryS (consEnv y envSt) =
              evalPV1Pure (trimWitnessFunc2 φ)
                (consEnv (if y = bitLen (k + 1) then fstNat yOut else seqGetNat wH y) (consEnv y ρ)) := by
            intro y
            simp only [entryS, evalOPV1_i, evalOPV1_i_ofPV1]
            congr 1; funext j; cases j using Fin.cases with
            | zero =>
                have hyn : evalOPV1_i (.comp yNext (fun i => .proj i.succ)) (consEnv y envSt) = bitLen (k + 1) := by
                  simp only [yNext, kPlus1, envSt, evalOPV1_i, evalOPV1_i_ofPV1, evalPV1Pure_bitLenFunc,
                    evalPV1Pure_succFunc, consEnv_succ, consEnv_two']
                simp only [Fin.cases_zero, evalOPV1_i_ite, evalOPV1_i, evalOPV1_i_ofPV1,
                  evalPV1Pure_seqGetPV1Func, evalOPV1_i_fst, vec2_zero, vec2_one, consEnv_zero,
                  consEnv_one', consEnv_two', hyn, envSt, fstNat_pairNat]
                by_cases hy : y = bitLen (k + 1) <;> simp [hy]
            | succ q => cases q using Fin.cases <;> rfl
          have hfitS : ∀ y ≤ bitLen (evalOPV1_i kPlus1 envSt),
              bitLen (evalOPV1_i entryS (consEnv y envSt)) ≤ bitLen (evalOPV1_i wmS envSt) := by
            intro y hy
            rw [hk1_ev] at hy
            rw [hent_ev y, hwmS_ev]
            apply bitLen_mono; apply le_evalPV1_polyBoundFunc_of_bitLen defaultOracleFamily
            have hmb : maxBitLen (consEnv y ρ) ≤
                ((PolyBound.id.add (PolyBound.const 1)).max PolyBound.id).eval (maxBitLen (consEnv (k + 1) ρ)) := by
              rw [maxBitLen_consEnv, maxBitLen_consEnv]
              have hyb : bitLen y ≤ (PolyBound.id.add (PolyBound.const 1)).eval
                  (max (bitLen (k + 1)) (maxBitLen ρ)) := by
                have hadd := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) (max (bitLen (k + 1)) (maxBitLen ρ))
                simp only [PolyBound.eval_id, PolyBound.eval_const] at hadd
                have hys := bitLen_le_self y; omega
              exact Nat.max_le.mpr ⟨Nat.le_trans hyb (PolyBound.le_eval_max_left _ _ _),
                Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
                  (PolyBound.le_eval_max_right _ _ _)⟩
            exact Nat.le_trans (trimWitnessFunc2_spec_K φ (consEnv y ρ) _).1
              (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _))
          have hbs := evalOPV1_i_buildSeqOPV1_i kPlus1 wmS entryS envSt hfitS
          intro y hy
          have hy' : y ≤ bitLen (evalOPV1_i kPlus1 envSt) := by rw [hk1_ev]; exact hy
          rw [hbs y hy', hent_ev y]
          by_cases hlast : y = bitLen (k + 1)
          · subst hlast; simp only [↓reduceIte]
            exact (trimWitnessFunc2_spec_K φ (consEnv (bitLen (k + 1)) ρ) (fstNat yOut)).2 hφS
          · simp only [hlast, ↓reduceIte]
            have hbk : bitLen (k + 1) ≤ bitLen k + 1 := by
              have hp : k + 1 ≤ 2 * k + 1 := by omega
              have h1 := bitLen_mono hp
              have h2 : bitLen (2 * k + 1) ≤ bitLen k + 1 := by
                rw [bitLen_pos (by omega)]
                have hdiv : (2 * k + 1) / 2 = k := by omega
                rw [hdiv]
              exact Nat.le_trans h1 h2
            exact (trimWitnessFunc2_spec_K φ (consEnv y ρ) (seqGetNat wH y)).2
              ((hψ_wit ρ k wH).mp hwH y (by omega))
        · exact Or.inr hΔS
  | pind _ _ hm => cases hm
  | @ind _ _ Δ φ t _ hφ hΔ _ _ ih1 ih2 =>
      rcases ih1 with ⟨PBase, hBase⟩; rcases ih2 with ⟨PStep, hStep⟩
      let PStep' := oplsPrecomp
        (Fin.cases (pairOPV1_i (fstOPV1_i (.proj 0)) (pairOPV1_i (.zero _) (sndOPV1_i (.proj 0))))
          (fun i => .proj i.succ)) PStep
      refine ⟨oplsIndCompose φ Δ t PBase PStep', fun ρ w s hall hopt => ?_⟩
      exact oplsIndCompose_spec φ Δ t hφ hΔ PBase PStep' ρ w
        (fun s0 ho0 => hBase ρ w s0 hall ho0)
        (fun k wH sk hkle hwH hos => by
          have hp := oplsPrecomp_spec
            (Fin.cases (pairOPV1_i (fstOPV1_i (.proj 0)) (pairOPV1_i (.zero _) (sndOPV1_i (.proj 0))))
              (fun i => .proj i.succ)) PStep (consEnv (pairNat wH w) (consEnv k ρ)) sk
          have ha : (fun j => evalOPV1_i (lvl := lvl)
              (Fin.cases (pairOPV1_i (fstOPV1_i (.proj 0)) (pairOPV1_i (.zero _) (sndOPV1_i (.proj 0))))
                (fun i => .proj i.succ) j) (consEnv (pairNat wH w) (consEnv k ρ))) =
              consEnv (pairNat wH (pairNat 0 w)) (consEnv k ρ) := by
            funext j; cases j using Fin.cases with
            | zero => simp [evalOPV1_i_pair, evalOPV1_i_fst, evalOPV1_i_snd, evalOPV1_i]
            | succ _ => rfl
          rw [hp.2, ha]
          exact hStep (consEnv k ρ) (pairNat wH (pairNat 0 w)) sk (by
            simp only [witnessAllK, witnessBoolK, fstNat_pairNat, sndNat_pairNat,
              witnessAllK_map_rename_succ, Bool.and_eq_true, decide_eq_true_eq,
              evalTermPure_succTerm]
            refine ⟨hwH, ?_, hall⟩
            simpa only [evalTermPure, evalTerm, evalTerm_rename, consEnv_zero, consEnv_succ] using hkle)
            (by rw [← ha]; exact hp.1.mp hos)) s hopt

/-- **Theorem 3 Direction 2 (`ti2_witnessing_in_pls_i`):** For EVERY `i ≥ 1`, every `Tⁱ₂`-provable
`Σᵢᵇ` formula `∃ y ≤ t(x), φ(x, y)` is constructively witnessed by an `OraclePLSInstance (i - 1) ctx`
(`PLS^{Σᵖ_{i-1}}`) whose every local optimum projects to a valid witness `y ≤ t(x)` satisfying
`φ(x, y)`. -/
theorem ti2_witnessing_in_pls_i {i ctx : Nat} (hi : 1 ≤ i)
    {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (π : Ti2Proof i [] [.exB t φ]) :
    ∃ P : OraclePLSInstance (i - 1) ctx,
      ∀ (ρ : Fin ctx → Nat) (s : Nat),
        P.IsLocalOpt ρ s →
        evalOPV1_i P.proj (consEnv s ρ) ≤ evalTermPure ρ t ∧
        Sat (consEnv (evalOPV1_i P.proj (consEnv s ρ)) ρ) φ := by
  cases i with
  | zero => omega
  | succ lvl =>
      rcases ti2_sequent_witnessing_pls_i lvl π with ⟨P0, hP0⟩
      let P : OraclePLSInstance lvl ctx :=
        oplsMap (fstOPV1_i (fstOPV1_i (.proj 0)))
          (oplsPrecomp (Fin.cases (.zero ctx) (fun i => .proj i)) P0)
      refine ⟨P, fun ρ s hopt => ?_⟩
      have hm := oplsMap_spec (fstOPV1_i (fstOPV1_i (.proj 0)))
        (oplsPrecomp (Fin.cases (.zero ctx) (fun i => .proj i)) P0) ρ s
      have hp := oplsPrecomp_spec (Fin.cases (.zero ctx) (fun i => .proj i)) P0 ρ s
      have ha : (fun j => evalOPV1_i (lvl := lvl) (Fin.cases (.zero ctx) (fun i => .proj i) j) ρ) =
          consEnv 0 ρ := by funext j; cases j using Fin.cases <;> rfl
      have hout := hP0 ρ 0 s rfl (by rw [← ha]; exact hp.1.mp (hm.1.mp hopt))
      simp only [witnessAnyK, Bool.or_false, witnessBoolK, Bool.and_eq_true, decide_eq_true_eq] at hout
      rw [hm.2, hp.2, ha]
      simp only [evalOPV1_i_fst, evalOPV1_i, consEnv_zero]
      exact ⟨hout.1, witnessBoolK_implies_sat _ _ φ hout.2⟩

/-- **Theorem 3 (`ti2_sigma_i_b_witnessing_pls_sigmaP` — Arbitrary-Level `Tⁱ₂ ↔ PLS^{Σᵖ_{i-1}}`):**
For EVERY level `i ≥ 1` simultaneously:
1. Every `SyntacticPLSInstance i ctx` (`PLS^{Σᵖ_{i-1}}`) is provably total in `Tⁱ₂`
   (`Ti2Proof i [] [.exB inst.solBound inst.localOpt]`), and
2. Every `Tⁱ₂`-provable `Σᵢᵇ` formula `∃ y ≤ t(x), φ(x, y)` is constructively witnessed by an
   `OraclePLSInstance (i - 1) ctx` (`PLS^{Σᵖ_{i-1}}`). -/
theorem ti2_sigma_i_b_witnessing_pls_sigmaP (i : Nat) (hi : 1 ≤ i) :
    (∀ {ctx : Nat} (inst : SyntacticPLSInstance i ctx),
      Ti2Proof i [] [.exB inst.solBound inst.localOpt]) ∧
    (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      Ti2Proof i [] [.exB t φ] →
      ∃ P : OraclePLSInstance (i - 1) ctx,
        ∀ (ρ : Fin ctx → Nat) (s : Nat),
          P.IsLocalOpt ρ s →
          evalOPV1_i P.proj (consEnv s ρ) ≤ evalTermPure ρ t ∧
          Sat (consEnv (evalOPV1_i P.proj (consEnv s ρ)) ρ) φ) :=
  ⟨fun inst => pls_i_totality_in_ti2 hi inst, fun π => ti2_witnessing_in_pls_i hi π⟩

end PNP.BoundedArithHierarchyPLSWitnessing
