/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.KNS16ExpanderEvalDimROABPCore
import PNP.MultilinearFormulaAndLogProdCore

/-!
# Direction 2: Skewed Partial Derivatives, `IMM`, `ΠΣΠ` vs. `ΣΠΣ`, & `Det` (`KNS '16 / '20`)

This module mechanizes Direction 2 (`ROABP ⊄ Multilinear ΣΠΣ`, exponential `ΠΣΠ` vs. `ΣΠΣ`
separation, and exponential multilinear `ΣΠΣ` lower bounds for `IMM_{n, d}` and `Det_D`) of
Neeraj Kayal, Vineet Nair, and Chandan Saha (*STACS 2016*, LIPIcs Vol. 47, pp. 46:1–46:15,
`doi:10.4230/LIPIcs.STACS.2016.46`; *ACM Transactions on Computation Theory* 12(1), Article 2,
pp. 1–27, 2020, `doi:10.1145/3369928`; `ECCC TR15-154`) over an **arbitrary field `[Field F]`**:

1. **Characteristic-Free Skewed Partial Derivatives `PD_{Y, k}(f)` (`Section 1`, Definition 7/14,
   Lemma 8/15, Lemma 26):**
   - Defines `skewedPDeriv` (proving exact equality with iterated `MvPolynomial.pderiv` followed
     by `Y := 0` in every characteristic), `skewedPDSubspace`, and `skewedPDDim F nX nY k f`.
   - Proves finite-dimensionality, subadditivity (`kns16_lemma8_skewedPDDim_add`), and the
     characteristic-free multilinear `ΣΠΣ` upper bound
     `skewedPDDim F nX nY k C.toMvPoly ≤ C.topFanIn * (k + 1) * Nat.choose nX k` for `k ≤ nX / 2`
     (`kns16_lemma26_multilinear_sps_skewedPDDim_le`).
2. **Iterated Matrix Multiplication `IMM_{n, d}` & Its Simple Projection `f(X, Y)` (`Section 2`,
   Claims 24–25):**
   - Defines `immPoly F n d` (`(0, 0)`-entry of the `d`-fold product of `n × n` variable matrices)
     and the skewed projection `immProjPoly F n k` (`d = 6k - 1`, `4nk` `X`-variables, `n^2 k`
     `Y`-variables).
   - Proves `immProjPoly F n k` is a simple projection of `immPoly F n (6 * k - 1)` preserving
     multilinear `ΣΠΣ` top fan-in (`kns16_claim24_immProj_simpleProj`), and establishes the exact
     skewed partial derivative lower bound `n ^ (2 * k) ≤ skewedPDDim ... (immProjPoly F n k)`
     (`kns16_claim25_immProj_skewedPDDim_ge`).
3. **Exponential Multilinear `ΣΠΣ` Lower Bound for `IMM_{n, d}` (`Section 3`, Theorem 4/9):**
   - Enforces the sharp `11 ≤ n` guard (verified alongside the `n ≤ 10` sharpness check
     `(n : ℝ) < 4 * Real.exp 1`), proving both the real bound
     `((n : ℝ) / (4 * Real.exp 1)) ^ k ≤ (C.topFanIn : ℝ) * (k + 1)` and the explicit `Nat`
     exponential bound `n ^ (k / 300) ≤ C.topFanIn * (k + 1)` for every multilinear `ΣΠΣ` circuit
     computing `immProjPoly F n k` or `immPoly F n (6 * k - 1)` (`kns16_thm4_imm_multilinear_sps_lb`).
4. **Linear-Width ROABP Upper Bound for `IMM_{n, d}` (`Section 4`, Observation 5/10):**
   - Constructs an explicit width-`2 * n` (hence `≤ n ^ 2` for `n ≥ 2`) ROABP `immROABP F n d`
     computing `immPoly F n d` over every commutative ring `F` (`kns16_obs5_imm_roabp_width_2n`),
     completing the unconditional exponential `ROABP ⊄ Multilinear ΣΠΣ` separation over all fields.
5. **Multilinear Depth-4 `ΠΣΠ` vs. Multilinear Depth-3 `ΣΠΣ` (`Section 5`, Theorem 6/11):**
   - Formalizes syntactic multilinear depth-4 `ΠΣΠ` circuits (`Depth4PSPCircuit`, `IsMultilinearPSP`)
     and constructs an explicit size-`O(k * n^2)` multilinear `ΠΣΠ` circuit computing
     `immProjPoly F n k`, yielding an unconditional `O(d * n^2)` vs. `n^{Ω(d)}` separation.
6. **Exponential Multilinear `ΣΠΣ` Lower Bound for `Det_D` (`Section 6`, Corollary 27/38):**
   - Realizes `immProjPoly F 11 k` as a `+1`-sign simple projection of live
     `PNP.MultilinearFormulaAndLogProdCore.detPoly F D` (for `66 * k - 21 ≤ D`, exploiting the odd
     cycle length `6k - 1` so `(-1)^(6k - 2) = +1` in every ring `F`), proving an unconditional
     `2^{Ω(D)}` (`11 ^ (((D + 21) / 66) / 300) ≤ s * ((D + 21) / 66 + 1)`) multilinear `ΣΠΣ`
     top fan-in lower bound for `detPoly F D` over every `[Field F]`.

## Scope & Prior Art
- All results hold over an arbitrary field `[Field F]` with zero characteristic restrictions.
- Bridges directly to `PNP.KNS16ExpanderEvalDimROABPCore`, `PNP.ROABPAndEvalDimensionCore`, and
  `PNP.MultilinearFormulaAndLogProdCore.detPoly`.
-/

set_option autoImplicit false

namespace PNP.KNS16SkewedPartialDerivIMMCore

open scoped BigOperators
open Matrix
open PNP.ROABPAndEvalDimension
open PNP.KNS16ExpanderEvalDimROABPCore
open PNP.AlgebraicNaturalProofsCore (flatMatIdx)
open PNP.MultilinearFormulaAndLogProdCore (detPoly detPoly_eq_sum_perm)

/-! ## Section 1: Characteristic-Free Skewed Partial Derivatives `PD_{Y, k}` (`Def 7`, `Lem 8 & 26`) -/

section SkewedPartialDerivatives

/-- Embed `X`-variable `i : Fin nX` into `Fin (nX + nY)`. -/
def xyXIdx {nX nY : Nat} (i : Fin nX) : Fin (nX + nY) := ⟨i.val, by omega⟩

/-- Embed `Y`-variable `j : Fin nY` into `Fin (nX + nY)`. -/
def xyYIdx {nX nY : Nat} (j : Fin nY) : Fin (nX + nY) := ⟨nX + j.val, by omega⟩

/-- `xyXIdx` is injective. -/
theorem xyXIdx_inj {nX nY : Nat} : Function.Injective (@xyXIdx nX nY) := fun _ _ h =>
  Fin.ext (Fin.mk.inj h)

/-- `xyYIdx` is injective. -/
theorem xyYIdx_inj {nX nY : Nat} : Function.Injective (@xyYIdx nX nY) := fun _ _ h =>
  Fin.ext (by have := Fin.mk.inj h; omega)

/-- `X`- and `Y`-variable indices in `Fin (nX + nY)` are disjoint. -/
theorem xyXIdx_ne_xyYIdx {nX nY : Nat} (i : Fin nX) (j : Fin nY) : xyXIdx i ≠ xyYIdx j := by
  intro h; have := Fin.mk.inj h; have := i.isLt; omega

/-- Restrict an exponent vector on `Fin (nX + nY)` to its `X`-coordinates `Fin nX`. -/
noncomputable def degRestrictX {nX nY : Nat} (d : Fin (nX + nY) →₀ Nat) : Fin nX →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun i => d (xyXIdx i)

/-- Combine an `X`-exponent vector `dX` with a multilinear `Y`-support `T : Finset (Fin nY)`. -/
noncomputable def degCombineXY {nX nY : Nat} (dX : Fin nX →₀ Nat) (T : Finset (Fin nY)) :
    Fin (nX + nY) →₀ Nat := by
  classical
  exact Finsupp.equivFunOnFinite.symm fun w =>
    if h : w.val < nX then dX ⟨w.val, h⟩
    else if (⟨w.val - nX, by have := w.isLt; omega⟩ : Fin nY) ∈ T then 1 else 0

/-- Evaluating `degCombineXY dX T` at an `X`-index recovers `dX`. -/
theorem degCombineXY_xyXIdx {nX nY : Nat} (dX : Fin nX →₀ Nat) (T : Finset (Fin nY)) (i : Fin nX) :
    degCombineXY dX T (xyXIdx i) = dX i := by
  classical
  change (if h : (xyXIdx i : Fin (nX + nY)).val < nX then dX ⟨_, h⟩ else _) = dX i
  simp [xyXIdx, i.isLt]

/-- Evaluating `degCombineXY dX T` at a `Y`-index yields the indicator of `T`. -/
theorem degCombineXY_xyYIdx {nX nY : Nat} (dX : Fin nX →₀ Nat) (T : Finset (Fin nY)) (j : Fin nY) :
    degCombineXY dX T (xyYIdx j) = if j ∈ T then 1 else 0 := by
  classical
  change (if h : (xyYIdx j : Fin (nX + nY)).val < nX then dX ⟨_, h⟩
    else if (⟨(xyYIdx j : Fin (nX + nY)).val - nX, _⟩ : Fin nY) ∈ T then 1 else 0) = _
  have hnot : ¬ nX + j.val < nX := by omega
  simp only [xyYIdx, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Restricting `degCombineXY dX T` back to `X`-coordinates recovers `dX`. -/
theorem degRestrictX_combine {nX nY : Nat} (dX : Fin nX →₀ Nat) (T : Finset (Fin nY)) :
    degRestrictX (degCombineXY dX T) = dX := by
  ext i
  change degCombineXY dX T (xyXIdx i) = dX i
  exact degCombineXY_xyXIdx dX T i

/-- Recombining `degRestrictX d` with `T` recovers `d` when its `Y`-part is the indicator of `T`. -/
theorem degCombineXY_eq_of_match {nX nY : Nat} (d : Fin (nX + nY) →₀ Nat) (T : Finset (Fin nY))
    (hmatch : ∀ j : Fin nY, d (xyYIdx j) = if j ∈ T then 1 else 0) :
    degCombineXY (degRestrictX d) T = d := by
  ext w
  by_cases hw : w.val < nX
  · have hweq : w = xyXIdx ⟨w.val, hw⟩ := Fin.ext rfl
    rw [hweq, degCombineXY_xyXIdx]; rfl
  · have hwlt := w.isLt
    have hweq : w = xyYIdx ⟨w.val - nX, by omega⟩ := Fin.ext (by dsimp [xyYIdx]; omega)
    rw [hweq, degCombineXY_xyYIdx, hmatch]

/-- Evaluation homomorphism `Y := 0` mapping `MvPolynomial (Fin (nX + nY)) F →ₐ[F] MvPolynomial (Fin nX) F`. -/
noncomputable def evalYZero (F : Type) [CommSemiring F] (nX nY : Nat) :
    MvPolynomial (Fin (nX + nY)) F →ₐ[F] MvPolynomial (Fin nX) F :=
  MvPolynomial.aeval fun w =>
    if h : w.val < nX then MvPolynomial.X ⟨w.val, h⟩ else 0

/-- Embedding `MvPolynomial (Fin nX) F →ₐ[F] MvPolynomial (Fin (nX + nY)) F` via `xyXIdx`. -/
noncomputable def embedX (F : Type) [CommSemiring F] (nX nY : Nat) :
    MvPolynomial (Fin nX) F →ₐ[F] MvPolynomial (Fin (nX + nY)) F :=
  MvPolynomial.rename (@xyXIdx nX nY)

/-- `evalYZero` preserves `X`-variables. -/
theorem evalYZero_xyXIdx (F : Type) [CommSemiring F] (nX nY : Nat) (i : Fin nX) :
    evalYZero F nX nY (MvPolynomial.X (xyXIdx i)) = MvPolynomial.X i := by
  simp [evalYZero, xyXIdx, i.isLt]

/-- `evalYZero` annihilates `Y`-variables. -/
theorem evalYZero_xyYIdx (F : Type) [CommSemiring F] (nX nY : Nat) (j : Fin nY) :
    evalYZero F nX nY (MvPolynomial.X (xyYIdx j)) = 0 := by
  have hnot : ¬ nX + j.val < nX := by omega
  simp [evalYZero, xyYIdx, hnot]

/-- **Characteristic-Free Skewed Partial Derivative Operator (`skewedPDeriv F nX nY T`):**
For any `T : Finset (Fin nY)`, `skewedPDeriv F nX nY T f` extracts the `X`-polynomial coefficient
of the multilinear `Y`-monomial `∏_{j ∈ T} y_j` inside `f` (equaling `(∂^{|T|} f / ∂∏_{j ∈ T} y_j)|_{Y=0}`
over every commutative semiring `F`, including positive characteristic). -/
noncomputable def skewedPDeriv (F : Type) [CommSemiring F] (nX nY : Nat) (T : Finset (Fin nY)) :
    MvPolynomial (Fin (nX + nY)) F →ₗ[F] MvPolynomial (Fin nX) F where
  toFun f := ∑ dX ∈ (f.support.image degRestrictX),
    MvPolynomial.monomial dX (f.coeff (degCombineXY dX T))
  map_add' f g := by
    classical
    ext dX
    have hadd : ∀ p q : MvPolynomial (Fin nX) F, (p + q).coeff dX = p.coeff dX + q.coeff dX :=
      fun p q => (MvPolynomial.coeffAddMonoidHom dX).map_add p q
    rw [hadd]
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    have hsum : ∀ (p : MvPolynomial (Fin (nX + nY)) F) (S : Finset (Fin nX →₀ Nat)),
        (∀ d ∈ p.support, degRestrictX d ∈ S) →
        (∑ x ∈ S, if x = dX then p.coeff (degCombineXY x T) else 0) =
          p.coeff (degCombineXY dX T) := by
      intro p S hS
      by_cases hmem : dX ∈ S
      · rw [Finset.sum_eq_single dX]
        · simp
        · intro b _ hne; simp [hne]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · symm
          by_contra hne0
          have hsupp : degCombineXY dX T ∈ p.support := MvPolynomial.mem_support_iff.mpr hne0
          have hin : degRestrictX (degCombineXY dX T) ∈ S := hS _ hsupp
          rw [degRestrictX_combine] at hin
          exact hmem hin
        · intro b hb; have hne : b ≠ dX := fun h => hmem (h ▸ hb); simp [hne]
    rw [hsum (f + g) _ (fun d hd => Finset.mem_image_of_mem _ hd),
      hsum f _ (fun d hd => Finset.mem_image_of_mem _ hd),
      hsum g _ (fun d hd => Finset.mem_image_of_mem _ hd)]
    exact (MvPolynomial.coeffAddMonoidHom (degCombineXY dX T)).map_add f g
  map_smul' c f := by
    classical
    ext dX
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_smul,
      smul_eq_mul, RingHom.id_apply]
    have hsum : ∀ (p : MvPolynomial (Fin (nX + nY)) F),
        (∑ x ∈ p.support.image degRestrictX, if x = dX then p.coeff (degCombineXY x T) else 0) =
          p.coeff (degCombineXY dX T) := by
      intro p
      by_cases hmem : dX ∈ p.support.image degRestrictX
      · rw [Finset.sum_eq_single dX]
        · simp
        · intro b _ hne; simp [hne]
        · intro hnot; exact absurd hmem hnot
      · rw [Finset.sum_eq_zero]
        · symm
          by_contra hne0
          have hsupp : degCombineXY dX T ∈ p.support := MvPolynomial.mem_support_iff.mpr hne0
          have hin : degRestrictX (degCombineXY dX T) ∈ p.support.image degRestrictX :=
            Finset.mem_image_of_mem _ hsupp
          rw [degRestrictX_combine] at hin
          exact hmem hin
        · intro b hb; have hne : b ≠ dX := fun h => hmem (h ▸ hb); simp [hne]
    have hsmul : ∀ x, (c • f).coeff (degCombineXY x T) = c * f.coeff (degCombineXY x T) := fun x =>
      by rw [MvPolynomial.coeff_smul, smul_eq_mul]
    simp_rw [← hsmul]
    rw [hsum (c • f), hsum f, hsmul]

/-- Exact coefficient characterization of `skewedPDeriv` over every commutative semiring `F`. -/
theorem coeff_skewedPDeriv (F : Type) [CommSemiring F] {nX nY : Nat} (T : Finset (Fin nY))
    (f : MvPolynomial (Fin (nX + nY)) F) (dX : Fin nX →₀ Nat) :
    (skewedPDeriv F nX nY T f).coeff dX = f.coeff (degCombineXY dX T) := by
  classical
  unfold skewedPDeriv
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hmem : dX ∈ f.support.image degRestrictX
  · rw [Finset.sum_eq_single dX]
    · simp
    · intro b _ hne; simp [hne]
    · intro hnot; exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · symm
      by_contra hne0
      have hsupp : degCombineXY dX T ∈ f.support := MvPolynomial.mem_support_iff.mpr hne0
      have hin : degRestrictX (degCombineXY dX T) ∈ f.support.image degRestrictX :=
        Finset.mem_image_of_mem _ hsupp
      rw [degRestrictX_combine] at hin
      exact hmem hin
    · intro b hb; have hne : b ≠ dX := fun h => hmem (h ▸ hb); simp [hne]

/-- `skewedPDeriv` pulls out `X`-only polynomial factors (`embedX p * q`). -/
theorem skewedPDeriv_embedX_mul (F : Type) [CommSemiring F] {nX nY : Nat} (T : Finset (Fin nY))
    (p : MvPolynomial (Fin nX) F) (q : MvPolynomial (Fin (nX + nY)) F) :
    skewedPDeriv F nX nY T (embedX F nX nY p * q) = p * skewedPDeriv F nX nY T q := by
  classical
  -- Prove by linearity on monomials `p = monomial a c` and `q = monomial d b`.
  suffices hmon : ∀ (a : Fin nX →₀ Nat) (c : F) (d : Fin (nX + nY) →₀ Nat) (b : F),
      skewedPDeriv F nX nY T (embedX F nX nY (MvPolynomial.monomial a c) * MvPolynomial.monomial d b) =
        MvPolynomial.monomial a c * skewedPDeriv F nX nY T (MvPolynomial.monomial d b) by
    rw [p.as_sum, q.as_sum, map_sum, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => hmon a _ d _
  intro a c d b
  have hemb : embedX F nX nY (MvPolynomial.monomial a c) =
      MvPolynomial.monomial (degCombineXY a ∅) c := by
    unfold embedX
    rw [MvPolynomial.rename_monomial]
    refine congrArg (fun e => MvPolynomial.monomial e c) ?_
    ext w
    by_cases hw : w.val < nX
    · have hweq : w = xyXIdx ⟨w.val, hw⟩ := Fin.ext rfl
      rw [hweq, degCombineXY_xyXIdx]
      exact Finsupp.mapDomain_apply_of_injective (xyXIdx_inj (nX := nX) (nY := nY)) a ⟨w.val, hw⟩
    · have hwlt := w.isLt
      have hweq : w = xyYIdx ⟨w.val - nX, by omega⟩ := Fin.ext (by dsimp [xyYIdx]; omega)
      rw [hweq, degCombineXY_xyYIdx]
      simp only [Finset.notMem_empty, ↓reduceIte]
      rw [Finsupp.mapDomain_of_notMem_range]
      rintro ⟨i, hi⟩; exact xyXIdx_ne_xyYIdx i _ hi
  rw [hemb, MvPolynomial.monomial_mul_monomial]
  ext dX
  rw [coeff_skewedPDeriv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial_mul']
  by_cases hle : a ≤ dX
  · simp only [hle, ↓reduceIte, coeff_skewedPDeriv, MvPolynomial.coeff_monomial]
    have hiff : degCombineXY a ∅ + d = degCombineXY dX T ↔ d = degCombineXY (dX - a) T := by
      constructor
      · intro heq
        ext w
        have hw := congrArg (fun f : Fin (nX + nY) →₀ Nat => f w) heq
        simp only [Finsupp.add_apply] at hw
        by_cases hlt : w.val < nX
        · have hweq : w = xyXIdx ⟨w.val, hlt⟩ := Fin.ext rfl
          rw [hweq, degCombineXY_xyXIdx, degCombineXY_xyXIdx] at hw
          rw [hweq, degCombineXY_xyXIdx, Finsupp.tsub_apply]
          have hle_i : a ⟨w.val, hlt⟩ ≤ dX ⟨w.val, hlt⟩ := hle _
          omega
        · have hwlt := w.isLt
          have hweq : w = xyYIdx ⟨w.val - nX, by omega⟩ := Fin.ext (by dsimp [xyYIdx]; omega)
          rw [hweq, degCombineXY_xyYIdx, degCombineXY_xyYIdx] at hw
          rw [hweq, degCombineXY_xyYIdx]
          simpa using hw
      · intro heq
        rw [heq]; ext w
        simp only [Finsupp.add_apply]
        by_cases hlt : w.val < nX
        · have hweq : w = xyXIdx ⟨w.val, hlt⟩ := Fin.ext rfl
          rw [hweq, degCombineXY_xyXIdx, degCombineXY_xyXIdx, degCombineXY_xyXIdx, Finsupp.tsub_apply]
          exact Nat.add_sub_of_le (hle _)
        · have hwlt := w.isLt
          have hweq : w = xyYIdx ⟨w.val - nX, by omega⟩ := Fin.ext (by dsimp [xyYIdx]; omega)
          rw [hweq, degCombineXY_xyYIdx, degCombineXY_xyYIdx, degCombineXY_xyYIdx]
          simp
    by_cases hmatch : d = degCombineXY (dX - a) T
    · have h1 := hiff.mpr hmatch
      simp only [eq_true h1, eq_true hmatch, ↓reduceIte]
    · have hnot : degCombineXY a ∅ + d ≠ degCombineXY dX T := fun h => hmatch (hiff.mp h)
      simp [hmatch, hnot]
  · simp only [hle, ↓reduceIte]
    have hnot : degCombineXY a ∅ + d ≠ degCombineXY dX T := by
      intro heq
      apply hle
      intro i
      have hi := congrArg (fun f : Fin (nX + nY) →₀ Nat => f (xyXIdx i)) heq
      simp only [Finsupp.add_apply, degCombineXY_xyXIdx] at hi
      omega
    simp [hnot]

/-- **Equivalence with Literal Iterated Partial Derivatives (`skewedPDeriv_eq_iterPDeriv_evalYZero`):**
For any nodup enumeration `L : List (Fin nY)` of `T : Finset (Fin nY)`, `skewedPDeriv F nX nY T f`
equals `evalYZero F nX nY (L.foldr (fun j p => MvPolynomial.pderiv (xyYIdx j) p) f)` over EVERY
commutative semiring `F` (including positive characteristic). -/
theorem skewedPDeriv_eq_iterPDeriv_evalYZero (F : Type) [CommSemiring F] {nX nY : Nat}
    (T : Finset (Fin nY)) (L : List (Fin nY)) (hnd : L.Nodup) (hmem : ∀ j, j ∈ L ↔ j ∈ T)
    (f : MvPolynomial (Fin (nX + nY)) F) :
    skewedPDeriv F nX nY T f =
      evalYZero F nX nY (L.foldr (fun j p => MvPolynomial.pderiv (xyYIdx j) p) f) := by
  classical
  -- Prove on monomials `monomial d c`, then sum over `f.support`.
  have hfold_lin : ∀ (xs : List (Fin nY)) (p q : MvPolynomial (Fin (nX + nY)) F),
      xs.foldr (fun j r => MvPolynomial.pderiv (xyYIdx j) r) (p + q) =
      xs.foldr (fun j r => MvPolynomial.pderiv (xyYIdx j) r) p +
        xs.foldr (fun j r => MvPolynomial.pderiv (xyYIdx j) r) q := by
    intro xs; induction xs with | nil => intros; rfl | cons j js ih => intro p q; simp [ih]
  have hfold_zero : ∀ xs : List (Fin nY),
      xs.foldr (fun j r => MvPolynomial.pderiv (xyYIdx j) r) (0 : MvPolynomial (Fin (nX + nY)) F) = 0 := by
    intro xs; induction xs with | nil => rfl | cons j js ih => simp [ih]
  have hfold_sum : ∀ (xs : List (Fin nY)) (s : Finset (Fin (nX + nY) →₀ Nat))
      (g : (Fin (nX + nY) →₀ Nat) → MvPolynomial (Fin (nX + nY)) F),
      xs.foldr (fun j r => MvPolynomial.pderiv (xyYIdx j) r) (∑ d ∈ s, g d) =
        ∑ d ∈ s, xs.foldr (fun j r => MvPolynomial.pderiv (xyYIdx j) r) (g d) := by
    intro xs s g
    induction s using Finset.induction_on with
    | empty => simp [hfold_zero]
    | @insert a t ha ih => rw [Finset.sum_insert ha, hfold_lin, ih, Finset.sum_insert ha]
  -- Action of `foldr pderiv` on a single monomial `monomial d c`.
  have hfold_mon : ∀ (xs : List (Fin nY)), xs.Nodup →
      ∀ (d : Fin (nX + nY) →₀ Nat) (c : F),
      xs.foldr (fun j r => MvPolynomial.pderiv (xyYIdx j) r) (MvPolynomial.monomial d c) =
        if ∀ j ∈ xs, 1 ≤ d (xyYIdx j) then
          MvPolynomial.monomial (d - ∑ j ∈ xs.toFinset, Finsupp.single (xyYIdx j) 1)
            (c * ∏ j ∈ xs.toFinset, (d (xyYIdx j) : F))
        else 0 := by
    intro xs
    induction xs with
    | nil => intro _ d c; simp
    | cons j js ih =>
        intro hnd_c d c
        have hc := List.nodup_cons.mp hnd_c
        simp only [List.foldr_cons]
        rw [ih hc.2 d c]
        by_cases hjs : ∀ j' ∈ js, 1 ≤ d (xyYIdx j')
        · simp only [eq_true hjs, ↓reduceIte, MvPolynomial.pderiv_monomial]
          have hj_not : j ∉ js.toFinset := by simpa using hc.1
          have hdeg_j : ((d - ∑ j' ∈ js.toFinset, Finsupp.single (xyYIdx j') (1 : Nat)) :
              Fin (nX + nY) →₀ Nat) (xyYIdx j) = d (xyYIdx j) := by
            rw [Finsupp.tsub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero]
            · exact Nat.sub_zero _
            · intro j' hj'
              have hne : (xyYIdx (nX := nX) j') ≠ (xyYIdx (nX := nX) j) :=
                fun h => hj_not (xyYIdx_inj h ▸ hj')
              simp [hne]
          by_cases hdj : 1 ≤ d (xyYIdx j)
          · have hall : ∀ j' ∈ j :: js, 1 ≤ d (xyYIdx j') := fun j' hj' => by
              rcases List.mem_cons.mp hj' with rfl | htl
              · exact hdj
              · exact hjs j' htl
            simp only [eq_true hall, ↓reduceIte, hdeg_j, List.toFinset_cons, Finset.sum_insert hj_not,
              Finset.prod_insert hj_not]
            congr 1
            · congr 1
              rw [tsub_tsub, add_comm (∑ j' ∈ js.toFinset, Finsupp.single (xyYIdx j') 1)]
            · ring
          · have h0 : d (xyYIdx j) = 0 := by omega
            have hnot : ¬ ∀ j' ∈ j :: js, 1 ≤ d (xyYIdx j') := fun h => hdj (h j List.mem_cons_self)
            simp only [eq_false hnot, ↓reduceIte, hdeg_j, h0]; simp
        · simp only [eq_false hjs, ↓reduceIte, map_zero]
          have hnot : ¬ ∀ j' ∈ j :: js, 1 ≤ d (xyYIdx j') := fun h =>
            hjs fun j' hj' => h j' (List.mem_cons_of_mem j hj')
          simp only [eq_false hnot, ↓reduceIte]
  have hL_toFinset : L.toFinset = T := by ext j; simp [hmem]
  have heval_mon : ∀ (e : Fin (nX + nY) →₀ Nat) (c : F),
      evalYZero F nX nY (MvPolynomial.monomial e c) =
        if ∀ j : Fin nY, e (xyYIdx j) = 0 then MvPolynomial.monomial (degRestrictX e) c else 0 := by
    intro e c
    have hm : MvPolynomial.monomial e c =
        MvPolynomial.C c * ∏ w : Fin (nX + nY), (MvPolynomial.X w : MvPolynomial (Fin (nX + nY)) F) ^ e w := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype]; intro w; simp
    rw [hm, map_mul, evalYZero, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
    by_cases h0 : ∀ j : Fin nY, e (xyYIdx j) = 0
    · simp only [eq_true h0, ↓reduceIte]
      have hprod_eq : (∏ w : Fin (nX + nY),
          (MvPolynomial.aeval (fun w : Fin (nX + nY) =>
            if h : w.val < nX then (MvPolynomial.X ⟨w.val, h⟩ : MvPolynomial (Fin nX) F) else 0)
            (MvPolynomial.X w : MvPolynomial (Fin (nX + nY)) F)) ^ e w) =
          ∏ i : Fin nX, (MvPolynomial.X i : MvPolynomial (Fin nX) F) ^ (degRestrictX e i) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun w : Fin (nX + nY) => w.val < nX)]
        have hY1 : (∏ w ∈ Finset.univ.filter (fun w : Fin (nX + nY) => ¬ w.val < nX),
            (MvPolynomial.aeval (fun w : Fin (nX + nY) =>
              if h : w.val < nX then (MvPolynomial.X ⟨w.val, h⟩ : MvPolynomial (Fin nX) F) else 0)
              (MvPolynomial.X w : MvPolynomial (Fin (nX + nY)) F)) ^ e w) = 1 :=
          Finset.prod_eq_one fun w hw => by
            have hge : ¬ w.val < nX := (Finset.mem_filter.mp hw).2
            have hwlt := w.isLt
            have hew : e w = 0 := by
              have := h0 ⟨w.val - nX, by omega⟩
              simpa [xyYIdx, show nX + (w.val - nX) = w.val by omega] using this
            rw [hew, pow_zero]
        rw [hY1, mul_one]
        refine Finset.prod_bij (fun w hw => (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : Fin nX))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun i _ => ⟨xyXIdx i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
          fun w hw => ?_
        have hlt := (Finset.mem_filter.mp hw).2
        simp only [MvPolynomial.aeval_X, hlt, ↓reduceDIte]
        rfl
      simp_rw [map_pow]
      rw [hprod_eq, MvPolynomial.monomial_eq, Finsupp.prod_fintype]
      intro i; simp
    · simp only [eq_false h0, ↓reduceIte]
      push Not at h0
      obtain ⟨j, hj⟩ := h0
      have hzero : (∏ w : Fin (nX + nY),
          MvPolynomial.aeval (fun w : Fin (nX + nY) =>
            if h : w.val < nX then (MvPolynomial.X ⟨w.val, h⟩ : MvPolynomial (Fin nX) F) else 0)
            ((MvPolynomial.X w : MvPolynomial (Fin (nX + nY)) F) ^ e w)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (xyYIdx j)) ?_
        rw [map_pow, MvPolynomial.aeval_X]
        have hnot : ¬ nX + j.val < nX := by omega
        simp only [xyYIdx, hnot, ↓reduceDIte]
        exact zero_pow hj
      rw [hzero, mul_zero]
  rw [f.as_sum, map_sum, hfold_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hfold_mon L hnd d (f.coeff d), hL_toFinset]
  by_cases hmatch : ∀ j : Fin nY, d (xyYIdx j) = if j ∈ T then 1 else 0
  · have hge1 : ∀ j ∈ L, 1 ≤ d (xyYIdx j) := fun j hj => by
      have hm := (hmem j).mp hj; simp [hmatch j, hm]
    simp only [eq_true hge1, ↓reduceIte, heval_mon]
    have hprod1 : (∏ j ∈ T, (d (xyYIdx j) : F)) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [hmatch j, hj]
    have hsub0 : ∀ j : Fin nY,
        ((d - ∑ j' ∈ T, Finsupp.single (xyYIdx j') (1 : Nat)) : Fin (nX + nY) →₀ Nat) (xyYIdx j) = 0 := by
      intro j
      rw [Finsupp.tsub_apply, Finsupp.finsetSum_apply, hmatch j]
      by_cases hj : j ∈ T
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hne
          have hne' : xyYIdx (nX := nX) j' ≠ xyYIdx j := fun h => hne (xyYIdx_inj h)
          simp [hne']
        · intro hnot; exact absurd hj hnot
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_zero]
        · simp
        · intro j' hj'
          have hne' : xyYIdx (nX := nX) j' ≠ xyYIdx j := fun h => hj (xyYIdx_inj h ▸ hj')
          simp [hne']
    have hresX : degRestrictX (d - ∑ j' ∈ T, Finsupp.single (xyYIdx j') (1 : Nat)) = degRestrictX d := by
      ext i
      change ((d - ∑ j' ∈ T, Finsupp.single (xyYIdx j') (1 : Nat)) : Fin (nX + nY) →₀ Nat) (xyXIdx i) =
        d (xyXIdx i)
      rw [Finsupp.tsub_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero]
      · exact Nat.sub_zero _
      · intro j' _; simp [Ne.symm (xyXIdx_ne_xyYIdx i j')]
    simp only [eq_true hsub0, ↓reduceIte, hprod1, mul_one, hresX]
    ext dX
    rw [coeff_skewedPDeriv, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases heq : degRestrictX d = dX
    · subst heq; rw [degCombineXY_eq_of_match d T hmatch]; simp
    · have hne : d ≠ degCombineXY dX T := fun h => heq (by rw [h, degRestrictX_combine])
      simp [heq, hne]
  · -- Mismatch on `Y`: LHS is `0` and RHS is `0`.
    have hlhs0 : skewedPDeriv F nX nY T (MvPolynomial.monomial d (f.coeff d)) = 0 := by
      ext dX
      rw [coeff_skewedPDeriv, MvPolynomial.coeff_monomial]
      change (if d = degCombineXY dX T then f.coeff d else 0) = (MvPolynomial.coeffAddMonoidHom dX) 0
      rw [map_zero]
      have hne : d ≠ degCombineXY dX T := fun h => hmatch fun j => by
        rw [h, degCombineXY_xyYIdx]
      simp [hne]
    rw [hlhs0]
    split_ifs with hge1
    · rw [heval_mon]
      have hnot0 : ¬ ∀ j : Fin nY,
          ((d - ∑ j' ∈ T, Finsupp.single (xyYIdx j') (1 : Nat)) : Fin (nX + nY) →₀ Nat) (xyYIdx j) = 0 := by
        intro hall
        apply hmatch; intro j
        have hj0 := hall j
        rw [Finsupp.tsub_apply, Finsupp.finsetSum_apply] at hj0
        by_cases hj : j ∈ T
        · simp only [hj, ↓reduceIte]
          have hsum1 : (∑ j' ∈ T, Finsupp.single (xyYIdx (nX := nX) j') (1 : Nat) (xyYIdx j)) = 1 := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hne
              have hne' : xyYIdx (nX := nX) j' ≠ xyYIdx j := fun h => hne (xyYIdx_inj h)
              simp [hne']
            · intro hnot; exact absurd hj hnot
          have h1 := hge1 j ((hmem j).mpr hj)
          rw [hsum1] at hj0; omega
        · simp only [hj, ↓reduceIte]
          have hsum0 : (∑ j' ∈ T, Finsupp.single (xyYIdx (nX := nX) j') (1 : Nat) (xyYIdx j)) = 0 :=
            Finset.sum_eq_zero fun j' hj' => by
              have hne' : xyYIdx (nX := nX) j' ≠ xyYIdx j := fun h => hj (xyYIdx_inj h ▸ hj')
              simp [hne']
          rw [hsum0] at hj0; omega
      simp only [eq_false hnot0, ↓reduceIte]
    · simp

/-- **Skewed Partial Derivative Subspace (`skewedPDSubspace F nX nY k f`, KNS Definition 7/14):**
`F`-linear span of `{ skewedPDeriv T f | T : Finset (Fin nY), T.card = k }` inside
`MvPolynomial (Fin nX) F`. -/
noncomputable def skewedPDSubspace (F : Type) [Field F] (nX nY k : Nat)
    (f : MvPolynomial (Fin (nX + nY)) F) : Submodule F (MvPolynomial (Fin nX) F) :=
  Submodule.span F
    (Set.image (fun T : Finset (Fin nY) => skewedPDeriv F nX nY T f)
      ((Finset.univ.filter fun T : Finset (Fin nY) => T.card = k : Finset (Finset (Fin nY))) :
        Set (Finset (Fin nY))))

/-- Every `skewedPDSubspace` is spanned by finitely many polynomials, hence finite-dimensional. -/
instance skewedPDSubspace_finite (F : Type) [Field F] (nX nY k : Nat)
    (f : MvPolynomial (Fin (nX + nY)) F) :
    Module.Finite F (skewedPDSubspace F nX nY k f) :=
  FiniteDimensional.span_of_finite F ((Finset.finite_toSet _).image _)

/-- **Skewed Partial Derivative Dimension (`skewedPDDim F nX nY k f`):**
`PD_{Y, k}(f) = dim_F (skewedPDSubspace F nX nY k f)`. -/
noncomputable def skewedPDDim (F : Type) [Field F] (nX nY k : Nat)
    (f : MvPolynomial (Fin (nX + nY)) F) : Nat :=
  Module.finrank F (skewedPDSubspace F nX nY k f)

/-- **KNS Lemma 8 / STACS Lemma 15 (`kns16_lemma8_skewedPDDim_add`):**
Subadditivity of skewed partial derivative dimension:
`PD_{Y, k}(f + g) ≤ PD_{Y, k}(f) + PD_{Y, k}(g)`. -/
theorem kns16_lemma8_skewedPDDim_add (F : Type) [Field F] {nX nY k : Nat}
    (f g : MvPolynomial (Fin (nX + nY)) F) :
    skewedPDDim F nX nY k (f + g) ≤ skewedPDDim F nX nY k f + skewedPDDim F nX nY k g := by
  have hle : skewedPDSubspace F nX nY k (f + g) ≤
      skewedPDSubspace F nX nY k f ⊔ skewedPDSubspace F nX nY k g := by
    rw [skewedPDSubspace, Submodule.span_le]
    rintro _ ⟨T, hT, rfl⟩
    dsimp only
    rw [LinearMap.map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨T, hT, rfl⟩)
      (Submodule.subset_span ⟨T, hT, rfl⟩)
  have h1 := Submodule.finrank_mono hle
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq
    (skewedPDSubspace F nX nY k f) (skewedPDSubspace F nX nY k g)
  unfold skewedPDDim; omega

/-- Helper: `skewedPDDim` of a finite list sum is bounded by the sum of `skewedPDDim`s. -/
theorem skewedPDDim_list_sum_le (F : Type) [Field F] {nX nY k : Nat} :
    ∀ ps : List (MvPolynomial (Fin (nX + nY)) F),
      skewedPDDim F nX nY k ps.sum ≤ (ps.map (skewedPDDim F nX nY k)).sum
  | [] => by
      change skewedPDDim F nX nY k (0 : MvPolynomial (Fin (nX + nY)) F) ≤ 0
      have h0 : skewedPDSubspace F nX nY k (0 : MvPolynomial (Fin (nX + nY)) F) = ⊥ := by
        rw [eq_bot_iff, skewedPDSubspace, Submodule.span_le]
        rintro _ ⟨T, _, rfl⟩; dsimp only; simp
      unfold skewedPDDim
      rw [h0, finrank_bot]
  | p :: ps => by
      simp only [List.sum_cons, List.map_cons]
      exact (kns16_lemma8_skewedPDDim_add F p ps.sum).trans
        (Nat.add_le_add_left (skewedPDDim_list_sum_le F ps) _)

/-- Helper: any homogeneous degree-`r` product of linear `Y`-forms `∏ i ∈ A, ℓ_Y i` has
`skewedPDeriv T` equal to a scalar `C c` (and `0` whenever `A.card ≠ T.card`). -/
private theorem skewedPDeriv_prod_linearY (F : Type) [CommSemiring F] {nX nY : Nat}
    {ι : Type*} (A : Finset ι) (g : ι → Fin nY → F) (T : Finset (Fin nY)) :
    ∃ c : F,
      skewedPDeriv F nX nY T (∏ i ∈ A, ∑ j : Fin nY, MvPolynomial.C (g i j) * MvPolynomial.X (xyYIdx j)) =
        MvPolynomial.C c ∧
      (A.card ≠ T.card → c = 0) := by
  classical
  let q : MvPolynomial (Fin (nX + nY)) F :=
    ∏ i ∈ A, ∑ j : Fin nY, MvPolynomial.C (g i j) * MvPolynomial.X (xyYIdx j)
  -- Every monomial in `q` has zero `X`-degree and total `Y`-degree equal to `A.card`.
  have hsupp_gen : ∀ (S : Finset ι) (d : Fin (nX + nY) →₀ Nat),
      d ∈ (∏ i ∈ S, ∑ j : Fin nY, MvPolynomial.C (g i j) * MvPolynomial.X (xyYIdx j)).support →
      (∀ i : Fin nX, d (xyXIdx i) = 0) ∧ (∑ j : Fin nY, d (xyYIdx j) = S.card) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro d hd
        simp only [Finset.prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd
        have hd0 : d = 0 := by
          by_contra hne
          have hne' : (0 : Fin (nX + nY) →₀ Nat) ≠ d := Ne.symm hne
          simp [hne'] at hd
        subst hd0; simp
    | @insert a s ha ih =>
        intro d hd
        rw [Finset.prod_insert ha] at hd
        have hmul := MvPolynomial.support_mul _ _ hd
        obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.mp hmul
        obtain ⟨hX2, hY2⟩ := ih d₂ hd₂
        have hsum1 := MvPolynomial.support_sum hd₁
        obtain ⟨j₀, _, hj₀⟩ := Finset.mem_biUnion.mp hsum1
        have hd₁_eq : d₁ = Finsupp.single (xyYIdx j₀) 1 := by
          rw [MvPolynomial.C_mul_X_eq_monomial] at hj₀
          exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hj₀)
        subst hd₁_eq
        refine ⟨fun i => by simp [xyXIdx_ne_xyYIdx i j₀, hX2 i], ?_⟩
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, hY2, Finset.card_insert_of_notMem ha]
        have h1 : (∑ j : Fin nY, Finsupp.single (xyYIdx (nX := nX) j₀) 1 (xyYIdx j)) = 1 := by
          rw [Finset.sum_eq_single j₀]
          · simp
          · intro j _ hne
            have hne' : xyYIdx (nX := nX) j₀ ≠ xyYIdx j := fun h => hne (xyYIdx_inj h).symm
            simp [hne']
          · intro hnot; exact absurd (Finset.mem_univ j₀) hnot
        omega
  have hsupp := hsupp_gen A
  refine ⟨q.coeff (degCombineXY 0 T), ?_, ?_⟩
  · ext dX
    rw [coeff_skewedPDeriv, MvPolynomial.coeff_C]
    by_cases hd0 : dX = 0
    · subst hd0; simp only [↓reduceIte]; rfl
    · have hne0 : (0 : Fin nX →₀ Nat) ≠ dX := Ne.symm hd0
      simp only [hne0, ↓reduceIte]
      by_contra hne
      have hX0 := (hsupp _ (MvPolynomial.mem_support_iff.mpr hne)).1
      apply hd0; ext i
      simpa [degCombineXY_xyXIdx] using hX0 i
  · intro hcard
    by_contra hne
    have hYsum := (hsupp _ (MvPolynomial.mem_support_iff.mpr hne)).2
    have hTsum : (∑ j : Fin nY, degCombineXY (0 : Fin nX →₀ Nat) T (xyYIdx j)) = T.card := by
      simp_rw [degCombineXY_xyYIdx]; rw [Finset.sum_boole, Nat.cast_id]
      have : Finset.univ.filter (fun j : Fin nY => j ∈ T) = T := by ext j; simp
      rw [this]
    rw [hTsum] at hYsum
    exact hcard hYsum.symm

/-- **KNS Lemma 26 (Single Multilinear Product Gate Upper Bound):**
Over every field `[Field F]`, any multilinear product gate `P` in `nX + nY` variables satisfies
`skewedPDDim F nX nY k (prodGatePoly P) ≤ (k + 1) * Nat.choose nX k` whenever `k ≤ nX / 2`. -/
theorem skewedPDDim_multilinear_gate_le (F : Type) [Field F] {nX nY k : Nat} (hk : k ≤ nX / 2)
    (P : List (AffLinearForm F (nX + nY))) (hml : IsMultilinearGate P) :
    skewedPDDim F nX nY k (prodGatePoly P) ≤ (k + 1) * Nat.choose nX k := by
  classical
  -- Decompose each factor `ℓ_i = embedX (ℓX i) + ℓY i`.
  let ℓX (i : Fin P.length) : MvPolynomial (Fin nX) F :=
    MvPolynomial.C P[i.val].const + ∑ u : Fin nX, MvPolynomial.C (P[i.val].coeff (xyXIdx u)) * MvPolynomial.X u
  let ℓY (i : Fin P.length) : MvPolynomial (Fin (nX + nY)) F :=
    ∑ j : Fin nY, MvPolynomial.C (P[i.val].coeff (xyYIdx j)) * MvPolynomial.X (xyYIdx j)
  have hdecomp : ∀ i : Fin P.length, P[i.val].toMvPoly = embedX F nX nY (ℓX i) + ℓY i := by
    intro i
    unfold AffLinearForm.toMvPoly embedX ℓX ℓY
    simp only [map_add, map_sum, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w : Fin (nX + nY) => w.val < nX)]
    congr 1
    · refine Finset.sum_bij (fun w hw => (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : Fin nX))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun u _ => ⟨xyXIdx u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, Fin.ext rfl⟩)
        fun w _ => rfl
    · refine Finset.sum_bij (fun w hw => (⟨w.val - nX, by
          have := w.isLt; have := (Finset.mem_filter.mp hw).2; omega⟩ : Fin nY))
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb heq => Fin.ext (by
          have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2
          have := congrArg Fin.val heq; dsimp at this; omega))
        (fun j _ => ⟨xyYIdx j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [xyYIdx]⟩,
          Fin.ext (by simp [xyYIdx])⟩)
        fun w hw => by
          have hge := (Finset.mem_filter.mp hw).2
          have hweq : xyYIdx (⟨w.val - nX, by have := w.isLt; omega⟩ : Fin nY) = w :=
            Fin.ext (by dsimp [xyYIdx]; omega)
          rw [hweq]
  -- Split indices into `I_X` (factors containing at least one `X`-var) and `I_0` (`X`-free factors).
  let I_X : Finset (Fin P.length) := Finset.univ.filter fun i =>
    ∃ u : Fin nX, xyXIdx u ∈ P[i.val].varSupport
  have hIX_card : I_X.card ≤ nX := by
    by_cases hnX : nX = 0
    · subst hnX
      have hemp : I_X = ∅ := by
        ext i; simp only [I_X, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_exists]
        intro u; exact Fin.elim0 u
      simp [hemp]
    · let pick (i : Fin P.length) : Fin nX :=
        if h : ∃ u : Fin nX, xyXIdx u ∈ P[i.val].varSupport then Classical.choose h
        else ⟨0, Nat.pos_of_ne_zero hnX⟩
      have hinj : Set.InjOn pick (I_X : Set (Fin P.length)) := by
        intro i hi j hj heq
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        have hpi : xyXIdx (pick i) ∈ P[i.val].varSupport := by
          dsimp only [pick]; simp only [hi', ↓reduceDIte]; exact Classical.choose_spec hi'
        have hpj : xyXIdx (pick j) ∈ P[j.val].varSupport := by
          dsimp only [pick]; simp only [hj', ↓reduceDIte]; exact Classical.choose_spec hj'
        by_contra hne
        exact Finset.disjoint_left.mp (hml i j hne) hpi (heq ▸ hpj)
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_univ _).trans (by simp)
  have hℓX_const : ∀ i : Fin P.length, i ∉ I_X → ℓX i = MvPolynomial.C P[i.val].const := by
    intro i hi
    have hnot : ∀ u : Fin nX, P[i.val].coeff (xyXIdx u) = 0 := fun u => by
      by_contra hne
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, u,
        (AffLinearForm.mem_varSupport _ _).mpr hne⟩)
    simp [ℓX, hnot]
  -- Spanning family: `{ ∏ i ∈ I_X \ B, ℓX i | B ⊆ I_X, B.card ≤ k }`.
  let smallSubs : Finset (Finset (Fin P.length)) := I_X.powerset.filter fun B => B.card ≤ k
  let genPoly (B : Finset (Fin P.length)) : MvPolynomial (Fin nX) F := ∏ i ∈ I_X \ B, ℓX i
  have hsub : skewedPDSubspace F nX nY k (prodGatePoly P) ≤
      Submodule.span F (Set.image genPoly (smallSubs : Set (Finset (Fin P.length)))) := by
    rw [skewedPDSubspace, Submodule.span_le]
    rintro _ ⟨T, hT, rfl⟩
    dsimp only
    have hTcard : T.card = k := (Finset.mem_filter.mp hT).2
    have hprodP : prodGatePoly P = ∏ i : Fin P.length, (embedX F nX nY (ℓX i) + ℓY i) := by
      unfold prodGatePoly
      rw [← List.ofFn_getElem_eq_map P AffLinearForm.toMvPoly, List.prod_ofFn]
      exact Finset.prod_congr rfl fun i _ => hdecomp i
    rw [hprodP, Finset.prod_add (fun i => embedX F nX nY (ℓX i)) ℓY Finset.univ, map_sum]
    refine Submodule.sum_mem _ fun A hA => ?_
    rw [← map_prod (embedX F nX nY), skewedPDeriv_embedX_mul]
    obtain ⟨c, hc_eq, hc_zero⟩ :=
      skewedPDeriv_prod_linearY F (Finset.univ \ A) (fun i j => P[i.val].coeff (xyYIdx j)) T
    rw [hc_eq]
    by_cases hcard_eq : (Finset.univ \ A).card = T.card
    · let B : Finset (Fin P.length) := I_X ∩ (Finset.univ \ A)
      have hB_mem : B ∈ smallSubs := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_left, ?_⟩
        exact (Finset.card_le_card Finset.inter_subset_right).trans (by omega)
      have hA_split : A = (I_X \ B) ∪ (A \ I_X) := by
        ext i; simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ,
          true_and]; tauto
      have hdisj : Disjoint (I_X \ B) (A \ I_X) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
      rw [hA_split, Finset.prod_union hdisj]
      have hconst_prod : (∏ i ∈ A \ I_X, ℓX i) =
          MvPolynomial.C (∏ i ∈ A \ I_X, P[i.val].const) := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun i hi => hℓX_const i (Finset.mem_sdiff.mp hi).2
      rw [hconst_prod, mul_assoc, ← map_mul, mul_comm, MvPolynomial.C_mul']
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_image_of_mem genPoly hB_mem))
    · rw [hc_zero hcard_eq, map_zero, mul_zero]
      exact Submodule.zero_mem _
  -- Bound `finrank` by `smallSubs.card ≤ (k + 1) * Nat.choose nX k`.
  have hfin_le : skewedPDDim F nX nY k (prodGatePoly P) ≤ smallSubs.card := by
    have : Module.Finite F
        (Submodule.span F (Set.image genPoly (smallSubs : Set (Finset (Fin P.length))))) :=
      FiniteDimensional.span_of_finite F ((Finset.finite_toSet _).image _)
    have h1 := Submodule.finrank_mono hsub
    have h2 : Module.finrank F
        (Submodule.span F (Set.image genPoly (smallSubs : Set (Finset (Fin P.length))))) ≤
        smallSubs.card := by
      have hrange : Set.image genPoly (smallSubs : Set (Finset (Fin P.length))) =
          Set.range (fun b : smallSubs => genPoly b.val) := by
        ext p; simp
      rw [hrange]
      exact (finrank_range_le_card (fun b : smallSubs => genPoly b.val)).trans (by simp)
    exact h1.trans h2
  -- Bound `smallSubs.card = ∑ r ≤ k, choose I_X.card r ≤ (k + 1) * choose nX k`.
  have hchoose_mono : ∀ r m : Nat, r ≤ m → m ≤ nX / 2 → Nat.choose nX r ≤ Nat.choose nX m := by
    intro r m hrm hm
    induction m, hrm using Nat.le_induction with
    | base => exact le_rfl
    | succ m' hrm' ih =>
        have hstep : Nat.choose nX m' ≤ Nat.choose nX (m' + 1) := by
          have hmul := Nat.choose_succ_right_eq nX m'
          have hge : m' + 1 ≤ nX - m' := by omega
          have h1' : Nat.choose nX m' * (m' + 1) ≤ Nat.choose nX m' * (nX - m') :=
            Nat.mul_le_mul_left _ hge
          rw [mul_comm (Nat.choose nX (m' + 1))] at hmul
          nlinarith
        exact (ih (by omega)).trans hstep
  have hsmall_le : smallSubs.card ≤ (k + 1) * Nat.choose nX k := by
    have hbi : smallSubs = (Finset.range (k + 1)).biUnion fun r => I_X.powersetCard r := by
      ext B
      simp only [smallSubs, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hsubB, hleB⟩; exact ⟨B.card, by omega, hsubB, rfl⟩
      · rintro ⟨r, hr, hsubB, rfl⟩; exact ⟨hsubB, by omega⟩
    rw [hbi]
    calc ((Finset.range (k + 1)).biUnion fun r => I_X.powersetCard r).card
        ≤ ∑ r ∈ Finset.range (k + 1), (I_X.powersetCard r).card := Finset.card_biUnion_le
      _ = ∑ r ∈ Finset.range (k + 1), Nat.choose I_X.card r := by
          simp_rw [Finset.card_powersetCard]
      _ ≤ ∑ _r ∈ Finset.range (k + 1), Nat.choose nX k := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hrle : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          exact (Nat.choose_le_choose r hIX_card).trans (hchoose_mono r k hrle hk)
      _ = (k + 1) * Nat.choose nX k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact hfin_le.trans hsmall_le

/-- **KNS Lemma 26 (`kns16_lemma26_multilinear_sps_skewedPDDim_le`):**
For every field `[Field F]`, every multilinear `ΣΠΣ` circuit `C` in `nX + nY` variables, and every
`k ≤ nX / 2`, `PD_{Y, k}(C) ≤ C.topFanIn * (k + 1) * Nat.choose nX k`. -/
theorem kns16_lemma26_multilinear_sps_skewedPDDim_le (F : Type) [Field F] {nX nY k : Nat}
    (hk : k ≤ nX / 2) (C : Depth3SPSCircuit F (nX + nY)) (hml : IsMultilinearSPS C) :
    skewedPDDim F nX nY k C.toMvPoly ≤ C.topFanIn * (k + 1) * Nat.choose nX k := by
  unfold Depth3SPSCircuit.toMvPoly Depth3SPSCircuit.topFanIn
  refine (skewedPDDim_list_sum_le F _).trans ?_
  rw [List.map_map]
  have hbound : ∀ (gs : List (List (AffLinearForm F (nX + nY)))),
      (∀ P ∈ gs, IsMultilinearGate P) →
      (gs.map (skewedPDDim F nX nY k ∘ prodGatePoly)).sum ≤
        gs.length * (k + 1) * Nat.choose nX k := by
    intro gs
    induction gs with
    | nil => intro _; simp
    | cons P gs ih =>
        intro hP
        simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
        have h1 := skewedPDDim_multilinear_gate_le F hk P (hP P List.mem_cons_self)
        have h2 := ih fun Q hQ => hP Q (List.mem_cons_of_mem P hQ)
        have hadd : (gs.length + 1) * (k + 1) * Nat.choose nX k =
            (k + 1) * Nat.choose nX k + gs.length * (k + 1) * Nat.choose nX k := by ring
        omega
  exact hbound C.gates hml

end SkewedPartialDerivatives

/-! ## Section 2: `IMM_{n, d}`, Simple Projection `f(X, Y)`, & Claims 24–25 -/

section IMMAndProjection

/-- Flattened variable index `(layer, row, col)` inside `Fin (d * (n * n))` for `IMM_{n, d}`. -/
def immVarIdx {n d : Nat} (layer : Fin d) (u v : Fin n) : Fin (d * (n * n)) :=
  ⟨layer.val * (n * n) + u.val * n + v.val, by
    have hl : layer.val + 1 ≤ d := layer.isLt
    have hu : u.val + 1 ≤ n := u.isLt
    have hv : v.val < n := v.isLt
    have hinner : u.val * n + v.val < n * n := by
      calc u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left hv _
        _ = (u.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hu
    calc layer.val * (n * n) + u.val * n + v.val
        = layer.val * (n * n) + (u.val * n + v.val) := by ring
      _ < layer.val * (n * n) + n * n := Nat.add_lt_add_left hinner _
      _ = (layer.val + 1) * (n * n) := by ring
      _ ≤ d * (n * n) := Nat.mul_le_mul_right (n * n) hl⟩

/-- Generic `n × n` matrix of formal variables at layer `layer : Fin d`. -/
noncomputable def immLayerMat (F : Type) [CommSemiring F] {n d : Nat} (layer : Fin d) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (d * (n * n))) F) :=
  Matrix.of fun u v => MvPolynomial.X (immVarIdx layer u v)

/-- **Iterated Matrix Multiplication Polynomial (`immPoly F n d`):**
The `(0, 0)`-entry of the `d`-fold product of `n × n` generic variable matrices
`M_0 · M_1 · ... · M_{d-1}` (with `n ≥ 1`). -/
noncomputable def immPoly (F : Type) [CommRing F] (n d : Nat) (hn : 0 < n) :
    MvPolynomial (Fin (d * (n * n))) F :=
  (prodMatList ((List.finRange d).map (immLayerMat F (n := n) (d := d)))) ⟨0, hn⟩ ⟨0, hn⟩

/-- Index of `X`-variable `x^{(4 * i + slot)}_u` inside `Fin (4 * n * k)` (`slot : Fin 4`). -/
def projXIdx {n k : Nat} (i : Fin k) (slot : Fin 4) (u : Fin n) : Fin (4 * n * k) :=
  ⟨(i.val * 4 + slot.val) * n + u.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    have hs : slot.val + 1 ≤ 4 := slot.isLt
    have hu : u.val < n := u.isLt
    calc (i.val * 4 + slot.val) * n + u.val
        < (i.val * 4 + slot.val) * n + n := Nat.add_lt_add_left hu _
      _ = (i.val * 4 + slot.val + 1) * n := by ring
      _ ≤ (i.val * 4 + 4) * n := Nat.mul_le_mul_right n (by omega)
      _ = (i.val + 1) * (4 * n) := by ring
      _ ≤ k * (4 * n) := Nat.mul_le_mul_right (4 * n) hi
      _ = 4 * n * k := by ring⟩

/-- Index of `Y`-variable `y^{(i)}_{u, v}` inside `Fin (n * n * k)`. -/
def projYIdx {n k : Nat} (i : Fin k) (u v : Fin n) : Fin (n * n * k) :=
  ⟨i.val * (n * n) + u.val * n + v.val, by
    have hi : i.val + 1 ≤ k := i.isLt
    have hu : u.val + 1 ≤ n := u.isLt
    have hv : v.val < n := v.isLt
    have hinner : u.val * n + v.val < n * n := by
      calc u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left hv _
        _ = (u.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hu
    calc i.val * (n * n) + u.val * n + v.val
        = i.val * (n * n) + (u.val * n + v.val) := by ring
      _ < i.val * (n * n) + n * n := Nat.add_lt_add_left hinner _
      _ = (i.val + 1) * (n * n) := by ring
      _ ≤ k * (n * n) := Nat.mul_le_mul_right (n * n) hi
      _ = n * n * k := by ring⟩

/-- `projXIdx` is injective in `(i, s, u)`. -/
theorem projXIdx_inj {n k : Nat} {i₁ i₂ : Fin k} {s₁ s₂ : Fin 4} {u₁ u₂ : Fin n}
    (h : projXIdx i₁ s₁ u₁ = projXIdx i₂ s₂ u₂) : i₁ = i₂ ∧ s₁ = s₂ ∧ u₁ = u₂ := by
  have hv := Fin.mk.inj h
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by have := u₁.isLt; omega
  have hu : u₁.val = u₂.val := by
    have hmod := congrArg (· % n) hv
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₁.isLt, Nat.mod_eq_of_lt u₂.isLt] at hmod
    exact hmod
  have hdiv : i₁.val * 4 + s₁.val = i₂.val * 4 + s₂.val := by
    have hq := congrArg (· / n) hv
    rw [mul_comm (i₁.val * 4 + s₁.val) n, mul_comm (i₂.val * 4 + s₂.val) n,
      Nat.mul_add_div hn, Nat.mul_add_div hn, Nat.div_eq_of_lt u₁.isLt, Nat.div_eq_of_lt u₂.isLt] at hq
    omega
  exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext hu⟩

/-- `projYIdx` is injective in `(i, u, v)`. -/
theorem projYIdx_inj {n k : Nat} {i₁ i₂ : Fin k} {u₁ u₂ v₁ v₂ : Fin n}
    (h : projYIdx i₁ u₁ v₁ = projYIdx i₂ u₂ v₂) : i₁ = i₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have hv := Fin.mk.inj h
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by have := u₁.isLt; omega
  have hv_eq : v₁.val = v₂.val := by
    have h1 : (i₁.val * (n * n) + u₁.val * n + v₁.val) % n = v₁.val := by
      rw [show i₁.val * (n * n) + u₁.val * n + v₁.val = (i₁.val * n + u₁.val) * n + v₁.val by ring,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v₁.isLt]
    have h2 : (i₂.val * (n * n) + u₂.val * n + v₂.val) % n = v₂.val := by
      rw [show i₂.val * (n * n) + u₂.val * n + v₂.val = (i₂.val * n + u₂.val) * n + v₂.val by ring,
        Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v₂.isLt]
    rw [← h1, hv, h2]
  have hu_all : i₁.val * n + u₁.val = i₂.val * n + u₂.val := by
    have h1 : (i₁.val * (n * n) + u₁.val * n + v₁.val) / n = i₁.val * n + u₁.val := by
      rw [show i₁.val * (n * n) + u₁.val * n + v₁.val = n * (i₁.val * n + u₁.val) + v₁.val by ring,
        Nat.mul_add_div hn, Nat.div_eq_of_lt v₁.isLt, add_zero]
    have h2 : (i₂.val * (n * n) + u₂.val * n + v₂.val) / n = i₂.val * n + u₂.val := by
      rw [show i₂.val * (n * n) + u₂.val * n + v₂.val = n * (i₂.val * n + u₂.val) + v₂.val by ring,
        Nat.mul_add_div hn, Nat.div_eq_of_lt v₂.isLt, add_zero]
    rw [← h1, hv, h2]
  have hu_eq : u₁.val = u₂.val := by
    have hmod := congrArg (· % n) hu_all
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₁.isLt, Nat.mod_eq_of_lt u₂.isLt] at hmod
    exact hmod
  have hi_eq : i₁.val = i₂.val := by
    have hq := congrArg (· / n) hu_all
    rw [mul_comm i₁.val n, mul_comm i₂.val n, Nat.mul_add_div hn, Nat.mul_add_div hn,
      Nat.div_eq_of_lt u₁.isLt, Nat.div_eq_of_lt u₂.isLt] at hq
    omega
  exact ⟨Fin.ext hi_eq, Fin.ext hu_eq, Fin.ext hv_eq⟩

/-- Single block polynomial
`B_i(X, Y) = ∑_{u, v : Fin n} x^{(4i)}_u x^{(4i+1)}_u y^{(i)}_{u,v} x^{(4i+2)}_v x^{(4i+3)}_v`. -/
noncomputable def immProjBlock (F : Type) [CommSemiring F] {n k : Nat} (i : Fin k) :
    MvPolynomial (Fin (4 * n * k + n * n * k)) F :=
  ∑ u : Fin n, ∑ v : Fin n,
    MvPolynomial.X (xyXIdx (projXIdx i 0 u)) *
    MvPolynomial.X (xyXIdx (projXIdx i 1 u)) *
    MvPolynomial.X (xyYIdx (projYIdx i u v)) *
    MvPolynomial.X (xyXIdx (projXIdx i 2 v)) *
    MvPolynomial.X (xyXIdx (projXIdx i 3 v))

/-- **KNS Skewed `IMM` Projection Polynomial (`immProjPoly F n k`):**
`f(X, Y) = ∏_{i : Fin k} ∑_{u, v : Fin n} x^{(4i)}_u x^{(4i+1)}_u y^{(i)}_{u,v} x^{(4i+2)}_v x^{(4i+3)}_v`
over `4 * n * k` `X`-variables and `n * n * k` `Y`-variables. -/
noncomputable def immProjPoly (F : Type) [CommSemiring F] (n k : Nat) :
    MvPolynomial (Fin (4 * n * k + n * n * k)) F :=
  ∏ i : Fin k, immProjBlock F i

/-- Explicit per-layer projected `n × n` matrix entry map `immProjLayerEntry n k l u v` defining
the simple projection from `IMM_{n, 6*k - 1}` onto `immProjPoly F n k`. -/
def immProjLayerEntry (F : Type) [Zero F] [One F] (n k : Nat) (l : Fin (6 * k - 1)) (u v : Fin n) :
    F ⊕ Fin (4 * n * k + n * n * k) :=
  let blk : Nat := l.val / 6
  let rem : Nat := l.val % 6
  if hblk : blk < k then
    let i : Fin k := ⟨blk, hblk⟩
    match rem with
    | 0 =>
        if blk = 0 then
          if u.val = 0 then Sum.inr (xyXIdx (projXIdx i 0 v)) else Sum.inl 0
        else
          if u = v then Sum.inr (xyXIdx (projXIdx i 0 u)) else Sum.inl 0
    | 1 => if u = v then Sum.inr (xyXIdx (projXIdx i 1 u)) else Sum.inl 0
    | 2 => Sum.inr (xyYIdx (projYIdx i u v))
    | 3 => if u = v then Sum.inr (xyXIdx (projXIdx i 2 u)) else Sum.inl 0
    | 4 =>
        if blk + 1 = k then
          if v.val = 0 then Sum.inr (xyXIdx (projXIdx i 3 u)) else Sum.inl 0
        else
          if u = v then Sum.inr (xyXIdx (projXIdx i 3 u)) else Sum.inl 0
    | _ => Sum.inl 1
  else Sum.inl 0

-- Every variable output of `immProjLayerEntry` uniquely determines `(l, u, v)`.
private theorem immProjLayerEntry_var_inj (F : Type) [Zero F] [One F] {n k : Nat}
    {l₁ l₂ : Fin (6 * k - 1)} {u₁ v₁ u₂ v₂ : Fin n} {z : Fin (4 * n * k + n * n * k)}
    (h1 : immProjLayerEntry F n k l₁ u₁ v₁ = Sum.inr z)
    (h2 : immProjLayerEntry F n k l₂ u₂ v₂ = Sum.inr z) :
    l₁ = l₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  -- Decode the unique `(l, u, v)` directly from `z`.
  have hdec : ∀ (l : Fin (6 * k - 1)) (u v : Fin n),
      immProjLayerEntry F n k l u v = Sum.inr z →
      (∃ (i : Fin k) (s : Fin 4) (w : Fin n), z = xyXIdx (projXIdx i s w) ∧
        l.val / 6 = i.val ∧
        ((s.val = 0 ∧ l.val % 6 = 0 ∧
            ((i.val = 0 ∧ u.val = 0 ∧ v = w) ∨ (i.val ≠ 0 ∧ u = w ∧ v = w))) ∨
         (s.val = 1 ∧ l.val % 6 = 1 ∧ u = w ∧ v = w) ∨
         (s.val = 2 ∧ l.val % 6 = 3 ∧ u = w ∧ v = w) ∨
         (s.val = 3 ∧ l.val % 6 = 4 ∧
            ((i.val + 1 = k ∧ u = w ∧ v.val = 0) ∨ (i.val + 1 ≠ k ∧ u = w ∧ v = w))))) ∨
      (∃ (i : Fin k), z = xyYIdx (projYIdx i u v) ∧ l.val / 6 = i.val ∧ l.val % 6 = 2) := by
    intro l u v hl
    unfold immProjLayerEntry at hl
    have hb : l.val / 6 < k := by omega
    simp only [hb, ↓reduceDIte] at hl
    have hr : l.val % 6 = 0 ∨ l.val % 6 = 1 ∨ l.val % 6 = 2 ∨ l.val % 6 = 3 ∨
        l.val % 6 = 4 ∨ l.val % 6 = 5 := by omega
    rcases hr with hr | hr | hr | hr | hr | hr
    · simp only [hr] at hl
      split_ifs at hl with h0 hu hEq
      · exact Or.inl ⟨⟨l.val / 6, hb⟩, 0, v, (Sum.inr.inj hl).symm, rfl,
          Or.inl ⟨rfl, hr, Or.inl ⟨h0, hu, rfl⟩⟩⟩
      · exact Or.inl ⟨⟨l.val / 6, hb⟩, 0, u, (Sum.inr.inj hl).symm, rfl,
          Or.inl ⟨rfl, hr, Or.inr ⟨h0, rfl, hEq.symm⟩⟩⟩
    · simp only [hr] at hl
      split_ifs at hl with hEq
      exact Or.inl ⟨⟨l.val / 6, hb⟩, 1, u, (Sum.inr.inj hl).symm, rfl,
        Or.inr (Or.inl ⟨rfl, hr, rfl, hEq.symm⟩)⟩
    · simp only [hr] at hl
      exact Or.inr ⟨⟨l.val / 6, hb⟩, (Sum.inr.inj hl).symm, rfl, hr⟩
    · simp only [hr] at hl
      split_ifs at hl with hEq
      exact Or.inl ⟨⟨l.val / 6, hb⟩, 2, u, (Sum.inr.inj hl).symm, rfl,
        Or.inr (Or.inr (Or.inl ⟨rfl, hr, rfl, hEq.symm⟩))⟩
    · simp only [hr] at hl
      split_ifs at hl with hlast hv hEq
      · exact Or.inl ⟨⟨l.val / 6, hb⟩, 3, u, (Sum.inr.inj hl).symm, rfl,
          Or.inr (Or.inr (Or.inr ⟨rfl, hr, Or.inl ⟨hlast, rfl, hv⟩⟩))⟩
      · exact Or.inl ⟨⟨l.val / 6, hb⟩, 3, u, (Sum.inr.inj hl).symm, rfl,
          Or.inr (Or.inr (Or.inr ⟨rfl, hr, Or.inr ⟨hlast, rfl, hEq.symm⟩⟩))⟩
    · simp only [hr] at hl; cases hl
  rcases hdec l₁ u₁ v₁ h1 with ⟨i₁, s₁, w₁, hz1, hd1, hs1⟩ | ⟨i₁, hz1, hd1, hm1⟩ <;>
  rcases hdec l₂ u₂ v₂ h2 with ⟨i₂, s₂, w₂, hz2, hd2, hs2⟩ | ⟨i₂, hz2, hd2, hm2⟩
  · obtain ⟨rfl, rfl, rfl⟩ := projXIdx_inj (xyXIdx_inj (hz1.symm.trans hz2))
    rcases hs1 with ⟨hs1v, hm1, h01⟩ | ⟨hs1v, hm1, rfl, rfl⟩ | ⟨hs1v, hm1, rfl, rfl⟩ | ⟨hs1v, hm1, h41⟩ <;>
    rcases hs2 with ⟨hs2v, hm2, h02⟩ | ⟨hs2v, hm2, rfl, rfl⟩ | ⟨hs2v, hm2, rfl, rfl⟩ | ⟨hs2v, hm2, h42⟩
    all_goals first | (exfalso; omega) | skip
    · have hl : l₁ = l₂ := Fin.ext (by omega)
      rcases h01 with ⟨hi, hu1, rfl⟩ | ⟨hi, rfl, rfl⟩ <;>
      rcases h02 with ⟨hi', hu2, rfl⟩ | ⟨hi', rfl, rfl⟩
      · exact ⟨hl, Fin.ext (by omega), rfl⟩
      · exact absurd hi hi'
      · exact absurd hi' hi
      · exact ⟨hl, rfl, rfl⟩
    · exact ⟨Fin.ext (by omega), rfl, rfl⟩
    · exact ⟨Fin.ext (by omega), rfl, rfl⟩
    · have hl : l₁ = l₂ := Fin.ext (by omega)
      rcases h41 with ⟨hi, rfl, hv1⟩ | ⟨hi, rfl, rfl⟩ <;>
      rcases h42 with ⟨hi', rfl, hv2⟩ | ⟨hi', rfl, rfl⟩
      · exact ⟨hl, rfl, Fin.ext (by omega)⟩
      · exact absurd hi hi'
      · exact absurd hi' hi
      · exact ⟨hl, rfl, rfl⟩
  · exact absurd (hz1.symm.trans hz2) (xyXIdx_ne_xyYIdx _ _)
  · exact absurd (hz2.symm.trans hz1) (xyXIdx_ne_xyYIdx _ _)
  · obtain ⟨rfl, rfl, rfl⟩ := projYIdx_inj (xyYIdx_inj (hz1.symm.trans hz2))
    exact ⟨Fin.ext (by omega), rfl, rfl⟩

/-- Explicit `SimpleProjection` mapping `IMM_{n, 6 * k - 1}` onto `immProjPoly F n k`. -/
def immSimpleProj (F : Type) [Zero F] [One F] (n k : Nat) (hn : 0 < n) (_hk : 0 < k) :
    SimpleProjection F ((6 * k - 1) * (n * n)) (4 * n * k + n * n * k) where
  mapVar w :=
    let nn : Nat := n * n
    have hnn : 0 < nn := Nat.mul_pos hn hn
    let l : Nat := w.val / nn
    let rem : Nat := w.val % nn
    have hl : l < 6 * k - 1 := by
      have hw := w.isLt
      exact Nat.div_lt_of_lt_mul (by simpa [nn, mul_comm] using hw)
    have hu : rem / n < n := Nat.div_lt_of_lt_mul (by simpa [nn] using Nat.mod_lt w.val hnn)
    immProjLayerEntry F n k ⟨l, hl⟩ ⟨rem / n, hu⟩ ⟨rem % n, Nat.mod_lt rem hn⟩
  var_inj w₁ w₂ z h1 h2 := by
    have hnn : 0 < n * n := Nat.mul_pos hn hn
    obtain ⟨hl, hu, hv⟩ := immProjLayerEntry_var_inj F h1 h2
    have hld := congrArg Fin.val hl; dsimp at hld
    have hud := congrArg Fin.val hu; dsimp at hud
    have hvd := congrArg Fin.val hv; dsimp at hvd
    have hrem : w₁.val % (n * n) = w₂.val % (n * n) := by
      have h1' := Nat.div_add_mod (w₁.val % (n * n)) n
      have h2' := Nat.div_add_mod (w₂.val % (n * n)) n
      nlinarith
    have hw1 := Nat.div_add_mod w₁.val (n * n)
    have hw2 := Nat.div_add_mod w₂.val (n * n)
    exact Fin.ext (by nlinarith)

-- Helper: evaluate a projected `immLayerMat` entry under `immSimpleProj`.
private noncomputable def entryToPoly (F : Type) [CommSemiring F] {m : Nat} :
    F ⊕ Fin m → MvPolynomial (Fin m) F
  | Sum.inl c => MvPolynomial.C c
  | Sum.inr w => MvPolynomial.X w

private theorem immSimpleProj_immVarIdx (F : Type) [CommRing F] {n k : Nat} (hn : 0 < n)
    (hk : 0 < k) (l : Fin (6 * k - 1)) (u v : Fin n) :
    (immSimpleProj F n k hn hk).toAlgHom (MvPolynomial.X (immVarIdx l u v)) =
      entryToPoly F (immProjLayerEntry F n k l u v) := by
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  have hinner : u.val * n + v.val < n * n := by
    have hu : u.val + 1 ≤ n := u.isLt
    calc u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left v.isLt _
      _ = (u.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n hu
  have hval : (immVarIdx l u v).val = l.val * (n * n) + (u.val * n + v.val) := by
    dsimp [immVarIdx]; ring
  have hdiv : (immVarIdx l u v).val / (n * n) = l.val := by
    rw [hval, mul_comm l.val (n * n), Nat.mul_add_div hnn, Nat.div_eq_of_lt hinner, add_zero]
  have hmod : (immVarIdx l u v).val % (n * n) = u.val * n + v.val := by
    rw [hval, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hinner]
  have hdu : (u.val * n + v.val) / n = u.val := by
    rw [mul_comm u.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt, add_zero]
  have hmv : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.isLt]
  unfold SimpleProjection.toAlgHom immSimpleProj
  simp only [MvPolynomial.aeval_X]
  have hidx_eq : immProjLayerEntry F n k ⟨(immVarIdx l u v).val / (n * n), by rw [hdiv]; exact l.isLt⟩
      ⟨((immVarIdx l u v).val % (n * n)) / n, by rw [hmod, hdu]; exact u.isLt⟩
      ⟨((immVarIdx l u v).val % (n * n)) % n, by rw [hmod, hmv]; exact v.isLt⟩ =
      immProjLayerEntry F n k l u v := by
    congr 1 <;> exact Fin.ext (by simp [hdiv, hmod, hdu, hmv])
  rw [hidx_eq]
  cases immProjLayerEntry F n k l u v <;> rfl

/-- **KNS Claim 24 (`kns16_claim24_immProj_simpleProj`):**
Over every commutative ring `F`, `immProjPoly F n k` is the exact image of `immPoly F n (6 * k - 1)`
under the simple projection `immSimpleProj F n k`; consequently, any multilinear `ΣΠΣ` circuit
computing `immPoly F n (6 * k - 1)` yields a multilinear `ΣΠΣ` circuit of the exact same top fan-in
computing `immProjPoly F n k`. -/
theorem kns16_claim24_immProj_simpleProj (F : Type) [CommRing F] {n k : Nat}
    (hn : 0 < n) (hk : 0 < k) :
    (immSimpleProj F n k hn hk).toAlgHom (immPoly F n (6 * k - 1) hn) = immProjPoly F n k := by
  let R := MvPolynomial (Fin (4 * n * k + n * n * k)) F
  let φ := (immSimpleProj F n k hn hk).toAlgHom
  let M (l : Fin (6 * k - 1)) : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun u v => entryToPoly F (immProjLayerEntry F n k l u v)
  -- Applying `φ` entrywise commutes with `prodMatList`.
  have hmap_prod : ∀ ms : List (Matrix (Fin n) (Fin n) (MvPolynomial (Fin ((6 * k - 1) * (n * n))) F)),
      (prodMatList ms).map (⇑φ) = prodMatList (ms.map (Matrix.map · (⇑φ))) := by
    intro ms
    induction ms with
    | nil =>
        apply Matrix.ext; intro i j; by_cases h : i = j <;> simp [prodMatList, h]
    | cons A rest ih =>
        simp only [prodMatList, List.map_cons, ← ih]
        apply Matrix.ext; intro i j
        simp [Matrix.mul_apply, map_sum, map_mul]
  have hlayer_map : ∀ l : Fin (6 * k - 1), (immLayerMat F (n := n) (d := 6 * k - 1) l).map φ = M l := by
    intro l; apply Matrix.ext; intro u v
    exact immSimpleProj_immVarIdx F hn hk l u v
  have himm_eq : φ (immPoly F n (6 * k - 1) hn) =
      (prodMatList ((List.finRange (6 * k - 1)).map M)) ⟨0, hn⟩ ⟨0, hn⟩ := by
    unfold immPoly
    have h1 := congrArg (fun A : Matrix (Fin n) (Fin n) R => A ⟨0, hn⟩ ⟨0, hn⟩)
      (hmap_prod ((List.finRange (6 * k - 1)).map (immLayerMat F (n := n) (d := 6 * k - 1))))
    simp only [Matrix.map_apply, List.map_map] at h1
    rw [h1]
    exact congrArg (fun A : Matrix (Fin n) (Fin n) R => A ⟨0, hn⟩ ⟨0, hn⟩)
      (congrArg prodMatList (List.map_congr_left fun l _ => hlayer_map l))
  rw [himm_eq]
  -- Helper: evaluate a 5-matrix block `i` starting from a row vector `row`.
  have hblock5 : ∀ (i : Fin k) (r0 : R),
      let rIn : Fin n → R := fun _ => r0
      let B0 := M ⟨6 * i.val, by omega⟩
      let B1 := M ⟨6 * i.val + 1, by omega⟩
      let B2 := M ⟨6 * i.val + 2, by omega⟩
      let B3 := M ⟨6 * i.val + 3, by omega⟩
      let B4 := M ⟨6 * i.val + 4, by omega⟩
      (if hi0 : i.val = 0 then (fun u : Fin n => if u.val = 0 then r0 else 0) else rIn) ᵥ*
        (B0 * B1 * B2 * B3 * B4) =
      if hiL : i.val + 1 = k then
        fun v : Fin n => if v.val = 0 then r0 * immProjBlock F i else 0
      else
        fun v : Fin n => r0 * ∑ u : Fin n,
          MvPolynomial.X (xyXIdx (projXIdx i 0 u)) * MvPolynomial.X (xyXIdx (projXIdx i 1 u)) *
          MvPolynomial.X (xyYIdx (projYIdx i u v)) * MvPolynomial.X (xyXIdx (projXIdx i 2 v)) *
          MvPolynomial.X (xyXIdx (projXIdx i 3 v)) := by
    intro i r0 rIn B0 B1 B2 B3 B4
    have hdiv0 : (6 * i.val) / 6 = i.val := by omega
    have hmod0 : (6 * i.val) % 6 = 0 := by omega
    have hdiv1 : (6 * i.val + 1) / 6 = i.val := by omega
    have hmod1 : (6 * i.val + 1) % 6 = 1 := by omega
    have hdiv2 : (6 * i.val + 2) / 6 = i.val := by omega
    have hmod2 : (6 * i.val + 2) % 6 = 2 := by omega
    have hdiv3 : (6 * i.val + 3) / 6 = i.val := by omega
    have hmod3 : (6 * i.val + 3) % 6 = 3 := by omega
    have hdiv4 : (6 * i.val + 4) / 6 = i.val := by omega
    have hmod4 : (6 * i.val + 4) % 6 = 4 := by omega
    -- Compute step-by-step via `← Matrix.vecMul_vecMul`.
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul]
    have hs0 : (if hi0 : i.val = 0 then (fun u : Fin n => if u.val = 0 then r0 else 0) else rIn) ᵥ* B0 =
        fun u : Fin n => r0 * MvPolynomial.X (xyXIdx (projXIdx i 0 u)) := by
      funext u; simp only [Matrix.vecMul, dotProduct, B0, M, Matrix.of_apply, immProjLayerEntry,
        hdiv0, hmod0, i.isLt, ↓reduceDIte, Fin.eta]
      by_cases hi0 : i.val = 0
      · simp only [hi0, ↓reduceDIte, ↓reduceIte]
        rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
        · simp [entryToPoly]
        · intro a _ hne; have : a.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · simp only [hi0, ↓reduceDIte, ↓reduceIte, rIn]
        rw [Finset.sum_eq_single u]
        · simp [entryToPoly]
        · intro a _ hne; simp [hne, entryToPoly]
        · intro hnot; exact absurd (Finset.mem_univ u) hnot
    have hs1 : (fun u : Fin n => r0 * MvPolynomial.X (xyXIdx (projXIdx i 0 u))) ᵥ* B1 =
        fun u : Fin n => r0 * MvPolynomial.X (xyXIdx (projXIdx i 0 u)) *
          MvPolynomial.X (xyXIdx (projXIdx i 1 u)) := by
      funext u; simp only [Matrix.vecMul, dotProduct, B1, M, Matrix.of_apply, immProjLayerEntry,
        hdiv1, hmod1, i.isLt, ↓reduceDIte, Fin.eta]
      rw [Finset.sum_eq_single u]
      · simp [entryToPoly]
      · intro a _ hne; simp [hne, entryToPoly]
      · intro hnot; exact absurd (Finset.mem_univ u) hnot
    have hs2 : (fun u : Fin n => r0 * MvPolynomial.X (xyXIdx (projXIdx i 0 u)) *
          MvPolynomial.X (xyXIdx (projXIdx i 1 u))) ᵥ* B2 =
        fun v : Fin n => ∑ u : Fin n, r0 * MvPolynomial.X (xyXIdx (projXIdx i 0 u)) *
          MvPolynomial.X (xyXIdx (projXIdx i 1 u)) * MvPolynomial.X (xyYIdx (projYIdx i u v)) := by
      funext v; simp only [Matrix.vecMul, dotProduct, B2, M, Matrix.of_apply, immProjLayerEntry,
        hdiv2, hmod2, i.isLt, ↓reduceDIte, Fin.eta, entryToPoly]
    have hs3 : (fun v : Fin n => ∑ u : Fin n, r0 * MvPolynomial.X (xyXIdx (projXIdx i 0 u)) *
          MvPolynomial.X (xyXIdx (projXIdx i 1 u)) * MvPolynomial.X (xyYIdx (projYIdx i u v))) ᵥ* B3 =
        fun v : Fin n => ∑ u : Fin n, r0 * MvPolynomial.X (xyXIdx (projXIdx i 0 u)) *
          MvPolynomial.X (xyXIdx (projXIdx i 1 u)) * MvPolynomial.X (xyYIdx (projYIdx i u v)) *
          MvPolynomial.X (xyXIdx (projXIdx i 2 v)) := by
      funext v; simp only [Matrix.vecMul, dotProduct, B3, M, Matrix.of_apply, immProjLayerEntry,
        hdiv3, hmod3, i.isLt, ↓reduceDIte, Fin.eta]
      rw [Finset.sum_eq_single v]
      · simp only [↓reduceIte, entryToPoly]
        exact Finset.sum_mul _ _ _
      · intro a _ hne; simp [hne, entryToPoly]
      · intro hnot; exact absurd (Finset.mem_univ v) hnot
    rw [hs0, hs1, hs2, hs3]
    funext v; simp only [Matrix.vecMul, dotProduct, B4, M, Matrix.of_apply, immProjLayerEntry,
      hdiv4, hmod4, i.isLt, ↓reduceDIte, Fin.eta]
    by_cases hiL : i.val + 1 = k
    · simp only [hiL, ↓reduceDIte, ↓reduceIte]
      by_cases hv0 : v.val = 0
      · simp only [hv0, ↓reduceIte, entryToPoly, immProjBlock]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      · simp [hv0, entryToPoly]
    · simp only [hiL, ↓reduceDIte, ↓reduceIte]
      rw [Finset.sum_eq_single v]
      · simp only [↓reduceIte, entryToPoly, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by ring
      · intro a _ hne; simp [hne, entryToPoly]
      · intro hnot; exact absurd (Finset.mem_univ v) hnot
  -- Induction on the number of completed blocks `t` (`1 ≤ t ≤ k`)!
  have hprefix : ∀ (t : Nat) (ht1 : 1 ≤ t) (htk : t ≤ k),
      (fun u : Fin n => if u.val = 0 then (1 : R) else 0) ᵥ*
        prodMatList (((List.finRange (6 * k - 1)).take (6 * t - 1)).map M) =
      if htL : t = k then
        fun v : Fin n => if v.val = 0 then
          ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < t), immProjBlock F i else 0
      else
        fun v : Fin n =>
          (∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < t - 1), immProjBlock F i) *
          ∑ u : Fin n,
            MvPolynomial.X (xyXIdx (projXIdx ⟨t - 1, by omega⟩ 0 u)) *
            MvPolynomial.X (xyXIdx (projXIdx ⟨t - 1, by omega⟩ 1 u)) *
            MvPolynomial.X (xyYIdx (projYIdx ⟨t - 1, by omega⟩ u v)) *
            MvPolynomial.X (xyXIdx (projXIdx ⟨t - 1, by omega⟩ 2 v)) *
            MvPolynomial.X (xyXIdx (projXIdx ⟨t - 1, by omega⟩ 3 v)) := by
    intro t
    induction t with
    | zero => intro ht1; omega
    | succ t' ih =>
        intro _ htk
        cases t' with
        | zero =>
            have htake5 : (List.finRange (6 * k - 1)).take 5 =
                [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩] := by
              apply List.ext_getElem
              · simp; omega
              · intro idx h1 h2
                have hlt : idx < 5 := by simp at h2; exact h2
                simp only [List.getElem_take, List.getElem_finRange]
                interval_cases idx <;> rfl
            have hstep := hblock5 ⟨0, hk⟩ (1 : R)
            have hmul5 : prodMatList (((List.finRange (6 * k - 1)).take 5).map M) =
                M ⟨0, by omega⟩ * M ⟨1, by omega⟩ * M ⟨2, by omega⟩ *
                  M ⟨3, by omega⟩ * M ⟨4, by omega⟩ := by
              rw [htake5]; simp [prodMatList, mul_assoc]
            rw [show 6 * 1 - 1 = 5 by omega, hmul5]
            have hstep' : (fun u : Fin n => if u.val = 0 then (1 : R) else 0) ᵥ*
                (M ⟨0, by omega⟩ * M ⟨1, by omega⟩ * M ⟨2, by omega⟩ *
                  M ⟨3, by omega⟩ * M ⟨4, by omega⟩) =
                if 1 = k then fun v : Fin n => if v.val = 0 then 1 * immProjBlock F ⟨0, hk⟩ else 0
                else fun v : Fin n => 1 * ∑ u : Fin n,
                  MvPolynomial.X (xyXIdx (projXIdx ⟨0, hk⟩ 0 u)) *
                  MvPolynomial.X (xyXIdx (projXIdx ⟨0, hk⟩ 1 u)) *
                  MvPolynomial.X (xyYIdx (projYIdx ⟨0, hk⟩ u v)) *
                  MvPolynomial.X (xyXIdx (projXIdx ⟨0, hk⟩ 2 v)) *
                  MvPolynomial.X (xyXIdx (projXIdx ⟨0, hk⟩ 3 v)) := by
              simpa using hstep
            rw [hstep']
            have h0f : (Finset.univ.filter fun i : Fin k => i.val < 0) = ∅ := by ext i; simp
            have h1f : (Finset.univ.filter fun i : Fin k => i.val < 1) = {⟨0, hk⟩} := by
              ext i; simp [Fin.ext_iff]
            split_ifs
            · rw [h1f]; simp
            · rw [h0f]; simp
        | succ m =>
            have ht'1 : 1 ≤ m + 1 := by omega
            have ht'k : m + 1 ≤ k := by omega
            have hne_k : m + 1 ≠ k := by omega
            have hprev := ih ht'1 ht'k
            simp only [hne_k, ↓reduceDIte] at hprev
            let curIdx : Fin k := ⟨m + 1, by omega⟩
            have hsplit_take : (List.finRange (6 * k - 1)).take (6 * (m + 2) - 1) =
                (List.finRange (6 * k - 1)).take (6 * (m + 1) - 1) ++
                  [⟨6 * (m + 1) - 1, by omega⟩, ⟨6 * (m + 1), by omega⟩,
                   ⟨6 * (m + 1) + 1, by omega⟩, ⟨6 * (m + 1) + 2, by omega⟩,
                   ⟨6 * (m + 1) + 3, by omega⟩, ⟨6 * (m + 1) + 4, by omega⟩] := by
              apply List.ext_getElem
              · simp; omega
              · intro idx h1 h2
                have hlt : idx < 6 * (m + 2) - 1 := by simp at h1; omega
                by_cases hleft : idx < 6 * (m + 1) - 1
                · rw [List.getElem_append_left (by simp; omega)]
                  simp [List.getElem_take]
                · rw [List.getElem_append_right (by simp; omega)]
                  have hsub_lt : idx - (6 * (m + 1) - 1) < 6 := by omega
                  simp only [List.getElem_take, List.getElem_finRange, List.length_take,
                    List.length_finRange, Nat.min_eq_left (by omega : 6 * (m + 1) - 1 ≤ 6 * k - 1)]
                  have hcases : idx - (6 * (m + 1) - 1) = 0 ∨ idx - (6 * (m + 1) - 1) = 1 ∨
                      idx - (6 * (m + 1) - 1) = 2 ∨ idx - (6 * (m + 1) - 1) = 3 ∨
                      idx - (6 * (m + 1) - 1) = 4 ∨ idx - (6 * (m + 1) - 1) = 5 := by omega
                  rcases hcases with hd | hd | hd | hd | hd | hd <;>
                    (simp only [hd]; exact Fin.ext (by dsimp; omega))
            rw [hsplit_take, List.map_append, prodMatList_append, ← Matrix.vecMul_vecMul, hprev]
            -- First multiply by the all-ones separator matrix `M (6*(m+1)-1)`!
            have hJ : M ⟨6 * (m + 1) - 1, by omega⟩ = Matrix.of fun _ _ => (1 : R) := by
              apply Matrix.ext; intro u v
              have hdiv : (6 * (m + 1) - 1) / 6 = m := by omega
              have hmod : (6 * (m + 1) - 1) % 6 = 5 := by omega
              simp [M, immProjLayerEntry, hdiv, hmod, show m < k by omega, entryToPoly]
            have hmul6 : prodMatList ([⟨6 * (m + 1) - 1, by omega⟩, ⟨6 * (m + 1), by omega⟩,
                ⟨6 * (m + 1) + 1, by omega⟩, ⟨6 * (m + 1) + 2, by omega⟩,
                ⟨6 * (m + 1) + 3, by omega⟩, ⟨6 * (m + 1) + 4, by omega⟩].map M) =
                M ⟨6 * (m + 1) - 1, by omega⟩ *
                  (M ⟨6 * curIdx.val, by omega⟩ * M ⟨6 * curIdx.val + 1, by omega⟩ *
                   M ⟨6 * curIdx.val + 2, by omega⟩ * M ⟨6 * curIdx.val + 3, by omega⟩ *
                   M ⟨6 * curIdx.val + 4, by omega⟩) := by
              simp [prodMatList, curIdx, mul_assoc]
            rw [hmul6, ← Matrix.vecMul_vecMul, hJ]
            let prevProd : R := ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m + 1), immProjBlock F i
            have hprev_eq : (fun v : Fin n =>
                (∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), immProjBlock F i) *
                  ∑ u : Fin n,
                    MvPolynomial.X (xyXIdx (projXIdx ⟨m, by omega⟩ 0 u)) *
                    MvPolynomial.X (xyXIdx (projXIdx ⟨m, by omega⟩ 1 u)) *
                    MvPolynomial.X (xyYIdx (projYIdx ⟨m, by omega⟩ u v)) *
                    MvPolynomial.X (xyXIdx (projXIdx ⟨m, by omega⟩ 2 v)) *
                    MvPolynomial.X (xyXIdx (projXIdx ⟨m, by omega⟩ 3 v))) ᵥ*
                Matrix.of (fun _ _ : Fin n => (1 : R)) = fun _ => prevProd := by
              funext _
              simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, mul_one, ← Finset.mul_sum]
              rw [Finset.sum_comm]
              have hfilt : (Finset.univ.filter fun i : Fin k => i.val < m + 1) =
                  insert ⟨m, by omega⟩ (Finset.univ.filter fun i : Fin k => i.val < m) := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.ext_iff]; omega
              have hnot : (⟨m, by omega⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k => i.val < m) := by
                simp
              dsimp only [prevProd]
              change (∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), immProjBlock F i) *
                immProjBlock F ⟨m, by omega⟩ =
                ∏ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m + 1), immProjBlock F i
              rw [hfilt, Finset.prod_insert hnot]
              exact mul_comm _ _
            simp only [Nat.add_sub_cancel]
            rw [hprev_eq]
            have hstep := hblock5 curIdx prevProd
            have hcur_ne0 : curIdx.val ≠ 0 := by simp [curIdx]
            simp only [hcur_ne0, ↓reduceDIte] at hstep
            rw [hstep]
            by_cases hL : m + 2 = k
            · have hL' : curIdx.val + 1 = k := hL
              simp only [hL, hL', ↓reduceDIte]
              funext v; split_ifs
              · have hfilt : (Finset.univ.filter fun i : Fin k => i.val < k) =
                    insert curIdx (Finset.univ.filter fun i : Fin k => i.val < m + 1) := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    curIdx, Fin.ext_iff]; omega
                have hnot : curIdx ∉ Finset.univ.filter (fun i : Fin k => i.val < m + 1) := by
                  simp [curIdx]
                rw [hfilt, Finset.prod_insert hnot]
                exact mul_comm _ _
              · rfl
            · have hL' : curIdx.val + 1 ≠ k := hL
              simp only [hL, hL', ↓reduceDIte]; rfl
  have hfinal := hprefix k hk le_rfl
  rw [List.take_of_length_le (by simp : (List.finRange (6 * k - 1)).length ≤ 6 * k - 1)] at hfinal
  simp only [↓reduceDIte] at hfinal
  have h00 := congrArg (fun f : Fin n → R => f ⟨0, hn⟩) hfinal
  have hfilt_all : (Finset.univ.filter fun i : Fin k => i.val < k) = Finset.univ := by
    ext i; simp
  rw [hfilt_all] at h00
  have hlhs : ((fun u : Fin n => if u.val = 0 then (1 : R) else 0) ᵥ*
      prodMatList ((List.finRange (6 * k - 1)).map M)) ⟨0, hn⟩ =
      (prodMatList ((List.finRange (6 * k - 1)).map M)) ⟨0, hn⟩ ⟨0, hn⟩ := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro a _ hne; have : a.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  simpa [hlhs, immProjPoly] using h00

/-- **KNS Claim 25 (`kns16_claim25_immProj_skewedPDDim_ge`):**
Over every field `[Field F]` and all `n, k : Nat`,
`n ^ (2 * k) ≤ skewedPDDim F (4 * n * k) (n * n * k) k (immProjPoly F n k)`. -/
theorem kns16_claim25_immProj_skewedPDDim_ge (F : Type) [Field F] (n k : Nat) :
    n ^ (2 * k) ≤ skewedPDDim F (4 * n * k) (n * n * k) k (immProjPoly F n k) := by
  classical
  let α := Fin k → Fin n × Fin n
  let Tof (f : α) : Finset (Fin (n * n * k)) := Finset.univ.image fun i : Fin k => projYIdx i (f i).1 (f i).2
  have hTof_card : ∀ f : α, (Tof f).card = k := fun f => by
    rw [Finset.card_image_of_injective _ (fun i₁ i₂ h => (projYIdx_inj h).1),
      Finset.card_univ, Fintype.card_fin]
  let monDeg (f : α) : Fin (4 * n * k) →₀ Nat :=
    ∑ i : Fin k,
      (Finsupp.single (projXIdx i 0 (f i).1) 1 + Finsupp.single (projXIdx i 1 (f i).1) 1 +
       Finsupp.single (projXIdx i 2 (f i).2) 1 + Finsupp.single (projXIdx i 3 (f i).2) 1)
  have hderiv_eq : ∀ f : α,
      skewedPDeriv F (4 * n * k) (n * n * k) (Tof f) (immProjPoly F n k) =
        MvPolynomial.monomial (monDeg f) (1 : F) := by
    intro f
    -- Expand `immProjPoly F n k = ∏ i : Fin k, ∑ uv : Fin n × Fin n, term i uv` via `Fintype.prod_sum`!
    have hexp : immProjPoly F n k =
        ∑ g : α, MvPolynomial.monomial (degCombineXY (monDeg g) (Tof g)) (1 : F) := by
      unfold immProjPoly immProjBlock
      have hpair : ∀ i : Fin k,
          (∑ u : Fin n, ∑ v : Fin n,
            (MvPolynomial.X (xyXIdx (projXIdx i 0 u)) * MvPolynomial.X (xyXIdx (projXIdx i 1 u)) *
             MvPolynomial.X (xyYIdx (projYIdx i u v)) * MvPolynomial.X (xyXIdx (projXIdx i 2 v)) *
             MvPolynomial.X (xyXIdx (projXIdx i 3 v)) : MvPolynomial (Fin (4 * n * k + n * n * k)) F)) =
          ∑ p : Fin n × Fin n,
            MvPolynomial.monomial
              (Finsupp.single (xyXIdx (projXIdx i 0 p.1)) 1 + Finsupp.single (xyXIdx (projXIdx i 1 p.1)) 1 +
               Finsupp.single (xyYIdx (projYIdx i p.1 p.2)) 1 +
               Finsupp.single (xyXIdx (projXIdx i 2 p.2)) 1 + Finsupp.single (xyXIdx (projXIdx i 3 p.2)) 1)
              (1 : F) := by
        intro i
        rw [← Fintype.sum_prod_type']
        refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
        simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      have hprod_mon : ∀ (s : Finset (Fin k)) (e : Fin k → (Fin (4 * n * k + n * n * k) →₀ Nat)),
          (∏ i ∈ s, MvPolynomial.monomial (e i) (1 : F)) = MvPolynomial.monomial (∑ i ∈ s, e i) 1 := by
        intro s e
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | @insert a t ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.monomial_mul_monomial, mul_one]
      simp_rw [hpair]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hprod_mon]
      refine congrArg (fun e => MvPolynomial.monomial e (1 : F)) ?_
      ext w
      rw [Finsupp.finsetSum_apply]
      by_cases hw : w.val < 4 * n * k
      · have hweq : w = xyXIdx ⟨w.val, hw⟩ := Fin.ext rfl
        rw [hweq, degCombineXY_xyXIdx]
        dsimp only [monDeg]
        rw [Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hne_yx : xyYIdx (projYIdx i (g i).1 (g i).2) ≠ xyXIdx ⟨w.val, hw⟩ :=
          Ne.symm (xyXIdx_ne_xyYIdx _ _)
        simp only [Finsupp.add_apply, Finsupp.single_apply, hne_yx, ↓reduceIte, add_zero]
        have hinj : ∀ a b : Fin (4 * n * k), (xyXIdx a : Fin (4 * n * k + n * n * k)) = xyXIdx b ↔ a = b :=
          fun a b => ⟨fun h => xyXIdx_inj (nX := 4 * n * k) (nY := n * n * k) h, congrArg xyXIdx⟩
        simp only [hinj]
      · have hwlt := w.isLt
        let yw : Fin (n * n * k) := ⟨w.val - 4 * n * k, by omega⟩
        have hweq : w = xyYIdx yw := Fin.ext (by dsimp [xyYIdx, yw]; omega)
        rw [hweq, degCombineXY_xyYIdx]
        have hsum_y : (∑ i : Fin k,
            ((Finsupp.single (xyXIdx (projXIdx i 0 (g i).1)) 1 +
             Finsupp.single (xyXIdx (projXIdx i 1 (g i).1)) 1 +
             Finsupp.single (xyYIdx (projYIdx i (g i).1 (g i).2)) 1 +
             Finsupp.single (xyXIdx (projXIdx i 2 (g i).2)) 1 +
             Finsupp.single (xyXIdx (projXIdx i 3 (g i).2)) 1 : Fin (4 * n * k + n * n * k) →₀ Nat))
              (xyYIdx yw)) =
            ∑ i : Fin k, if projYIdx i (g i).1 (g i).2 = yw then 1 else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finsupp.add_apply, Finsupp.single_apply, xyXIdx_ne_xyYIdx, ↓reduceIte,
            add_zero, zero_add]
          by_cases h : projYIdx i (g i).1 (g i).2 = yw
          · simp [h]
          · have hne : (xyYIdx (nX := 4 * n * k) (projYIdx i (g i).1 (g i).2)) ≠
                (xyYIdx (nX := 4 * n * k) yw) := fun heq => h (xyYIdx_inj heq)
            simp [h, hne]
        rw [hsum_y]
        by_cases hmem : yw ∈ Tof g
        · simp only [hmem, ↓reduceIte]
          obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hmem
          rw [Finset.sum_eq_single i₀]
          · simp [hi₀]
          · intro i _ hne
            have hny : projYIdx i (g i).1 (g i).2 ≠ yw := fun h =>
              hne (projYIdx_inj (h.trans hi₀.symm)).1
            simp [hny]
          · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
        · simp only [hmem, ↓reduceIte]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hny : projYIdx i (g i).1 (g i).2 ≠ yw := fun h =>
            hmem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
          simp [hny]
    rw [hexp, map_sum]
    ext dX
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    simp_rw [coeff_skewedPDeriv, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single f]
    · by_cases hEq : monDeg f = dX
      · subst hEq; simp
      · have hne : degCombineXY (monDeg f) (Tof f) ≠ degCombineXY dX (Tof f) := fun h =>
          hEq (by rw [← degRestrictX_combine (monDeg f) (Tof f), h, degRestrictX_combine])
        simp [hEq, hne]
    · intro g _ hne
      have hT_ne : Tof g ≠ Tof f := by
        intro hTeq
        apply hne; funext i
        have hmem : projYIdx i (g i).1 (g i).2 ∈ Tof f := hTeq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        obtain ⟨rfl, hu, hv⟩ := projYIdx_inj hj
        exact Prod.ext hu.symm hv.symm
      have hdeg_ne : degCombineXY (monDeg g) (Tof g) ≠ degCombineXY dX (Tof f) := by
        intro hEq; apply hT_ne; ext y
        have hy := congrArg (fun d : Fin (4 * n * k + n * n * k) →₀ Nat => d (xyYIdx y)) hEq
        simp only [degCombineXY_xyYIdx] at hy
        by_cases h1 : y ∈ Tof g <;> by_cases h2 : y ∈ Tof f <;> simp [h1, h2] at hy ⊢
      simp [hdeg_ne]
    · intro hnot; exact absurd (Finset.mem_univ f) hnot
  -- Distinct `f ≠ g` have distinct `monDeg f ≠ monDeg g`, so `{ monomial (monDeg f) 1 }` is linearly independent.
  have hmon_inj : Function.Injective monDeg := by
    intro f g hEq
    funext i
    have hslot : ∀ (h : α) (s : Fin 4) (u : Fin n),
        monDeg h (projXIdx i s u) =
          if (if s.val < 2 then (h i).1 else (h i).2) = u then 1 else 0 := by
      intro h s u
      dsimp only [monDeg]
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · simp only [Finsupp.add_apply, Finsupp.single_apply]
        have hpeq : ∀ (s₁ s₂ : Fin 4) (a b : Fin n),
            projXIdx i s₁ a = projXIdx i s₂ b ↔ s₁ = s₂ ∧ a = b := fun s₁ s₂ a b =>
          ⟨fun h => ⟨(projXIdx_inj h).2.1, (projXIdx_inj h).2.2⟩, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
        simp only [hpeq]
        fin_cases s <;> simp
      · intro j _ hne
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        have h0 : projXIdx j 0 (h j).1 ≠ projXIdx i s u := fun h' => hne (projXIdx_inj h').1
        have h1 : projXIdx j 1 (h j).1 ≠ projXIdx i s u := fun h' => hne (projXIdx_inj h').1
        have h2 : projXIdx j 2 (h j).2 ≠ projXIdx i s u := fun h' => hne (projXIdx_inj h').1
        have h3 : projXIdx j 3 (h j).2 ≠ projXIdx i s u := fun h' => hne (projXIdx_inj h').1
        simp [h0, h1, h2, h3]
      · intro hnot; exact absurd (Finset.mem_univ i) hnot
    have h1 := congrArg (fun d : Fin (4 * n * k) →₀ Nat => d (projXIdx i 0 (f i).1)) hEq
    have h2 := congrArg (fun d : Fin (4 * n * k) →₀ Nat => d (projXIdx i 2 (f i).2)) hEq
    rw [hslot f 0, hslot g 0] at h1
    rw [hslot f 2, hslot g 2] at h2
    have hu : (g i).1 = (f i).1 := by
      by_contra hne; simp [hne] at h1
    have hv : (g i).2 = (f i).2 := by
      by_contra hne; simp [hne] at h2
    exact Prod.ext hu.symm hv.symm
  have hindep : LinearIndependent F (fun f : α => MvPolynomial.monomial (monDeg f) (1 : F)) := by
    rw [linearIndependent_iff']
    intro s c hsum f hf
    have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom (monDeg f)) hsum
    simp only [map_sum, MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_smul, smul_eq_mul,
      map_zero] at hcoeff
    rw [Finset.sum_eq_single f] at hcoeff
    · simp [MvPolynomial.coeff_monomial] at hcoeff; exact hcoeff
    · intro g _ hne
      have hne' : monDeg g ≠ monDeg f := fun h => hne (hmon_inj h)
      simp [MvPolynomial.coeff_monomial, hne']
    · exact fun hnot => absurd hf hnot
  have hsub : Submodule.span F (Set.range fun f : α => MvPolynomial.monomial (monDeg f) (1 : F)) ≤
      skewedPDSubspace F (4 * n * k) (n * n * k) k (immProjPoly F n k) := by
    rw [Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    dsimp only
    rw [← hderiv_eq f]
    exact Submodule.subset_span ⟨Tof f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTof_card f⟩, rfl⟩
  have hcard_α : Fintype.card α = n ^ (2 * k) := by
    simp only [α, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_two, ← pow_mul, mul_comm]
  calc n ^ (2 * k) = Fintype.card α := hcard_α.symm
    _ = Module.finrank F
          (Submodule.span F (Set.range fun f : α => MvPolynomial.monomial (monDeg f) (1 : F))) :=
        (finrank_span_eq_card hindep).symm
    _ ≤ skewedPDDim F (4 * n * k) (n * n * k) k (immProjPoly F n k) := Submodule.finrank_mono hsub

end IMMAndProjection

/-! ## Section 3: Theorem 4 / 9 — Exponential Multilinear `ΣΠΣ` Lower Bound for `IMM_{n, d}` (`n ≥ 11`) -/

section Theorem4IMMLowerBound

/-- Exact binomial exponential upper bound: `(Nat.choose (4 * n * k) k : ℝ) ≤ (4 * n * Real.exp 1) ^ k`. -/
theorem choose_four_nk_le_exp (n k : Nat) :
    (Nat.choose (4 * n * k) k : ℝ) ≤ (4 * (n : ℝ) * Real.exp 1) ^ k := by
  have hfact_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc : (Nat.choose (4 * n * k) k * k.factorial : Nat) ≤ (4 * n * k) ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow (4 * n * k) k
  have hdesc_r : (Nat.choose (4 * n * k) k : ℝ) * (k.factorial : ℝ) ≤ ((4 * n * k : Nat) : ℝ) ^ k := by
    exact_mod_cast hdesc
  have hexp_k : ((k : ℝ) ^ k) / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hexp_pow : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hexp_pow] at hexp_k
  have hdiv : (Nat.choose (4 * n * k) k : ℝ) ≤ ((4 * n * k : Nat) : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hfact_pos).mpr hdesc_r
  have hsplit : ((4 * n * k : Nat) : ℝ) ^ k / (k.factorial : ℝ) =
      (4 * (n : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by
    push_cast; rw [mul_pow, mul_div_assoc]
  rw [hsplit] at hdiv
  calc (Nat.choose (4 * n * k) k : ℝ)
      ≤ (4 * (n : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := hdiv
    _ ≤ (4 * (n : ℝ)) ^ k * (Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_left hexp_k (by positivity)
    _ = (4 * (n : ℝ) * Real.exp 1) ^ k := (mul_pow _ _ k).symm

/-- Sharpness boundary for `n ≥ 11`: `4 * Real.exp 1 < 272 / 25 < 11`, whereas `10 < 4 * Real.exp 1`
(explaining why `n ≥ 11` is the exact sharp threshold of KNS Theorem 4 / 9). -/
theorem four_mul_exp_one_bounds :
    (10 : ℝ) < 4 * Real.exp 1 ∧ 4 * Real.exp 1 < (272 : ℝ) / 25 := by
  have hlt := Real.exp_one_lt_d9
  have hgt := Real.exp_one_gt_d9
  constructor <;> linarith

/-- Exact integer inequality proving `n ≤ ((n : ℝ) / (4 * Real.exp 1)) ^ 300` for every `11 ≤ n`. -/
theorem n_le_ratio_pow_300 {n : Nat} (hn : 11 ≤ n) :
    (n : ℝ) ≤ ((n : ℝ) / (4 * Real.exp 1)) ^ 300 := by
  have h4e_pos : (0 : ℝ) < 4 * Real.exp 1 := by positivity
  have h4e_lt : 4 * Real.exp 1 < (272 : ℝ) / 25 := four_mul_exp_one_bounds.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio_ge : (n : ℝ) / ((272 : ℝ) / 25) ≤ (n : ℝ) / (4 * Real.exp 1) :=
    div_le_div_of_nonneg_left (le_of_lt hn_pos) h4e_pos (le_of_lt h4e_lt)
  have h11_int : (272 : Nat) ^ 300 ≤ 11 ^ 299 * 25 ^ 300 := by
    have h50 : (272 : Nat) ^ 50 * 5 ≤ 3 * 275 ^ 50 := by decide
    have h6 := Nat.pow_le_pow_left h50 6
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show 50 * 6 = 300 by rfl] at h6
    have h275 : (275 : Nat) ^ 300 = 11 ^ 300 * 25 ^ 300 := by
      rw [show (275 : Nat) = 11 * 25 by norm_num, mul_pow]
    have h11p : (11 : Nat) ^ 300 = 11 ^ 299 * 11 := by
      rw [show (300 : Nat) = 299 + 1 by omega, pow_succ]
    rw [h275, h11p] at h6
    have hsmall : 11 * (3 : Nat) ^ 6 ≤ 5 ^ 6 := by decide
    generalize (272 : Nat) ^ 300 = A at h6 ⊢
    generalize (11 : Nat) ^ 299 = B at h6 ⊢
    generalize (25 : Nat) ^ 300 = C at h6 ⊢
    have hmul : A * 5 ^ 6 ≤ (B * C) * (11 * 3 ^ 6) := by nlinarith
    have hmul2 : A * 5 ^ 6 ≤ (B * C) * 5 ^ 6 := hmul.trans (Nat.mul_le_mul_left _ hsmall)
    exact Nat.le_of_mul_le_mul_right hmul2 (by norm_num)
  have h11_r : (1 : ℝ) ≤ (11 : ℝ) ^ 299 / ((272 : ℝ) / 25) ^ 300 := by
    have hden : (0 : ℝ) < ((272 : ℝ) / 25) ^ 300 := by positivity
    rw [le_div_iff₀ hden, one_mul, div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < (25 : ℝ) ^ 300)]
    exact_mod_cast h11_int
  have hn_ge11 : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_ge : (11 : ℝ) ^ 299 ≤ (n : ℝ) ^ 299 := pow_le_pow_left₀ (by norm_num) hn_ge11 299
  calc (n : ℝ)
      = (n : ℝ) * 1 := (mul_one _).symm
    _ ≤ (n : ℝ) * ((11 : ℝ) ^ 299 / ((272 : ℝ) / 25) ^ 300) :=
        mul_le_mul_of_nonneg_left h11_r (le_of_lt hn_pos)
    _ ≤ (n : ℝ) * ((n : ℝ) ^ 299 / ((272 : ℝ) / 25) ^ 300) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow_ge (by positivity)) (le_of_lt hn_pos)
    _ = ((n : ℝ) / ((272 : ℝ) / 25)) ^ 300 := by
        rw [div_pow (n : ℝ) ((272 : ℝ) / 25) 300, ← mul_div_assoc,
          show (300 : Nat) = 299 + 1 by omega, ← pow_succ' (n : ℝ) 299]
    _ ≤ ((n : ℝ) / (4 * Real.exp 1)) ^ 300 :=
        pow_le_pow_left₀ (by positivity) hratio_ge 300

/-- **KNS Theorem 4 / STACS Theorem 9 (Projected `IMM` Lower Bound, `n ≥ 11`, ALL Fields `F`):**
Over every field `[Field F]`, for every `11 ≤ n` and `k : Nat`, every multilinear `ΣΠΣ` circuit `C`
computing `immProjPoly F n k` satisfies:
1. `((n : ℝ) / (4 * Real.exp 1)) ^ k ≤ (C.topFanIn : ℝ) * (k + 1)`, and
2. `n ^ (k / 300) ≤ C.topFanIn * (k + 1)`. -/
theorem kns16_thm4_immProj_multilinear_sps_lb (F : Type) [Field F] {n k : Nat} (hn : 11 ≤ n)
    (C : Depth3SPSCircuit F (4 * n * k + n * n * k)) (hml : IsMultilinearSPS C)
    (hC : C.toMvPoly = immProjPoly F n k) :
    ((n : ℝ) / (4 * Real.exp 1)) ^ k ≤ (C.topFanIn : ℝ) * ((k : ℝ) + 1) ∧
    n ^ (k / 300) ≤ C.topFanIn * (k + 1) := by
  have hk_half : k ≤ (4 * n * k) / 2 := by
    have : 2 * k ≤ 4 * n * k := by nlinarith
    omega
  have hlb := kns16_claim25_immProj_skewedPDDim_ge F n k
  have hub := kns16_lemma26_multilinear_sps_skewedPDDim_le F hk_half C hml
  rw [hC] at hub
  have hnat : n ^ (2 * k) ≤ C.topFanIn * (k + 1) * Nat.choose (4 * n * k) k := hlb.trans hub
  have hreal_raw : ((n : ℝ) ^ (2 * k)) ≤
      (C.topFanIn : ℝ) * ((k : ℝ) + 1) * (4 * (n : ℝ) * Real.exp 1) ^ k := by
    have h1 : ((n ^ (2 * k) : Nat) : ℝ) ≤
        ((C.topFanIn * (k + 1) * Nat.choose (4 * n * k) k : Nat) : ℝ) := by exact_mod_cast hnat
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (choose_four_nk_le_exp n k) (by positivity))
  have h4ne_pos : (0 : ℝ) < (4 * (n : ℝ) * Real.exp 1) ^ k := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hreal : ((n : ℝ) / (4 * Real.exp 1)) ^ k ≤ (C.topFanIn : ℝ) * ((k : ℝ) + 1) := by
    rw [← mul_le_mul_iff_left₀ h4ne_pos]
    have hlhs : ((n : ℝ) / (4 * Real.exp 1)) ^ k * (4 * (n : ℝ) * Real.exp 1) ^ k = (n : ℝ) ^ (2 * k) := by
      rw [← mul_pow, show ((n : ℝ) / (4 * Real.exp 1)) * (4 * (n : ℝ) * Real.exp 1) = (n : ℝ) * (n : ℝ) by
        field_simp]
      rw [← pow_two, ← pow_mul]
    rw [hlhs]
    exact hreal_raw
  refine ⟨hreal, ?_⟩
  have hratio_ge1 : (1 : ℝ) ≤ (n : ℝ) / (4 * Real.exp 1) := by
    have h4e := four_mul_exp_one_bounds.2
    have hn11 : (11 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [one_le_div (by positivity)]
    linarith
  have h300 := n_le_ratio_pow_300 hn
  have hpow_nat : ((n ^ (k / 300) : Nat) : ℝ) ≤ ((n : ℝ) / (4 * Real.exp 1)) ^ k := by
    push_cast
    calc (n : ℝ) ^ (k / 300)
        ≤ (((n : ℝ) / (4 * Real.exp 1)) ^ 300) ^ (k / 300) :=
          pow_le_pow_left₀ (by positivity) h300 (k / 300)
      _ = ((n : ℝ) / (4 * Real.exp 1)) ^ (300 * (k / 300)) := (pow_mul _ _ _).symm
      _ ≤ ((n : ℝ) / (4 * Real.exp 1)) ^ k :=
          pow_le_pow_right₀ hratio_ge1 (Nat.mul_div_le k 300)
  have hcomb : ((n ^ (k / 300) : Nat) : ℝ) ≤ ((C.topFanIn * (k + 1) : Nat) : ℝ) := by
    have := hpow_nat.trans hreal
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using this
  exact_mod_cast hcomb

/-- **KNS Theorem 4 / STACS Theorem 9 (`kns16_thm4_imm_multilinear_sps_lb`):**
Over every field `[Field F]`, for every `11 ≤ n` and `1 ≤ k` (`d = 6 * k - 1`), every syntactic
multilinear `ΣΠΣ` circuit `C` computing `immPoly F n (6 * k - 1)` has top fan-in `s = C.topFanIn`
satisfying `n ^ (k / 300) ≤ s * (k + 1)` (i.e. `s = n^{Ω(d)}`). -/
theorem kns16_thm4_imm_multilinear_sps_lb (F : Type) [Field F] {n k : Nat} (hn : 11 ≤ n)
    (hk : 1 ≤ k) (C : Depth3SPSCircuit F ((6 * k - 1) * (n * n))) (hml : IsMultilinearSPS C)
    (hC : C.toMvPoly = immPoly F n (6 * k - 1) (by omega)) :
    ((n : ℝ) / (4 * Real.exp 1)) ^ k ≤ (C.topFanIn : ℝ) * ((k : ℝ) + 1) ∧
    n ^ (k / 300) ≤ C.topFanIn * (k + 1) := by
  let π := immSimpleProj F n k (by omega) hk
  let C' := C.applySimpleProj π
  have hml' : IsMultilinearSPS C' := C.isMultilinear_applySimpleProj π hml
  have hC' : C'.toMvPoly = immProjPoly F n k := by
    rw [Depth3SPSCircuit.toMvPoly_applySimpleProj, hC]
    exact kns16_claim24_immProj_simpleProj F (by omega) hk
  have hfan : C'.topFanIn = C.topFanIn := by
    simp [C', Depth3SPSCircuit.applySimpleProj, Depth3SPSCircuit.topFanIn]
  simpa [hfan] using kns16_thm4_immProj_multilinear_sps_lb F hn C' hml' hC'

end Theorem4IMMLowerBound

/-! ## Section 4: Observation 5 / 10 — Explicit Width-`2n` ROABP for `IMM_{n, d}` -/

section Observation5IMMROABP

/-- Unit-transfer matrix `E_{(0, u), (1, v)}` on state space `Fin (2 * n)` (`0..n-1` = old row,
`n..2n-1` = new accumulator row). -/
private def immStepMat (F : Type) [Zero F] [One F] {n : Nat} (u v : Fin n) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) F :=
  Matrix.of fun r s => if r.val = u.val ∧ s.val = n + v.val then 1 else 0

/-- Constant swap-and-clear matrix sending accumulator row `(1, v)` into active row `(0, v)` and
resetting the accumulator to `0`. -/
private def immSwapMat (F : Type) [Zero F] [One F] (n : Nat) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) F :=
  Matrix.of fun r s => if r.val = n + s.val then 1 else 0

/-- **Explicit Width-`2n` ROABP Computing `IMM_{n, d}` (`immROABP F n d`):**
Processes the `d` matrices layer-by-layer in natural order; each layer reads its `n^2` entries
`(u, v)` accumulating `(a · M_l)_v` into the upper `n` states via `1 + z^{(l)}_{u, v} E_{u, n+v}`,
and the last entry `(n-1, n-1)` of each layer post-multiplies by `immSwapMat` to commit the new
row vector into the lower `n` states. -/
def immROABP (F : Type) [CommRing F] (n d : Nat) (hn : 0 < n) :
    ROABP F (d * (n * n)) (2 * n) where
  order := VarOrder.id (d * (n * n))
  init := fun r => if r.val = 0 then 1 else 0
  layers := fun pos =>
    let nn : Nat := n * n
    let rem : Nat := pos.val % nn
    let u : Fin n := ⟨rem / n, Nat.div_lt_of_lt_mul (by simpa [nn] using Nat.mod_lt pos.val (Nat.mul_pos hn hn))⟩
    let v : Fin n := ⟨rem % n, Nat.mod_lt rem hn⟩
    if rem + 1 = nn then
      [immSwapMat F n, immStepMat F u v * immSwapMat F n]
    else
      [1, immStepMat F u v]
  final := fun r => if r.val = 0 then 1 else 0

/-- **KNS Observation 5 / STACS Observation 10 (`kns16_obs5_imm_roabp_width_2n`):**
Over every commutative ring `F` and all `n ≥ 1, d : Nat`, `immROABP F n d hn` has width `2 * n`
and computes `immPoly F n d hn` identically. -/
theorem kns16_obs5_imm_roabp_width_2n (F : Type) [CommRing F] (n d : Nat) (hn : 0 < n) :
    (immROABP F n d hn).toMvPoly = immPoly F n d hn := by
  let R := MvPolynomial (Fin (d * (n * n))) F
  let E (u v : Fin n) : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
    Matrix.of fun r s => if r.val = u.val ∧ s.val = n + v.val then 1 else 0
  let S : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
    Matrix.of fun r s => if r.val = n + s.val then 1 else 0
  have hEE : ∀ u₁ v₁ u₂ v₂ : Fin n, E u₁ v₁ * E u₂ v₂ = 0 := by
    intro u₁ v₁ u₂ v₂; apply Matrix.ext; intro r s
    simp only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h1 : r.val = u₁.val ∧ k.val = n + v₁.val
    · have h2 : ¬ (k.val = u₂.val ∧ s.val = n + v₂.val) := fun h => by
        have := u₂.isLt; have := v₁.isLt; omega
      simp only [eq_true h1, eq_false h2, ↓reduceIte, mul_zero]
    · simp [h1]
  -- Product of `(1 + x_k • E u_k v_k)` over any list of pairs equals `1 + ∑ x_k • E u_k v_k`!
  have hprod_acc : ∀ (ps : List (Fin n × Fin n)) (w : Fin n → Fin n → R),
      prodMatList (ps.map fun p => (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) R) + w p.1 p.2 • E p.1 p.2) =
      1 + (ps.map fun p => w p.1 p.2 • E p.1 p.2).sum := by
    intro ps w
    induction ps with
    | nil => simp [prodMatList]
    | cons p rest ih =>
        simp only [List.map_cons, prodMatList, ih, List.sum_cons, mul_add, add_mul, Matrix.one_mul,
          Matrix.mul_one]
        have hnil : (w p.1 p.2 • E p.1 p.2) * (rest.map fun q => w q.1 q.2 • E q.1 q.2).sum = 0 := by
          clear ih
          induction rest with
          | nil => simp
          | cons q qs ihq =>
              simp only [List.map_cons, List.sum_cons, mul_add, ihq, add_zero, Matrix.smul_mul,
                Matrix.mul_smul, hEE, smul_zero]
        rw [hnil, add_zero, add_assoc]
  -- Evaluate one full layer `l : Fin d` (`n^2` positions `l * n^2 .. l * n^2 + n^2 - 1`)!
  let nn : Nat := n * n
  have hnn : 0 < nn := Nat.mul_pos hn hn
  let layerSlice (l : Fin d) : List (Fin (d * nn)) :=
    (List.finRange nn).map fun r => ⟨l.val * nn + r.val, by
      have hl : l.val + 1 ≤ d := l.isLt
      calc l.val * nn + r.val < l.val * nn + nn := Nat.add_lt_add_left r.isLt _
        _ = (l.val + 1) * nn := by ring
        _ ≤ d * nn := Nat.mul_le_mul_right nn hl⟩
  have hlayer_step : ∀ (l : Fin d) (a : Fin n → R),
      vecMul (fun r : Fin (2 * n) => if h : r.val < n then a ⟨r.val, h⟩ else 0)
        ((immROABP F n d hn).evalLayerList MvPolynomial.C MvPolynomial.X (layerSlice l)) =
      fun r : Fin (2 * n) => if h : r.val < n then
        (a ᵥ* immLayerMat F (n := n) (d := d) l) ⟨r.val, h⟩ else 0 := by
    intro l a
    -- Split `layerSlice l` into `init` (`rem < nn - 1`) and final position (`rem = nn - 1`)!
    let allPairs : List (Fin n × Fin n) := (List.finRange nn).map fun r =>
      (⟨r.val / n, Nat.div_lt_of_lt_mul r.isLt⟩, ⟨r.val % n, Nat.mod_lt r.val hn⟩)
    let wFun (u v : Fin n) : R := MvPolynomial.X (immVarIdx l u v)
    have hmat_eq : (immROABP F n d hn).evalLayerList MvPolynomial.C MvPolynomial.X (layerSlice l) =
        prodMatList (allPairs.map fun p =>
          (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) R) + wFun p.1 p.2 • E p.1 p.2) * S := by
      -- For `r < nn - 1`, layer matrix is `1 + w • E`; for `r = nn - 1`, it is `(1 + w • E) * S`.
      have hne_nn : (List.finRange nn) ≠ [] := by
        intro h; have := congrArg List.length h; simp [nn] at this; omega
      have hlast_split : List.finRange nn = (List.finRange nn).dropLast ++ [⟨nn - 1, by omega⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          by_cases hlt : idx < nn - 1
          · rw [List.getElem_append_left (by simp; omega)]
            simp [List.getElem_dropLast]
          · have heq : idx = nn - 1 := by simp at h1; omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp
      have heval_pos : ∀ (r : Fin nn),
          let pos : Fin (d * nn) := ⟨l.val * nn + r.val, by
            have hl : l.val + 1 ≤ d := l.isLt
            calc l.val * nn + r.val < l.val * nn + nn := Nat.add_lt_add_left r.isLt _
              _ = (l.val + 1) * nn := by ring
              _ ≤ d * nn := Nat.mul_le_mul_right nn hl⟩
          let u : Fin n := ⟨r.val / n, Nat.div_lt_of_lt_mul r.isLt⟩
          let v : Fin n := ⟨r.val % n, Nat.mod_lt r.val hn⟩
          evalMatPoly MvPolynomial.C (MvPolynomial.X ((immROABP F n d hn).order.posToVar pos))
            ((immROABP F n d hn).layers pos) =
          if r.val + 1 = nn then (1 + wFun u v • E u v) * S else 1 + wFun u v • E u v := by
        intro r pos u v
        have hmod : pos.val % (n * n) = r.val := by
          dsimp [pos, nn]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt r.isLt]
        have hpos_eq : pos = immVarIdx l u v := Fin.ext (by
          dsimp [pos, immVarIdx, u, v, nn]
          have := Nat.div_add_mod r.val n
          linarith)
        have hvar_eq : (immROABP F n d hn).order.posToVar pos = immVarIdx l u v := hpos_eq
        have hE_map : (immStepMat F u v).map (MvPolynomial.C : F →+* R) = E u v := by
          apply Matrix.ext; intro i j
          simp only [Matrix.map_apply, immStepMat, E, Matrix.of_apply]
          split_ifs <;> simp
        have hS_map : (immSwapMat F n).map (MvPolynomial.C : F →+* R) = S := by
          apply Matrix.ext; intro i j
          simp only [Matrix.map_apply, immSwapMat, S, Matrix.of_apply]
          split_ifs <;> simp
        have h1_map : (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) F).map (MvPolynomial.C : F →+* R) = 1 := by
          apply Matrix.ext; intro i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
        have hmul_map : (immStepMat F u v * immSwapMat F n).map (MvPolynomial.C : F →+* R) =
            E u v * S := by
          rw [← hE_map, ← hS_map]
          apply Matrix.ext; intro i j; simp [Matrix.mul_apply, map_sum, map_mul]
        rw [hvar_eq]
        dsimp only [immROABP]
        simp only [hmod]
        split_ifs with hlast
        · simp only [evalMatPoly_pair, hS_map, wFun]
          rw [hmul_map, add_mul, Matrix.one_mul, Matrix.smul_mul]
        · simp only [evalMatPoly_pair, h1_map, wFun]
          rw [hE_map]
      unfold ROABP.evalLayerList
      rw [show layerSlice l = (List.finRange nn).map _ from rfl,
        show allPairs = (List.finRange nn).map _ from rfl, hlast_split]
      simp only [List.map_append, List.map_singleton, prodMatList_append, prodMatList,
        Matrix.mul_one]
      rw [Matrix.mul_assoc]
      congr 1
      · congr 1
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun r hr => ?_
        have hr_lt : r.val < nn - 1 := by
          obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hr
          simp only [List.length_dropLast, List.length_finRange] at hidx
          simp [List.getElem_dropLast]; omega
        have hev := heval_pos r
        have hne : r.val + 1 ≠ nn := by omega
        simpa [hne] using hev
      · have hev := heval_pos ⟨nn - 1, by omega⟩
        have hlast_eq : (nn - 1) + 1 = nn := by omega
        simpa [hlast_eq] using hev
    rw [hmat_eq, hprod_acc, ← Matrix.vecMul_vecMul]
    have hsum_all : (allPairs.map fun p => wFun p.1 p.2 • E p.1 p.2).sum =
        ∑ u : Fin n, ∑ v : Fin n, wFun u v • E u v := by
      have hbi : allPairs = (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v) := by
        apply List.ext_getElem
        · have hlen : ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)).length = nn := by
            clear hmat_eq; dsimp [nn]
            have hgen : ∀ xs : List (Fin n),
                (xs.flatMap fun u => (List.finRange n).map fun v => (u, v)).length = xs.length * n := by
              intro xs; induction xs with
              | nil => simp
              | cons x xs ih => simp [ih]; ring
            simp [hgen (List.finRange n)]
          simp [allPairs, hlen]
        · intro idx h1 h2
          have hlt : idx < n * n := by simpa [allPairs, nn] using h1
          have hlen_fm : ∀ ys : List (Fin n),
              (ys.flatMap fun u => (List.finRange n).map fun v => (u, v)).length = ys.length * n := by
            intro ys; induction ys with
            | nil => simp
            | cons y ys ih => simp [ih]; ring
          have hget_fm : ∀ (xs : List (Fin n)) (k : Nat)
              (hk : k < (xs.flatMap fun u => (List.finRange n).map fun v => (u, v)).length),
              let L := xs.flatMap fun u => (List.finRange n).map fun v => (u, v)
              L[k]'hk =
              (xs[k / n]'(Nat.div_lt_of_lt_mul (by
                have hlt' : k < xs.length * n := by rw [← hlen_fm xs]; exact hk
                simpa [mul_comm] using hlt')),
                ⟨k % n, Nat.mod_lt k hn⟩) := by
            intro xs
            induction xs with
            | nil => intro k hk; simp at hk
            | cons x xs ih =>
                intro k hk
                dsimp only
                simp only [List.flatMap_cons] at hk ⊢
                by_cases hkn : k < n
                · rw [List.getElem_append_left (by simp [hkn])]
                  simp [Nat.div_eq_of_lt hkn, Nat.mod_eq_of_lt hkn]
                · rw [List.getElem_append_right (by simp; omega)]
                  have hsub : k - n < (xs.flatMap fun u => (List.finRange n).map fun v => (u, v)).length := by
                    rw [List.length_append, List.length_map, List.length_finRange] at hk; omega
                  have hrec := ih (k - n) hsub
                  have hlen_c : ((List.finRange n).map fun v => (x, v)).length = n := by simp
                  simp only [hlen_c]
                  rw [hrec]
                  have hdiv_s : k / n = (k - n) / n + 1 := by
                    conv_lhs => rw [show k = (k - n) + n by omega]
                    rw [Nat.add_div_right _ hn]
                  have hmod_s : k % n = (k - n) % n := by
                    conv_lhs => rw [show k = (k - n) + n by omega]
                    rw [Nat.add_mod_right]
                  exact Prod.ext (by simp [hdiv_s]) (Fin.ext hmod_s.symm)
          simp only [allPairs, List.getElem_map, List.getElem_finRange]
          rw [hget_fm (List.finRange n) idx h2]
          simp
      rw [hbi]
      have hsum_fm : ∀ (xs : List (Fin n)),
          ((xs.flatMap fun u => (List.finRange n).map fun v => (u, v)).map
            fun p => wFun p.1 p.2 • E p.1 p.2).sum =
          (xs.map fun u => ((List.finRange n).map fun v => wFun u v • E u v).sum).sum := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih => simp [List.map_append, List.map_map, Function.comp_def, ih]
      rw [hsum_fm]
      have hof : ∀ f : Fin n → Matrix (Fin (2 * n)) (Fin (2 * n)) R,
          ((List.finRange n).map f).sum = ∑ u : Fin n, f u := fun f => by
        rw [← List.ofFn_eq_map, List.sum_ofFn]
      rw [hof]; refine Finset.sum_congr rfl fun u _ => hof _
    rw [hsum_all]
    -- Multiply `(a, 0)` by `(1 + ∑ u v, w u v • E u v)` then by `S`.
    funext r
    simp only [Matrix.vecMul, dotProduct, S, Matrix.of_apply]
    by_cases hr : r.val < n
    · simp only [hr, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨n + r.val, by omega⟩ : Fin (2 * n))]
      · simp only [↓reduceIte, mul_one, Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply,
          Matrix.smul_apply, E, Matrix.of_apply, smul_eq_mul, immLayerMat]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (2 * n) => k.val < n)]
        have hupper0 : (∑ k ∈ Finset.univ.filter (fun k : Fin (2 * n) => ¬ k.val < n),
            (if h : k.val < n then a ⟨k.val, h⟩ else 0) *
              ((if k = ⟨n + r.val, by omega⟩ then (1 : R) else 0) +
                ∑ u : Fin n, ∑ v : Fin n, wFun u v *
                  if k.val = u.val ∧ n + r.val = n + v.val then 1 else 0)) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_filter.mp hk).2]
        rw [hupper0, add_zero]
        refine Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin n))
          (fun _ _ => Finset.mem_univ _)
          (fun a' _ b' _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
          (fun u _ => ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, Fin.ext rfl⟩)
          fun k hk => ?_
        have hklt : k.val < n := (Finset.mem_filter.mp hk).2
        simp only [hklt, ↓reduceDIte]
        have hne_kr : k ≠ ⟨n + r.val, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [hne_kr, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (⟨k.val, hklt⟩ : Fin n)]
        · rw [Finset.sum_eq_single (⟨r.val, hr⟩ : Fin n)]
          · simp [wFun]
          · intro v _ hne; have : r.val ≠ v.val := fun h => hne (Fin.ext h.symm); simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · intro u _ hne; refine Finset.sum_eq_zero fun v _ => ?_
          have : k.val ≠ u.val := fun h => hne (Fin.ext h.symm); simp [this]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · intro k _ hne
        have hnot : k.val ≠ n + r.val := fun h => hne (Fin.ext h)
        simp [hnot]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · simp only [hr, ↓reduceDIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hnot : k.val ≠ n + r.val := by have := k.isLt; omega
      simp [hnot]
  -- Partition `List.finRange (d * nn)` into `(List.finRange d).flatMap layerSlice` and induct.
  have hpart : List.finRange (d * nn) = ((List.finRange d).map layerSlice).flatten := by
    apply List.ext_getElem
    · have hgen : ∀ xs : List (Fin d), ((xs.map layerSlice).flatten).length = xs.length * nn := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ih => simp [layerSlice, ih]; ring
      simp [hgen]
    · intro idx h1 h2
      have hlen_flat : ∀ ys : List (Fin d), ((ys.map layerSlice).flatten).length = ys.length * nn := by
        intro ys; induction ys with
        | nil => simp
        | cons y ys ih => simp [layerSlice, ih]; ring
      have hget : ∀ (xs : List (Fin d)) (k : Nat) (hk : k < ((xs.map layerSlice).flatten).length),
          let L := (xs.map layerSlice).flatten
          L[k]'hk =
          ⟨(xs[k / nn]'(Nat.div_lt_of_lt_mul (by
              have hlt' : k < xs.length * nn := by rw [← hlen_flat xs]; exact hk
              simpa [mul_comm] using hlt'))).val * nn + k % nn, by
            have hlt' : k < xs.length * nn := by rw [← hlen_flat xs]; exact hk
            have hl : (xs[k / nn]'(Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt'))).val + 1 ≤ d :=
              (xs[k / nn]'(Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hlt'))).isLt
            calc _ < _ + nn := Nat.add_lt_add_left (Nat.mod_lt k hnn) _
              _ = _ * nn := by ring
              _ ≤ d * nn := Nat.mul_le_mul_right nn hl⟩ := by
        intro xs
        induction xs with
        | nil => intro k hk; simp at hk
        | cons x xs ih =>
            intro k hk
            dsimp only
            simp only [List.map_cons, List.flatten_cons] at hk ⊢
            by_cases hkn : k < nn
            · rw [List.getElem_append_left (by simp [layerSlice, hkn])]
              simp [layerSlice, Nat.div_eq_of_lt hkn, Nat.mod_eq_of_lt hkn]
            · rw [List.getElem_append_right (by simp [layerSlice]; omega)]
              have hlen : (layerSlice x).length = nn := by simp [layerSlice]
              simp only [hlen]
              have hsub : k - nn < ((xs.map layerSlice).flatten).length := by
                rw [List.length_append, hlen] at hk; omega
              rw [ih (k - nn) hsub]
              have hdiv_s : k / nn = (k - nn) / nn + 1 := by
                conv_lhs => rw [show k = (k - nn) + nn by omega]
                rw [Nat.add_div_right _ hnn]
              have hmod_s : k % nn = (k - nn) % nn := by
                conv_lhs => rw [show k = (k - nn) + nn by omega]
                rw [Nat.add_mod_right]
              exact Fin.ext (by simp [hdiv_s, hmod_s])
      rw [hget (List.finRange d) idx h2]
      simp only [List.getElem_finRange]
      exact Fin.ext (by
        have := Nat.div_add_mod idx nn
        dsimp; linarith)
  have hfold_layers : ∀ (ls : List (Fin d)) (a : Fin n → R),
      vecMul (fun r : Fin (2 * n) => if h : r.val < n then a ⟨r.val, h⟩ else 0)
        ((immROABP F n d hn).evalLayerList MvPolynomial.C MvPolynomial.X (ls.map layerSlice).flatten) =
      fun r : Fin (2 * n) => if h : r.val < n then
        (a ᵥ* prodMatList (ls.map (immLayerMat F (n := n) (d := d)))) ⟨r.val, h⟩ else 0 := by
    intro ls
    induction ls with
    | nil =>
        intro a; funext r
        simp [ROABP.evalLayerList, prodMatList]
    | cons l rest ih =>
        intro a
        simp only [List.map_cons, List.flatten_cons, prodMatList]
        rw [ROABP.evalLayerList, List.map_append, prodMatList_append, ← Matrix.vecMul_vecMul]
        change vecMul (vecMul _ ((immROABP F n d hn).evalLayerList MvPolynomial.C MvPolynomial.X (layerSlice l)))
          ((immROABP F n d hn).evalLayerList MvPolynomial.C MvPolynomial.X (rest.map layerSlice).flatten) = _
        rw [hlayer_step l a, ih (a ᵥ* immLayerMat F (n := n) (d := d) l)]
        funext r; split_ifs
        · rw [Matrix.vecMul_vecMul]
        · rfl
  unfold ROABP.toMvPoly ROABP.evalHom immPoly
  change dotProduct
    (vecMul (fun r : Fin (2 * n) => (MvPolynomial.C ((immROABP F n d hn).init r) : R))
      ((immROABP F n d hn).evalLayerList MvPolynomial.C MvPolynomial.X (List.finRange (d * nn))))
    (fun r : Fin (2 * n) => (MvPolynomial.C ((immROABP F n d hn).final r) : R)) = _
  rw [hpart]
  have hinit_eq : (fun r : Fin (2 * n) => (MvPolynomial.C ((immROABP F n d hn).init r) : R)) =
      fun r : Fin (2 * n) => if h : r.val < n then
        (fun u : Fin n => if u.val = 0 then (1 : R) else 0) ⟨r.val, h⟩ else 0 := by
    funext r; dsimp only [immROABP]
    by_cases h0 : r.val = 0
    · simp [h0, hn]
    · by_cases hr : r.val < n <;> simp [h0, hr]
  rw [hinit_eq, hfold_layers (List.finRange d) (fun u : Fin n => if u.val = 0 then (1 : R) else 0)]
  unfold dotProduct
  rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * n))]
  · simp only [hn, ↓reduceDIte, immROABP, ↓reduceIte, map_one, mul_one, Matrix.vecMul, dotProduct]
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp
    · intro u _ hne; have : u.val ≠ 0 := fun h => hne (Fin.ext h); simp [this]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · intro r _ hne
    have : r.val ≠ 0 := fun h => hne (Fin.ext h)
    simp [immROABP, this]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

end Observation5IMMROABP

/-! ## Section 5: Theorem 6 / 11 — Exponential `ΠΣΠ` vs. `ΣΠΣ` Separation -/

section Theorem6Depth4VsDepth3

/-- **Multilinear Depth-Four (`ΠΣΠ`) Arithmetic Circuit (`Depth4PSPCircuit F m`):**
Top product of depth-two (`ΣΠ`) subcircuits, where each subcircuit is a sum of products of
variables (represented cleanly as a list of `List (Fin m)` monomial factors). -/
structure Depth4PSPCircuit (F : Type) (m : Nat) where
  factors : List (List (List (Fin m)))

/-- Polynomial computed by a `Depth4PSPCircuit F m`: `∏_{S ∈ factors} ∑_{M ∈ S} ∏_{v ∈ M} X v`. -/
noncomputable def Depth4PSPCircuit.toMvPoly {F : Type} [CommSemiring F] {m : Nat}
    (C : Depth4PSPCircuit F m) : MvPolynomial (Fin m) F :=
  (C.factors.map fun S => (S.map fun M => (M.map MvPolynomial.X).prod).sum).prod

/-- Total wire count of a `Depth4PSPCircuit F m`. -/
def Depth4PSPCircuit.wireCount {F : Type} {m : Nat} (C : Depth4PSPCircuit F m) : Nat :=
  C.factors.length + (C.factors.map fun S => S.length + (S.map List.length).sum).sum

/-- Syntactic multilinearity of a `Depth4PSPCircuit`: distinct top factors use pairwise disjoint
sets of variables, and every monomial inside each factor has distinct variables (`Nodup`). -/
def IsMultilinearPSP {F : Type} {m : Nat} (C : Depth4PSPCircuit F m) : Prop :=
  (∀ S ∈ C.factors, ∀ M ∈ S, M.Nodup) ∧
  ∀ (i j : Fin C.factors.length), i ≠ j →
    ∀ M₁ ∈ C.factors[i.val], ∀ M₂ ∈ C.factors[j.val], ∀ v ∈ M₁, v ∉ M₂

/-- Explicit syntactic multilinear `ΠΣΠ` circuit computing `immProjPoly F n k` with wire count
`k * (1 + 6 * n^2)`. -/
def immProjDepth4PSP (F : Type) (n k : Nat) :
    Depth4PSPCircuit F (4 * n * k + n * n * k) where
  factors := (List.finRange k).map fun i =>
    (List.finRange n).flatMap fun u =>
      (List.finRange n).map fun v =>
        [xyXIdx (projXIdx i 0 u), xyXIdx (projXIdx i 1 u), xyYIdx (projYIdx i u v),
         xyXIdx (projXIdx i 2 v), xyXIdx (projXIdx i 3 v)]

/-- `immProjDepth4PSP` computes `immProjPoly F n k`, is syntactically multilinear, and has exact
wire count `k + k * (n * n + 5 * (n * n)) = k * (1 + 6 * n^2)`. -/
theorem immProjDepth4PSP_spec (F : Type) [CommSemiring F] (n k : Nat) :
    (immProjDepth4PSP F n k).toMvPoly = immProjPoly F n k ∧
    IsMultilinearPSP (immProjDepth4PSP F n k) ∧
    (immProjDepth4PSP F n k).wireCount = k * (1 + 6 * (n * n)) := by
  have heval : (immProjDepth4PSP F n k).toMvPoly = immProjPoly F n k := by
    unfold Depth4PSPCircuit.toMvPoly immProjDepth4PSP immProjPoly immProjBlock
    rw [List.map_map, ← List.ofFn_eq_map, List.prod_ofFn]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [Function.comp_apply]
    have hsum_fm : ∀ xs : List (Fin n),
        ((xs.flatMap fun u => (List.finRange n).map fun v =>
            [xyXIdx (projXIdx i 0 u), xyXIdx (projXIdx i 1 u), xyYIdx (projYIdx i u v),
             xyXIdx (projXIdx i 2 v), xyXIdx (projXIdx i 3 v)]).map
          fun M => (M.map (MvPolynomial.X : Fin (4 * n * k + n * n * k) →
            MvPolynomial (Fin (4 * n * k + n * n * k)) F)).prod).sum =
        (xs.map fun u => ∑ v : Fin n,
          MvPolynomial.X (xyXIdx (projXIdx i 0 u)) * MvPolynomial.X (xyXIdx (projXIdx i 1 u)) *
          MvPolynomial.X (xyYIdx (projYIdx i u v)) * MvPolynomial.X (xyXIdx (projXIdx i 2 v)) *
          MvPolynomial.X (xyXIdx (projXIdx i 3 v))).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons u rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
            List.sum_cons]
          congr 1
          rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
          refine Finset.sum_congr rfl fun v _ => by simp [mul_assoc]
    rw [hsum_fm, ← List.ofFn_eq_map, List.sum_ofFn]
  have hml : IsMultilinearPSP (immProjDepth4PSP F n k) := by
    constructor
    · intro S hS M hM
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hS
      obtain ⟨u, _, hM1⟩ := List.mem_flatMap.mp hM
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hM1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      repeat' constructor
      all_goals
        first
        | exact xyXIdx_ne_xyYIdx _ _
        | exact Ne.symm (xyXIdx_ne_xyYIdx _ _)
        | exact False.elim
        | (intro h; have := (projXIdx_inj (xyXIdx_inj h)).2.1; cases this)
    · intro i j hij M₁ hM₁ M₂ hM₂ w hw1 hw2
      have hi : i.val < k := by simpa [immProjDepth4PSP] using i.isLt
      have hj : j.val < k := by simpa [immProjDepth4PSP] using j.isLt
      have hS1 : (immProjDepth4PSP F n k).factors[i.val] =
          (List.finRange n).flatMap fun u => (List.finRange n).map fun v =>
            [xyXIdx (projXIdx ⟨i.val, hi⟩ 0 u), xyXIdx (projXIdx ⟨i.val, hi⟩ 1 u),
             xyYIdx (projYIdx ⟨i.val, hi⟩ u v), xyXIdx (projXIdx ⟨i.val, hi⟩ 2 v),
             xyXIdx (projXIdx ⟨i.val, hi⟩ 3 v)] := by simp [immProjDepth4PSP]
      have hS2 : (immProjDepth4PSP F n k).factors[j.val] =
          (List.finRange n).flatMap fun u => (List.finRange n).map fun v =>
            [xyXIdx (projXIdx ⟨j.val, hj⟩ 0 u), xyXIdx (projXIdx ⟨j.val, hj⟩ 1 u),
             xyYIdx (projYIdx ⟨j.val, hj⟩ u v), xyXIdx (projXIdx ⟨j.val, hj⟩ 2 v),
             xyXIdx (projXIdx ⟨j.val, hj⟩ 3 v)] := by simp [immProjDepth4PSP]
      rw [hS1] at hM₁; rw [hS2] at hM₂
      obtain ⟨u₁, _, h1⟩ := List.mem_flatMap.mp hM₁; obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨u₂, _, h2⟩ := List.mem_flatMap.mp hM₂; obtain ⟨v₂, _, rfl⟩ := List.mem_map.mp h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1 hw2
      rcases hw1 with rfl | rfl | rfl | rfl | rfl <;> rcases hw2 with h | h | h | h | h
      all_goals
        first
        | exact xyXIdx_ne_xyYIdx _ _ h
        | exact xyXIdx_ne_xyYIdx _ _ h.symm
        | exact hij (Fin.ext (by simpa using congrArg Fin.val (projXIdx_inj (xyXIdx_inj h)).1))
        | exact hij (Fin.ext (by simpa using congrArg Fin.val (projYIdx_inj (xyYIdx_inj h)).1))
  have hwire : (immProjDepth4PSP F n k).wireCount = k * (1 + 6 * (n * n)) := by
    unfold Depth4PSPCircuit.wireCount immProjDepth4PSP
    have hflat_len : ∀ (i : Fin k) (xs : List (Fin n)),
        (xs.flatMap fun u => (List.finRange n).map fun v =>
          [xyXIdx (projXIdx i 0 u), xyXIdx (projXIdx i 1 u), xyYIdx (projYIdx i u v),
           xyXIdx (projXIdx i 2 v), xyXIdx (projXIdx i 3 v)]).length = xs.length * n := by
      intro i xs; induction xs with | nil => simp | cons x xs ih => simp [ih]; ring
    have hflat_sum : ∀ (i : Fin k) (xs : List (Fin n)),
        ((xs.flatMap fun u => (List.finRange n).map fun v =>
          [xyXIdx (projXIdx i 0 u), xyXIdx (projXIdx i 1 u), xyYIdx (projYIdx i u v),
           xyXIdx (projXIdx i 2 v), xyXIdx (projXIdx i 3 v)]).map List.length).sum =
          5 * (xs.length * n) := by
      intro i xs; induction xs with
      | nil => simp
      | cons x xs ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_map,
            Function.comp_def, List.length_cons, List.length_nil]
          have hrep : ((List.finRange n).map fun _ => (5 : Nat)) = List.replicate n 5 := by
            apply List.ext_getElem <;> simp
          rw [hrep, List.sum_replicate, smul_eq_mul]; ring
    simp only [List.length_map, List.length_finRange, List.map_map]
    have hrep : ((List.finRange k).map ((fun S : List (List (Fin (4 * n * k + n * n * k))) =>
          S.length + (S.map List.length).sum) ∘ fun i =>
            (List.finRange n).flatMap fun u => (List.finRange n).map fun v =>
              [xyXIdx (projXIdx i 0 u), xyXIdx (projXIdx i 1 u), xyYIdx (projYIdx i u v),
               xyXIdx (projXIdx i 2 v), xyXIdx (projXIdx i 3 v)])) =
        List.replicate k (6 * (n * n)) := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply,
          List.getElem_replicate, hflat_len, hflat_sum, List.length_finRange]
        ring
    rw [hrep, List.sum_replicate, smul_eq_mul]; ring
  exact ⟨heval, hml, hwire⟩

/-- **KNS Theorem 6 / STACS Theorem 11 (`kns16_thm6_depth4_psp_vs_depth3_sps`):**
Over every field `[Field F]`, for every `11 ≤ n` and `k : Nat`, `immProjPoly F n k` is computed by
a syntactic multilinear depth-`4` `ΠΣΠ` circuit of wire count `k * (1 + 6 * n^2)`, whereas every
syntactic multilinear depth-`3` `ΣΠΣ` circuit computing `immProjPoly F n k` has top fan-in `s`
satisfying `n ^ (k / 300) ≤ s * (k + 1)`. -/
theorem kns16_thm6_depth4_psp_vs_depth3_sps (F : Type) [Field F] {n k : Nat} (hn : 11 ≤ n) :
    ∃ D4 : Depth4PSPCircuit F (4 * n * k + n * n * k),
      D4.toMvPoly = immProjPoly F n k ∧
      IsMultilinearPSP D4 ∧
      D4.wireCount = k * (1 + 6 * (n * n)) ∧
      ∀ C : Depth3SPSCircuit F (4 * n * k + n * n * k),
        IsMultilinearSPS C → C.toMvPoly = immProjPoly F n k →
        n ^ (k / 300) ≤ C.topFanIn * (k + 1) := by
  obtain ⟨hev, hml, hw⟩ := immProjDepth4PSP_spec F n k
  exact ⟨immProjDepth4PSP F n k, hev, hml, hw,
    fun C hCml hC => (kns16_thm4_immProj_multilinear_sps_lb F hn C hCml hC).2⟩

end Theorem6Depth4VsDepth3

/-! ## Section 6: Corollary 27 / 38 — Exponential Multilinear `ΣΠΣ` Lower Bound for `Det_D` -/

section Corollary27DeterminantLB

/-- Explicit `+1`-sign layered-ABP simple projection from `detPoly F D` onto `immProjPoly F n k`
whenever `1 + (6 * k - 2) * n ≤ D` (`1 ≤ k`, `1 ≤ n`).
Vertex `0` is the merged source/sink; layers `1 .. 6k - 2` occupy indices `1 + (ℓ - 1) * n + u`,
with diagonal `1` on all vertices `≥ 1` and ABP edge weights on consecutive layers (wrapping from
layer `6k - 2` back to `0`). Since the cycle length `6k - 1` is odd, `sign = (-1)^(6k - 2) = +1`
in every commutative ring `F`! -/
def detToImmProjEntry (F : Type) [Zero F] [One F] (n k D : Nat) (hn : 0 < n) (hk : 0 < k)
    (r s : Fin D) : F ⊕ Fin (4 * n * k + n * n * k) :=
  let d : Nat := 6 * k - 1
  let N : Nat := 1 + (d - 1) * n
  if r.val = 0 then
    if h1 : 1 ≤ s.val ∧ s.val < 1 + n then
      immProjLayerEntry F n k ⟨0, by omega⟩ ⟨0, hn⟩ ⟨s.val - 1, by omega⟩
    else Sum.inl 0
  else if hrN : r.val < N then
    if r = s then Sum.inl 1
    else
      let layerR : Nat := (r.val - 1) / n + 1
      let uR : Fin n := ⟨(r.val - 1) % n, Nat.mod_lt _ hn⟩
      if hlast : layerR = d - 1 then
        if s.val = 0 then
          immProjLayerEntry F n k ⟨d - 1, by omega⟩ uR ⟨0, hn⟩
        else Sum.inl 0
      else
        if hs : 1 ≤ s.val ∧ s.val < N ∧ (s.val - 1) / n + 1 = layerR + 1 then
          immProjLayerEntry F n k ⟨layerR, by
            have hq : (r.val - 1) / n < d - 1 := Nat.div_lt_of_lt_mul (by
              rw [mul_comm]; omega)
            omega⟩ uR ⟨(s.val - 1) % n, Nat.mod_lt _ hn⟩
        else Sum.inl 0
  else
    if r = s then Sum.inl 1 else Sum.inl 0

/-- Simple projection from `D * D` determinant variables onto the `4 * n * k + n * n * k` variables
of `immProjPoly F n k`. -/
def detToImmProjSimpleProj (F : Type) [Zero F] [One F] (n k D : Nat) (hn : 0 < n) (hk : 0 < k)
    (hD : 0 < D) : SimpleProjection F (D * D) (4 * n * k + n * n * k) where
  mapVar w :=
    detToImmProjEntry F n k D hn hk
      ⟨w.val / D, Nat.div_lt_of_lt_mul w.isLt⟩
      ⟨w.val % D, Nat.mod_lt w.val hD⟩
  var_inj w₁ w₂ z h1 h2 := by
    let d : Nat := 6 * k - 1
    let N : Nat := 1 + (d - 1) * n
    have hdecode : ∀ (r s : Fin D),
        detToImmProjEntry F n k D hn hk r s = Sum.inr z →
        ∃ (l : Fin d) (u v : Fin n),
          immProjLayerEntry F n k l u v = Sum.inr z ∧
          ((l.val = 0 ∧ r.val = 0 ∧ 1 ≤ s.val ∧ s.val < 1 + n ∧ u.val = 0 ∧ v.val = s.val - 1) ∨
           (l.val = d - 1 ∧ 1 ≤ r.val ∧ r.val < N ∧ (r.val - 1) / n + 1 = d - 1 ∧
             u.val = (r.val - 1) % n ∧ s.val = 0 ∧ v.val = 0) ∨
           (1 ≤ l.val ∧ l.val < d - 1 ∧ 1 ≤ r.val ∧ r.val < N ∧ 1 ≤ s.val ∧ s.val < N ∧
             (r.val - 1) / n + 1 = l.val ∧ u.val = (r.val - 1) % n ∧
             (s.val - 1) / n + 1 = l.val + 1 ∧ v.val = (s.val - 1) % n)) := by
      intro r s h
      dsimp only [detToImmProjEntry] at h
      by_cases hr0 : r.val = 0
      · simp only [eq_true hr0, ↓reduceIte] at h
        by_cases h1s : 1 ≤ s.val ∧ s.val < 1 + n
        · simp only [eq_true h1s, ↓reduceDIte] at h
          exact ⟨⟨0, by omega⟩, ⟨0, hn⟩, ⟨s.val - 1, by omega⟩, h,
            Or.inl ⟨rfl, hr0, h1s.1, h1s.2, rfl, rfl⟩⟩
        · simp only [eq_false h1s, ↓reduceDIte] at h; cases h
      · simp only [eq_false hr0, ↓reduceIte] at h
        by_cases hrN : r.val < N
        · have hrN' : r.val < 1 + (6 * k - 1 - 1) * n := hrN
          simp only [eq_true hrN', ↓reduceDIte] at h
          by_cases hrs : r = s
          · simp only [eq_true hrs, ↓reduceIte] at h; cases h
          · simp only [eq_false hrs, ↓reduceIte] at h
            by_cases hlast : (r.val - 1) / n + 1 = d - 1
            · have hlast' : (r.val - 1) / n + 1 = 6 * k - 1 - 1 := hlast
              simp only [eq_true hlast', ↓reduceDIte] at h
              by_cases hs0 : s.val = 0
              · simp only [eq_true hs0, ↓reduceIte] at h
                exact ⟨⟨d - 1, by omega⟩, ⟨(r.val - 1) % n, Nat.mod_lt _ hn⟩, ⟨0, hn⟩, h,
                  Or.inr (Or.inl ⟨rfl, by omega, hrN, hlast, rfl, hs0, rfl⟩)⟩
              · simp only [eq_false hs0, ↓reduceIte] at h; cases h
            · have hlast' : ¬ (r.val - 1) / n + 1 = 6 * k - 1 - 1 := hlast
              simp only [eq_false hlast', ↓reduceDIte] at h
              by_cases hs : 1 ≤ s.val ∧ s.val < N ∧ (s.val - 1) / n + 1 = (r.val - 1) / n + 1 + 1
              · have hs' : 1 ≤ s.val ∧ s.val < 1 + (6 * k - 1 - 1) * n ∧
                    (s.val - 1) / n + 1 = (r.val - 1) / n + 1 + 1 := hs
                simp only [eq_true hs', ↓reduceDIte] at h
                have hq : (r.val - 1) / n < d - 1 :=
                  Nat.div_lt_of_lt_mul (by dsimp [N] at hrN; rw [mul_comm]; omega)
                exact ⟨⟨(r.val - 1) / n + 1, by dsimp [d] at *; omega⟩,
                  ⟨(r.val - 1) % n, Nat.mod_lt _ hn⟩,
                  ⟨(s.val - 1) % n, Nat.mod_lt _ hn⟩, h,
                  Or.inr (Or.inr ⟨Nat.succ_pos _, by dsimp [d] at *; omega, by omega, hrN, hs.1,
                    hs.2.1, rfl, rfl, hs.2.2, rfl⟩)⟩
              · have hs' : ¬ (1 ≤ s.val ∧ s.val < 1 + (6 * k - 1 - 1) * n ∧
                    (s.val - 1) / n + 1 = (r.val - 1) / n + 1 + 1) := hs
                simp only [eq_false hs', ↓reduceDIte] at h; cases h
        · have hrN' : ¬ r.val < 1 + (6 * k - 1 - 1) * n := hrN
          simp only [eq_false hrN', ↓reduceDIte] at h; split_ifs at h
    obtain ⟨l₁, u₁, v₁, hm1, hc1⟩ := hdecode _ _ h1
    obtain ⟨l₂, u₂, v₂, hm2, hc2⟩ := hdecode _ _ h2
    obtain ⟨hl, hu, hv⟩ := immProjLayerEntry_var_inj F hm1 hm2
    have hlv : l₁.val = l₂.val := congrArg Fin.val hl
    have huv : u₁.val = u₂.val := congrArg Fin.val hu
    have hvv : v₁.val = v₂.val := congrArg Fin.val hv
    have hr_eq : w₁.val / D = w₂.val / D ∧ w₁.val % D = w₂.val % D := by
      rcases hc1 with ⟨hl1, hr1, hs1a, _, _, hv1⟩ | ⟨hl1, hr1p, _, hq1, hu1, hs1, _⟩ |
        ⟨hl1a, hl1b, hr1p, _, hs1p, _, hq1, hu1, hqs1, hv1⟩ <;>
      rcases hc2 with ⟨hl2, hr2, hs2a, _, _, hv2⟩ | ⟨hl2, hr2p, _, hq2, hu2, hs2, _⟩ |
        ⟨hl2a, hl2b, hr2p, _, hs2p, _, hq2, hu2, hqs2, hv2⟩
      all_goals try omega
      · exact ⟨by dsimp at hr1 hr2; omega, by dsimp at hv1 hv2 hs1a hs2a; omega⟩
      · have hd1 := Nat.div_add_mod (w₁.val / D - 1) n
        have hd2 := Nat.div_add_mod (w₂.val / D - 1) n
        dsimp at hr1p hr2p hq1 hq2 hu1 hu2 hs1 hs2
        have hqeq : (w₁.val / D - 1) / n = (w₂.val / D - 1) / n := by omega
        have hreq : (w₁.val / D - 1) % n = (w₂.val / D - 1) % n := by omega
        have hsub : w₁.val / D - 1 = w₂.val / D - 1 := by rw [← hd1, ← hd2, hqeq, hreq]
        exact ⟨by omega, by omega⟩
      · have hd1 := Nat.div_add_mod (w₁.val / D - 1) n
        have hd2 := Nat.div_add_mod (w₂.val / D - 1) n
        have hs1d := Nat.div_add_mod (w₁.val % D - 1) n
        have hs2d := Nat.div_add_mod (w₂.val % D - 1) n
        dsimp at hq1 hq2 hu1 hu2 hqs1 hqs2 hv1 hv2 hr1p hr2p hs1p hs2p
        have hqeq : (w₁.val / D - 1) / n = (w₂.val / D - 1) / n := by omega
        have hreq : (w₁.val / D - 1) % n = (w₂.val / D - 1) % n := by omega
        have hsqeq : (w₁.val % D - 1) / n = (w₂.val % D - 1) / n := by omega
        have hsreq : (w₁.val % D - 1) % n = (w₂.val % D - 1) % n := by omega
        have hsub1 : w₁.val / D - 1 = w₂.val / D - 1 := by rw [← hd1, ← hd2, hqeq, hreq]
        have hsub2 : w₁.val % D - 1 = w₂.val % D - 1 := by rw [← hs1d, ← hs2d, hsqeq, hsreq]
        exact ⟨by omega, by omega⟩
    have hw1 := Nat.div_add_mod w₁.val D
    have hw2 := Nat.div_add_mod w₂.val D
    exact Fin.ext (by rw [← hw1, ← hw2, hr_eq.1, hr_eq.2])

/-- Helper: sign of a single cycle of length `d` (`d ≥ 1`) constructed from an injective map
`c : Fin d → Fin D` equals `(-1 : Units Int) ^ (d - 1)`. -/
private theorem perm_cycle_sign {D d : Nat} (hd : 1 ≤ d) (c : Fin d → Fin D)
    (hc : Function.Injective c) (σ : Equiv.Perm (Fin D))
    (hstep : ∀ i : Fin d, σ (c i) = c ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)
    (hfix : ∀ v : Fin D, (∀ i : Fin d, v ≠ c i) → σ v = v) :
    Equiv.Perm.sign σ = (-1 : Units Int) ^ (d - 1) := by
  induction d generalizing σ with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          have h1 : σ = 1 := by
            apply Equiv.ext; intro v
            by_cases hv : v = c 0
            · subst hv
              have hs := hstep 0
              have hz : (⟨((0 : Fin 1).val + 1) % 1, Nat.mod_lt _ (by omega)⟩ : Fin 1) = 0 := Fin.ext rfl
              simpa [hz] using hs
            · exact hfix v fun i => by
                have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
                rw [hi]; exact hv
          simp [h1]
      | succ m' =>
          -- Factor out left-transposition `swap (c 0) (c last)` to reduce cycle length from `m' + 2` to `m' + 1`.
          let last : Fin (m' + 2) := ⟨m' + 1, by omega⟩
          let c' : Fin (m' + 1) → Fin D := fun i => c ⟨i.val, by omega⟩
          have hc' : Function.Injective c' := fun a b h =>
            Fin.ext (by simpa using congrArg Fin.val (hc h))
          have hne0L : c 0 ≠ c last := fun h => by
            have := congrArg Fin.val (hc h); simp [last] at this
          let σ₁ : Equiv.Perm (Fin D) := Equiv.swap (c 0) (c last) * σ
          have hstep₁ : ∀ i : Fin (m' + 1), σ₁ (c' i) =
              c' ⟨(i.val + 1) % (m' + 1), Nat.mod_lt _ (by omega)⟩ := by
            intro i
            simp only [σ₁, Equiv.Perm.mul_apply, c']
            have hs := hstep ⟨i.val, by omega⟩
            rw [hs]
            by_cases him : i.val = m'
            · have h1 : (⟨(i.val + 1) % (m' + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m' + 2)) = last :=
                Fin.ext (by dsimp [last]; rw [him, Nat.mod_eq_of_lt (by omega)])
              have h2 : (⟨(i.val + 1) % (m' + 1), Nat.mod_lt _ (by omega)⟩ : Fin (m' + 1)) = 0 :=
                Fin.ext (by dsimp; rw [him, Nat.mod_self])
              rw [h1, Equiv.swap_apply_right]
              exact congrArg c (Fin.ext (by simpa [Fin.ext_iff] using congrArg Fin.val h2.symm))
            · have hlt1 : i.val + 1 < m' + 1 := by omega
              have h1 : (i.val + 1) % (m' + 2) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              have h2 : (i.val + 1) % (m' + 1) = i.val + 1 := Nat.mod_eq_of_lt hlt1
              have hne0 : c ⟨(i.val + 1) % (m' + 2), Nat.mod_lt _ (by omega)⟩ ≠ c 0 := fun h => by
                have := congrArg Fin.val (hc h); simp [h1] at this
              have hneL : c ⟨(i.val + 1) % (m' + 2), Nat.mod_lt _ (by omega)⟩ ≠ c last := fun h => by
                have := congrArg Fin.val (hc h); simp [h1, last] at this; omega
              rw [Equiv.swap_apply_of_ne_of_ne hne0 hneL]
              congr 1; exact Fin.ext (by simp [h1, h2])
          have hfix₁ : ∀ v : Fin D, (∀ i : Fin (m' + 1), v ≠ c' i) → σ₁ v = v := by
            intro v hv
            simp only [σ₁, Equiv.Perm.mul_apply]
            by_cases hvL : v = c last
            · subst hvL
              have hL := hstep last
              have h0 : (⟨(last.val + 1) % (m' + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m' + 2)) = 0 :=
                Fin.ext (by dsimp [last]; exact Nat.mod_self (m' + 2))
              rw [hL, h0, Equiv.swap_apply_left]
            · have hall : ∀ i : Fin (m' + 2), v ≠ c i := fun i => by
                by_cases hi : i.val < m' + 1
                · exact hv ⟨i.val, hi⟩
                · have : i = last := Fin.ext (by dsimp [last]; omega)
                  exact this ▸ hvL
              rw [hfix v hall, Equiv.swap_apply_of_ne_of_ne (hall 0) hvL]
          have ih_res := ih (by omega) c' hc' σ₁ hstep₁ hfix₁
          have hmul : Equiv.Perm.sign σ₁ = Equiv.Perm.sign (Equiv.swap (c 0) (c last)) * Equiv.Perm.sign σ :=
            map_mul Equiv.Perm.sign _ _
          rw [Equiv.Perm.sign_swap hne0L, ih_res] at hmul
          have hinv : Equiv.Perm.sign σ = (-1 : Units Int) * (-1 : Units Int) ^ m' := by
            have h := congrArg ((-1 : Units Int) * ·) hmul.symm
            simpa [← mul_assoc] using h
          simpa [pow_succ'] using hinv

/-- **Determinant Realizes `immProjPoly F n k` with `+1` Sign (`detPoly_simpleProj_eq_immProjPoly`):**
Over every commutative ring `F`, whenever `1 ≤ n`, `1 ≤ k`, and `1 + (6 * k - 2) * n ≤ D`, the
simple projection `detToImmProjSimpleProj F n k D` maps `detPoly F D` identically to
`immProjPoly F n k`! -/
theorem detPoly_simpleProj_eq_immProjPoly (F : Type) [CommRing F] {n k D : Nat}
    (hn : 0 < n) (hk : 0 < k) (hD : 1 + (6 * k - 2) * n ≤ D) :
    (detToImmProjSimpleProj F n k D hn hk (by omega)).toAlgHom (detPoly F D) = immProjPoly F n k := by
  classical
  let d : Nat := 6 * k - 1
  let N : Nat := 1 + (d - 1) * n
  let R := MvPolynomial (Fin (4 * n * k + n * n * k)) F
  let φ := (detToImmProjSimpleProj F n k D hn hk (by omega)).toAlgHom
  let M : Matrix (Fin D) (Fin D) R := Matrix.of fun r s =>
    entryToPoly F (detToImmProjEntry F n k D hn hk r s)
  have hDpos : 0 < D := by omega
  have hφ_det : φ (detPoly F D) = M.det := by
    rw [detPoly_eq_sum_perm, ← Matrix.det_transpose, Matrix.det_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_zsmul, map_prod]
    simp only [Matrix.transpose_apply, Units.smul_def]
    congr 1
    refine Finset.prod_congr rfl fun r _ => ?_
    unfold φ detToImmProjSimpleProj SimpleProjection.toAlgHom
    simp only [MvPolynomial.aeval_X]
    have hdiv : (flatMatIdx r (σ r)).val / D = r.val := by
      dsimp [flatMatIdx]
      rw [mul_comm r.val D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt (σ r).isLt, add_zero]
    have hmod : (flatMatIdx r (σ r)).val % D = (σ r).val := by
      dsimp [flatMatIdx]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (σ r).isLt]
    have hidx : detToImmProjEntry F n k D hn hk
        ⟨(flatMatIdx r (σ r)).val / D, by rw [hdiv]; exact r.isLt⟩
        ⟨(flatMatIdx r (σ r)).val % D, by rw [hmod]; exact (σ r).isLt⟩ =
        detToImmProjEntry F n k D hn hk r (σ r) := by
      congr 1 <;> exact Fin.ext (by simp [hdiv, hmod])
    rw [hidx]; dsimp only [M, Matrix.of_apply]
    cases detToImmProjEntry F n k D hn hk r (σ r) <;> rfl
  -- Layer-vertex index `vert l u := 1 + (l - 1) * n + u` for `1 ≤ l ≤ d - 1` (`0 < l < d`).
  let vert (l : Nat) (hl1 : 1 ≤ l) (hld : l ≤ d - 1) (u : Fin n) : Fin D :=
    ⟨1 + (l - 1) * n + u.val, by
      have hdn : (d - 1) * n = (6 * k - 2) * n := by dsimp [d]; rw [Nat.sub_sub]
      have : 1 + (l - 1) * n + u.val < 1 + (d - 1) * n := by
        have h1 : (l - 1) + 1 ≤ d - 1 := by omega
        calc 1 + (l - 1) * n + u.val < 1 + (l - 1) * n + n := by omega
          _ = 1 + ((l - 1) + 1) * n := by ring
          _ ≤ 1 + (d - 1) * n := Nat.add_le_add_left (Nat.mul_le_mul_right n h1) 1
      omega⟩
  -- Every permutation `σ` with nonzero product `∏ r, M r (σ r) ≠ 0` is a unique path-cycle of length `d`!
  let PathSeq := Fin (d - 1) → Fin n
  let pathVert (p : PathSeq) (i : Fin d) : Fin D :=
    if hi0 : i.val = 0 then ⟨0, hDpos⟩
    else vert i.val (by omega) (by omega) (p ⟨i.val - 1, by omega⟩)
  have hpathVert_inj : ∀ p : PathSeq, Function.Injective (pathVert p) := by
    intro p i j hEq
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (by omega)
    · simp only [pathVert, hi, hj, ↓reduceDIte, vert] at hEq
      have := Fin.mk.inj hEq; omega
    · simp only [pathVert, hi, hj, ↓reduceDIte, vert] at hEq
      have := Fin.mk.inj hEq; omega
    · simp only [pathVert, hi, hj, ↓reduceDIte, vert] at hEq
      have hv := Fin.mk.inj hEq
      have hsub : (i.val - 1) * n + (p ⟨i.val - 1, by omega⟩).val =
          (j.val - 1) * n + (p ⟨j.val - 1, by omega⟩).val := by omega
      have hdiv := congrArg (· / n) hsub
      rw [mul_comm (i.val - 1) n, mul_comm (j.val - 1) n, Nat.mul_add_div hn, Nat.mul_add_div hn,
        Nat.div_eq_of_lt (p _).isLt, Nat.div_eq_of_lt (p _).isLt] at hdiv
      exact Fin.ext (by omega)
  -- Define the single-cycle permutation `permOfPath p` explicitly!
  let permOfPath (p : PathSeq) : Equiv.Perm (Fin D) :=
    { toFun := fun v =>
        if h : ∃ i : Fin d, pathVert p i = v then
          pathVert p ⟨((Classical.choose h).val + 1) % d, Nat.mod_lt _ (by omega)⟩
        else v
      invFun := fun v =>
        if h : ∃ i : Fin d, pathVert p i = v then
          pathVert p ⟨((Classical.choose h).val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
        else v
      left_inv := fun v => by
        dsimp only
        by_cases h : ∃ i : Fin d, pathVert p i = v
        · simp only [eq_true h, ↓reduceDIte]
          set i₀ := Classical.choose h
          have hi₀ : pathVert p i₀ = v := Classical.choose_spec h
          let i₁ : Fin d := ⟨(i₀.val + 1) % d, Nat.mod_lt _ (by omega)⟩
          split_ifs with h1
          · have hch : (Classical.choose h1).val = i₁.val :=
              congrArg Fin.val (hpathVert_inj p (Classical.choose_spec h1))
            have hback : (⟨((Classical.choose h1).val + d - 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i₀ :=
              Fin.ext (by
                dsimp only; rw [hch]; dsimp [i₁]
                by_cases hlast : i₀.val + 1 = d
                · have h0 : (i₀.val + 1) % d = 0 := by rw [hlast, Nat.mod_self]
                  rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]; omega
                · have hlt : i₀.val + 1 < d := by omega
                  rw [Nat.mod_eq_of_lt hlt]
                  rw [show i₀.val + 1 + d - 1 = i₀.val + d by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt i₀.isLt])
            exact (congrArg (pathVert p) hback).trans hi₀
          · exact absurd ⟨i₁, rfl⟩ h1
        · simp [h]
      right_inv := fun v => by
        dsimp only
        by_cases h : ∃ i : Fin d, pathVert p i = v
        · simp only [eq_true h, ↓reduceDIte]
          set i₀ := Classical.choose h
          have hi₀ : pathVert p i₀ = v := Classical.choose_spec h
          let i₁ : Fin d := ⟨(i₀.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
          split_ifs with h1
          · have hch : (Classical.choose h1).val = i₁.val :=
              congrArg Fin.val (hpathVert_inj p (Classical.choose_spec h1))
            have hfwd : (⟨((Classical.choose h1).val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i₀ :=
              Fin.ext (by
                dsimp only; rw [hch]; dsimp [i₁]
                by_cases h0 : i₀.val = 0
                · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
                    show d - 1 + 1 = d by omega, Nat.mod_self]
                · rw [show i₀.val + d - 1 = (i₀.val - 1) + d by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : i₀.val - 1 < d),
                    show i₀.val - 1 + 1 = i₀.val by omega, Nat.mod_eq_of_lt i₀.isLt])
            exact (congrArg (pathVert p) hfwd).trans hi₀
          · exact absurd ⟨i₁, rfl⟩ h1
        · simp [h] }
  have hperm_step : ∀ (p : PathSeq) (i : Fin d),
      permOfPath p (pathVert p i) = pathVert p ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
    intro p i
    dsimp only [permOfPath, Equiv.coe_fn_mk]
    have hex : ∃ j : Fin d, pathVert p j = pathVert p i := ⟨i, rfl⟩
    simp only [eq_true hex, ↓reduceDIte]
    rw [hpathVert_inj p (Classical.choose_spec hex)]
  have hperm_fix : ∀ (p : PathSeq) (v : Fin D), (∀ i : Fin d, v ≠ pathVert p i) → permOfPath p v = v := by
    intro p v hv
    dsimp only [permOfPath, Equiv.coe_fn_mk]
    have hnot : ¬ ∃ i : Fin d, pathVert p i = v := fun ⟨i, hi⟩ => hv i hi.symm
    simp only [eq_false hnot, ↓reduceDIte]
  have hperm_sign : ∀ p : PathSeq, Equiv.Perm.sign (permOfPath p) = 1 := by
    intro p
    rw [perm_cycle_sign (by omega) (pathVert p) (hpathVert_inj p) (permOfPath p)
      (hperm_step p) (hperm_fix p)]
    have heven : d - 1 = 2 * (3 * k - 1) := by dsimp [d]; omega
    rw [heven, pow_mul]
    simp
  have hperm_inj : Function.Injective permOfPath := by
    intro p₁ p₂ hEq
    funext idx
    -- Induct on `idx.val` to show `pathVert p₁ ⟨idx.val + 1, _⟩ = pathVert p₂ ⟨idx.val + 1, _⟩`.
    have hind : ∀ (t : Nat) (ht : t < d), pathVert p₁ ⟨t, ht⟩ = pathVert p₂ ⟨t, ht⟩ := by
      intro t
      induction t with
      | zero => intro _; simp [pathVert]
      | succ t' ih =>
          intro ht
          have h1 := hperm_step p₁ ⟨t', by omega⟩
          have h2 := hperm_step p₂ ⟨t', by omega⟩
          rw [hEq, ih (by omega)] at h1
          have hmod : (t' + 1) % d = t' + 1 := Nat.mod_eq_of_lt ht
          simpa [hmod] using h1.symm.trans h2
    have hv := hind (idx.val + 1) (by omega)
    simp only [pathVert, Nat.add_one_ne_zero, ↓reduceDIte, vert, Nat.add_sub_cancel, Fin.eta] at hv
    have hv' := Fin.mk.inj hv
    exact Fin.ext (by omega)
  -- Characterize non-vanishing permutations in `M.det`: ONLY `permOfPath p`!
  have hzero_nonpath : ∀ σ : Equiv.Perm (Fin D), (∀ p : PathSeq, σ ≠ permOfPath p) →
      (∏ r : Fin D, M r (σ r)) = 0 := by
    intro σ hnot
    by_contra hne0
    have hnz : ∀ r : Fin D, M r (σ r) ≠ 0 := fun r => fun h0 =>
      hne0 (Finset.prod_eq_zero (Finset.mem_univ r) h0)
    -- Helper: non-zero off-diagonal edges strictly advance the layer (`0 → 1 → ... → d-1 → 0`)!
    have h0_layer1 : 1 ≤ (σ ⟨0, hDpos⟩).val ∧ (σ ⟨0, hDpos⟩).val < 1 + n := by
      have h := hnz ⟨0, hDpos⟩
      dsimp only [M, Matrix.of_apply, detToImmProjEntry] at h
      simp only [↓reduceIte] at h
      by_contra hbad
      simp only [eq_false hbad, ↓reduceDIte] at h; exact h (by simp [entryToPoly])
    have hlayer_adv : ∀ (r : Fin D), 1 ≤ r.val → r.val < N → σ r ≠ r →
        let lR := (r.val - 1) / n + 1
        if lR = d - 1 then (σ r).val = 0
        else 1 ≤ (σ r).val ∧ (σ r).val < N ∧ ((σ r).val - 1) / n + 1 = lR + 1 := by
      intro r hr1 hrN hne lR
      have h := hnz r
      dsimp only [M, Matrix.of_apply, detToImmProjEntry] at h
      have hr0 : r.val ≠ 0 := by omega
      have hne' : r ≠ σ r := hne.symm
      have hrN' : r.val < 1 + (6 * k - 1 - 1) * n := hrN
      simp only [eq_false hr0, ↓reduceIte, eq_true hrN', ↓reduceDIte, eq_false hne'] at h
      by_cases hlast : lR = d - 1
      · have hlast' : (r.val - 1) / n + 1 = 6 * k - 1 - 1 := hlast
        simp only [eq_true hlast', ↓reduceDIte] at h
        simp only [eq_true hlast, ↓reduceIte]
        by_contra hs0
        simp only [eq_false hs0, ↓reduceIte] at h; exact h (by simp [entryToPoly])
      · have hlast' : ¬ (r.val - 1) / n + 1 = 6 * k - 1 - 1 := hlast
        simp only [eq_false hlast', ↓reduceDIte] at h
        simp only [eq_false hlast, ↓reduceIte]
        by_contra hbad
        have hbad' : ¬ (1 ≤ (σ r).val ∧ (σ r).val < 1 + (6 * k - 1 - 1) * n ∧
            ((σ r).val - 1) / n + 1 = (r.val - 1) / n + 1 + 1) := hbad
        simp only [eq_false hbad', ↓reduceDIte] at h; exact h (by simp [entryToPoly])
    have hpad_fix : ∀ r : Fin D, N ≤ r.val → σ r = r := by
      intro r hrN
      have h := hnz r
      dsimp only [M, Matrix.of_apply, detToImmProjEntry] at h
      have hr0 : r.val ≠ 0 := by omega
      have hnotN : ¬ r.val < 1 + (6 * k - 1 - 1) * n := by dsimp [N, d] at hrN; omega
      simp only [eq_false hr0, ↓reduceIte, eq_false hnotN, ↓reduceDIte] at h
      by_contra hne
      have hne' : r ≠ σ r := Ne.symm hne
      simp only [eq_false hne', ↓reduceIte] at h; exact h (by simp [entryToPoly])
    -- Trace the orbit of `0` under `σ`: `v_t := σ^[t] 0` lies in layer `t` for `1 ≤ t ≤ d - 1`
    -- and returns to `0` at `t = d`.
    have horb : ∀ t : Nat, t ≤ d - 1 →
        (t = 0 → (σ^[t] ⟨0, hDpos⟩).val = 0) ∧
        (1 ≤ t → 1 ≤ (σ^[t] ⟨0, hDpos⟩).val ∧ (σ^[t] ⟨0, hDpos⟩).val < N ∧
          ((σ^[t] ⟨0, hDpos⟩).val - 1) / n + 1 = t) := by
      intro t
      induction t with
      | zero => intro _; exact ⟨fun _ => rfl, fun h => by omega⟩
      | succ t' ih =>
          intro ht
          refine ⟨fun h => by omega, fun _ => ?_⟩
          cases t' with
          | zero =>
              have h1 := h0_layer1
              have h1N : 1 + n ≤ N := by
                dsimp [N, d]; have : 1 ≤ 6 * k - 1 - 1 := by omega
                nlinarith
              simp only [Nat.zero_add, Function.iterate_one]
              refine ⟨h1.1, by omega, ?_⟩
              have hlt : (σ ⟨0, hDpos⟩).val - 1 < n := by omega
              simp [Nat.div_eq_of_lt hlt]
          | succ m =>
              obtain ⟨h1, hN, hlay⟩ := (ih (by omega)).2 (by omega)
              have hne_fix : σ (σ^[m + 1] ⟨0, hDpos⟩) ≠ σ^[m + 1] ⟨0, hDpos⟩ := by
                intro hfix
                have hdown : ∀ r : Nat, σ^[r] ⟨0, hDpos⟩ = σ^[m + 1] ⟨0, hDpos⟩ →
                    ⟨0, hDpos⟩ = σ^[m + 1] ⟨0, hDpos⟩ := by
                  intro r
                  induction r with
                  | zero => exact id
                  | succ r' ihr =>
                      intro hr
                      apply ihr; apply σ.injective
                      rw [← Function.iterate_succ_apply' σ, hr, hfix]
                have h0eq := hdown (m + 1) rfl
                have hval : (0 : Nat) = (σ^[m + 1] ⟨0, hDpos⟩).val := congrArg Fin.val h0eq
                omega
              have hadv := hlayer_adv (σ^[m + 1] ⟨0, hDpos⟩) h1 hN hne_fix
              have hne_m : m + 1 ≠ d - 1 := by omega
              simp only [hlay, eq_false hne_m, ↓reduceIte] at hadv
              simpa [Function.iterate_succ_apply'] using hadv
    -- Extract the path `p : PathSeq` from `σ^[t] 0`!
    let p : PathSeq := fun idx => ⟨((σ^[idx.val + 1] ⟨0, hDpos⟩).val - 1) % n, Nat.mod_lt _ hn⟩
    have hpath_eq : ∀ i : Fin d, pathVert p i = σ^[i.val] ⟨0, hDpos⟩ := by
      intro i
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]; rfl
      · have hle : i.val ≤ d - 1 := by omega
        obtain ⟨h1, hN, hlay⟩ := (horb i.val hle).2 (by omega)
        apply Fin.ext
        simp only [pathVert, hi0, ↓reduceDIte, vert, p, show i.val - 1 + 1 = i.val by omega]
        have hdm := Nat.div_add_mod ((σ^[i.val] ⟨0, hDpos⟩).val - 1) n
        have hdiv : ((σ^[i.val] ⟨0, hDpos⟩).val - 1) / n = i.val - 1 := by omega
        rw [hdiv, mul_comm] at hdm; omega
    -- At `i = d - 1`, `σ (pathVert p (d - 1)) = 0`!
    have hclose0 : σ (pathVert p ⟨d - 1, by omega⟩) = ⟨0, hDpos⟩ := by
      rw [hpath_eq]
      obtain ⟨h1, hN, hlay⟩ := (horb (d - 1) le_rfl).2 (by omega)
      have hne_fix : σ (σ^[d - 1] ⟨0, hDpos⟩) ≠ σ^[d - 1] ⟨0, hDpos⟩ := by
        intro hfix
        have hdown : ∀ r : Nat, σ^[r] ⟨0, hDpos⟩ = σ^[d - 1] ⟨0, hDpos⟩ →
            ⟨0, hDpos⟩ = σ^[d - 1] ⟨0, hDpos⟩ := by
          intro r; induction r with
          | zero => exact id
          | succ r' ihr =>
              intro hr; apply ihr; apply σ.injective
              rw [← Function.iterate_succ_apply' σ, hr, hfix]
        have := congrArg Fin.val (hdown (d - 1) rfl); dsimp at this; omega
      have hadv := hlayer_adv (σ^[d - 1] ⟨0, hDpos⟩) h1 hN hne_fix
      simp only [hlay, ↓reduceIte] at hadv
      exact Fin.ext hadv
    -- Every vertex outside `range (pathVert p)` MUST be fixed by `σ` (acyclic strictly increasing layers)!
    have hout_fix : ∀ v : Fin D, (∀ i : Fin d, v ≠ pathVert p i) → σ v = v := by
      intro v hv
      by_cases hvN : N ≤ v.val
      · exact hpad_fix v hvN
      · have hv0 : v.val ≠ 0 := fun h => hv ⟨0, by omega⟩ (Fin.ext (by simp [pathVert, h]))
        -- Strong downward induction on layer `(v.val - 1) / n + 1` from `d - 1` down to `1`!
        suffices hdesc : ∀ (gap : Nat) (w : Fin D), 1 ≤ w.val → w.val < N →
            (∀ i : Fin d, w ≠ pathVert p i) → (d - 1) - ((w.val - 1) / n + 1) = gap → σ w = w by
          exact hdesc ((d - 1) - ((v.val - 1) / n + 1)) v (by omega) (by omega) hv rfl
        intro gap
        induction gap with
        | zero =>
            intro w hw1 hwN hwout hgap
            by_contra hne
            have hlay : (w.val - 1) / n + 1 = d - 1 := by
              have hdiv_lt : (w.val - 1) / n < d - 1 :=
                Nat.div_lt_of_lt_mul (by dsimp [N] at hwN; rw [mul_comm]; omega)
              omega
            have hadv := hlayer_adv w hw1 hwN hne
            simp only [hlay, ↓reduceIte] at hadv
            have hw_eq : σ w = σ (pathVert p ⟨d - 1, by omega⟩) := (Fin.ext hadv).trans hclose0.symm
            exact hwout ⟨d - 1, by omega⟩ (σ.injective hw_eq)
        | succ g ihg =>
            intro w hw1 hwN hwout hgap
            by_contra hne
            have hdiv_lt : (w.val - 1) / n < d - 1 :=
              Nat.div_lt_of_lt_mul (by dsimp [N] at hwN; rw [mul_comm]; omega)
            have hne_last : (w.val - 1) / n + 1 ≠ d - 1 := by omega
            have hadv := hlayer_adv w hw1 hwN hne
            simp only [hne_last, ↓reduceIte] at hadv
            -- `σ w` cannot lie on `pathVert p` (every path vertex has its preimage on the path!)
            have hσw_out : ∀ i : Fin d, σ w ≠ pathVert p i := by
              intro i hhit
              by_cases hi0 : i.val = 0
              · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
                rw [hi_eq] at hhit; simp [pathVert] at hhit; omega
              · have hprev_step : σ (pathVert p ⟨i.val - 1, by omega⟩) = pathVert p i := by
                  rw [hpath_eq, hpath_eq, ← Function.iterate_succ_apply' σ]
                  congr 1; dsimp only; omega
                exact hwout ⟨i.val - 1, by omega⟩ (σ.injective (hhit.trans hprev_step.symm))
            have hσw_fix := ihg (σ w) hadv.1 hadv.2.1 hσw_out (by omega)
            exact hne (σ.injective hσw_fix.symm).symm
    -- Therefore `σ = permOfPath p`, contradicting `hnot p`!
    apply hnot p
    ext v
    by_cases h : ∃ i : Fin d, v = pathVert p i
    · obtain ⟨i, rfl⟩ := h
      rw [hperm_step p i]
      by_cases hlast : i.val + 1 = d
      · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have h0_eq : (⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [hlast, Nat.mod_self]
        rw [h0_eq]; conv_lhs => rw [hi_eq]
        rw [hclose0]; rfl
      · have hlt : i.val + 1 < d := by omega
        have hmod : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt hlt
        rw [hpath_eq, hpath_eq, ← Function.iterate_succ_apply' σ]; congr 2; exact hmod.symm
    · push Not at h
      rw [hout_fix v h, hperm_fix p v h]
  -- Evaluate `M.det` by summing strictly over `p : PathSeq`!
  rw [hφ_det, ← Matrix.det_transpose, Matrix.det_apply]
  have hsum_paths :
      (∑ σ : Equiv.Perm (Fin D), (Equiv.Perm.sign σ : Int) • ∏ r : Fin D, M r (σ r)) =
      ∑ p : PathSeq, ∏ i : Fin d,
        M (pathVert p i) (pathVert p ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
    rw [← Finset.sum_subset (s₁ := Finset.univ.image permOfPath) (Finset.subset_univ _)]
    · rw [Finset.sum_image (fun a _ b _ h => hperm_inj h)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hperm_sign p, Units.val_one, one_zsmul]
      rw [← Finset.prod_subset (s₁ := Finset.univ.image (pathVert p)) (Finset.subset_univ _)]
      · rw [Finset.prod_image (fun a _ b _ h => hpathVert_inj p h)]
        exact Finset.prod_congr rfl fun i _ => by rw [hperm_step p i]
      · intro r _ hrnot
        have hout : ∀ i : Fin d, r ≠ pathVert p i := fun i h =>
          hrnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)
        rw [hperm_fix p r hout]
        have hr0 : r.val ≠ 0 := fun h => hout ⟨0, by omega⟩ (Fin.ext (by simp [pathVert, h]))
        dsimp only [M, Matrix.of_apply, detToImmProjEntry]
        by_cases hrN : r.val < N <;> simp [hr0, entryToPoly]
    · intro σ _ hnot_img
      have hnot : ∀ p : PathSeq, σ ≠ permOfPath p := fun p h =>
        hnot_img (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, h.symm⟩)
      rw [hzero_nonpath σ hnot, smul_zero]
  simp only [Matrix.transpose_apply, Units.smul_def]
  rw [hsum_paths]
  -- Compare each path product with the `(0, 0)`-entry of the `d`-matrix product in `kns16_claim24`!
  let ML (l : Fin d) : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun u v => entryToPoly F (immProjLayerEntry F n k l u v)
  have hprod_path_eq : ∀ p : PathSeq,
      (∏ i : Fin d, M (pathVert p i) (pathVert p ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩)) =
      ML ⟨0, by omega⟩ ⟨0, hn⟩ (p ⟨0, by omega⟩) *
        (∏ j : Fin (d - 2), ML ⟨j.val + 1, by omega⟩ (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩)) *
        ML ⟨d - 1, by omega⟩ (p ⟨d - 2, by omega⟩) ⟨0, hn⟩ := by
    intro p
    have hfactor : ∀ i : Fin d,
        M (pathVert p i) (pathVert p ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) =
        if h0 : i.val = 0 then ML ⟨0, by omega⟩ ⟨0, hn⟩ (p ⟨0, by omega⟩)
        else if hL : i.val = d - 1 then ML ⟨d - 1, by omega⟩ (p ⟨d - 2, by omega⟩) ⟨0, hn⟩
        else ML i (p ⟨i.val - 1, by omega⟩) (p ⟨i.val, by omega⟩) := by
      intro i
      by_cases h0 : i.val = 0
      · have hi0 : pathVert p i = ⟨0, hDpos⟩ := by simp [pathVert, h0]
        have hi1 : pathVert p ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ =
            vert 1 le_rfl (by dsimp [d]; omega) (p ⟨0, by omega⟩) := by
          have hm : (i.val + 1) % d = 1 := by rw [h0]; exact Nat.mod_eq_of_lt (by dsimp [d]; omega)
          simp [pathVert, hm]
        rw [hi0, hi1]
        simp only [h0, ↓reduceDIte]
        dsimp only [M, ML, Matrix.of_apply, detToImmProjEntry, vert]
        simp
      · by_cases hL : i.val = d - 1
        · have hd1_ne : d - 1 ≠ 0 := by dsimp [d]; omega
          have hiL : pathVert p i = vert (d - 1) (by dsimp [d]; omega) le_rfl (p ⟨d - 2, by omega⟩) := by
            simp [pathVert, hL, hd1_ne, show d - 1 - 1 = d - 2 by omega]
          have hiN : pathVert p ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ = ⟨0, hDpos⟩ := by
            have hm : (i.val + 1) % d = 0 := by rw [show i.val + 1 = d by omega, Nat.mod_self]
            simp [pathVert, hm]
          rw [hiL, hiN]
          simp only [hL, hd1_ne, ↓reduceDIte]
          dsimp only [M, ML, Matrix.of_apply, detToImmProjEntry]
          have hsub2 : d - 1 - 1 = d - 2 := by dsimp [d]; omega
          have hne0 : (vert (d - 1) (by dsimp [d]; omega) le_rfl (p ⟨d - 2, by omega⟩)).val ≠ 0 := by
            dsimp [vert]; omega
          have hltN : (vert (d - 1) (by dsimp [d]; omega) le_rfl (p ⟨d - 2, by omega⟩)).val <
              1 + (6 * k - 1 - 1) * n := by
            have hu := (p ⟨d - 2, by omega⟩).isLt
            have h1 : (d - 2) + 1 = d - 1 := by dsimp [d]; omega
            dsimp [vert]; rw [hsub2]
            calc 1 + (d - 2) * n + (p ⟨d - 2, by omega⟩).val
                < 1 + (d - 2) * n + n := by omega
              _ = 1 + ((d - 2) + 1) * n := by ring
              _ = 1 + (6 * k - 1 - 1) * n := by rw [h1]
          have hne_eq : vert (d - 1) (by dsimp [d]; omega) le_rfl (p ⟨d - 2, by omega⟩) ≠ ⟨0, hDpos⟩ :=
            fun h => hne0 (congrArg Fin.val h)
          have hdiv : ((vert (d - 1) (by dsimp [d]; omega) le_rfl (p ⟨d - 2, by omega⟩)).val - 1) / n + 1 =
              6 * k - 1 - 1 := by
            dsimp [vert]; rw [hsub2]
            rw [show 1 + (d - 2) * n + (p ⟨d - 2, by omega⟩).val - 1 =
              n * (d - 2) + (p ⟨d - 2, by omega⟩).val by rw [mul_comm]; omega,
              Nat.mul_add_div hn, Nat.div_eq_of_lt (p ⟨d - 2, by omega⟩).isLt]; dsimp [d]; omega
          have hmod : ((vert (d - 1) (by dsimp [d]; omega) le_rfl (p ⟨d - 2, by omega⟩)).val - 1) % n =
              (p ⟨d - 2, by omega⟩).val := by
            dsimp [vert]; rw [hsub2]
            rw [show 1 + (d - 2) * n + (p ⟨d - 2, by omega⟩).val - 1 =
              (d - 2) * n + (p ⟨d - 2, by omega⟩).val by omega,
              Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (p ⟨d - 2, by omega⟩).isLt]
          simp only [eq_false hne0, ↓reduceIte, eq_true hltN, ↓reduceDIte, eq_false hne_eq, hdiv,
            hmod, Fin.eta]
          rfl
        · have hi1 : pathVert p i = vert i.val (by omega) (by omega) (p ⟨i.val - 1, by omega⟩) := by
            simp [pathVert, h0]
          have hm : (i.val + 1) % d = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hi2 : pathVert p ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩ =
              vert (i.val + 1) (by omega) (by omega) (p ⟨i.val, by omega⟩) := by
            simp [pathVert, hm]
          have hne_rs : vert i.val (by omega) (by omega) (p ⟨i.val - 1, by omega⟩) ≠
              vert (i.val + 1) (by omega) (by omega) (p ⟨i.val, by omega⟩) := by
            intro h
            have hi_eq := hpathVert_inj p (hi1.trans (h.trans hi2.symm))
            have := congrArg Fin.val hi_eq; simp [hm] at this
          rw [hi1, hi2]
          simp only [h0, hL, ↓reduceDIte]
          dsimp only [M, ML, Matrix.of_apply, detToImmProjEntry]
          have hne0 : (vert i.val (by omega) (by omega) (p ⟨i.val - 1, by omega⟩)).val ≠ 0 := by
            dsimp [vert]; omega
          have hlt1 : (vert i.val (by omega) (by omega) (p ⟨i.val - 1, by omega⟩)).val <
              1 + (6 * k - 1 - 1) * n := by
            have hu := (p ⟨i.val - 1, by omega⟩).isLt
            have h1 : (i.val - 1) + 1 ≤ d - 1 := by omega
            dsimp [vert]
            calc 1 + (i.val - 1) * n + (p ⟨i.val - 1, by omega⟩).val
                < 1 + (i.val - 1) * n + n := by omega
              _ = 1 + ((i.val - 1) + 1) * n := by ring
              _ ≤ 1 + (d - 1) * n := Nat.add_le_add_left (Nat.mul_le_mul_right n h1) 1
          have hlt2 : (vert (i.val + 1) (by omega) (by omega) (p ⟨i.val, by omega⟩)).val <
              1 + (6 * k - 1 - 1) * n := by
            have hu := (p ⟨i.val, by omega⟩).isLt
            have h1 : i.val + 1 ≤ d - 1 := by omega
            dsimp [vert]
            calc 1 + i.val * n + (p ⟨i.val, by omega⟩).val
                < 1 + i.val * n + n := by omega
              _ = 1 + (i.val + 1) * n := by ring
              _ ≤ 1 + (d - 1) * n := Nat.add_le_add_left (Nat.mul_le_mul_right n h1) 1
          have hdiv1 : ((vert i.val (by omega) (by omega) (p ⟨i.val - 1, by omega⟩)).val - 1) / n + 1 =
              i.val := by
            dsimp [vert]
            rw [show 1 + (i.val - 1) * n + (p ⟨i.val - 1, by omega⟩).val - 1 =
              n * (i.val - 1) + (p ⟨i.val - 1, by omega⟩).val by rw [mul_comm]; omega,
              Nat.mul_add_div hn, Nat.div_eq_of_lt (p ⟨i.val - 1, by omega⟩).isLt]; omega
          have hmod1 : ((vert i.val (by omega) (by omega) (p ⟨i.val - 1, by omega⟩)).val - 1) % n =
              (p ⟨i.val - 1, by omega⟩).val := by
            dsimp [vert]
            rw [show 1 + (i.val - 1) * n + (p ⟨i.val - 1, by omega⟩).val - 1 =
              (i.val - 1) * n + (p ⟨i.val - 1, by omega⟩).val by omega,
              Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (p ⟨i.val - 1, by omega⟩).isLt]
          have hdiv2 : ((vert (i.val + 1) (by omega) (by omega) (p ⟨i.val, by omega⟩)).val - 1) / n + 1 =
              i.val + 1 := by
            dsimp [vert]
            rw [show 1 + i.val * n + (p ⟨i.val, by omega⟩).val - 1 =
              n * i.val + (p ⟨i.val, by omega⟩).val by rw [mul_comm]; omega,
              Nat.mul_add_div hn, Nat.div_eq_of_lt (p ⟨i.val, by omega⟩).isLt]
          have hmod2 : ((vert (i.val + 1) (by omega) (by omega) (p ⟨i.val, by omega⟩)).val - 1) % n =
              (p ⟨i.val, by omega⟩).val := by
            dsimp [vert]
            rw [show 1 + i.val * n + (p ⟨i.val, by omega⟩).val - 1 =
              i.val * n + (p ⟨i.val, by omega⟩).val by omega,
              Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (p ⟨i.val, by omega⟩).isLt]
          have hL' : ¬ i.val = 6 * k - 1 - 1 := hL
          have hs_ok : 1 ≤ (vert (i.val + 1) (by omega) (by omega) (p ⟨i.val, by omega⟩)).val ∧
              (vert (i.val + 1) (by omega) (by omega) (p ⟨i.val, by omega⟩)).val < 1 + (6 * k - 1 - 1) * n ∧
              ((vert (i.val + 1) (by omega) (by omega) (p ⟨i.val, by omega⟩)).val - 1) / n + 1 =
                i.val + 1 := ⟨by dsimp [vert]; omega, hlt2, hdiv2⟩
          simp only [eq_false hne0, ↓reduceIte, eq_true hlt1, ↓reduceDIte, eq_false hne_rs,
            hdiv1, eq_false hL', eq_true hs_ok, hmod1, hmod2, Fin.eta]
    simp_rw [hfactor]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d)),
      ← Finset.mul_prod_erase (Finset.univ.erase ⟨0, by omega⟩) _
        (Finset.mem_erase.mpr ⟨by intro h; have := Fin.mk.inj h; dsimp [d] at this; omega,
          Finset.mem_univ (⟨d - 1, by omega⟩ : Fin d)⟩)]
    have hmid : (∏ x ∈ (Finset.univ.erase (⟨0, by omega⟩ : Fin d)).erase ⟨d - 1, by omega⟩,
        if h0 : x.val = 0 then ML ⟨0, by omega⟩ ⟨0, hn⟩ (p ⟨0, by omega⟩)
        else if hL : x.val = d - 1 then ML ⟨d - 1, by omega⟩ (p ⟨d - 2, by omega⟩) ⟨0, hn⟩
        else ML x (p ⟨x.val - 1, by omega⟩) (p ⟨x.val, by omega⟩)) =
        ∏ j : Fin (d - 2), ML ⟨j.val + 1, by omega⟩ (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, by omega⟩) := by
      refine Finset.prod_bij (fun x hx => ⟨x.val - 1, by
          have h1 := (Finset.mem_erase.mp hx).1
          have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hx_neL : x.val ≠ d - 1 := fun h => h1 (Fin.ext h)
          have hx_ne0 : x.val ≠ 0 := fun h => h2 (Fin.ext h)
          omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb heq => by
          have ha0 : a.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
          have hb0 : b.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1 (Fin.ext h)
          have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
        (fun j _ => ⟨⟨j.val + 1, by omega⟩,
          Finset.mem_erase.mpr ⟨by intro h; have := Fin.mk.inj h; omega,
            Finset.mem_erase.mpr ⟨by intro h; have := Fin.mk.inj h; omega, Finset.mem_univ _⟩⟩,
          Fin.ext rfl⟩)
        fun x hx => by
          have hx_neL : x.val ≠ d - 1 := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
          have hx_ne0 : x.val ≠ 0 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Fin.ext h)
          simp only [hx_ne0, hx_neL, ↓reduceDIte, show x.val - 1 + 1 = x.val by omega, Fin.eta]
    rw [hmid]
    have hd_ne0 : d - 1 ≠ 0 := by dsimp [d]; omega
    simp only [↓reduceDIte, hd_ne0]; ring
  simp_rw [hprod_path_eq]
  -- Expand `(prodMatList ((List.finRange d).map ML)) 0 0` into the exact same sum over `p : PathSeq`!
  have hmat_expand : ∀ (t : Nat) (ht1 : 1 ≤ t) (htd : t ≤ d) (a b : Fin n),
      (prodMatList (((List.finRange d).take t).map ML)) a b =
      ∑ q : Fin (t - 1) → Fin n,
        if ht_eq : t = 1 then ML ⟨0, by omega⟩ a b
        else
          ML ⟨0, by omega⟩ a (q ⟨0, by omega⟩) *
            (∏ j : Fin (t - 2), ML ⟨j.val + 1, by omega⟩ (q ⟨j.val, by omega⟩) (q ⟨j.val + 1, by omega⟩)) *
            ML ⟨t - 1, by omega⟩ (q ⟨t - 2, by omega⟩) b := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t' ih =>
        intro _ htd a b
        cases t' with
        | zero =>
            have htk : (List.finRange d).take 1 = [⟨0, by omega⟩] := by
              apply List.ext_getElem <;> simp [show 1 ≤ d by omega]
            rw [htk]; simp [prodMatList]
        | succ m =>
            have htk : (List.finRange d).take (m + 2) =
                (List.finRange d).take (m + 1) ++ [⟨m + 1, by omega⟩] := by
              apply List.ext_getElem
              · simp; omega
              · intro idx h1 h2
                by_cases hlt : idx < m + 1
                · rw [List.getElem_append_left (by simp; omega)]; simp [List.getElem_take]
                · have heq : idx = m + 1 := by simp at h1; omega
                  subst heq; rw [List.getElem_append_right (by simp)]
                  simp [List.getElem_take, Nat.min_eq_left (by omega : m + 1 ≤ d)]
            rw [htk, List.map_append, List.map_singleton, prodMatList_append, prodMatList,
              prodMatList, Matrix.mul_one, Matrix.mul_apply]
            simp_rw [ih (by omega) (by omega) a]
            -- Combine `∑ u : Fin n, (∑ q : Fin m → Fin n, ...) * ML (m+1) u b` into `∑ q' : Fin (m+1) → Fin n, ...`!
            let splitEquiv : (Fin (m + 1) → Fin n) ≃ (Fin m → Fin n) × Fin n :=
              { toFun := fun q => (fun i => q ⟨i.val, by omega⟩, q ⟨m, by omega⟩)
                invFun := fun p i => if h : i.val < m then p.1 ⟨i.val, h⟩ else p.2
                left_inv := fun q => by
                  funext i; by_cases h : i.val < m
                  · simp [h]
                  · have : i = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
                    simp [this]
                right_inv := fun ⟨q, u⟩ => by
                  refine Prod.ext (funext fun i => by simp [i.isLt]) (by simp) }
            refine Eq.trans ?_ (Equiv.sum_comp splitEquiv.symm (fun q : Fin (m + 1) → Fin n =>
              if ht_eq : m + 2 = 1 then ML ⟨0, by omega⟩ a b
              else ML ⟨0, by omega⟩ a (q ⟨0, by omega⟩) *
                (∏ j : Fin m, ML ⟨j.val + 1, by omega⟩ (q ⟨j.val, by omega⟩)
                  (q ⟨j.val + 1, by omega⟩)) *
                ML ⟨m + 1, by omega⟩ (q ⟨m, by omega⟩) b))
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            cases m with
            | zero =>
                simp [splitEquiv]
            | succ m' =>
                simp only [show m' + 2 ≠ 1 by omega, show m' + 3 ≠ 1 by omega, ↓reduceDIte]
                -- Peel last factor `j = m'` from `∏ j : Fin (m' + 1)`!
                have hprod_succ : (∏ j : Fin (m' + 1),
                    ML ⟨j.val + 1, by omega⟩
                      (splitEquiv.symm (q, u) ⟨j.val, by omega⟩)
                      (splitEquiv.symm (q, u) ⟨j.val + 1, by omega⟩)) =
                    (∏ j : Fin m', ML ⟨j.val + 1, by omega⟩ (q ⟨j.val, by omega⟩) (q ⟨j.val + 1, by omega⟩)) *
                      ML ⟨m' + 1, by omega⟩ (q ⟨m', by omega⟩) u := by
                  rw [Fin.prod_univ_castSucc]
                  congr 1
                  · refine Finset.prod_congr rfl fun j _ => ?_
                    simp [splitEquiv, j.isLt]
                  · simp [splitEquiv]
                rw [hprod_succ]
                have h0lt : 0 < m' + 1 := Nat.succ_pos _
                have hnotlt : ¬ m' + 1 < m' + 1 := Nat.lt_irrefl _
                have hsub1 : m' + 2 - 1 = m' + 1 := by omega
                have hsub2 : m' + 2 - 2 = m' := by omega
                simp only [splitEquiv, Equiv.coe_fn_symm_mk, h0lt, hnotlt, ↓reduceDIte, hsub1, hsub2]
                congr 1; exact mul_assoc _ _ _
  have hexp_d := hmat_expand d (by dsimp [d]; omega) le_rfl ⟨0, hn⟩ ⟨0, hn⟩
  have hd_ne1 : d ≠ 1 := by dsimp [d]; omega
  simp only [hd_ne1, ↓reduceDIte,
    List.take_of_length_le (by simp : (List.finRange d).length ≤ d)] at hexp_d
  rw [← hexp_d]
  -- Match `(prodMatList ((List.finRange d).map ML)) 0 0 = immProjPoly F n k` via `kns16_claim24`!
  have hclaim24 := kns16_claim24_immProj_simpleProj F hn hk
  rw [← hclaim24]
  unfold immPoly
  have hmap_prod : ∀ ms : List (Matrix (Fin n) (Fin n) (MvPolynomial (Fin (d * (n * n))) F)),
      (prodMatList ms).map (immSimpleProj F n k hn hk).toAlgHom =
        prodMatList (ms.map (Matrix.map · (immSimpleProj F n k hn hk).toAlgHom)) := by
    intro ms; induction ms with
    | nil => apply Matrix.ext; intro i j; by_cases h : i = j <;> simp [prodMatList, h]
    | cons A rest ih =>
        simp only [prodMatList, List.map_cons, ← ih]
        apply Matrix.ext; intro i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have h1 := congrArg (fun A : Matrix (Fin n) (Fin n) R => A ⟨0, hn⟩ ⟨0, hn⟩)
    (hmap_prod ((List.finRange d).map (immLayerMat F (n := n) (d := d))))
  simp only [Matrix.map_apply, List.map_map] at h1
  rw [h1]
  have hlist_eq : (List.finRange d).map ML =
      (List.finRange d).map ((fun x => x.map (immSimpleProj F n k hn hk).toAlgHom) ∘
        immLayerMat F (n := n) (d := d)) := by
    refine List.map_congr_left fun l _ => ?_
    apply Matrix.ext; intro u v
    exact (immSimpleProj_immVarIdx F hn hk l u v).symm
  rw [hlist_eq]

/-- **KNS Corollary 27 / STACS Corollary 38 (`kns16_cor27_det_multilinear_sps_exp_lb`):**
Over every field `[Field F]`, for every matrix dimension `D : Nat` and `k : Nat` with `1 ≤ k` and
`1 + (6 * k - 2) * 11 ≤ D` (equivalently `66 * k - 21 ≤ D`), every syntactic multilinear `ΣΠΣ`
circuit `C` computing `PNP.MultilinearFormulaAndLogProdCore.detPoly F D` has top fan-in `s`
satisfying `11 ^ (k / 300) ≤ s * (k + 1)`. In particular, setting `k = (D + 21) / 66` for
`45 ≤ D` yields an unconditional `2^{Ω(D)}` multilinear `ΣΠΣ` lower bound for `detPoly F D`
over every field `F`! -/
theorem kns16_cor27_det_multilinear_sps_exp_lb (F : Type) [Field F] {D k : Nat}
    (hk : 1 ≤ k) (hD : 1 + (6 * k - 2) * 11 ≤ D)
    (C : Depth3SPSCircuit F (D * D)) (hml : IsMultilinearSPS C)
    (hC : C.toMvPoly = detPoly F D) :
    ((11 : ℝ) / (4 * Real.exp 1)) ^ k ≤ (C.topFanIn : ℝ) * ((k : ℝ) + 1) ∧
    11 ^ (k / 300) ≤ C.topFanIn * (k + 1) := by
  let π := detToImmProjSimpleProj F 11 k D (by omega) hk (by omega)
  let C' := C.applySimpleProj π
  have hml' : IsMultilinearSPS C' := C.isMultilinear_applySimpleProj π hml
  have hC' : C'.toMvPoly = immProjPoly F 11 k := by
    rw [Depth3SPSCircuit.toMvPoly_applySimpleProj, hC]
    exact detPoly_simpleProj_eq_immProjPoly F (by omega) hk hD
  have hfan : C'.topFanIn = C.topFanIn := by
    simp [C', Depth3SPSCircuit.applySimpleProj, Depth3SPSCircuit.topFanIn]
  simpa [hfan] using kns16_thm4_immProj_multilinear_sps_lb F (by omega : 11 ≤ 11) C' hml' hC'

/-- Clean `2^{Ω(D)}` specialization of Corollary 27/38 for `detPoly F D` over every field `F`
for all `45 ≤ D` (taking `k = (D + 21) / 66`, using `2^3 = 8 ≤ 11`). -/
theorem kns16_cor27_det_multilinear_sps_two_pow_lb (F : Type) [Field F] {D : Nat} (hD : 45 ≤ D)
    (C : Depth3SPSCircuit F (D * D)) (hml : IsMultilinearSPS C)
    (hC : C.toMvPoly = detPoly F D) :
    2 ^ (3 * (((D + 21) / 66) / 300)) ≤ C.topFanIn * ((D + 21) / 66 + 1) := by
  let k : Nat := (D + 21) / 66
  have hk1 : 1 ≤ k := by dsimp [k]; omega
  have hDk : 1 + (6 * k - 2) * 11 ≤ D := by dsimp [k]; omega
  have h11 := (kns16_cor27_det_multilinear_sps_exp_lb F hk1 hDk C hml hC).2
  calc 2 ^ (3 * (k / 300))
      = (2 ^ 3) ^ (k / 300) := pow_mul 2 3 (k / 300)
    _ ≤ 11 ^ (k / 300) := Nat.pow_le_pow_left (by omega) _
    _ ≤ C.topFanIn * (k + 1) := h11

end Corollary27DeterminantLB

end PNP.KNS16SkewedPartialDerivIMMCore
