/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKV24RegularDetNormalFormAndWidthCore
import PNP.MahajanVinayDetCore
import PNP.PlanarBipartiteMatchingsCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.Incompleteness
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Determinants to Homogeneous ABPs (`CKV24` ITCS 2024: `Theorems 4.1 & 5.6`, `Observation 4.5`, `Lemma 4.6(3)`)

This module completes the formalization of Chatterjee–Kumar–Volk,
*Determinants vs. Algebraic Branching Programs*, ITCS 2024
(`https://doi.org/10.4230/LIPIcs.ITCS.2024.27`, ECCC
`https://eccc.weizmann.ac.il/report/2023/115/`), building on
`PNP.CKV24RegularDetNormalFormAndWidthCore`:

1. **Block Power Matrix & Sharp Truncation Cutoff (`Observation 4.5`):**
   - Proves `(blockSumPowMatrix D) ^ k = fromBlocks 1 (∑ i < k, D ^ i) 0 (D ^ k)`.
   - Proves the sharp cutoff `i ≤ d - r - 1` (`t = d - r`): `detBlockW M r m hrm (d - r)` recovers
     all homogeneous components `≤ d` of `det(M)`, with an explicit `4 × 4` (`d = 4, r = 2`)
     witness proving that dropping `i = d - r - 1` strictly breaks degree `d`.
2. **Corank-Degree Inequality & Zero-Polynomial Guard (`Lemma 4.6(3)` & `Corollary 4.4`):**
   - Using scalar-variable homogenization `homogLift`, proves `r ≤ d` for any `r`-regular
     representation of a **nonzero** degree-`d` homogeneous polynomial `f ≠ 0`, and deduces
     `s - d ≤ M.constPart.rank` over every `[Field F]`.
   - Exhibits an explicit `2 × 2` (`f = 0, d = 1, r = 2 > d`) witness showing why `f ≠ 0` is
     strictly required.
3. **Factored Homogeneous ABP Simulation & `Theorem 5.6` (`≤ 6 r^3 d^2 s + 2`):**
   - Assigns one dedicated factored `D`-chain per Mahajan–Vinay state `(L, h, w)` (sharing
     across outgoing column edges `v > h` without cross-head path leakage) stratified by exact
     homogeneous degree `k ∈ {0, ..., d}`.
   - Proves `IsHomog d`, vertex bound `≤ 6 * r ^ 3 * d ^ 2 * s + 2`, edge bound
     `≤ 6 * r ^ 4 * d ^ 2 * s ^ 2`, and exact evaluation `toMvPoly = f` via `det_abp_eq_det`.
4. **General `Theorem 4.1` (`≤ 6 d^5 s + 2`) & `InVBP` Inclusion:**
   - Handles both `f = 0` and `f ≠ 0` (along with `d = 1` and `r = s`) over any `[Field F]`,
     deducing polynomial-time/size determinantal computation `InDetComp F P → InVBP F P`.
5. **Scope Boundary & Complexity-Barrier Bridges:**
   - **Scope Boundary:** `Corollary 3.2`, `Observation 2.6`, `Lemma 5.4`, and Zariski-open density
     arguments (`Fact 2.2`, `Fact 5.3` over infinite fields) are intentionally excluded; `Theorems
     4.1` and `5.6` hold unconditionally over every `[Field F]`.
   - Connects the main theorems to Baker–Gill–Solovay relativization, Aaronson–Wigderson
     algebrization, Razborov–Rudich natural proofs, `V⁰` / `VTC⁰` witnessing separations, and
     an isolated `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` capstone.
-/

set_option autoImplicit false

namespace PNP.CKV24DetToHomogABPTheorem

open scoped BigOperators Matrix
open PNP.CKV24RegularDetNormalFormAndWidthCore
open PNP.WeaklySkewAndABPEquivCore
open PNP.MahajanVinayDetCore
open PNP.PlanarBipartiteMatchingsCore
open PNP.AlgebraicNaturalProofsCore
open PNP.IdealProofSystem

/-! ## Section 1: Block Power Matrix & Sharp Truncation `Observation 4.5` -/

/-- Upper-triangular block companion matrix `[[1, 1], [0, D]]` generating geometric sums `∑ D^i`. -/
def blockSumPowMatrix {R : Type} [CommRing R] {m : Nat} (D : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
  Matrix.fromBlocks 1 1 0 D

/-- Exact `k`-th power of `blockSumPowMatrix D`:
`[[1, 1], [0, D]] ^ k = [[1, ∑ i < k, D ^ i], [0, D ^ k]]`. -/
theorem blockSumPowMatrix_pow {R : Type} [CommRing R] {m : Nat}
    (D : Matrix (Fin m) (Fin m) R) :
    ∀ k : Nat,
      (blockSumPowMatrix D) ^ k = Matrix.fromBlocks 1 (∑ i ∈ Finset.range k, D ^ i) 0 (D ^ k)
  | 0 => by
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty]
      exact Matrix.fromBlocks_one.symm
  | k + 1 => by
      rw [pow_succ, blockSumPowMatrix_pow D k, blockSumPowMatrix, Matrix.fromBlocks_multiply]
      have h1 : (1 : Matrix (Fin m) (Fin m) R) * 1 + (∑ i ∈ Finset.range k, D ^ i) * 0 = 1 := by
        simp
      have h2 :
          (1 : Matrix (Fin m) (Fin m) R) * 1 + (∑ i ∈ Finset.range k, D ^ i) * D =
            ∑ i ∈ Finset.range (k + 1), D ^ i := by
        have hmul : (∑ i ∈ Finset.range k, D ^ i) * D = ∑ i ∈ Finset.range k, D ^ (i + 1) := by
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul, pow_succ]
          exact Finset.sum_comm
        rw [Matrix.one_mul, hmul, Finset.sum_range_succ', pow_zero, add_comm]
      have h3 : (0 : Matrix (Fin m) (Fin m) R) * 1 + D ^ k * 0 = 0 := by simp
      have h4 : (0 : Matrix (Fin m) (Fin m) R) * 1 + D ^ k * D = D ^ (k + 1) := by
        simp [pow_succ]
      rw [h1, h2, h3, h4]

/-- **Sharp `Observation 4.5` (`ckv24_obs4_5_sharp_trunc`):**
For any `r`-regular `DetMatrix M` (`1 ≤ r`) representing homogeneous degree-`d` `f`, keeping
only powers `i ≤ d - r - 1` (i.e. truncation `t = d - r`, zero terms when `d ≤ r`) preserves
`homogeneousComponent k (det W) = 0` for `k < d` and `homogeneousComponent d (det W) = f`. -/
theorem ckv24_obs4_5_sharp_trunc {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d : Nat) (hrm : r + m = s) (hr : 1 ≤ r)
    (hreg : M.IsRRegular r) {f : MvPolynomial (Fin n) F}
    (hf : M.detPoly = f) (hhom : f.IsHomogeneous d) :
    (∀ k < d, MvPolynomial.homogeneousComponent k (detBlockW M r m hrm (d - r)).det = 0) ∧
    MvPolynomial.homogeneousComponent d (detBlockW M r m hrm (d - r)).det = f :=
  ckv24_homog_det_W_eq_f M r m d (d - r) hrm hr (le_refl _) hreg hf hhom

/-- Truncation invariance above `d - r`: any `t ≥ d - r` yields the exact same degree `≤ d`
truncation `homLe d (det W_t)` as the sharp cutoff `t = d - r`. -/
theorem ckv24_detBlockW_trunc_invariance {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d t : Nat) (hrm : r + m = s) (hr : 1 ≤ r)
    (ht : d - r ≤ t) (hreg : M.IsRRegular r) {f : MvPolynomial (Fin n) F}
    (hf : M.detPoly = f) (hhom : f.IsHomogeneous d) :
    homLe d (detBlockW M r m hrm t).det = homLe d (detBlockW M r m hrm (d - r)).det := by
  have ht1 := ckv24_homog_det_W_eq_f M r m d t hrm hr ht hreg hf hhom
  have ht2 := ckv24_obs4_5_sharp_trunc M r m d hrm hr hreg hf hhom
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rcases Nat.lt_or_eq_of_le hkd with hlt | rfl
  · rw [ht1.1 k hlt, ht2.1 k hlt]
  · rw [ht1.2, ht2.2]

private def sharpLinVal (i j k : Fin 4) : ℚ :=
  if i = 1 ∧ j = 1 ∧ k = 3 then 1
  else if i = 0 ∧ j = 2 ∧ k = 0 then 1
  else if i = 2 ∧ j = 3 ∧ k = 1 then 1
  else if i = 3 ∧ j = 0 ∧ k = 2 then 1
  else 0

private def sharpActiveEntry (i j : Fin 4) : Bool :=
  (i == 1 && j == 1) || (i == 0 && j == 2) || (i == 2 && j == 3) ||
  (i == 3 && j == 0) || (i == 2 && j == 2) || (i == 3 && j == 3)

private def sharpWitnessMat : DetMatrix ℚ 4 4 where
  constPart := diagZeroOne ℚ 4 2
  linPart := Matrix.of sharpLinVal

private theorem sharpWitnessMat_diag_zero {i j : Fin 4} (hact : sharpActiveEntry i j = false) :
    diagZeroOne ℚ 4 2 i j = 0 := by
  unfold diagZeroOne
  simp only [Matrix.of_apply]
  split_ifs with h
  · exfalso
    rcases h with ⟨rfl, hge⟩
    have hi23 : i = 2 ∨ i = 3 := by
      have hi4 := i.isLt
      rcases (by omega : i.val = 2 ∨ i.val = 3) with hv | hv <;> simp [Fin.ext_iff, hv]
    rcases hi23 with rfl | rfl <;> simp [sharpActiveEntry] at hact
  · rfl

private theorem sharpWitnessMat_lin_zero {i j k : Fin 4} (hact : sharpActiveEntry i j = false) :
    sharpLinVal i j k = 0 := by
  unfold sharpLinVal
  split_ifs with h1 h2 h3 h4
  · rcases h1 with ⟨rfl, rfl, _⟩; simp [sharpActiveEntry] at hact
  · rcases h2 with ⟨rfl, rfl, _⟩; simp [sharpActiveEntry] at hact
  · rcases h3 with ⟨rfl, rfl, _⟩; simp [sharpActiveEntry] at hact
  · rcases h4 with ⟨rfl, rfl, _⟩; simp [sharpActiveEntry] at hact
  · rfl

private theorem sharpWitnessMat_entry_zero {i j : Fin 4} (hact : sharpActiveEntry i j = false) :
    sharpWitnessMat.polyMatrix i j = 0 := by
  simp [DetMatrix.polyMatrix, DetMatrix.entryPoly, sharpWitnessMat, sharpWitnessMat_diag_zero hact,
    linFormPoly, sharpWitnessMat_lin_zero hact]

/-- Explicit `4 × 4` witness (`d = 4, r = 2, m = 2`) over `ℚ` proving that the `i ≤ d - r - 1`
cutoff of `Observation 4.5` is tight: dropping `i = d - r - 1 = 1` (`t = 1`) causes
`homogeneousComponent 4 (det W_1) ≠ f`. -/
theorem ckv24_obs4_5_sharpness_witness :
    ∃ (M : DetMatrix ℚ 4 4) (hrm : 2 + 2 = 4) (f : MvPolynomial (Fin 4) ℚ),
      M.IsRRegular 2 ∧ M.detPoly = f ∧ f.IsHomogeneous 4 ∧
      MvPolynomial.homogeneousComponent 4 (detBlockW M 2 2 hrm (4 - 2)).det = f ∧
      MvPolynomial.homogeneousComponent 4 (detBlockW M 2 2 hrm (4 - 2 - 1)).det ≠ f := by
  let M : DetMatrix ℚ 4 4 := sharpWitnessMat
  let f : MvPolynomial (Fin 4) ℚ :=
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3
  have hreg : M.IsRRegular 2 := rfl
  have hlin : ∀ (i j k₀ : Fin 4),
      (∀ k : Fin 4, M.linPart i j k = if k = k₀ then 1 else 0) →
      linFormPoly (M.linPart i j) = MvPolynomial.X k₀ := by
    intro i j k₀ hk
    unfold linFormPoly
    rw [Finset.sum_eq_single k₀]
    · simp [hk k₀]
    · intro k _ hkne; simp [hk k, hkne]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  have hlin0 : ∀ i j : Fin 4, (∀ k : Fin 4, M.linPart i j k = 0) →
      linFormPoly (M.linPart i j) = 0 := fun i j hk => by
    unfold linFormPoly; simp [hk]
  have he11 : M.polyMatrix 1 1 = MvPolynomial.X 3 := by
    have hz : M.constPart 1 1 = 0 := by
      simp [M, sharpWitnessMat, diagZeroOne]
    simp [DetMatrix.polyMatrix, DetMatrix.entryPoly, hz]
    exact hlin 1 1 3 fun k => by
      change sharpLinVal 1 1 k = if k = 3 then 1 else 0
      unfold sharpLinVal; split_ifs <;> simp_all
  have he02 : M.polyMatrix 0 2 = MvPolynomial.X 0 := by
    have hz : M.constPart 0 2 = 0 := by
      simp [M, sharpWitnessMat, diagZeroOne]
    simp [DetMatrix.polyMatrix, DetMatrix.entryPoly, hz]
    exact hlin 0 2 0 fun k => by
      change sharpLinVal 0 2 k = if k = 0 then 1 else 0
      unfold sharpLinVal; split_ifs <;> simp_all
  have he23 : M.polyMatrix 2 3 = MvPolynomial.X 1 := by
    have hz : M.constPart 2 3 = 0 := by
      simp [M, sharpWitnessMat, diagZeroOne]
    simp [DetMatrix.polyMatrix, DetMatrix.entryPoly, hz]
    exact hlin 2 3 1 fun k => by
      change sharpLinVal 2 3 k = if k = 1 then 1 else 0
      unfold sharpLinVal; split_ifs <;> simp_all
  have he30 : M.polyMatrix 3 0 = MvPolynomial.X 2 := by
    have hz : M.constPart 3 0 = 0 := by
      simp [M, sharpWitnessMat, diagZeroOne]
    simp [DetMatrix.polyMatrix, DetMatrix.entryPoly, hz]
    exact hlin 3 0 2 fun k => by
      change sharpLinVal 3 0 k = if k = 2 then 1 else 0
      unfold sharpLinVal; split_ifs <;> simp_all
  let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 2 3
  have hσ₀0 : σ₀ 0 = 3 := by decide
  have hσ₀1 : σ₀ 1 = 1 := by decide
  have hσ₀2 : σ₀ 2 = 0 := by decide
  have hσ₀3 : σ₀ 3 = 2 := by decide
  have hsgnσ₀ : Equiv.Perm.sign σ₀ = 1 := by decide
  have hdet_eq : M.detPoly = f := by
    unfold DetMatrix.detPoly
    rw [Matrix.det_apply, Finset.sum_eq_single σ₀]
    · simp only [hsgnσ₀, one_smul]
      rw [Fin.prod_univ_four, hσ₀0, hσ₀1, hσ₀2, hσ₀3, he30, he11, he02, he23]
      dsimp only [f]
      ring
    · intro σ _ hne
      have hterm0 : (∏ j : Fin 4, M.polyMatrix (σ j) j) = 0 := by
        by_cases h1 : σ 1 = 1
        · by_cases h0 : σ 0 = 3
          · by_cases h3 : σ 3 = 2
            · exfalso
              apply hne
              refine Equiv.ext fun j => ?_
              have h20 : σ 2 = 0 := by
                have hinj := σ.injective
                have h2lt := (σ 2).isLt
                rcases (by omega : (σ 2).val = 0 ∨ (σ 2).val = 1 ∨
                    (σ 2).val = 2 ∨ (σ 2).val = 3) with hv | hv | hv | hv
                · exact Fin.ext hv
                · exact absurd (hinj ((Fin.ext hv : σ 2 = 1).trans h1.symm)) (by decide)
                · exact absurd (hinj ((Fin.ext hv : σ 2 = 2).trans h3.symm)) (by decide)
                · exact absurd (hinj ((Fin.ext hv : σ 2 = 3).trans h0.symm)) (by decide)
              fin_cases j
              · exact h0.trans hσ₀0.symm
              · exact h1.trans hσ₀1.symm
              · exact h20.trans hσ₀2.symm
              · exact h3.trans hσ₀3.symm
            · have h30 : σ 3 ≠ 3 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
              have hact : sharpActiveEntry (σ 3) 3 = false := by
                simp [sharpActiveEntry, h3, h30]
              exact Finset.prod_eq_zero (Finset.mem_univ 3) (sharpWitnessMat_entry_zero hact)
          · have hact : sharpActiveEntry (σ 0) 0 = false := by
              simp [sharpActiveEntry, h0]
            exact Finset.prod_eq_zero (Finset.mem_univ 0) (sharpWitnessMat_entry_zero hact)
        · have hact : sharpActiveEntry (σ 1) 1 = false := by
            simp [sharpActiveEntry, h1]
          exact Finset.prod_eq_zero (Finset.mem_univ 1) (sharpWitnessMat_entry_zero hact)
      simp [hterm0]
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  have hhom : f.IsHomogeneous 4 :=
    (((MvPolynomial.isHomogeneous_X ℚ (0 : Fin 4)).mul (MvPolynomial.isHomogeneous_X ℚ 1)).mul
      (MvPolynomial.isHomogeneous_X ℚ 2)).mul (MvPolynomial.isHomogeneous_X ℚ 3)
  have hobs := (ckv24_obs4_5_sharp_trunc M 2 2 4 rfl (by omega) hreg hdet_eq hhom).2
  have hw1_det : (detBlockW M 2 2 rfl 1).det = 0 := by
    have hA00 : detBlockA M 2 2 rfl 0 0 = 0 := by
      unfold detBlockA
      refine hlin0 _ _ fun k => ?_
      simp only [M, sharpWitnessMat, Matrix.of_apply]
      exact sharpWitnessMat_lin_zero (by decide)
    have hB01 : detBlockB M 2 2 rfl 0 1 = 0 := by
      unfold detBlockB
      refine hlin0 _ _ fun k => ?_
      simp only [M, sharpWitnessMat, Matrix.of_apply]
      exact sharpWitnessMat_lin_zero (by decide)
    have hB10 : detBlockB M 2 2 rfl 1 0 = 0 := by
      unfold detBlockB
      refine hlin0 _ _ fun k => ?_
      simp only [M, sharpWitnessMat, Matrix.of_apply]
      exact sharpWitnessMat_lin_zero (by decide)
    have hB11 : detBlockB M 2 2 rfl 1 1 = 0 := by
      unfold detBlockB
      refine hlin0 _ _ fun k => ?_
      simp only [M, sharpWitnessMat, Matrix.of_apply]
      exact sharpWitnessMat_lin_zero (by decide)
    have hC00 : detBlockC M 2 2 rfl 0 0 = 0 := by
      unfold detBlockC
      refine hlin0 _ _ fun k => ?_
      simp only [M, sharpWitnessMat, Matrix.of_apply]
      exact sharpWitnessMat_lin_zero (by decide)
    have hA10 : detBlockA M 2 2 rfl 1 0 = 0 := by
      unfold detBlockA
      refine hlin0 _ _ fun k => ?_
      simp only [M, sharpWitnessMat, Matrix.of_apply]
      exact sharpWitnessMat_lin_zero (by decide)
    have hcol0 : ∀ i : Fin 2, detBlockW M 2 2 rfl 1 i 0 = 0 := by
      intro i
      unfold detBlockW
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Matrix.mul_one,
        Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue]
      fin_cases i
      · simp [hA00, hB01, hC00]
      · simp [hA10, hB10, hB11]
    rw [Matrix.det_fin_two, hcol0 0, hcol0 1, zero_mul, mul_zero, sub_self]
  have hf_ne : f ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (fun _ => (1 : ℚ))) h0
    simp [f] at hev
  refine ⟨M, rfl, f, hreg, hdet_eq, hhom, hobs, ?_⟩
  rw [hw1_det, map_zero]
  exact hf_ne.symm

/-! ## Section 2: `Lemma 4.6(3)` (`r ≤ d` for `f ≠ 0`) & Zero-Polynomial Guard -/

private noncomputable def homogLift {R : Type} [CommRing R] {n : Nat}
    (f : MvPolynomial (Fin n) R) : Polynomial (MvPolynomial (Fin n) R) :=
  MvPolynomial.aeval (fun s : Fin n => Polynomial.C (MvPolynomial.X s) * Polynomial.X) f

private theorem homogLift_of_isHomogeneous {R : Type} [CommRing R] {n : Nat}
    {f : MvPolynomial (Fin n) R} {d : Nat} (hhom : f.IsHomogeneous d) :
    homogLift f = Polynomial.C f * Polynomial.X ^ d := by
  classical
  have halg : ∀ r : R,
      algebraMap R (Polynomial (MvPolynomial (Fin n) R)) r = Polynomial.C (MvPolynomial.C r) :=
    fun r => by
      rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin n) R) (Polynomial (MvPolynomial (Fin n) R)),
        MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
  have hmon : ∀ (a : Fin n →₀ Nat) (c : R),
      homogLift (MvPolynomial.monomial a c) =
        Polynomial.C (MvPolynomial.monomial a c) * Polynomial.X ^ (a.sum fun _ k => k) := by
    intro a c
    rw [homogLift, MvPolynomial.aeval_monomial, halg]
    have hprod :
        (a.prod fun s k => (Polynomial.C (MvPolynomial.X s) * Polynomial.X) ^ k) =
          Polynomial.C (a.prod fun s k => (MvPolynomial.X s : MvPolynomial (Fin n) R) ^ k) *
            Polynomial.X ^ (a.sum fun _ k => k) := by
      simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow,
        Finset.prod_pow_eq_pow_sum]
    rw [hprod, ← mul_assoc, ← map_mul, ← MvPolynomial.monomial_eq]
  have hsum : f = ∑ a ∈ f.support, MvPolynomial.monomial a (f.coeff a) := MvPolynomial.as_sum f
  conv_lhs => rw [hsum]
  rw [homogLift, map_sum]
  have hterm : ∀ a ∈ f.support,
      MvPolynomial.aeval (fun s : Fin n => Polynomial.C (MvPolynomial.X s) * Polynomial.X)
        (MvPolynomial.monomial a (f.coeff a)) =
      Polynomial.C (MvPolynomial.monomial a (f.coeff a)) * Polynomial.X ^ d := by
    intro a ha
    have hdeg : (a.sum fun _ k => k) = d := by
      have hh := hhom (MvPolynomial.mem_support_iff.mp ha)
      simpa [Finsupp.weight_apply, Finsupp.sum] using hh
    have hm := hmon a (f.coeff a)
    rw [homogLift, hdeg] at hm
    exact hm
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, ← hsum]

private theorem homogLift_detMatrix {F : Type} [CommRing F] {n s : Nat} (M : DetMatrix F n s) :
    homogLift M.detPoly =
      (Matrix.of fun i j : Fin s =>
        Polynomial.C (MvPolynomial.C (M.constPart i j)) +
          Polynomial.C (linFormPoly (M.linPart i j)) * Polynomial.X).det := by
  let ψ : MvPolynomial (Fin n) F →ₐ[F] Polynomial (MvPolynomial (Fin n) F) :=
    MvPolynomial.aeval (fun k : Fin n => Polynomial.C (MvPolynomial.X k) * Polynomial.X)
  have halg : ∀ r : F,
      ψ (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := fun r => by
    rw [MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n) F) (Polynomial (MvPolynomial (Fin n) F)),
      MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq]
  have h0 : homogLift M.detPoly = ψ.toRingHom M.polyMatrix.det := rfl
  rw [h0, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  change ψ (M.entryPoly i j) =
    Polynomial.C (MvPolynomial.C (M.constPart i j)) + Polynomial.C (linFormPoly (M.linPart i j)) * Polynomial.X
  rw [DetMatrix.entryPoly, map_add, halg]
  congr 1
  unfold linFormPoly
  rw [map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, halg]
  have hx : ψ (MvPolynomial.X k) = Polynomial.C (MvPolynomial.X k) * Polynomial.X := by
    simp [ψ]
  rw [hx, ← mul_assoc, ← map_mul]

private theorem coeff_prod_linear_eq_zero_of_lt_zeros {A : Type} [CommRing A] {ι : Type}
    [Fintype ι] [DecidableEq ι] (a b : ι → A) (S : Finset ι) (hS : ∀ i ∈ S, a i = 0)
    {k : Nat} (hk : k < S.card) :
    (∏ i : ι, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff k = 0 := by
  have hsplit : (∏ i : ι, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) =
      Polynomial.X ^ S.card *
        ((∏ i ∈ S, Polynomial.C (b i)) *
          ∏ i ∈ Finset.univ \ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ S)]
    have hSprod : (∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) =
        (∏ i ∈ S, Polynomial.C (b i)) * Polynomial.X ^ S.card := by
      have hterm : ∀ i ∈ S, Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X =
          Polynomial.C (b i) * Polynomial.X := fun i hi => by simp [hS i hi]
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hSprod]
    ring
  rw [hsplit, Polynomial.coeff_X_pow_mul']
  rw [ite_eq_right_iff]
  intro h
  omega

/-- **`Lemma 4.6(3)` (`ckv24_lem4_6_3_r_le_deg`):**
If `f` is **nonzero** (`hf_ne : f ≠ 0`) and homogeneous of degree `d`, then every `r`-regular
(`r ≤ s`) determinantal representation `M` of `f` satisfies `r ≤ d`. (Requires `f ≠ 0`!) -/
theorem ckv24_lem4_6_3_r_le_deg {F : Type} [CommRing F] {n s r d : Nat}
    (hrs : r ≤ s) (M : DetMatrix F n s) (hreg : M.IsRRegular r)
    {f : MvPolynomial (Fin n) F} (hf : M.detPoly = f) (hhom : f.IsHomogeneous d)
    (hf_ne : f ≠ 0) :
    r ≤ d := by
  classical
  by_contra hgt
  have hlt : d < r := by omega
  have hlift := (homogLift_of_isHomogeneous hhom).symm.trans
    (congrArg homogLift hf.symm |>.trans (homogLift_detMatrix M))
  have hcoeff := congrArg (fun p : Polynomial (MvPolynomial (Fin n) F) => p.coeff d) hlift
  rw [Polynomial.coeff_C_mul_X_pow, Matrix.det_apply, Polynomial.finsetSum_coeff]
    at hcoeff
  simp only [↓reduceIte] at hcoeff
  have hzero : ∀ σ : Equiv.Perm (Fin s),
      (Equiv.Perm.sign σ • ∏ j : Fin s,
        (Polynomial.C (MvPolynomial.C (M.constPart (σ j) j)) +
          Polynomial.C (linFormPoly (M.linPart (σ j) j)) * Polynomial.X)).coeff d = 0 := by
    intro σ
    suffices h0 : (∏ j : Fin s, (Polynomial.C (MvPolynomial.C (M.constPart (σ j) j)) +
          Polynomial.C (linFormPoly (M.linPart (σ j) j)) * Polynomial.X)).coeff d = 0 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs, h0]
    let S : Finset (Fin s) := Finset.univ.filter fun j : Fin s => j.val < r
    have hScard : S.card = r := by
      have heq : S = (Finset.range r).attach.image
          (fun k => (⟨k.1, by have := Finset.mem_range.mp k.2; omega⟩ : Fin s)) := by
        ext j
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
        exact ⟨fun hj => ⟨j.val, hj, Fin.ext rfl⟩, fun ⟨k, hk, hEq⟩ => hEq ▸ hk⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Finset.card_range]
    apply coeff_prod_linear_eq_zero_of_lt_zeros _ _ S _ (by rw [hScard]; exact hlt)
    intro j hj
    have hjlt : j.val < r := (Finset.mem_filter.mp hj).2
    have h0 : diagZeroOne F s r (σ j) j = 0 := by
      unfold diagZeroOne; simp only [Matrix.of_apply]
      exact ite_eq_right_iff.mpr fun h => by rw [← h.1] at hjlt; omega
    rw [hreg, h0, map_zero]
  simp only [Matrix.of_apply] at hcoeff
  rw [Finset.sum_eq_zero fun σ _ => hzero σ] at hcoeff
  exact hf_ne hcoeff

/-- **`Corollary 4.4` (`ckv24_cor4_4_const_rank_ge_s_sub_d`):**
Over every `[Field F]`, if `M : DetMatrix F n s` computes a **nonzero** degree-`d` homogeneous
polynomial `f` (`1 ≤ d`, `hf_ne : f ≠ 0`), then `s - d ≤ M.constPart.rank`. -/
theorem ckv24_cor4_4_const_rank_ge_s_sub_d {F : Type} [Field F] {n s d : Nat}
    (hd : 1 ≤ d) (M : DetMatrix F n s) {f : MvPolynomial (Fin n) F}
    (hf : M.detPoly = f) (hhom : f.IsHomogeneous d) (hf_ne : f ≠ 0) :
    s - d ≤ M.constPart.rank := by
  have hf0 : MvPolynomial.eval 0 M.detPoly = 0 := by
    rw [hf]; exact eval_zero_of_isHomogeneous hhom hd
  obtain ⟨_, hrs, P, Q, _, hreg, hdet⟩ := rRegularDetNormalForm M hf0
  have hr_le : s - M.constPart.rank ≤ d :=
    ckv24_lem4_6_3_r_le_deg hrs (M.mulConst P Q) hreg (hdet.trans hf) hhom hf_ne
  omega

/-- Zero-polynomial counterexample showing necessity of `f ≠ 0` in `Lemma 4.6(3)` and
`Corollary 4.4`: `M = 0` (`s = 2`, `2`-regular, `d = 1`) satisfies `M.detPoly = 0`,
`0.IsHomogeneous 1`, yet `r = 2 > 1 = d` (`M.constPart.rank = 0 < 2 - 1 = s - d`). -/
theorem ckv24_zero_poly_corank_gt_deg_witness :
    ∃ M : DetMatrix ℚ 1 2,
      M.IsRRegular 2 ∧
      M.detPoly = (0 : MvPolynomial (Fin 1) ℚ) ∧
      (0 : MvPolynomial (Fin 1) ℚ).IsHomogeneous 1 ∧
      M.constPart.rank < 2 - 1 ∧
      1 < 2 := by
  let M : DetMatrix ℚ 1 2 := { constPart := diagZeroOne ℚ 2 2, linPart := 0 }
  have hconst : M.constPart = 0 := by
    refine Matrix.ext fun i j => ?_
    simp only [M, diagZeroOne, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with h
    · exfalso; have := i.isLt; omega
    · rfl
  have hdet0 : M.detPoly = 0 := by
    unfold DetMatrix.detPoly DetMatrix.polyMatrix DetMatrix.entryPoly
    have hmat : (Matrix.of fun i j : Fin 2 =>
        MvPolynomial.C (M.constPart i j) + linFormPoly (M.linPart i j)) = 0 := by
      refine Matrix.ext fun i j => ?_
      dsimp only [Matrix.of_apply, Matrix.zero_apply]
      rw [hconst]
      simp [M, linFormPoly]
    rw [hmat, Matrix.det_zero]
  have hrk : M.constPart.rank = 0 := by
    rw [hconst, Matrix.rank_zero]
  refine ⟨M, rfl, hdet0, MvPolynomial.isHomogeneous_zero _ _ 1, by omega, by omega⟩

/-! ## Section 3: Factored Homogeneous ABP Compiler & `Theorem 5.6` (`≤ 6 r^3 d^2 s + 2`) -/

private structure RawMvEdge (r : Nat) where
  u : Fin (r * r * r)
  v : Nat
  negSgn : Bool
  row : Fin r
  col : Fin r

private def RawMvEdge.toABPEdge (F : Type) [CommRing F] {r : Nat} (e : RawMvEdge r) :
    ABPEdge F (r * r) :=
  { u := e.u.val
    v := e.v
    label :=
      if e.negSgn then .scaleVar (-1) (flatMatIdx e.row e.col) else .var (flatMatIdx e.row e.col) }

private def rawMvDetEdges {r : Nat} (hr : 1 ≤ r) : List (RawMvEdge r) :=
  let transEdges : List (RawMvEdge r) :=
    (List.finRange (r - 1)).flatMap fun L =>
      (List.finRange r).flatMap fun h =>
        (List.finRange r).flatMap fun w =>
          let u : Fin (r * r * r) :=
            ⟨mvVertIdx r L.val h.val w.val,
              mvVertIdx_lt (by omega : L.val < r) h.isLt w.isLt⟩
          ((List.finRange r).filter (fun v => decide (h.val < v.val))).flatMap fun v =>
            [ { u := u, v := mvVertIdx r (L.val + 1) h.val v.val,
                negSgn := true, row := w, col := v },
              { u := u, v := mvVertIdx r (L.val + 1) v.val v.val,
                negSgn := false, row := w, col := h } ]
  let finalEdges : List (RawMvEdge r) :=
    (List.finRange r).flatMap fun h =>
      (List.finRange r).map fun w =>
        { u := ⟨mvVertIdx r (r - 1) h.val w.val,
            mvVertIdx_lt (by omega : r - 1 < r) h.isLt w.isLt⟩
          v := r * r * r
          negSgn := false
          row := w
          col := h }
  transEdges ++ finalEdges

private theorem rawMvDetEdges_map_toABPEdge (F : Type) [CommRing F] {r : Nat} (hr : 1 ≤ r) :
    (rawMvDetEdges hr).map (RawMvEdge.toABPEdge F) = mvDetEdges F r := by
  simp only [rawMvDetEdges, mvDetEdges, List.map_append, List.map_flatMap, List.map_map,
    Function.comp_def, RawMvEdge.toABPEdge, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem rawMvDetEdges_props {r : Nat} (hr : 1 ≤ r) :
    ∀ e ∈ rawMvDetEdges hr,
      e.u.val < e.v ∧ e.v ≤ r * r * r ∧ e.u.val % r = e.row.val := by
  intro e he
  dsimp only [rawMvDetEdges] at he
  rw [List.mem_append] at he
  rcases he with ht | hf
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    rcases ht with ⟨L, h, w, v, _, hmem⟩
    have hrow : mvVertIdx r L.val h.val w.val % r = w.val := by
      unfold mvVertIdx
      have h1 : L.val * r * r + h.val * r + w.val = w.val + r * (L.val * r + h.val) := by ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]
    rcases hmem with rfl | rfl
    · have h2 := mvVertIdx_lt (by have := L.isLt; omega : L.val + 1 < r) h.isLt v.isLt
      have hlt : mvVertIdx r L.val h.val w.val < mvVertIdx r (L.val + 1) h.val v.val := by
        unfold mvVertIdx
        have hb1 : h.val * r + w.val < r * r := by
          calc h.val * r + w.val < h.val * r + r := Nat.add_lt_add_left w.isLt _
            _ = (h.val + 1) * r := by ring
            _ ≤ r * r := Nat.mul_le_mul_right r h.isLt
        have hL1 : L.val * r * r + h.val * r + w.val = L.val * (r * r) + (h.val * r + w.val) := by
          ring
        have hL2 : (L.val + 1) * r * r + h.val * r + v.val =
            L.val * (r * r) + r * r + h.val * r + v.val := by ring
        rw [hL1, hL2]
        omega
      exact ⟨hlt, le_of_lt h2, hrow⟩
    · have h2 := mvVertIdx_lt (by have := L.isLt; omega : L.val + 1 < r) v.isLt v.isLt
      have hlt : mvVertIdx r L.val h.val w.val < mvVertIdx r (L.val + 1) v.val v.val := by
        unfold mvVertIdx
        have hb1 : h.val * r + w.val < r * r := by
          calc h.val * r + w.val < h.val * r + r := Nat.add_lt_add_left w.isLt _
            _ = (h.val + 1) * r := by ring
            _ ≤ r * r := Nat.mul_le_mul_right r h.isLt
        have hL1 : L.val * r * r + h.val * r + w.val = L.val * (r * r) + (h.val * r + w.val) := by
          ring
        have hL2 : (L.val + 1) * r * r + v.val * r + v.val =
            L.val * (r * r) + r * r + v.val * r + v.val := by ring
        rw [hL1, hL2]
        omega
      exact ⟨hlt, le_of_lt h2, hrow⟩
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange] at hf
    rcases hf with ⟨h, _, w, _, rfl⟩
    have hrow : mvVertIdx r (r - 1) h.val w.val % r = w.val := by
      unfold mvVertIdx
      have h1 : (r - 1) * r * r + h.val * r + w.val = w.val + r * ((r - 1) * r + h.val) := by
        ring
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]
    exact ⟨mvVertIdx_lt (by omega) h.isLt w.isLt, le_refl _, hrow⟩

private theorem thm56_list_sum_le {α : Type} (xs : List α) (f : α → Nat) (c : Nat)
    (hf : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have h1 := hf x List.mem_cons_self
      have h2 := ih fun y hy => hf y (List.mem_cons_of_mem x hy)
      omega

private theorem rawMvDetEdges_length_le {r : Nat} (hr : 1 ≤ r) :
    (rawMvDetEdges hr).length ≤ 2 * r ^ 4 := by
  dsimp only [rawMvDetEdges]
  rw [List.length_append]
  have hlen_trans :
      ((List.finRange (r - 1)).flatMap fun L =>
        (List.finRange r).flatMap fun h =>
          (List.finRange r).flatMap fun w =>
            ((List.finRange r).filter (fun v => decide (h.val < v.val))).flatMap fun v =>
              ([ { u := ⟨mvVertIdx r L.val h.val w.val,
                     mvVertIdx_lt (by omega) h.isLt w.isLt⟩,
                   v := mvVertIdx r (L.val + 1) h.val v.val,
                   negSgn := true, row := w, col := v },
                 { u := ⟨mvVertIdx r L.val h.val w.val,
                     mvVertIdx_lt (by omega) h.isLt w.isLt⟩,
                   v := mvVertIdx r (L.val + 1) v.val v.val,
                   negSgn := false, row := w, col := h } ] : List (RawMvEdge r))).length ≤
        (r - 1) * r * r * r * 2 := by
    rw [List.length_flatMap]
    calc ((List.finRange (r - 1)).map _).sum
        ≤ (List.finRange (r - 1)).length * (r * r * r * 2) := by
          refine thm56_list_sum_le _ _ _ fun L _ => ?_
          rw [List.length_flatMap]
          calc ((List.finRange r).map _).sum
              ≤ (List.finRange r).length * (r * r * 2) := by
                refine thm56_list_sum_le _ _ _ fun h _ => ?_
                rw [List.length_flatMap]
                calc ((List.finRange r).map _).sum
                    ≤ (List.finRange r).length * (r * 2) := by
                      refine thm56_list_sum_le _ _ _ fun w _ => ?_
                      rw [List.length_flatMap]
                      calc (((List.finRange r).filter _).map _).sum
                          ≤ ((List.finRange r).filter _).length * 2 := by
                            refine thm56_list_sum_le _ _ _ fun v _ => by simp
                        _ ≤ (List.finRange r).length * 2 :=
                            Nat.mul_le_mul_right 2 (List.length_filter_le _ _)
                        _ = r * 2 := by simp
                  _ = r * (r * 2) := by simp
                  _ = r * r * 2 := by ring
            _ = r * (r * r * 2) := by simp
            _ = r * r * r * 2 := by ring
      _ = (r - 1) * r * r * r * 2 := by simp; ring
  have hlen_fin :
      ((List.finRange r).flatMap fun h =>
        (List.finRange r).map fun w =>
          ({ u := ⟨mvVertIdx r (r - 1) h.val w.val,
               mvVertIdx_lt (by omega) h.isLt w.isLt⟩,
             v := r * r * r, negSgn := false, row := w, col := h } : RawMvEdge r)).length =
        r * r := by
    rw [List.length_flatMap]
    have hconst : ∀ xs : List (Fin r), (xs.map fun _ => r).sum = xs.length * r := by
      intro xs
      induction xs with
      | nil => simp
      | cons _ xs ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
          omega
    have hmap :
        ((List.finRange r).map fun h => ((List.finRange r).map fun w =>
          ({ u := ⟨mvVertIdx r (r - 1) h.val w.val,
               mvVertIdx_lt (by omega) h.isLt w.isLt⟩,
             v := r * r * r, negSgn := false, row := w, col := h } : RawMvEdge r)).length) =
          (List.finRange r).map fun _ => r := by
      refine List.map_congr_left fun _ _ => by simp
    rw [hmap, hconst, List.length_finRange]
  have hpow4 : (r - 1) * r * r * r * 2 + r * r ≤ 2 * r ^ 4 := by
    have hr3 : r * r ≤ 2 * r * r * r := by
      calc r * r = 1 * (r * r) := by ring
        _ ≤ (2 * r) * (r * r) := Nat.mul_le_mul_right (r * r) (by omega)
        _ = 2 * r * r * r := by ring
    calc (r - 1) * r * r * r * 2 + r * r
        ≤ (r - 1) * r * r * r * 2 + 2 * r * r * r := Nat.add_le_add_left hr3 _
      _ = (r - 1 + 1) * (2 * r * r * r) := by ring
      _ = r * (2 * r * r * r) := by rw [show r - 1 + 1 = r by omega]
      _ = 2 * r ^ 4 := by ring
  omega

private def rowOfVert {r : Nat} (hr : 1 ≤ r) (u : Fin (r * r * r)) : Fin r :=
  ⟨u.val % r, Nat.mod_lt _ hr⟩

private def sgnTerm {F : Type} [CommRing F] (negSgn : Bool) (x : F) : F :=
  if negSgn then -x else x

private theorem sgnTerm_mul_const {F : Type} [CommRing F] {n : Nat}
    (negSgn : Bool) (x : MvPolynomial (Fin n) F) :
    (if negSgn then MvPolynomial.C (-1 : F) else 1) * x = sgnTerm negSgn x := by
  cases negSgn <;> simp [sgnTerm]

private def thm56Stride (r m d : Nat) : Nat :=
  (r * r * r + 1) + r * r * r * (d - r) * m

private def thm56MvSlot (r m d k u : Nat) : Nat :=
  let stride := thm56Stride r m d
  let snkIdx := 1 + (d - 1) * stride
  if k = 0 then 0
  else if k < d then 1 + (k - 1) * stride + u
  else snkIdx

private def thm56ChainSlot (r m d k : Nat) (u : Fin (r * r * r))
    (i : Fin (d - r)) (a : Fin m) : Nat :=
  let stride := thm56Stride r m d
  let mvCount := r * r * r + 1
  1 + (k - 1) * stride + mvCount + (u.val * (d - r) + i.val) * m + a.val

private theorem thm56MvSlot_bounds {r m d k u : Nat} (hk1 : 1 ≤ k) (hkd : k < d)
    (hu : u < r * r * r + 1) :
    1 + (k - 1) * thm56Stride r m d ≤ thm56MvSlot r m d k u ∧
    thm56MvSlot r m d k u < 1 + (k - 1) * thm56Stride r m d + (r * r * r + 1) ∧
    thm56MvSlot r m d k u < 1 + k * thm56Stride r m d := by
  have hne0 : k ≠ 0 := by omega
  unfold thm56MvSlot
  simp only [hne0, ↓reduceIte, hkd]
  have hk_eq : (k - 1 + 1) * thm56Stride r m d = k * thm56Stride r m d := by
    congr 1; omega
  have hle : r * r * r + 1 ≤ thm56Stride r m d := by unfold thm56Stride; omega
  have hadd : (k - 1) * thm56Stride r m d + thm56Stride r m d = k * thm56Stride r m d := by
    calc (k - 1) * thm56Stride r m d + thm56Stride r m d
        = (k - 1 + 1) * thm56Stride r m d := by ring
      _ = k * thm56Stride r m d := hk_eq
  omega

private theorem thm56ChainSlot_bounds {r m d k : Nat} (hk1 : 1 ≤ k) (_hkd : k < d)
    (u : Fin (r * r * r)) (i : Fin (d - r)) (a : Fin m) :
    1 + (k - 1) * thm56Stride r m d + (r * r * r + 1) ≤ thm56ChainSlot r m d k u i a ∧
    thm56ChainSlot r m d k u i a < 1 + k * thm56Stride r m d := by
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have ht_pos : 0 < d - r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hrem_lt : (u.val * (d - r) + i.val) * m + a.val < r * r * r * (d - r) * m := by
    have h1 : u.val * (d - r) + i.val < r * r * r * (d - r) :=
      calc u.val * (d - r) + i.val
          < u.val * (d - r) + (d - r) := Nat.add_lt_add_left i.isLt _
        _ = (u.val + 1) * (d - r) := by ring
        _ ≤ (r * r * r) * (d - r) := Nat.mul_le_mul_right (d - r) u.isLt
    calc (u.val * (d - r) + i.val) * m + a.val
        < (u.val * (d - r) + i.val) * m + m := Nat.add_lt_add_left a.isLt _
      _ = (u.val * (d - r) + i.val + 1) * m := by ring
      _ ≤ (r * r * r * (d - r)) * m := Nat.mul_le_mul_right m h1
      _ = r * r * r * (d - r) * m := by ring
  have hk_eq :
      (k - 1) * thm56Stride r m d + (r * r * r + 1 + r * r * r * (d - r) * m) =
        k * thm56Stride r m d := by
    have hs : r * r * r + 1 + r * r * r * (d - r) * m = thm56Stride r m d := rfl
    rw [hs]
    calc (k - 1) * thm56Stride r m d + thm56Stride r m d
        = (k - 1 + 1) * thm56Stride r m d := by ring
      _ = k * thm56Stride r m d := by congr 1; omega
  dsimp only [thm56ChainSlot]
  have : 0 ≤ (u.val * (d - r) + i.val) * m + a.val := Nat.zero_le _
  omega

private theorem thm56MvSlot_ne_chainSlot {r m d k₁ k₂ u : Nat}
    (hk₁ : 1 ≤ k₁) (hk₁d : k₁ < d) (hu : u < r * r * r + 1)
    (hk₂ : 1 ≤ k₂) (hk₂d : k₂ < d) (u' : Fin (r * r * r)) (i : Fin (d - r)) (a : Fin m) :
    thm56MvSlot r m d k₁ u ≠ thm56ChainSlot r m d k₂ u' i a := by
  have hb1 := thm56MvSlot_bounds (m := m) hk₁ hk₁d hu
  have hb2 := thm56ChainSlot_bounds hk₂ hk₂d u' i a
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hmul : k₁ * thm56Stride r m d ≤ (k₂ - 1) * thm56Stride r m d :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · omega
  · have hmul : k₂ * thm56Stride r m d ≤ (k₁ - 1) * thm56Stride r m d :=
      Nat.mul_le_mul_right _ (by omega)
    omega

private theorem thm56MvSlot_inj_same {r m d k u₁ u₂ : Nat}
    (hk1 : 1 ≤ k) (hkd : k < d) :
    thm56MvSlot r m d k u₁ = thm56MvSlot r m d k u₂ ↔ u₁ = u₂ := by
  have hne : k ≠ 0 := by omega
  unfold thm56MvSlot
  simp only [hne, ↓reduceIte, hkd]
  omega

private theorem thm56ChainSlot_inj_same {r m d k : Nat}
    (u₁ u₂ : Fin (r * r * r)) (i₁ i₂ : Fin (d - r)) (a₁ a₂ : Fin m) :
    thm56ChainSlot r m d k u₁ i₁ a₁ = thm56ChainSlot r m d k u₂ i₂ a₂ ↔
      u₁ = u₂ ∧ i₁ = i₂ ∧ a₁ = a₂ := by
  constructor
  · intro heq
    dsimp only [thm56ChainSlot] at heq
    have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a₁.isLt
    have ht_pos : 0 < d - r := Nat.lt_of_le_of_lt (Nat.zero_le _) i₁.isLt
    have heq' : (u₁.val * (d - r) + i₁.val) * m + a₁.val =
        (u₂.val * (d - r) + i₂.val) * m + a₂.val := by omega
    have ha : a₁.val = a₂.val := by
      have hm := congrArg (· % m) heq'
      rw [Nat.add_comm ((u₁.val * (d - r) + i₁.val) * m) a₁.val,
        Nat.add_comm ((u₂.val * (d - r) + i₂.val) * m) a₂.val,
        Nat.mul_comm _ m, Nat.mul_comm _ m,
        Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt a₁.isLt, Nat.mod_eq_of_lt a₂.isLt] at hm
      exact hm
    have hq : u₁.val * (d - r) + i₁.val = u₂.val * (d - r) + i₂.val := by
      have hd := congrArg (· / m) heq'
      rw [Nat.add_comm ((u₁.val * (d - r) + i₁.val) * m) a₁.val,
        Nat.add_comm ((u₂.val * (d - r) + i₂.val) * m) a₂.val,
        Nat.mul_comm _ m, Nat.mul_comm _ m,
        Nat.add_mul_div_left _ _ hm_pos, Nat.add_mul_div_left _ _ hm_pos,
        Nat.div_eq_of_lt a₁.isLt, Nat.div_eq_of_lt a₂.isLt, Nat.zero_add, Nat.zero_add] at hd
      exact hd
    have hi : i₁.val = i₂.val := by
      have hm := congrArg (· % (d - r)) hq
      rw [Nat.add_comm (u₁.val * (d - r)) i₁.val, Nat.add_comm (u₂.val * (d - r)) i₂.val,
        Nat.mul_comm _ (d - r), Nat.mul_comm _ (d - r),
        Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hm
      exact hm
    have hu : u₁.val = u₂.val := by
      have hd := congrArg (· / (d - r)) hq
      rw [Nat.add_comm (u₁.val * (d - r)) i₁.val, Nat.add_comm (u₂.val * (d - r)) i₂.val,
        Nat.mul_comm _ (d - r), Nat.mul_comm _ (d - r),
        Nat.add_mul_div_left _ _ ht_pos, Nat.add_mul_div_left _ _ ht_pos,
        Nat.div_eq_of_lt i₁.isLt, Nat.div_eq_of_lt i₂.isLt, Nat.zero_add, Nat.zero_add] at hd
      exact hd
    exact ⟨Fin.ext hu, Fin.ext hi, Fin.ext ha⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private def thm56LayerEdges {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d : Nat) (hrm : r + m = s) (hr : 1 ≤ r) (k : Fin d) :
    List (LinearABPEdge F n) :=
  let N_mv := r * r * r
  let aEdges : List (LinearABPEdge F n) :=
    ((rawMvDetEdges hr).filter fun e =>
      (if k.val = 0 then e.u.val == 0 else true) &&
      (if k.val + 1 = d then e.v == N_mv else true)).map fun e =>
        { u := thm56MvSlot r m d k.val e.u.val
          v := thm56MvSlot r m d (k.val + 1) e.v
          weights := fun j =>
            (if e.negSgn then (-1 : F) else 1) * detBlockALin M r m hrm e.row e.col j }
  let bEdges : List (LinearABPEdge F n) :=
    if _hk1 : k.val + 1 < d then
      if ht : 0 < d - r then
        ((List.finRange N_mv).filter fun u =>
          if k.val = 0 then u.val == 0 else true).flatMap fun u =>
          (List.finRange m).map fun a =>
            { u := thm56MvSlot r m d k.val u.val
              v := thm56ChainSlot r m d (k.val + 1) u ⟨0, ht⟩ a
              weights := detBlockBLin M r m hrm (rowOfVert hr u) a }
      else []
    else []
  let dEdges : List (LinearABPEdge F n) :=
    if _hk0 : 1 ≤ k.val then
      if _hk1 : k.val + 1 < d then
        (List.finRange N_mv).flatMap fun u =>
          (List.finRange (d - r)).flatMap fun i =>
            if hi : i.val + 1 < d - r then
              (List.finRange m).flatMap fun a =>
                (List.finRange m).map fun b =>
                  { u := thm56ChainSlot r m d k.val u i a
                    v := thm56ChainSlot r m d (k.val + 1) u ⟨i.val + 1, hi⟩ b
                    weights := detBlockDLin M r m hrm a b }
            else []
      else []
    else []
  let cEdges : List (LinearABPEdge F n) :=
    if _hk0 : 1 ≤ k.val then
      ((rawMvDetEdges hr).filter fun e =>
        if k.val + 1 = d then e.v == N_mv else true).flatMap fun e =>
        (List.finRange (d - r)).flatMap fun i =>
          (List.finRange m).map fun b =>
            { u := thm56ChainSlot r m d k.val e.u i b
              v := thm56MvSlot r m d (k.val + 1) e.v
              weights := fun j =>
                (if e.negSgn then (-1 : F) else 1) * -(detBlockCLin M r m hrm b e.col j) }
    else []
  aEdges ++ bEdges ++ dEdges ++ cEdges

private def thm56ABP {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d : Nat) (hrm : r + m = s) (hr : 1 ≤ r) : LinearABP F n :=
  if d ≤ 1 then
    { numVerts := 2
      src := 0
      snk := 1
      edges :=
        if r = 1 then
          [{ u := 0, v := 1, weights := detBlockALin M r m hrm ⟨0, hr⟩ ⟨0, hr⟩ }]
        else []
      layer := fun v => if v = 0 then 0 else 1 }
  else
    let stride := thm56Stride r m d
    let snkIdx := 1 + (d - 1) * stride
    { numVerts := snkIdx + 1
      src := 0
      snk := snkIdx
      edges := (List.finRange d).flatMap (thm56LayerEdges M r m d hrm hr)
      layer := fun v =>
        if v = 0 then 0
        else if v < snkIdx then (v - 1) / stride + 1
        else d }

private theorem thm56LayerEdges_bounds {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d : Nat) (hrm : r + m = s) (hr : 1 ≤ r) (hd : 2 ≤ d)
    (k : Fin d) :
    ∀ e ∈ thm56LayerEdges M r m d hrm hr k,
      e.u < e.v ∧
      (k.val = 0 → e.u = 0) ∧
      (1 ≤ k.val → 1 + (k.val - 1) * thm56Stride r m d ≤ e.u ∧ e.u < 1 + k.val * thm56Stride r m d) ∧
      (k.val + 1 < d →
        1 + k.val * thm56Stride r m d ≤ e.v ∧ e.v < 1 + (k.val + 1) * thm56Stride r m d) ∧
      (k.val + 1 = d → e.v = 1 + (d - 1) * thm56Stride r m d) := by
  intro e he
  dsimp only [thm56LayerEdges] at he
  rw [List.mem_append, List.mem_append, List.mem_append] at he
  have hstride_pos : 0 < thm56Stride r m d := by dsimp only [thm56Stride]; omega
  have hsnk_eq : ∀ k', k' + 1 = d →
      1 + k' * thm56Stride r m d = 1 + (d - 1) * thm56Stride r m d := fun k' hk' => by
    rw [show d - 1 = k' by omega]
  have hmv_u : ∀ (u : Nat) (hu : u < r * r * r + 1),
      (k.val = 0 → u = 0 → thm56MvSlot r m d k.val u = 0) ∧
      (1 ≤ k.val → 1 + (k.val - 1) * thm56Stride r m d ≤ thm56MvSlot r m d k.val u ∧
        thm56MvSlot r m d k.val u < 1 + k.val * thm56Stride r m d) := by
    intro u hu
    refine ⟨fun hk0 _ => by simp [thm56MvSlot, hk0], fun hk1 => ?_⟩
    have hb := thm56MvSlot_bounds (m := m) hk1 k.isLt hu
    exact ⟨hb.1, hb.2.2⟩
  have hmv_v : ∀ (v : Nat) (hv : v < r * r * r + 1),
      (k.val + 1 < d →
        1 + k.val * thm56Stride r m d ≤ thm56MvSlot r m d (k.val + 1) v ∧
        thm56MvSlot r m d (k.val + 1) v < 1 + (k.val + 1) * thm56Stride r m d) ∧
      (k.val + 1 = d → v = r * r * r →
        thm56MvSlot r m d (k.val + 1) v = 1 + (d - 1) * thm56Stride r m d) := by
    intro v hv
    refine ⟨fun hkd => ?_, fun hkd _ => ?_⟩
    · have hb := thm56MvSlot_bounds (m := m) (by omega : 1 ≤ k.val + 1) hkd hv
      simpa [Nat.add_sub_cancel] using ⟨hb.1, hb.2.2⟩
    · have hd0 : d ≠ 0 := by omega
      simp [thm56MvSlot, hkd, hd0]
  rcases he with ((ha | hb) | hd_e) | hc
  · simp only [List.mem_map, List.mem_filter, Bool.and_eq_true] at ha
    rcases ha with ⟨emv, ⟨hemv, hflt1, hflt2⟩, rfl⟩
    have hp := rawMvDetEdges_props hr emv hemv
    have hu_lt : emv.u.val < r * r * r + 1 := by omega
    have hv_lt : emv.v < r * r * r + 1 := by omega
    have hbu := hmv_u emv.u.val hu_lt
    have hbv := hmv_v emv.v hv_lt
    have hlt_uv : thm56MvSlot r m d k.val emv.u.val < thm56MvSlot r m d (k.val + 1) emv.v := by
      by_cases hk0 : k.val = 0
      · have hu0 : emv.u.val = 0 := by simpa [hk0] using hflt1
        have h1 := (hbv.1 (by omega)).1
        rw [hbu.1 hk0 hu0]
        omega
      · have hk1 : 1 ≤ k.val := by omega
        have h1 := (hbu.2 hk1).2
        by_cases hkd : k.val + 1 = d
        · have hveq : emv.v = r * r * r := by simpa [hkd] using hflt2
          rw [hbv.2 hkd hveq]
          have hsn := hsnk_eq k.val hkd
          omega
        · have h2 := (hbv.1 (by have := k.isLt; omega)).1
          omega
    exact ⟨hlt_uv, fun hk0 => hbu.1 hk0 (by simpa [hk0] using hflt1), hbu.2, hbv.1,
      fun hkd => hbv.2 hkd (by simpa [hkd] using hflt2)⟩
  · by_cases hk1 : k.val + 1 < d
    · simp only [hk1, ↓reduceDIte] at hb
      by_cases ht : 0 < d - r
      · simp only [ht, ↓reduceDIte, List.mem_flatMap, List.mem_map, List.mem_filter] at hb
        rcases hb with ⟨u, ⟨_, hflt1⟩, a, _, rfl⟩
        have hbu := hmv_u u.val (by omega)
        have hbc := thm56ChainSlot_bounds (by omega : 1 ≤ k.val + 1) hk1 u ⟨0, ht⟩ a
        simp only [Nat.add_sub_cancel] at hbc
        have hlt_uv :
            thm56MvSlot r m d k.val u.val < thm56ChainSlot r m d (k.val + 1) u ⟨0, ht⟩ a := by
          by_cases hk0 : k.val = 0
          · have hu0 : u.val = 0 := by simpa [hk0] using hflt1
            rw [hbu.1 hk0 hu0]
            omega
          · have h1 := (hbu.2 (by omega)).2
            omega
        dsimp only
        exact ⟨hlt_uv, fun hk0 => hbu.1 hk0 (by simpa [hk0] using hflt1), hbu.2,
          fun _ => ⟨by omega, hbc.2⟩, fun hkd => by omega⟩
      · simp only [ht, ↓reduceDIte, List.not_mem_nil] at hb
    · simp only [hk1, ↓reduceDIte, List.not_mem_nil] at hb
  · by_cases hk0 : 1 ≤ k.val
    · by_cases hk1 : k.val + 1 < d
      · simp only [hk0, hk1, ↓reduceDIte, List.mem_flatMap] at hd_e
        rcases hd_e with ⟨u, _, i, _, hmem⟩
        by_cases hi : i.val + 1 < d - r
        · simp only [hi, ↓reduceDIte, List.mem_flatMap, List.mem_map] at hmem
          rcases hmem with ⟨a, _, b, _, rfl⟩
          have hbu := thm56ChainSlot_bounds hk0 k.isLt u i a
          have hbv := thm56ChainSlot_bounds (by omega : 1 ≤ k.val + 1) hk1 u ⟨i.val + 1, hi⟩ b
          simp only [Nat.add_sub_cancel] at hbv
          dsimp only
          exact ⟨by omega, fun h => by omega, fun _ => ⟨by omega, hbu.2⟩,
            fun _ => ⟨by omega, hbv.2⟩, fun hkd => by omega⟩
        · simp only [hi, ↓reduceDIte, List.not_mem_nil] at hmem
      · simp only [hk0, hk1, ↓reduceDIte, List.not_mem_nil] at hd_e
    · simp only [hk0, ↓reduceDIte, List.not_mem_nil] at hd_e
  · by_cases hk0 : 1 ≤ k.val
    · simp only [hk0, ↓reduceDIte, List.mem_flatMap, List.mem_map, List.mem_filter] at hc
      rcases hc with ⟨emv, ⟨hemv, hflt2⟩, i, _, b, _, rfl⟩
      have hp := rawMvDetEdges_props hr emv hemv
      have hbu := thm56ChainSlot_bounds hk0 k.isLt emv.u i b
      have hbv := hmv_v emv.v (by omega)
      have hlt_uv :
          thm56ChainSlot r m d k.val emv.u i b < thm56MvSlot r m d (k.val + 1) emv.v := by
        by_cases hkd : k.val + 1 = d
        · have hveq : emv.v = r * r * r := by simpa [hkd] using hflt2
          rw [hbv.2 hkd hveq]
          have hsn := hsnk_eq k.val hkd
          omega
        · have h2 := (hbv.1 (by have := k.isLt; omega)).1
          omega
      dsimp only
      exact ⟨hlt_uv, fun h => by omega, fun _ => ⟨by omega, hbu.2⟩, hbv.1,
        fun hkd => hbv.2 hkd (by simpa [hkd] using hflt2)⟩
    · simp only [hk0, ↓reduceDIte, List.not_mem_nil] at hc

private theorem thm56ABP_isHomog {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d : Nat) (hrm : r + m = s) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    (thm56ABP M r m d hrm hr).IsHomog d := by
  by_cases hd1 : d ≤ 1
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    have hwf : (thm56ABP M r m 1 hrm hr).WellFormed = true := by
      unfold thm56ABP LinearABP.WellFormed
      by_cases hr1 : r = 1 <;> simp [hr1]
    refine ⟨hwf, by simp [thm56ABP], by simp [thm56ABP], fun v hv => ?_, fun e he => ?_⟩
    · simp only [thm56ABP, Nat.le_refl, ↓reduceIte] at hv ⊢
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> simp
    · simp only [thm56ABP, Nat.le_refl, ↓reduceIte] at he ⊢
      by_cases hr1 : r = 1
      · simp only [hr1, ↓reduceIte, List.mem_singleton] at he
        subst he
        simp
      · simp [hr1] at he
  · have hd2 : 2 ≤ d := by omega
    have hstride_pos : 0 < thm56Stride r m d := by dsimp only [thm56Stride]; omega
    have hsnk_ne0 : 1 + (d - 1) * thm56Stride r m d ≠ 0 := by omega
    have hed_bounds : ∀ e ∈ (thm56ABP M r m d hrm hr).edges,
        e.u < e.v ∧ e.v < 1 + (d - 1) * thm56Stride r m d + 1 := by
      intro e he
      simp only [thm56ABP, hd1, ↓reduceIte, List.mem_flatMap] at he
      rcases he with ⟨k, _, hek⟩
      have hb := thm56LayerEdges_bounds M r m d hrm hr hd2 k e hek
      refine ⟨hb.1, ?_⟩
      by_cases hkd : k.val + 1 = d
      · rw [hb.2.2.2.2 hkd]
        exact Nat.lt_succ_self _
      · have h1 := (hb.2.2.2.1 (by have := k.isLt; omega)).2
        have hmul : (k.val + 1) * thm56Stride r m d ≤ (d - 1) * thm56Stride r m d :=
          Nat.mul_le_mul_right _ (by have := k.isLt; omega)
        omega
    have hwf : (thm56ABP M r m d hrm hr).WellFormed = true := by
      simp only [thm56ABP, hd1, ↓reduceIte, LinearABP.WellFormed, Bool.and_eq_true,
        decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨by omega, by omega⟩, fun e he => ?_⟩
      exact hed_bounds e (by simpa [thm56ABP, hd1] using he)
    refine ⟨hwf, by simp [thm56ABP, hd1], ?_, fun v hv => ?_, fun e he => ?_⟩
    · simp only [thm56ABP, hd1, ↓reduceIte, hsnk_ne0, lt_self_iff_false]
    · simp only [thm56ABP, hd1, ↓reduceIte] at hv ⊢
      by_cases hv0 : v = 0
      · subst hv0; simp; omega
      · by_cases hvs : v < 1 + (d - 1) * thm56Stride r m d
        · have hq : (v - 1) / thm56Stride r m d < d - 1 := by
            rw [Nat.div_lt_iff_lt_mul hstride_pos]
            omega
          simp only [hv0, hvs, ↓reduceIte]
          refine ⟨by omega, ⟨fun h => False.elim (Nat.succ_ne_zero _ h), fun h => False.elim h⟩,
            ⟨fun h => by omega, fun h => False.elim (Nat.lt_irrefl v (h ▸ hvs))⟩⟩
        · have hveq : v = 1 + (d - 1) * thm56Stride r m d := by omega
          subst hveq
          simp only [hsnk_ne0, lt_self_iff_false, ↓reduceIte]
          exact ⟨le_refl d, ⟨fun h => by omega, fun h => False.elim h⟩, trivial⟩
    · simp only [thm56ABP, hd1, ↓reduceIte, List.mem_flatMap] at he ⊢
      rcases he with ⟨k, _, hek⟩
      have hb := thm56LayerEdges_bounds M r m d hrm hr hd2 k e hek
      have hlayer_u :
          (if e.u = 0 then 0
           else if e.u < 1 + (d - 1) * thm56Stride r m d then
             (e.u - 1) / thm56Stride r m d + 1
           else d) = k.val := by
        by_cases hk0 : k.val = 0
        · simp [hb.2.1 hk0, hk0]
        · have hk1 : 1 ≤ k.val := by omega
          have hbu := hb.2.2.1 hk1
          have hu_ne0 : e.u ≠ 0 := by omega
          have hu_lt : e.u < 1 + (d - 1) * thm56Stride r m d := by
            have hmul : k.val * thm56Stride r m d ≤ (d - 1) * thm56Stride r m d :=
              Nat.mul_le_mul_right _ (by have := k.isLt; omega)
            omega
          have hdiv : (e.u - 1) / thm56Stride r m d = k.val - 1 := by
            apply Nat.div_eq_of_lt_le
            · omega
            · have hmul : (k.val - 1 + 1) * thm56Stride r m d = k.val * thm56Stride r m d := by
                congr 1; omega
              rw [hmul]
              omega
          simp only [hu_ne0, hu_lt, ↓reduceIte, hdiv]
          omega
      have hlayer_v :
          (if e.v = 0 then 0
           else if e.v < 1 + (d - 1) * thm56Stride r m d then
             (e.v - 1) / thm56Stride r m d + 1
           else d) = k.val + 1 := by
        by_cases hkd : k.val + 1 = d
        · rw [hb.2.2.2.2 hkd]
          simp [hkd]
        · have hbv := hb.2.2.2.1 (by have := k.isLt; omega)
          have hv_ne0 : e.v ≠ 0 := by omega
          have hv_lt : e.v < 1 + (d - 1) * thm56Stride r m d := by
            have hmul : (k.val + 1) * thm56Stride r m d ≤ (d - 1) * thm56Stride r m d :=
              Nat.mul_le_mul_right _ (by have := k.isLt; omega)
            omega
          have hdiv : (e.v - 1) / thm56Stride r m d = k.val := by
            apply Nat.div_eq_of_lt_le
            · omega
            · have hmul : (k.val + 1) * thm56Stride r m d =
                  k.val * thm56Stride r m d + thm56Stride r m d := by ring
              omega
          simp only [hv_ne0, hv_lt, ↓reduceIte, hdiv]
      rw [hlayer_u, hlayer_v]

private theorem thm56ABP_size_bounds {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d : Nat) (hrm : r + m = s) (hr : 1 ≤ r) (hd : 1 ≤ d) :
    (thm56ABP M r m d hrm hr).numVerts ≤ 6 * r ^ 3 * d ^ 2 * s + 2 ∧
    (thm56ABP M r m d hrm hr).edges.length ≤ 6 * r ^ 4 * d ^ 2 * s ^ 2 := by
  have hs_pos : 1 ≤ s := by omega
  by_cases hd1 : d ≤ 1
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    have hverts : (thm56ABP M r m 1 hrm hr).numVerts = 2 := by simp [thm56ABP]
    have hedges : (thm56ABP M r m 1 hrm hr).edges.length ≤ 1 := by
      unfold thm56ABP; simp only [Nat.le_refl, ↓reduceIte]; split_ifs <;> simp
    have h1v : 1 ≤ 6 * r ^ 3 * 1 ^ 2 * s := by nlinarith [Nat.pow_pos hr (n := 3)]
    have h1e : 1 ≤ 6 * r ^ 4 * 1 ^ 2 * s ^ 2 := by
      nlinarith [Nat.pow_pos hr (n := 4), Nat.pow_pos hs_pos (n := 2)]
    omega
  · have hd2 : 2 ≤ d := by omega
    have hverts : (thm56ABP M r m d hrm hr).numVerts ≤ 6 * r ^ 3 * d ^ 2 * s + 2 := by
      simp only [thm56ABP, hd1, ↓reduceIte, thm56Stride]
      have hdr : d - r ≤ d := Nat.sub_le d r
      have hms : m ≤ s := by omega
      have h1 : (d - 1) * (r * r * r) ≤ r ^ 3 * d ^ 2 * s := by
        calc (d - 1) * (r * r * r)
            ≤ d * r ^ 3 := by
              rw [show r * r * r = r ^ 3 by ring]
              exact Nat.mul_le_mul_right (r ^ 3) (Nat.sub_le d 1)
          _ = r ^ 3 * d := by ring
          _ ≤ r ^ 3 * (d * d * s) := Nat.mul_le_mul_left (r ^ 3) (by nlinarith)
          _ = r ^ 3 * d ^ 2 * s := by ring
      have h2 : (d - 1) ≤ r ^ 3 * d ^ 2 * s := by
        calc d - 1 ≤ d := Nat.sub_le d 1
          _ ≤ d * d := Nat.le_mul_self d
          _ = 1 * d ^ 2 * 1 := by ring
          _ ≤ r ^ 3 * d ^ 2 * s :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.one_le_pow 3 r hr)) hs_pos
      have h3 : (d - 1) * (r * r * r * (d - r) * m) ≤ r ^ 3 * d ^ 2 * s := by
        calc (d - 1) * (r * r * r * (d - r) * m)
            ≤ d * (r ^ 3 * d * s) := by
              rw [show r * r * r = r ^ 3 by ring]
              exact Nat.mul_le_mul (Nat.sub_le d 1)
                (Nat.mul_le_mul (Nat.mul_le_mul_left (r ^ 3) hdr) hms)
          _ = r ^ 3 * d ^ 2 * s := by ring
      calc 1 + (d - 1) * (r * r * r + 1 + r * r * r * (d - r) * m) + 1
          = (d - 1) * (r * r * r) + (d - 1) + (d - 1) * (r * r * r * (d - r) * m) + 2 := by ring
        _ ≤ r ^ 3 * d ^ 2 * s + r ^ 3 * d ^ 2 * s + r ^ 3 * d ^ 2 * s + 2 := by omega
        _ = 3 * (r ^ 3 * d ^ 2 * s) + 2 := by ring
        _ ≤ 6 * (r ^ 3 * d ^ 2 * s) + 2 := Nat.add_le_add_right (by omega) 2
        _ = 6 * r ^ 3 * d ^ 2 * s + 2 := by ring
    have hlayer_len : ∀ k : Fin d,
        (thm56LayerEdges M r m d hrm hr k).length ≤ 6 * r ^ 4 * d * s ^ 2 := by
      intro k
      dsimp only [thm56LayerEdges]
      rw [List.length_append, List.length_append, List.length_append]
      have hraw := rawMvDetEdges_length_le hr
      have ha_le :
          (((rawMvDetEdges hr).filter fun e =>
              (if k.val = 0 then e.u.val == 0 else true) &&
              (if k.val + 1 = d then e.v == r * r * r else true)).map fun e =>
                ({ u := thm56MvSlot r m d k.val e.u.val,
                   v := thm56MvSlot r m d (k.val + 1) e.v,
                   weights := fun j =>
                     (if e.negSgn then (-1 : F) else 1) * detBlockALin M r m hrm e.row e.col j } :
                  LinearABPEdge F n)).length ≤ 2 * r ^ 4 := by
        rw [List.length_map]
        exact le_trans (List.length_filter_le _ _) hraw
      have hb_le :
          (if _hk1 : k.val + 1 < d then
            if ht : 0 < d - r then
              (((List.finRange (r * r * r)).filter fun u =>
                if k.val = 0 then u.val == 0 else true).flatMap fun u =>
                (List.finRange m).map fun a =>
                  ({ u := thm56MvSlot r m d k.val u.val,
                     v := thm56ChainSlot r m d (k.val + 1) u ⟨0, ht⟩ a,
                     weights := detBlockBLin M r m hrm (rowOfVert hr u) a } :
                    LinearABPEdge F n))
            else []
          else []).length ≤ r ^ 3 * s := by
        by_cases hk1 : k.val + 1 < d
        · by_cases ht : 0 < d - r
          · simp only [hk1, ht, ↓reduceDIte, List.length_flatMap]
            calc ((_ : List (Fin (r * r * r))).map _).sum
                ≤ ((List.finRange (r * r * r)).filter _).length * m :=
                  thm56_list_sum_le _ _ m fun _ _ => by simp
              _ ≤ (List.finRange (r * r * r)).length * m :=
                  Nat.mul_le_mul_right m (List.length_filter_le _ _)
              _ = r ^ 3 * m := by rw [List.length_finRange]; ring
              _ ≤ r ^ 3 * s := Nat.mul_le_mul_left _ (by omega)
          · simp [hk1, ht]
        · simp [hk1]
      have hd_le :
          (if _hk0 : 1 ≤ k.val then
            if _hk1 : k.val + 1 < d then
              ((List.finRange (r * r * r)).flatMap fun u =>
                (List.finRange (d - r)).flatMap fun i =>
                  if hi : i.val + 1 < d - r then
                    (List.finRange m).flatMap fun a =>
                      (List.finRange m).map fun b =>
                        ({ u := thm56ChainSlot r m d k.val u i a,
                           v := thm56ChainSlot r m d (k.val + 1) u ⟨i.val + 1, hi⟩ b,
                           weights := detBlockDLin M r m hrm a b } : LinearABPEdge F n)
                  else [])
            else []
          else []).length ≤ r ^ 3 * d * s ^ 2 := by
        by_cases hk0 : 1 ≤ k.val
        · by_cases hk1 : k.val + 1 < d
          · simp only [hk0, hk1, ↓reduceDIte, List.length_flatMap]
            calc ((List.finRange (r * r * r)).map _).sum
                ≤ (List.finRange (r * r * r)).length * ((d - r) * m * m) := by
                  refine thm56_list_sum_le _ _ _ fun u _ => ?_
                  calc ((List.finRange (d - r)).map _).sum
                      ≤ (List.finRange (d - r)).length * (m * m) := by
                        refine thm56_list_sum_le _ _ _ fun i _ => ?_
                        by_cases hi : i.val + 1 < d - r
                        · simp only [hi, ↓reduceDIte, List.length_flatMap]
                          calc ((List.finRange m).map _).sum
                              ≤ (List.finRange m).length * m :=
                                thm56_list_sum_le _ _ m fun _ _ => by simp
                            _ = m * m := by rw [List.length_finRange]
                        · simp [hi]
                    _ = (d - r) * m * m := by rw [List.length_finRange]; ring
              _ = r ^ 3 * ((d - r) * (m * m)) := by rw [List.length_finRange]; ring
              _ ≤ r ^ 3 * (d * (s * s)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le d r)
                    (Nat.mul_le_mul (by omega) (by omega)))
              _ = r ^ 3 * d * s ^ 2 := by ring
          · simp [hk0, hk1]
        · simp [hk0]
      have hc_le :
          (if _hk0 : 1 ≤ k.val then
            (((rawMvDetEdges hr).filter fun e =>
              if k.val + 1 = d then e.v == r * r * r else true).flatMap fun e =>
              (List.finRange (d - r)).flatMap fun i =>
                (List.finRange m).map fun b =>
                  ({ u := thm56ChainSlot r m d k.val e.u i b,
                     v := thm56MvSlot r m d (k.val + 1) e.v,
                     weights := fun j =>
                       (if e.negSgn then (-1 : F) else 1) * -(detBlockCLin M r m hrm b e.col j) } :
                    LinearABPEdge F n))
          else []).length ≤ 2 * r ^ 4 * d * s := by
        by_cases hk0 : 1 ≤ k.val
        · simp only [hk0, ↓reduceDIte, List.length_flatMap]
          calc ((_ : List (RawMvEdge r)).map _).sum
              ≤ ((rawMvDetEdges hr).filter _).length * ((d - r) * m) := by
                refine thm56_list_sum_le _ _ _ fun e _ => ?_
                calc ((List.finRange (d - r)).map _).sum
                    ≤ (List.finRange (d - r)).length * m :=
                      thm56_list_sum_le _ _ m fun _ _ => by simp
                  _ = (d - r) * m := by rw [List.length_finRange]
            _ ≤ (2 * r ^ 4) * ((d - r) * m) :=
                Nat.mul_le_mul_right _ (le_trans (List.length_filter_le _ _) hraw)
            _ ≤ (2 * r ^ 4) * (d * s) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le d r) (by omega))
            _ = 2 * r ^ 4 * d * s := by ring
        · simp [hk0]
      have ha' : 2 * r ^ 4 ≤ 2 * r ^ 4 * d * s ^ 2 := by
        calc 2 * r ^ 4 = (2 * r ^ 4) * (1 * 1) := by ring
          _ ≤ (2 * r ^ 4) * (d * s ^ 2) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.one_le_pow 2 s hs_pos))
          _ = 2 * r ^ 4 * d * s ^ 2 := by ring
      have hb' : r ^ 3 * s ≤ r ^ 4 * d * s ^ 2 := by
        calc r ^ 3 * s = 1 * (r ^ 3 * s) * 1 := by ring
          _ ≤ (r * d) * (r ^ 3 * s) * s :=
              Nat.mul_le_mul (Nat.mul_le_mul_right _ (by nlinarith)) hs_pos
          _ = r ^ 4 * d * s ^ 2 := by ring
      have hd' : r ^ 3 * d * s ^ 2 ≤ r ^ 4 * d * s ^ 2 := by
        calc r ^ 3 * d * s ^ 2 = 1 * (r ^ 3 * d * s ^ 2) := by ring
          _ ≤ r * (r ^ 3 * d * s ^ 2) := Nat.mul_le_mul_right _ hr
          _ = r ^ 4 * d * s ^ 2 := by ring
      have hc' : 2 * r ^ 4 * d * s ≤ 2 * r ^ 4 * d * s ^ 2 := by
        calc 2 * r ^ 4 * d * s = (2 * r ^ 4 * d * s) * 1 := by ring
          _ ≤ (2 * r ^ 4 * d * s) * s := Nat.mul_le_mul_left _ hs_pos
          _ = 2 * r ^ 4 * d * s ^ 2 := by ring
      calc _ ≤ 2 * r ^ 4 + r ^ 3 * s + r ^ 3 * d * s ^ 2 + 2 * r ^ 4 * d * s := by
            exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha_le hb_le) hd_le) hc_le
        _ ≤ 2 * r ^ 4 * d * s ^ 2 + r ^ 4 * d * s ^ 2 + r ^ 4 * d * s ^ 2 + 2 * r ^ 4 * d * s ^ 2 :=
            by omega
        _ = 6 * r ^ 4 * d * s ^ 2 := by ring
    have hedges : (thm56ABP M r m d hrm hr).edges.length ≤ 6 * r ^ 4 * d ^ 2 * s ^ 2 := by
      simp only [thm56ABP, hd1, ↓reduceIte, List.length_flatMap]
      calc ((List.finRange d).map _).sum
          ≤ (List.finRange d).length * (6 * r ^ 4 * d * s ^ 2) :=
            thm56_list_sum_le _ _ _ fun k _ => hlayer_len k
        _ = d * (6 * r ^ 4 * d * s ^ 2) := by simp
        _ = 6 * r ^ 4 * d ^ 2 * s ^ 2 := by ring
    exact ⟨hverts, hedges⟩

private theorem list_sum_filter_map_ite {α R : Type} [AddCommMonoid R]
    (xs : List α) (p : α → Bool) (f : α → R) :
    ((xs.filter p).map f).sum = (xs.map fun a => if p a = true then f a else 0).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      cases h : p x <;> simp [h, ih]

private theorem list_sum_map_flatMap {α β R : Type} [AddCommMonoid R]
    (xs : List α) (g : α → List β) (f : β → R) :
    ((xs.flatMap g).map f).sum = (xs.map fun a => ((g a).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem list_sum_finRange_ite_eq {R : Type} [AddCommMonoid R] (d k : Nat) (hk : k < d)
    (g : Fin d → R) :
    ((List.finRange d).map fun ℓ => if ℓ.val = k then g ℓ else 0).sum = g ⟨k, hk⟩ := by
  rw [← Fin.sum_univ_def, Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro ℓ _ hne
    have hvne : ℓ.val ≠ k := fun h => hne (Fin.ext h)
    simp [hvne]
  · intro h; exact absurd (Finset.mem_univ (⟨k, hk⟩ : Fin d)) h

private noncomputable def detBlockWVec {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m t : Nat) (hrm : r + m = s) (hr : 1 ≤ r) :
    Fin (r * r) → MvPolynomial (Fin n) F := fun idx =>
  detBlockW M r m hrm t
    ⟨idx.val / r, (Nat.div_lt_iff_lt_mul hr).mpr (by simp [idx.isLt])⟩
    ⟨idx.val % r, Nat.mod_lt _ hr⟩

private theorem detBlockWVec_flatMatIdx {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m t : Nat) (hrm : r + m = s) (hr : 1 ≤ r) (i j : Fin r) :
    detBlockWVec M r m t hrm hr (flatMatIdx i j) = detBlockW M r m hrm t i j := by
  dsimp only [detBlockWVec, flatMatIdx]
  congr 1 <;> apply Fin.ext
  · dsimp only
    rw [Nat.mul_comm i.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · dsimp only
    rw [Nat.add_comm (i.val * r) j.val, Nat.mul_comm i.val r, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt j.isLt]

private theorem eval_mvDet_W_eq_det {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m t : Nat) (hrm : r + m = s) (hr : 1 ≤ r) :
    (mvDetABP F r).evalRing MvPolynomial.C (detBlockWVec M r m t hrm hr) =
      (detBlockW M r m hrm t).det := by
  rw [det_abp_eq_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  exact detBlockWVec_flatMatIdx M r m t hrm hr i j

private theorem eval_mvDet_edge_label_eq {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m t : Nat) (hrm : r + m = s) (hr : 1 ≤ r)
    (e : RawMvEdge r) :
    (e.toABPEdge F).label.eval MvPolynomial.C (detBlockWVec M r m t hrm hr) =
      sgnTerm e.negSgn (detBlockW M r m hrm t e.row e.col) := by
  dsimp only [RawMvEdge.toABPEdge]
  cases hneg : e.negSgn
  · simp [ABPLabel.eval, sgnTerm, detBlockWVec_flatMatIdx]
  · simp [ABPLabel.eval, sgnTerm, detBlockWVec_flatMatIdx]

private theorem homogeneousComponent_sgnTerm {F : Type} [CommRing F] {n : Nat}
    (k : Nat) (b : Bool) (p : MvPolynomial (Fin n) F) :
    MvPolynomial.homogeneousComponent k (sgnTerm b p) =
      sgnTerm b (MvPolynomial.homogeneousComponent k p) := by
  cases b <;> simp [sgnTerm]

private theorem homogeneousComponent_detBlockW {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m t : Nat) (hrm : r + m = s) (i j : Fin r) :
    (MvPolynomial.homogeneousComponent 0 (detBlockW M r m hrm t i j) = 0) ∧
    (MvPolynomial.homogeneousComponent 1 (detBlockW M r m hrm t i j) = detBlockA M r m hrm i j) ∧
    (∀ q : Nat, MvPolynomial.homogeneousComponent (q + 2) (detBlockW M r m hrm t i j) =
      if q < t then -((detBlockB M r m hrm * (detBlockD M r m hrm) ^ q * detBlockC M r m hrm) i j)
      else 0) := by
  have hA1 := (detBlocks_isHomogeneous_one M r m hrm).1 i j
  have hWdef : detBlockW M r m hrm t i j = detBlockA M r m hrm i j -
      ∑ p ∈ Finset.range t,
        (detBlockB M r m hrm * (detBlockD M r m hrm) ^ p * detBlockC M r m hrm) i j := by
    simp [detBlockW, Matrix.sub_apply, Matrix.sum_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [hWdef, map_sub, homogeneousComponent_eq_zero_of_isHomogeneous_ne hA1 (by omega),
      map_sum, Finset.sum_eq_zero (fun p _ => homogeneousComponent_eq_zero_of_isHomogeneous_ne
        (detBlockBDC_isHomogeneous M r m hrm p i j) (by omega)), sub_zero]
  · rw [hWdef, map_sub, homogeneousComponent_self_of_isHomogeneous hA1, map_sum,
      Finset.sum_eq_zero (fun p _ => homogeneousComponent_eq_zero_of_isHomogeneous_ne
        (detBlockBDC_isHomogeneous M r m hrm p i j) (by omega)), sub_zero]
  · intro q
    rw [hWdef, map_sub, homogeneousComponent_eq_zero_of_isHomogeneous_ne hA1 (by omega), zero_sub,
      map_sum]
    by_cases hqt : q < t
    · simp only [hqt, ↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single q]
      · exact homogeneousComponent_self_of_isHomogeneous (detBlockBDC_isHomogeneous M r m hrm q i j)
      · intro p _ hpq
        exact homogeneousComponent_eq_zero_of_isHomogeneous_ne
          (detBlockBDC_isHomogeneous M r m hrm p i j) (by omega)
      · intro h; exact absurd (Finset.mem_range.mpr hqt) h
    · simp only [hqt, ↓reduceIte]
      rw [Finset.sum_eq_zero, neg_zero]
      intro p hp
      have hpt := Finset.mem_range.mp hp
      exact homogeneousComponent_eq_zero_of_isHomogeneous_ne
        (detBlockBDC_isHomogeneous M r m hrm p i j) (by omega)

private theorem homogeneousComponent_mul_sgnTerm_detBlockW {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m t k : Nat) (hrm : r + m = s)
    (b : Bool) (i j : Fin r) (p : MvPolynomial (Fin n) F) :
    MvPolynomial.homogeneousComponent (k + 1) (p * sgnTerm b (detBlockW M r m hrm t i j)) =
      MvPolynomial.homogeneousComponent k p * sgnTerm b (detBlockA M r m hrm i j) +
      ∑ q ∈ Finset.range t,
        (if q < k then
          MvPolynomial.homogeneousComponent (k - 1 - q) p *
            sgnTerm b (-((detBlockB M r m hrm * (detBlockD M r m hrm) ^ q *
              detBlockC M r m hrm) i j))
        else 0) := by
  have hcomp := homogeneousComponent_detBlockW M r m t hrm i j
  have hzero_sgn : sgnTerm b (0 : MvPolynomial (Fin n) F) = 0 := by cases b <;> simp [sgnTerm]
  rw [homogeneousComponent_mul_eq (k + 1), Finset.sum_range_succ]
  have hz_top : MvPolynomial.homogeneousComponent (k + 1) p *
      MvPolynomial.homogeneousComponent (k + 1 - (k + 1))
        (sgnTerm b (detBlockW M r m hrm t i j)) = 0 := by
    rw [Nat.sub_self, homogeneousComponent_sgnTerm, hcomp.1, hzero_sgn, mul_zero]
  rw [hz_top, add_zero, Finset.sum_range_succ, add_comm]
  congr 1
  · simp only [show k + 1 - k = 1 by omega, homogeneousComponent_sgnTerm, hcomp.2.1]
  · have hrefl := Finset.sum_range_reflect (fun q =>
        MvPolynomial.homogeneousComponent q p *
          MvPolynomial.homogeneousComponent (k + 1 - q) (sgnTerm b (detBlockW M r m hrm t i j))) k
    rw [← hrefl]
    have hterm : ∀ q ∈ Finset.range k,
        MvPolynomial.homogeneousComponent (k - 1 - q) p *
          MvPolynomial.homogeneousComponent (k + 1 - (k - 1 - q))
            (sgnTerm b (detBlockW M r m hrm t i j)) =
        if q < t then
          MvPolynomial.homogeneousComponent (k - 1 - q) p *
            sgnTerm b (-((detBlockB M r m hrm * (detBlockD M r m hrm) ^ q *
              detBlockC M r m hrm) i j))
        else 0 := by
      intro q hqk
      have hqk' := Finset.mem_range.mp hqk
      rw [show k + 1 - (k - 1 - q) = q + 2 by omega, homogeneousComponent_sgnTerm, hcomp.2.2 q]
      split_ifs <;> simp [hzero_sgn]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_filter]
    congr 1
    ext q
    simp only [Finset.mem_filter, Finset.mem_range]
    omega

private theorem thm56_list_sum_add {α R : Type} [AddCommMonoid R]
    (xs : List α) (f g : α → R) :
    (xs.map f).sum + (xs.map g).sum = (xs.map fun a => f a + g a).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [add_assoc (f x), add_left_comm (List.map f xs).sum (g x) (List.map g xs).sum,
        ← add_assoc (f x), ih]

private theorem thm56_list_sum_eq_zero {α R : Type} [AddCommMonoid R]
    (xs : List α) (f : α → R) (hf : ∀ x ∈ xs, f x = 0) :
    (xs.map f).sum = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, hf x List.mem_cons_self, zero_add]
      exact ih fun y hy => hf y (List.mem_cons_of_mem x hy)

private theorem thm56_hasMinDeg_list_sum {F : Type} [CommRing F] {n k : Nat}
    (xs : List (MvPolynomial (Fin n) F)) (hxs : ∀ p ∈ xs, HasMinDeg k p) :
    HasMinDeg k xs.sum := by
  induction xs with
  | nil => simp [HasMinDeg]
  | cons p ps ih =>
      rw [List.sum_cons]
      exact hasMinDeg_add (hxs p List.mem_cons_self)
        (ih fun q hq => hxs q (List.mem_cons_of_mem p hq))

private theorem sgnTerm_detBlockA_eval {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) (emv : RawMvEdge r) :
    linFormPoly (fun j =>
        (if emv.negSgn then (-1 : F) else 1) * detBlockALin M r m hrm emv.row emv.col j) =
      sgnTerm emv.negSgn (detBlockA M r m hrm emv.row emv.col) := by
  cases emv.negSgn <;>
    simp [linFormPoly, detBlockA, detBlockALin, sgnTerm, Finset.sum_neg_distrib, neg_mul]

private theorem sgnTerm_detBlockC_eval {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) (b : Fin m) (emv : RawMvEdge r) :
    linFormPoly (fun j =>
        (if emv.negSgn then (-1 : F) else 1) * -(detBlockCLin M r m hrm b emv.col j)) =
      sgnTerm emv.negSgn (-(detBlockC M r m hrm b emv.col)) := by
  cases emv.negSgn <;>
    simp [linFormPoly, detBlockC, detBlockCLin, sgnTerm, Finset.sum_neg_distrib, neg_mul]

private theorem sgnTerm_sum_fin {F : Type} [CommRing F] {n m : Nat} (negSgn : Bool)
    (g : Fin m → MvPolynomial (Fin n) F) :
    (∑ b : Fin m, sgnTerm negSgn (g b)) = sgnTerm negSgn (∑ b : Fin m, g b) := by
  cases negSgn <;> simp [sgnTerm, Finset.sum_neg_distrib]

private theorem eval_aEdge_eq {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) (u v : Nat) (emv : RawMvEdge r) :
    ({ u := u, v := v,
       weights := fun j =>
         (if emv.negSgn then (-1 : F) else 1) * detBlockALin M r m hrm emv.row emv.col j :
       LinearABPEdge F n }).eval MvPolynomial.C MvPolynomial.X =
      sgnTerm emv.negSgn (detBlockA M r m hrm emv.row emv.col) := by
  rw [LinearABPEdge.eval_mvPoly]
  exact sgnTerm_detBlockA_eval M r m hrm emv

private theorem eval_cEdge_eq {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) (u v : Nat) (b : Fin m)
    (emv : RawMvEdge r) :
    ({ u := u, v := v,
       weights := fun j =>
         (if emv.negSgn then (-1 : F) else 1) * -(detBlockCLin M r m hrm b emv.col j) :
       LinearABPEdge F n }).eval MvPolynomial.C MvPolynomial.X =
      sgnTerm emv.negSgn (-(detBlockC M r m hrm b emv.col)) := by
  rw [LinearABPEdge.eval_mvPoly]
  exact sgnTerm_detBlockC_eval M r m hrm b emv

private theorem thm56_oldVal_inc_eq {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d : Nat) (hrm : r + m = s) (hr : 1 ≤ r)
    {v : Nat} (hv0 : 0 < v) (hvr : v ≤ r * r * r) :
    let oldVal := fun u =>
      (evalABPVerts 0 (mvDetEdges F r) MvPolynomial.C (detBlockWVec M r m (d - r) hrm hr)
        (r * r * r + 1)).getD u 0
    oldVal v =
      ((rawMvDetEdges hr).map fun e =>
        if e.v = v then
          oldVal e.u.val * sgnTerm e.negSgn (detBlockW M r m hrm (d - r) e.row e.col)
        else 0).sum := by
  intro oldVal
  have hmv_wf : ∀ e ∈ mvDetEdges F r, e.u < e.v := by
    have hwf := mvDetABP_wellFormed F r
    simp only [mvDetABP, show r ≠ 0 by omega, ↓reduceIte, ABP.WellFormed, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true] at hwf
    exact fun e he => (hwf.2 e he).1
  have hstep := evalABPVerts_getD_step_of_wf 0 (mvDetEdges F r) hmv_wf MvPolynomial.C
    (detBlockWVec M r m (d - r) hrm hr) (show v < r * r * r + 1 by omega)
  have hvne : v ≠ 0 := by omega
  change oldVal v = (if v = 0 then 1 else 0) +
    (((mvDetEdges F r).filter fun e => e.v == v).map fun e =>
      oldVal e.u * e.label.eval MvPolynomial.C (detBlockWVec M r m (d - r) hrm hr)).sum at hstep
  rw [hstep, ite_eq_right_iff.mpr (fun h => absurd h hvne), zero_add]
  have hmap :
      ((mvDetEdges F r).filter fun e => e.v == v).map
          (fun e => oldVal e.u * e.label.eval MvPolynomial.C (detBlockWVec M r m (d - r) hrm hr)) =
        ((rawMvDetEdges hr).filter fun e => (e.toABPEdge F).v == v).map
          (fun e => oldVal e.u.val *
            (e.toABPEdge F).label.eval MvPolynomial.C (detBlockWVec M r m (d - r) hrm hr)) := by
    rw [← rawMvDetEdges_map_toABPEdge F hr, List.filter_map, List.map_map]
    rfl
  rw [hmap, list_sum_filter_map_ite]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  have hveq : (e.toABPEdge F).v = e.v := rfl
  by_cases hev : e.v = v
  · have hbt : ((e.toABPEdge F).v == v) = true := by simp [hveq, hev]
    simp only [hbt, hev, ↓reduceIte, eval_mvDet_edge_label_eq]
  · have hbf : ((e.toABPEdge F).v == v) = false := beq_false_of_ne (by rw [hveq]; exact hev)
    simp only [hbf, hev, Bool.false_eq_true, ↓reduceIte]

private theorem thm56_oldVal_zero_and_minDeg {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m : Nat) (hrm : r + m = s) (hr : 1 ≤ r) (d : Nat) :
    let oldVal := fun u =>
      (evalABPVerts 0 (mvDetEdges F r) MvPolynomial.C (detBlockWVec M r m (d - r) hrm hr)
        (r * r * r + 1)).getD u 0
    oldVal 0 = 1 ∧
    (∀ v, 0 < v → v ≤ r * r * r → HasMinDeg 1 (oldVal v)) := by
  intro oldVal
  have hmv_wf : ∀ e ∈ mvDetEdges F r, e.u < e.v := by
    have hwf := mvDetABP_wellFormed F r
    simp only [mvDetABP, show r ≠ 0 by omega, ↓reduceIte, ABP.WellFormed, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true] at hwf
    exact fun e he => (hwf.2 e he).1
  have hzero : oldVal 0 = 1 := by
    dsimp only [oldVal]
    rw [evalABPVerts_getD_step_of_wf 0 (mvDetEdges F r) hmv_wf MvPolynomial.C
      (detBlockWVec M r m (d - r) hrm hr) (by omega)]
    have hnil : (mvDetEdges F r).filter (fun e => e.v == 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he hbeq
      simp only [beq_iff_eq] at hbeq
      have hlt := hmv_wf e he
      rw [hbeq] at hlt
      omega
    rw [hnil]
    simp
  refine ⟨hzero, fun v hv0 hvr => ?_⟩
  have hinc := thm56_oldVal_inc_eq M r m d hrm hr hv0 hvr
  change oldVal v = _ at hinc
  rw [hinc]
  refine thm56_hasMinDeg_list_sum _ fun p hp => ?_
  rcases List.mem_map.mp hp with ⟨e, _, rfl⟩
  by_cases hev : e.v = v
  · simp only [hev, ↓reduceIte]
    have hminW : HasMinDeg 1 (sgnTerm e.negSgn (detBlockW M r m hrm (d - r) e.row e.col)) := by
      cases e.negSgn
      · simpa [sgnTerm] using hasMinDeg_one_detBlockW M r m hrm (d - r) e.row e.col
      · simpa [sgnTerm] using hasMinDeg_neg (hasMinDeg_one_detBlockW M r m hrm (d - r) e.row e.col)
    simpa [Nat.zero_add] using hasMinDeg_mul (hasMinDeg_zero _) hminW
  · simp only [hev, ↓reduceIte]
    intro μ hne
    simp at hne

private theorem thm56_oldVal_step {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d : Nat) (hrm : r + m = s) (hr : 1 ≤ r)
    {v : Nat} (hv0 : 0 < v) (hvr : v ≤ r * r * r) (k : Nat) :
    let oldVal := fun u =>
      (evalABPVerts 0 (mvDetEdges F r) MvPolynomial.C (detBlockWVec M r m (d - r) hrm hr)
        (r * r * r + 1)).getD u 0
    MvPolynomial.homogeneousComponent (k + 1) (oldVal v) =
      ((rawMvDetEdges hr).map fun e =>
        if e.v = v then
          MvPolynomial.homogeneousComponent (k + 1)
            (oldVal e.u.val * sgnTerm e.negSgn (detBlockW M r m hrm (d - r) e.row e.col))
        else 0).sum := by
  intro oldVal
  have hinc := thm56_oldVal_inc_eq M r m d hrm hr hv0 hvr
  change oldVal v = _ at hinc
  rw [hinc, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  dsimp only [Function.comp_def]
  by_cases hev : e.v = v
  · simp only [hev, ↓reduceIte]
    rfl
  · simp only [hev, ↓reduceIte, map_zero]

private theorem thm56_valAt_layer_eq {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d : Nat) (hrm : r + m = s) (hr : 1 ≤ r) (hd2 : 2 ≤ d)
    {k : Nat} (hk : k < d) {w : Nat}
    (hw_bnd :
      (k + 1 < d → 1 + k * thm56Stride r m d ≤ w ∧ w < 1 + (k + 1) * thm56Stride r m d) ∧
      (k + 1 = d → w = 1 + (d - 1) * thm56Stride r m d)) :
    let A := thm56ABP M r m d hrm hr
    let valAt := fun u =>
      (evalLinearABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X A.numVerts).getD u 0
    valAt w =
      ((thm56LayerEdges M r m d hrm hr ⟨k, hk⟩).map fun e =>
        if e.v = w then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum := by
  intro A valAt
  have hd1 : ¬ d ≤ 1 := by omega
  have hhom := thm56ABP_isHomog M r m d hrm hr (by omega : 1 ≤ d)
  have hwf_parsed : (A.src < A.numVerts ∧ A.snk < A.numVerts) ∧
      ∀ e ∈ A.edges, e.u < e.v ∧ e.v < A.numVerts := by
    simpa [LinearABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using
      hhom.1
  have hstride_pos : 0 < thm56Stride r m d := by dsimp only [thm56Stride]; omega
  have hw_pos : 0 < w := by
    by_cases hk1 : k + 1 < d
    · have := (hw_bnd.1 hk1).1; omega
    · have hkeq : k + 1 = d := by omega
      rw [hw_bnd.2 hkeq]; omega
  have hw_lt : w < A.numVerts := by
    simp only [A, thm56ABP, hd1, ↓reduceIte]
    by_cases hk1 : k + 1 < d
    · have h1 := (hw_bnd.1 hk1).2
      have hmul : (k + 1) * thm56Stride r m d ≤ (d - 1) * thm56Stride r m d :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have hkeq : k + 1 = d := by omega
      rw [hw_bnd.2 hkeq]; omega
  have hsrc : A.src = 0 := by simp [A, thm56ABP, hd1]
  have hw_ne_src : w ≠ A.src := by omega
  have hstep := evalLinearABPVerts_getD_step_of_wf A.src A.edges
    (fun e he => (hwf_parsed.2 e he).1) MvPolynomial.C MvPolynomial.X hw_lt
  change valAt w = (if w = A.src then 1 else 0) +
    ((A.edges.filter fun e => e.v == w).map fun e =>
      valAt e.u * e.eval MvPolynomial.C MvPolynomial.X).sum at hstep
  rw [hstep, ite_eq_right_iff.mpr (fun h => absurd h hw_ne_src), zero_add, list_sum_filter_map_ite]
  have hAedges : A.edges = (List.finRange d).flatMap (thm56LayerEdges M r m d hrm hr) := by
    simp [A, thm56ABP, hd1]
  have hmap_edges :
      (A.edges.map fun e =>
        if (e.v == w) = true then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0) =
      (((List.finRange d).flatMap (thm56LayerEdges M r m d hrm hr)).map fun e =>
        if (e.v == w) = true then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0) := by
    rw [hAedges]
  rw [hmap_edges, list_sum_map_flatMap]
  have hsplit :
      ((List.finRange d).map fun ℓ : Fin d =>
        ((thm56LayerEdges M r m d hrm hr ℓ).map fun e =>
          if (e.v == w) = true then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum).sum =
      ((List.finRange d).map fun ℓ : Fin d =>
        if ℓ.val = k then
          ((thm56LayerEdges M r m d hrm hr ℓ).map fun e =>
            if e.v = w then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum
        else 0).sum := by
    congr 1
    refine List.map_congr_left fun ℓ _ => ?_
    by_cases hℓk : ℓ.val = k
    · simp only [hℓk, ↓reduceIte]
      congr 1
      refine List.map_congr_left fun e _ => ?_
      simp [beq_iff_eq]
    · simp only [hℓk, ↓reduceIte]
      refine thm56_list_sum_eq_zero _ _ fun e he => ?_
      have hb := thm56LayerEdges_bounds M r m d hrm hr hd2 ℓ e he
      have hne : e.v ≠ w := by
        by_cases hℓ1 : ℓ.val + 1 < d
        · have hev := hb.2.2.2.1 hℓ1
          by_cases hk1 : k + 1 < d
          · have hwb := hw_bnd.1 hk1
            rcases Nat.lt_or_gt_of_ne hℓk with hlt | hgt
            · have hmul : (ℓ.val + 1) * thm56Stride r m d ≤ k * thm56Stride r m d :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            · have hmul : (k + 1) * thm56Stride r m d ≤ ℓ.val * thm56Stride r m d :=
                Nat.mul_le_mul_right _ (by omega)
              omega
          · have hkeq : k + 1 = d := by omega
            have hweq := hw_bnd.2 hkeq
            have hmul : (ℓ.val + 1) * thm56Stride r m d ≤ (d - 1) * thm56Stride r m d :=
              Nat.mul_le_mul_right _ (by omega)
            omega
        · have hℓeq : ℓ.val + 1 = d := by have := ℓ.isLt; omega
          have heveq := hb.2.2.2.2 hℓeq
          have hk1 : k + 1 < d := by omega
          have hwb := hw_bnd.1 hk1
          have hmul : (k + 1) * thm56Stride r m d ≤ (d - 1) * thm56Stride r m d :=
            Nat.mul_le_mul_right _ (by omega)
          omega
      have hbf : (e.v == w) = false := beq_false_of_ne hne
      simp [hbf]
  rw [hsplit, list_sum_finRange_ite_eq d k hk]

private theorem thm56_eval_chainSlot {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d : Nat) (hrm : r + m = s) (hr : 1 ≤ r) (hd2 : 2 ≤ d)
    (k : Nat) (hkd : k + 1 < d) :
    let oldVal := fun u =>
      (evalABPVerts 0 (mvDetEdges F r) MvPolynomial.C (detBlockWVec M r m (d - r) hrm hr)
        (r * r * r + 1)).getD u 0
    let A := thm56ABP M r m d hrm hr
    let valAt := fun u =>
      (evalLinearABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X A.numVerts).getD u 0
    (k = 0 → valAt 0 = 1) →
    (1 ≤ k →
      (∀ v, v ≤ r * r * r → valAt (thm56MvSlot r m d k v) = MvPolynomial.homogeneousComponent k (oldVal v)) ∧
      (∀ (u : Fin (r * r * r)) (i : Fin (d - r)) (b : Fin m),
        valAt (thm56ChainSlot r m d k u i b) =
          if i.val < k then
            MvPolynomial.homogeneousComponent (k - 1 - i.val) (oldVal u.val) *
              (detBlockB M r m hrm * (detBlockD M r m hrm) ^ i.val) (rowOfVert hr u) b
          else 0)) →
    ∀ (u : Fin (r * r * r)) (i : Fin (d - r)) (b : Fin m),
      valAt (thm56ChainSlot r m d (k + 1) u i b) =
        if i.val < k + 1 then
          MvPolynomial.homogeneousComponent (k + 1 - 1 - i.val) (oldVal u.val) *
            (detBlockB M r m hrm * (detBlockD M r m hrm) ^ i.val) (rowOfVert hr u) b
        else 0 := by
  intro oldVal A valAt hk0_val hk1_val u i b
  let w := thm56ChainSlot r m d (k + 1) u i b
  have hcb := thm56ChainSlot_bounds (by omega : 1 ≤ k + 1) hkd u i b
  simp only [Nat.add_sub_cancel] at hcb
  have hlay := thm56_valAt_layer_eq M r m d hrm hr hd2 (by omega : k < d) (w := w)
    ⟨fun _ => ⟨by omega, hcb.2⟩, fun h => by omega⟩
  change valAt w = _ at hlay
  rw [hlay]
  dsimp only [thm56LayerEdges]
  simp only [List.map_append, List.sum_append]
  have ha0 :
      ((((rawMvDetEdges hr).filter fun e =>
          (if k = 0 then e.u.val == 0 else true) &&
          (if k + 1 = d then e.v == r * r * r else true)).map fun e =>
            { u := thm56MvSlot r m d k e.u.val,
              v := thm56MvSlot r m d (k + 1) e.v,
              weights := fun j =>
                (if e.negSgn then (-1 : F) else 1) * detBlockALin M r m hrm e.row e.col j :
              LinearABPEdge F n }).map fun e =>
          if e.v = w then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum = 0 := by
    refine thm56_list_sum_eq_zero _ _ fun e he => ?_
    rcases List.mem_map.mp he with ⟨emv, hemv, rfl⟩
    have hemv' := (List.mem_filter.mp hemv).1
    have hp := rawMvDetEdges_props hr emv hemv'
    have hne : thm56MvSlot r m d (k + 1) emv.v ≠ w :=
      thm56MvSlot_ne_chainSlot (by omega) hkd (by omega) (by omega) hkd u i b
    dsimp only
    rw [ite_eq_right_iff]
    intro h; exact absurd h hne
  have hc0 :
      ((if _hk0 : 1 ≤ k then
          ((rawMvDetEdges hr).filter fun e =>
            if k + 1 = d then e.v == r * r * r else true).flatMap fun e =>
            (List.finRange (d - r)).flatMap fun i' =>
              (List.finRange m).map fun b' =>
                { u := thm56ChainSlot r m d k e.u i' b',
                  v := thm56MvSlot r m d (k + 1) e.v,
                  weights := fun j =>
                    (if e.negSgn then (-1 : F) else 1) * -(detBlockCLin M r m hrm b' e.col j) :
                  LinearABPEdge F n }
        else []).map fun e =>
          if e.v = w then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum = 0 := by
    by_cases hk0 : 1 ≤ k
    · simp only [hk0, ↓reduceDIte]
      refine thm56_list_sum_eq_zero _ _ fun e he => ?_
      rcases List.mem_flatMap.mp he with ⟨emv, hemv, he1⟩
      rcases List.mem_flatMap.mp he1 with ⟨i', _, he2⟩
      rcases List.mem_map.mp he2 with ⟨b', _, rfl⟩
      have hemv' := (List.mem_filter.mp hemv).1
      have hp := rawMvDetEdges_props hr emv hemv'
      have hne : thm56MvSlot r m d (k + 1) emv.v ≠ w :=
        thm56MvSlot_ne_chainSlot (by omega) hkd (by omega) (by omega) hkd u i b
      dsimp only
      rw [ite_eq_right_iff]
      intro h; exact absurd h hne
    · simp only [hk0, ↓reduceDIte, List.map_nil, List.sum_nil]
  rw [ha0, zero_add, hc0, add_zero]
  have ht : 0 < d - r := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hold := thm56_oldVal_zero_and_minDeg M r m hrm hr d
  by_cases hi0 : i.val = 0
  · have hd0 :
        ((if _hk0 : 1 ≤ k then
            if _hk1 : k + 1 < d then
              (List.finRange (r * r * r)).flatMap fun u' =>
                (List.finRange (d - r)).flatMap fun i' =>
                  if hi' : i'.val + 1 < d - r then
                    (List.finRange m).flatMap fun a =>
                      (List.finRange m).map fun b' =>
                        { u := thm56ChainSlot r m d k u' i' a,
                          v := thm56ChainSlot r m d (k + 1) u' ⟨i'.val + 1, hi'⟩ b',
                          weights := detBlockDLin M r m hrm a b' : LinearABPEdge F n }
                  else []
            else []
          else []).map fun e =>
            if e.v = w then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum = 0 := by
      by_cases hk0 : 1 ≤ k
      · simp only [hk0, hkd, ↓reduceDIte]
        refine thm56_list_sum_eq_zero _ _ fun e he => ?_
        rcases List.mem_flatMap.mp he with ⟨u', _, he1⟩
        rcases List.mem_flatMap.mp he1 with ⟨i', _, he2⟩
        by_cases hi' : i'.val + 1 < d - r
        · simp only [hi', ↓reduceDIte, List.mem_flatMap, List.mem_map] at he2
          rcases he2 with ⟨a, _, b', _, rfl⟩
          dsimp only
          rw [ite_eq_right_iff]
          intro heq
          have hinj := (thm56ChainSlot_inj_same u' u ⟨i'.val + 1, hi'⟩ i b' b).mp heq
          have : i'.val + 1 = i.val := congrArg Fin.val hinj.2.1
          omega
        · simp only [hi', ↓reduceDIte, List.not_mem_nil] at he2
      · simp only [hk0, ↓reduceDIte, List.map_nil, List.sum_nil]
    rw [hd0, add_zero]
    simp only [hkd, ht, ↓reduceDIte, list_sum_map_flatMap, list_sum_filter_map_ite, List.map_map]
    simp_rw [Function.comp_def, ← Fin.sum_univ_def]
    rw [Finset.sum_eq_single u]
    · have hfl :
          (if k = 0 then u.val == 0 else true) = true →
          (∑ b_1 : Fin m,
              if thm56ChainSlot r m d (k + 1) u ⟨0, ht⟩ b_1 = w then
                valAt (thm56MvSlot r m d k u.val) *
                  ({ u := thm56MvSlot r m d k u.val,
                     v := thm56ChainSlot r m d (k + 1) u ⟨0, ht⟩ b_1,
                     weights := detBlockBLin M r m hrm (rowOfVert hr u) b_1 :
                    LinearABPEdge F n }).eval MvPolynomial.C MvPolynomial.X
              else 0) =
            valAt (thm56MvSlot r m d k u.val) * detBlockB M r m hrm (rowOfVert hr u) b := by
        intro _
        rw [Finset.sum_eq_single b]
        · have hieq : (⟨0, ht⟩ : Fin (d - r)) = i := Fin.ext hi0.symm
          simp only [w, hieq, ↓reduceIte]
          rfl
        · intro b' _ hne
          rw [ite_eq_right_iff]
          intro heq
          exact absurd ((thm56ChainSlot_inj_same u u ⟨0, ht⟩ i b' b).mp heq).2.2 hne
        · intro h; exact absurd (Finset.mem_univ b) h
      have hrhs :
          (if i.val < k + 1 then
            MvPolynomial.homogeneousComponent (k + 1 - 1 - i.val) (oldVal u.val) *
              (detBlockB M r m hrm * (detBlockD M r m hrm) ^ i.val) (rowOfVert hr u) b
          else 0) =
          MvPolynomial.homogeneousComponent k (oldVal u.val) *
            detBlockB M r m hrm (rowOfVert hr u) b := by
        simp only [hi0, Nat.zero_lt_succ, Nat.add_sub_cancel, Nat.sub_zero, pow_zero,
          Matrix.mul_one, ↓reduceIte]
      rw [hrhs]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte]
        by_cases hu0 : u.val = 0
        · have hu0b : (u.val == 0) = true := beq_iff_eq.mpr hu0
          have hu0_eq : ((u.val == 0) = true) ↔ True := iff_true_intro hu0b
          simp only [hu0_eq, ↓reduceIte]
          rw [hfl (by simp [hu0]), hu0]
          have hmvs : thm56MvSlot r m d 0 0 = 0 := rfl
          have hold0 : oldVal 0 = 1 := hold.1
          rw [hmvs, hk0_val rfl, hold0, homogeneousComponent_self_of_isHomogeneous
            (MvPolynomial.isHomogeneous_one (Fin n) F)]
        · have hu0b : (u.val == 0) = false := beq_false_of_ne hu0
          have hu0_false : ((u.val == 0) = true) ↔ False := by simp [hu0b]
          simp only [hu0_false, ↓reduceIte]
          have hm0 : MvPolynomial.homogeneousComponent 0 (oldVal u.val) = 0 :=
            homogeneousComponent_eq_zero_of_hasMinDeg
              (hold.2 u.val (by omega) (le_of_lt u.isLt)) (by omega)
          rw [hm0, zero_mul]
      · have hk0b : (if k = 0 then u.val == 0 else true) = true := by simp [hk0]
        have hk0_eq : ((if k = 0 then u.val == 0 else true) = true) ↔ True := iff_true_intro hk0b
        simp only [hk0_eq, ↓reduceIte]
        rw [hfl hk0b, (hk1_val (by omega)).1 u.val (le_of_lt u.isLt)]
    · intro u' _ hne
      by_cases hcond : (if k = 0 then u'.val == 0 else true) = true
      · have hct : ((if k = 0 then u'.val == 0 else true) = true) ↔ True := iff_true_intro hcond
        simp only [hct, ↓reduceIte]
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [ite_eq_right_iff]
        intro heq
        exact absurd ((thm56ChainSlot_inj_same u' u ⟨0, ht⟩ i a b).mp heq).1 hne
      · have hcf : (if k = 0 then u'.val == 0 else true) = false := Bool.eq_false_iff.mpr hcond
        simp [hcf]
    · intro h; exact absurd (Finset.mem_univ u) h
  · have hb0 :
        ((if _hk1 : k + 1 < d then
            if ht' : 0 < d - r then
              ((List.finRange (r * r * r)).filter fun u' =>
                if k = 0 then u'.val == 0 else true).flatMap fun u' =>
                (List.finRange m).map fun a =>
                  { u := thm56MvSlot r m d k u'.val,
                    v := thm56ChainSlot r m d (k + 1) u' ⟨0, ht'⟩ a,
                    weights := detBlockBLin M r m hrm (rowOfVert hr u') a :
                    LinearABPEdge F n }
            else []
          else []).map fun e =>
            if e.v = w then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum = 0 := by
      simp only [hkd, ht, ↓reduceDIte]
      refine thm56_list_sum_eq_zero _ _ fun e he => ?_
      rcases List.mem_flatMap.mp he with ⟨u', _, he1⟩
      rcases List.mem_map.mp he1 with ⟨a, _, rfl⟩
      dsimp only
      rw [ite_eq_right_iff]
      intro heq
      have hinj := (thm56ChainSlot_inj_same u' u ⟨0, ht⟩ i a b).mp heq
      have h0 : (0 : Nat) = i.val := congrArg Fin.val hinj.2.1
      omega
    rw [hb0, zero_add]
    by_cases hk0 : 1 ≤ k
    · simp only [hk0, hkd, ↓reduceDIte, list_sum_map_flatMap]
      simp_rw [← Fin.sum_univ_def]
      let jFin : Fin (d - r) := ⟨i.val - 1, by omega⟩
      have hj1 : jFin.val + 1 < d - r := by dsimp [jFin]; have := i.isLt; omega
      have hjFin_eq : (⟨jFin.val + 1, hj1⟩ : Fin (d - r)) = i := by
        apply Fin.ext; dsimp [jFin]; omega
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single jFin]
        · simp only [hj1, ↓reduceDIte, list_sum_map_flatMap, List.map_map]
          simp_rw [Function.comp_def, ← Fin.sum_univ_def]
          have hsum_b :
              (∑ a : Fin m, ∑ b' : Fin m,
                if thm56ChainSlot r m d (k + 1) u ⟨jFin.val + 1, hj1⟩ b' = w then
                  valAt (thm56ChainSlot r m d k u jFin a) *
                    ({ u := thm56ChainSlot r m d k u jFin a,
                       v := thm56ChainSlot r m d (k + 1) u ⟨jFin.val + 1, hj1⟩ b',
                       weights := detBlockDLin M r m hrm a b' :
                      LinearABPEdge F n }).eval MvPolynomial.C MvPolynomial.X
                else 0) =
              ∑ a : Fin m,
                valAt (thm56ChainSlot r m d k u jFin a) * detBlockD M r m hrm a b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single b]
            · simp only [w, hjFin_eq, ↓reduceIte]
              congr 1
              exact (detBlockD_eq_linFormPoly M r m hrm a b).symm
            · intro b' _ hne
              rw [ite_eq_right_iff]
              intro heq
              exact absurd ((thm56ChainSlot_inj_same u u ⟨jFin.val + 1, hj1⟩ i b' b).mp heq).2.2
                hne
            · intro h; exact absurd (Finset.mem_univ b) h
          rw [hsum_b]
          have hchain := (hk1_val hk0).2 u jFin
          by_cases hjk : jFin.val < k
          · have hik : i.val < k + 1 := by dsimp [jFin] at hjk; omega
            simp only [hik, ↓reduceIte]
            have hstep : ∀ a : Fin m,
                valAt (thm56ChainSlot r m d k u jFin a) * detBlockD M r m hrm a b =
                  MvPolynomial.homogeneousComponent (k + 1 - 1 - i.val) (oldVal u.val) *
                    ((detBlockB M r m hrm * (detBlockD M r m hrm) ^ jFin.val)
                      (rowOfVert hr u) a * detBlockD M r m hrm a b) := by
              intro a
              rw [hchain a]
              simp only [hjk, ↓reduceIte]
              rw [show k - 1 - jFin.val = k + 1 - 1 - i.val by dsimp [jFin]; omega, mul_assoc]
            rw [Finset.sum_congr rfl (fun a _ => hstep a), ← Finset.mul_sum]
            congr 1
            rw [← Matrix.mul_apply, Matrix.mul_assoc, ← pow_succ]
            have hexp : jFin.val + 1 = i.val := by dsimp [jFin]; omega
            rw [hexp]
          · have hik : ¬ i.val < k + 1 := by dsimp [jFin] at hjk; omega
            simp only [hik, ↓reduceIte]
            refine Finset.sum_eq_zero fun a _ => ?_
            rw [hchain a]
            have hjkn : ¬ jFin.val < k := hjk
            simp [hjkn]
        · intro i' _ hne
          by_cases hi' : i'.val + 1 < d - r
          · simp only [hi', ↓reduceDIte, list_sum_map_flatMap, List.map_map]
            simp_rw [Function.comp_def, ← Fin.sum_univ_def]
            refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b' _ => ?_
            rw [ite_eq_right_iff]
            intro heq
            have hinj := (thm56ChainSlot_inj_same u u ⟨i'.val + 1, hi'⟩ i b' b).mp heq
            have hv : i'.val + 1 = i.val := congrArg Fin.val hinj.2.1
            exact absurd (Fin.ext (by dsimp [jFin]; omega)) hne
          · simp only [hi', ↓reduceDIte, List.map_nil, List.sum_nil]
        · intro h; exact absurd (Finset.mem_univ jFin) h
      · intro u' _ hne
        refine Finset.sum_eq_zero fun i' _ => ?_
        by_cases hi' : i'.val + 1 < d - r
        · simp only [hi', ↓reduceDIte, list_sum_map_flatMap, List.map_map]
          simp_rw [Function.comp_def, ← Fin.sum_univ_def]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b' _ => ?_
          rw [ite_eq_right_iff]
          intro heq
          exact absurd ((thm56ChainSlot_inj_same u' u ⟨i'.val + 1, hi'⟩ i b' b).mp heq).1 hne
        · simp only [hi', ↓reduceDIte, List.map_nil, List.sum_nil]
      · intro h; exact absurd (Finset.mem_univ u) h
    · simp only [hk0, ↓reduceDIte, List.map_nil, List.sum_nil]
      have hik : ¬ i.val < k + 1 := by omega
      simp only [hik, ↓reduceIte]

private theorem thm56_eval_mvSlot {F : Type} [CommRing F] {n s : Nat}
    (M : DetMatrix F n s) (r m d : Nat) (hrm : r + m = s) (hr : 1 ≤ r) (hd2 : 2 ≤ d)
    (k : Nat) (hk1 : k + 1 ≤ d) :
    let oldVal := fun u =>
      (evalABPVerts 0 (mvDetEdges F r) MvPolynomial.C (detBlockWVec M r m (d - r) hrm hr)
        (r * r * r + 1)).getD u 0
    let A := thm56ABP M r m d hrm hr
    let valAt := fun u =>
      (evalLinearABPVerts A.src A.edges MvPolynomial.C MvPolynomial.X A.numVerts).getD u 0
    (k = 0 → valAt 0 = 1) →
    (1 ≤ k →
      (∀ v, v ≤ r * r * r → valAt (thm56MvSlot r m d k v) = MvPolynomial.homogeneousComponent k (oldVal v)) ∧
      (∀ (u : Fin (r * r * r)) (i : Fin (d - r)) (b : Fin m),
        valAt (thm56ChainSlot r m d k u i b) =
          if i.val < k then
            MvPolynomial.homogeneousComponent (k - 1 - i.val) (oldVal u.val) *
              (detBlockB M r m hrm * (detBlockD M r m hrm) ^ i.val) (rowOfVert hr u) b
          else 0)) →
    ∀ v : Nat, v ≤ r * r * r → (k + 1 < d ∨ v = r * r * r) →
      valAt (thm56MvSlot r m d (k + 1) v) = MvPolynomial.homogeneousComponent (k + 1) (oldVal v) := by
  intro oldVal A valAt hk0_val hk1_val v hv hkd_or
  let w := thm56MvSlot r m d (k + 1) v
  have hwb :
      (k + 1 < d → 1 + k * thm56Stride r m d ≤ w ∧ w < 1 + (k + 1) * thm56Stride r m d) ∧
      (k + 1 = d → w = 1 + (d - 1) * thm56Stride r m d) := by
    refine ⟨fun hlt => ?_, fun heq => ?_⟩
    · have hb := thm56MvSlot_bounds (r := r) (m := m) (d := d) (u := v)
        (by omega : 1 ≤ k + 1) hlt (by omega)
      simpa [w, Nat.add_sub_cancel] using ⟨hb.1, hb.2.2⟩
    · have hv_eq : v = r * r * r := by omega
      have hd0 : d ≠ 0 := by omega
      simp [w, thm56MvSlot, heq, hd0]
  have hlay := thm56_valAt_layer_eq M r m d hrm hr hd2 (by omega : k < d) (w := w) hwb
  change valAt w = _ at hlay
  rw [hlay]
  dsimp only [thm56LayerEdges]
  simp only [List.map_append, List.sum_append]
  have hb0 :
      ((if hk1lt : k + 1 < d then
          if ht : 0 < d - r then
            ((List.finRange (r * r * r)).filter fun u =>
              if k = 0 then u.val == 0 else true).flatMap fun u =>
              (List.finRange m).map fun a =>
                { u := thm56MvSlot r m d k u.val,
                  v := thm56ChainSlot r m d (k + 1) u ⟨0, ht⟩ a,
                  weights := detBlockBLin M r m hrm (rowOfVert hr u) a :
                  LinearABPEdge F n }
          else []
        else []).map fun e =>
          if e.v = w then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum = 0 := by
    by_cases hk1lt : k + 1 < d
    · by_cases ht : 0 < d - r
      · simp only [hk1lt, ht, ↓reduceDIte]
        refine thm56_list_sum_eq_zero _ _ fun e he => ?_
        rcases List.mem_flatMap.mp he with ⟨u, _, he1⟩
        rcases List.mem_map.mp he1 with ⟨a, _, rfl⟩
        dsimp only
        rw [ite_eq_right_iff]
        intro heq
        exact absurd heq.symm
          (thm56MvSlot_ne_chainSlot (by omega) hk1lt (by omega) (by omega) hk1lt _ _ _)
      · simp only [hk1lt, ht, ↓reduceDIte, List.map_nil, List.sum_nil]
    · simp only [hk1lt, ↓reduceDIte, List.map_nil, List.sum_nil]
  have hd0 :
      ((if hk0 : 1 ≤ k then
          if hk1lt : k + 1 < d then
            (List.finRange (r * r * r)).flatMap fun u =>
              (List.finRange (d - r)).flatMap fun i =>
                if hi : i.val + 1 < d - r then
                  (List.finRange m).flatMap fun a =>
                    (List.finRange m).map fun b =>
                      { u := thm56ChainSlot r m d k u i a,
                        v := thm56ChainSlot r m d (k + 1) u ⟨i.val + 1, hi⟩ b,
                        weights := detBlockDLin M r m hrm a b :
                        LinearABPEdge F n }
                else []
          else []
        else []).map fun e =>
          if e.v = w then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum = 0 := by
    by_cases hk0 : 1 ≤ k
    · by_cases hk1lt : k + 1 < d
      · simp only [hk0, hk1lt, ↓reduceDIte]
        refine thm56_list_sum_eq_zero _ _ fun e he => ?_
        rcases List.mem_flatMap.mp he with ⟨u, _, he1⟩
        rcases List.mem_flatMap.mp he1 with ⟨i, _, he2⟩
        by_cases hi : i.val + 1 < d - r
        · simp only [hi, ↓reduceDIte, List.mem_flatMap, List.mem_map] at he2
          rcases he2 with ⟨a, _, b, _, rfl⟩
          dsimp only
          rw [ite_eq_right_iff]
          intro heq
          exact absurd heq.symm
            (thm56MvSlot_ne_chainSlot (by omega) hk1lt (by omega) (by omega) hk1lt _ _ _)
        · simp only [hi, ↓reduceDIte, List.not_mem_nil] at he2
      · simp only [hk0, hk1lt, ↓reduceDIte, List.map_nil, List.sum_nil]
    · simp only [hk0, ↓reduceDIte, List.map_nil, List.sum_nil]
  rw [hb0, add_zero, hd0, add_zero]
  have hold := thm56_oldVal_zero_and_minDeg M r m hrm hr d
  by_cases hv0 : v = 0
  · subst hv0
    have hr3_pos : 0 < r * r * r := Nat.mul_pos (Nat.mul_pos hr hr) hr
    have hk1lt : k + 1 < d := by rcases hkd_or with hlt | h0; exact hlt; omega
    have ha0 :
        ((((rawMvDetEdges hr).filter fun e =>
            (if k = 0 then e.u.val == 0 else true) &&
            (if k + 1 = d then e.v == r * r * r else true)).map fun e =>
              { u := thm56MvSlot r m d k e.u.val,
                v := thm56MvSlot r m d (k + 1) e.v,
                weights := fun j =>
                  (if e.negSgn then (-1 : F) else 1) * detBlockALin M r m hrm e.row e.col j :
                LinearABPEdge F n }).map fun e =>
            if e.v = w then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum = 0 := by
      refine thm56_list_sum_eq_zero _ _ fun e he => ?_
      rcases List.mem_map.mp he with ⟨emv, hemv, rfl⟩
      have hp := rawMvDetEdges_props hr emv (List.mem_filter.mp hemv).1
      dsimp only
      rw [ite_eq_right_iff]
      intro heq
      have hinj := (thm56MvSlot_inj_same (r := r) (m := m) (d := d) (by omega) hk1lt).mp heq
      omega
    have hc0 :
        ((if _hk0 : 1 ≤ k then
            ((rawMvDetEdges hr).filter fun e =>
              if k + 1 = d then e.v == r * r * r else true).flatMap fun e =>
              (List.finRange (d - r)).flatMap fun i =>
                (List.finRange m).map fun b =>
                  { u := thm56ChainSlot r m d k e.u i b,
                    v := thm56MvSlot r m d (k + 1) e.v,
                    weights := fun j =>
                      (if e.negSgn then (-1 : F) else 1) * -(detBlockCLin M r m hrm b e.col j) :
                    LinearABPEdge F n }
          else []).map fun e =>
            if e.v = w then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum = 0 := by
      by_cases hk0 : 1 ≤ k
      · simp only [hk0, ↓reduceDIte]
        refine thm56_list_sum_eq_zero _ _ fun e he => ?_
        rcases List.mem_flatMap.mp he with ⟨emv, hemv, he1⟩
        rcases List.mem_flatMap.mp he1 with ⟨i, _, he2⟩
        rcases List.mem_map.mp he2 with ⟨b, _, rfl⟩
        have hp := rawMvDetEdges_props hr emv (List.mem_filter.mp hemv).1
        dsimp only
        rw [ite_eq_right_iff]
        intro heq
        have hinj := (thm56MvSlot_inj_same (r := r) (m := m) (d := d) (by omega) hk1lt).mp heq
        omega
      · simp only [hk0, ↓reduceDIte, List.map_nil, List.sum_nil]
    have hold0 : oldVal 0 = 1 := hold.1
    rw [ha0, hc0, zero_add, hold0]
    symm
    exact homogeneousComponent_eq_zero_of_isHomogeneous_ne
      (MvPolynomial.isHomogeneous_one (Fin n) F) (by omega)
  · have hv_pos : 0 < v := Nat.pos_of_ne_zero hv0
    have ha_eq :
        ((((rawMvDetEdges hr).filter fun e =>
            (if k = 0 then e.u.val == 0 else true) &&
            (if k + 1 = d then e.v == r * r * r else true)).map fun e =>
              { u := thm56MvSlot r m d k e.u.val,
                v := thm56MvSlot r m d (k + 1) e.v,
                weights := fun j =>
                  (if e.negSgn then (-1 : F) else 1) * detBlockALin M r m hrm e.row e.col j :
                LinearABPEdge F n }).map fun e =>
            if e.v = w then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum =
          ((rawMvDetEdges hr).map fun emv =>
            if emv.v = v then
              MvPolynomial.homogeneousComponent k (oldVal emv.u.val) *
                sgnTerm emv.negSgn (detBlockA M r m hrm emv.row emv.col)
            else 0).sum := by
      rw [List.map_map, list_sum_filter_map_ite]
      congr 1
      refine List.map_congr_left fun emv hemv => ?_
      dsimp only [Function.comp_def]
      have hp := rawMvDetEdges_props hr emv hemv
      have hvw_iff :
          ((if k + 1 = d then emv.v == r * r * r else true) = true ∧
            thm56MvSlot r m d (k + 1) emv.v = w) ↔ emv.v = v := by
        by_cases hk1lt : k + 1 < d
        · have hne : k + 1 ≠ d := by omega
          simp only [hne, ↓reduceIte, true_and, w]
          exact thm56MvSlot_inj_same (r := r) (m := m) (d := d) (by omega) hk1lt
        · have hkeq : k + 1 = d := by omega
          have hveq : v = r * r * r := by rcases hkd_or with hlt | he; omega; exact he
          simp only [hkeq, ↓reduceIte, beq_iff_eq]
          constructor
          · intro h; omega
          · intro h
            have h1 : emv.v = r * r * r := h.trans hveq
            refine ⟨h1, ?_⟩
            simp [w, h1, hveq, hkeq]
      by_cases hemv_v : emv.v = v
      · have hflt2 : (if k + 1 = d then emv.v == r * r * r else true) = true :=
          (hvw_iff.mpr hemv_v).1
        have hvw : thm56MvSlot r m d (k + 1) emv.v = w := (hvw_iff.mpr hemv_v).2
        have hemv_eq : (emv.v = v) ↔ True := iff_true_intro hemv_v
        have hvw_eq : (thm56MvSlot r m d (k + 1) emv.v = w) ↔ True := iff_true_intro hvw
        simp only [hemv_eq, hvw_eq, ↓reduceIte]
        rw [eval_aEdge_eq]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [↓reduceIte]
          by_cases hu0 : emv.u.val = 0
          · have hu0b : (emv.u.val == 0) = true := beq_iff_eq.mpr hu0
            have hcond : (((emv.u.val == 0) &&
                (if 0 + 1 = d then emv.v == r * r * r else true)) = true) ↔ True := by
              simpa [hu0b] using hflt2
            simp only [hcond, ↓reduceIte]
            rw [hu0]
            have hmvs : thm56MvSlot r m d 0 0 = 0 := rfl
            have hold0 : oldVal 0 = 1 := hold.1
            rw [hmvs, hk0_val rfl, hold0, homogeneousComponent_self_of_isHomogeneous
              (MvPolynomial.isHomogeneous_one (Fin n) F)]
          · have hu0b : (emv.u.val == 0) = false := beq_false_of_ne hu0
            have hcond : (((emv.u.val == 0) &&
                (if 0 + 1 = d then emv.v == r * r * r else true)) = true) ↔ False := by
              simp [hu0b]
            simp only [hcond, ↓reduceIte]
            have hm0 : MvPolynomial.homogeneousComponent 0 (oldVal emv.u.val) = 0 :=
              homogeneousComponent_eq_zero_of_hasMinDeg
                (hold.2 emv.u.val (by omega) (le_of_lt emv.u.isLt)) (by omega)
            rw [hm0, zero_mul]
        · have hkn : (if k = 0 then emv.u.val == 0 else true) = true := by simp [hk0]
          have hcond : (((if k = 0 then emv.u.val == 0 else true) &&
              (if k + 1 = d then emv.v == r * r * r else true)) = true) ↔ True := by
            simpa [hkn] using hflt2
          simp only [hcond, ↓reduceIte]
          rw [(hk1_val (by omega)).1 emv.u.val (le_of_lt emv.u.isLt)]
      · have hemv_false : (emv.v = v) ↔ False := iff_false_intro hemv_v
        simp only [hemv_false, ↓reduceIte]
        by_cases h1 : (if k + 1 = d then emv.v == r * r * r else true) = true
        · have hne : thm56MvSlot r m d (k + 1) emv.v ≠ w := fun h2 => hemv_v (hvw_iff.mp ⟨h1, h2⟩)
          have hne_false : (thm56MvSlot r m d (k + 1) emv.v = w) ↔ False := iff_false_intro hne
          simp only [h1, Bool.and_true, hne_false, ↓reduceIte]
          split_ifs <;> rfl
        · have h1f : (if k + 1 = d then emv.v == r * r * r else true) = false :=
            Bool.eq_false_iff.mpr h1
          simp [h1f]
    have hc_eq :
        ((if _hk0 : 1 ≤ k then
            ((rawMvDetEdges hr).filter fun e =>
              if k + 1 = d then e.v == r * r * r else true).flatMap fun e =>
              (List.finRange (d - r)).flatMap fun i =>
                (List.finRange m).map fun b =>
                  { u := thm56ChainSlot r m d k e.u i b,
                    v := thm56MvSlot r m d (k + 1) e.v,
                    weights := fun j =>
                      (if e.negSgn then (-1 : F) else 1) * -(detBlockCLin M r m hrm b e.col j) :
                    LinearABPEdge F n }
          else []).map fun e =>
            if e.v = w then valAt e.u * e.eval MvPolynomial.C MvPolynomial.X else 0).sum =
          ((rawMvDetEdges hr).map fun emv =>
            if emv.v = v then
              ∑ q ∈ Finset.range (d - r),
                (if q < k then
                  MvPolynomial.homogeneousComponent (k - 1 - q) (oldVal emv.u.val) *
                    sgnTerm emv.negSgn (-((detBlockB M r m hrm * (detBlockD M r m hrm) ^ q *
                      detBlockC M r m hrm) emv.row emv.col))
                else 0)
            else 0).sum := by
      by_cases hk0 : 1 ≤ k
      · simp only [hk0, ↓reduceDIte, list_sum_map_flatMap, list_sum_filter_map_ite]
        congr 1
        refine List.map_congr_left fun emv hemv => ?_
        have hp := rawMvDetEdges_props hr emv hemv
        have hrow_eq : rowOfVert hr emv.u = emv.row := Fin.ext hp.2.2
        have hvw_iff :
            ((if k + 1 = d then emv.v == r * r * r else true) = true ∧
              thm56MvSlot r m d (k + 1) emv.v = w) ↔ emv.v = v := by
          by_cases hk1lt : k + 1 < d
          · have hne : k + 1 ≠ d := by omega
            simp only [hne, ↓reduceIte, true_and, w]
            exact thm56MvSlot_inj_same (r := r) (m := m) (d := d) (by omega) hk1lt
          · have hkeq : k + 1 = d := by omega
            have hveq : v = r * r * r := by rcases hkd_or with hlt | he; omega; exact he
            simp only [hkeq, ↓reduceIte, beq_iff_eq]
            constructor
            · intro h; omega
            · intro h
              have h1 : emv.v = r * r * r := h.trans hveq
              refine ⟨h1, ?_⟩
              simp [w, h1, hveq, hkeq]
        by_cases hemv_v : emv.v = v
        · have hflt2 : (if k + 1 = d then emv.v == r * r * r else true) = true :=
            (hvw_iff.mpr hemv_v).1
          have hvw : thm56MvSlot r m d (k + 1) emv.v = w := (hvw_iff.mpr hemv_v).2
          have hemv_eq : (emv.v = v) ↔ True := iff_true_intro hemv_v
          have hflt_eq : ((if k + 1 = d then emv.v == r * r * r else true) = true) ↔ True :=
            iff_true_intro hflt2
          have hvw_eq : (thm56MvSlot r m d (k + 1) emv.v = w) ↔ True := iff_true_intro hvw
          simp only [hemv_eq, hflt_eq, List.map_map, Function.comp_def, hvw_eq, ↓reduceIte]
          rw [← Fin.sum_univ_def]
          symm
          rw [← Fin.sum_univ_eq_sum_range]
          symm
          refine Finset.sum_congr rfl fun iFin _ => ?_
          rw [← Fin.sum_univ_def]
          have hchain := (hk1_val hk0).2 emv.u iFin
          by_cases hqk : iFin.val < k
          · simp only [hqk, ↓reduceIte]
            have hterm_b : ∀ b : Fin m,
                valAt (thm56ChainSlot r m d k emv.u iFin b) *
                  ({ u := thm56ChainSlot r m d k emv.u iFin b,
                     v := thm56MvSlot r m d (k + 1) emv.v,
                     weights := fun j =>
                       (if emv.negSgn then (-1 : F) else 1) *
                         -(detBlockCLin M r m hrm b emv.col j) :
                    LinearABPEdge F n }).eval MvPolynomial.C MvPolynomial.X =
                MvPolynomial.homogeneousComponent (k - 1 - iFin.val) (oldVal emv.u.val) *
                  sgnTerm emv.negSgn
                    (-((detBlockB M r m hrm * (detBlockD M r m hrm) ^ iFin.val) emv.row b *
                      detBlockC M r m hrm b emv.col)) := by
              intro b
              rw [hchain b, eval_cEdge_eq]
              simp only [hqk, ↓reduceIte, hrow_eq]
              cases emv.negSgn <;> simp [sgnTerm, mul_assoc]
            refine (Finset.sum_congr rfl fun b _ => hterm_b b).trans ?_
            rw [← Finset.mul_sum, sgnTerm_sum_fin, Finset.sum_neg_distrib]
            congr 2
          · simp only [hqk, ↓reduceIte]
            refine Finset.sum_eq_zero fun b _ => ?_
            rw [hchain b]
            simp [hqk]
        · have hemv_false : (emv.v = v) ↔ False := iff_false_intro hemv_v
          simp only [hemv_false, ↓reduceIte]
          by_cases h1 : (if k + 1 = d then emv.v == r * r * r else true) = true
          · have hne : thm56MvSlot r m d (k + 1) emv.v ≠ w := fun h2 => hemv_v (hvw_iff.mp ⟨h1, h2⟩)
            have h1t : ((if k + 1 = d then emv.v == r * r * r else true) = true) ↔ True :=
              iff_true_intro h1
            have hne_false : (thm56MvSlot r m d (k + 1) emv.v = w) ↔ False := iff_false_intro hne
            simp only [h1t, ↓reduceIte]
            refine thm56_list_sum_eq_zero _ _ fun i _ => ?_
            rw [List.map_map]
            refine thm56_list_sum_eq_zero _ _ fun b _ => ?_
            dsimp only [Function.comp_def]
            simp only [hne_false, ↓reduceIte]
          · have h1f : (if k + 1 = d then emv.v == r * r * r else true) = false :=
              Bool.eq_false_iff.mpr h1
            simp [h1f]
      · simp only [hk0, ↓reduceDIte, List.map_nil, List.sum_nil]
        symm
        refine thm56_list_sum_eq_zero _ _ fun emv _ => ?_
        split_ifs
        · refine Finset.sum_eq_zero fun q _ => ?_
          have hqn : ¬ q < k := by omega
          simp [hqn]
        · rfl
    rw [ha_eq, hc_eq, thm56_list_sum_add, thm56_oldVal_step M r m d hrm hr hv_pos hv k]
    congr 1
    refine List.map_congr_left fun emv _ => ?_
    by_cases hemv_v : emv.v = v
    · simp only [hemv_v, ↓reduceIte]
      exact (homogeneousComponent_mul_sgnTerm_detBlockW M r m (d - r) k hrm
        emv.negSgn emv.row emv.col (oldVal emv.u.val)).symm
    · simp [hemv_v]

/-- **Theorem 5.6 (`ckv24_thm5_6_r_regular_dc_to_habp`, ITCS 2024 / ECCC 2023/115):**
Every degree-`d` (`1 ≤ d`) homogeneous polynomial admitting an `r`-regular size-`s` (`1 ≤ r ≤ s`)
determinantal representation over `[CommRing F]` is computed by a layered homogeneous `LinearABP`
of depth `d` with at most **`6 * r ^ 3 * d ^ 2 * s + 2`** vertices and at most
`6 * r ^ 4 * d ^ 2 * s ^ 2` linear-form edges. -/
theorem ckv24_thm5_6_r_regular_dc_to_habp {F : Type} [CommRing F] {n s r d : Nat}
    (hr : 1 ≤ r) (hrs : r ≤ s) (hd : 1 ≤ d) (M : DetMatrix F n s) (hreg : M.IsRRegular r)
    {f : MvPolynomial (Fin n) F} (hf : M.detPoly = f) (hhom : f.IsHomogeneous d) :
    ∃ P : LinearABP F n,
      P.IsHomog d ∧
      P.numVerts ≤ 6 * r ^ 3 * d ^ 2 * s + 2 ∧
      P.edges.length ≤ 6 * r ^ 4 * d ^ 2 * s ^ 2 ∧
      P.toMvPoly = f := by
  let m := s - r
  have hrm : r + m = s := Nat.add_sub_cancel' hrs
  let P := thm56ABP M r m d hrm hr
  have hhomP := thm56ABP_isHomog M r m d hrm hr hd
  have hsz := thm56ABP_size_bounds M r m d hrm hr hd
  refine ⟨P, hhomP, hsz.1, hsz.2, ?_⟩
  by_cases hd1 : d ≤ 1
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    have hobs := (ckv24_obs4_5_sharp_trunc M r m 1 hrm hr hreg hf hhom).2
    by_cases hr1 : r = 1
    · subst hr1
      have hp_eq : P.toMvPoly = detBlockA M 1 m hrm 0 0 := by
        simp [P, thm56ABP, LinearABP.toMvPoly, LinearABP.evalRing, evalLinearABPVerts,
          stepLinearABPVal, LinearABPEdge.eval_mvPoly, detBlockA, detBlockALin]
      have hw0 : detBlockW M 1 m hrm (1 - 1) = detBlockA M 1 m hrm := by
        simp [detBlockW]
      have hdet1 : (detBlockW M 1 m hrm (1 - 1)).det = detBlockA M 1 m hrm 0 0 := by
        rw [hw0, Matrix.det_fin_one]
      have hA_eq : detBlockA M 1 m hrm 0 0 = f := by
        rw [← hobs, hdet1]
        exact (homogeneousComponent_self_of_isHomogeneous
          ((detBlocks_isHomogeneous_one M 1 m hrm).1 0 0)).symm
      exact hp_eq.trans hA_eq
    · have hp_zero : P.toMvPoly = 0 := by
        simp [P, thm56ABP, hr1, LinearABP.toMvPoly, LinearABP.evalRing, evalLinearABPVerts,
          stepLinearABPVal]
      have hminW : HasMinDeg r (detBlockW M r m hrm (1 - r)).det := by
        rw [Matrix.det_apply]
        refine hasMinDeg_sum Finset.univ _ fun σ _ => hasMinDeg_zsmul _ ?_
        have hsum_one : ∑ _i : Fin r, (1 : Nat) = r := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
        exact hasMinDeg_mono (le_of_eq hsum_one.symm)
          (hasMinDeg_prod Finset.univ (fun _ => 1)
            (fun i => detBlockW M r m hrm (1 - r) (σ i) i)
            fun i _ => hasMinDeg_one_detBlockW M r m hrm (1 - r) (σ i) i)
      have hf0 : f = 0 := by
        rw [← hobs]
        exact homogeneousComponent_eq_zero_of_hasMinDeg hminW (by omega)
      exact hp_zero.trans hf0.symm
  · have hd2 : 2 ≤ d := by omega
    let oldVal := fun u =>
      (evalABPVerts 0 (mvDetEdges F r) MvPolynomial.C (detBlockWVec M r m (d - r) hrm hr)
        (r * r * r + 1)).getD u 0
    let valAt := fun u =>
      (evalLinearABPVerts P.src P.edges MvPolynomial.C MvPolynomial.X P.numVerts).getD u 0
    have hwf_parsed : (P.src < P.numVerts ∧ P.snk < P.numVerts) ∧
        ∀ e ∈ P.edges, e.u < e.v ∧ e.v < P.numVerts := by
      simpa [LinearABP.WellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using
        hhomP.1
    have hinv : ∀ k : Nat, k ≤ d →
        (k = 0 → valAt 0 = 1) ∧
        (1 ≤ k → k < d →
          (∀ v, v ≤ r * r * r → valAt (thm56MvSlot r m d k v) =
            MvPolynomial.homogeneousComponent k (oldVal v)) ∧
          (∀ (u : Fin (r * r * r)) (i : Fin (d - r)) (b : Fin m),
            valAt (thm56ChainSlot r m d k u i b) =
              if i.val < k then
                MvPolynomial.homogeneousComponent (k - 1 - i.val) (oldVal u.val) *
                  (detBlockB M r m hrm * (detBlockD M r m hrm) ^ i.val) (rowOfVert hr u) b
              else 0)) ∧
        (k = d → valAt (1 + (d - 1) * thm56Stride r m d) =
          MvPolynomial.homogeneousComponent d (oldVal (r * r * r))) := by
      intro k
      induction k with
      | zero =>
          intro _
          refine ⟨fun _ => ?_, fun h => by omega, fun h => by omega⟩
          have hsrc : P.src = 0 := by simp [P, thm56ABP, hd1]
          have h0lt : 0 < P.numVerts := hsrc ▸ hwf_parsed.1.1
          dsimp only [valAt]
          rw [evalLinearABPVerts_getD_step_of_wf P.src P.edges
            (fun e he => (hwf_parsed.2 e he).1) MvPolynomial.C MvPolynomial.X h0lt]
          have hnil : (P.edges.filter fun e => e.v == 0) = [] := by
            rw [List.filter_eq_nil_iff]
            intro e he hbeq
            simp only [beq_iff_eq] at hbeq
            have hlt := (hwf_parsed.2 e he).1
            rw [hbeq] at hlt
            omega
          simp [hsrc, hnil]
      | succ k ih =>
          intro hk1d
          have ih' := ih (Nat.le_of_succ_le hk1d)
          refine ⟨fun h => absurd h (Nat.succ_ne_zero k), fun _ hk1lt => ?_, fun hkeq => ?_⟩
          · refine ⟨fun v hv => ?_, fun u i b => ?_⟩
            · exact thm56_eval_mvSlot M r m d hrm hr hd2 k hk1d ih'.1
                (fun hk0 => ih'.2.1 hk0 (by omega)) v hv (Or.inl hk1lt)
            · exact thm56_eval_chainSlot M r m d hrm hr hd2 k hk1lt ih'.1
                (fun hk0 => ih'.2.1 hk0 (by omega)) u i b
          · have hmv := thm56_eval_mvSlot M r m d hrm hr hd2 k hk1d ih'.1
              (fun hk0 => ih'.2.1 hk0 (by omega)) (r * r * r) (le_refl _) (Or.inr rfl)
            have hslot : thm56MvSlot r m d (k + 1) (r * r * r) =
                1 + (d - 1) * thm56Stride r m d := by
              have hd0 : d ≠ 0 := by omega
              simp [thm56MvSlot, hkeq, hd0]
            rw [hslot, hkeq] at hmv
            exact hmv
    have hsnk_eq : P.snk = 1 + (d - 1) * thm56Stride r m d := by simp [P, thm56ABP, hd1]
    have hp_val : P.toMvPoly = valAt (1 + (d - 1) * thm56Stride r m d) := by
      simp only [LinearABP.toMvPoly, LinearABP.evalRing, hsnk_eq]
      rfl
    have hfin := (hinv d (le_refl d)).2.2 rfl
    have hold_eq : oldVal (r * r * r) =
        (mvDetABP F r).evalRing MvPolynomial.C (detBlockWVec M r m (d - r) hrm hr) := by
      have hr0 : r ≠ 0 := by omega
      simp [ABP.evalRing, mvDetABP, hr0, oldVal]
    have hobs := (ckv24_obs4_5_sharp_trunc M r m d hrm hr hreg hf hhom).2
    rw [hp_val, hfin, hold_eq, eval_mvDet_W_eq_det M r m (d - r) hrm hr, hobs]

/-! ## Section 4: `Theorem 4.1` (`≤ 6 d^5 s + 2`) & `InVBP` Inclusion -/

/-- Determinantal complexity class (`InDetComp F P`): polynomial-variable families computed by
polynomial-size `DetMatrix` representations of polynomial homogeneous degree (`1 ≤ s, 1 ≤ d`). -/
def InDetComp (F : Type) [CommRing F] (P : PolyFamily F) : Prop :=
  IsPolyBounded P.numVars ∧
  ∃ (s d : Nat → Nat) (cs ks cd kd : Nat),
    (∀ n : Nat, 1 ≤ s n ∧ 1 ≤ d n) ∧
    (∀ n : Nat, s n ≤ cs * (n + 2) ^ ks) ∧
    (∀ n : Nat, d n ≤ cd * (n + 2) ^ kd) ∧
    (∀ n : Nat, (P.evalHom MvPolynomial.C n MvPolynomial.X).IsHomogeneous (d n) ∧
      DetCompLe F (P.evalHom MvPolynomial.C n MvPolynomial.X) (s n))

/-- **Theorem 4.1 (`ckv24_thm4_1_dc_to_habp`, ITCS 2024 / ECCC 2023/115):**
Over every `[Field F]`, every degree-`d` (`1 ≤ d`) homogeneous polynomial `f` with `dc_F(f) ≤ s`
(`1 ≤ s`) is computed by a layered homogeneous `LinearABP` of depth `d` with at most
**`6 * d ^ 5 * s + 2`** vertices and `≤ 6 * d ^ 6 * s ^ 2` linear-form edges. -/
theorem ckv24_thm4_1_dc_to_habp {F : Type} [Field F] {n s d : Nat}
    (hs : 1 ≤ s) (hd : 1 ≤ d) {f : MvPolynomial (Fin n) F} (hhom : f.IsHomogeneous d)
    (hdc : DetCompLe F f s) :
    ∃ P : LinearABP F n,
      P.IsHomog d ∧
      P.numVerts ≤ 6 * d ^ 5 * s + 2 ∧
      P.edges.length ≤ 6 * d ^ 6 * s ^ 2 ∧
      P.toMvPoly = f := by
  let _ := hs
  by_cases hf0 : f = 0
  · subst hf0
    let Z : LinearABP F n :=
      { numVerts := 2, src := 0, snk := 1, edges := [], layer := fun v => if v = 0 then 0 else d }
    have hwf : Z.WellFormed = true := by simp [Z, LinearABP.WellFormed]
    have hhomZ : Z.IsHomog d := by
      refine ⟨hwf, by simp [Z], by simp [Z], fun v hv => ?_, fun e he => by simp [Z] at he⟩
      simp only [Z] at hv ⊢
      rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
      · simp; omega
      · simp; omega
    have hv : Z.numVerts ≤ 6 * d ^ 5 * s + 2 := by simp [Z]
    have he : Z.edges.length ≤ 6 * d ^ 6 * s ^ 2 := by simp [Z]
    have hp : Z.toMvPoly = 0 := by
      simp [Z, LinearABP.toMvPoly, LinearABP.evalRing, evalLinearABPVerts, stepLinearABPVal]
    exact ⟨Z, hhomZ, hv, he, hp⟩
  · obtain ⟨M, hdetM⟩ := hdc
    have hev0 : MvPolynomial.eval 0 M.detPoly = 0 := by
      rw [hdetM]; exact eval_zero_of_isHomogeneous hhom hd
    obtain ⟨hr1, hrs, P_c, Q_c, _, hreg, hdetPQ⟩ := rRegularDetNormalForm M hev0
    let r := s - M.constPart.rank
    have hr_le_d : r ≤ d :=
      ckv24_lem4_6_3_r_le_deg hrs (M.mulConst P_c Q_c) hreg (hdetPQ.trans hdetM) hhom hf0
    obtain ⟨P, hhomP, hv, he, hp⟩ :=
      ckv24_thm5_6_r_regular_dc_to_habp hr1 hrs hd (M.mulConst P_c Q_c) hreg
        (hdetPQ.trans hdetM) hhom
    have hr3_le : r ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hr_le_d 3
    have hr4_le : r ^ 4 ≤ d ^ 4 := Nat.pow_le_pow_left hr_le_d 4
    have hv' : P.numVerts ≤ 6 * d ^ 5 * s + 2 := by
      calc P.numVerts ≤ 6 * r ^ 3 * d ^ 2 * s + 2 := hv
        _ ≤ 6 * d ^ 3 * d ^ 2 * s + 2 :=
            Nat.add_le_add_right
              (Nat.mul_le_mul_right s (Nat.mul_le_mul_right (d ^ 2) (Nat.mul_le_mul_left 6 hr3_le)))
              2
        _ = 6 * d ^ 5 * s + 2 := by ring
    have he' : P.edges.length ≤ 6 * d ^ 6 * s ^ 2 := by
      calc P.edges.length ≤ 6 * r ^ 4 * d ^ 2 * s ^ 2 := he
        _ ≤ 6 * d ^ 4 * d ^ 2 * s ^ 2 :=
            Nat.mul_le_mul_right (s ^ 2)
              (Nat.mul_le_mul_right (d ^ 2) (Nat.mul_le_mul_left 6 hr4_le))
        _ = 6 * d ^ 6 * s ^ 2 := by ring
    exact ⟨P, hhomP, hv', he', hp⟩

/-- **Complexity-Class Corollary (`ckv24_polyDetComp_subset_inVBP`):**
Over every `[Field F]`, every polynomial family in `InDetComp F` belongs to Valiant's class
`InVBP F` via `Theorem 4.1` and `LinearABP.toABP`. -/
theorem ckv24_polyDetComp_subset_inVBP {F : Type} [Field F] (P : PolyFamily F)
    (hdet : InDetComp F P) :
    InVBP F P := by
  obtain ⟨⟨cv, kv, hnumV⟩, s, d, cs, ks, cd, kd, hge1, hs, hd, hrep⟩ := hdet
  have hcomp : ∀ n : Nat, ∃ L : LinearABP F (P.numVars n),
      L.WellFormed = true ∧
      L.numVerts ≤ 6 * (d n) ^ 5 * (s n) + 2 ∧
      L.edges.length ≤ 6 * (d n) ^ 6 * (s n) ^ 2 ∧
      L.toMvPoly = P.evalHom MvPolynomial.C n MvPolynomial.X := by
    intro n
    obtain ⟨L, hhomL, hv, he, hp⟩ :=
      ckv24_thm4_1_dc_to_habp (hge1 n).1 (hge1 n).2 (hrep n).1 (hrep n).2
    exact ⟨L, hhomL.1, hv, he, hp⟩
  choose L hLwf hLv hLe hLp using hcomp
  let C := 6 * cd ^ 5 * cs + 6 * cv * cd ^ 6 * cs ^ 2 + 3
  let K := kv + 6 * kd + 2 * ks
  refine ⟨⟨cv, kv, hnumV⟩, fun n => (L n).toABP, C, K,
    fun n => (L n).toABP_wellFormed (hLwf n), fun n => ?_, fun {S} _ ι n x => ?_⟩
  · rw [(L n).toABP_size]
    have h12 : 1 ≤ n + 2 := by omega
    have hp1 : 1 ≤ (n + 2) ^ K := Nat.one_le_pow _ _ h12
    have hpow_le : ∀ {a b : Nat}, a ≤ b → (n + 2) ^ a ≤ (n + 2) ^ b := fun hab =>
      Nat.pow_le_pow_right h12 hab
    have hvn : (L n).numVerts ≤ (6 * cd ^ 5 * cs + 2) * (n + 2) ^ K := by
      have hd5 : (d n) ^ 5 ≤ (cd * (n + 2) ^ kd) ^ 5 := Nat.pow_le_pow_left (hd n) 5
      calc (L n).numVerts
          ≤ 6 * (d n) ^ 5 * (s n) + 2 := hLv n
        _ ≤ 6 * (cd * (n + 2) ^ kd) ^ 5 * (cs * (n + 2) ^ ks) + 2 :=
            Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hd5) (hs n)) 2
        _ = 6 * cd ^ 5 * cs * (n + 2) ^ (5 * kd + ks) + 2 := by ring
        _ ≤ 6 * cd ^ 5 * cs * (n + 2) ^ K + 2 * (n + 2) ^ K :=
            Nat.add_le_add
              (Nat.mul_le_mul_left _ (hpow_le (by dsimp only [K]; omega)))
              (Nat.mul_le_mul_left 2 hp1)
        _ = (6 * cd ^ 5 * cs + 2) * (n + 2) ^ K := by ring
    have hen : P.numVars n * (L n).edges.length ≤ (6 * cv * cd ^ 6 * cs ^ 2) * (n + 2) ^ K := by
      have hd6 : (d n) ^ 6 ≤ (cd * (n + 2) ^ kd) ^ 6 := Nat.pow_le_pow_left (hd n) 6
      have hs2 : (s n) ^ 2 ≤ (cs * (n + 2) ^ ks) ^ 2 := Nat.pow_le_pow_left (hs n) 2
      calc P.numVars n * (L n).edges.length
          ≤ (cv * (n + 2) ^ kv) * (6 * (d n) ^ 6 * (s n) ^ 2) :=
            Nat.mul_le_mul (hnumV n) (hLe n)
        _ ≤ (cv * (n + 2) ^ kv) * (6 * (cd * (n + 2) ^ kd) ^ 6 * (cs * (n + 2) ^ ks) ^ 2) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hd6) hs2)
        _ = (6 * cv * cd ^ 6 * cs ^ 2) * (n + 2) ^ K := by
            dsimp only [K]; ring
    calc (L n).numVerts + P.numVars n * (L n).edges.length + 1
        ≤ (6 * cd ^ 5 * cs + 2) * (n + 2) ^ K + (6 * cv * cd ^ 6 * cs ^ 2) * (n + 2) ^ K +
            1 * (n + 2) ^ K :=
          Nat.add_le_add (Nat.add_le_add hvn hen) (by simpa using hp1)
      _ = C * (n + 2) ^ K := by dsimp only [C]; ring
  · rw [(L n).toABP_evalRing, (L n).evalRing_eq_eval₂_toMvPoly, hLp n]
    have hm := P.map_evalHom MvPolynomial.C (MvPolynomial.eval₂Hom ι x) n MvPolynomial.X
    have hc : (MvPolynomial.eval₂Hom ι x).comp MvPolynomial.C = ι := by
      ext r; simp only [RingHom.coe_comp, Function.comp_def, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_C]
    have hx : (fun v => (MvPolynomial.eval₂Hom ι x) (MvPolynomial.X v)) = x := by
      funext v; simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    rw [hm, hc, hx]

/-! ## Section 5: Complexity-Barrier Bridges & Isolated Peano Incompleteness Capstone -/

/-- **Peano-Free Complexity Barriers & `CKV24` Determinantal-to-ABP Synthesis
(`ckv24_classical_and_bounded_arith_barriers`):**
Carries **zero** `Consistent Peano` hypothesis while uniting:
1. **`CKV24` `Theorem 4.1` (`dc_F(f) ≤ s ↦` depth-`d` homogeneous ABP of `≤ 6 d^5 s + 2` verts);**
2. **Baker–Gill–Solovay Uniform Relativization Obstruction** (`AlgebrizationBarrier`);
3. **Aaronson–Wigderson Degree-`n` Algebrization Barrier** (`AlgebrizationBarrier`);
4. **Razborov–Rudich Natural-Proofs Barrier** (`NaturalProofsBarrier`);
5. **Bounded-Arithmetic Witnessing Separation (`V⁰ ⊬ Parity` vs. `VTC⁰ ⊢ Parity`)**
   (`PichVTC0AndVNC1Unprovability`). -/
theorem ckv24_classical_and_bounded_arith_barriers :
    -- (1) `CKV24` `Theorem 4.1`: over every `[Field F]`, `dc_F(f) ≤ s ↦` homog ABP `≤ 6 d^5 s + 2`
    (∀ {F : Type} [Field F] {n s d : Nat}, 1 ≤ s → 1 ≤ d →
      {f : MvPolynomial (Fin n) F} → f.IsHomogeneous d → DetCompLe F f s →
      ∃ P : LinearABP F n,
        P.IsHomog d ∧ P.numVerts ≤ 6 * d ^ 5 * s + 2 ∧ P.edges.length ≤ 6 * d ^ 6 * s ^ 2 ∧
        P.toMvPoly = f) ∧
    -- (2) Baker–Gill–Solovay uniform relativizing solver impossibility:
    (¬ ∃ e : Nat, ∀ A : PNP.HeytingRefutationLattice.Word → Bool,
      (∀ L : PNP.HeytingRefutationLattice.Word → Bool,
        PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
      ∃ c k : Nat, ∀ x : PNP.HeytingRefutationLattice.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.OracleCircuit.Sat A x)) ∧
    -- (3) Aaronson–Wigderson degree-`n` algebrizing polynomial wall:
    (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PNP.AlgebrizationBarrier.PolyTower p n),
      ((∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
          PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.andBool b)) ∨
       (∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
          PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.orBool b))) →
      n ≤ P.totalDeg) ∧
    -- (4) Razborov–Rudich natural-proofs barrier:
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (5) `V⁰` vs. `VTC⁰` unconditional witnessing separation:
    (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) :=
  by refine
  ⟨fun {F} _ {n s d} hs hd {f} hhom hdc => ckv24_thm4_1_dc_to_habp hs hd hhom hdc,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.2,
   PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
    PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1⟩⟩

/-- **Isolated Peano Incompleteness Capstone (`ckv24_peano_incompleteness_capstone`):**
The sole theorem in this module carrying `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
bridging `ckv24_thm5_6_r_regular_dc_to_habp`, `ckv24_thm4_1_dc_to_habp`, and
`ckv24_classical_and_bounded_arith_barriers` with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.Incompleteness.classical_existence_without_certified_instance`. -/
theorem ckv24_peano_incompleteness_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {F : Type} [CommRing F] {n s r d : Nat}, 1 ≤ r → r ≤ s → 1 ≤ d →
      ∀ (M : DetMatrix F n s), M.IsRRegular r → {f : MvPolynomial (Fin n) F} →
      M.detPoly = f → f.IsHomogeneous d →
      ∃ P : LinearABP F n,
        P.IsHomog d ∧ P.numVerts ≤ 6 * r ^ 3 * d ^ 2 * s + 2 ∧
        P.edges.length ≤ 6 * r ^ 4 * d ^ 2 * s ^ 2 ∧ P.toMvPoly = f) ∧
    (¬ ∃ e : Nat, ∀ A : PNP.HeytingRefutationLattice.Word → Bool,
      (∀ L : PNP.HeytingRefutationLattice.Word → Bool,
        PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
      ∃ c k : Nat, ∀ x : PNP.HeytingRefutationLattice.Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.OracleCircuit.Sat A x)) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    ((FFL.FirstOrder.Arithmetic.Peano ⊢ PNP.Incompleteness.existential) ∧
      ∀ n : Nat, FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.Incompleteness.instanceAt n) :=
  by refine
  ⟨fun {F} _ {n s r d} hr hrs hd M hreg {f} hf hhom =>
     ckv24_thm5_6_r_regular_dc_to_habp hr hrs hd M hreg hf hhom,
   ckv24_classical_and_bounded_arith_barriers.2.1,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2,
   PNP.Incompleteness.classical_existence_without_certified_instance⟩

end PNP.CKV24DetToHomogABPTheorem
