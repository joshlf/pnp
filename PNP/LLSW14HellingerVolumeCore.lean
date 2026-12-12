/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.IK10MomentMethodChernoffCore
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.LLSW14AMGMKLDivergenceCore

/-!
# Hellinger Volume, Symmetric-Difference Induction, & Distinguishing Bound (`LLSW14` Sections 2 & 4)

This module formalizes the general Hellinger-volume toolbox of Troy Lee, Nikos Leonardos,
Michael Saks, and Fengming Wang, *"Hellinger volume and number-on-the-forehead communication
complexity"* (*Journal of Computer and System Sciences* 82(6):1064–1074, 2016,
`https://doi.org/10.1016/j.jcss.2016.03.005`; `arXiv:1407.5425`):

1. **Definition 1, Fact 1, & Two-Distribution Bridge (`Section 1`):**
   - Defines `m`-dimensional Hellinger volume `hellingerVol` and subset-indexed Hellinger volume
     `hellingerVolSet`, proves `0 ≤ ψ ≤ 1` (`hellingerVol_nonneg`, `hellingerVolSet_nonneg`,
     `hellingerVolSet_le_one`), and bridges `m = 2` identically to
     `PNP.Dinur23HellingerAndMissingElementCore.hellingerSq` (`hellingerVol_two_eq_hellingerSq`).
2. **Mutual-Information Lower Bound (`Lemma 3`, `Section 2`):**
   - Proves `hellingerVol P / (m * ln 2) ≤ mutualInfo2 (jointProbDist (unifProbDist (Fin m)) P)`
     (`lemma3_hellingerVol_le_mutualInfo2`) and its subset-uniform counterpart
     `lemma3_hellingerVolSet_le_mutualInfo2` directly from `LLSW14` Corollary 2.
3. **Symmetric-Difference Lemma & Odd-Zero Parity Induction (`Lemmas 4, 5, 6`, `Section 3`):**
   - Proves the weak-triangle symmetric-difference inequality
     `(1 / 2) * ψ(A ∆ B) ≤ ψ(A) + ψ(B)` when `|A| = |B| = |A ∆ B|` (`lemma4_symmDiff_hellingerVolSet`).
   - Defines the coordinate-zero sets `coordZeroSet` (`I_j`), odd-zero parity sets `oddZeroSet`
     (`I_s`), `allOddZeroSet` (`I_OZ`), and `allEvenZeroSet` (`I_EZ`), proving exact cardinalities
     `2 ^ (k - 1)` and strong-induction lower bounds `lemma5_oddZeroSet_sum_ge` and
     `lemma6_oddZeros_sum_ge` (`ψ(I_OZ) / 2^{⌈log_2 k⌉} ≤ ∑_j ψ(I_j)`).
4. **Distinguishing-Event Lower Bound (`Lemma 9`) & Necessity Witnesses (`Section 4`):**
   - Proves Hölder + AM–GM decomposition, endpoint-complete derivative monotonicity of
     `g(a, b, x) = a^x b^{1-x} + (1 - a)^x (1 - b)^{1-x}` for `0 ≤ b ≤ δ < 1/2 < 1 - δ ≤ a ≤ 1`,
     and convexity via `convexOn_exp`, establishing **`Lemma 9`**
     (`(2 - 4 √(δ (1 - δ))) / |A| ≤ ψ(A)` for `|A| ≥ 2` and `0 ≤ δ ≤ 1 / 2`).
   - Exhibits explicit counterexamples showing both guards (`|A| ≥ 2` and `δ ≤ 1 / 2`) are
     strictly necessary (`lemma9_fails_at_card_one`, `lemma9_fails_above_half`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LLSW14HellingerVolumeCore

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.LLSW14AMGMKLDivergenceCore

/-! ## Section 1: Hellinger Volume (`Definition 1`, `Fact 1`, & `m = 2` Bridge) -/

section HellingerVolumeDef

/-- **`LLSW14` Definition 1 (`Fin m` Form):** The `m`-dimensional Hellinger volume of distributions
`P : Fin m → ProbDist Ω`, `h_m(P_0, ..., P_{m-1}) = 1 - ∑_ω (∏_j P_j(ω))^{1/m}`. -/
noncomputable def hellingerVol {m : Nat} {Ω : Type*} [Fintype Ω] (P : Fin m → ProbDist Ω) : ℝ :=
  1 - ∑ ω : Ω, geomMean (fun j => (P j).p ω)

/-- **`LLSW14` Section 4 Subset Form (`ψ(A; P)`):** Hellinger volume of a finite subset `A ⊆ Z`
with respect to a family `P : Z → ProbDist Ω`,
`ψ(A; P) = 1 - ∑_ω (∏_{z ∈ A} P_z(ω))^{1/|A|}`. -/
noncomputable def hellingerVolSet {Z Ω : Type*} [Fintype Ω] (P : Z → ProbDist Ω)
    (A : Finset Z) : ℝ :=
  1 - ∑ ω : Ω, geomMeanSet A (fun z => (P z).p ω)

/-- `hellingerVolSet` over `Finset.univ : Finset (Fin m)` agrees identically with `hellingerVol`. -/
theorem hellingerVolSet_univ {m : Nat} {Ω : Type*} [Fintype Ω] (P : Fin m → ProbDist Ω) :
    hellingerVolSet P Finset.univ = hellingerVol P := by
  unfold hellingerVolSet hellingerVol geomMeanSet geomMean
  simp

/-- Exact `m = 2` correspondence with `Dinur23HellingerAndMissingElementCore.hellingerSq`:
`h_2(P₀, P₁) = h²(P₀, P₁)`. -/
theorem hellingerVol_two_eq_hellingerSq {Ω : Type*} [Fintype Ω] (P₀ P₁ : ProbDist Ω) :
    hellingerVol ![P₀, P₁] = hellingerSq P₀ P₁ := by
  rw [hellingerSq_eq_one_sub]
  unfold hellingerVol geomMean
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
  exact (Real.sqrt_eq_rpow (P₀.p ω * P₁.p ω)).symm

/-- **`LLSW14` Fact 1 (Subset Form):** For every nonempty `A : Finset Z`,
`0 ≤ hellingerVolSet P A`. -/
theorem hellingerVolSet_nonneg {Z Ω : Type*} [Fintype Ω] (P : Z → ProbDist Ω)
    {A : Finset Z} (hA : A.Nonempty) : 0 ≤ hellingerVolSet P A := by
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  unfold hellingerVolSet
  have hle : ∑ ω : Ω, geomMeanSet A (fun z => (P z).p ω) ≤ 1 := by
    calc ∑ ω : Ω, geomMeanSet A (fun z => (P z).p ω)
        ≤ ∑ ω : Ω, arithMeanSet A (fun z => (P z).p ω) :=
          Finset.sum_le_sum fun ω _ => geomMeanSet_le_arithMeanSet hA fun z _ => (P z).nonneg ω
      _ = (∑ z ∈ A, ∑ ω : Ω, (P z).p ω) / (A.card : ℝ) := by
          unfold arithMeanSet
          rw [← Finset.sum_div, Finset.sum_comm]
      _ = (∑ _z ∈ A, (1 : ℝ)) / (A.card : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl fun z _ => (P z).sum_one
      _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, div_self hcard_pos.ne']
  linarith

/-- **`LLSW14` Fact 1 (`Fin m` Form):** For `1 ≤ m`, `0 ≤ hellingerVol P`. -/
theorem hellingerVol_nonneg {m : Nat} (hm : 1 ≤ m) {Ω : Type*} [Fintype Ω]
    (P : Fin m → ProbDist Ω) : 0 ≤ hellingerVol P := by
  have : Nonempty (Fin m) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩⟩
  rw [← hellingerVolSet_univ]
  exact hellingerVolSet_nonneg P Finset.univ_nonempty

/-- Bridge to `DruckerStatisticalConcealingCore.{hellinger_le_kl, tv_sq_le_hellinger, tv_sq_le_kl}`:
at `m = 2`, `(1 / 2) * TV(P₀, P₁)² ≤ h_2(P₀, P₁) ≤ (1 / 2) * KL(P₀ ‖ P₁)`. -/
theorem hellingerVol_two_tv_and_kl_bridge {Ω : Type*} [Fintype Ω] (P₀ P₁ : ProbDist Ω)
    (hPQ : ∀ ω, 0 < P₀.p ω → 0 < P₁.p ω) :
    (1 / 2 : ℝ) * PNP.DruckerStatisticalConcealingCore.tv P₀.p P₁.p ^ 2 ≤ hellingerVol ![P₀, P₁] ∧
    hellingerVol ![P₀, P₁] ≤ (1 / 2 : ℝ) * PNP.DruckerStatisticalConcealingCore.kl P₀.p P₁.p ∧
    PNP.DruckerStatisticalConcealingCore.tv P₀.p P₁.p ^ 2 ≤
      PNP.DruckerStatisticalConcealingCore.kl P₀.p P₁.p := by
  have h1 := probDist_toIsDist P₀
  have h2 := probDist_toIsDist P₁
  have htv := PNP.DruckerStatisticalConcealingCore.tv_sq_le_hellinger h1 h2
  have hkl := PNP.DruckerStatisticalConcealingCore.hellinger_le_kl h1 h2 hPQ
  have hpinsker := PNP.DruckerStatisticalConcealingCore.tv_sq_le_kl h1 h2 hPQ
  rw [hellingerVol_two_eq_hellingerSq]
  unfold hellingerSq
  exact ⟨by linarith, by linarith, hpinsker⟩

/-- Hellinger volume is at most `1` (subset form). -/
theorem hellingerVolSet_le_one {Z Ω : Type*} [Fintype Ω] (P : Z → ProbDist Ω)
    (A : Finset Z) : hellingerVolSet P A ≤ 1 := by
  unfold hellingerVolSet
  have hnn : 0 ≤ ∑ ω : Ω, geomMeanSet A (fun z => (P z).p ω) :=
    Finset.sum_nonneg fun ω _ => geomMeanSet_nonneg fun z _ => (P z).nonneg ω
  linarith

/-- Hellinger volume is at most `1` (`Fin m` form). -/
theorem hellingerVol_le_one {m : Nat} {Ω : Type*} [Fintype Ω] (P : Fin m → ProbDist Ω) :
    hellingerVol P ≤ 1 := by
  rw [← hellingerVolSet_univ]
  exact hellingerVolSet_le_one P Finset.univ

/-- Hellinger volume of a singleton `{z}` is identically `0`. -/
theorem hellingerVolSet_singleton {Z Ω : Type*} [Fintype Ω] (P : Z → ProbDist Ω) (z : Z) :
    hellingerVolSet P {z} = 0 := by
  unfold hellingerVolSet geomMeanSet
  simp [P z |>.sum_one]

end HellingerVolumeDef

/-! ## Section 2: Hellinger Volume Lower-Bounds Mutual Information (`Lemma 3`) -/

section Lemma3MutualInfo

/-- Uniform probability distribution supported on a nonempty finite subset `A : Finset Z`. -/
noncomputable def unifSubsetProbDist {Z : Type*} [Fintype Z] [DecidableEq Z]
    (A : Finset Z) (hA : A.Nonempty) : ProbDist Z where
  p z := if z ∈ A then (A.card : ℝ)⁻¹ else 0
  nonneg z := by
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  sum_one := by
    have hc : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc]

/-- `unifSubsetProbDist Finset.univ _` equals `unifProbDist Z`. -/
theorem unifSubsetProbDist_univ {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z] :
    unifSubsetProbDist (Finset.univ : Finset Z) Finset.univ_nonempty = unifProbDist Z := by
  ext z
  simp [unifSubsetProbDist, unifProbDist]

/-- **`LLSW14` Lemma 3 (Subset-Uniform Form):**
If `Z` is uniformly distributed over a nonempty finite set `A ⊆ Z₀` and `Φ(Z) | (Z = z) ∼ P z`,
then `ψ(A; P) / (|A| · ln 2) ≤ I(Z; Φ(Z))`. -/
theorem lemma3_hellingerVolSet_le_mutualInfo2 {Z Ω : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype Ω] (A : Finset Z) (hA : A.Nonempty) (P : Z → ProbDist Ω) :
    hellingerVolSet P A / ((A.card : ℝ) * Real.log 2) ≤
      mutualInfo2 (jointProbDist (unifSubsetProbDist A hA) P) := by
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_pos : 0 < (A.card : ℝ) * Real.log 2 := mul_pos hcard_pos hln2_pos
  let D : ProbDist Z := unifSubsetProbDist A hA
  let J : ProbDist (Z × Ω) := jointProbDist D P
  have hfst : ∀ z : Z, (fstMarginal J).p z = D.p z := fun z => by
    rw [fstMarginal_jointProbDist]
  have hsnd : ∀ ω : Ω, (sndMarginal J).p ω = arithMeanSet A (fun z => (P z).p ω) := fun ω => by
    unfold sndMarginal J jointProbDist D unifSubsetProbDist arithMeanSet
    dsimp only
    have hsplit : ∑ z : Z, (if z ∈ A then (A.card : ℝ)⁻¹ else 0) * (P z).p ω =
        ∑ z ∈ A, (A.card : ℝ)⁻¹ * (P z).p ω := by
      rw [← Finset.sum_subset (Finset.subset_univ A)]
      · refine Finset.sum_congr rfl fun z hz => by simp [hz]
      · intro z _ hz; simp [hz]
    rw [hsplit, ← Finset.mul_sum, inv_mul_eq_div]
  have hmi_eq : mutualInfo2 J =
      (∑ ω : Ω, ∑ z ∈ A, (P z).p ω *
        Real.log ((P z).p ω / arithMeanSet A (fun w => (P w).p ω))) /
        ((A.card : ℝ) * Real.log 2) := by
    unfold mutualInfo2 Real.logb
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [Finset.sum_div, ← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun z hz => ?_
      rw [hfst z, hsnd ω]
      dsimp only [J, jointProbDist, D, unifSubsetProbDist]
      simp only [hz, ↓reduceIte]
      have harg : (A.card : ℝ)⁻¹ * (P z).p ω /
          ((A.card : ℝ)⁻¹ * arithMeanSet A (fun w => (P w).p ω)) =
          (P z).p ω / arithMeanSet A (fun w => (P w).p ω) := by
        rw [mul_div_mul_left _ _ (inv_ne_zero hcard_pos.ne')]
      rw [harg]
      field_simp [hcard_pos.ne', hln2_pos.ne']
    · intro z _ hz
      dsimp only [J, jointProbDist, D, unifSubsetProbDist]
      simp [hz]
  have hsum_arith : ∑ ω : Ω, arithMeanSet A (fun z => (P z).p ω) = 1 := by
    unfold arithMeanSet
    rw [← Finset.sum_div, Finset.sum_comm]
    have h1 : ∑ z ∈ A, ∑ ω : Ω, (P z).p ω = (A.card : ℝ) := by
      calc ∑ z ∈ A, ∑ ω : Ω, (P z).p ω = ∑ _z ∈ A, (1 : ℝ) :=
            Finset.sum_congr rfl fun z _ => (P z).sum_one
        _ = (A.card : ℝ) := by simp
    rw [h1, div_self hcard_pos.ne']
  have hvol_eq : hellingerVolSet P A =
      ∑ ω : Ω, (arithMeanSet A (fun z => (P z).p ω) - geomMeanSet A (fun z => (P z).p ω)) := by
    unfold hellingerVolSet
    rw [Finset.sum_sub_distrib, hsum_arith]
  rw [hmi_eq, hvol_eq]
  refine div_le_div_of_nonneg_right ?_ hden_pos.le
  exact Finset.sum_le_sum fun ω _ =>
    corollary2_finset_nonneg_seq hA fun z _ => (P z).nonneg ω

/-- **`LLSW14` Lemma 3 (`Fin m` Uniform Form):**
For `Z ∼ Unif(Fin m)` (`[NeZero m]`) and `Φ(Z) | (Z = j) ∼ P j`,
`h_m(P_0, ..., P_{m-1}) / (m · ln 2) ≤ I(Z; Φ(Z))`. -/
theorem lemma3_hellingerVol_le_mutualInfo2 {m : Nat} [NeZero m] {Ω : Type*} [Fintype Ω]
    (P : Fin m → ProbDist Ω) :
    hellingerVol P / ((m : ℝ) * Real.log 2) ≤
      mutualInfo2 (jointProbDist (unifProbDist (Fin m)) P) := by
  have h := lemma3_hellingerVolSet_le_mutualInfo2 (Finset.univ : Finset (Fin m))
    Finset.univ_nonempty P
  simpa [hellingerVolSet_univ, unifSubsetProbDist_univ] using h

end Lemma3MutualInfo

/-! ## Section 3: Symmetric-Difference Lemma & Odd-Zero Parity Induction (`Lemmas 4, 5, 6`) -/

section SymmetricDifferenceAndParity

/-- **`LLSW14` Lemma 4 (Symmetric-Difference Lemma):**
If `A, B : Finset Z` are nonempty and satisfy `|A| = |B| = |A ∆ B|`, then
`(1 / 2) * ψ(A ∆ B) ≤ ψ(A) + ψ(B)`. -/
theorem lemma4_symmDiff_hellingerVolSet {Z Ω : Type*} [DecidableEq Z] [Fintype Ω]
    (P : Z → ProbDist Ω) {A B : Finset Z} (hA : A.Nonempty)
    (hAB : A.card = B.card) (hSD : A.card = (symmDiff A B).card) :
    (1 / 2 : ℝ) * hellingerVolSet P (symmDiff A B) ≤
      hellingerVolSet P A + hellingerVolSet P B := by
  let S1 : Finset Z := A \ B
  let S2 : Finset Z := B \ A
  let S3 : Finset Z := A ∩ B
  have hdisj13 : Disjoint S1 S3 := Finset.disjoint_sdiff_inter A B
  have hdisj23 : Disjoint S2 S3 := by
    dsimp only [S2, S3]
    rw [Finset.inter_comm]
    exact Finset.disjoint_sdiff_inter B A
  have hdisj12 : Disjoint S1 S2 :=
    Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hunA : S1 ∪ S3 = A := Finset.sdiff_union_inter A B
  have hunB : S2 ∪ S3 = B := by
    dsimp only [S2, S3]
    rw [Finset.inter_comm]
    exact Finset.sdiff_union_inter B A
  have hunSD : S1 ∪ S2 = symmDiff A B := by
    ext z; simp [S1, S2, symmDiff, Finset.mem_sup, Finset.mem_sdiff]
  have hcA : S1.card + S3.card = A.card := by rw [← Finset.card_union_of_disjoint hdisj13, hunA]
  have hcB : S2.card + S3.card = B.card := by rw [← Finset.card_union_of_disjoint hdisj23, hunB]
  have hcSD : S1.card + S2.card = (symmDiff A B).card := by
    rw [← Finset.card_union_of_disjoint hdisj12, hunSD]
  have hN_pos : 0 < A.card := hA.card_pos
  have hhalf1 : 2 * S1.card = A.card := by omega
  have hhalf2 : 2 * S2.card = A.card := by omega
  have hhalf3 : 2 * S3.card = A.card := by omega
  have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
  have hS3_ne : S3.Nonempty := Finset.card_pos.mp (by omega)
  let N : ℝ := (A.card : ℝ)
  have hNR_pos : 0 < N := by dsimp only [N]; exact_mod_cast hN_pos
  let u : Ω → ℝ := fun ω => (∏ z ∈ S1, (P z).p ω) ^ ((1 : ℝ) / N)
  let v : Ω → ℝ := fun ω => (∏ z ∈ S2, (P z).p ω) ^ ((1 : ℝ) / N)
  let w : Ω → ℝ := fun ω => (∏ z ∈ S3, (P z).p ω) ^ ((1 : ℝ) / N)
  have hu_nn : ∀ ω, 0 ≤ u ω := fun ω => Real.rpow_nonneg (Finset.prod_nonneg fun z _ => (P z).nonneg ω) _
  have hv_nn : ∀ ω, 0 ≤ v ω := fun ω => Real.rpow_nonneg (Finset.prod_nonneg fun z _ => (P z).nonneg ω) _
  have hw_nn : ∀ ω, 0 ≤ w ω := fun ω => Real.rpow_nonneg (Finset.prod_nonneg fun z _ => (P z).nonneg ω) _
  have huw : ∀ ω, u ω * w ω = geomMeanSet A (fun z => (P z).p ω) := fun ω => by
    unfold geomMeanSet
    dsimp only [u, w, N]
    rw [← Real.mul_rpow (Finset.prod_nonneg fun z _ => (P z).nonneg ω)
      (Finset.prod_nonneg fun z _ => (P z).nonneg ω),
      ← Finset.prod_union hdisj13, hunA]
  have hvw : ∀ ω, v ω * w ω = geomMeanSet B (fun z => (P z).p ω) := fun ω => by
    unfold geomMeanSet
    dsimp only [v, w, N]
    rw [← hAB, ← Real.mul_rpow (Finset.prod_nonneg fun z _ => (P z).nonneg ω)
      (Finset.prod_nonneg fun z _ => (P z).nonneg ω),
      ← Finset.prod_union hdisj23, hunB]
  have huv : ∀ ω, u ω * v ω = geomMeanSet (symmDiff A B) (fun z => (P z).p ω) := fun ω => by
    unfold geomMeanSet
    dsimp only [u, v, N]
    rw [← hSD, ← Real.mul_rpow (Finset.prod_nonneg fun z _ => (P z).nonneg ω)
      (Finset.prod_nonneg fun z _ => (P z).nonneg ω),
      ← Finset.prod_union hdisj12, hunSD]
  have hsq_half : ∀ (S : Finset Z) (hS : S.Nonempty) (h2S : 2 * S.card = A.card),
      ∑ ω : Ω, ((∏ z ∈ S, (P z).p ω) ^ ((1 : ℝ) / N)) ^ 2 ≤ 1 := by
    intro S hS h2S
    have h2SR : 2 * (S.card : ℝ) = N := by dsimp only [N]; exact_mod_cast h2S
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    have hexp : ((1 : ℝ) / N) * 2 = 1 / (S.card : ℝ) := by
      rw [← h2SR]; field_simp [hS_pos.ne']
    have hpt : ∀ ω : Ω, ((∏ z ∈ S, (P z).p ω) ^ ((1 : ℝ) / N)) ^ 2 =
        geomMeanSet S (fun z => (P z).p ω) := fun ω => by
      have hpnn : 0 ≤ ∏ z ∈ S, (P z).p ω := Finset.prod_nonneg fun z _ => (P z).nonneg ω
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpnn]
      simp only [Nat.cast_ofNat, hexp]
      rfl
    simp_rw [hpt]
    have hvol := hellingerVolSet_nonneg P hS
    unfold hellingerVolSet at hvol
    linarith
  have hu2 : ∑ ω : Ω, (u ω) ^ 2 ≤ 1 := hsq_half S1 hS1_ne hhalf1
  have hv2 : ∑ ω : Ω, (v ω) ^ 2 ≤ 1 := hsq_half S2 hS2_ne hhalf2
  have hw2 : ∑ ω : Ω, (w ω) ^ 2 ≤ 1 := hsq_half S3 hS3_ne hhalf3
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ω : Ω => u ω + v ω) w
  have hnorm_uv : ∑ ω : Ω, (u ω + v ω) ^ 2 ≤ 2 + 2 * ∑ ω : Ω, u ω * v ω := by
    have hexp : ∑ ω : Ω, (u ω + v ω) ^ 2 =
        (∑ ω : Ω, (u ω) ^ 2) + (∑ ω : Ω, (v ω) ^ 2) + 2 * ∑ ω : Ω, u ω * v ω := by
      have hpt : ∀ ω : Ω, (u ω + v ω) ^ 2 = (u ω) ^ 2 + (v ω) ^ 2 + 2 * (u ω * v ω) :=
        fun ω => by ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have huv_nn : 0 ≤ ∑ ω : Ω, u ω * v ω :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hu_nn ω) (hv_nn ω)
  have hsq_bound : (2 * ∑ ω : Ω, (u ω + v ω) * w ω) ^ 2 ≤ (3 + ∑ ω : Ω, u ω * v ω) ^ 2 := by
    have h1 : 0 ≤ ∑ ω : Ω, (u ω + v ω) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : (∑ ω : Ω, (u ω + v ω) * w ω) ^ 2 ≤ ∑ ω : Ω, (u ω + v ω) ^ 2 :=
      le_trans hcs (le_trans (mul_le_mul_of_nonneg_left hw2 h1) (mul_one _).le)
    nlinarith [sq_nonneg (1 - ∑ ω : Ω, u ω * v ω)]
  have hlin : 2 * ∑ ω : Ω, (u ω + v ω) * w ω ≤ 3 + ∑ ω : Ω, u ω * v ω := by
    have h3_nn : 0 ≤ 3 + ∑ ω : Ω, u ω * v ω := by linarith
    nlinarith [sq_nonneg (3 + ∑ ω : Ω, u ω * v ω - 2 * ∑ ω : Ω, (u ω + v ω) * w ω)]
  have hsplit_sum : ∑ ω : Ω, (u ω + v ω) * w ω =
      (∑ ω : Ω, geomMeanSet A (fun z => (P z).p ω)) +
      (∑ ω : Ω, geomMeanSet B (fun z => (P z).p ω)) := by
    have hpt : ∀ ω : Ω, (u ω + v ω) * w ω = u ω * w ω + v ω * w ω := fun ω => by ring
    simp_rw [hpt, Finset.sum_add_distrib, huw, hvw]
  have huv_eq : ∑ ω : Ω, u ω * v ω = ∑ ω : Ω, geomMeanSet (symmDiff A B) (fun z => (P z).p ω) :=
    Finset.sum_congr rfl fun ω _ => huv ω
  unfold hellingerVolSet
  linarith

/-- Number of `false` (`0`) entries of `z : Fin k → Bool` inside coordinate set `s`. -/
def zeroCount {k : Nat} (s : Finset (Fin k)) (z : Fin k → Bool) : Nat :=
  (s.filter (fun j => z j = false)).card

/-- `I_j = {z ∈ {0,1}^k | z_j = 0}` (bitstrings whose `j`-th coordinate is `false`). -/
def coordZeroSet (k : Nat) (j : Fin k) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun z => z j = false)

/-- `I_s = {z ∈ {0,1}^k | #{j ∈ s | z_j = 0} is odd}` for `s ⊆ [k]`. -/
def oddZeroSet (k : Nat) (s : Finset (Fin k)) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun z => zeroCount s z % 2 = 1)

/-- `I_OZ`: all `k`-bitstrings with an odd number of zeros. -/
def allOddZeroSet (k : Nat) : Finset (Fin k → Bool) :=
  oddZeroSet k Finset.univ

/-- `I_EZ`: all `k`-bitstrings with an even number of zeros. -/
def allEvenZeroSet (k : Nat) : Finset (Fin k → Bool) :=
  Finset.univ.filter (fun z => zeroCount Finset.univ z % 2 = 0)

/-- Coordinate-flip involution on `Fin k → Bool`. -/
def flipCoord {k : Nat} (j : Fin k) (z : Fin k → Bool) : Fin k → Bool :=
  Function.update z j (!z j)

/-- `flipCoord j` is an involution. -/
theorem flipCoord_involutive {k : Nat} (j : Fin k) (z : Fin k → Bool) :
    flipCoord j (flipCoord j z) = z := by
  funext i
  unfold flipCoord
  by_cases hi : i = j
  · subst hi; simp
  · simp [hi]

/-- Flipping a coordinate `j ∈ s` toggles the parity of `zeroCount s z`. -/
theorem zeroCount_flipCoord {k : Nat} {s : Finset (Fin k)} {j : Fin k} (hj : j ∈ s)
    (z : Fin k → Bool) :
    zeroCount s (flipCoord j z) % 2 = 1 - zeroCount s z % 2 := by
  unfold zeroCount
  have herase : (s.erase j).filter (fun i => flipCoord j z i = false) =
      (s.erase j).filter (fun i => z i = false) := by
    refine Finset.filter_congr fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [flipCoord, hij]
  have hs_eq : s = insert j (s.erase j) := (Finset.insert_erase hj).symm
  have hj_not : j ∉ s.erase j := Finset.notMem_erase j s
  have h1 : (s.filter (fun i => flipCoord j z i = false)).card =
      (if z j = true then 1 else 0) +
        ((s.erase j).filter (fun i => z i = false)).card := by
    conv_lhs => rw [hs_eq, Finset.filter_insert]
    rw [herase]
    have hmem : j ∉ (s.erase j).filter (fun i => z i = false) :=
      fun hm => hj_not (Finset.mem_filter.mp hm).1
    cases hz : z j
    · simp [flipCoord, hz]
    · simp [flipCoord, hz, Finset.card_insert_of_notMem hmem, Nat.add_comm]
  have h2 : (s.filter (fun i => z i = false)).card =
      (if z j = false then 1 else 0) +
        ((s.erase j).filter (fun i => z i = false)).card := by
    conv_lhs => rw [hs_eq, Finset.filter_insert]
    have hmem : j ∉ (s.erase j).filter (fun i => z i = false) :=
      fun hm => hj_not (Finset.mem_filter.mp hm).1
    cases hz : z j
    · simp [hz, Finset.card_insert_of_notMem hmem, Nat.add_comm]
    · simp [hz]
  cases hz : z j <;> simp [hz] at h1 h2 <;> omega

/-- Every nonempty `s ⊆ [k]` satisfies `|oddZeroSet k s| = 2 ^ (k - 1)`. -/
theorem oddZeroSet_card {k : Nat} {s : Finset (Fin k)} (hs : s.Nonempty) :
    (oddZeroSet k s).card = 2 ^ (k - 1) := by
  obtain ⟨j, hj⟩ := hs
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by subst h0; exact Fin.elim0 j
  let E : Finset (Fin k → Bool) := Finset.univ.filter (fun z => zeroCount s z % 2 = 0)
  have hbij : (oddZeroSet k s).card = E.card := by
    refine Finset.card_bij (fun z _ => flipCoord j z) ?_ ?_ ?_
    · intro z hz
      have hmod := (Finset.mem_filter.mp hz).2
      have hflip := zeroCount_flipCoord hj z
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro z₁ _ z₂ _ heq
      have h := congrArg (flipCoord j) heq
      simpa [flipCoord_involutive] using h
    · intro u hu
      have hmod := (Finset.mem_filter.mp hu).2
      have hflip := zeroCount_flipCoord hj u
      exact ⟨flipCoord j u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
        flipCoord_involutive j u⟩
  have hdisj : Disjoint (oddZeroSet k s) E := by
    unfold oddZeroSet E
    rw [Finset.disjoint_filter]
    intro z _ h1 h0; omega
  have hunion : oddZeroSet k s ∪ E = Finset.univ := by
    ext z
    simp only [Finset.mem_union, oddZeroSet, E, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    omega
  have htot : (oddZeroSet k s).card + E.card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  omega

/-- For `1 ≤ k`, `|allEvenZeroSet k| = 2 ^ (k - 1)`. -/
theorem allEvenZeroSet_card {k : Nat} (hk : 1 ≤ k) :
    (allEvenZeroSet k).card = 2 ^ (k - 1) := by
  have : Nonempty (Fin k) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩⟩
  have hdisj : Disjoint (allOddZeroSet k) (allEvenZeroSet k) := by
    unfold allOddZeroSet oddZeroSet allEvenZeroSet
    rw [Finset.disjoint_filter]
    intro z _ h1 h0; omega
  have hunion : allOddZeroSet k ∪ allEvenZeroSet k = Finset.univ := by
    ext z
    simp only [Finset.mem_union, allOddZeroSet, oddZeroSet, allEvenZeroSet, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    omega
  have htot : (allOddZeroSet k).card + (allEvenZeroSet k).card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hodd : (allOddZeroSet k).card = 2 ^ (k - 1) := oddZeroSet_card Finset.univ_nonempty
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  omega

/-- Singleton parity set equals `coordZeroSet k j`: `I_{ {j} } = I_j`. -/
theorem oddZeroSet_singleton {k : Nat} (j : Fin k) :
    oddZeroSet k {j} = coordZeroSet k j := by
  ext z
  simp only [oddZeroSet, coordZeroSet, zeroCount, Finset.mem_filter, Finset.mem_univ, true_and]
  cases hz : z j <;> simp [hz, Finset.filter_singleton]

/-- Cardinality of `coordZeroSet k j` is `2 ^ (k - 1)`. -/
theorem coordZeroSet_card {k : Nat} (j : Fin k) :
    (coordZeroSet k j).card = 2 ^ (k - 1) := by
  rw [← oddZeroSet_singleton]
  exact oddZeroSet_card (Finset.singleton_nonempty j)

/-- Disjoint union parity identity (`LLSW14` Eq. (2)):
for disjoint `s_l, s_r ⊆ [k]`, `I_{s_l ∪ s_r} = I_{s_l} ∆ I_{s_r}`. -/
theorem oddZeroSet_union_disjoint {k : Nat} {sl sr : Finset (Fin k)} (hd : Disjoint sl sr) :
    oddZeroSet k (sl ∪ sr) = symmDiff (oddZeroSet k sl) (oddZeroSet k sr) := by
  ext z
  have hcount : zeroCount (sl ∪ sr) z = zeroCount sl z + zeroCount sr z := by
    unfold zeroCount
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd
  simp only [oddZeroSet, symmDiff, Finset.mem_sup, Finset.mem_sdiff, Finset.mem_filter,
    Finset.mem_univ, true_and, hcount]
  rw [Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one (zeroCount sl z) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (zeroCount sr z) with h2 | h2 <;>
    simp [h1, h2]

/-- **`LLSW14` Lemma 5:** For any nonempty `s ⊆ [k]`,
`ψ(I_s) / 2^{⌈log_2 |s|⌉} ≤ ∑_{j ∈ s} ψ(I_j)`. -/
theorem lemma5_oddZeroSet_sum_ge {k : Nat} {Ω : Type*} [Fintype Ω]
    (P : (Fin k → Bool) → ProbDist Ω) :
    ∀ (n : Nat) (s : Finset (Fin k)), s.card = n → s.Nonempty →
      hellingerVolSet P (oddZeroSet k s) / ((2 : ℝ) ^ Nat.clog 2 s.card) ≤
        ∑ j ∈ s, hellingerVolSet P (coordZeroSet k j) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hcard hs
    rcases Nat.eq_or_lt_of_le (hcard ▸ hs.card_pos) with h1 | hge2
    · -- Base case `|s| = 1`: `s = {j}`.
      have hs1 : s.card = 1 := hcard.trans h1.symm
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hs1
      simp [oddZeroSet_singleton]
    · -- Inductive step `|s| ≥ 2`: partition `s = sl ∪ sr` with `|sr| = ⌊|s|/2⌋`, `|sl| = ⌈|s|/2⌉`.
      have hsr_le : n / 2 ≤ s.card := by omega
      obtain ⟨sr, hsr_sub, hsr_card⟩ := Finset.exists_subset_card_eq hsr_le
      let sl : Finset (Fin k) := s \ sr
      have hdisj : Disjoint sl sr := Finset.sdiff_disjoint
      have hunion : sl ∪ sr = s := Finset.sdiff_union_of_subset hsr_sub
      have hsl_card : sl.card = n - n / 2 := by
        rw [Finset.card_sdiff_of_subset hsr_sub, hcard, hsr_card]
      have hsr_pos : 0 < sr.card := by omega
      have hsl_pos : 0 < sl.card := by omega
      have hsr_lt : sr.card < n := by omega
      have hsl_lt : sl.card < n := by omega
      have hih_l := ih sl.card hsl_lt sl rfl (Finset.card_pos.mp hsl_pos)
      have hih_r := ih sr.card hsr_lt sr rfl (Finset.card_pos.mp hsr_pos)
      let c : Nat := Nat.clog 2 s.card
      have hc_pos : 1 ≤ c := by
        have hlt1 : 1 < s.card := by omega
        exact Nat.clog_pos (by decide : 1 < 2) hlt1
      have hpow_s : s.card ≤ 2 ^ c := Nat.le_pow_clog (by decide : 1 < 2) s.card
      have hpow_half : 2 ^ c = 2 * 2 ^ (c - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hc_pos]
      have hsl_pow : sl.card ≤ 2 ^ (c - 1) := by omega
      have hsr_pow : sr.card ≤ 2 ^ (c - 1) := by omega
      have hclog_l : Nat.clog 2 sl.card ≤ c - 1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hsl_pow
      have hclog_r : Nat.clog 2 sr.card ≤ c - 1 :=
        (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hsr_pow
      have h2l : (2 : ℝ) ^ Nat.clog 2 sl.card ≤ (2 : ℝ) ^ (c - 1) :=
        pow_le_pow_right₀ (by norm_num) hclog_l
      have h2r : (2 : ℝ) ^ Nat.clog 2 sr.card ≤ (2 : ℝ) ^ (c - 1) :=
        pow_le_pow_right₀ (by norm_num) hclog_r
      have hne_l : (oddZeroSet k sl).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hc0 := oddZeroSet_card (Finset.card_pos.mp hsl_pos)
        rw [hemp, Finset.card_empty] at hc0
        exact absurd hc0.symm (pow_ne_zero _ (by decide))
      have hne_r : (oddZeroSet k sr).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hc0 := oddZeroSet_card (Finset.card_pos.mp hsr_pos)
        rw [hemp, Finset.card_empty] at hc0
        exact absurd hc0.symm (pow_ne_zero _ (by decide))
      have hpsi_l_nn : 0 ≤ hellingerVolSet P (oddZeroSet k sl) := hellingerVolSet_nonneg P hne_l
      have hpsi_r_nn : 0 ≤ hellingerVolSet P (oddZeroSet k sr) := hellingerVolSet_nonneg P hne_r
      have hstep_l : hellingerVolSet P (oddZeroSet k sl) / (2 : ℝ) ^ (c - 1) ≤
          hellingerVolSet P (oddZeroSet k sl) / (2 : ℝ) ^ Nat.clog 2 sl.card :=
        div_le_div_of_nonneg_left hpsi_l_nn (by positivity) h2l
      have hstep_r : hellingerVolSet P (oddZeroSet k sr) / (2 : ℝ) ^ (c - 1) ≤
          hellingerVolSet P (oddZeroSet k sr) / (2 : ℝ) ^ Nat.clog 2 sr.card :=
        div_le_div_of_nonneg_left hpsi_r_nn (by positivity) h2r
      have hsd_eq : oddZeroSet k s = symmDiff (oddZeroSet k sl) (oddZeroSet k sr) := by
        rw [← hunion, oddZeroSet_union_disjoint hdisj]
      have hcard_l : (oddZeroSet k sl).card = 2 ^ (k - 1) :=
        oddZeroSet_card (Finset.card_pos.mp hsl_pos)
      have hcard_r : (oddZeroSet k sr).card = 2 ^ (k - 1) :=
        oddZeroSet_card (Finset.card_pos.mp hsr_pos)
      have hcard_s : (oddZeroSet k s).card = 2 ^ (k - 1) := oddZeroSet_card hs
      have hlem4 := lemma4_symmDiff_hellingerVolSet P hne_l (hcard_l.trans hcard_r.symm)
        (by rw [← hsd_eq, hcard_l, hcard_s])
      rw [← hsd_eq] at hlem4
      have hsum_split : ∑ j ∈ s, hellingerVolSet P (coordZeroSet k j) =
          (∑ j ∈ sl, hellingerVolSet P (coordZeroSet k j)) +
          (∑ j ∈ sr, hellingerVolSet P (coordZeroSet k j)) := by
        rw [← hunion, Finset.sum_union hdisj]
      rw [hsum_split]
      have h2c : (2 : ℝ) ^ c = 2 * (2 : ℝ) ^ (c - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hc_pos]
      change hellingerVolSet P (oddZeroSet k s) / (2 : ℝ) ^ c ≤ _
      rw [h2c]
      have hdiv4 : hellingerVolSet P (oddZeroSet k s) / (2 * (2 : ℝ) ^ (c - 1)) ≤
          (hellingerVolSet P (oddZeroSet k sl) + hellingerVolSet P (oddZeroSet k sr)) /
            (2 : ℝ) ^ (c - 1) := by
        have hrew : hellingerVolSet P (oddZeroSet k s) / (2 * (2 : ℝ) ^ (c - 1)) =
            ((1 / 2 : ℝ) * hellingerVolSet P (oddZeroSet k s)) / (2 : ℝ) ^ (c - 1) := by ring
        rw [hrew]
        exact div_le_div_of_nonneg_right hlem4 (by positivity)
      rw [add_div] at hdiv4
      linarith

/-- **`LLSW14` Lemma 6:** For `1 ≤ k`,
`ψ(I_OZ) / 2^{⌈log_2 k⌉} ≤ ∑_{j : Fin k} ψ(I_j)`. -/
theorem lemma6_oddZeros_sum_ge {k : Nat} (hk : 1 ≤ k) {Ω : Type*} [Fintype Ω]
    (P : (Fin k → Bool) → ProbDist Ω) :
    hellingerVolSet P (allOddZeroSet k) / ((2 : ℝ) ^ Nat.clog 2 k) ≤
      ∑ j : Fin k, hellingerVolSet P (coordZeroSet k j) := by
  have : Nonempty (Fin k) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hk⟩⟩
  have h := lemma5_oddZeroSet_sum_ge P k Finset.univ (by simp) Finset.univ_nonempty
  simpa [allOddZeroSet] using h

end SymmetricDifferenceAndParity

/-! ## Section 4: Distinguishing-Event Lower Bound (`Lemma 9`) & Guard Witnesses -/

section Lemma9Distinguishing

-- Elementary 2-term weighted AM–GM (`u^p * v^q ≤ p * u + q * v` for `u, v ≥ 0`, `p, q > 0`, `p + q = 1`).
private theorem weighted_am_gm_two {u v p q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    u ^ p * v ^ q ≤ p * u + q * v := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · rw [Real.zero_rpow hp.ne', zero_mul]
    nlinarith
  · rcases hv.eq_or_lt with rfl | hv_pos
    · rw [Real.zero_rpow hq.ne', mul_zero]
      nlinarith
    · let M : ℝ := p * u + q * v
      have hM_pos : 0 < M := by positivity
      have hlog : Real.log (u ^ p * v ^ q / M) ≤ 0 := by
        rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos hu_pos p)
          (Real.rpow_pos_of_pos hv_pos q)).ne' hM_pos.ne',
          Real.log_mul (Real.rpow_pos_of_pos hu_pos p).ne' (Real.rpow_pos_of_pos hv_pos q).ne',
          Real.log_rpow hu_pos, Real.log_rpow hv_pos]
        have hsplit : p * Real.log u + q * Real.log v - Real.log M =
            p * Real.log (u / M) + q * Real.log (v / M) := by
          rw [Real.log_div hu_pos.ne' hM_pos.ne', Real.log_div hv_pos.ne' hM_pos.ne']
          linear_combination Real.log M * hpq
        rw [hsplit]
        have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hM_pos)
        have h2 := Real.log_le_sub_one_of_pos (div_pos hv_pos hM_pos)
        calc p * Real.log (u / M) + q * Real.log (v / M)
            ≤ p * (u / M - 1) + q * (v / M - 1) := by
              nlinarith [mul_le_mul_of_nonneg_left h1 hp.le, mul_le_mul_of_nonneg_left h2 hq.le]
          _ = (p * u + q * v) / M - (p + q) := by ring
          _ = 0 := by
              change M / M - (p + q) = 0
              rw [div_self hM_pos.ne', hpq, sub_self]
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log (div_pos (mul_pos (Real.rpow_pos_of_pos hu_pos p)
        (Real.rpow_pos_of_pos hv_pos q)) hM_pos), Real.exp_zero] at hexp
      exact (div_le_one hM_pos).mp hexp

-- Elementary Hölder inequality for nonnegative finite sums: `∑ f^p g^q ≤ (∑ f)^p (∑ g)^q`.
private theorem holder_rpow_sum {Ω : Type*} (S : Finset Ω) (f g : Ω → ℝ) {p q : ℝ}
    (hf : ∀ ω ∈ S, 0 ≤ f ω) (hg : ∀ ω ∈ S, 0 ≤ g ω)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    ∑ ω ∈ S, f ω ^ p * g ω ^ q ≤ (∑ ω ∈ S, f ω) ^ p * (∑ ω ∈ S, g ω) ^ q := by
  have hF_nn : 0 ≤ ∑ ω ∈ S, f ω := Finset.sum_nonneg hf
  have hG_nn : 0 ≤ ∑ ω ∈ S, g ω := Finset.sum_nonneg hg
  rcases hF_nn.eq_or_lt with hF0 | hF_pos
  · have hsum0 : ∑ ω ∈ S, f ω ^ p * g ω ^ q = 0 := by
      refine Finset.sum_eq_zero fun ω hω => ?_
      have hf0 : f ω = 0 := le_antisymm (by
        have hle := Finset.single_le_sum hf hω; linarith) (hf ω hω)
      rw [hf0, Real.zero_rpow hp.ne', zero_mul]
    rw [hsum0]
    exact mul_nonneg (Real.rpow_nonneg hF_nn p) (Real.rpow_nonneg hG_nn q)
  · rcases hG_nn.eq_or_lt with hG0 | hG_pos
    · have hsum0 : ∑ ω ∈ S, f ω ^ p * g ω ^ q = 0 := by
        refine Finset.sum_eq_zero fun ω hω => ?_
        have hg0 : g ω = 0 := le_antisymm (by
          have hle := Finset.single_le_sum hg hω; linarith) (hg ω hω)
        rw [hg0, Real.zero_rpow hq.ne', mul_zero]
      rw [hsum0]
      exact mul_nonneg (Real.rpow_nonneg hF_nn p) (Real.rpow_nonneg hG_nn q)
    · let F : ℝ := ∑ ω ∈ S, f ω
      let G : ℝ := ∑ ω ∈ S, g ω
      have hdiv_le : ∑ ω ∈ S, (f ω / F) ^ p * (g ω / G) ^ q ≤ 1 := by
        calc ∑ ω ∈ S, (f ω / F) ^ p * (g ω / G) ^ q
            ≤ ∑ ω ∈ S, (p * (f ω / F) + q * (g ω / G)) :=
              Finset.sum_le_sum fun ω hω =>
                weighted_am_gm_two (div_nonneg (hf ω hω) hF_pos.le)
                  (div_nonneg (hg ω hω) hG_pos.le) hp hq hpq
          _ = p * ((∑ ω ∈ S, f ω) / F) + q * ((∑ ω ∈ S, g ω) / G) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                ← Finset.sum_div, ← Finset.sum_div]
          _ = 1 := by
              change p * (F / F) + q * (G / G) = 1
              rw [div_self hF_pos.ne', div_self hG_pos.ne', mul_one, mul_one, hpq]
      have hscale : ∑ ω ∈ S, f ω ^ p * g ω ^ q =
          (F ^ p * G ^ q) * ∑ ω ∈ S, (f ω / F) ^ p * (g ω / G) ^ q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω hω => ?_
        rw [Real.div_rpow (hf ω hω) hF_pos.le, Real.div_rpow (hg ω hω) hG_pos.le]
        have hFp : F ^ p ≠ 0 := (Real.rpow_pos_of_pos hF_pos p).ne'
        have hGq : G ^ q ≠ 0 := (Real.rpow_pos_of_pos hG_pos q).ne'
        change f ω ^ p * g ω ^ q = (F ^ p * G ^ q) * (f ω ^ p / F ^ p * (g ω ^ q / G ^ q))
        field_simp [hFp, hGq]
      rw [hscale]
      exact le_trans (mul_le_mul_of_nonneg_left hdiv_le
        (mul_nonneg (Real.rpow_nonneg hF_nn p) (Real.rpow_nonneg hG_nn q))) (mul_one _).le

/-- Auxiliary bivariate function `g(a, b, x) = a^x b^{1-x} + (1 - a)^x (1 - b)^{1-x}` from
`LLSW14` Lemma 9. -/
noncomputable def llswG (a b x : ℝ) : ℝ :=
  a ^ x * b ^ (1 - x) + (1 - a) ^ x * (1 - b) ^ (1 - x)

-- Monotonicity of `llswG a b x` in `(a, b)`: maximized at `a = 1 - δ, b = δ`.
private theorem llswG_le_at_delta {a b δ x : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ < 1 / 2)
    (hx0 : 0 < x) (hx1 : x < 1)
    (ha_lo : 1 - δ ≤ a) (ha_hi : a ≤ 1) (hb_lo : 0 ≤ b) (hb_hi : b ≤ δ) :
    llswG a b x ≤ llswG (1 - δ) δ x := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  -- Step 1: `llswG a b x ≤ llswG (1 - δ) b x` (antitone in `a ∈ [1 - δ, 1]`).
  have hstep1 : llswG a b x ≤ llswG (1 - δ) b x := by
    rcases hb_lo.eq_or_lt with rfl | hb_pos
    · simp only [llswG, Real.zero_rpow h1x_pos.ne', mul_zero, zero_add, sub_zero, Real.one_rpow,
        mul_one]
      exact Real.rpow_le_rpow (sub_nonneg.mpr ha_hi) (by linarith) hx0.le
    · have hanti : AntitoneOn (fun t : ℝ => llswG t b x) (Set.Icc (1 - δ) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc (1 - δ) 1) ?_ ?_ ?_
        · unfold llswG
          have hc1 : ContinuousOn (fun t : ℝ => t ^ x * b ^ (1 - x)) (Set.Icc (1 - δ) 1) :=
            (continuousOn_id.rpow_const fun _ _ => Or.inr hx0.le).mul continuousOn_const
          have hc2 : ContinuousOn (fun t : ℝ => (1 - t) ^ x * (1 - b) ^ (1 - x)) (Set.Icc (1 - δ) 1) :=
            ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr hx0.le).mul
              continuousOn_const
          exact hc1.add hc2
        · intro t ht
          rw [interior_Icc] at ht
          have ht0 : 0 < t := by linarith [ht.1]
          have h1t : 0 < 1 - t := sub_pos.mpr ht.2
          have hd1 : HasDerivAt (fun s : ℝ => s ^ x * b ^ (1 - x))
              ((x * t ^ (x - 1)) * b ^ (1 - x)) t := by
            have h := (hasDerivAt_id t).rpow_const (p := x) (Or.inl ht0.ne')
            simpa using h.mul_const (b ^ (1 - x))
          have hd2 : HasDerivAt (fun s : ℝ => (1 - s) ^ x * (1 - b) ^ (1 - x))
              ((-1 * x * (1 - t) ^ (x - 1)) * (1 - b) ^ (1 - x)) t := by
            have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
              (hasDerivAt_id t).const_sub 1
            have h := hsub.rpow_const (p := x) (Or.inl h1t.ne')
            exact h.mul_const ((1 - b) ^ (1 - x))
          have hadd : HasDerivAt (fun s : ℝ => llswG s b x)
              ((x * t ^ (x - 1)) * b ^ (1 - x) + (-1 * x * (1 - t) ^ (x - 1)) * (1 - b) ^ (1 - x)) t :=
            hd1.add hd2
          exact hadd.differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have ht0 : 0 < t := by linarith [ht.1]
          have h1t : 0 < 1 - t := sub_pos.mpr ht.2
          have h1b : 0 < 1 - b := by linarith
          have hd1 : HasDerivAt (fun s : ℝ => s ^ x * b ^ (1 - x))
              ((x * t ^ (x - 1)) * b ^ (1 - x)) t := by
            have h := (hasDerivAt_id t).rpow_const (p := x) (Or.inl ht0.ne')
            simpa using h.mul_const (b ^ (1 - x))
          have hd2 : HasDerivAt (fun s : ℝ => (1 - s) ^ x * (1 - b) ^ (1 - x))
              ((-1 * x * (1 - t) ^ (x - 1)) * (1 - b) ^ (1 - x)) t := by
            have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
              (hasDerivAt_id t).const_sub 1
            have h := hsub.rpow_const (p := x) (Or.inl h1t.ne')
            exact h.mul_const ((1 - b) ^ (1 - x))
          have hadd : HasDerivAt (fun s : ℝ => llswG s b x)
              ((x * t ^ (x - 1)) * b ^ (1 - x) + (-1 * x * (1 - t) ^ (x - 1)) * (1 - b) ^ (1 - x)) t :=
            hd1.add hd2
          rw [hadd.deriv]
          have hrew1 : t ^ (x - 1) * b ^ (1 - x) = (b / t) ^ (1 - x) := by
            rw [Real.div_rpow hb_pos.le ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le]
            have : -(1 - x) = x - 1 := by ring
            rw [this, mul_comm]
          have hrew2 : (1 - t) ^ (x - 1) * (1 - b) ^ (1 - x) = ((1 - b) / (1 - t)) ^ (1 - x) := by
            rw [Real.div_rpow h1b.le h1t.le, div_eq_mul_inv, ← Real.rpow_neg h1t.le]
            have : -(1 - x) = x - 1 := by ring
            rw [this, mul_comm]
          have hratio : b / t ≤ (1 - b) / (1 - t) := by
            have hlt1 : b / t ≤ 1 := (div_le_one ht0).mpr (by linarith [ht.1])
            have hgt1 : 1 ≤ (1 - b) / (1 - t) := (one_le_div h1t).mpr (by linarith [ht.1])
            linarith
          have hrpow_le : (b / t) ^ (1 - x) ≤ ((1 - b) / (1 - t)) ^ (1 - x) :=
            Real.rpow_le_rpow (div_nonneg hb_pos.le ht0.le) hratio h1x_pos.le
          have hcalc : x * t ^ (x - 1) * b ^ (1 - x) +
              (-1 * x * (1 - t) ^ (x - 1)) * (1 - b) ^ (1 - x) =
              x * ((b / t) ^ (1 - x) - ((1 - b) / (1 - t)) ^ (1 - x)) := by
            rw [← hrew1, ← hrew2]; ring
          rw [hcalc]
          exact mul_nonpos_of_nonneg_of_nonpos hx0.le (sub_nonpos.mpr hrpow_le)
      exact hanti ⟨le_rfl, by linarith⟩ ⟨ha_lo, ha_hi⟩ ha_lo
  -- Step 2: `llswG (1 - δ) b x ≤ llswG (1 - δ) δ x` (monotone in `b ∈ [0, δ]`).
  have hstep2 : llswG (1 - δ) b x ≤ llswG (1 - δ) δ x := by
    rcases hδ0.eq_or_lt with rfl | hδ_pos
    · have hb0 : b = 0 := le_antisymm hb_hi hb_lo
      subst hb0; exact le_rfl
    · have hmono : MonotoneOn (fun s : ℝ => llswG (1 - δ) s x) (Set.Icc 0 δ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) ?_ ?_ ?_
        · unfold llswG
          have hc1 : ContinuousOn (fun s : ℝ => (1 - δ) ^ x * s ^ (1 - x)) (Set.Icc 0 δ) :=
            continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr h1x_pos.le)
          have hc2 : ContinuousOn (fun s : ℝ => (1 - (1 - δ)) ^ x * (1 - s) ^ (1 - x)) (Set.Icc 0 δ) :=
            continuousOn_const.mul
              ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr h1x_pos.le)
          exact hc1.add hc2
        · intro s hs
          rw [interior_Icc] at hs
          have hs0 : 0 < s := hs.1
          have h1s : 0 < 1 - s := by linarith [hs.2]
          have hd1 : HasDerivAt (fun r : ℝ => (1 - δ) ^ x * r ^ (1 - x))
              ((1 - δ) ^ x * ((1 - x) * s ^ ((1 - x) - 1))) s := by
            have h := (hasDerivAt_id s).rpow_const (p := 1 - x) (Or.inl hs0.ne')
            simpa using h.const_mul ((1 - δ) ^ x)
          have hd2 : HasDerivAt (fun r : ℝ => (1 - (1 - δ)) ^ x * (1 - r) ^ (1 - x))
              ((1 - (1 - δ)) ^ x * (-1 * (1 - x) * (1 - s) ^ ((1 - x) - 1))) s := by
            have hsub : HasDerivAt (fun r : ℝ => 1 - r) (-1) s :=
              (hasDerivAt_id s).const_sub 1
            have h := hsub.rpow_const (p := 1 - x) (Or.inl h1s.ne')
            exact h.const_mul ((1 - (1 - δ)) ^ x)
          have hadd : HasDerivAt (fun r : ℝ => llswG (1 - δ) r x)
              ((1 - δ) ^ x * ((1 - x) * s ^ ((1 - x) - 1)) +
                (1 - (1 - δ)) ^ x * (-1 * (1 - x) * (1 - s) ^ ((1 - x) - 1))) s :=
            hd1.add hd2
          exact hadd.differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs0 : 0 < s := hs.1
          have h1s : 0 < 1 - s := by linarith [hs.2]
          have h1δ : 0 < 1 - δ := by linarith
          have hd1 : HasDerivAt (fun r : ℝ => (1 - δ) ^ x * r ^ (1 - x))
              ((1 - δ) ^ x * ((1 - x) * s ^ ((1 - x) - 1))) s := by
            have h := (hasDerivAt_id s).rpow_const (p := 1 - x) (Or.inl hs0.ne')
            simpa using h.const_mul ((1 - δ) ^ x)
          have hd2 : HasDerivAt (fun r : ℝ => (1 - (1 - δ)) ^ x * (1 - r) ^ (1 - x))
              ((1 - (1 - δ)) ^ x * (-1 * (1 - x) * (1 - s) ^ ((1 - x) - 1))) s := by
            have hsub : HasDerivAt (fun r : ℝ => 1 - r) (-1) s :=
              (hasDerivAt_id s).const_sub 1
            have h := hsub.rpow_const (p := 1 - x) (Or.inl h1s.ne')
            exact h.const_mul ((1 - (1 - δ)) ^ x)
          have hadd : HasDerivAt (fun r : ℝ => llswG (1 - δ) r x)
              ((1 - δ) ^ x * ((1 - x) * s ^ ((1 - x) - 1)) +
                (1 - (1 - δ)) ^ x * (-1 * (1 - x) * (1 - s) ^ ((1 - x) - 1))) s :=
            hd1.add hd2
          rw [hadd.deriv]
          have hrew1 : (1 - δ) ^ x * s ^ ((1 - x) - 1) = ((1 - δ) / s) ^ x := by
            rw [Real.div_rpow h1δ.le hs0.le, div_eq_mul_inv, ← Real.rpow_neg hs0.le]
            have : (1 - x) - 1 = -x := by ring
            rw [this]
          have hrew2 : (1 - (1 - δ)) ^ x * (1 - s) ^ ((1 - x) - 1) = (δ / (1 - s)) ^ x := by
            have h11 : 1 - (1 - δ) = δ := by ring
            rw [h11, Real.div_rpow hδ_pos.le h1s.le, div_eq_mul_inv, ← Real.rpow_neg h1s.le]
            have : (1 - x) - 1 = -x := by ring
            rw [this]
          have hratio : δ / (1 - s) ≤ (1 - δ) / s := by
            have hlt1 : δ / (1 - s) ≤ 1 := (div_le_one h1s).mpr (by linarith [hs.2])
            have hgt1 : 1 ≤ (1 - δ) / s := (one_le_div hs0).mpr (by linarith [hs.2])
            linarith
          have hrpow_le : (δ / (1 - s)) ^ x ≤ ((1 - δ) / s) ^ x :=
            Real.rpow_le_rpow (div_nonneg hδ_pos.le h1s.le) hratio hx0.le
          have hcalc : (1 - δ) ^ x * ((1 - x) * s ^ (1 - x - 1)) +
              (1 - (1 - δ)) ^ x * (-1 * (1 - x) * (1 - s) ^ (1 - x - 1)) =
              (1 - x) * (((1 - δ) / s) ^ x - (δ / (1 - s)) ^ x) := by
            rw [← hrew1, ← hrew2]; ring
          rw [hcalc]
          exact mul_nonneg h1x_pos.le (sub_nonneg.mpr hrpow_le)
      exact hmono ⟨hb_lo, hb_hi⟩ ⟨hδ_pos.le, le_rfl⟩ hb_hi
  exact le_trans hstep1 hstep2

-- Convexity bound (`LLSW14` Lemma 9): `1 - llswG (1 - δ) δ x ≥ (2 - 4 √(δ (1 - δ))) * x`.
private theorem one_sub_llswG_ge_linear {δ x : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hx0 : 0 < x) (hx_half : x ≤ 1 / 2) :
    (2 - 4 * Real.sqrt (δ * (1 - δ))) * x ≤ 1 - llswG (1 - δ) δ x := by
  have h1x_pos : 0 < 1 - x := by linarith
  rcases hδ0.eq_or_lt with rfl | hδ_pos
  · unfold llswG
    rw [sub_zero, sub_self, Real.zero_rpow h1x_pos.ne', Real.zero_rpow hx0.ne']
    simp only [mul_zero, zero_mul, add_zero, sub_zero, Real.sqrt_zero]
    linarith
  · have h1δ_pos : 0 < 1 - δ := by linarith
    let r : ℝ := (1 - δ) / δ
    have hr_pos : 0 < r := div_pos h1δ_pos hδ_pos
    have hr_inv : δ / (1 - δ) = r⁻¹ := by simp [r]
    have hrewrite : ∀ y : ℝ, llswG (1 - δ) δ y =
        δ * Real.exp (y * Real.log r) + (1 - δ) * Real.exp (y * (-Real.log r)) := by
      intro y
      unfold llswG
      have h11 : 1 - (1 - δ) = δ := by ring
      rw [h11]
      have hterm1 : (1 - δ) ^ y * δ ^ (1 - y) = δ * Real.exp (y * Real.log r) := by
        rw [Real.rpow_sub hδ_pos, Real.rpow_one]
        have hstep : (1 - δ) ^ y * (δ / δ ^ y) = δ * ((1 - δ) ^ y / δ ^ y) := by ring
        rw [hstep, ← Real.div_rpow h1δ_pos.le hδ_pos.le, Real.rpow_def_of_pos hr_pos]
        ring_nf
      have hterm2 : δ ^ y * (1 - δ) ^ (1 - y) = (1 - δ) * Real.exp (y * (-Real.log r)) := by
        rw [Real.rpow_sub h1δ_pos, Real.rpow_one]
        have hstep : δ ^ y * ((1 - δ) / (1 - δ) ^ y) = (1 - δ) * (δ ^ y / (1 - δ) ^ y) := by ring
        rw [hstep, ← Real.div_rpow hδ_pos.le h1δ_pos.le, hr_inv,
          Real.rpow_def_of_pos (inv_pos.mpr hr_pos), Real.log_inv]
        ring_nf
      rw [hterm1, hterm2]
    have hw1 : 0 ≤ 1 - 2 * x := by linarith
    have hw2 : 0 ≤ 2 * x := by linarith
    have hwsum : (1 - 2 * x) + 2 * x = 1 := by ring
    have hc1 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ ((1 / 2 : ℝ) * Real.log r))
      hw1 hw2 hwsum
    have hc2 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ ((1 / 2 : ℝ) * (-Real.log r)))
      hw1 hw2 hwsum
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero] at hc1 hc2
    have harg1 : 2 * x * (1 / 2 * Real.log r) = x * Real.log r := by ring
    have harg2 : 2 * x * (1 / 2 * -Real.log r) = x * -Real.log r := by ring
    rw [harg1] at hc1
    rw [harg2] at hc2
    have hcomb : llswG (1 - δ) δ x ≤
        (1 - 2 * x) * llswG (1 - δ) δ 0 + 2 * x * llswG (1 - δ) δ (1 / 2) := by
      rw [hrewrite x, hrewrite 0, hrewrite (1 / 2)]
      simp only [zero_mul, Real.exp_zero]
      nlinarith [mul_le_mul_of_nonneg_left hc1 hδ_pos.le,
        mul_le_mul_of_nonneg_left hc2 h1δ_pos.le]
    have hg0 : llswG (1 - δ) δ 0 = 1 := by
      unfold llswG
      simp [Real.rpow_zero, Real.rpow_one]
    have hghalf : llswG (1 - δ) δ (1 / 2) = 2 * Real.sqrt (δ * (1 - δ)) := by
      unfold llswG
      have h11 : 1 - (1 - δ) = δ := by ring
      have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [h11, h12, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul h1δ_pos.le, ← Real.sqrt_mul hδ_pos.le, mul_comm (1 - δ) δ]
      ring
    rw [hg0, hghalf] at hcomb
    linarith

/-- **`LLSW14` Lemma 9 (Distinguishing-Event Lower Bound):**
Let `A ⊆ Z` have size `t = |A| ≥ 2`, `v ∈ A`, `0 ≤ δ ≤ 1 / 2`, and `T : Ω → Prop` satisfy
`Pr_{P_v}[T] ≥ 1 - δ` and `Pr_{P_u}[T] ≤ δ` for all `u ∈ A \ {v}`. Then
`(2 - 4 √(δ (1 - δ))) / |A| ≤ ψ(A; P)`. -/
theorem lemma9_distinguishing_event_lb {Z Ω : Type*} [DecidableEq Z] [Fintype Ω]
    (P : Z → ProbDist Ω) {A : Finset Z} (ht : 2 ≤ A.card) {v : Z} (hv_mem : v ∈ A)
    (T : Ω → Prop) [DecidablePred T] {δ : ℝ} (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2)
    (hv : 1 - δ ≤ probEvent (P v) T)
    (hu : ∀ u ∈ A, u ≠ v → probEvent (P u) T ≤ δ) :
    (2 - 4 * Real.sqrt (δ * (1 - δ))) / (A.card : ℝ) ≤ hellingerVolSet P A := by
  rcases hδhalf.eq_or_lt with rfl | hδ_lt
  · have hsqrt : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have h0 : (2 - 4 * (1 / 2 : ℝ)) / (A.card : ℝ) = 0 := by ring
    rw [h0]
    exact hellingerVolSet_nonneg P ⟨v, hv_mem⟩
  · classical
    let t : ℝ := (A.card : ℝ)
    have ht_ge2 : (2 : ℝ) ≤ t := by dsimp only [t]; exact_mod_cast ht
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t - 1 := by linarith
    let x : ℝ := 1 / t
    have hx_pos : 0 < x := one_div_pos.mpr ht_pos
    have hx_half : x ≤ 1 / 2 := by
      dsimp only [x]
      exact one_div_le_one_div_of_le (by norm_num) ht_ge2
    have hx_lt1 : x < 1 := lt_of_le_of_lt hx_half (by norm_num)
    have h1x_eq : 1 - x = (t - 1) / t := by dsimp only [x]; field_simp [ht_pos.ne']
    let B : Finset Z := A.erase v
    have hB_card : B.card = A.card - 1 := Finset.card_erase_of_mem hv_mem
    have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
    have hB_cardR : (B.card : ℝ) = t - 1 := by
      rw [hB_card, Nat.cast_sub (by omega), Nat.cast_one]
    let q : Ω → ℝ := fun ω => arithMeanSet B (fun u => (P u).p ω)
    have hq_nn : ∀ ω, 0 ≤ q ω := fun ω => arithMeanSet_nonneg fun u _ => (P u).nonneg ω
    -- Pointwise AM–GM on `B = A.erase v`: `geomMeanSet A (P · ω) ≤ P_v(ω)^x * q(ω)^{1-x}`.
    have hpt : ∀ ω : Ω, geomMeanSet A (fun u => (P u).p ω) ≤ (P v).p ω ^ x * q ω ^ (1 - x) := by
      intro ω
      unfold geomMeanSet
      have hprod_split : ∏ u ∈ A, (P u).p ω = (P v).p ω * ∏ u ∈ B, (P u).p ω :=
        (Finset.mul_prod_erase A (fun u => (P u).p ω) hv_mem).symm
      rw [hprod_split, Real.mul_rpow ((P v).nonneg ω) (Finset.prod_nonneg fun u _ => (P u).nonneg ω)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ((P v).nonneg ω) _)
      have hprodB_nn : 0 ≤ ∏ u ∈ B, (P u).p ω := Finset.prod_nonneg fun u _ => (P u).nonneg ω
      have hamgm : geomMeanSet B (fun u => (P u).p ω) ≤ q ω :=
        geomMeanSet_le_arithMeanSet hB_ne fun u _ => (P u).nonneg ω
      have hexp : (1 / (B.card : ℝ)) * (1 - x) = 1 / t := by
        rw [hB_cardR, h1x_eq]; field_simp [ht_pos.ne', ht1_pos.ne']
      calc (∏ u ∈ B, (P u).p ω) ^ (1 / t)
          = ((∏ u ∈ B, (P u).p ω) ^ (1 / (B.card : ℝ))) ^ (1 - x) := by
            rw [← Real.rpow_mul hprodB_nn, hexp]
        _ ≤ q ω ^ (1 - x) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hprodB_nn _) hamgm (sub_pos.mpr hx_lt1).le
    -- Split `Ω` into `sT = {ω | T ω}` and `sTc = {ω | ¬ T ω}` and apply Hölder on each.
    let sT : Finset Ω := Finset.univ.filter T
    let sTc : Finset Ω := Finset.univ.filter (fun ω => ¬ T ω)
    have hdisjT : Disjoint sT sTc := by
      rw [Finset.disjoint_filter]; intro ω _ h1 h2; exact h2 h1
    have hunionT : sT ∪ sTc = Finset.univ := by
      ext ω; simp [sT, sTc, em]
    let a : ℝ := ∑ ω ∈ sT, (P v).p ω
    let b : ℝ := ∑ ω ∈ sT, q ω
    have ha_eq : a = probEvent (P v) T := by
      unfold a probEvent sT
      rw [Finset.sum_filter]
    have hb_eq : b = (∑ u ∈ B, probEvent (P u) T) / (t - 1) := by
      unfold b q arithMeanSet
      rw [hB_cardR, ← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      unfold probEvent sT
      rw [Finset.sum_filter]
    have ha_lo : 1 - δ ≤ a := ha_eq ▸ hv
    have ha_hi : a ≤ 1 := ha_eq ▸ probEvent_le_one (P v) T
    have hb_lo : 0 ≤ b := Finset.sum_nonneg fun ω _ => hq_nn ω
    have hb_hi : b ≤ δ := by
      rw [hb_eq]
      have hsum_le : ∑ u ∈ B, probEvent (P u) T ≤ (B.card : ℝ) * δ := by
        calc ∑ u ∈ B, probEvent (P u) T
            ≤ ∑ _u ∈ B, δ := Finset.sum_le_sum fun u huB =>
              hu u (Finset.mem_of_mem_erase huB) (Finset.ne_of_mem_erase huB)
          _ = (B.card : ℝ) * δ := by simp
      rw [hB_cardR] at hsum_le
      exact (div_le_iff₀ ht1_pos).mpr (by linarith)
    have ha_compl : ∑ ω ∈ sTc, (P v).p ω = 1 - a := by
      have htot : (∑ ω ∈ sT, (P v).p ω) + (∑ ω ∈ sTc, (P v).p ω) = 1 := by
        rw [← Finset.sum_union hdisjT, hunionT, (P v).sum_one]
      linarith
    have hb_compl : ∑ ω ∈ sTc, q ω = 1 - b := by
      have hq_sum : ∑ ω : Ω, q ω = 1 := by
        unfold q arithMeanSet
        rw [← Finset.sum_div, Finset.sum_comm]
        have h1 : ∑ u ∈ B, ∑ ω : Ω, (P u).p ω = (B.card : ℝ) := by
          calc ∑ u ∈ B, ∑ ω : Ω, (P u).p ω = ∑ _u ∈ B, (1 : ℝ) :=
                Finset.sum_congr rfl fun u _ => (P u).sum_one
            _ = (B.card : ℝ) := by simp
        rw [h1, hB_cardR, div_self ht1_pos.ne']
      have htot : (∑ ω ∈ sT, q ω) + (∑ ω ∈ sTc, q ω) = 1 := by
        rw [← Finset.sum_union hdisjT, hunionT, hq_sum]
      linarith
    have hhold1 := holder_rpow_sum sT (P v).p q (fun ω _ => (P v).nonneg ω)
      (fun ω _ => hq_nn ω) hx_pos (sub_pos.mpr hx_lt1) (by ring)
    have hhold2 := holder_rpow_sum sTc (P v).p q (fun ω _ => (P v).nonneg ω)
      (fun ω _ => hq_nn ω) hx_pos (sub_pos.mpr hx_lt1) (by ring)
    rw [ha_compl, hb_compl] at hhold2
    have hsum_le_G : ∑ ω : Ω, geomMeanSet A (fun u => (P u).p ω) ≤ llswG a b x := by
      calc ∑ ω : Ω, geomMeanSet A (fun u => (P u).p ω)
          ≤ ∑ ω : Ω, (P v).p ω ^ x * q ω ^ (1 - x) := Finset.sum_le_sum fun ω _ => hpt ω
        _ = (∑ ω ∈ sT, (P v).p ω ^ x * q ω ^ (1 - x)) +
            (∑ ω ∈ sTc, (P v).p ω ^ x * q ω ^ (1 - x)) := by
            rw [← Finset.sum_union hdisjT, hunionT]
        _ ≤ llswG a b x := by unfold llswG; linarith
    have hG_le := llswG_le_at_delta hδ0 hδ_lt hx_pos hx_lt1 ha_lo ha_hi hb_lo hb_hi
    have hlin := one_sub_llswG_ge_linear hδ0 hδ_lt.le hx_pos hx_half
    have hrew : (2 - 4 * Real.sqrt (δ * (1 - δ))) / t =
        (2 - 4 * Real.sqrt (δ * (1 - δ))) * x := by
      dsimp only [x]; ring
    unfold hellingerVolSet
    rw [hrew]
    linarith

/-- Guard necessity witness 1: `Lemma 9` fails when `|A| = 1` (at `δ = 0`, `ψ({v}) = 0 < 2`). -/
theorem lemma9_fails_at_card_one :
    let P : Unit → ProbDist Bool := fun _ => diracProbDist true
    (1 - (0 : ℝ) ≤ probEvent (P ()) (fun b => b = true)) ∧
    (∀ u ∈ ({()} : Finset Unit), u ≠ () → probEvent (P u) (fun b => b = true) ≤ 0) ∧
    hellingerVolSet P ({()} : Finset Unit) <
      (2 - 4 * Real.sqrt ((0 : ℝ) * (1 - 0))) / (({()} : Finset Unit).card : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [probEvent, diracProbDist]
  · intro u hu hne
    exact absurd (Finset.mem_singleton.mp hu) hne
  · rw [hellingerVolSet_singleton]
    norm_num

/-- Guard necessity witness 2: `Lemma 9` fails when `δ > 1 / 2` (at `|A| = 2`, `δ = 3 / 4`,
identical fair coins satisfy `Pr[T] = 1/2 ∈ [1 - δ, δ]`, yet `ψ(A) = 0 < (2 - √3) / 2`). -/
theorem lemma9_fails_above_half :
    let P : Bool → ProbDist Bool := fun _ => unifProbDist Bool
    (1 - (3 / 4 : ℝ) ≤ probEvent (P true) (fun b => b = true)) ∧
    (∀ u ∈ (Finset.univ : Finset Bool), u ≠ true →
      probEvent (P u) (fun b => b = true) ≤ 3 / 4) ∧
    hellingerVolSet P (Finset.univ : Finset Bool) <
      (2 - 4 * Real.sqrt ((3 / 4 : ℝ) * (1 - 3 / 4))) / ((Finset.univ : Finset Bool).card : ℝ) := by
  have hprob : probEvent (unifProbDist Bool) (fun b => b = true) = 1 / 2 := by
    simp [probEvent, unifProbDist]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only; rw [hprob]; norm_num
  · intro u _ _; dsimp only; rw [hprob]; norm_num
  · have hvol0 : hellingerVolSet (fun _ : Bool => unifProbDist Bool) Finset.univ = 0 := by
      unfold hellingerVolSet geomMeanSet unifProbDist
      simp only [Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, Finset.prod_const,
        Fintype.sum_bool]
      have hsq : ((2 : ℝ)⁻¹ ^ 2) ^ ((1 : ℝ) / 2) = (2 : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [hsq]
      norm_num
    rw [hvol0]
    have hlt : 4 * Real.sqrt ((3 / 4 : ℝ) * (1 - 3 / 4)) < 2 := by
      have hsq_lt : (4 * Real.sqrt ((3 / 4 : ℝ) * (1 - 3 / 4))) ^ 2 < 2 ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg ((3 / 4 : ℝ) * (1 - 3 / 4))]
    have hcard : ((Finset.univ : Finset Bool).card : ℝ) = 2 := by simp
    rw [hcard]
    linarith

end Lemma9Distinguishing

end PNP.LLSW14HellingerVolumeCore
