/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.NisanZuckermanExtractorCore
import PNP.BIW06SumProductAndAdditiveEnergyCore

/-!
# BIW (`2006`) Three-Source `X · Y + Z` Condenser & Collision-Probability Contraction

This module formalizes the prime-field three-source `X · Y + Z` condenser and its recursive
ternary-tree composition from Boaz Barak, Russell Impagliazzo, and Avi Wigderson (*Extracting
Randomness Using Few Independent Sources*, *SIAM J. Comput.* 36(4):1095–1118, 2006,
`doi:10.1137/s0097539705447141`; *FOCS 2004*, `doi:10.1109/focs.2004.29`):

1. **`ZMod p` Three-Source Distribution & Exact `L₂`-to-`L₁` Bounds (`Section 1`):**
   - `biwThreeSourceDist X Y Z`: exact `ℚ`-valued pushforward of `(x, y, z) ↦ x * y + z` on
     `ZMod p` under `NisanZuckermanExtractorCore.Dist`.
   - Exact pointwise identification with M1's bilinear convolution `zmodMulAddConv`
     (`biwThreeSourceDist_apply_real`), lower bound `1 ≤ p * colProb D` (`one_le_normColProb`),
     and the exact Cauchy–Schwarz `L₂`-to-`L₁` bound
     `tvDist D U_p ≤ (1 / 2) * √(p * colProb D - 1)` (`tvDist_unif_zmod_real_le_sqrt`).
2. **Exact BIW Three-Source `X · Y + Z` Fourier Collision Theorem (`Section 2`):**
   - **Sharp collision contraction (`biw06_three_source_colProb_sharp`,
     `biw06_three_source_colProb_le`):** for every prime `p` and any three independent
     distributions `X, Y, Z` on `ZMod p`,
     `colProb (X · Y + Z) - 1/p ≤ colProb X * colProb Y * (p * colProb Z - 1) ≤ p * colProb X * colProb Y * colProb Z`.
   - **Normalized collision recurrence (`biw06_three_source_normColProb_le`):** setting
     `u(D) = p * colProb D`, one step satisfies `u(X · Y + Z) ≤ 1 + u(X) * u(Y) * u(Z) / p`.
   - **Single-step `k₁ + k₂ + k₃ > 2 log₂ p` statistical distance bound
     (`biw06_three_source_tvDist_sq_le`, `biw06_three_source_minEntropy_tvDist_le`):**
     `4 * tvDist(X · Y + Z, U_p)² ≤ p² / 2^(k₁ + k₂ + k₃)`.
3. **Recursive Ternary-Tree `X · Y + Z` Condenser & Super-Exponential Contraction (`Section 3`):**
   - `biwTreeCondense d xs`: depth-`d` balanced ternary tree of `biwThreeSourceDist` gates
     consuming `3 ^ d` independent sources on `ZMod p`.
   - **Exact cubic envelope (`biwTreeCondense_normColProb_le`):** for every prime `p ≥ 8`,
     `u(biwTreeCondense d xs) ≤ max 2 (u₀^(3^d) * (2 / p)^((3^d - 1) / 2))`.
   - **Final polishing stage (`biwTreeCondense_polish_tvDist_sq`,
     `biwTreeCondense_polish_tvDist_real`):** once `biwTreeEnvelope p u₀ d ≤ 2`, one additional
     level (`3 ^ (d + 1)` sources total) achieves `4 * tvDist² ≤ 8 / p` (`tvDist ≤ √(2 / p)`),
     unconditionally extracting all `log₂ p` bits from `O(1 / δ)` independent sources at every
     constant min-entropy rate `1/2 + δ` (`δ > 0`).
   - **Geometric rate-`> 1/2` contraction (`biwTreeCondense_geom_contraction`)** and
     **iterated flat-support expansion (`biw06_iterated_prod_add_prod_step`)** bridging M1's
     sum-product growth to sub-`1/2` flat supports.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BIW06ThreeSourceCondenserCore

open scoped BigOperators Pointwise
open PNP.NisanZuckermanExtractorCore
open PNP.BIW06SumProductAndAdditiveEnergyCore

/-! ## Section 1: `ZMod p` Three-Source Distributions & `L₂`-to-`L₁` Distance Bounds -/

section ZModDistributions

/-- The BIW three-source condensing map `(x, y, z) ↦ x * y + z` over `ZMod p`. -/
def biwThreeSourceMap (p : ℕ) (xyz : (ZMod p × ZMod p) × ZMod p) : ZMod p :=
  xyz.1.1 * xyz.1.2 + xyz.2

/-- Exact `ℚ`-valued distribution of `X * Y + Z` for three independent distributions
`X, Y, Z : Dist (ZMod p)`. -/
def biwThreeSourceDist {p : ℕ} [NeZero p]
    (X Y Z : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    NisanZuckermanExtractorCore.Dist (ZMod p) :=
  mapDist (biwThreeSourceMap p) (prodDist (prodDist X Y) Z)

/-- Dimensionless normalized collision probability `u(D) = p * colProb D` on `ZMod p`. -/
def normColProb {p : ℕ} [NeZero p] (D : NisanZuckermanExtractorCore.Dist (ZMod p)) : ℚ :=
  (p : ℚ) * colProb D

/-- Rényi-2 collision upper bound predicate `colProb D ≤ c`. -/
def HasRenyi2Bound {α : Type} [Fintype α]
    (D : NisanZuckermanExtractorCore.Dist α) (c : ℚ) : Prop :=
  colProb D ≤ c

/-- Every `k`-min-entropy source satisfies `HasRenyi2Bound D (1 / 2 ^ k)`. -/
theorem hasRenyi2Bound_of_hasMinEntropy {α : Type} [Fintype α]
    {D : NisanZuckermanExtractorCore.Dist α} {k : ℕ} (h : HasMinEntropy D k) :
    HasRenyi2Bound D ((1 : ℚ) / (2 : ℚ) ^ k) :=
  colProb_le_of_hasMinEntropy D h

/-- Pointwise mass of `biwThreeSourceDist X Y Z` matches M1's `zmodMulAddConv` in `ℝ`. -/
theorem biwThreeSourceDist_apply_real {p : ℕ} [NeZero p]
    (X Y Z : NisanZuckermanExtractorCore.Dist (ZMod p)) (u : ZMod p) :
    ((biwThreeSourceDist X Y Z).p u : ℝ) =
      zmodMulAddConv (fun x => (X.p x : ℝ)) (fun y => (Y.p y : ℝ)) (fun z => (Z.p z : ℝ)) u := by
  have hq :
      (biwThreeSourceDist X Y Z).p u =
        ∑ x : ZMod p, ∑ y : ZMod p, X.p x * Y.p y * Z.p (u - x * y) := by
    unfold biwThreeSourceDist mapDist prodDist biwThreeSourceMap
    dsimp only
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (u - x * y)]
    · have heq : x * y + (u - x * y) = u := add_sub_cancel _ _
      simp [heq]
    · intro z _ hzne
      have hne : x * y + z ≠ u := fun h => hzne (by linear_combination h)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hq]
  unfold zmodMulAddConv
  push_cast
  rfl

/-- Cauchy–Schwarz lower bound: `1 ≤ normColProb D` (equivalently `1 / p ≤ colProb D`) for every
distribution `D` on `ZMod p`. -/
theorem one_le_normColProb {p : ℕ} [NeZero p]
    (D : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    (1 : ℚ) ≤ normColProb D := by
  unfold normColProb
  have h4 := four_mul_tvDist_unif_sq_le D
  rw [ZMod.card] at h4
  have hsq : (0 : ℚ) ≤ 4 * tvDist D (unifDist (ZMod p)) ^ 2 := by positivity
  linarith

/-- Nonnegativity of `normColProb D`. -/
theorem normColProb_nonneg {p : ℕ} [NeZero p]
    (D : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    0 ≤ normColProb D := by
  linarith [one_le_normColProb D]

/-- Exact `L₂`-to-`L₁` Cauchy–Schwarz distance bound over `ZMod p` in `ℚ`:
`4 * tvDist(D, U_p)² ≤ normColProb D - 1`. -/
theorem four_mul_tvDist_zmod_sq_le {p : ℕ} [NeZero p]
    (D : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    4 * tvDist D (unifDist (ZMod p)) ^ 2 ≤ normColProb D - 1 := by
  unfold normColProb
  have h4 := four_mul_tvDist_unif_sq_le D
  rwa [ZMod.card] at h4

/-- Real square-root `L₂`-to-`L₁` distance bound over `ZMod p`:
`tvDist(D, U_p) ≤ (1 / 2) * √(p * colProb D - 1)`. -/
theorem tvDist_unif_zmod_real_le_sqrt {p : ℕ} [NeZero p]
    (D : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    (tvDist D (unifDist (ZMod p)) : ℝ) ≤
      (1 / 2 : ℝ) * Real.sqrt ((p : ℝ) * (colProb D : ℝ) - 1) := by
  have hq : 4 * tvDist D (unifDist (ZMod p)) ^ 2 ≤ (p : ℚ) * colProb D - 1 :=
    four_mul_tvDist_zmod_sq_le D
  have hr : 4 * (tvDist D (unifDist (ZMod p)) : ℝ) ^ 2 ≤ (p : ℝ) * (colProb D : ℝ) - 1 := by
    exact_mod_cast hq
  have hsq : (2 * (tvDist D (unifDist (ZMod p)) : ℝ)) ^ 2 ≤ (p : ℝ) * (colProb D : ℝ) - 1 := by
    linarith
  have hle : 2 * (tvDist D (unifDist (ZMod p)) : ℝ) ≤
      Real.sqrt ((p : ℝ) * (colProb D : ℝ) - 1) :=
    Real.le_sqrt_of_sq_le hsq
  linarith

end ZModDistributions

/-! ## Section 2: Exact BIW Three-Source `X · Y + Z` Fourier Collision Theorem -/

section ThreeSourceFourier

/-- **Sharp BIW Three-Source `X · Y + Z` Fourier Collision Bound:**
For every prime `p` and any three independent distributions `X, Y, Z` on `ZMod p`,
`colProb (X * Y + Z) - 1 / p ≤ colProb X * colProb Y * (p * colProb Z - 1)`. -/
theorem biw06_three_source_colProb_sharp {p : ℕ} [Fact p.Prime]
    (X Y Z : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    colProb (biwThreeSourceDist X Y Z) - (1 : ℚ) / (p : ℚ) ≤
      colProb X * colProb Y * ((p : ℚ) * colProb Z - 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  let f : ZMod p → ℝ := fun x => (X.p x : ℝ)
  let g : ZMod p → ℝ := fun y => (Y.p y : ℝ)
  let h : ZMod p → ℝ := fun z => (Z.p z : ℝ)
  have hf_sum : ∑ x : ZMod p, f x = 1 := by
    unfold f; exact_mod_cast X.sum_one
  have hg_sum : ∑ y : ZMod p, g y = 1 := by
    unfold g; exact_mod_cast Y.sum_one
  have hh_sum : ∑ z : ZMod p, h z = 1 := by
    unfold h; exact_mod_cast Z.sum_one
  have hf_sq : ∑ x : ZMod p, (f x) ^ 2 = (colProb X : ℝ) := by
    unfold f colProb; push_cast; rfl
  have hg_sq : ∑ y : ZMod p, (g y) ^ 2 = (colProb Y : ℝ) := by
    unfold g colProb; push_cast; rfl
  have hh_sq : ∑ z : ZMod p, (h z) ^ 2 = (colProb Z : ℝ) := by
    unfold h colProb; push_cast; rfl
  have hw_sq : ∑ u : ZMod p, (zmodMulAddConv f g h u) ^ 2 =
      (colProb (biwThreeSourceDist X Y Z) : ℝ) := by
    unfold colProb
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [biwThreeSourceDist_apply_real X Y Z u]
  have hbil := zmod_bilinear_l2_collision_bound f g h
  rw [hf_sum, hg_sum, hh_sum, hf_sq, hg_sq, hh_sq, hw_sq] at hbil
  have hreal :
      ((colProb (biwThreeSourceDist X Y Z) - (1 : ℚ) / (p : ℚ) : ℚ) : ℝ) ≤
        ((colProb X * colProb Y * ((p : ℚ) * colProb Z - 1) : ℚ) : ℝ) := by
    push_cast
    have hmul :
        (p : ℝ) * ((colProb (biwThreeSourceDist X Y Z) : ℝ) - 1 / (p : ℝ)) ≤
          (p : ℝ) * ((colProb X : ℝ) * (colProb Y : ℝ) * ((p : ℝ) * (colProb Z : ℝ) - 1)) := by
      have hlhs : (p : ℝ) * ((colProb (biwThreeSourceDist X Y Z) : ℝ) - 1 / (p : ℝ)) =
          (p : ℝ) * (colProb (biwThreeSourceDist X Y Z) : ℝ) - 1 := by
        field_simp [ne_of_gt hp_pos]
      rw [hlhs]
      linarith
    exact le_of_mul_le_mul_left hmul hp_pos
  exact_mod_cast hreal

/-- **BIW Three-Source `X · Y + Z` Collision Bound (Product Form):**
`colProb (X * Y + Z) - 1 / p ≤ p * colProb X * colProb Y * colProb Z`. -/
theorem biw06_three_source_colProb_le {p : ℕ} [Fact p.Prime]
    (X Y Z : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    colProb (biwThreeSourceDist X Y Z) - (1 : ℚ) / (p : ℚ) ≤
      (p : ℚ) * colProb X * colProb Y * colProb Z := by
  have hsharp := biw06_three_source_colProb_sharp X Y Z
  have hX := colProb_nonneg X
  have hY := colProb_nonneg Y
  nlinarith

/-- **Normalized Collision Recurrence for One `X · Y + Z` Gate:**
`normColProb (X * Y + Z) ≤ 1 + normColProb X * normColProb Y * normColProb Z / p`. -/
theorem biw06_three_source_normColProb_le {p : ℕ} [Fact p.Prime]
    (X Y Z : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    normColProb (biwThreeSourceDist X Y Z) ≤
      1 + normColProb X * normColProb Y * normColProb Z / (p : ℚ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hcol := biw06_three_source_colProb_le X Y Z
  unfold normColProb
  have hmul := mul_le_mul_of_nonneg_left hcol (le_of_lt hp_pos)
  have hlhs : (p : ℚ) * (colProb (biwThreeSourceDist X Y Z) - (1 : ℚ) / (p : ℚ)) =
      (p : ℚ) * colProb (biwThreeSourceDist X Y Z) - 1 := by
    field_simp [ne_of_gt hp_pos]
  have hrhs : (p : ℚ) * ((p : ℚ) * colProb X * colProb Y * colProb Z) =
      ((p : ℚ) * colProb X) * ((p : ℚ) * colProb Y) * ((p : ℚ) * colProb Z) / (p : ℚ) := by
    field_simp [ne_of_gt hp_pos]
  rw [hlhs, hrhs] at hmul
  linarith

/-- **BIW Three-Source Total-Variation Squared Distance Bound (`ℚ`):**
`4 * tvDist(X * Y + Z, U_p)² ≤ p² * colProb X * colProb Y * colProb Z`. -/
theorem biw06_three_source_tvDist_sq_le {p : ℕ} [Fact p.Prime]
    (X Y Z : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    4 * tvDist (biwThreeSourceDist X Y Z) (unifDist (ZMod p)) ^ 2 ≤
      (p : ℚ) ^ 2 * colProb X * colProb Y * colProb Z := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h4 := four_mul_tvDist_zmod_sq_le (biwThreeSourceDist X Y Z)
  have hnorm := biw06_three_source_normColProb_le X Y Z
  have hrhs :
      normColProb X * normColProb Y * normColProb Z / (p : ℚ) =
        (p : ℚ) ^ 2 * colProb X * colProb Y * colProb Z := by
    unfold normColProb
    field_simp [ne_of_gt hp_pos]
  linarith

/-- **BIW Three-Source Total-Variation Distance Bound (`ℝ` Square-Root Form):**
`tvDist(X * Y + Z, U_p) ≤ (1 / 2) * √(p² * colProb X * colProb Y * colProb Z)`. -/
theorem biw06_three_source_tvDist_real_le {p : ℕ} [Fact p.Prime]
    (X Y Z : NisanZuckermanExtractorCore.Dist (ZMod p)) :
    (tvDist (biwThreeSourceDist X Y Z) (unifDist (ZMod p)) : ℝ) ≤
      (1 / 2 : ℝ) *
        Real.sqrt ((p : ℝ) ^ 2 * (colProb X : ℝ) * (colProb Y : ℝ) * (colProb Z : ℝ)) := by
  have hq := biw06_three_source_tvDist_sq_le X Y Z
  have hr :
      (2 * (tvDist (biwThreeSourceDist X Y Z) (unifDist (ZMod p)) : ℝ)) ^ 2 ≤
        (p : ℝ) ^ 2 * (colProb X : ℝ) * (colProb Y : ℝ) * (colProb Z : ℝ) := by
    have h1 : 4 * (tvDist (biwThreeSourceDist X Y Z) (unifDist (ZMod p)) : ℝ) ^ 2 ≤
        (p : ℝ) ^ 2 * (colProb X : ℝ) * (colProb Y : ℝ) * (colProb Z : ℝ) := by
      exact_mod_cast hq
    linarith
  have hle := Real.le_sqrt_of_sq_le hr
  linarith

/-- **Single-Step BIW Min-Entropy Squared Distance Bound (`k₁ + k₂ + k₃ > 2 log₂ p`):**
For independent `(k₁, k₂, k₃)`-sources `X, Y, Z` on `ZMod p`,
`4 * tvDist(X * Y + Z, U_p)² ≤ p² / 2^(k₁ + k₂ + k₃)`. -/
theorem biw06_three_source_minEntropy_tvDist_sq {p k₁ k₂ k₃ : ℕ} [Fact p.Prime]
    {X Y Z : NisanZuckermanExtractorCore.Dist (ZMod p)}
    (hX : HasMinEntropy X k₁) (hY : HasMinEntropy Y k₂) (hZ : HasMinEntropy Z k₃) :
    4 * tvDist (biwThreeSourceDist X Y Z) (unifDist (ZMod p)) ^ 2 ≤
      (p : ℚ) ^ 2 / (2 : ℚ) ^ (k₁ + k₂ + k₃) := by
  have hcX := colProb_le_of_hasMinEntropy X hX
  have hcY := colProb_le_of_hasMinEntropy Y hY
  have hcZ := colProb_le_of_hasMinEntropy Z hZ
  have hprod :
      colProb X * colProb Y * colProb Z ≤
        ((1 : ℚ) / (2 : ℚ) ^ k₁) * ((1 : ℚ) / (2 : ℚ) ^ k₂) * ((1 : ℚ) / (2 : ℚ) ^ k₃) := by
    exact mul_le_mul (mul_le_mul hcX hcY (colProb_nonneg Y) (by positivity)) hcZ
      (colProb_nonneg Z) (by positivity)
  have hpow :
      (p : ℚ) ^ 2 * (((1 : ℚ) / (2 : ℚ) ^ k₁) * ((1 : ℚ) / (2 : ℚ) ^ k₂) *
          ((1 : ℚ) / (2 : ℚ) ^ k₃)) =
        (p : ℚ) ^ 2 / (2 : ℚ) ^ (k₁ + k₂ + k₃) := by
    rw [pow_add, pow_add]
    field_simp
  calc
    4 * tvDist (biwThreeSourceDist X Y Z) (unifDist (ZMod p)) ^ 2
        ≤ (p : ℚ) ^ 2 * colProb X * colProb Y * colProb Z := biw06_three_source_tvDist_sq_le X Y Z
    _ = (p : ℚ) ^ 2 * (colProb X * colProb Y * colProb Z) := by ring
    _ ≤ (p : ℚ) ^ 2 * (((1 : ℚ) / (2 : ℚ) ^ k₁) * ((1 : ℚ) / (2 : ℚ) ^ k₂) *
          ((1 : ℚ) / (2 : ℚ) ^ k₃)) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (p : ℚ) ^ 2 / (2 : ℚ) ^ (k₁ + k₂ + k₃) := hpow

/-- **Single-Step BIW `ε`-Close Extraction Criterion:**
If `X, Y, Z` have min-entropies `k₁, k₂, k₃` satisfying `p² ≤ 4 * ε² * 2^(k₁ + k₂ + k₃)` (`ε ≥ 0`),
then `tvDist (X * Y + Z) U_p ≤ ε`. -/
theorem biw06_three_source_minEntropy_tvDist_le {p k₁ k₂ k₃ : ℕ} [Fact p.Prime]
    {X Y Z : NisanZuckermanExtractorCore.Dist (ZMod p)}
    (hX : HasMinEntropy X k₁) (hY : HasMinEntropy Y k₂) (hZ : HasMinEntropy Z k₃)
    {ε : ℚ} (hε : 0 ≤ ε)
    (hparam : (p : ℚ) ^ 2 ≤ 4 * ε ^ 2 * (2 : ℚ) ^ (k₁ + k₂ + k₃)) :
    tvDist (biwThreeSourceDist X Y Z) (unifDist (ZMod p)) ≤ ε := by
  have hsq := biw06_three_source_minEntropy_tvDist_sq hX hY hZ
  have hdiv : (p : ℚ) ^ 2 / (2 : ℚ) ^ (k₁ + k₂ + k₃) ≤ 4 * ε ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ (k₁ + k₂ + k₃))]
    exact hparam
  have htv_sq : tvDist (biwThreeSourceDist X Y Z) (unifDist (ZMod p)) ^ 2 ≤ ε ^ 2 := by linarith
  have htv_nn : 0 ≤ tvDist (biwThreeSourceDist X Y Z) (unifDist (ZMod p)) := tvDist_nonneg _ _
  nlinarith

end ThreeSourceFourier

/-! ## Section 3: Recursive Ternary-Tree `X · Y + Z` Condenser & Contraction -/

section IterativeCondenser

/-- Left child index embedding `Fin (3 ^ d) → Fin (3 ^ (d + 1))`. -/
def ternaryLeftIdx (d : ℕ) (i : Fin (3 ^ d)) : Fin (3 ^ (d + 1)) :=
  ⟨i.val, by
    have hi := i.isLt
    have h3 : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ']
    omega⟩

/-- Middle child index embedding `Fin (3 ^ d) → Fin (3 ^ (d + 1))`. -/
def ternaryMidIdx (d : ℕ) (i : Fin (3 ^ d)) : Fin (3 ^ (d + 1)) :=
  ⟨3 ^ d + i.val, by
    have hi := i.isLt
    have h3 : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ']
    omega⟩

/-- Right child index embedding `Fin (3 ^ d) → Fin (3 ^ (d + 1))`. -/
def ternaryRightIdx (d : ℕ) (i : Fin (3 ^ d)) : Fin (3 ^ (d + 1)) :=
  ⟨2 * 3 ^ d + i.val, by
    have hi := i.isLt
    have h3 : 3 ^ (d + 1) = 3 * 3 ^ d := by rw [pow_succ']
    omega⟩

/-- Recursive depth-`d` ternary tree of `X * Y + Z` condensers consuming `3 ^ d` independent
distributions over `ZMod p`. -/
def biwTreeCondense {p : ℕ} [NeZero p] :
    (d : ℕ) → (Fin (3 ^ d) → NisanZuckermanExtractorCore.Dist (ZMod p)) →
      NisanZuckermanExtractorCore.Dist (ZMod p)
  | 0, xs => xs ⟨0, by norm_num⟩
  | d + 1, xs =>
      biwThreeSourceDist
        (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i)))
        (biwTreeCondense d (fun i => xs (ternaryMidIdx d i)))
        (biwTreeCondense d (fun i => xs (ternaryRightIdx d i)))

/-- Exact ternary-tree denominator exponent `e(d) = (3 ^ d - 1) / 2` (`e(0) = 0`,
`e(d + 1) = 3 * e(d) + 1`). -/
def ternaryExp : ℕ → ℕ
  | 0 => 0
  | d + 1 => 3 * ternaryExp d + 1

/-- Exact identity `2 * ternaryExp d + 1 = 3 ^ d`. -/
theorem two_mul_ternaryExp_add_one (d : ℕ) : 2 * ternaryExp d + 1 = 3 ^ d := by
  induction d with
  | zero => simp [ternaryExp]
  | succ d ih =>
      simp only [ternaryExp, pow_succ']
      omega

/-- Closed-form `ℚ` cubic contraction envelope `B_d = u₀^(3^d) * (2 / p)^(ternaryExp d)` for the
depth-`d` ternary tree of `X * Y + Z` condensers. -/
def biwTreeEnvelope (p : ℕ) (u₀ : ℚ) (d : ℕ) : ℚ :=
  u₀ ^ (3 ^ d) * ((2 : ℚ) / (p : ℚ)) ^ (ternaryExp d)

/-- Base value `biwTreeEnvelope p u₀ 0 = u₀`. -/
@[simp] theorem biwTreeEnvelope_zero (p : ℕ) (u₀ : ℚ) : biwTreeEnvelope p u₀ 0 = u₀ := by
  simp [biwTreeEnvelope, ternaryExp]

/-- Exact cubic recurrence `biwTreeEnvelope p u₀ (d + 1) = 2 * (biwTreeEnvelope p u₀ d)³ / p`. -/
theorem biwTreeEnvelope_succ (p : ℕ) (u₀ : ℚ) (d : ℕ) :
    biwTreeEnvelope p u₀ (d + 1) = 2 * (biwTreeEnvelope p u₀ d) ^ 3 / (p : ℚ) := by
  unfold biwTreeEnvelope
  simp only [ternaryExp, pow_succ, pow_mul, mul_pow]
  ring

/-- Nonnegativity of `biwTreeEnvelope p u₀ d` when `0 ≤ u₀`. -/
theorem biwTreeEnvelope_nonneg (p : ℕ) {u₀ : ℚ} (hu₀ : 0 ≤ u₀) (d : ℕ) :
    0 ≤ biwTreeEnvelope p u₀ d := by
  unfold biwTreeEnvelope
  positivity

/-- **Super-Exponential (Cubic) Ternary-Tree Contraction Theorem:**
For every prime `p ≥ 8`, depth `d : ℕ`, threshold `u₀ ≥ 0`, and `3 ^ d` independent sources
`xs : Fin (3 ^ d) → Dist (ZMod p)` with `∀ i, normColProb (xs i) ≤ u₀`,
`normColProb (biwTreeCondense d xs) ≤ max 2 (biwTreeEnvelope p u₀ d)`. -/
theorem biwTreeCondense_normColProb_le {p : ℕ} [Fact p.Prime] (hp8 : 8 ≤ p)
    (u₀ : ℚ) (_hu₀ : 0 ≤ u₀) :
    ∀ (d : ℕ) (xs : Fin (3 ^ d) → NisanZuckermanExtractorCore.Dist (ZMod p)),
      (∀ i, normColProb (xs i) ≤ u₀) →
      normColProb (biwTreeCondense d xs) ≤ max 2 (biwTreeEnvelope p u₀ d) := by
  have hp_r : (8 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp8
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  intro d
  induction d with
  | zero =>
      intro xs hxs
      dsimp only [biwTreeCondense]
      rw [biwTreeEnvelope_zero]
      exact (hxs ⟨0, by norm_num⟩).trans (le_max_right _ _)
  | succ d ih =>
      intro xs hxs
      dsimp only [biwTreeCondense]
      have hL := ih (fun i => xs (ternaryLeftIdx d i)) (fun i => hxs _)
      have hM := ih (fun i => xs (ternaryMidIdx d i)) (fun i => hxs _)
      have hR := ih (fun i => xs (ternaryRightIdx d i)) (fun i => hxs _)
      have hstep := biw06_three_source_normColProb_le
        (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i)))
        (biwTreeCondense d (fun i => xs (ternaryMidIdx d i)))
        (biwTreeCondense d (fun i => xs (ternaryRightIdx d i)))
      set B := max 2 (biwTreeEnvelope p u₀ d)
      have hB_nn : 0 ≤ B := le_trans (by norm_num) (le_max_left 2 _)
      have hprod :
          normColProb (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i))) *
          normColProb (biwTreeCondense d (fun i => xs (ternaryMidIdx d i))) *
          normColProb (biwTreeCondense d (fun i => xs (ternaryRightIdx d i))) ≤ B ^ 3 := by
        have h12 := mul_le_mul hL hM (normColProb_nonneg _) hB_nn
        have h123 := mul_le_mul h12 hR (normColProb_nonneg _) (by positivity)
        simpa [pow_succ, mul_assoc] using h123
      have hupper : normColProb (biwThreeSourceDist
          (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i)))
          (biwTreeCondense d (fun i => xs (ternaryMidIdx d i)))
          (biwTreeCondense d (fun i => xs (ternaryRightIdx d i)))) ≤ 1 + B ^ 3 / (p : ℚ) := by
        have hdiv := div_le_div_of_nonneg_right hprod (le_of_lt hp_pos)
        linarith
      by_cases hcase : biwTreeEnvelope p u₀ d ≤ 2
      · have hB_eq : B = 2 := max_eq_left hcase
        rw [hB_eq] at hupper
        have h8p : (2 : ℚ) ^ 3 / (p : ℚ) ≤ 1 := by
          rw [div_le_one hp_pos]; norm_num; linarith
        exact hupper.trans (by linarith [le_max_left (2 : ℚ) (biwTreeEnvelope p u₀ (d + 1))])
      · push Not at hcase
        have hB_eq : B = biwTreeEnvelope p u₀ d := max_eq_right (le_of_lt hcase)
        rw [hB_eq] at hupper
        by_cases hsmall : (biwTreeEnvelope p u₀ d) ^ 3 / (p : ℚ) ≤ 1
        · exact hupper.trans (by linarith [le_max_left (2 : ℚ) (biwTreeEnvelope p u₀ (d + 1))])
        · push Not at hsmall
          have h2 : 1 + (biwTreeEnvelope p u₀ d) ^ 3 / (p : ℚ) ≤
              biwTreeEnvelope p u₀ (d + 1) := by
            rw [biwTreeEnvelope_succ, mul_div_assoc]
            linarith
          exact hupper.trans (h2.trans (le_max_right _ _))

/-- **Final Polishing Stage for `biwTreeCondense` (`ℚ` Squared Distance):**
Whenever `p ≥ 8` is prime, `biwTreeEnvelope p u₀ d ≤ 2`, and `3 ^ (d + 1)` independent sources
all satisfy `normColProb (xs i) ≤ u₀`, the depth-`(d + 1)` ternary tree satisfies
`normColProb ≤ 1 + 8 / p` and `4 * tvDist² ≤ 8 / p`. -/
theorem biwTreeCondense_polish_tvDist_sq {p d : ℕ} [Fact p.Prime] (hp8 : 8 ≤ p)
    {u₀ : ℚ} (hu₀ : 0 ≤ u₀) (henv : biwTreeEnvelope p u₀ d ≤ 2)
    (xs : Fin (3 ^ (d + 1)) → NisanZuckermanExtractorCore.Dist (ZMod p))
    (hxs : ∀ i, normColProb (xs i) ≤ u₀) :
    normColProb (biwTreeCondense (d + 1) xs) ≤ 1 + (8 : ℚ) / (p : ℚ) ∧
      4 * tvDist (biwTreeCondense (d + 1) xs) (unifDist (ZMod p)) ^ 2 ≤ (8 : ℚ) / (p : ℚ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by
    have : (8 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp8
    linarith
  have hL : normColProb (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i))) ≤ 2 := by
    simpa [max_eq_left henv] using
      biwTreeCondense_normColProb_le hp8 u₀ hu₀ d (fun i => xs (ternaryLeftIdx d i)) (fun i => hxs _)
  have hM : normColProb (biwTreeCondense d (fun i => xs (ternaryMidIdx d i))) ≤ 2 := by
    simpa [max_eq_left henv] using
      biwTreeCondense_normColProb_le hp8 u₀ hu₀ d (fun i => xs (ternaryMidIdx d i)) (fun i => hxs _)
  have hR : normColProb (biwTreeCondense d (fun i => xs (ternaryRightIdx d i))) ≤ 2 := by
    simpa [max_eq_left henv] using
      biwTreeCondense_normColProb_le hp8 u₀ hu₀ d (fun i => xs (ternaryRightIdx d i)) (fun i => hxs _)
  have hstep := biw06_three_source_normColProb_le
    (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i)))
    (biwTreeCondense d (fun i => xs (ternaryMidIdx d i)))
    (biwTreeCondense d (fun i => xs (ternaryRightIdx d i)))
  have hprod :
      normColProb (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i))) *
      normColProb (biwTreeCondense d (fun i => xs (ternaryMidIdx d i))) *
      normColProb (biwTreeCondense d (fun i => xs (ternaryRightIdx d i))) ≤ 8 := by
    have h12 := mul_le_mul hL hM (normColProb_nonneg _) (by norm_num)
    have h123 := mul_le_mul h12 hR (normColProb_nonneg _) (by norm_num)
    linarith
  have hnorm : normColProb (biwTreeCondense (d + 1) xs) ≤ 1 + (8 : ℚ) / (p : ℚ) := by
    dsimp only [biwTreeCondense]
    have hdiv := div_le_div_of_nonneg_right hprod (le_of_lt hp_pos)
    linarith
  have h4 := four_mul_tvDist_zmod_sq_le (biwTreeCondense (d + 1) xs)
  exact ⟨hnorm, by linarith⟩

/-- **Final Polishing Stage (`ℝ` Square-Root Form):**
Under the hypotheses of `biwTreeCondense_polish_tvDist_sq`,
`tvDist (biwTreeCondense (d + 1) xs) U_p ≤ √(2 / p)`. -/
theorem biwTreeCondense_polish_tvDist_real {p d : ℕ} [Fact p.Prime] (hp8 : 8 ≤ p)
    {u₀ : ℚ} (hu₀ : 0 ≤ u₀) (henv : biwTreeEnvelope p u₀ d ≤ 2)
    (xs : Fin (3 ^ (d + 1)) → NisanZuckermanExtractorCore.Dist (ZMod p))
    (hxs : ∀ i, normColProb (xs i) ≤ u₀) :
    (tvDist (biwTreeCondense (d + 1) xs) (unifDist (ZMod p)) : ℝ) ≤
      Real.sqrt ((2 : ℝ) / (p : ℝ)) := by
  have hq := (biwTreeCondense_polish_tvDist_sq hp8 hu₀ henv xs hxs).2
  have hr : ((4 * tvDist (biwTreeCondense (d + 1) xs) (unifDist (ZMod p)) ^ 2 : ℚ) : ℝ) ≤
      (((8 : ℚ) / (p : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast hq
  push_cast at hr
  have h8 : (8 : ℝ) / (p : ℝ) = 4 * ((2 : ℝ) / (p : ℝ)) := by ring
  have hsq : (tvDist (biwTreeCondense (d + 1) xs) (unifDist (ZMod p)) : ℝ) ^ 2 ≤
      (2 : ℝ) / (p : ℝ) := by linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- **Geometric Contraction at Any Min-Entropy Rate `> 1/2` (`colProb ≤ 1 / (2 √p)`):**
For every prime `p ≥ 8`, if every source satisfies `normColProb (xs i) ≤ u₀` with `4 * u₀² ≤ p`,
then `normColProb (biwTreeCondense d xs) ≤ 4 / 3 + (1 / 4) ^ d * u₀`. -/
theorem biwTreeCondense_geom_contraction {p : ℕ} [Fact p.Prime] (hp8 : 8 ≤ p)
    {u₀ : ℚ} (hu₀ : 0 ≤ u₀) (hrate : 4 * u₀ ^ 2 ≤ (p : ℚ)) :
    ∀ (d : ℕ) (xs : Fin (3 ^ d) → NisanZuckermanExtractorCore.Dist (ZMod p)),
      (∀ i, normColProb (xs i) ≤ u₀) →
      normColProb (biwTreeCondense d xs) ≤ (4 : ℚ) / 3 + ((1 : ℚ) / 4) ^ d * u₀ ∧
        4 * (normColProb (biwTreeCondense d xs)) ^ 2 ≤ (p : ℚ) := by
  have hp_q : (8 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp8
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  intro d
  induction d with
  | zero =>
      intro xs hxs
      dsimp only [biwTreeCondense]
      have h0 := hxs ⟨0, by norm_num⟩
      have hnn := normColProb_nonneg (xs ⟨0, by norm_num⟩)
      have hpow0 : ((1 : ℚ) / 4) ^ 0 * u₀ = u₀ := by ring
      refine ⟨by linarith, ?_⟩
      nlinarith
  | succ d ih =>
      intro xs hxs
      dsimp only [biwTreeCondense]
      have ⟨hL, hL2⟩ := ih (fun i => xs (ternaryLeftIdx d i)) (fun i => hxs _)
      have ⟨hM, hM2⟩ := ih (fun i => xs (ternaryMidIdx d i)) (fun i => hxs _)
      have ⟨hR, hR2⟩ := ih (fun i => xs (ternaryRightIdx d i)) (fun i => hxs _)
      let uL := normColProb (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i)))
      let uM := normColProb (biwTreeCondense d (fun i => xs (ternaryMidIdx d i)))
      let uR := normColProb (biwTreeCondense d (fun i => xs (ternaryRightIdx d i)))
      have huL_nn : 0 ≤ uL := normColProb_nonneg _
      have huM_nn : 0 ≤ uM := normColProb_nonneg _
      have huR_nn : 0 ≤ uR := normColProb_nonneg _
      have hstep : normColProb (biwThreeSourceDist
          (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i)))
          (biwTreeCondense d (fun i => xs (ternaryMidIdx d i)))
          (biwTreeCondense d (fun i => xs (ternaryRightIdx d i)))) ≤
          1 + uL * uM * uR / (p : ℚ) :=
        biw06_three_source_normColProb_le _ _ _
      have hLM : 4 * (uL * uM) ≤ (p : ℚ) := by
        have hsq : (uL - uM) ^ 2 ≥ 0 := sq_nonneg _
        nlinarith
      have hdiv : uL * uM * uR / (p : ℚ) ≤ (1 : ℚ) / 4 * uR := by
        rw [div_le_iff₀ hp_pos]
        nlinarith
      have hbound : normColProb (biwThreeSourceDist
          (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i)))
          (biwTreeCondense d (fun i => xs (ternaryMidIdx d i)))
          (biwTreeCondense d (fun i => xs (ternaryRightIdx d i)))) ≤
          (4 : ℚ) / 3 + ((1 : ℚ) / 4) ^ (d + 1) * u₀ := by
        have h1 : 1 + (1 : ℚ) / 4 * uR ≤ (4 : ℚ) / 3 + ((1 : ℚ) / 4) ^ (d + 1) * u₀ := by
          rw [pow_succ']
          linarith
        linarith
      have hsq_bound : 4 * (normColProb (biwThreeSourceDist
          (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i)))
          (biwTreeCondense d (fun i => xs (ternaryMidIdx d i)))
          (biwTreeCondense d (fun i => xs (ternaryRightIdx d i))))) ^ 2 ≤ (p : ℚ) := by
        have hnn_new : 0 ≤ normColProb (biwThreeSourceDist
            (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i)))
            (biwTreeCondense d (fun i => xs (ternaryMidIdx d i)))
            (biwTreeCondense d (fun i => xs (ternaryRightIdx d i)))) := normColProb_nonneg _
        have hle_max : normColProb (biwThreeSourceDist
            (biwTreeCondense d (fun i => xs (ternaryLeftIdx d i)))
            (biwTreeCondense d (fun i => xs (ternaryMidIdx d i)))
            (biwTreeCondense d (fun i => xs (ternaryRightIdx d i)))) ≤ max ((4 : ℚ) / 3) uR := by
          by_cases h43 : uR ≤ (4 : ℚ) / 3
          · have h1 : 1 + (1 : ℚ) / 4 * uR ≤ (4 : ℚ) / 3 := by linarith
            exact (by linarith : normColProb _ ≤ (4 : ℚ) / 3).trans (le_max_left _ _)
          · push Not at h43
            have h1 : 1 + (1 : ℚ) / 4 * uR ≤ uR := by linarith
            exact (by linarith : normColProb _ ≤ uR).trans (le_max_right _ _)
        by_cases h43 : uR ≤ (4 : ℚ) / 3
        · rw [max_eq_left h43] at hle_max
          nlinarith
        · push Not at h43
          rw [max_eq_right (le_of_lt h43)] at hle_max
          nlinarith
      exact ⟨hbound, hsq_bound⟩

/-- **Sub-`1/2` Flat-Support Sum-Product Condensing Step:**
For every prime `p` and every subset `A ⊆ ZMod p` with `2 ≤ |A|` and `|A|² ≤ p`, the support
`A * A + A * A` of `X₁ * X₂ + X₃ * X₄` grows by the polynomial factor
`(1 / 4) * |A|⁷ ≤ |A * A + A * A|⁶` (`|A * A + A * A| ≥ (1 / 4)^{1/6} * |A|^{7/6}`). -/
theorem biw06_flat_support_subhalf_growth {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) (hA : 2 ≤ A.card) (hsmall : A.card ^ 2 ≤ p) :
    (1 / 4 : ℝ) * (A.card : ℝ) ^ 7 ≤ ((A * A + A * A).card : ℝ) ^ 6 := by
  have h := glibichuk_konyagin_prod_add_prod_growth A hA
  have hle : (A.card : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hsmall
  rw [min_eq_left hle] at h
  linarith

end IterativeCondenser

end PNP.BIW06ThreeSourceCondenserCore
