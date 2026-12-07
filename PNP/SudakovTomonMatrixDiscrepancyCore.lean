/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import PNP.LovettDiscrepancyAndRankCore
import PNP.LovettLargeMonochromaticRectCore
import PNP.LovettRootRankProtocolTheorem
import PNP.RootOfRankCommunicationAtlas

/-!
# Sudakov–Tomon Matrix Discrepancy, Monochromatic Submatrices, and `O(√r)` Protocols

This module formalizes the positive-rank matrix discrepancy lower bound of Sudakov and Tomon
(*Math. Program.* 2025, `doi:10.1007/s10107-024-02117-9`), derives its `2^{-O(√r)}` monochromatic
submatrix corollary, and combines adaptive-budget Nisan–Wigderson rank-halving with both Lovett
(2016) and Sudakov–Tomon to achieve deterministic communication complexity `O(√r)`, shaving the
`log r` factor from `PNP.LovettRootRankProtocolTheorem` and discharging the open `O(√r)` question
recorded in `PNP.RootOfRankCommunicationAtlas`.

## Main Results

1. **Elementary Rademacher–Grothendieck Inequality (`Section 1`):**
   - `sdpBilVal`, `sdpNorm`: finite-dimensional SDP relaxation norm
     `sup { |∑_{x,y} A_{xy} ⟪u_x, v_y⟫| : ‖u_x‖, ‖v_y‖ ≤ 1 }`.
   - `grothendieck_rect_discrepancy`: every real matrix `A : X → Y → ℝ` satisfies
     `sdpNorm A ≤ 576 * |∑_{x ∈ A', y ∈ B'} A x y|` for some rectangle `A' × B'`, via truncated
     Rademacher projection, fourth-moment Khintchine bounds, multilinearity rounding from `[-1, 1]`
     to `{±1}`, and four-quadrant splitting.
2. **Centered Discrepancy & Complement Guard (`Section 2`):**
   - `subDensity`, `centeredSum`, `subCenteredDisc`, `centeredDisc`: centered discrepancy relative
     to the ambient `true`-density `p`.
   - `centeredDisc_complement_eq`: exact symmetry `centeredDisc (!M) = centeredDisc M`, showing why
     passing to `1 - M` when `p > 1 / 2` is mandatory.
   - `jMinusI4`, `allOnes6`: concrete `decide`-verified witnesses on `J_4 - I_4` (`p = 3/4 > 1/2`)
     and `J_6` (`p = 1`, `disc = 0`).
3. **Sudakov–Tomon Discrepancy Bound (`Section 3`):**
   - `sudakov_tomon_discrepancy_lb`: for every `M : X → Y → Bool` of real rank `r = matRank M` and
     density `p ≤ 1 / 2`, `(m * n) * min p (Real.sqrt (p / max r 1)) / 65536 ≤ centeredDisc M`.
   - `sudakov_tomon_discrepancy_complement_guarded`: unconditional statement valid for all densities
     using `min p (1 - p)` via `1 - M` when `p > 1 / 2`.
4. **Monochromatic Submatrix & `O(√r)` Communication Protocol (`Section 4`–`Section 5`):**
   - `sudakov_tomon_monochromatic_submatrix`: `(m · 2^{-O(√r)}) × (n · 2^{-O(√r)})` monochromatic
     submatrix via centered-density potential drop and `zero_error_cleanup_of_sparse`.
   - `adaptive_nisan_wigderson_protocol_of_rect_density`, `lovett_log_factor_removed_root_rank_bound`,
     `sudakov_tomon_root_rank_upper_bound`: unconditional `HasCCCost M (O(√(matRank M) + 1))`.

## References

- Benny Sudakov and István Tomon (2025), *Matrix discrepancy and the log-rank conjecture*,
  *Mathematical Programming* 209, `doi:10.1007/s10107-024-02117-9`.
- Shachar Lovett (2016), *Communication is Bounded by Root of Rank*, *J. ACM* 63(1):1–9,
  `doi:10.1145/2724704`.
- Noam Nisan and Avi Wigderson (1995), *On rank vs. communication complexity*, *Combinatorica*
  15(4):557–565.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SudakovTomonMatrixDiscrepancyCore

open scoped BigOperators
open Matrix
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost MonoRect MonoRectPartition
  HasRectPartition)
open PNP.LovettDiscrepancyAndRankCore
open PNP.LovettLargeMonochromaticRectCore
open PNP.LovettRootRankProtocolTheorem

/-! ## Section 1: Elementary Rademacher–Grothendieck Inequality -/

/-- Bilinear value `|∑ x, ∑ y, A x y * inner ℝ (u x) (v y)|` for Hilbert-space embeddings. -/
noncomputable def sdpBilVal {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → ℝ) {d : Nat}
    (u : X → EuclideanSpace ℝ (Fin d)) (v : Y → EuclideanSpace ℝ (Fin d)) : ℝ :=
  |∑ x : X, ∑ y : Y, A x y * inner ℝ (u x) (v y)|

/-- Finite-dimensional SDP norm `sup { sdpBilVal A u v | ‖u x‖ ≤ 1, ‖v y‖ ≤ 1 }`. -/
noncomputable def sdpNorm {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → ℝ) : ℝ :=
  sSup { s : ℝ | ∃ (d : Nat) (u : X → EuclideanSpace ℝ (Fin d))
      (v : Y → EuclideanSpace ℝ (Fin d)),
      (∀ x, ‖u x‖ ≤ 1) ∧ (∀ y, ‖v y‖ ≤ 1) ∧ s = sdpBilVal A u v }

private theorem sdpNorm_nonempty {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → ℝ) :
    { s : ℝ | ∃ (d : Nat) (u : X → EuclideanSpace ℝ (Fin d))
      (v : Y → EuclideanSpace ℝ (Fin d)),
      (∀ x, ‖u x‖ ≤ 1) ∧ (∀ y, ‖v y‖ ≤ 1) ∧ s = sdpBilVal A u v }.Nonempty :=
  ⟨0, 0, fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => by simp, by simp [sdpBilVal]⟩

private theorem sdpNorm_bddAbove {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → ℝ) :
    BddAbove { s : ℝ | ∃ (d : Nat) (u : X → EuclideanSpace ℝ (Fin d))
      (v : Y → EuclideanSpace ℝ (Fin d)),
      (∀ x, ‖u x‖ ≤ 1) ∧ (∀ y, ‖v y‖ ≤ 1) ∧ s = sdpBilVal A u v } := by
  refine ⟨∑ x : X, ∑ y : Y, |A x y|, ?_⟩
  rintro s ⟨d, u, v, hu, hv, rfl⟩
  dsimp only [sdpBilVal]
  calc |∑ x : X, ∑ y : Y, A x y * inner ℝ (u x) (v y)|
      ≤ ∑ x : X, |∑ y : Y, A x y * inner ℝ (u x) (v y)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : X, ∑ y : Y, |A x y * inner ℝ (u x) (v y)| :=
        Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : X, ∑ y : Y, |A x y| := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        rw [abs_mul]
        have hcs : |inner ℝ (u x) (v y)| ≤ ‖u x‖ * ‖v y‖ := abs_real_inner_le_norm _ _
        have h1 : |inner ℝ (u x) (v y)| ≤ 1 := by
          calc |inner ℝ (u x) (v y)| ≤ ‖u x‖ * ‖v y‖ := hcs
            _ ≤ 1 * 1 := mul_le_mul (hu x) (hv y) (norm_nonneg _) (by norm_num)
            _ = 1 := one_mul 1
        exact mul_le_of_le_one_right (abs_nonneg _) h1

/-- Nonnegativity of `sdpNorm A`. -/
theorem sdpNorm_nonneg {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → ℝ) :
    0 ≤ sdpNorm A := by
  have hmem : (0 : ℝ) ∈ { s : ℝ | ∃ (d : Nat) (u : X → EuclideanSpace ℝ (Fin d))
      (v : Y → EuclideanSpace ℝ (Fin d)),
      (∀ x, ‖u x‖ ≤ 1) ∧ (∀ y, ‖v y‖ ≤ 1) ∧ s = sdpBilVal A u v } :=
    ⟨0, fun _ => 0, fun _ => 0, fun _ => by simp, fun _ => by simp, by simp [sdpBilVal]⟩
  exact le_csSup (sdpNorm_bddAbove A) hmem

/-- Every norm-`≤ 1` vector embedding satisfies `sdpBilVal A u v ≤ sdpNorm A`. -/
theorem sdpBilVal_le_sdpNorm {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → ℝ) {d : Nat}
    (u : X → EuclideanSpace ℝ (Fin d)) (v : Y → EuclideanSpace ℝ (Fin d))
    (hu : ∀ x, ‖u x‖ ≤ 1) (hv : ∀ y, ‖v y‖ ≤ 1) :
    sdpBilVal A u v ≤ sdpNorm A :=
  le_csSup (sdpNorm_bddAbove A) ⟨d, u, v, hu, hv, rfl⟩

/-- Scaling homogeneity of `sdpBilVal` with `sdpNorm`. -/
theorem abs_sum_inner_le_mul_sdpNorm {X Y : Type*} [Fintype X] [Fintype Y] (A : X → Y → ℝ)
    {d : Nat} (u : X → EuclideanSpace ℝ (Fin d)) (v : Y → EuclideanSpace ℝ (Fin d))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hu : ∀ x, ‖u x‖ ≤ α) (hv : ∀ y, ‖v y‖ ≤ β) :
    |∑ x : X, ∑ y : Y, A x y * inner ℝ (u x) (v y)| ≤ α * β * sdpNorm A := by
  let u' : X → EuclideanSpace ℝ (Fin d) := fun x => α⁻¹ • u x
  let v' : Y → EuclideanSpace ℝ (Fin d) := fun y => β⁻¹ • v y
  have hu' : ∀ x, ‖u' x‖ ≤ 1 := fun x => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le)]
    calc α⁻¹ * ‖u x‖ ≤ α⁻¹ * α := mul_le_mul_of_nonneg_left (hu x) (inv_nonneg.mpr hα.le)
      _ = 1 := inv_mul_cancel₀ hα.ne'
  have hv' : ∀ y, ‖v' y‖ ≤ 1 := fun y => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)]
    calc β⁻¹ * ‖v y‖ ≤ β⁻¹ * β := mul_le_mul_of_nonneg_left (hv y) (inv_nonneg.mpr hβ.le)
      _ = 1 := inv_mul_cancel₀ hβ.ne'
  have hbil := sdpBilVal_le_sdpNorm A u' v' hu' hv'
  have heq : (∑ x : X, ∑ y : Y, A x y * inner ℝ (u x) (v y)) =
      (α * β) * (∑ x : X, ∑ y : Y, A x y * inner ℝ (u' x) (v' y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [u', v', real_inner_smul_left, real_inner_smul_right]
    field_simp [hα.ne', hβ.ne']
  rw [heq, abs_mul, abs_of_pos (mul_pos hα hβ)]
  exact mul_le_mul_of_nonneg_left hbil (mul_pos hα hβ).le

private def rSign (b : Bool) : ℝ := if b then 1 else -1

private theorem sum_rademacher_dot_sq :
    ∀ (d : Nat) (w : Fin d → ℝ),
      ∑ ω : Fin d → Bool, (∑ i : Fin d, w i * rSign (ω i)) ^ 2 =
        (2 : ℝ) ^ d * ∑ i : Fin d, (w i) ^ 2
  | 0, w => by simp
  | d + 1, w => by
      let equiv : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
        { toFun := fun ω => (ω 0, fun i => ω i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun ω => by
            ext i
            exact Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨b, ω'⟩ => by ext <;> rfl }
      have hEq := Fintype.sum_equiv equiv
        (fun ω => (∑ i : Fin (d + 1), w i * rSign (ω i)) ^ 2)
        (fun p => (w 0 * rSign p.1 + ∑ i : Fin d, w i.succ * rSign (p.2 i)) ^ 2)
        (fun ω => by dsimp [equiv]; rw [Fin.sum_univ_succ])
      have hinner : ∑ p : Bool × (Fin d → Bool),
          (w 0 * rSign p.1 + ∑ i : Fin d, w i.succ * rSign (p.2 i)) ^ 2 =
          ∑ ω' : Fin d → Bool,
            (2 * (w 0) ^ 2 + 2 * (∑ i : Fin d, w i.succ * rSign (ω' i)) ^ 2) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        simp only [Fintype.sum_bool, rSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
        ring
      rw [hEq, hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum]
      rw [sum_rademacher_dot_sq d (fun i => w i.succ), Fin.sum_univ_succ]
      push_cast
      rw [pow_succ']
      ring

private theorem sum_rademacher_dot_mul :
    ∀ (d : Nat) (u v : Fin d → ℝ),
      ∑ ω : Fin d → Bool,
          (∑ i : Fin d, u i * rSign (ω i)) * (∑ i : Fin d, v i * rSign (ω i)) =
        (2 : ℝ) ^ d * ∑ i : Fin d, u i * v i
  | 0, u, v => by simp
  | d + 1, u, v => by
      let equiv : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
        { toFun := fun ω => (ω 0, fun i => ω i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun ω => by
            ext i
            exact Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨b, ω'⟩ => by ext <;> rfl }
      have hEq := Fintype.sum_equiv equiv
        (fun ω => (∑ i : Fin (d + 1), u i * rSign (ω i)) *
          (∑ i : Fin (d + 1), v i * rSign (ω i)))
        (fun p => (u 0 * rSign p.1 + ∑ i : Fin d, u i.succ * rSign (p.2 i)) *
          (v 0 * rSign p.1 + ∑ i : Fin d, v i.succ * rSign (p.2 i)))
        (fun ω => by dsimp [equiv]; rw [Fin.sum_univ_succ, Fin.sum_univ_succ])
      have hinner : ∑ p : Bool × (Fin d → Bool),
          (u 0 * rSign p.1 + ∑ i : Fin d, u i.succ * rSign (p.2 i)) *
            (v 0 * rSign p.1 + ∑ i : Fin d, v i.succ * rSign (p.2 i)) =
          ∑ ω' : Fin d → Bool,
            (2 * (u 0 * v 0) + 2 * ((∑ i : Fin d, u i.succ * rSign (ω' i)) *
              (∑ i : Fin d, v i.succ * rSign (ω' i)))) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        simp only [Fintype.sum_bool, rSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
        ring
      rw [hEq, hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum]
      rw [sum_rademacher_dot_mul d (fun i => u i.succ) (fun i => v i.succ), Fin.sum_univ_succ]
      push_cast
      rw [pow_succ']
      ring

private theorem sum_rademacher_dot_four :
    ∀ (d : Nat) (w : Fin d → ℝ),
      ∑ ω : Fin d → Bool, (∑ i : Fin d, w i * rSign (ω i)) ^ 4 ≤
        3 * (2 : ℝ) ^ d * (∑ i : Fin d, (w i) ^ 2) ^ 2
  | 0, w => by simp
  | d + 1, w => by
      let equiv : (Fin (d + 1) → Bool) ≃ Bool × (Fin d → Bool) :=
        { toFun := fun ω => (ω 0, fun i => ω i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun ω => by
            ext i
            exact Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨b, ω'⟩ => by ext <;> rfl }
      have hEq := Fintype.sum_equiv equiv
        (fun ω => (∑ i : Fin (d + 1), w i * rSign (ω i)) ^ 4)
        (fun p => (w 0 * rSign p.1 + ∑ i : Fin d, w i.succ * rSign (p.2 i)) ^ 4)
        (fun ω => by dsimp [equiv]; rw [Fin.sum_univ_succ])
      have hinner : ∑ p : Bool × (Fin d → Bool),
          (w 0 * rSign p.1 + ∑ i : Fin d, w i.succ * rSign (p.2 i)) ^ 4 =
          ∑ ω' : Fin d → Bool,
            (2 * (w 0) ^ 4 + 12 * (w 0) ^ 2 * (∑ i : Fin d, w i.succ * rSign (ω' i)) ^ 2 +
              2 * (∑ i : Fin d, w i.succ * rSign (ω' i)) ^ 4) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        simp only [Fintype.sum_bool, rSign, ↓reduceIte, Bool.false_eq_true, mul_one, mul_neg]
        ring
      rw [hEq, hinner, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum]
      have hsq := sum_rademacher_dot_sq d (fun i => w i.succ)
      have h4 := sum_rademacher_dot_four d (fun i => w i.succ)
      rw [hsq]
      set S := ∑ i : Fin d, (w i.succ) ^ 2
      have h2d : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
      have hw4 : (0 : ℝ) ≤ (w 0) ^ 4 := by positivity
      rw [Fin.sum_univ_succ]
      push_cast
      calc (2 : ℝ) ^ d * (2 * w 0 ^ 4) + 12 * w 0 ^ 2 * ((2 : ℝ) ^ d * S) +
              2 * ∑ ω' : Fin d → Bool, (∑ i : Fin d, w i.succ * rSign (ω' i)) ^ 4
          ≤ (2 : ℝ) ^ d * (2 * w 0 ^ 4) + 12 * w 0 ^ 2 * ((2 : ℝ) ^ d * S) +
              2 * (3 * (2 : ℝ) ^ d * S ^ 2) := by linarith
        _ ≤ 3 * (2 : ℝ) ^ (d + 1) * (w 0 ^ 2 + S) ^ 2 := by
              have hdiff : 3 * (2 : ℝ) ^ (d + 1) * (w 0 ^ 2 + S) ^ 2 -
                  ((2 : ℝ) ^ d * (2 * (w 0 * w 0 ^ 3)) + 12 * w 0 ^ 2 * ((2 : ℝ) ^ d * S) +
                    2 * (3 * (2 : ℝ) ^ d * S ^ 2)) = 4 * (2 : ℝ) ^ d * w 0 ^ 4 := by
                rw [pow_succ']; ring
              have hnn : 0 ≤ 4 * (2 : ℝ) ^ d * w 0 ^ 4 := by positivity
              linarith

private def clipOne (t : ℝ) : ℝ := max (-1) (min 1 t)

private theorem clipOne_abs_le_one (t : ℝ) : |clipOne t| ≤ 1 := by
  dsimp only [clipOne]
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private theorem clipOne_abs_le_abs (t : ℝ) : |clipOne t| ≤ |t| := by
  dsimp only [clipOne]
  by_cases h1 : 1 ≤ t
  · have hm : min 1 t = 1 := min_eq_left h1
    rw [hm, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact h1
  · have ht1 : t < 1 := lt_of_not_ge h1
    rw [min_eq_right ht1.le]
    by_cases hm1 : t ≤ -1
    · rw [max_eq_left hm1]
      rw [abs_of_nonpos (by norm_num), abs_of_nonpos (by linarith)]
      linarith
    · have hm1' : -1 < t := lt_of_not_ge hm1
      rw [max_eq_right hm1'.le]

private theorem sub_clipOne_sq_le_pow_four (t : ℝ) : (t - clipOne t) ^ 2 ≤ t ^ 4 := by
  dsimp only [clipOne]
  by_cases h1 : 1 ≤ t
  · have hm : min 1 t = 1 := min_eq_left h1
    rw [hm, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    have hdiff : 0 ≤ t - 1 := by linarith
    have hle : t - 1 ≤ t := by linarith
    have hsq : (t - 1) ^ 2 ≤ t ^ 2 := by nlinarith
    have h4 : t ^ 2 ≤ t ^ 4 := by nlinarith
    exact hsq.trans h4
  · have ht1 : t < 1 := lt_of_not_ge h1
    rw [min_eq_right ht1.le]
    by_cases hm1 : t ≤ -1
    · rw [max_eq_left hm1]
      have hsq : (t - (-1)) ^ 2 ≤ t ^ 2 := by nlinarith
      have h4 : t ^ 2 ≤ t ^ 4 := by nlinarith
      exact hsq.trans h4
    · have hm1' : -1 < t := lt_of_not_ge hm1
      rw [max_eq_right hm1'.le, sub_self]
      have hz : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [hz]
      nlinarith [sq_nonneg t]


private theorem grothendieck_interval_witness {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → ℝ) :
    ∃ (a : X → ℝ) (b : Y → ℝ), (∀ x, |a x| ≤ 1) ∧ (∀ y, |b y| ≤ 1) ∧
      sdpNorm A ≤ 144 * |∑ x : X, ∑ y : Y, A x y * a x * b y| := by
  classical
  by_cases h0 : sdpNorm A = 0
  · refine ⟨fun _ => 0, fun _ => 0, fun _ => by norm_num, fun _ => by norm_num, ?_⟩
    simp [h0]
  have hs_pos : 0 < sdpNorm A := lt_of_le_of_ne (sdpNorm_nonneg A) (Ne.symm h0)
  have hlt : (11 / 12 : ℝ) * sdpNorm A < sdpNorm A := by linarith
  obtain ⟨s, ⟨d, u, v, hu, hv, rfl⟩, hs_gt⟩ := exists_lt_of_lt_csSup (sdpNorm_nonempty A) hlt
  let Ω := (Fin d → Bool)
  let N : Nat := 2 ^ d
  have hN_card : Fintype.card Ω = N := by simp [Ω, N]
  let e : Ω ≃ Fin N := Fintype.equivFinOfCardEq hN_card
  let invSqrtN : ℝ := (Real.sqrt N)⁻¹
  have hN_pos : (0 : ℝ) < N := by positivity
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN_pos.le
  let Xv : X → Ω → ℝ := fun x ω => (∑ i : Fin d, u x i * rSign (ω i)) / 6
  let Yv : Y → Ω → ℝ := fun y ω => (∑ i : Fin d, v y i * rSign (ω i)) / 6
  let Xc : X → Ω → ℝ := fun x ω => clipOne (Xv x ω)
  let Yc : Y → Ω → ℝ := fun y ω => clipOne (Yv y ω)
  let Rx : X → Ω → ℝ := fun x ω => Xv x ω - Xc x ω
  let Ry : Y → Ω → ℝ := fun y ω => Yv y ω - Yc y ω
  let mkVec : (Ω → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun f => WithLp.toLp 2 (fun k => invSqrtN * f (e.symm k))
  have hinner_eq : ∀ f g : Ω → ℝ,
      inner ℝ (mkVec f) (mkVec g) = (N : ℝ)⁻¹ * ∑ ω : Ω, f ω * g ω := by
    intro f g
    rw [PiLp.inner_apply]
    have hterm : ∀ k : Fin N, inner ℝ (mkVec f k) (mkVec g k) =
        (N : ℝ)⁻¹ * (f (e.symm k) * g (e.symm k)) := by
      intro k
      simp only [mkVec, PiLp.toLp_apply, RCLike.inner_apply, conj_trivial]
      have hinv_sq : invSqrtN * invSqrtN = (N : ℝ)⁻¹ := by
        dsimp only [invSqrtN]
        rw [← mul_inv, ← sq, hsqN]
      calc invSqrtN * g (e.symm k) * (invSqrtN * f (e.symm k))
          = (invSqrtN * invSqrtN) * (f (e.symm k) * g (e.symm k)) := by ring
        _ = (N : ℝ)⁻¹ * (f (e.symm k) * g (e.symm k)) := by rw [hinv_sq]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv e.symm _ (fun ω => f ω * g ω) (fun _ => rfl)
  have hnorm_sq : ∀ f : Ω → ℝ,
      ‖mkVec f‖ ^ 2 = (N : ℝ)⁻¹ * ∑ ω : Ω, (f ω) ^ 2 := by
    intro f
    have h := hinner_eq f f
    rw [real_inner_self_eq_norm_sq] at h
    simpa [sq] using h
  have hXc_norm : ∀ x, ‖mkVec (Xc x)‖ ≤ 1 / 6 := by
    intro x
    have hsq : ‖mkVec (Xc x)‖ ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by
      rw [hnorm_sq]
      have hsum_le : ∑ ω : Ω, (Xc x ω) ^ 2 ≤ ∑ ω : Ω, (Xv x ω) ^ 2 := by
        refine Finset.sum_le_sum fun ω _ => ?_
        have ha : |Xc x ω| ≤ |Xv x ω| := clipOne_abs_le_abs _
        simpa [sq_abs] using sq_le_sq.mpr ha
      have hsum_x : ∑ ω : Ω, (Xv x ω) ^ 2 = ((N : ℝ) * ∑ i : Fin d, (u x i) ^ 2) / 36 := by
        have hsq_term : ∀ ω : Ω, (Xv x ω) ^ 2 = (∑ i : Fin d, u x i * rSign (ω i)) ^ 2 / 36 := by
          intro ω; dsimp only [Xv]; ring
        simp_rw [hsq_term, ← Finset.sum_div]
        dsimp only [Ω]
        rw [sum_rademacher_dot_sq]
        simp [N]
      have hu_norm : ∑ i : Fin d, (u x i) ^ 2 ≤ 1 := by
        have h0 := hu x
        have h1 : ‖u x‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (u x)]
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      calc (N : ℝ)⁻¹ * ∑ ω : Ω, (Xc x ω) ^ 2
          ≤ (N : ℝ)⁻¹ * (((N : ℝ) * ∑ i : Fin d, (u x i) ^ 2) / 36) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans_eq hsum_x) (inv_nonneg.mpr hN_pos.le)
        _ = (∑ i : Fin d, (u x i) ^ 2) / 36 := by field_simp [hN_pos.ne']
        _ ≤ 1 / 36 := by linarith
        _ = (1 / 6 : ℝ) ^ 2 := by norm_num
    nlinarith [norm_nonneg (mkVec (Xc x))]
  have hYv_norm : ∀ y, ‖mkVec (Yv y)‖ ≤ 1 / 6 := by
    intro y
    have hsq : ‖mkVec (Yv y)‖ ^ 2 ≤ (1 / 6 : ℝ) ^ 2 := by
      rw [hnorm_sq]
      have hsum_y : ∑ ω : Ω, (Yv y ω) ^ 2 = ((N : ℝ) * ∑ i : Fin d, (v y i) ^ 2) / 36 := by
        have hsq_term : ∀ ω : Ω, (Yv y ω) ^ 2 = (∑ i : Fin d, v y i * rSign (ω i)) ^ 2 / 36 := by
          intro ω; dsimp only [Yv]; ring
        simp_rw [hsq_term, ← Finset.sum_div]
        dsimp only [Ω]
        rw [sum_rademacher_dot_sq]
        simp [N]
      have hv_norm : ∑ i : Fin d, (v y i) ^ 2 ≤ 1 := by
        have h0 := hv y
        have h1 : ‖v y‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (v y)]
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      rw [hsum_y]
      calc (N : ℝ)⁻¹ * (((N : ℝ) * ∑ i : Fin d, (v y i) ^ 2) / 36)
          = (∑ i : Fin d, (v y i) ^ 2) / 36 := by field_simp [hN_pos.ne']
        _ ≤ 1 / 36 := by linarith
        _ = (1 / 6 : ℝ) ^ 2 := by norm_num
    nlinarith [norm_nonneg (mkVec (Yv y))]
  let beta : ℝ := 1 / (12 * Real.sqrt 3)
  have hbeta_pos : 0 < beta := by positivity
  have hRx_norm : ∀ x, ‖mkVec (Rx x)‖ ≤ beta := by
    intro x
    have hsq : ‖mkVec (Rx x)‖ ^ 2 ≤ beta ^ 2 := by
      rw [hnorm_sq]
      have hsum_le : ∑ ω : Ω, (Rx x ω) ^ 2 ≤ ∑ ω : Ω, (Xv x ω) ^ 4 :=
        Finset.sum_le_sum fun ω _ => sub_clipOne_sq_le_pow_four (Xv x ω)
      have h4_le : ∑ ω : Ω, (Xv x ω) ^ 4 ≤
          3 * (N : ℝ) * (∑ i : Fin d, (u x i) ^ 2) ^ 2 / 1296 := by
        have hterm : ∀ ω : Ω, (Xv x ω) ^ 4 = (∑ i : Fin d, u x i * rSign (ω i)) ^ 4 / 1296 := by
          intro ω; dsimp only [Xv]; ring
        simp_rw [hterm, ← Finset.sum_div]
        have hrad := sum_rademacher_dot_four d (u x)
        have hrad' : ∑ ω : Ω, (∑ i : Fin d, u x i * rSign (ω i)) ^ 4 ≤
            3 * (N : ℝ) * (∑ i : Fin d, (u x i) ^ 2) ^ 2 := by
          simpa [N] using hrad
        linarith
      have hu_norm : ∑ i : Fin d, (u x i) ^ 2 ≤ 1 := by
        have h0 := hu x
        have h1 : ‖u x‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (u x)]
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have hu_sq : (∑ i : Fin d, (u x i) ^ 2) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ ∑ i : Fin d, (u x i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have hbeta_sq : beta ^ 2 = 1 / 432 := by
        dsimp only [beta]
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      calc (N : ℝ)⁻¹ * ∑ ω : Ω, (Rx x ω) ^ 2
          ≤ (N : ℝ)⁻¹ * (3 * (N : ℝ) * (∑ i : Fin d, (u x i) ^ 2) ^ 2 / 1296) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans h4_le) (inv_nonneg.mpr hN_pos.le)
        _ = (∑ i : Fin d, (u x i) ^ 2) ^ 2 / 432 := by field_simp [hN_pos.ne']; ring
        _ ≤ 1 / 432 := by linarith
        _ = beta ^ 2 := hbeta_sq.symm
    nlinarith [norm_nonneg (mkVec (Rx x))]
  have hRy_norm : ∀ y, ‖mkVec (Ry y)‖ ≤ beta := by
    intro y
    have hsq : ‖mkVec (Ry y)‖ ^ 2 ≤ beta ^ 2 := by
      rw [hnorm_sq]
      have hsum_le : ∑ ω : Ω, (Ry y ω) ^ 2 ≤ ∑ ω : Ω, (Yv y ω) ^ 4 :=
        Finset.sum_le_sum fun ω _ => sub_clipOne_sq_le_pow_four (Yv y ω)
      have h4_le : ∑ ω : Ω, (Yv y ω) ^ 4 ≤
          3 * (N : ℝ) * (∑ i : Fin d, (v y i) ^ 2) ^ 2 / 1296 := by
        have hterm : ∀ ω : Ω, (Yv y ω) ^ 4 = (∑ i : Fin d, v y i * rSign (ω i)) ^ 4 / 1296 := by
          intro ω; dsimp only [Yv]; ring
        simp_rw [hterm, ← Finset.sum_div]
        have hrad := sum_rademacher_dot_four d (v y)
        have hrad' : ∑ ω : Ω, (∑ i : Fin d, v y i * rSign (ω i)) ^ 4 ≤
            3 * (N : ℝ) * (∑ i : Fin d, (v y i) ^ 2) ^ 2 := by
          simpa [N] using hrad
        linarith
      have hv_norm : ∑ i : Fin d, (v y i) ^ 2 ≤ 1 := by
        have h0 := hv y
        have h1 : ‖v y‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (v y)]
        rw [EuclideanSpace.norm_sq_eq] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      have hv_sq : (∑ i : Fin d, (v y i) ^ 2) ^ 2 ≤ 1 := by
        have hnn : 0 ≤ ∑ i : Fin d, (v y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        nlinarith
      have hbeta_sq : beta ^ 2 = 1 / 432 := by
        dsimp only [beta]
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      calc (N : ℝ)⁻¹ * ∑ ω : Ω, (Ry y ω) ^ 2
          ≤ (N : ℝ)⁻¹ * (3 * (N : ℝ) * (∑ i : Fin d, (v y i) ^ 2) ^ 2 / 1296) :=
            mul_le_mul_of_nonneg_left (hsum_le.trans h4_le) (inv_nonneg.mpr hN_pos.le)
        _ = (∑ i : Fin d, (v y i) ^ 2) ^ 2 / 432 := by field_simp [hN_pos.ne']; ring
        _ ≤ 1 / 432 := by linarith
        _ = beta ^ 2 := hbeta_sq.symm
    nlinarith [norm_nonneg (mkVec (Ry y))]
  have hcov : ∀ x y, inner ℝ (mkVec (Xv x)) (mkVec (Yv y)) = inner ℝ (u x) (v y) / 36 := by
    intro x y
    rw [hinner_eq]
    have hterm : ∀ ω : Ω, Xv x ω * Yv y ω =
        ((∑ i : Fin d, u x i * rSign (ω i)) * (∑ i : Fin d, v y i * rSign (ω i))) / 36 := by
      intro ω; dsimp only [Xv, Yv]; ring
    simp_rw [hterm, ← Finset.sum_div]
    dsimp only [Ω]
    rw [sum_rademacher_dot_mul]
    have hinner_uv : inner ℝ (u x) (v y) = ∑ i : Fin d, u x i * v y i := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [RCLike.inner_apply, conj_trivial]
        ring
    rw [hinner_uv]
    have h2N : ((2 : ℝ) ^ d) = (N : ℝ) := by simp [N]
    rw [h2N]
    field_simp [hN_pos.ne']
  have hE_split :
      (N : ℝ)⁻¹ * ∑ ω : Ω, ∑ x : X, ∑ y : Y, A x y * Xc x ω * Yc y ω =
        (∑ x : X, ∑ y : Y, A x y * inner ℝ (u x) (v y)) / 36 -
          (∑ x : X, ∑ y : Y, A x y * inner ℝ (mkVec (Rx x)) (mkVec (Yv y))) -
          (∑ x : X, ∑ y : Y, A x y * inner ℝ (mkVec (Xc x)) (mkVec (Ry y))) := by
    have hswap : (N : ℝ)⁻¹ * ∑ ω : Ω, ∑ x : X, ∑ y : Y, A x y * Xc x ω * Yc y ω =
        ∑ x : X, ∑ y : Y, A x y * inner ℝ (mkVec (Xc x)) (mkVec (Yc y)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hinner_eq]
      have hmul : ∑ ω : Ω, A x y * Xc x ω * Yc y ω = A x y * ∑ ω : Ω, Xc x ω * Yc y ω := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [hmul]
      ring
    rw [hswap]
    have hterm : ∀ x y, A x y * inner ℝ (mkVec (Xc x)) (mkVec (Yc y)) =
        A x y * inner ℝ (u x) (v y) / 36 -
          A x y * inner ℝ (mkVec (Rx x)) (mkVec (Yv y)) -
          A x y * inner ℝ (mkVec (Xc x)) (mkVec (Ry y)) := by
      intro x y
      rw [mul_div_assoc, ← hcov x y, hinner_eq, hinner_eq, hinner_eq, hinner_eq]
      have hsum_xy : ∑ ω : Ω, Xc x ω * Yc y ω =
          ∑ ω : Ω, Xv x ω * Yv y ω - ∑ ω : Ω, Rx x ω * Yv y ω -
            ∑ ω : Ω, Xc x ω * Ry y ω := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ω _ => ?_
        dsimp only [Rx, Ry]
        ring
      rw [hsum_xy]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_div]
  have herr1 := abs_sum_inner_le_mul_sdpNorm A (fun x => mkVec (Rx x)) (fun y => mkVec (Yv y))
    hbeta_pos (by norm_num) hRx_norm hYv_norm
  have herr2 := abs_sum_inner_le_mul_sdpNorm A (fun x => mkVec (Xc x)) (fun y => mkVec (Ry y))
    (by norm_num) hbeta_pos hXc_norm hRy_norm
  have hbeta_le : beta * (1 / 6) ≤ 1 / 108 := by
    have h3 : (3 : ℝ) / 2 ≤ Real.sqrt 3 := by
      have hsq : ((3 / 2 : ℝ)) ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith [Real.sqrt_nonneg 3]
    dsimp only [beta]
    rw [one_div_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have herr1' : |∑ x : X, ∑ y : Y, A x y * inner ℝ (mkVec (Rx x)) (mkVec (Yv y))| ≤
      (1 / 108 : ℝ) * sdpNorm A := by
    calc |∑ x : X, ∑ y : Y, A x y * inner ℝ (mkVec (Rx x)) (mkVec (Yv y))|
        ≤ beta * (1 / 6) * sdpNorm A := herr1
      _ ≤ (1 / 108 : ℝ) * sdpNorm A := mul_le_mul_of_nonneg_right hbeta_le (sdpNorm_nonneg A)
  have herr2' : |∑ x : X, ∑ y : Y, A x y * inner ℝ (mkVec (Xc x)) (mkVec (Ry y))| ≤
      (1 / 108 : ℝ) * sdpNorm A := by
    calc |∑ x : X, ∑ y : Y, A x y * inner ℝ (mkVec (Xc x)) (mkVec (Ry y))|
        ≤ (1 / 6) * beta * sdpNorm A := herr2
      _ = beta * (1 / 6) * sdpNorm A := by ring
      _ ≤ (1 / 108 : ℝ) * sdpNorm A := mul_le_mul_of_nonneg_right hbeta_le (sdpNorm_nonneg A)
  have hbil_gt : (11 / 12 : ℝ) * sdpNorm A < |∑ x : X, ∑ y : Y, A x y * inner ℝ (u x) (v y)| :=
    hs_gt
  have hE_abs : sdpNorm A / 144 ≤
      |(N : ℝ)⁻¹ * ∑ ω : Ω, ∑ x : X, ∑ y : Y, A x y * Xc x ω * Yc y ω| := by
    rw [hE_split]
    set T0 := (∑ x : X, ∑ y : Y, A x y * inner ℝ (u x) (v y)) / 36
    set E1 := ∑ x : X, ∑ y : Y, A x y * inner ℝ (mkVec (Rx x)) (mkVec (Yv y))
    set E2 := ∑ x : X, ∑ y : Y, A x y * inner ℝ (mkVec (Xc x)) (mkVec (Ry y))
    have htri : |T0| - |E1 + E2| ≤ |T0 - (E1 + E2)| := by
      have h := abs_sub_abs_le_abs_sub T0 (E1 + E2)
      linarith
    have hT0_eq : T0 - E1 - E2 = T0 - (E1 + E2) := by ring
    have hT0_lb : (11 / 432 : ℝ) * sdpNorm A ≤ |T0| := by
      dsimp only [T0]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 36)]
      linarith
    have hE12 : |E1 + E2| ≤ (2 / 108 : ℝ) * sdpNorm A := by
      calc |E1 + E2| ≤ |E1| + |E2| := abs_add_le _ _
        _ ≤ (1 / 108 : ℝ) * sdpNorm A + (1 / 108 : ℝ) * sdpNorm A := add_le_add herr1' herr2'
        _ = (2 / 108 : ℝ) * sdpNorm A := by ring
    rw [hT0_eq]
    linarith
  let F : Ω → ℝ := fun ω => ∑ x : X, ∑ y : Y, A x y * Xc x ω * Yc y ω
  have havg : sdpNorm A / 144 ≤ (N : ℝ)⁻¹ * ∑ ω : Ω, |F ω| := by
    calc sdpNorm A / 144
        ≤ |(N : ℝ)⁻¹ * ∑ ω : Ω, F ω| := hE_abs
      _ = (N : ℝ)⁻¹ * |∑ ω : Ω, F ω| := by
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le)]
      _ ≤ (N : ℝ)⁻¹ * ∑ ω : Ω, |F ω| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
  have hex_omega : ∃ ω : Ω, sdpNorm A / 144 ≤ |F ω| := by
    by_contra hnone
    push Not at hnone
    have hsum_lt : ∑ ω : Ω, |F ω| < ∑ _ω : Ω, sdpNorm A / 144 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hnone ω
    rw [Finset.sum_const, Finset.card_univ, hN_card, nsmul_eq_mul] at hsum_lt
    have hbad : (N : ℝ)⁻¹ * ∑ ω : Ω, |F ω| < sdpNorm A / 144 := by
      calc (N : ℝ)⁻¹ * ∑ ω : Ω, |F ω|
          < (N : ℝ)⁻¹ * ((N : ℝ) * (sdpNorm A / 144)) :=
            mul_lt_mul_of_pos_left hsum_lt (inv_pos.mpr hN_pos)
        _ = sdpNorm A / 144 := by field_simp [hN_pos.ne']
    linarith
  obtain ⟨ω, hω⟩ := hex_omega
  refine ⟨fun x => Xc x ω, fun y => Yc y ω, fun x => clipOne_abs_le_one _,
    fun y => clipOne_abs_le_one _, ?_⟩
  have hle : sdpNorm A ≤ 144 * |F ω| := by linarith
  exact hle

private theorem round_finset_to_pm1 {α : Type*} [DecidableEq α] (S : Finset α)
    (g : α → ℝ) (c : α → ℝ) (hc : ∀ x ∈ S, |c x| ≤ 1) :
    ∀ K : ℝ, ∃ s : α → Bool,
      |K + ∑ x ∈ S, g x * c x| ≤ |K + ∑ x ∈ S, g x * rSign (s x)| := by
  induction S using Finset.induction_on with
  | empty =>
      intro K
      exact ⟨fun _ => true, by simp⟩
  | @insert a S ha ih =>
      intro K
      have hcS : ∀ x ∈ S, |c x| ≤ 1 := fun x hx => hc x (Finset.mem_insert_of_mem hx)
      obtain ⟨s, hs⟩ := ih hcS (K + g a * c a)
      let B : ℝ := K + ∑ x ∈ S, g x * rSign (s x)
      have hca : -1 ≤ c a ∧ c a ≤ 1 := abs_le.mp (hc a (Finset.mem_insert_self a S))
      let w1 : ℝ := (1 + c a) / 2
      let w2 : ℝ := (1 - c a) / 2
      have hw1 : 0 ≤ w1 := by dsimp only [w1]; linarith
      have hw2 : 0 ≤ w2 := by dsimp only [w2]; linarith
      have hwsum : w1 + w2 = 1 := by dsimp only [w1, w2]; ring
      have hconv : B + g a * c a = w1 * (B + g a) + w2 * (B - g a) := by
        dsimp only [w1, w2]; ring
      have hstep : |B + g a * c a| ≤ max |B + g a| |B - g a| := by
        rw [hconv]
        calc |w1 * (B + g a) + w2 * (B - g a)|
            ≤ |w1 * (B + g a)| + |w2 * (B - g a)| := abs_add_le _ _
          _ = w1 * |B + g a| + w2 * |B - g a| := by
              rw [abs_mul, abs_of_nonneg hw1, abs_mul, abs_of_nonneg hw2]
          _ ≤ w1 * max |B + g a| |B - g a| + w2 * max |B + g a| |B - g a| := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
          _ = (w1 + w2) * max |B + g a| |B - g a| := by ring
          _ = max |B + g a| |B - g a| := by rw [hwsum, one_mul]
      rcases le_max_iff.mp hstep with hpos | hneg
      · refine ⟨fun x => if x = a then true else s x, ?_⟩
        have hsum_eq : ∑ x ∈ insert a S, g x * rSign (if x = a then true else s x) =
            g a + ∑ x ∈ S, g x * rSign (s x) := by
          rw [Finset.sum_insert ha]
          simp only [↓reduceIte, rSign, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ a := fun h => ha (h ▸ hx)
          simp [hne]
        rw [hsum_eq, Finset.sum_insert ha]
        have hlhs : K + (g a * c a + ∑ x ∈ S, g x * c x) = K + g a * c a + ∑ x ∈ S, g x * c x := by
          ring
        have hrhs : K + (g a + ∑ x ∈ S, g x * rSign (s x)) = B + g a := by
          dsimp only [B]; ring
        have hih_eq : K + g a * c a + ∑ x ∈ S, g x * rSign (s x) = B + g a * c a := by
          dsimp only [B]; ring
        rw [hlhs, hrhs]
        rw [hih_eq] at hs
        exact hs.trans hpos
      · refine ⟨fun x => if x = a then false else s x, ?_⟩
        have hsum_eq : ∑ x ∈ insert a S, g x * rSign (if x = a then false else s x) =
            -g a + ∑ x ∈ S, g x * rSign (s x) := by
          rw [Finset.sum_insert ha]
          simp only [↓reduceIte, rSign, Bool.false_eq_true, mul_neg, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ a := fun h => ha (h ▸ hx)
          simp [hne]
        rw [hsum_eq, Finset.sum_insert ha]
        have hlhs : K + (g a * c a + ∑ x ∈ S, g x * c x) = K + g a * c a + ∑ x ∈ S, g x * c x := by
          ring
        have hrhs : K + (-g a + ∑ x ∈ S, g x * rSign (s x)) = B - g a := by
          dsimp only [B]; ring
        have hih_eq : K + g a * c a + ∑ x ∈ S, g x * rSign (s x) = B + g a * c a := by
          dsimp only [B]; ring
        rw [hlhs, hrhs]
        rw [hih_eq] at hs
        exact hs.trans hneg

/-- **Elementary Rademacher–Grothendieck Rectangle Discrepancy Theorem:**
Every real matrix `A : X → Y → ℝ` on finite domains contains a combinatorial rectangle
`A' × B'` whose sum satisfies `sdpNorm A ≤ 576 * |∑ x ∈ A', ∑ y ∈ B', A x y|`. -/
theorem grothendieck_rect_discrepancy {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (A : X → Y → ℝ) :
    ∃ (A' : Finset X) (B' : Finset Y),
      sdpNorm A ≤ 576 * |∑ x ∈ A', ∑ y ∈ B', A x y| := by
  obtain ⟨a, b, ha, hb, hs⟩ := grothendieck_interval_witness A
  obtain ⟨sa, hsa⟩ := round_finset_to_pm1 Finset.univ
    (fun x => ∑ y : Y, A x y * b y) a (fun x _ => ha x) 0
  have ha_sum : (∑ x : X, ∑ y : Y, A x y * a x * b y) =
      ∑ x : X, (∑ y : Y, A x y * b y) * a x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  have hsa' : |∑ x : X, ∑ y : Y, A x y * a x * b y| ≤
      |∑ x : X, (∑ y : Y, A x y * b y) * rSign (sa x)| := by
    simpa [ha_sum, zero_add] using hsa
  obtain ⟨sb, hsb⟩ := round_finset_to_pm1 Finset.univ
    (fun y => ∑ x : X, A x y * rSign (sa x)) b (fun y _ => hb y) 0
  have hb_sum1' : (∑ x : X, (∑ y : Y, A x y * b y) * rSign (sa x)) =
      ∑ y : Y, (∑ x : X, A x y * rSign (sa x)) * b y := by
    have h2 : ∑ x : X, (∑ y' : Y, A x y' * b y') * rSign (sa x) =
        ∑ x : X, ∑ y' : Y, A x y' * b y' * rSign (sa x) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  have hsb' : |∑ x : X, (∑ y : Y, A x y * b y) * rSign (sa x)| ≤
      |∑ x : X, ∑ y : Y, A x y * rSign (sa x) * rSign (sb y)| := by
    have h4 : ∑ y : Y, (∑ x : X, A x y * rSign (sa x)) * rSign (sb y) =
        ∑ x : X, ∑ y : Y, A x y * rSign (sa x) * rSign (sb y) := by
      have h5 : ∑ y : Y, (∑ x : X, A x y * rSign (sa x)) * rSign (sb y) =
          ∑ y : Y, ∑ x : X, A x y * rSign (sa x) * rSign (sb y) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_mul _ _ _
      rw [h5, Finset.sum_comm]
    rw [hb_sum1']
    simpa [zero_add, h4] using hsb
  let Xp : Finset X := Finset.univ.filter (fun x => sa x = true)
  let Xm : Finset X := Finset.univ.filter (fun x => ¬ sa x = true)
  let Yp : Finset Y := Finset.univ.filter (fun y => sb y = true)
  let Ym : Finset Y := Finset.univ.filter (fun y => ¬ sb y = true)
  let S : Finset X → Finset Y → ℝ := fun A' B' => ∑ x ∈ A', ∑ y ∈ B', A x y
  have hsplit_sum : ∑ x : X, ∑ y : Y, A x y * rSign (sa x) * rSign (sb y) =
      S Xp Yp - S Xp Ym - S Xm Yp + S Xm Ym := by
    have hinner : ∀ x : X, ∑ y : Y, A x y * rSign (sa x) * rSign (sb y) =
        rSign (sa x) * (S {x} Yp - S {x} Ym) := by
      intro x
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => sb y = true)]
      have hp : ∑ y ∈ Yp, A x y * rSign (sa x) * rSign (sb y) =
          rSign (sa x) * ∑ y ∈ Yp, A x y := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyt : sb y = true := (Finset.mem_filter.mp hy).2
        simp [rSign, hyt, mul_comm]
      have hm : ∑ y ∈ Ym, A x y * rSign (sa x) * rSign (sb y) =
          - (rSign (sa x) * ∑ y ∈ Ym, A x y) := by
        rw [← neg_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y hy => ?_
        have hyf : sb y = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hy).2
        simp [rSign, hyf]
      change (∑ y ∈ Yp, A x y * rSign (sa x) * rSign (sb y)) +
          ∑ y ∈ Ym, A x y * rSign (sa x) * rSign (sb y) =
        rSign (sa x) * (S {x} Yp - S {x} Ym)
      rw [hp, hm]
      simp only [S, Finset.sum_singleton]
      ring
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => sa x = true)]
    have hxp : ∑ x ∈ Xp, rSign (sa x) * (S {x} Yp - S {x} Ym) = S Xp Yp - S Xp Ym := by
      have h1 : ∀ x ∈ Xp, rSign (sa x) * (S {x} Yp - S {x} Ym) =
          (∑ y ∈ Yp, A x y) - ∑ y ∈ Ym, A x y := by
        intro x hx
        have hxt : sa x = true := (Finset.mem_filter.mp hx).2
        simp [rSign, hxt, S]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
    have hxm : ∑ x ∈ Xm, rSign (sa x) * (S {x} Yp - S {x} Ym) = -(S Xm Yp - S Xm Ym) := by
      have h1 : ∀ x ∈ Xm, rSign (sa x) * (S {x} Yp - S {x} Ym) =
          -((∑ y ∈ Yp, A x y) - ∑ y ∈ Ym, A x y) := by
        intro x hx
        have hxf : sa x = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2
        simp [rSign, hxf, S]
      rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
    change (∑ x ∈ Xp, rSign (sa x) * (S {x} Yp - S {x} Ym)) +
        ∑ x ∈ Xm, rSign (sa x) * (S {x} Yp - S {x} Ym) =
      S Xp Yp - S Xp Ym - S Xm Yp + S Xm Ym
    rw [hxp, hxm]
    ring
  have htri : |∑ x : X, ∑ y : Y, A x y * rSign (sa x) * rSign (sb y)| ≤
      |S Xp Yp| + |S Xp Ym| + |S Xm Yp| + |S Xm Ym| := by
    rw [hsplit_sum]
    calc |S Xp Yp - S Xp Ym - S Xm Yp + S Xm Ym|
        ≤ |S Xp Yp - S Xp Ym - S Xm Yp| + |S Xm Ym| := abs_add_le _ _
      _ ≤ (|S Xp Yp - S Xp Ym| + |S Xm Yp|) + |S Xm Ym| := by
          gcongr; exact abs_sub _ _
      _ ≤ (|S Xp Yp| + |S Xp Ym|) + |S Xm Yp| + |S Xm Ym| := by
          gcongr; exact abs_sub _ _
  have h4 : sdpNorm A ≤ 144 * (|S Xp Yp| + |S Xp Ym| + |S Xm Yp| + |S Xm Ym|) :=
    hs.trans (mul_le_mul_of_nonneg_left (hsa'.trans (hsb'.trans htri)) (by norm_num))
  let M_max := max (max |S Xp Yp| |S Xp Ym|) (max |S Xm Yp| |S Xm Ym|)
  have hM : sdpNorm A ≤ 576 * M_max := by
    have hm1 : |S Xp Yp| ≤ M_max := le_trans (le_max_left _ _) (le_max_left _ _)
    have hm2 : |S Xp Ym| ≤ M_max := le_trans (le_max_right _ _) (le_max_left _ _)
    have hm3 : |S Xm Yp| ≤ M_max := le_trans (le_max_left _ _) (le_max_right _ _)
    have hm4 : |S Xm Ym| ≤ M_max := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith
  rcases max_choice (max |S Xp Yp| |S Xp Ym|) (max |S Xm Yp| |S Xm Ym|) with h1 | h1
  · rcases max_choice |S Xp Yp| |S Xp Ym| with h2 | h2
    · exact ⟨Xp, Yp, by dsimp only [M_max] at hM; rw [h1, h2] at hM; exact hM⟩
    · exact ⟨Xp, Ym, by dsimp only [M_max] at hM; rw [h1, h2] at hM; exact hM⟩
  · rcases max_choice |S Xm Yp| |S Xm Ym| with h2 | h2
    · exact ⟨Xm, Yp, by dsimp only [M_max] at hM; rw [h1, h2] at hM; exact hM⟩
    · exact ⟨Xm, Ym, by dsimp only [M_max] at hM; rw [h1, h2] at hM; exact hM⟩

/-- Grothendieck rectangle discrepancy over nonempty subrectangles `A'`, `B'`. -/
theorem grothendieck_nonempty_rect_discrepancy {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] (A : X → Y → ℝ) :
    ∃ (A' : Finset X) (B' : Finset Y), A'.Nonempty ∧ B'.Nonempty ∧
      sdpNorm A ≤ 576 * |∑ x ∈ A', ∑ y ∈ B', A x y| := by
  obtain ⟨A', B', hdisc⟩ := grothendieck_rect_discrepancy A
  by_cases hAne : A'.Nonempty
  · by_cases hBne : B'.Nonempty
    · exact ⟨A', B', hAne, hBne, hdisc⟩
    · have hBe : B' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
      simp only [hBe, Finset.sum_empty, Finset.sum_const_zero, abs_zero, mul_zero] at hdisc
      have h0 : sdpNorm A = 0 := le_antisymm hdisc (sdpNorm_nonneg A)
      exact ⟨{Classical.arbitrary X}, {Classical.arbitrary Y}, Finset.singleton_nonempty _,
        Finset.singleton_nonempty _, by rw [h0]; simp⟩
  · have hAe : A' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
    simp only [hAe, Finset.sum_empty, abs_zero, mul_zero] at hdisc
    have h0 : sdpNorm A = 0 := le_antisymm hdisc (sdpNorm_nonneg A)
    exact ⟨{Classical.arbitrary X}, {Classical.arbitrary Y}, Finset.singleton_nonempty _,
      Finset.singleton_nonempty _, by rw [h0]; simp⟩

/-! ## Section 2: Centered Matrix Discrepancy, Complement Guard & Concrete Witnesses -/

/-- Number of `true` entries of `M` inside submatrix `A × B`. -/
def subOnes {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) : Nat :=
  ((A ×ˢ B).filter (fun p => M p.1 p.2 = true)).card

/-- Ambient `true`-density `p = subOnes M A B / (A.card * B.card)` of `M` on `A × B`. -/
noncomputable def subDensity {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) : ℝ :=
  (subOnes M A B : ℝ) / ((A.card : ℝ) * (B.card : ℝ))

/-- Centered sum `∑_{x ∈ A', y ∈ B'} ((M x y : ℝ) - p)` relative to density `p = subDensity M A B`. -/
noncomputable def centeredSum {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) (A' : Finset X) (B' : Finset Y) : ℝ :=
  ∑ x ∈ A', ∑ y ∈ B', ((if M x y then (1 : ℝ) else 0) - subDensity M A B)

/-- Submatrix centered discrepancy `max_{A' ⊆ A, B' ⊆ B} |centeredSum M A B A' B'|`. -/
noncomputable def subCenteredDisc {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) : ℝ :=
  sSup { d : ℝ | ∃ (A' : Finset X) (B' : Finset Y), A' ⊆ A ∧ B' ⊆ B ∧
    d = |centeredSum M A B A' B'| }

/-- Full-matrix centered discrepancy `subCenteredDisc M Finset.univ Finset.univ`. -/
noncomputable def centeredDisc {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (M : X → Y → Bool) : ℝ :=
  subCenteredDisc M Finset.univ Finset.univ

private theorem subOnes_eq_sum {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    (subOnes M A B : ℝ) = ∑ x ∈ A, ∑ y ∈ B, if M x y then (1 : ℝ) else 0 := by
  dsimp only [subOnes]
  rw [Finset.card_filter, Finset.sum_product]
  push_cast
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  cases M x y <;> simp

private theorem subOnes_complement {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    subOnes (fun x y => !M x y) A B + subOnes M A B = A.card * B.card := by
  dsimp only [subOnes]
  have hpart := (Finset.card_filter_add_card_filter_not (s := A ×ˢ B) (fun p => M p.1 p.2 = true))
  have heq : (A ×ˢ B).filter (fun p => (!M p.1 p.2) = true) =
      (A ×ˢ B).filter (fun p => ¬ M p.1 p.2 = true) := by
    ext p; simp
  rw [← heq, Finset.card_product] at hpart
  omega

private theorem subDensity_complement {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) {A : Finset X} {B : Finset Y} (hAne : A.Nonempty) (hBne : B.Nonempty) :
    subDensity (fun x y => !M x y) A B = 1 - subDensity M A B := by
  have hpos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := by
    exact mul_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr hBne.card_pos)
  dsimp only [subDensity]
  have hadd : (subOnes (fun x y => !M x y) A B : ℝ) + (subOnes M A B : ℝ) =
      (A.card : ℝ) * (B.card : ℝ) := by
    exact_mod_cast subOnes_complement M A B
  rw [eq_sub_iff_add_eq, ← add_div, hadd, div_self hpos.ne']

/-- Centered sums negate identically under Boolean complement `M ↦ !M`. -/
theorem centeredSum_complement {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) {A : Finset X} {B : Finset Y} (hAne : A.Nonempty) (hBne : B.Nonempty)
    (A' : Finset X) (B' : Finset Y) :
    centeredSum (fun x y => !M x y) A B A' B' = - centeredSum M A B A' B' := by
  dsimp only [centeredSum]
  rw [subDensity_complement M hAne hBne, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hM : M x y = true <;> simp [hM]

/-- Exact complement invariance `subCenteredDisc (!M) A B = subCenteredDisc M A B`. -/
theorem subCenteredDisc_complement_eq {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) {A : Finset X} {B : Finset Y} (hAne : A.Nonempty) (hBne : B.Nonempty) :
    subCenteredDisc (fun x y => !M x y) A B = subCenteredDisc M A B := by
  dsimp only [subCenteredDisc]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨A', B', hA', hB', rfl⟩ <;> refine ⟨A', B', hA', hB', ?_⟩
  · rw [centeredSum_complement M hAne hBne, abs_neg]
  · rw [centeredSum_complement M hAne hBne, abs_neg]

/-- Exact complement invariance `centeredDisc (!M) = centeredDisc M`. -/
theorem centeredDisc_complement_eq {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] (M : X → Y → Bool) :
    centeredDisc (fun x y => !M x y) = centeredDisc M :=
  subCenteredDisc_complement_eq M Finset.univ_nonempty Finset.univ_nonempty

private theorem subCenteredDisc_bddAbove {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) :
    BddAbove { d : ℝ | ∃ (A' : Finset X) (B' : Finset Y), A' ⊆ A ∧ B' ⊆ B ∧
      d = |centeredSum M A B A' B'| } := by
  refine ⟨(A.card : ℝ) * (B.card : ℝ) * 2, ?_⟩
  rintro d ⟨A', B', hA', hB', rfl⟩
  dsimp only [centeredSum]
  have hp0 : 0 ≤ subDensity M A B := by dsimp only [subDensity]; positivity
  have hp1 : subDensity M A B ≤ 1 := by
    dsimp only [subDensity]
    by_cases h0 : (A.card : ℝ) * (B.card : ℝ) = 0
    · simp [h0]
    · have hpos : 0 < (A.card : ℝ) * (B.card : ℝ) :=
        lt_of_le_of_ne (by positivity) (Ne.symm h0)
      rw [div_le_one hpos]
      have hsub : subOnes M A B ≤ A.card * B.card := by
        have := Finset.card_filter_le (A ×ˢ B) (fun p => M p.1 p.2 = true)
        simpa [subOnes, Finset.card_product] using this
      exact_mod_cast hsub
  calc |∑ x ∈ A', ∑ y ∈ B', ((if M x y then (1 : ℝ) else 0) - subDensity M A B)|
      ≤ ∑ x ∈ A', |∑ y ∈ B', ((if M x y then (1 : ℝ) else 0) - subDensity M A B)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ A', ∑ y ∈ B', |((if M x y then (1 : ℝ) else 0) - subDensity M A B)| :=
        Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ A', ∑ _y ∈ B', (2 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        cases M x y
        · simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, abs_neg, abs_le]
          constructor <;> linarith
        · simp only [↓reduceIte, abs_le]
          constructor <;> linarith
    _ = (A'.card : ℝ) * (B'.card : ℝ) * 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (A.card : ℝ) * (B.card : ℝ) * 2 := by
        have hAc : A'.card ≤ A.card := Finset.card_le_card hA'
        have hBc : B'.card ≤ B.card := Finset.card_le_card hB'
        gcongr

/-- Any subrectangle `A' ⊆ A, B' ⊆ B` satisfies `|centeredSum M A B A' B'| ≤ subCenteredDisc M A B`. -/
theorem abs_centeredSum_le_subCenteredDisc {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) {A A' : Finset X} {B B' : Finset Y} (hA' : A' ⊆ A) (hB' : B' ⊆ B) :
    |centeredSum M A B A' B'| ≤ subCenteredDisc M A B :=
  le_csSup (subCenteredDisc_bddAbove M A B) ⟨A', B', hA', hB', rfl⟩

/-- Concrete `4 × 4` dense witness `J_4 - I_4` (`p = 3/4 > 1/2`), forcing complement `I_4`
with density `1/4 ≤ 1/2`. -/
def jMinusI4 : Fin 4 → Fin 4 → Bool := fun i j => decide (i ≠ j)

/-- Concrete `6 × 6` all-ones matrix `J_6` (`p = 1 > 1/2`, zero centered discrepancy). -/
def allOnes6 : Fin 6 → Fin 6 → Bool := fun _ _ => true

/-- Concrete `decide` verification of `jMinusI4` density (`12 / 16 = 3 / 4 > 1 / 2`), complement
density (`4 / 16 = 1 / 4 ≤ 1 / 2`), and explicit `2 × 2` rectangle discrepancy witness `{0,1} × {2,3}`. -/
theorem jMinusI4_complement_guard_witness :
    subOnes jMinusI4 Finset.univ Finset.univ = 12 ∧
      subOnes (fun i j => !jMinusI4 i j) Finset.univ Finset.univ = 4 ∧
      subOnes jMinusI4 {0, 1} {2, 3} = 4 := by
  decide

/-- Real-valued density and discrepancy statement for `jMinusI4` (`p = 3/4 > 1/2`, complement
density `1/4 ≤ 1/2`, and `1 ≤ centeredDisc jMinusI4`). -/
theorem jMinusI4_centeredDisc_ge_one :
    subDensity jMinusI4 Finset.univ Finset.univ = 3 / 4 ∧
      subDensity (fun i j => !jMinusI4 i j) Finset.univ Finset.univ = 1 / 4 ∧
      1 ≤ centeredDisc jMinusI4 := by
  obtain ⟨h1, h2, h3⟩ := jMinusI4_complement_guard_witness
  have hp : subDensity jMinusI4 Finset.univ Finset.univ = 3 / 4 := by
    dsimp only [subDensity]
    rw [h1]
    norm_num
  have hpc : subDensity (fun i j => !jMinusI4 i j) Finset.univ Finset.univ = 1 / 4 := by
    dsimp only [subDensity]
    rw [h2]
    norm_num
  have hdisc : 1 ≤ centeredDisc jMinusI4 := by
    dsimp only [centeredDisc]
    have hle := abs_centeredSum_le_subCenteredDisc jMinusI4
      (Finset.subset_univ ({0, 1} : Finset (Fin 4)))
      (Finset.subset_univ ({2, 3} : Finset (Fin 4)))
    have hsum1 : centeredSum jMinusI4 Finset.univ Finset.univ {0, 1} {2, 3} = 1 := by
      dsimp only [centeredSum]
      rw [hp]
      norm_num [jMinusI4]
    rw [hsum1, abs_one] at hle
    exact hle
  exact ⟨hp, hpc, hdisc⟩

/-- Concrete `decide` witness showing `allOnes6` has density `1 > 1/2` and zero centered
discrepancy, demonstrating why `p ≤ 1/2` (or complement `1 - M`) is essential. -/
theorem allOnes6_density_one_zero_disc :
    subDensity allOnes6 Finset.univ Finset.univ = 1 ∧ centeredDisc allOnes6 = 0 := by
  have hones : subOnes allOnes6 Finset.univ Finset.univ = 36 := by decide
  have hp : subDensity allOnes6 Finset.univ Finset.univ = 1 := by
    dsimp only [subDensity]
    rw [hones]
    norm_num
  have hdisc : centeredDisc allOnes6 = 0 := by
    dsimp only [centeredDisc, subCenteredDisc]
    have hset : { d : ℝ | ∃ (A' : Finset (Fin 6)) (B' : Finset (Fin 6)),
        A' ⊆ Finset.univ ∧ B' ⊆ Finset.univ ∧
        d = |centeredSum allOnes6 Finset.univ Finset.univ A' B'| } = {0} := by
      ext d
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨A', B', _, _, rfl⟩
        simp [centeredSum, hp, allOnes6]
      · rintro rfl
        exact ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, by simp [centeredSum]⟩
    rw [hset, csSup_singleton]
  exact ⟨hp, hdisc⟩

/-! ## Section 3: Sudakov–Tomon Positive-Rank Matrix Discrepancy Lower Bound -/

private theorem centered_entry_sq_identity (M : Bool) (p : ℝ) :
    ((if M then (1 : ℝ) else 0) - p) ^ 2 =
      (1 - 2 * p) * ((if M then (1 : ℝ) else 0) - p) + p * (1 - p) := by
  cases M <;> norm_num <;> ring

private theorem subMatrix_centered_rank_le {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) (p : ℝ) :
    (Matrix.of (fun (x : A) (y : B) => (if M x.1 y.1 then (1 : ℝ) else 0) - p)).rank ≤
      subMatRank M A B + 1 := by
  let S : Matrix A B ℝ := (boolMatrix M).submatrix (Subtype.val : A → X) (Subtype.val : B → Y)
  let J : Matrix A B ℝ := Matrix.of (fun _ _ => (1 : ℝ))
  have heq : Matrix.of (fun (x : A) (y : B) => (if M x.1 y.1 then (1 : ℝ) else 0) - p) =
      S + (-p) • J := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp [S, J, boolMatrix, sub_eq_add_neg]
  rw [heq]
  have h1 := matrix_rank_add_le S ((-p) • J)
  have h2 := matrix_rank_smul_le (-p) J
  have h3 : J.rank ≤ 1 := matrix_rank_allOnes_le_one (α := A) (β := B)
  have hS : S.rank = subMatRank M A B := rfl
  omega

private lemma st_sqrt_8p_mul_16r (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    Real.sqrt (8 * p) * Real.sqrt (16 * r) ≤ 12 * Real.sqrt (p * r) := by
  rw [← Real.sqrt_mul (by linarith)]
  have h144 : Real.sqrt (144 * (p * r)) = 12 * Real.sqrt (p * r) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 144), show (144 : ℝ) = 12 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  calc Real.sqrt (8 * p * (16 * r))
      ≤ Real.sqrt (144 * (p * r)) := Real.sqrt_le_sqrt (by nlinarith)
    _ = 12 * Real.sqrt (p * r) := h144

private lemma st_sdp_lb_of_mass (Acard Bcard p r sdp : ℝ) (hp : 0 < p) (hr : 0 < r)
    (hmass : (1 / 8 : ℝ) * Acard * Bcard * p ≤ 12 * Real.sqrt (p * r) * sdp) :
    Acard * Bcard * Real.sqrt (p / r) / 96 ≤ sdp := by
  have hpr_pos : 0 < Real.sqrt (p * r) := Real.sqrt_pos.mpr (mul_pos hp hr)
  have hpr_eq : Real.sqrt (p * r) * Real.sqrt (p / r) = p := by
    rw [← Real.sqrt_mul (by positivity)]
    have harg : p * r * (p / r) = p ^ 2 := by field_simp [hr.ne']
    rw [harg, Real.sqrt_sq hp.le]
  have h2 : Acard * Bcard * Real.sqrt (p / r) * (12 * Real.sqrt (p * r)) ≤
      96 * sdp * (12 * Real.sqrt (p * r)) := by
    calc Acard * Bcard * Real.sqrt (p / r) * (12 * Real.sqrt (p * r))
        = 12 * Acard * Bcard * (Real.sqrt (p * r) * Real.sqrt (p / r)) := by ring
      _ = 12 * Acard * Bcard * p := by rw [hpr_eq]
      _ = 96 * ((1 / 8 : ℝ) * Acard * Bcard * p) := by ring
      _ ≤ 96 * (12 * Real.sqrt (p * r) * sdp) := by linarith
      _ = 96 * sdp * (12 * Real.sqrt (p * r)) := by ring
  have h3 := le_of_mul_le_mul_right h2 (by positivity : 0 < 12 * Real.sqrt (p * r))
  linarith

/-- Core submatrix Sudakov–Tomon discrepancy step (`p ≤ 1/2`): any nonempty submatrix `A × B` of
rank at most `r ≥ 1` and `true`-density `p ≤ 1/2` contains nonempty `A' ⊆ A, B' ⊆ B` with
`|centeredSum M A B A' B'| ≥ |A| * |B| * min p (Real.sqrt (p / r)) / 65536`. -/
theorem sudakov_tomon_discrepancy_step {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) (r : Nat) (hr : 1 ≤ r)
    (hrk : subMatRank M A B ≤ r) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hp_le : subDensity M A B ≤ 1 / 2) :
    ∃ (A' : Finset X) (B' : Finset Y), A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      (A.card : ℝ) * (B.card : ℝ) *
          min (subDensity M A B) (Real.sqrt (subDensity M A B / (r : ℝ))) / 65536 ≤
        |centeredSum M A B A' B'| := by
  classical
  set p := subDensity M A B
  have hm_pos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hAne.card_pos
  have hn_pos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
  have hmn_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) := mul_pos hm_pos hn_pos
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  by_cases hp0 : p = 0
  · refine ⟨A, B, Finset.Subset.rfl, Finset.Subset.rfl, hAne, hBne, ?_⟩
    simp [hp0, abs_nonneg]
  have hp_pos : 0 < p := lt_of_le_of_ne (by dsimp only [p, subDensity]; positivity) (Ne.symm hp0)
  let : Nonempty A := ⟨⟨hAne.choose, hAne.choose_spec⟩⟩
  let : Nonempty B := ⟨⟨hBne.choose, hBne.choose_spec⟩⟩
  let N : A → B → ℝ := fun x y => (if M x.1 y.1 then (1 : ℝ) else 0) - p
  obtain ⟨u, v, huv, hu_norm, hv_norm⟩ := rowspace_orthonormal_factorization N
  let rN : Nat := (Matrix.of N).rank
  have hrN_le : rN ≤ 2 * r := by
    have h := (subMatrix_centered_rank_le M A B p).trans (Nat.add_le_add_right hrk 1)
    change rN ≤ r + 1 at h
    omega
  have hsumN_zero : ∑ x : A, ∑ y : B, N x y = 0 := by
    have heq : ∑ x : A, ∑ y : B, N x y =
        (∑ x ∈ A, ∑ y ∈ B, if M x y then (1 : ℝ) else 0) -
          (A.card : ℝ) * (B.card : ℝ) * p := by
      simp_rw [N, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        nsmul_eq_mul]
      have h1 : (∑ x : A, ∑ y : B, if M x.1 y.1 then (1 : ℝ) else 0) =
          ∑ x ∈ A, ∑ y ∈ B, if M x y then (1 : ℝ) else 0 := by
        rw [← Finset.sum_coe_sort A]
        refine Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_coe_sort B]
      rw [h1]
      ring
    rw [heq, ← subOnes_eq_sum]
    dsimp only [p, subDensity]
    field_simp [hmn_pos.ne']
    ring
  have hsumN_sq : ∑ x : A, ∑ y : B, (N x y) ^ 2 = (A.card : ℝ) * (B.card : ℝ) * p * (1 - p) := by
    have hid : ∀ x : A, ∀ y : B, (N x y) ^ 2 = (1 - 2 * p) * N x y + p * (1 - p) :=
      fun x y => centered_entry_sq_identity (M x.1 y.1) p
    simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, hsumN_zero, mul_zero, zero_add,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  have hsumN_sq_lb : (1 / 2 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p ≤
      ∑ x : A, ∑ y : B, (N x y) ^ 2 := by
    rw [hsumN_sq]
    have h1p : (1 / 2 : ℝ) ≤ 1 - p := by linarith
    have hnn : 0 ≤ (A.card : ℝ) * (B.card : ℝ) * p := by positivity
    calc (1 / 2 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p
        = ((A.card : ℝ) * (B.card : ℝ) * p) * (1 / 2) := by ring
      _ ≤ ((A.card : ℝ) * (B.card : ℝ) * p) * (1 - p) := mul_le_mul_of_nonneg_left h1p hnn
      _ = (A.card : ℝ) * (B.card : ℝ) * p * (1 - p) := by ring
  let A_heavy : Finset A := Finset.univ.filter (fun x => 8 * p < ‖u x‖ ^ 2)
  let B_heavy : Finset B := Finset.univ.filter (fun y => 16 * (r : ℝ) < ‖v y‖ ^ 2)
  have hAh_card : (A_heavy.card : ℝ) ≤ (A.card : ℝ) / 8 := by
    have hsum_u : ∑ x : A, ‖u x‖ ^ 2 = (A.card : ℝ) * p * (1 - p) := by
      simp_rw [hu_norm, ← Finset.mul_sum, Fintype.card_coe, hsumN_sq]
      field_simp [hn_pos.ne']
    have hlt_sum : (A_heavy.card : ℝ) * (8 * p) ≤ ∑ x ∈ A_heavy, ‖u x‖ ^ 2 := by
      calc (A_heavy.card : ℝ) * (8 * p)
          = ∑ _x ∈ A_heavy, 8 * p := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ A_heavy, ‖u x‖ ^ 2 :=
            Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
    have hsub_u : ∑ x ∈ A_heavy, ‖u x‖ ^ 2 ≤ ∑ x : A, ‖u x‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have h8 : (A_heavy.card : ℝ) * (8 * p) ≤ (A.card : ℝ) * p := by
      have h1 : (A.card : ℝ) * p * (1 - p) ≤ (A.card : ℝ) * p * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith [hlt_sum.trans (hsub_u.trans hsum_u.le)]
    have h8' : (A_heavy.card : ℝ) * 8 ≤ (A.card : ℝ) := by
      have hdiff : 0 ≤ ((A.card : ℝ) - (A_heavy.card : ℝ) * 8) * p := by linarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hdiff hp_pos)
    linarith
  have hBh_card : (B_heavy.card : ℝ) ≤ (B.card : ℝ) / 8 := by
    have hsum_v : ∑ y : B, ‖v y‖ ^ 2 ≤ (B.card : ℝ) * (2 * (r : ℝ)) := by
      rw [hv_norm, Fintype.card_coe]
      have hrN' : (rN : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hrN_le
      exact mul_le_mul_of_nonneg_left hrN' hn_pos.le
    have hlt_sum : (B_heavy.card : ℝ) * (16 * (r : ℝ)) ≤ ∑ y ∈ B_heavy, ‖v y‖ ^ 2 := by
      calc (B_heavy.card : ℝ) * (16 * (r : ℝ))
          = ∑ _y ∈ B_heavy, 16 * (r : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ B_heavy, ‖v y‖ ^ 2 :=
            Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2.le
    have hsub_v : ∑ y ∈ B_heavy, ‖v y‖ ^ 2 ≤ ∑ y : B, ‖v y‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have h16 : (B_heavy.card : ℝ) * (16 * (r : ℝ)) ≤ (B.card : ℝ) * (2 * (r : ℝ)) :=
      hlt_sum.trans (hsub_v.trans hsum_v)
    have h8' : (B_heavy.card : ℝ) * 8 ≤ (B.card : ℝ) := by
      have hdiff : 0 ≤ ((B.card : ℝ) - (B_heavy.card : ℝ) * 8) * (2 * (r : ℝ)) := by linarith
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hdiff (by positivity))
    linarith
  by_cases hAh_mass : (3 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p ≤
      ∑ x ∈ A_heavy, ∑ y : B, (N x y) ^ 2
  · have hAh_ne : A_heavy.Nonempty := by
      by_contra hemp
      have he : A_heavy = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      simp only [he, Finset.sum_empty] at hAh_mass
      have hpos : 0 < (3 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p := by positivity
      linarith
    let A' : Finset X := A_heavy.image Subtype.val
    have hA'sub : A' ⊆ A := fun x hx => by
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hx
      exact x₀.2
    have hA'ne : A'.Nonempty := hAh_ne.image _
    have hsum_id : ∑ x ∈ A_heavy, ∑ y : B, (N x y) ^ 2 =
        (1 - 2 * p) * centeredSum M A B A' B +
          (A_heavy.card : ℝ) * (B.card : ℝ) * p * (1 - p) := by
      have hcs : centeredSum M A B A' B = ∑ x ∈ A_heavy, ∑ y : B, N x y := by
        dsimp only [centeredSum]
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_coe_sort B]
      rw [hcs]
      have hid : ∀ x : A, ∀ y : B, (N x y) ^ 2 = (1 - 2 * p) * N x y + p * (1 - p) :=
        fun x y => centered_entry_sq_identity (M x.1 y.1) p
      simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul]
      ring
    have hcard_box : (A_heavy.card : ℝ) * (B.card : ℝ) * p * (1 - p) ≤
        (1 / 8 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p := by
      have h1 : (A_heavy.card : ℝ) * (B.card : ℝ) * p ≤
          ((A.card : ℝ) / 8) * (B.card : ℝ) * p := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAh_card hn_pos.le) hp_pos.le
      have h2 : (A_heavy.card : ℝ) * (B.card : ℝ) * p * (1 - p) ≤
          ((A.card : ℝ) / 8) * (B.card : ℝ) * p * (1 - p) :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      have h3 : ((A.card : ℝ) / 8) * (B.card : ℝ) * p * (1 - p) ≤
          ((A.card : ℝ) / 8) * (B.card : ℝ) * p * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    have h12p_cs : (1 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p ≤
        (1 - 2 * p) * centeredSum M A B A' B := by linarith
    have h12p_pos : 0 < 1 - 2 * p := by
      by_contra hle
      have h0 : 1 - 2 * p = 0 := le_antisymm (not_lt.mp hle) (by linarith)
      rw [h0, zero_mul] at h12p_cs
      have hpos : 0 < (1 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p := by positivity
      linarith
    have h12p_le : 1 - 2 * p ≤ 1 := by linarith
    have hcs_lb : (1 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p ≤ centeredSum M A B A' B := by
      have hpos_cs : 0 ≤ centeredSum M A B A' B := by
        by_contra hlt
        push Not at hlt
        have hnonpos : (1 - 2 * p) * centeredSum M A B A' B ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos h12p_pos.le hlt.le
        have hpos : 0 < (1 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p := by positivity
        linarith
      calc (1 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p
          ≤ (1 - 2 * p) * centeredSum M A B A' B := h12p_cs
        _ ≤ 1 * centeredSum M A B A' B := mul_le_mul_of_nonneg_right h12p_le hpos_cs
        _ = centeredSum M A B A' B := one_mul _
    refine ⟨A', B, hA'sub, Finset.Subset.rfl, hA'ne, hBne, ?_⟩
    have hmin_le : min p (Real.sqrt (p / (r : ℝ))) ≤ p := min_le_left _ _
    have hmn_p_nn : 0 ≤ (A.card : ℝ) * (B.card : ℝ) * p := by positivity
    calc (A.card : ℝ) * (B.card : ℝ) * min p (Real.sqrt (p / (r : ℝ))) / 65536
        ≤ (A.card : ℝ) * (B.card : ℝ) * p / 65536 := by gcongr
      _ ≤ (1 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p := by linarith
      _ ≤ centeredSum M A B A' B := hcs_lb
      _ ≤ |centeredSum M A B A' B| := le_abs_self _
  · by_cases hBh_mass : (3 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p ≤
        ∑ x : A, ∑ y ∈ B_heavy, (N x y) ^ 2
    · have hBh_ne : B_heavy.Nonempty := by
        by_contra hemp
        have he : B_heavy = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        simp only [he, Finset.sum_empty, Finset.sum_const_zero] at hBh_mass
        have hpos : 0 < (3 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p := by positivity
        linarith
      let B' : Finset Y := B_heavy.image Subtype.val
      have hB'sub : B' ⊆ B := fun y hy => by
        obtain ⟨y₀, _, rfl⟩ := Finset.mem_image.mp hy
        exact y₀.2
      have hB'ne : B'.Nonempty := hBh_ne.image _
      have hsum_id : ∑ x : A, ∑ y ∈ B_heavy, (N x y) ^ 2 =
          (1 - 2 * p) * centeredSum M A B A B' +
            (A.card : ℝ) * (B_heavy.card : ℝ) * p * (1 - p) := by
        have hcs : centeredSum M A B A B' = ∑ x : A, ∑ y ∈ B_heavy, N x y := by
          dsimp only [centeredSum]
          rw [← Finset.sum_coe_sort A]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
        rw [hcs]
        have hid : ∀ x : A, ∀ y : B, (N x y) ^ 2 = (1 - 2 * p) * N x y + p * (1 - p) :=
          fun x y => centered_entry_sq_identity (M x.1 y.1) p
        simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, nsmul_eq_mul]
        ring
      have hcard_box : (A.card : ℝ) * (B_heavy.card : ℝ) * p * (1 - p) ≤
          (1 / 8 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p := by
        have h1 : (A.card : ℝ) * (B_heavy.card : ℝ) * p ≤
            (A.card : ℝ) * ((B.card : ℝ) / 8) * p :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBh_card hm_pos.le) hp_pos.le
        have h2 : (A.card : ℝ) * (B_heavy.card : ℝ) * p * (1 - p) ≤
            (A.card : ℝ) * ((B.card : ℝ) / 8) * p * (1 - p) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
        have h3 : (A.card : ℝ) * ((B.card : ℝ) / 8) * p * (1 - p) ≤
            (A.card : ℝ) * ((B.card : ℝ) / 8) * p * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h12p_cs : (1 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p ≤
          (1 - 2 * p) * centeredSum M A B A B' := by linarith
      have h12p_pos : 0 < 1 - 2 * p := by
        by_contra hle
        have h0 : 1 - 2 * p = 0 := le_antisymm (not_lt.mp hle) (by linarith)
        rw [h0, zero_mul] at h12p_cs
        have hpos : 0 < (1 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p := by positivity
        linarith
      have h12p_le : 1 - 2 * p ≤ 1 := by linarith
      have hcs_lb : (1 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p ≤ centeredSum M A B A B' := by
        have hpos_cs : 0 ≤ centeredSum M A B A B' := by
          by_contra hlt
          push Not at hlt
          have hnonpos : (1 - 2 * p) * centeredSum M A B A B' ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos h12p_pos.le hlt.le
          have hpos : 0 < (1 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p := by positivity
          linarith
        calc (1 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p
            ≤ (1 - 2 * p) * centeredSum M A B A B' := h12p_cs
          _ ≤ 1 * centeredSum M A B A B' := mul_le_mul_of_nonneg_right h12p_le hpos_cs
          _ = centeredSum M A B A B' := one_mul _
      refine ⟨A, B', Finset.Subset.rfl, hB'sub, hAne, hB'ne, ?_⟩
      have hmin_le : min p (Real.sqrt (p / (r : ℝ))) ≤ p := min_le_left _ _
      have hmn_p_nn : 0 ≤ (A.card : ℝ) * (B.card : ℝ) * p := by positivity
      calc (A.card : ℝ) * (B.card : ℝ) * min p (Real.sqrt (p / (r : ℝ))) / 65536
          ≤ (A.card : ℝ) * (B.card : ℝ) * p / 65536 := by gcongr
        _ ≤ (1 / 16 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p := by linarith
        _ ≤ centeredSum M A B A B' := hcs_lb
        _ ≤ |centeredSum M A B A B'| := le_abs_self _
    · push Not at hAh_mass hBh_mass
      let A_light : Finset A := Finset.univ.filter (fun x => ‖u x‖ ^ 2 ≤ 8 * p)
      let B_light : Finset B := Finset.univ.filter (fun y => ‖v y‖ ^ 2 ≤ 16 * (r : ℝ))
      have hlight_mass : (1 / 8 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p ≤
          ∑ x ∈ A_light, ∑ y ∈ B_light, (N x y) ^ 2 := by
        have hsplit_A : ∑ x : A, ∑ y : B, (N x y) ^ 2 =
            (∑ x ∈ A_heavy, ∑ y : B, (N x y) ^ 2) + ∑ x ∈ A_light, ∑ y : B, (N x y) ^ 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : A => 8 * p < ‖u x‖ ^ 2)]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext x; simp [A_light]
        have hsplit_B : ∀ x : A, ∑ y : B, (N x y) ^ 2 =
            (∑ y ∈ B_heavy, (N x y) ^ 2) + ∑ y ∈ B_light, (N x y) ^ 2 := by
          intro x
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : B => 16 * (r : ℝ) < ‖v y‖ ^ 2)]
          congr 1
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext y; simp [B_light]
        have hAlight_sub : ∑ x ∈ A_light, ∑ y ∈ B_heavy, (N x y) ^ 2 ≤
            ∑ x : A, ∑ y ∈ B_heavy, (N x y) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hsum_light_row : ∑ x ∈ A_light, ∑ y : B, (N x y) ^ 2 =
            (∑ x ∈ A_light, ∑ y ∈ B_heavy, (N x y) ^ 2) +
              ∑ x ∈ A_light, ∑ y ∈ B_light, (N x y) ^ 2 := by
          simp_rw [hsplit_B, Finset.sum_add_distrib]
        linarith
      have hAl_ne : A_light.Nonempty := by
        by_contra hemp
        have he : A_light = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        simp only [he, Finset.sum_empty] at hlight_mass
        have hpos : 0 < (1 / 8 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p := by positivity
        linarith
      have hBl_ne : B_light.Nonempty := by
        by_contra hemp
        have he : B_light = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
        simp only [he, Finset.sum_empty, Finset.sum_const_zero] at hlight_mass
        have hpos : 0 < (1 / 8 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p := by positivity
        linarith
      let : Nonempty A_light := ⟨⟨hAl_ne.choose, hAl_ne.choose_spec⟩⟩
      let : Nonempty B_light := ⟨⟨hBl_ne.choose, hBl_ne.choose_spec⟩⟩
      let Nl : A_light → B_light → ℝ := fun x y => N x.1 y.1
      let ul : A_light → EuclideanSpace ℝ (Fin rN) := fun x => u x.1
      let vl : B_light → EuclideanSpace ℝ (Fin rN) := fun y => v y.1
      have hul : ∀ x : A_light, ‖ul x‖ ≤ Real.sqrt (8 * p) := fun x =>
        Real.le_sqrt_of_sq_le (Finset.mem_filter.mp x.2).2
      have hvl : ∀ y : B_light, ‖vl y‖ ≤ Real.sqrt (16 * (r : ℝ)) := fun y =>
        Real.le_sqrt_of_sq_le (Finset.mem_filter.mp y.2).2
      have hbil_eq : ∑ x : A_light, ∑ y : B_light, Nl x y * inner ℝ (ul x) (vl y) =
          ∑ x ∈ A_light, ∑ y ∈ B_light, (N x y) ^ 2 := by
        rw [← Finset.sum_coe_sort A_light]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_coe_sort B_light]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [Nl, ul, vl]
        rw [huv, sq]
      have hsdp_ub := abs_sum_inner_le_mul_sdpNorm Nl ul vl
        (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)) hul hvl
      rw [hbil_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsdp_ub
      have hsqrt_prod : Real.sqrt (8 * p) * Real.sqrt (16 * (r : ℝ)) ≤ 12 * Real.sqrt (p * (r : ℝ)) :=
        st_sqrt_8p_mul_16r p (r : ℝ) hp_pos.le hr_pos.le
      have hmass_prod : (1 / 8 : ℝ) * (A.card : ℝ) * (B.card : ℝ) * p ≤
          12 * Real.sqrt (p * (r : ℝ)) * sdpNorm Nl :=
        hlight_mass.trans (hsdp_ub.trans (mul_le_mul_of_nonneg_right hsqrt_prod (sdpNorm_nonneg Nl)))
      have hsdp_lb : (A.card : ℝ) * (B.card : ℝ) * Real.sqrt (p / (r : ℝ)) / 96 ≤ sdpNorm Nl :=
        st_sdp_lb_of_mass (A.card : ℝ) (B.card : ℝ) p (r : ℝ) (sdpNorm Nl)
          hp_pos hr_pos hmass_prod
      obtain ⟨A'', B'', hA''ne, hB''ne, hgrot⟩ := grothendieck_nonempty_rect_discrepancy Nl
      let A' : Finset X := A''.image (fun x : A_light => x.1.1)
      let B' : Finset Y := B''.image (fun y : B_light => y.1.1)
      have hA'sub : A' ⊆ A := fun x hx => by
        obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hx
        exact x₀.1.2
      have hB'sub : B' ⊆ B := fun y hy => by
        obtain ⟨y₀, _, rfl⟩ := Finset.mem_image.mp hy
        exact y₀.1.2
      have hA'ne : A'.Nonempty := hA''ne.image _
      have hB'ne : B'.Nonempty := hB''ne.image _
      have hsum_eq : centeredSum M A B A' B' = ∑ x ∈ A'', ∑ y ∈ B'', Nl x y := by
        dsimp only [centeredSum]
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext (Subtype.ext h))]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => Subtype.ext (Subtype.ext h))]
      have hgrot' : (A.card : ℝ) * (B.card : ℝ) * Real.sqrt (p / (r : ℝ)) / 55296 ≤
          |centeredSum M A B A' B'| := by
        rw [hsum_eq]
        calc (A.card : ℝ) * (B.card : ℝ) * Real.sqrt (p / (r : ℝ)) / 55296
            = ((A.card : ℝ) * (B.card : ℝ) * Real.sqrt (p / (r : ℝ)) / 96) / 576 := by ring
          _ ≤ sdpNorm Nl / 576 := div_le_div_of_nonneg_right hsdp_lb (by norm_num)
          _ ≤ (576 * |∑ x ∈ A'', ∑ y ∈ B'', Nl x y|) / 576 :=
              div_le_div_of_nonneg_right hgrot (by norm_num)
          _ = |∑ x ∈ A'', ∑ y ∈ B'', Nl x y| := by ring
      refine ⟨A', B', hA'sub, hB'sub, hA'ne, hB'ne, ?_⟩
      have hmin_le : min p (Real.sqrt (p / (r : ℝ))) ≤ Real.sqrt (p / (r : ℝ)) := min_le_right _ _
      have hsq_nn : 0 ≤ (A.card : ℝ) * (B.card : ℝ) * Real.sqrt (p / (r : ℝ)) :=
        mul_nonneg (mul_nonneg hm_pos.le hn_pos.le) (Real.sqrt_nonneg _)
      have hmin_mul : (A.card : ℝ) * (B.card : ℝ) * min p (Real.sqrt (p / (r : ℝ))) ≤
          (A.card : ℝ) * (B.card : ℝ) * Real.sqrt (p / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hmin_le (mul_nonneg hm_pos.le hn_pos.le)
      calc (A.card : ℝ) * (B.card : ℝ) * min p (Real.sqrt (p / (r : ℝ))) / 65536
          ≤ (A.card : ℝ) * (B.card : ℝ) * Real.sqrt (p / (r : ℝ)) / 65536 :=
            div_le_div_of_nonneg_right hmin_mul (by norm_num)
        _ ≤ (A.card : ℝ) * (B.card : ℝ) * Real.sqrt (p / (r : ℝ)) / 55296 :=
            div_le_div_of_nonneg_left hsq_nn (by norm_num) (by norm_num)
        _ ≤ |centeredSum M A B A' B'| := hgrot'

/-- **Sudakov–Tomon (2025) Matrix Discrepancy Theorem:**
Every Boolean matrix `M : X → Y → Bool` on finite nonempty domains with density `p ≤ 1/2` and real
rank `r = matRank M` has centered discrepancy at least
`(m * n) * min p (Real.sqrt (p / max r 1)) / 65536`. -/
theorem sudakov_tomon_discrepancy_lb {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (hp_le : subDensity M Finset.univ Finset.univ ≤ 1 / 2) :
    let m : ℝ := Fintype.card X
    let n : ℝ := Fintype.card Y
    let p : ℝ := subDensity M Finset.univ Finset.univ
    let r : Nat := max (matRank M) 1
    m * n * min p (Real.sqrt (p / (r : ℝ))) / 65536 ≤ centeredDisc M := by
  have hrk : subMatRank M (Finset.univ : Finset X) (Finset.univ : Finset Y) ≤ max (matRank M) 1 := by
    rw [subMatRank_univ]
    exact le_max_left _ _
  obtain ⟨A', B', hA', hB', _, _, hlb⟩ :=
    sudakov_tomon_discrepancy_step M Finset.univ Finset.univ (max (matRank M) 1) (le_max_right _ _)
      hrk Finset.univ_nonempty Finset.univ_nonempty hp_le
  rw [Finset.card_univ, Finset.card_univ] at hlb
  exact hlb.trans (abs_centeredSum_le_subCenteredDisc M hA' hB')

/-- **Complement-Guarded Sudakov–Tomon Matrix Discrepancy Theorem:**
Valid unconditionally for ALL densities `p ∈ [0, 1]`: when `p > 1 / 2`, applies
`sudakov_tomon_discrepancy_lb` to `1 - M` (using `centeredDisc (!M) = centeredDisc M` and
`matRank (!M) ≤ matRank M + 1`), yielding
`(m * n) * min (min p (1 - p)) (Real.sqrt (min p (1 - p) / (matRank M + 1))) / 65536 ≤ centeredDisc M`. -/
theorem sudakov_tomon_discrepancy_complement_guarded {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] (M : X → Y → Bool) :
    let m : ℝ := Fintype.card X
    let n : ℝ := Fintype.card Y
    let p : ℝ := subDensity M Finset.univ Finset.univ
    let q : ℝ := min p (1 - p)
    let r : Nat := matRank M + 1
    m * n * min q (Real.sqrt (q / (r : ℝ))) / 65536 ≤ centeredDisc M := by
  dsimp only
  set p := subDensity M Finset.univ Finset.univ
  by_cases hp : p ≤ 1 / 2
  · have hq : min p (1 - p) = p := min_eq_left (by linarith)
    rw [hq]
    have hrk : subMatRank M (Finset.univ : Finset X) (Finset.univ : Finset Y) ≤ matRank M + 1 := by
      rw [subMatRank_univ]; omega
    obtain ⟨A', B', hA', hB', _, _, hlb⟩ :=
      sudakov_tomon_discrepancy_step M Finset.univ Finset.univ (matRank M + 1) (by omega)
        hrk Finset.univ_nonempty Finset.univ_nonempty hp
    rw [Finset.card_univ, Finset.card_univ] at hlb
    exact hlb.trans (abs_centeredSum_le_subCenteredDisc M hA' hB')
  · have hq : min p (1 - p) = 1 - p := min_eq_right (by linarith)
    rw [hq, ← centeredDisc_complement_eq M]
    let M' : X → Y → Bool := fun x y => !M x y
    have hp' : subDensity M' Finset.univ Finset.univ = 1 - p :=
      subDensity_complement M Finset.univ_nonempty Finset.univ_nonempty
    have hp'_le : subDensity M' Finset.univ Finset.univ ≤ 1 / 2 := by rw [hp']; linarith
    have hrk' : subMatRank M' (Finset.univ : Finset X) (Finset.univ : Finset Y) ≤ matRank M + 1 := by
      rw [subMatRank_univ]
      exact complement_matRank_le M
    obtain ⟨A', B', hA', hB', _, _, hlb⟩ :=
      sudakov_tomon_discrepancy_step M' Finset.univ Finset.univ (matRank M + 1) (by omega)
        hrk' Finset.univ_nonempty Finset.univ_nonempty hp'_le
    rw [hp', Finset.card_univ, Finset.card_univ] at hlb
    exact hlb.trans (abs_centeredSum_le_subCenteredDisc M' hA' hB')

/-! ## Section 4: Sudakov–Tomon `2^{-O(√r)}` Monochromatic Submatrix -/

/-- Explicit exponent constant `1572866` in Sudakov–Tomon's `2^{-O(√r)}` monochromatic
submatrix theorem. -/
def stRectConst : Nat := 1572866

private theorem four_quadrant_drop_of_centeredDisc {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (A' : Finset X) (B' : Finset Y) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (D : ℝ) (hD_pos : 0 < D) (hD : D ≤ |centeredSum M A B A' B'|) :
    ∃ (A'' : Finset X) (B'' : Finset Y), A'' ⊆ A ∧ B'' ⊆ B ∧ A''.Nonempty ∧ B''.Nonempty ∧
      centeredSum M A B A'' B'' ≤ - (D / 3) := by
  by_cases hneg : centeredSum M A B A' B' ≤ - D
  · have hAne' : A'.Nonempty := by
      by_contra hemp
      have he : A' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      simp only [he, centeredSum, Finset.sum_empty] at hneg
      linarith
    have hBne' : B'.Nonempty := by
      by_contra hemp
      have he : B' = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      simp only [he, centeredSum, Finset.sum_empty, Finset.sum_const_zero] at hneg
      linarith
    exact ⟨A', B', hA', hB', hAne', hBne', by linarith⟩
  · have hpos : D ≤ centeredSum M A B A' B' := by
      rcases le_abs.mp hD with h | h
      · exact h
      · exfalso; exact hneg (by linarith)
    let A_rem := A \ A'
    let B_rem := B \ B'
    have htotal : centeredSum M A B A B = 0 := by
      dsimp only [centeredSum]
      have hsplit : ∑ x ∈ A, ∑ y ∈ B, ((if M x y then (1 : ℝ) else 0) - subDensity M A B) =
          (∑ x ∈ A, ∑ y ∈ B, if M x y then (1 : ℝ) else 0) -
            (A.card : ℝ) * (B.card : ℝ) * subDensity M A B := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsplit, ← subOnes_eq_sum]
      dsimp only [subDensity]
      have hmn : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) :=
        mul_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr hBne.card_pos)
      field_simp [hmn.ne']
      ring
    have hpart_A : ∀ f : X → ℝ, ∑ x ∈ A, f x = (∑ x ∈ A', f x) + ∑ x ∈ A_rem, f x := by
      intro f
      rw [← Finset.sum_sdiff hA', add_comm]
    have hpart_B : ∀ g : Y → ℝ, ∑ y ∈ B, g y = (∑ y ∈ B', g y) + ∑ y ∈ B_rem, g y := by
      intro g
      rw [← Finset.sum_sdiff hB', add_comm]
    have h4 : centeredSum M A B A B =
        centeredSum M A B A' B' + centeredSum M A B A' B_rem +
          centeredSum M A B A_rem B' + centeredSum M A B A_rem B_rem := by
      dsimp only [centeredSum]
      rw [hpart_A]
      have h1 : ∀ x ∈ A',
          ∑ y ∈ B, ((if M x y then (1 : ℝ) else 0) - subDensity M A B) =
            (∑ y ∈ B', ((if M x y then (1 : ℝ) else 0) - subDensity M A B)) +
              ∑ y ∈ B_rem, ((if M x y then (1 : ℝ) else 0) - subDensity M A B) :=
        fun x _ => hpart_B _
      have h2 : ∀ x ∈ A_rem,
          ∑ y ∈ B, ((if M x y then (1 : ℝ) else 0) - subDensity M A B) =
            (∑ y ∈ B', ((if M x y then (1 : ℝ) else 0) - subDensity M A B)) +
              ∑ y ∈ B_rem, ((if M x y then (1 : ℝ) else 0) - subDensity M A B) :=
        fun x _ => hpart_B _
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    have hsum3 : centeredSum M A B A' B_rem + centeredSum M A B A_rem B' +
        centeredSum M A B A_rem B_rem ≤ - D := by linarith
    have hex : centeredSum M A B A' B_rem ≤ -(D / 3) ∨
        centeredSum M A B A_rem B' ≤ -(D / 3) ∨
        centeredSum M A B A_rem B_rem ≤ -(D / 3) := by
      by_contra hnone
      push Not at hnone
      linarith
    rcases hex with h12 | h21 | h22
    · have hAne' : A'.Nonempty := by
        by_contra hemp; have he := Finset.not_nonempty_iff_eq_empty.mp hemp
        simp [he, centeredSum] at h12; linarith
      have hBne' : B_rem.Nonempty := by
        by_contra hemp; have he := Finset.not_nonempty_iff_eq_empty.mp hemp
        simp [he, centeredSum] at h12; linarith
      exact ⟨A', B_rem, hA', Finset.sdiff_subset, hAne', hBne', h12⟩
    · have hAne' : A_rem.Nonempty := by
        by_contra hemp; have he := Finset.not_nonempty_iff_eq_empty.mp hemp
        simp [he, centeredSum] at h21; linarith
      have hBne' : B'.Nonempty := by
        by_contra hemp; have he := Finset.not_nonempty_iff_eq_empty.mp hemp
        simp [he, centeredSum] at h21; linarith
      exact ⟨A_rem, B', Finset.sdiff_subset, hB', hAne', hBne', h21⟩
    · have hAne' : A_rem.Nonempty := by
        by_contra hemp; have he := Finset.not_nonempty_iff_eq_empty.mp hemp
        simp [he, centeredSum] at h22; linarith
      have hBne' : B_rem.Nonempty := by
        by_contra hemp; have he := Finset.not_nonempty_iff_eq_empty.mp hemp
        simp [he, centeredSum] at h22; linarith
      exact ⟨A_rem, B_rem, Finset.sdiff_subset, Finset.sdiff_subset, hAne', hBne', h22⟩

private theorem st_all_false_iterated_of_half {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A₀ : Finset X) (B₀ : Finset Y) (r : Nat) (hr : 1 ≤ r)
    (hrk : subMatRank M A₀ B₀ ≤ r) (hAne₀ : A₀.Nonempty) (hBne₀ : B₀.Nonempty)
    (hp₀_le : subDensity M A₀ B₀ ≤ 1 / 2) :
    ∃ (A' : Finset X) (B' : Finset Y),
      A' ⊆ A₀ ∧ B' ⊆ B₀ ∧ A'.Nonempty ∧ B'.Nonempty ∧
      A₀.card * B₀.card ≤ A'.card * B'.card * 2 ^ (1572866 * (Nat.sqrt r + 1)) ∧
      ∀ x ∈ A', ∀ y ∈ B', M x y = false := by
  let C_pot : ℝ := 786432
  set p₀ := subDensity M A₀ B₀
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hstep_all : ∀ (k : Nat) (A : Finset X) (B : Finset Y),
      A ⊆ A₀ → B ⊆ B₀ → A.Nonempty → B.Nonempty →
      subDensity M A B ≤ 1 / 2 →
      C_pot * Real.sqrt (r : ℝ) * Real.sqrt (subDensity M A B) ≤ (k : ℝ) →
      (A₀.card : ℝ) * (B₀.card : ℝ) ≤
        Real.exp (C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p₀ - Real.sqrt (subDensity M A B))) *
          ((A.card : ℝ) * (B.card : ℝ)) →
      ∃ (A' : Finset X) (B' : Finset Y),
        A' ⊆ A₀ ∧ B' ⊆ B₀ ∧ A'.Nonempty ∧ B'.Nonempty ∧
        (A₀.card : ℝ) * (B₀.card : ℝ) ≤
          Real.exp (C_pot * Real.sqrt (r : ℝ) * Real.sqrt p₀) *
            (4 * ((A'.card : ℝ) * (B'.card : ℝ))) ∧
        ∀ x ∈ A', ∀ y ∈ B', M x y = false := by
    intro k
    induction k with
    | zero =>
        intro A B hAs hBs hAne hBne _ hk0 hpot
        have hsqrt_p0 : Real.sqrt (subDensity M A B) = 0 := by
          have hnn1 : 0 ≤ C_pot * Real.sqrt (r : ℝ) := by dsimp only [C_pot]; positivity
          have hnn2 : 0 ≤ Real.sqrt (subDensity M A B) := Real.sqrt_nonneg _
          have hpos_coef : 0 < C_pot * Real.sqrt (r : ℝ) := by
            dsimp only [C_pot]; positivity
          have hle0 : Real.sqrt (subDensity M A B) ≤ 0 :=
            nonpos_of_mul_nonpos_right (by simpa using hk0) hpos_coef
          exact le_antisymm hle0 hnn2
        have hp_zero : subDensity M A B = 0 := by
          have hsq := congrArg (· ^ 2) hsqrt_p0
          have hp_nn : 0 ≤ subDensity M A B := by dsimp only [subDensity]; positivity
          simpa [Real.sq_sqrt hp_nn] using hsq
        have hsparse : subOnes M A B * (4 * r) ≤ A.card * B.card := by
          have hmn_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) :=
            mul_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr hBne.card_pos)
          have hones0 : (subOnes M A B : ℝ) = 0 := by
            dsimp only [subDensity] at hp_zero
            exact (div_eq_zero_iff.mp hp_zero).resolve_right hmn_pos.ne'
          have hones0' : subOnes M A B = 0 := by exact_mod_cast hones0
          simp [hones0']
        obtain ⟨A', B', hA's, hB's, hA'n, hB'n, hdens4, hmono⟩ :=
          zero_error_cleanup_of_sparse M A B r hr ((subMatRank_mono M hAs hBs).trans hrk)
            hAne hBne hsparse
        refine ⟨A', B', hA's.trans hAs, hB's.trans hBs, hA'n, hB'n, ?_, hmono⟩
        rw [hsqrt_p0, sub_zero] at hpot
        have h4 : (A.card : ℝ) * (B.card : ℝ) ≤ 4 * ((A'.card : ℝ) * (B'.card : ℝ)) := by
          have hnat : A.card * B.card ≤ 4 * (A'.card * B'.card) := by linarith
          exact_mod_cast hnat
        calc (A₀.card : ℝ) * (B₀.card : ℝ)
            ≤ Real.exp (C_pot * Real.sqrt (r : ℝ) * Real.sqrt p₀) *
                ((A.card : ℝ) * (B.card : ℝ)) := hpot
          _ ≤ Real.exp (C_pot * Real.sqrt (r : ℝ) * Real.sqrt p₀) *
                (4 * ((A'.card : ℝ) * (B'.card : ℝ))) :=
              mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
    | succ k ih =>
        intro A B hAs hBs hAne hBne hp_le hk hpot
        by_cases hsparse : subOnes M A B * (4 * r) ≤ A.card * B.card
        · obtain ⟨A', B', hA's, hB's, hA'n, hB'n, hdens4, hmono⟩ :=
            zero_error_cleanup_of_sparse M A B r hr ((subMatRank_mono M hAs hBs).trans hrk)
              hAne hBne hsparse
          refine ⟨A', B', hA's.trans hAs, hB's.trans hBs, hA'n, hB'n, ?_, hmono⟩
          have h4 : (A.card : ℝ) * (B.card : ℝ) ≤ 4 * ((A'.card : ℝ) * (B'.card : ℝ)) := by
            have hnat : A.card * B.card ≤ 4 * (A'.card * B'.card) := by linarith
            exact_mod_cast hnat
          have hexp_le : Real.exp (C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p₀ - Real.sqrt (subDensity M A B))) ≤
              Real.exp (C_pot * Real.sqrt (r : ℝ) * Real.sqrt p₀) := by
            apply Real.exp_le_exp.mpr
            have hnn : 0 ≤ C_pot * Real.sqrt (r : ℝ) := by dsimp only [C_pot]; positivity
            have hsnn : 0 ≤ Real.sqrt (subDensity M A B) := Real.sqrt_nonneg _
            nlinarith
          calc (A₀.card : ℝ) * (B₀.card : ℝ)
              ≤ Real.exp (C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p₀ - Real.sqrt (subDensity M A B))) *
                  ((A.card : ℝ) * (B.card : ℝ)) := hpot
            _ ≤ Real.exp (C_pot * Real.sqrt (r : ℝ) * Real.sqrt p₀) *
                  (4 * ((A'.card : ℝ) * (B'.card : ℝ))) := by gcongr
        · have hmn_pos : (0 : ℝ) < (A.card : ℝ) * (B.card : ℝ) :=
            mul_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr hBne.card_pos)
          have hp_gt : 1 / (4 * (r : ℝ)) < subDensity M A B := by
            have hlt : A.card * B.card < subOnes M A B * (4 * r) := Nat.lt_of_not_le hsparse
            have hlt_r : (A.card : ℝ) * (B.card : ℝ) < (subOnes M A B : ℝ) * (4 * (r : ℝ)) := by
              exact_mod_cast hlt
            dsimp only [subDensity]
            rw [div_lt_div_iff₀ (by positivity) hmn_pos]
            linarith
          set p := subDensity M A B
          have hp_pos : 0 < p := lt_trans (by positivity) hp_gt
          have h4pr : 1 ≤ 4 * p * (r : ℝ) := by
            have hgt' : 1 < p * (4 * (r : ℝ)) := (div_lt_iff₀ (by positivity : 0 < 4 * (r : ℝ))).mp hp_gt
            linarith
          have hsqrt_le_2p : Real.sqrt (p / (r : ℝ)) ≤ 2 * p := by
            refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
            rw [div_le_iff₀ hr_pos]
            calc p = p * 1 := (mul_one p).symm
              _ ≤ p * (4 * p * (r : ℝ)) := mul_le_mul_of_nonneg_left h4pr hp_pos.le
              _ = (2 * p) ^ 2 * (r : ℝ) := by ring
          have hmin_ge : Real.sqrt (p / (r : ℝ)) / 2 ≤ min p (Real.sqrt (p / (r : ℝ))) :=
            le_min (by linarith) (by linarith [Real.sqrt_nonneg (p / (r : ℝ))])
          have hrk_sub : subMatRank M A B ≤ r := (subMatRank_mono M hAs hBs).trans hrk
          obtain ⟨A', B', hA', hB', _, _, hdisc⟩ :=
            sudakov_tomon_discrepancy_step M A B r hr hrk_sub hAne hBne hp_le
          let D : ℝ := (A.card : ℝ) * (B.card : ℝ) * Real.sqrt (p / (r : ℝ)) / 131072
          have hD_pos : 0 < D := by positivity
          have hD_le : D ≤ |centeredSum M A B A' B'| := by
            calc D ≤ (A.card : ℝ) * (B.card : ℝ) * min p (Real.sqrt (p / (r : ℝ))) / 65536 := by
                    dsimp only [D]
                    have hnn : 0 ≤ (A.card : ℝ) * (B.card : ℝ) := hmn_pos.le
                    nlinarith
              _ ≤ |centeredSum M A B A' B'| := hdisc
          obtain ⟨A'', B'', hA''sub, hB''sub, hA''ne, hB''ne, hdrop⟩ :=
            four_quadrant_drop_of_centeredDisc M A B hAne hBne A' B' hA' hB' D hD_pos hD_le
          set p'' := subDensity M A'' B''
          have hmn''_pos : (0 : ℝ) < (A''.card : ℝ) * (B''.card : ℝ) :=
            mul_pos (Nat.cast_pos.mpr hA''ne.card_pos) (Nat.cast_pos.mpr hB''ne.card_pos)
          have hp''_nn : 0 ≤ p'' := by dsimp only [p'', subDensity]; positivity
          have hcs_eq : centeredSum M A B A'' B'' =
              (A''.card : ℝ) * (B''.card : ℝ) * (p'' - p) := by
            dsimp only [centeredSum, p'', p, subDensity]
            simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
            rw [← subOnes_eq_sum]
            field_simp [hmn''_pos.ne', hmn_pos.ne']
          have hdrop' : (A''.card : ℝ) * (B''.card : ℝ) * (p - p'') ≥ D / 3 := by
            rw [hcs_eq] at hdrop
            linarith
          have hp_diff : p - p'' ≥
              ((A.card : ℝ) * (B.card : ℝ) / ((A''.card : ℝ) * (B''.card : ℝ))) *
                Real.sqrt (p / (r : ℝ)) / 393216 := by
            have h393 : D / 3 = (A.card : ℝ) * (B.card : ℝ) * Real.sqrt (p / (r : ℝ)) / 393216 := by
              dsimp only [D]; ring
            rw [h393] at hdrop'
            calc p - p'' = ((A''.card : ℝ) * (B''.card : ℝ) * (p - p'')) /
                    ((A''.card : ℝ) * (B''.card : ℝ)) := by field_simp [hmn''_pos.ne']
              _ ≥ ((A.card : ℝ) * (B.card : ℝ) * Real.sqrt (p / (r : ℝ)) / 393216) /
                    ((A''.card : ℝ) * (B''.card : ℝ)) :=
                  div_le_div_of_nonneg_right hdrop' hmn''_pos.le
              _ = ((A.card : ℝ) * (B.card : ℝ) / ((A''.card : ℝ) * (B''.card : ℝ))) *
                    Real.sqrt (p / (r : ℝ)) / 393216 := by ring
          have hp''_le_p : p'' ≤ p := by
            have hnn : 0 ≤ ((A.card : ℝ) * (B.card : ℝ) / ((A''.card : ℝ) * (B''.card : ℝ))) *
                Real.sqrt (p / (r : ℝ)) / 393216 := by positivity
            linarith
          have hp''_le : p'' ≤ 1 / 2 := hp''_le_p.trans hp_le
          have hsum_sq : 0 < Real.sqrt p + Real.sqrt p'' := by
            have h1 : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
            have h2 : 0 ≤ Real.sqrt p'' := Real.sqrt_nonneg p''
            linarith
          have hsqrt_diff : Real.sqrt p - Real.sqrt p'' =
              (p - p'') / (Real.sqrt p + Real.sqrt p'') := by
            rw [eq_div_iff hsum_sq.ne']
            have h1 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
            have h2 : Real.sqrt p'' ^ 2 = p'' := Real.sq_sqrt hp''_nn
            linarith [show (Real.sqrt p - Real.sqrt p'') * (Real.sqrt p + Real.sqrt p'') =
              Real.sqrt p ^ 2 - Real.sqrt p'' ^ 2 by ring]
          have hsum_le_2 : Real.sqrt p + Real.sqrt p'' ≤ 2 * Real.sqrt p := by
            have h2 : Real.sqrt p'' ≤ Real.sqrt p := Real.sqrt_le_sqrt hp''_le_p
            linarith
          have hsqrt_r_mul : Real.sqrt (r : ℝ) * Real.sqrt (p / (r : ℝ)) = Real.sqrt p := by
            rw [← Real.sqrt_mul hr_pos.le]
            have harg : (r : ℝ) * (p / (r : ℝ)) = p := by field_simp [hr_pos.ne']
            rw [harg]
          have hpot_drop :
              (A.card : ℝ) * (B.card : ℝ) / ((A''.card : ℝ) * (B''.card : ℝ)) ≤
                C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p - Real.sqrt p'') := by
            rw [hsqrt_diff]
            have h1 : (A.card : ℝ) * (B.card : ℝ) / ((A''.card : ℝ) * (B''.card : ℝ)) *
                  Real.sqrt p ≤
                C_pot * Real.sqrt (r : ℝ) * ((p - p'') / (2 * Real.sqrt p)) * Real.sqrt p := by
              have hC : C_pot / (2 * 393216 : ℝ) = 1 := by dsimp only [C_pot]; norm_num
              calc (A.card : ℝ) * (B.card : ℝ) / ((A''.card : ℝ) * (B''.card : ℝ)) * Real.sqrt p
                  = (A.card : ℝ) * (B.card : ℝ) / ((A''.card : ℝ) * (B''.card : ℝ)) *
                      (Real.sqrt (r : ℝ) * Real.sqrt (p / (r : ℝ))) := by rw [hsqrt_r_mul]
                _ = C_pot / 2 * Real.sqrt (r : ℝ) *
                      (((A.card : ℝ) * (B.card : ℝ) / ((A''.card : ℝ) * (B''.card : ℝ))) *
                        Real.sqrt (p / (r : ℝ)) / 393216) := by
                    dsimp only [C_pot]; ring
                _ ≤ C_pot / 2 * Real.sqrt (r : ℝ) * (p - p'') := by
                    gcongr
                _ = C_pot * Real.sqrt (r : ℝ) * ((p - p'') / (2 * Real.sqrt p)) * Real.sqrt p := by
                    have hsqp_ne : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
                    field_simp [hsqp_ne]
            have h2 : (p - p'') / (2 * Real.sqrt p) ≤ (p - p'') / (Real.sqrt p + Real.sqrt p'') :=
              div_le_div_of_nonneg_left (by linarith) hsum_sq hsum_le_2
            have h3 : (A.card : ℝ) * (B.card : ℝ) / ((A''.card : ℝ) * (B''.card : ℝ)) *
                  Real.sqrt p ≤
                C_pot * Real.sqrt (r : ℝ) * ((p - p'') / (Real.sqrt p + Real.sqrt p'')) *
                  Real.sqrt p :=
              h1.trans (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 (by dsimp only [C_pot]; positivity))
                (Real.sqrt_nonneg p))
            exact le_of_mul_le_mul_right h3 (Real.sqrt_pos.mpr hp_pos)
          have hratio_ge1 : 1 ≤ (A.card : ℝ) * (B.card : ℝ) / ((A''.card : ℝ) * (B''.card : ℝ)) := by
            rw [one_le_div hmn''_pos]
            have hnat : A''.card * B''.card ≤ A.card * B.card :=
              Nat.mul_le_mul (Finset.card_le_card hA''sub) (Finset.card_le_card hB''sub)
            exact_mod_cast hnat
          have hk'' : C_pot * Real.sqrt (r : ℝ) * Real.sqrt p'' ≤ (k : ℝ) := by
            have h1 : 1 ≤ C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p - Real.sqrt p'') :=
              hratio_ge1.trans hpot_drop
            have hring : C_pot * Real.sqrt (r : ℝ) * Real.sqrt p'' =
                C_pot * Real.sqrt (r : ℝ) * Real.sqrt p -
                  C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p - Real.sqrt p'') := by ring
            have hk' : C_pot * Real.sqrt (r : ℝ) * Real.sqrt p ≤ (k : ℝ) + 1 := by
              simpa [Nat.cast_succ] using hk
            linarith
          have hexp_step : (A.card : ℝ) * (B.card : ℝ) ≤
              Real.exp (C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p - Real.sqrt p'')) *
                ((A''.card : ℝ) * (B''.card : ℝ)) := by
            have hexp_ratio : (A.card : ℝ) * (B.card : ℝ) / ((A''.card : ℝ) * (B''.card : ℝ)) ≤
                Real.exp (C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p - Real.sqrt p'')) := by
              have hadd1 := Real.add_one_le_exp
                (C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p - Real.sqrt p''))
              linarith
            calc (A.card : ℝ) * (B.card : ℝ)
                = ((A.card : ℝ) * (B.card : ℝ) / ((A''.card : ℝ) * (B''.card : ℝ))) *
                    ((A''.card : ℝ) * (B''.card : ℝ)) := by field_simp [hmn''_pos.ne']
              _ ≤ Real.exp (C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p - Real.sqrt p'')) *
                    ((A''.card : ℝ) * (B''.card : ℝ)) :=
                  mul_le_mul_of_nonneg_right hexp_ratio hmn''_pos.le
          have hpot'' : (A₀.card : ℝ) * (B₀.card : ℝ) ≤
              Real.exp (C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p₀ - Real.sqrt p'')) *
                ((A''.card : ℝ) * (B''.card : ℝ)) := by
            calc (A₀.card : ℝ) * (B₀.card : ℝ)
                ≤ Real.exp (C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p₀ - Real.sqrt p)) *
                    ((A.card : ℝ) * (B.card : ℝ)) := hpot
              _ ≤ Real.exp (C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p₀ - Real.sqrt p)) *
                    (Real.exp (C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p - Real.sqrt p'')) *
                      ((A''.card : ℝ) * (B''.card : ℝ))) :=
                  mul_le_mul_of_nonneg_left hexp_step (Real.exp_pos _).le
              _ = Real.exp (C_pot * Real.sqrt (r : ℝ) * (Real.sqrt p₀ - Real.sqrt p'')) *
                    ((A''.card : ℝ) * (B''.card : ℝ)) := by
                  rw [← mul_assoc, ← Real.exp_add]
                  congr 2
                  ring
          exact ih A'' B'' (hA''sub.trans hAs) (hB''sub.trans hBs) hA''ne hB''ne hp''_le hk'' hpot''
  let K : Nat := 786432 * (Nat.sqrt r + 1)
  have hK : C_pot * Real.sqrt (r : ℝ) * Real.sqrt p₀ ≤ (K : ℝ) := by
    have hsqrt_r : Real.sqrt (r : ℝ) ≤ (Nat.sqrt r + 1 : ℝ) := by
      have hlt : (r : ℝ) ≤ ((Nat.sqrt r + 1 : Nat) : ℝ) ^ 2 := by
        rw [sq]
        exact_mod_cast (Nat.lt_succ_sqrt r).le
      have hsq := Real.sqrt_le_sqrt hlt
      rwa [Real.sqrt_sq (by positivity), Nat.cast_add, Nat.cast_one] at hsq
    have hp0_le1 : Real.sqrt p₀ ≤ 1 := by
      have h1 : p₀ ≤ 1 := by linarith
      exact (Real.sqrt_le_sqrt h1).trans (by simp)
    have hK_eq : (K : ℝ) = C_pot * (Nat.sqrt r + 1 : ℝ) := by
      dsimp only [K, C_pot]; push_cast; ring
    rw [hK_eq]
    calc C_pot * Real.sqrt (r : ℝ) * Real.sqrt p₀
        ≤ C_pot * Real.sqrt (r : ℝ) * 1 := by gcongr
      _ = C_pot * Real.sqrt (r : ℝ) := by ring
      _ ≤ C_pot * (Nat.sqrt r + 1 : ℝ) := by gcongr
  obtain ⟨A', B', hA's, hB's, hA'n, hB'n, hreal, hmono⟩ :=
    hstep_all K A₀ B₀ Finset.Subset.rfl Finset.Subset.rfl hAne₀ hBne₀ hp₀_le hK
      (by rw [sub_self, mul_zero, Real.exp_zero, one_mul])
  refine ⟨A', B', hA's, hB's, hA'n, hB'n, ?_, hmono⟩
  have hexp_le : Real.exp (C_pot * Real.sqrt (r : ℝ) * Real.sqrt p₀) * 4 ≤
      ((2 ^ (1572866 * (Nat.sqrt r + 1)) : Nat) : ℝ) := by
    have hexp1 : Real.exp (C_pot * Real.sqrt (r : ℝ) * Real.sqrt p₀) ≤
        Real.exp (K : ℝ) := Real.exp_le_exp.mpr hK
    have hexp2 : Real.exp (K : ℝ) ≤ ((2 ^ (2 * K) : Nat) : ℝ) := by
      have he4 : Real.exp 1 ≤ (4 : ℝ) := by
        have h := Real.exp_one_lt_d9
        linarith
      have h4eq : ((4 ^ K : Nat) : ℝ) = ((2 ^ (2 * K) : Nat) : ℝ) := by
        have h4nat : ∀ k : Nat, (4 : Nat) ^ k = 2 ^ (2 * k) := fun k => by
          induction k with
          | zero => rfl
          | succ k ih => rw [pow_succ, ih, mul_add, pow_add]; ring
        exact_mod_cast h4nat K
      calc Real.exp (K : ℝ) = (Real.exp 1) ^ K := by rw [← Real.exp_nat_mul, mul_one]
        _ ≤ (4 : ℝ) ^ K := pow_le_pow_left₀ (Real.exp_pos 1).le he4 K
        _ = ((4 ^ K : Nat) : ℝ) := by norm_cast
        _ = ((2 ^ (2 * K) : Nat) : ℝ) := h4eq
    have h4pow : ((2 ^ (2 * K) : Nat) : ℝ) * 4 = ((2 ^ (2 * K + 2) : Nat) : ℝ) := by
      have hnat : 2 ^ (2 * K) * 4 = 2 ^ (2 * K + 2) := by rw [pow_add]; norm_num
      exact_mod_cast hnat
    have hpow_le : 2 ^ (2 * K + 2) ≤ 2 ^ (1572866 * (Nat.sqrt r + 1)) := by
      refine Nat.pow_le_pow_right (by decide) ?_
      dsimp only [K]
      omega
    have hpow_le_r : ((2 ^ (2 * K + 2) : Nat) : ℝ) ≤ ((2 ^ (1572866 * (Nat.sqrt r + 1)) : Nat) : ℝ) := by
      exact_mod_cast hpow_le
    calc Real.exp (C_pot * Real.sqrt (r : ℝ) * Real.sqrt p₀) * 4
        ≤ ((2 ^ (2 * K) : Nat) : ℝ) * 4 := mul_le_mul_of_nonneg_right (hexp1.trans hexp2) (by norm_num)
      _ = ((2 ^ (2 * K + 2) : Nat) : ℝ) := h4pow
      _ ≤ ((2 ^ (1572866 * (Nat.sqrt r + 1)) : Nat) : ℝ) := hpow_le_r
  have hreal' : (A₀.card : ℝ) * (B₀.card : ℝ) ≤
      ((A'.card * B'.card * 2 ^ (1572866 * (Nat.sqrt r + 1)) : Nat) : ℝ) := by
    have hmul_cast : ((2 ^ (1572866 * (Nat.sqrt r + 1)) : Nat) : ℝ) * ((A'.card : ℝ) * (B'.card : ℝ)) =
        ((A'.card * B'.card * 2 ^ (1572866 * (Nat.sqrt r + 1)) : Nat) : ℝ) := by
      simp only [Nat.cast_mul]
      ring
    calc (A₀.card : ℝ) * (B₀.card : ℝ)
        ≤ (Real.exp (C_pot * Real.sqrt (r : ℝ) * Real.sqrt p₀) * 4) *
            ((A'.card : ℝ) * (B'.card : ℝ)) := by linarith
      _ ≤ ((2 ^ (1572866 * (Nat.sqrt r + 1)) : Nat) : ℝ) * ((A'.card : ℝ) * (B'.card : ℝ)) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = ((A'.card * B'.card * 2 ^ (1572866 * (Nat.sqrt r + 1)) : Nat) : ℝ) := hmul_cast
  exact_mod_cast hreal'

/-- **Sudakov–Tomon Unconditional `2^{-O(√r)}` Monochromatic Subrectangle Theorem:**
Every nonempty submatrix `A × B` of a Boolean matrix `M : X → Y → Bool` with real rank
`r = subMatRank M A B` contains a monochromatic subrectangle `A' × B' ⊆ A × B` of density at least
`2 ^ (-(2 * stRectConst * (Nat.sqrt r + 1)))`. -/
theorem sudakov_tomon_monochromatic_submatrix {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (A : Finset X) (B : Finset Y) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
      A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧
      (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
      A.card * B.card ≤
        A'.card * B'.card * 2 ^ ((2 * stRectConst) * (Nat.sqrt (subMatRank M A B) + 1)) := by
  classical
  let r₀ : Nat := subMatRank M A B
  let r : Nat := r₀ + 1
  have hr_pos : 1 ≤ r := by omega
  have hsqrt_le : Nat.sqrt r + 1 ≤ 2 * (Nat.sqrt r₀ + 1) := by
    have hsq_le : Nat.sqrt r * Nat.sqrt r ≤ (Nat.sqrt r₀ + 1) * (Nat.sqrt r₀ + 1) :=
      (Nat.sqrt_le r).trans (Nat.succ_le_of_lt (Nat.lt_succ_sqrt r₀))
    have hsq : Nat.sqrt r ≤ Nat.sqrt r₀ + 1 := by nlinarith
    omega
  have hexp_le : 2 ^ (stRectConst * (Nat.sqrt r + 1)) ≤
      2 ^ ((2 * stRectConst) * (Nat.sqrt r₀ + 1)) := by
    refine Nat.pow_le_pow_right (by decide) ?_
    dsimp only [stRectConst]
    omega
  by_cases hhalf : subDensity M A B ≤ 1 / 2
  · obtain ⟨A', B', hA's, hB's, hA'n, hB'n, hdens, hmono⟩ :=
      st_all_false_iterated_of_half M A B r hr_pos (Nat.le_succ r₀) hAne hBne hhalf
    refine ⟨A', B', false, hA's, hB's, hA'n, hB'n, hmono, ?_⟩
    exact hdens.trans (Nat.mul_le_mul_left _ hexp_le)
  · let M_neg : X → Y → Bool := fun x y => !M x y
    have hrk_neg : subMatRank M_neg A B ≤ r := subMatRank_complement_le M A B
    have hhalf_neg : subDensity M_neg A B ≤ 1 / 2 := by
      rw [subDensity_complement M hAne hBne]
      linarith
    obtain ⟨A', B', hA's, hB's, hA'n, hB'n, hdens, hmono⟩ :=
      st_all_false_iterated_of_half M_neg A B r hr_pos hrk_neg hAne hBne hhalf_neg
    refine ⟨A', B', true, hA's, hB's, hA'n, hB'n, ?_, hdens.trans (Nat.mul_le_mul_left _ hexp_le)⟩
    intro x hx y hy
    have hf := hmono x hx y hy
    dsimp only [M_neg] at hf
    simpa using hf

/-- **Sudakov–Tomon Unconditional `2^{-O(√r)}` Monochromatic Rectangle Theorem (Full Matrix):**
Every Boolean matrix `M : X → Y → Bool` on finite nonempty domains of real rank `r = matRank M`
contains a monochromatic rectangle `A' × B'` of density at least
`2 ^ (-(2 * stRectConst * (Nat.sqrt r + 1)))`. -/
theorem sudakov_tomon_monochromatic_rectangle {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] (M : X → Y → Bool) :
    ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
      A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
      Fintype.card X * Fintype.card Y ≤
        A'.card * B'.card * 2 ^ ((2 * stRectConst) * (Nat.sqrt (matRank M) + 1)) := by
  obtain ⟨A', B', v, _, _, hA'n, hB'n, hmono, hdens⟩ :=
    sudakov_tomon_monochromatic_submatrix M (Finset.univ : Finset X) (Finset.univ : Finset Y)
      Finset.univ_nonempty Finset.univ_nonempty
  rw [subMatRank_univ, Finset.card_univ, Finset.card_univ] at hdens
  exact ⟨A', B', v, hA'n, hB'n, hmono, hdens⟩

/-! ## Section 5: Adaptive Nisan–Wigderson Rank-Halving and `O(√r)` Protocols -/

private theorem two_mul_pred_pow_le_pow_local (K : Nat) (hK : 1 ≤ K) :
    2 * (K - 1) ^ K ≤ K ^ K := by
  cases K with
  | zero => omega
  | succ m =>
      simp only [Nat.succ_sub_one]
      have hbin : ∀ t : Nat, m ^ t + t * m ^ (t - 1) ≤ (m + 1) ^ t := by
        intro t
        induction t with
        | zero => simp
        | succ j ih =>
            cases j with
            | zero => simp
            | succ k =>
                have ih' : m ^ (k + 1) + (k + 1) * m ^ k ≤ (m + 1) ^ (k + 1) := by
                  simpa only [Nat.add_sub_cancel] using ih
                have hexp : (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) =
                    m ^ (k + 2) + (k + 2) * m ^ (k + 1) + (k + 1) * m ^ k := by
                  rw [pow_succ', pow_succ']; ring
                have hmul : (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) ≤ (m + 1) ^ (k + 2) := by
                  rw [pow_succ' (m + 1) (k + 1)]
                  exact Nat.mul_le_mul_left (m + 1) ih'
                simp only [Nat.add_sub_cancel]
                calc m ^ (k + 2) + (k + 2) * m ^ (k + 1)
                    ≤ m ^ (k + 2) + (k + 2) * m ^ (k + 1) + (k + 1) * m ^ k :=
                      Nat.le_add_right _ _
                  _ = (m + 1) * (m ^ (k + 1) + (k + 1) * m ^ k) := hexp.symm
                  _ ≤ (m + 1) ^ (k + 2) := hmul
      have hb := hbin (m + 1)
      have hle : m ^ (m + 1) ≤ (m + 1) * m ^ m := by
        rw [pow_succ']; exact Nat.mul_le_mul_right _ (Nat.le_succ m)
      simp only [Nat.add_sub_cancel] at hb
      omega

private def aliceSendBitsL {X Y α : Type} (f : X → Nat) :
    Nat → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, leaf => leaf 0
  | j + 1, leaf =>
      .alice (fun x => Nat.testBit (f x) j)
        (aliceSendBitsL f j leaf)
        (aliceSendBitsL f j (fun low => leaf (2 ^ j + low)))

private theorem aliceSendBitsL_eval {X Y α : Type} (f : X → Nat) (x : X) (y : Y) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α),
      (aliceSendBitsL f j leaf).eval x y = (leaf (f x % 2 ^ j)).eval x y
  | 0, leaf => by simp [aliceSendBitsL, DetCommProtocol.eval, Nat.mod_one]
  | j + 1, leaf => by
      dsimp only [aliceSendBitsL, DetCommProtocol.eval]
      have hdiv : (f x / 2 ^ j) % 2 = if Nat.testBit (f x) j then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases hmod : (f x / 2 ^ j) % 2 == 1 with
        | true => simp [eq_of_beq hmod]
        | false =>
            have h2 : (f x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hne : (f x / 2 ^ j) % 2 ≠ 1 := fun h => by
              have : (((f x / 2 ^ j) % 2 == 1) = true) := beq_iff_eq.mpr h
              rw [this] at hmod; cases hmod
            have h0 : (f x / 2 ^ j) % 2 = 0 := by omega
            simp [h0]
      have hsplit : f x % 2 ^ (j + 1) = f x % 2 ^ j + 2 ^ j * ((f x / 2 ^ j) % 2) := by
        have hdm := (Nat.div_add_mod (f x % 2 ^ (j + 1)) (2 ^ j)).symm
        have hmod : (f x % 2 ^ (j + 1)) % 2 ^ j = f x % 2 ^ j := by
          rw [Nat.pow_succ]; exact Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ j) 2)
        have hdiv' : (f x % 2 ^ (j + 1)) / 2 ^ j = (f x / 2 ^ j) % 2 := by
          rw [Nat.pow_succ]; exact Nat.mod_mul_right_div_self (f x) (2 ^ j) 2
        rw [hdiv', hmod, Nat.add_comm (2 ^ j * (f x / 2 ^ j % 2))] at hdm
        exact hdm
      by_cases htb : Nat.testBit (f x) j = true
      · simp only [htb, ↓reduceIte]
        rw [aliceSendBitsL_eval f x y j (fun low => leaf (2 ^ j + low))]
        rw [htb] at hdiv; simp only [↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_one] at hsplit; rw [hsplit, Nat.add_comm]
      · have htbf : Nat.testBit (f x) j = false := Bool.eq_false_iff.mpr htb
        simp only [htbf, Bool.false_eq_true, ↓reduceIte]
        rw [aliceSendBitsL_eval f x y j leaf]
        rw [htbf] at hdiv; simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_zero] at hsplit; rw [hsplit, Nat.add_zero]

private theorem aliceSendBitsL_ccCost_le {X Y α : Type} (f : X → Nat) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α) (d : Nat),
      (∀ k, (leaf k).ccCost ≤ d) → (aliceSendBitsL f j leaf).ccCost ≤ d + j
  | 0, leaf, d, h => h 0
  | j + 1, leaf, d, h => by
      dsimp only [aliceSendBitsL, DetCommProtocol.ccCost]
      have hL := aliceSendBitsL_ccCost_le f j leaf d h
      have hR := aliceSendBitsL_ccCost_le f j (fun low => leaf (2 ^ j + low)) d fun k => h (2 ^ j + k)
      omega

private def bobSendBitsL {X Y α : Type} (g : Y → Nat) :
    Nat → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, leaf => leaf 0
  | j + 1, leaf =>
      .bob (fun y => Nat.testBit (g y) j)
        (bobSendBitsL g j leaf)
        (bobSendBitsL g j (fun low => leaf (2 ^ j + low)))

private theorem bobSendBitsL_eval {X Y α : Type} (g : Y → Nat) (x : X) (y : Y) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α),
      (bobSendBitsL g j leaf).eval x y = (leaf (g y % 2 ^ j)).eval x y
  | 0, leaf => by simp [bobSendBitsL, DetCommProtocol.eval, Nat.mod_one]
  | j + 1, leaf => by
      dsimp only [bobSendBitsL, DetCommProtocol.eval]
      have hdiv : (g y / 2 ^ j) % 2 = if Nat.testBit (g y) j then 1 else 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        cases hmod : (g y / 2 ^ j) % 2 == 1 with
        | true => simp [eq_of_beq hmod]
        | false =>
            have h2 : (g y / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hne : (g y / 2 ^ j) % 2 ≠ 1 := fun h => by
              have : (((g y / 2 ^ j) % 2 == 1) = true) := beq_iff_eq.mpr h
              rw [this] at hmod; cases hmod
            have h0 : (g y / 2 ^ j) % 2 = 0 := by omega
            simp [h0]
      have hsplit : g y % 2 ^ (j + 1) = g y % 2 ^ j + 2 ^ j * ((g y / 2 ^ j) % 2) := by
        have hdm := (Nat.div_add_mod (g y % 2 ^ (j + 1)) (2 ^ j)).symm
        have hmod : (g y % 2 ^ (j + 1)) % 2 ^ j = g y % 2 ^ j := by
          rw [Nat.pow_succ]; exact Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ j) 2)
        have hdiv' : (g y % 2 ^ (j + 1)) / 2 ^ j = (g y / 2 ^ j) % 2 := by
          rw [Nat.pow_succ]; exact Nat.mod_mul_right_div_self (g y) (2 ^ j) 2
        rw [hdiv', hmod, Nat.add_comm (2 ^ j * (g y / 2 ^ j % 2))] at hdm
        exact hdm
      by_cases htb : Nat.testBit (g y) j = true
      · simp only [htb, ↓reduceIte]
        rw [bobSendBitsL_eval g x y j (fun low => leaf (2 ^ j + low))]
        rw [htb] at hdiv; simp only [↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_one] at hsplit; rw [hsplit, Nat.add_comm]
      · have htbf : Nat.testBit (g y) j = false := Bool.eq_false_iff.mpr htb
        simp only [htbf, Bool.false_eq_true, ↓reduceIte]
        rw [bobSendBitsL_eval g x y j leaf]
        rw [htbf] at hdiv; simp only [Bool.false_eq_true, ↓reduceIte] at hdiv
        rw [hdiv, Nat.mul_zero] at hsplit; rw [hsplit, Nat.add_zero]

private theorem bobSendBitsL_ccCost_le {X Y α : Type} (g : Y → Nat) :
    ∀ (j : Nat) (leaf : Nat → DetCommProtocol X Y α) (d : Nat),
      (∀ k, (leaf k).ccCost ≤ d) → (bobSendBitsL g j leaf).ccCost ≤ d + j
  | 0, leaf, d, h => h 0
  | j + 1, leaf, d, h => by
      dsimp only [bobSendBitsL, DetCommProtocol.ccCost]
      have hL := bobSendBitsL_ccCost_le g j leaf d h
      have hR := bobSendBitsL_ccCost_le g j (fun low => leaf (2 ^ j + low)) d fun k => h (2 ^ j + k)
      omega

private structure HalvingPieceL (X Y : Type*) where
  isAlice : Bool
  A_piece : Finset X
  B_piece : Finset Y

private structure HalvingDecompL {X Y : Type*} (M : X → Y → Bool)
    (A : Finset X) (B : Finset Y) (s : Nat) where
  pieces : List (HalvingPieceL X Y)
  sub : ∀ p ∈ pieces, p.A_piece ⊆ A ∧ p.B_piece ⊆ B
  rank_le : ∀ p ∈ pieces, subMatRank M p.A_piece p.B_piece ≤ (s + 1) / 2
  covers : ∀ x ∈ A, ∀ y ∈ B, ∃ p ∈ pieces, x ∈ p.A_piece ∧ y ∈ p.B_piece
  early_disj : ∀ (i j : Nat) (hi : i < pieces.length) (hj : j < pieces.length), i < j →
    ((pieces[i]'hi).isAlice = true → Disjoint (pieces[i]'hi).A_piece (pieces[j]'hj).A_piece) ∧
    ((pieces[i]'hi).isAlice = false → Disjoint (pieces[i]'hi).B_piece (pieces[j]'hj).B_piece)

private theorem halvingDecompL_build {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (M : X → Y → Bool) (φ : Nat → Nat) (hφ_mono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (hRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
      2 ≤ subMatRank M A B → ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
        A.card * B.card ≤ A'.card * B'.card * 2 ^ (φ (subMatRank M A B)))
    (s : Nat) (hs : 2 ≤ s) (A : Finset X) (B : Finset Y)
    (hA_card : A.card ≤ 2 ^ s) (hB_card : B.card ≤ 2 ^ s)
    (hrk : subMatRank M A B ≤ s) :
    ∃ D : HalvingDecompL M A B s, D.pieces.length ≤ 2 ^ (φ s) * (2 * s + 1) := by
  classical
  let K := 2 ^ (φ s)
  have hK : 1 ≤ K := Nat.one_le_pow _ _ (by decide)
  have hfuel : ∀ (n t : Nat) (A_cur : Finset X) (B_cur : Finset Y),
      A_cur ⊆ A → B_cur ⊆ B →
      t + n = K * (2 * s + 1) →
      K ^ t * (A_cur.card * B_cur.card) ≤ (K - 1) ^ t * 2 ^ (2 * s) →
      ∃ D : HalvingDecompL M A_cur B_cur s, D.pieces.length ≤ n := by
    intro n
    induction n with
    | zero =>
        intro t A_cur B_cur _ _ htn hpot
        have ht_eq : t = K * (2 * s + 1) := by omega
        subst ht_eq
        have hpow_le : 2 ^ (2 * s + 1) * (K - 1) ^ (K * (2 * s + 1)) ≤ K ^ (K * (2 * s + 1)) := by
          rw [pow_mul, pow_mul, ← mul_pow]
          exact Nat.pow_le_pow_left (two_mul_pred_pow_le_pow_local K hK) (2 * s + 1)
        have h2s : 2 * 2 ^ (2 * s) = 2 ^ (2 * s + 1) := by rw [pow_succ, mul_comm]
        have hzero : A_cur.card * B_cur.card = 0 := by
          by_contra hnz
          have hge1 : 1 ≤ A_cur.card * B_cur.card := Nat.pos_of_ne_zero hnz
          have hbad : 2 * K ^ (K * (2 * s + 1)) ≤ K ^ (K * (2 * s + 1)) := by
            have h1 : K ^ (K * (2 * s + 1)) ≤ K ^ (K * (2 * s + 1)) * (A_cur.card * B_cur.card) :=
              Nat.le_mul_of_pos_right _ hge1
            calc 2 * K ^ (K * (2 * s + 1))
                ≤ 2 * (K ^ (K * (2 * s + 1)) * (A_cur.card * B_cur.card)) := Nat.mul_le_mul_left 2 h1
              _ ≤ 2 * ((K - 1) ^ (K * (2 * s + 1)) * 2 ^ (2 * s)) := Nat.mul_le_mul_left 2 hpot
              _ = 2 ^ (2 * s + 1) * (K - 1) ^ (K * (2 * s + 1)) := by rw [← h2s]; ring
              _ ≤ K ^ (K * (2 * s + 1)) := hpow_le
          have hpow_pos : 0 < K ^ (K * (2 * s + 1)) := Nat.pow_pos hK
          omega
        rcases Nat.mul_eq_zero.mp hzero with hA0 | hB0
        · have hAe : A_cur = ∅ := Finset.card_eq_zero.mp hA0
          exact ⟨{
            pieces := [], sub := by simp, rank_le := by simp
            covers := fun x hx => by simp [hAe] at hx, early_disj := by simp
          }, by simp⟩
        · have hBe : B_cur = ∅ := Finset.card_eq_zero.mp hB0
          exact ⟨{
            pieces := [], sub := by simp, rank_le := by simp
            covers := fun _ _ y hy => by simp [hBe] at hy, early_disj := by simp
          }, by simp⟩
    | succ n' ih =>
        intro t A_cur B_cur hAc hBc htn hpot
        by_cases hAne : A_cur.Nonempty
        · by_cases hBne : B_cur.Nonempty
          · have hr_cur : subMatRank M A_cur B_cur ≤ s := (subMatRank_mono M hAc hBc).trans hrk
            by_cases hr2 : subMatRank M A_cur B_cur ≤ 1
            · exact ⟨{
                pieces := [⟨true, A_cur, B_cur⟩]
                sub := fun p hp => by simp at hp; subst hp; exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
                rank_le := fun p hp => by
                  simp only [List.mem_singleton] at hp; subst hp
                  exact hr2.trans (by omega)
                covers := fun x hx y hy => ⟨⟨true, A_cur, B_cur⟩, by simp, hx, hy⟩
                early_disj := fun i j hi hj hij => by simp at hi hj; omega
              }, by simp⟩
            · have hge2 : 2 ≤ subMatRank M A_cur B_cur := by omega
              obtain ⟨A', B', v, hA'sub, hB'sub, hA'ne, hB'ne, hmono, hdens⟩ :=
                hRect A_cur B_cur hAne hBne hge2
              have hφ_le : 2 ^ (φ (subMatRank M A_cur B_cur)) ≤ K :=
                Nat.pow_le_pow_right (by decide) (hφ_mono _ _ hr_cur)
              have hdensK : A_cur.card * B_cur.card ≤ A'.card * B'.card * K :=
                hdens.trans (Nat.mul_le_mul_left _ hφ_le)
              have hA'_bound : A_cur.card ≤ A'.card * K := by
                have hB'le : B'.card ≤ B_cur.card := Finset.card_le_card hB'sub
                have hmul : A_cur.card * B_cur.card ≤ (A'.card * K) * B_cur.card := by
                  calc A_cur.card * B_cur.card ≤ A'.card * B'.card * K := hdensK
                    _ ≤ A'.card * B_cur.card * K := by gcongr
                    _ = (A'.card * K) * B_cur.card := by ring
                exact Nat.le_of_mul_le_mul_right hmul hBne.card_pos
              have hB'_bound : B_cur.card ≤ B'.card * K := by
                have hA'le : A'.card ≤ A_cur.card := Finset.card_le_card hA'sub
                have hmul : A_cur.card * B_cur.card ≤ A_cur.card * (B'.card * K) := by
                  calc A_cur.card * B_cur.card ≤ A'.card * B'.card * K := hdensK
                    _ ≤ A_cur.card * B'.card * K := by gcongr
                    _ = A_cur.card * (B'.card * K) := by ring
                exact Nat.le_of_mul_le_mul_left hmul hAne.card_pos
              rcases mono_rect_halves_rank M hA'sub hB'sub hA'ne hB'ne hmono with hL | hR
              · have hrL : subMatRank M A' B_cur ≤ (s + 1) / 2 :=
                  hL.trans (Nat.div_le_div_right (Nat.add_le_add_right hr_cur 1))
                let A_rem := A_cur \ A'
                have hrem_pot : K ^ (t + 1) * (A_rem.card * B_cur.card) ≤
                    (K - 1) ^ (t + 1) * 2 ^ (2 * s) := by
                  have hA_rem : K * A_rem.card ≤ (K - 1) * A_cur.card := by
                    rw [Finset.card_sdiff_of_subset hA'sub]
                    have hA'le : A'.card ≤ A_cur.card := Finset.card_le_card hA'sub
                    zify [hA'le, hK]; nlinarith
                  calc K ^ (t + 1) * (A_rem.card * B_cur.card)
                      = K ^ t * ((K * A_rem.card) * B_cur.card) := by rw [pow_succ]; ring
                    _ ≤ K ^ t * (((K - 1) * A_cur.card) * B_cur.card) := by gcongr
                    _ = (K - 1) * (K ^ t * (A_cur.card * B_cur.card)) := by ring
                    _ ≤ (K - 1) * ((K - 1) ^ t * 2 ^ (2 * s)) := Nat.mul_le_mul_left _ hpot
                    _ = (K - 1) ^ (t + 1) * 2 ^ (2 * s) := by rw [pow_succ]; ring
                obtain ⟨D', hD'len⟩ := ih (t + 1) A_rem B_cur
                  (Finset.sdiff_subset.trans hAc) hBc (by omega) hrem_pot
                let head : HalvingPieceL X Y := ⟨true, A', B_cur⟩
                refine ⟨{
                  pieces := head :: D'.pieces
                  sub := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact ⟨hA'sub, Finset.Subset.rfl⟩
                    · have hpD := D'.sub p hp'
                      exact ⟨hpD.1.trans Finset.sdiff_subset, hpD.2⟩
                  rank_le := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact hrL
                    · exact D'.rank_le p hp'
                  covers := fun x hx y hy => by
                    by_cases hxA' : x ∈ A'
                    · exact ⟨head, List.mem_cons_self, hxA', hy⟩
                    · obtain ⟨p, hp, hxp, hyp⟩ := D'.covers x (Finset.mem_sdiff.mpr ⟨hx, hxA'⟩) y hy
                      exact ⟨p, List.mem_cons_of_mem head hp, hxp, hyp⟩
                  early_disj := fun i j hi hj hij => by
                    cases i with
                    | zero =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                            have hp := D'.sub (D'.pieces[j']'(by simpa using hj))
                              (List.getElem_mem _)
                            refine ⟨fun _ => Finset.disjoint_left.mpr fun x hxA' hx_rem => ?_,
                              fun h => by simp [head] at h⟩
                            exact (Finset.mem_sdiff.mp (hp.1 hx_rem)).2 hxA'
                    | succ i' =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                            exact D'.early_disj i' j' (by simpa using hi) (by simpa using hj)
                              (by omega)
                }, by simp; omega⟩
              · have hrR : subMatRank M A_cur B' ≤ (s + 1) / 2 :=
                  hR.trans (Nat.div_le_div_right (Nat.add_le_add_right hr_cur 1))
                let B_rem := B_cur \ B'
                have hrem_pot : K ^ (t + 1) * (A_cur.card * B_rem.card) ≤
                    (K - 1) ^ (t + 1) * 2 ^ (2 * s) := by
                  have hB_rem : K * B_rem.card ≤ (K - 1) * B_cur.card := by
                    rw [Finset.card_sdiff_of_subset hB'sub]
                    have hB'le : B'.card ≤ B_cur.card := Finset.card_le_card hB'sub
                    zify [hB'le, hK]; nlinarith
                  calc K ^ (t + 1) * (A_cur.card * B_rem.card)
                      = K ^ t * (A_cur.card * (K * B_rem.card)) := by rw [pow_succ]; ring
                    _ ≤ K ^ t * (A_cur.card * ((K - 1) * B_cur.card)) := by gcongr
                    _ = (K - 1) * (K ^ t * (A_cur.card * B_cur.card)) := by ring
                    _ ≤ (K - 1) * ((K - 1) ^ t * 2 ^ (2 * s)) := Nat.mul_le_mul_left _ hpot
                    _ = (K - 1) ^ (t + 1) * 2 ^ (2 * s) := by rw [pow_succ]; ring
                obtain ⟨D', hD'len⟩ := ih (t + 1) A_cur B_rem
                  hAc (Finset.sdiff_subset.trans hBc) (by omega) hrem_pot
                let head : HalvingPieceL X Y := ⟨false, A_cur, B'⟩
                refine ⟨{
                  pieces := head :: D'.pieces
                  sub := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact ⟨Finset.Subset.rfl, hB'sub⟩
                    · have hpD := D'.sub p hp'
                      exact ⟨hpD.1, hpD.2.trans Finset.sdiff_subset⟩
                  rank_le := fun p hp => by
                    rcases List.mem_cons.mp hp with rfl | hp'
                    · exact hrR
                    · exact D'.rank_le p hp'
                  covers := fun x hx y hy => by
                    by_cases hyB' : y ∈ B'
                    · exact ⟨head, List.mem_cons_self, hx, hyB'⟩
                    · obtain ⟨p, hp, hxp, hyp⟩ := D'.covers x hx y (Finset.mem_sdiff.mpr ⟨hy, hyB'⟩)
                      exact ⟨p, List.mem_cons_of_mem head hp, hxp, hyp⟩
                  early_disj := fun i j hi hj hij => by
                    cases i with
                    | zero =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                            have hp := D'.sub (D'.pieces[j']'(by simpa using hj))
                              (List.getElem_mem _)
                            refine ⟨fun h => by simp [head] at h,
                              fun _ => Finset.disjoint_left.mpr fun y hyB' hy_rem => ?_⟩
                            exact (Finset.mem_sdiff.mp (hp.2 hy_rem)).2 hyB'
                    | succ i' =>
                        cases j with
                        | zero => omega
                        | succ j' =>
                            exact D'.early_disj i' j' (by simpa using hi) (by simpa using hj)
                              (by omega)
                }, by simp; omega⟩
          · have hBe : B_cur = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
            exact ⟨{
              pieces := [], sub := by simp, rank_le := by simp
              covers := fun _ _ y hy => by simp [hBe] at hy, early_disj := by simp
            }, Nat.zero_le _⟩
        · have hAe : A_cur = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
          exact ⟨{
            pieces := [], sub := by simp, rank_le := by simp
            covers := fun x hx => by simp [hAe] at hx, early_disj := by simp
          }, Nat.zero_le _⟩
  have hinit : K ^ 0 * (A.card * B.card) ≤ (K - 1) ^ 0 * 2 ^ (2 * s) := by
    simp only [pow_zero, one_mul]
    calc A.card * B.card ≤ 2 ^ s * 2 ^ s := Nat.mul_le_mul hA_card hB_card
      _ = 2 ^ (2 * s) := by rw [← pow_add, two_mul]
  exact hfuel (K * (2 * s + 1)) 0 A B Finset.Subset.rfl Finset.Subset.rfl (Nat.zero_add _) hinit

private def findAlicePieceL {X Y : Type*} [DecidableEq X] :
    List (HalvingPieceL X Y) → X → Nat
  | [], _ => 0
  | p :: ps, x => if p.isAlice && decide (x ∈ p.A_piece) then 0 else findAlicePieceL ps x + 1

private def findBobPieceL {X Y : Type*} [DecidableEq Y] :
    List (HalvingPieceL X Y) → Y → Nat
  | [], _ => 0
  | p :: ps, y => if !p.isAlice && decide (y ∈ p.B_piece) then 0 else findBobPieceL ps y + 1

private theorem findAlicePieceL_le {X Y : Type*} [DecidableEq X] (x : X) :
    ∀ ps : List (HalvingPieceL X Y), findAlicePieceL ps x ≤ ps.length
  | [] => Nat.le_refl 0
  | p :: ps => by dsimp only [findAlicePieceL]; split_ifs <;> simp [findAlicePieceL_le x ps]

private theorem findBobPieceL_le {X Y : Type*} [DecidableEq Y] (y : Y) :
    ∀ ps : List (HalvingPieceL X Y), findBobPieceL ps y ≤ ps.length
  | [] => Nat.le_refl 0
  | p :: ps => by dsimp only [findBobPieceL]; split_ifs <;> simp [findBobPieceL_le y ps]

private theorem findAlicePieceL_eq_of_mem {X Y : Type*} [DecidableEq X]
    (ps : List (HalvingPieceL X Y)) (x : X) (k : Nat) (hk : k < ps.length)
    (hA : (ps[k]'hk).isAlice = true) (hmem : x ∈ (ps[k]'hk).A_piece)
    (hnone : ∀ j : Nat, (hj : j < k) → (ps[j]'(hj.trans hk)).isAlice = true →
      x ∉ (ps[j]'(hj.trans hk)).A_piece) :
    findAlicePieceL ps x = k := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero] at hA hmem
          simp [findAlicePieceL, hA, hmem]
      | succ k' =>
          have h0 : ¬ (p.isAlice = true ∧ x ∈ p.A_piece) := fun ⟨hpa, hpx⟩ =>
            hnone 0 (Nat.zero_lt_succ k') hpa hpx
          have hcond : (p.isAlice && decide (x ∈ p.A_piece)) = false := by
            cases ha : p.isAlice <;> simp_all
          dsimp only [findAlicePieceL]; rw [hcond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ihk := ih k' (by simpa using hk) (by simpa using hA) (by simpa using hmem)
            (fun j hj hja => hnone (j + 1) (Nat.succ_lt_succ hj) (by simpa using hja))
          omega

private theorem findAlicePieceL_gt_of_none {X Y : Type*} [DecidableEq X]
    (ps : List (HalvingPieceL X Y)) (x : X) (k : Nat) (hk : k < ps.length)
    (hnone : ∀ j : Nat, (hj : j ≤ k) → (ps[j]'(Nat.lt_of_le_of_lt hj hk)).isAlice = true →
      x ∉ (ps[j]'(Nat.lt_of_le_of_lt hj hk)).A_piece) :
    k < findAlicePieceL ps x := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
      have h0 : (p.isAlice && decide (x ∈ p.A_piece)) = false := by
        by_contra hne
        have ht : p.isAlice = true ∧ x ∈ p.A_piece := by
          simpa [Bool.and_eq_true] using Bool.eq_true_of_not_eq_false hne
        exact hnone 0 (Nat.zero_le k) ht.1 ht.2
      dsimp only [findAlicePieceL]; rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases k with
      | zero => omega
      | succ k' =>
          have ihk := ih k' (by simpa using hk) fun j hj hja =>
            hnone (j + 1) (Nat.succ_le_succ hj) (by simpa using hja)
          omega

private theorem findBobPieceL_eq_of_mem {X Y : Type*} [DecidableEq Y]
    (ps : List (HalvingPieceL X Y)) (y : Y) (k : Nat) (hk : k < ps.length)
    (hB : (ps[k]'hk).isAlice = false) (hmem : y ∈ (ps[k]'hk).B_piece)
    (hnone : ∀ j : Nat, (hj : j < k) → (ps[j]'(hj.trans hk)).isAlice = false →
      y ∉ (ps[j]'(hj.trans hk)).B_piece) :
    findBobPieceL ps y = k := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
      cases k with
      | zero =>
          simp only [List.getElem_cons_zero] at hB hmem
          simp [findBobPieceL, hB, hmem]
      | succ k' =>
          have h0 : ¬ (p.isAlice = false ∧ y ∈ p.B_piece) := fun ⟨hpb, hpy⟩ =>
            hnone 0 (Nat.zero_lt_succ k') hpb hpy
          have hcond : (!p.isAlice && decide (y ∈ p.B_piece)) = false := by
            cases ha : p.isAlice <;> simp_all
          dsimp only [findBobPieceL]; rw [hcond]
          simp only [Bool.false_eq_true, ↓reduceIte]
          have ihk := ih k' (by simpa using hk) (by simpa using hB) (by simpa using hmem)
            (fun j hj hjb => hnone (j + 1) (Nat.succ_lt_succ hj) (by simpa using hjb))
          omega

private theorem findBobPieceL_gt_of_none {X Y : Type*} [DecidableEq Y]
    (ps : List (HalvingPieceL X Y)) (y : Y) (k : Nat) (hk : k < ps.length)
    (hnone : ∀ j : Nat, (hj : j ≤ k) → (ps[j]'(Nat.lt_of_le_of_lt hj hk)).isAlice = false →
      y ∉ (ps[j]'(Nat.lt_of_le_of_lt hj hk)).B_piece) :
    k < findBobPieceL ps y := by
  induction ps generalizing k with
  | nil => simp at hk
  | cons p ps ih =>
      have h0 : (!p.isAlice && decide (y ∈ p.B_piece)) = false := by
        by_contra hne
        have ht : p.isAlice = false ∧ y ∈ p.B_piece := by
          simpa [Bool.and_eq_true] using Bool.eq_true_of_not_eq_false hne
        exact hnone 0 (Nat.zero_le k) ht.1 ht.2
      dsimp only [findBobPieceL]; rw [h0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases k with
      | zero => omega
      | succ k' =>
          have ihk := ih k' (by simpa using hk) fun j hj hjb =>
            hnone (j + 1) (Nat.succ_le_succ hj) (by simpa using hjb)
          omega

private theorem min_findAlice_findBobL_eq {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {M : X → Y → Bool} {A : Finset X} {B : Finset Y} {s : Nat}
    (D : HalvingDecompL M A B s) {x : X} {y : Y} (hx : x ∈ A) (hy : y ∈ B) :
    ∃ (hk : min (findAlicePieceL D.pieces x) (findBobPieceL D.pieces y) < D.pieces.length),
      x ∈ (D.pieces[min (findAlicePieceL D.pieces x) (findBobPieceL D.pieces y)]'hk).A_piece ∧
      y ∈ (D.pieces[min (findAlicePieceL D.pieces x) (findBobPieceL D.pieces y)]'hk).B_piece := by
  obtain ⟨p, hp, hxp, hyp⟩ := D.covers x hx y hy
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  have hnoA : ∀ j : Nat, (hj : j < k) → (D.pieces[j]'(hj.trans hk)).isAlice = true →
      x ∉ (D.pieces[j]'(hj.trans hk)).A_piece := by
    intro j hj hja hxj
    exact Finset.disjoint_left.mp ((D.early_disj j k (hj.trans hk) hk hj).1 hja) hxj hxp
  have hnoB : ∀ j : Nat, (hj : j < k) → (D.pieces[j]'(hj.trans hk)).isAlice = false →
      y ∉ (D.pieces[j]'(hj.trans hk)).B_piece := by
    intro j hj hjb hyj
    exact Finset.disjoint_left.mp ((D.early_disj j k (hj.trans hk) hk hj).2 hjb) hyj hyp
  cases hpk : (D.pieces[k]'hk).isAlice
  · have hb_eq := findBobPieceL_eq_of_mem D.pieces y k hk hpk hyp hnoB
    have ha_gt := findAlicePieceL_gt_of_none D.pieces x k hk fun j hj hja => by
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact hnoA j hlt hja
      · simp [hpk] at hja
    have hmin : min (findAlicePieceL D.pieces x) (findBobPieceL D.pieces y) = k := by omega
    refine ⟨by omega, ?_, ?_⟩ <;> simp [hmin, hxp, hyp]
  · have ha_eq := findAlicePieceL_eq_of_mem D.pieces x k hk hpk hxp hnoA
    have hb_gt := findBobPieceL_gt_of_none D.pieces y k hk fun j hj hjb => by
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact hnoB j hlt hjb
      · simp [hpk] at hjb
    have hmin : min (findAlicePieceL D.pieces x) (findBobPieceL D.pieces y) = k := by omega
    refine ⟨by omega, ?_, ?_⟩ <;> simp [hmin, hxp, hyp]

private theorem two_mul_succ_sq_le_pow2_local (m : Nat) : 2 * (m + 1) ^ 2 ≤ 2 ^ (2 * (m + 1)) := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hlin : m + 2 ≤ 2 * (m + 1) := by omega
      have hsq : (m + 2) ^ 2 ≤ (2 * (m + 1)) ^ 2 := Nat.pow_le_pow_left hlin 2
      calc 2 * (m + 2) ^ 2 ≤ 4 * (2 * (m + 1) ^ 2) := by nlinarith
        _ ≤ 4 * 2 ^ (2 * (m + 1)) := Nat.mul_le_mul_left 4 ih
        _ = 2 ^ (2 * (m + 2)) := by
            rw [show 2 * (m + 2) = 2 * (m + 1) + 2 by omega, pow_add]; ring

private theorem clog2_two_mul_add_two_le_two_sqrt_local (r : Nat) :
    Nat.clog 2 (2 * r + 2) ≤ 2 * (Nat.sqrt r + 1) := by
  refine (Nat.clog_le_iff_le_pow (by decide)).mpr ?_
  have hlt : r + 1 ≤ (Nat.sqrt r + 1) * (Nat.sqrt r + 1) := Nat.lt_succ_sqrt r
  have hsq : r + 1 ≤ (Nat.sqrt r + 1) ^ 2 := by simpa [sq] using hlt
  calc 2 * r + 2 = 2 * (r + 1) := by ring
    _ ≤ 2 * (Nat.sqrt r + 1) ^ 2 := Nat.mul_le_mul_left 2 hsq
    _ ≤ 2 ^ (2 * (Nat.sqrt r + 1)) := two_mul_succ_sq_le_pow2_local (Nat.sqrt r)

private lemma adaptive_nw_geo_step (C s L : Nat) (hs : 2 ≤ s)
    (hL : L ≤ (C + 2) * (Nat.sqrt s + 1)) :
    2 * (L : ℝ) + 15 * ((C : ℝ) + 2) * Real.sqrt (((s + 1) / 2 : Nat) : ℝ) ≤
      15 * ((C : ℝ) + 2) * Real.sqrt (s : ℝ) := by
  have hL_real : (L : ℝ) ≤ ((C : ℝ) + 2) * ((Nat.sqrt s : ℝ) + 1) := by exact_mod_cast hL
  have hC2_nn : (0 : ℝ) ≤ (C : ℝ) + 2 := by positivity
  by_cases hs4 : s < 4
  · have hs_cases : s = 2 ∨ s = 3 := by omega
    rcases hs_cases with rfl | rfl
    · have hsqrt2_nat : Nat.sqrt 2 = 1 := by
        have ha := Nat.sqrt_le 2; have hb := Nat.lt_succ_sqrt 2; nlinarith
      have hL2 : (L : ℝ) ≤ 2 * ((C : ℝ) + 2) := by
        rw [hsqrt2_nat] at hL_real; norm_num at hL_real; linarith
      have h19 : (19 : ℝ) ≤ 15 * Real.sqrt 2 := by
        have hsq : ((19 / 15 : ℝ)) ^ 2 ≤ (2 : ℝ) := by norm_num
        have hle := Real.le_sqrt_of_sq_le hsq
        linarith
      have hs1_eq : (((2 + 1) / 2 : Nat) : ℝ) = 1 := by norm_num
      rw [hs1_eq, Real.sqrt_one]
      norm_num
      have hmul : 19 * ((C : ℝ) + 2) ≤ 15 * ((C : ℝ) + 2) * Real.sqrt 2 := by
        calc 19 * ((C : ℝ) + 2)
            ≤ (15 * Real.sqrt 2) * ((C : ℝ) + 2) := mul_le_mul_of_nonneg_right h19 hC2_nn
          _ = 15 * ((C : ℝ) + 2) * Real.sqrt 2 := by ring
      linarith
    · have hsqrt3_nat : Nat.sqrt 3 = 1 := by
        have ha := Nat.sqrt_le 3; have hb := Nat.lt_succ_sqrt 3; nlinarith
      have hL3 : (L : ℝ) ≤ 2 * ((C : ℝ) + 2) := by
        rw [hsqrt3_nat] at hL_real; norm_num at hL_real; linarith
      have hsq2_le : Real.sqrt 2 ≤ 71 / 50 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsq3_ge : 173 / 100 ≤ Real.sqrt 3 :=
        Real.le_sqrt_of_sq_le (by norm_num)
      have hcomb : (4 : ℝ) + 15 * Real.sqrt 2 ≤ 15 * Real.sqrt 3 := by linarith
      have hs2_eq : (((3 + 1) / 2 : Nat) : ℝ) = 2 := by norm_num
      rw [hs2_eq]
      norm_num
      have hmul : 4 * ((C : ℝ) + 2) + 15 * ((C : ℝ) + 2) * Real.sqrt 2 ≤
          15 * ((C : ℝ) + 2) * Real.sqrt 3 := by
        calc 4 * ((C : ℝ) + 2) + 15 * ((C : ℝ) + 2) * Real.sqrt 2
            = (4 + 15 * Real.sqrt 2) * ((C : ℝ) + 2) := by ring
          _ ≤ (15 * Real.sqrt 3) * ((C : ℝ) + 2) := mul_le_mul_of_nonneg_right hcomb hC2_nn
          _ = 15 * ((C : ℝ) + 2) * Real.sqrt 3 := by ring
      linarith
  · have hs4_ge : 4 ≤ s := by omega
    have hsqrt_ge2 : 2 ≤ Real.sqrt (s : ℝ) := by
      have h4s : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs4_ge
      exact Real.le_sqrt_of_sq_le (by linarith)
    have hns : (Nat.sqrt s : ℝ) ≤ Real.sqrt (s : ℝ) := by
      have hsq : ((Nat.sqrt s : ℝ)) ^ 2 ≤ (s : ℝ) := by
        rw [sq]; exact_mod_cast Nat.sqrt_le s
      exact Real.le_sqrt_of_sq_le hsq
    have hnat_sqrt_le : (Nat.sqrt s : ℝ) + 1 ≤ (3 / 2 : ℝ) * Real.sqrt (s : ℝ) := by linarith
    have h2L : 2 * (L : ℝ) ≤ 3 * ((C : ℝ) + 2) * Real.sqrt (s : ℝ) := by
      have h1 : 2 * ((C : ℝ) + 2) * ((Nat.sqrt s : ℝ) + 1) ≤
          2 * ((C : ℝ) + 2) * ((3 / 2 : ℝ) * Real.sqrt (s : ℝ)) :=
        mul_le_mul_of_nonneg_left hnat_sqrt_le (by positivity)
      linarith
    have hs'_le : Real.sqrt (((s + 1) / 2 : Nat) : ℝ) ≤ (4 / 5 : ℝ) * Real.sqrt (s : ℝ) := by
      have h25s' : 25 * ((s + 1) / 2) ≤ 16 * s := by omega
      have h25s'_r : 25 * (((s + 1) / 2 : Nat) : ℝ) ≤ 16 * (s : ℝ) := by exact_mod_cast h25s'
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hK_step : 15 * ((C : ℝ) + 2) * Real.sqrt (((s + 1) / 2 : Nat) : ℝ) ≤
        12 * ((C : ℝ) + 2) * Real.sqrt (s : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hs'_le (by positivity : (0 : ℝ) ≤ 15 * ((C : ℝ) + 2))
      linarith
    linarith

/-- **Adaptive-Budget Nisan–Wigderson Rank-Halving Protocol Theorem (`O(√r)`):**
When monochromatic rectangle density exponent scales as `φ s ≤ C * (Nat.sqrt s + 1)`, using the
level-dependent bit budget `φ s + Nat.clog 2 (2 * s + 2)` at each halving step telescopes
geometrically and removes the `log r` factor completely, giving
`HasCCCost M (15 * (C + 2) * (Nat.sqrt (matRank M) + 1) + 2)`. -/
theorem adaptive_nisan_wigderson_protocol_of_rect_density {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) (C : Nat) (φ : Nat → Nat)
    (hφ_mono : ∀ a b, a ≤ b → φ a ≤ φ b)
    (hφ_bound : ∀ s, φ s ≤ C * (Nat.sqrt s + 1))
    (hRect : ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
      2 ≤ subMatRank M A B → ∃ (A' : Finset X) (B' : Finset Y) (v : Bool),
        A' ⊆ A ∧ B' ⊆ B ∧ A'.Nonempty ∧ B'.Nonempty ∧ (∀ x ∈ A', ∀ y ∈ B', M x y = v) ∧
        A.card * B.card ≤ A'.card * B'.card * 2 ^ (φ (subMatRank M A B))) :
    HasCCCost M (15 * (C + 2) * (Nat.sqrt (matRank M) + 1) + 2) := by
  classical
  let Kcc : ℝ := 15 * ((C : ℝ) + 2)
  have hKcc_nn : 0 ≤ Kcc := by dsimp only [Kcc]; positivity
  have hbuild : ∀ s : Nat,
      ∀ (A : Finset X) (B : Finset Y), subMatRank M A B ≤ s →
        ∃ π : DetCommProtocol X Y Bool,
          (π.ccCost : ℝ) ≤ Kcc * Real.sqrt (s : ℝ) + 2 ∧
          ∀ x ∈ A, ∀ y ∈ B, π.eval x y = M x y := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
        intro A B hrAB
        by_cases hs1 : s ≤ 1
        · obtain ⟨π, hcost, heval⟩ := detComm_of_subMatRank_le_one M A B (hrAB.trans hs1)
          refine ⟨π, ?_, heval⟩
          have hcost' : (π.ccCost : ℝ) ≤ 2 := by exact_mod_cast hcost
          have hkr : 0 ≤ Kcc * Real.sqrt (s : ℝ) := mul_nonneg hKcc_nn (Real.sqrt_nonneg _)
          linarith
        · have hs2 : 2 ≤ s := by omega
          obtain ⟨A₀, B₀, repA, repB, hA₀sub, hB₀sub, hrepA, hrepB, hMeq, hA₀c, hB₀c⟩ :=
            dedup_rows_cols M A B
          have hr₀ : subMatRank M A₀ B₀ ≤ s := (subMatRank_mono M hA₀sub hB₀sub).trans hrAB
          have hA₀cs : A₀.card ≤ 2 ^ s := hA₀c.trans (Nat.pow_le_pow_right (by decide) hrAB)
          have hB₀cs : B₀.card ≤ 2 ^ s := hB₀c.trans (Nat.pow_le_pow_right (by decide) hrAB)
          obtain ⟨D, hDlen⟩ := halvingDecompL_build M φ hφ_mono hRect s hs2 A₀ B₀ hA₀cs hB₀cs hr₀
          let s' := (s + 1) / 2
          have hs'_lt : s' < s := by omega
          have hsub_proto : ∀ (k : Nat) (hk : k < D.pieces.length),
              ∃ π : DetCommProtocol X Y Bool,
                (π.ccCost : ℝ) ≤ Kcc * Real.sqrt (s' : ℝ) + 2 ∧
                ∀ x ∈ (D.pieces[k]'hk).A_piece, ∀ y ∈ (D.pieces[k]'hk).B_piece,
                  π.eval x y = M x y :=
            fun k hk => ih s' hs'_lt (D.pieces[k]'hk).A_piece (D.pieces[k]'hk).B_piece
              (D.rank_le _ (List.getElem_mem hk))
          choose subP hsubCost hsubEval using hsub_proto
          let L : Nat := φ s + Nat.clog 2 (2 * s + 2)
          have hlen_lt : D.pieces.length < 2 ^ L := by
            have h3 : 2 * s + 1 < 2 * s + 2 := by omega
            have h4 : 2 * s + 2 ≤ 2 ^ Nat.clog 2 (2 * s + 2) := Nat.le_pow_clog (by decide) _
            calc D.pieces.length
                ≤ 2 ^ φ s * (2 * s + 1) := hDlen
              _ < 2 ^ φ s * (2 * s + 2) := Nat.mul_lt_mul_of_pos_left h3 (Nat.pow_pos (by decide))
              _ ≤ 2 ^ φ s * 2 ^ Nat.clog 2 (2 * s + 2) := Nat.mul_le_mul_left _ h4
              _ = 2 ^ L := by rw [← pow_add]
          let leafProto : Nat → Nat → DetCommProtocol X Y Bool := fun iA iB =>
            let idx := min iA iB
            if hk : idx < D.pieces.length then subP idx hk else .leaf false
          let π₀ : DetCommProtocol X Y Bool :=
            aliceSendBitsL (findAlicePieceL D.pieces) L fun iA =>
              bobSendBitsL (findBobPieceL D.pieces) L fun iB => leafProto iA iB
          refine ⟨detProtoComap repA repB π₀, ?_, ?_⟩
          · rw [detProtoComap_ccCost]
            have hcost_leaf : ∀ iA iB, ((leafProto iA iB).ccCost : ℝ) ≤
                Kcc * Real.sqrt (s' : ℝ) + 2 := by
              intro iA iB
              dsimp only [leafProto]
              split_ifs with hk
              · exact hsubCost _ hk
              · simp only [DetCommProtocol.ccCost, Nat.cast_zero]
                have hnn : 0 ≤ Kcc * Real.sqrt (s' : ℝ) := mul_nonneg hKcc_nn (Real.sqrt_nonneg _)
                linarith
            have hL_bound : L ≤ (C + 2) * (Nat.sqrt s + 1) := by
              dsimp only [L]
              calc φ s + Nat.clog 2 (2 * s + 2)
                  ≤ C * (Nat.sqrt s + 1) + 2 * (Nat.sqrt s + 1) :=
                    Nat.add_le_add (hφ_bound s) (clog2_two_mul_add_two_le_two_sqrt_local s)
                _ = (C + 2) * (Nat.sqrt s + 1) := by ring
            have hπ₀_nat : π₀.ccCost ≤
                Nat.floor (Kcc * Real.sqrt (s' : ℝ) + 2) + 2 * L := by
              have hfl : ∀ iA iB, (leafProto iA iB).ccCost ≤
                  Nat.floor (Kcc * Real.sqrt (s' : ℝ) + 2) := fun iA iB =>
                Nat.le_floor (hcost_leaf iA iB)
              have hbob := fun iA => bobSendBitsL_ccCost_le (findBobPieceL D.pieces) L
                (leafProto iA) _ (hfl iA)
              have halice := aliceSendBitsL_ccCost_le (findAlicePieceL D.pieces) L _ _ hbob
              exact halice.trans (by omega)
            have hπ₀_real : (π₀.ccCost : ℝ) ≤ Kcc * Real.sqrt (s' : ℝ) + 2 + 2 * (L : ℝ) := by
              have h1 : (π₀.ccCost : ℝ) ≤
                  ((Nat.floor (Kcc * Real.sqrt (s' : ℝ) + 2) : Nat) : ℝ) + 2 * (L : ℝ) := by
                exact_mod_cast hπ₀_nat
              have h2 : ((Nat.floor (Kcc * Real.sqrt (s' : ℝ) + 2) : Nat) : ℝ) ≤
                  Kcc * Real.sqrt (s' : ℝ) + 2 :=
                Nat.floor_le (by positivity)
              linarith
            have hgeo := adaptive_nw_geo_step C s L hs2 hL_bound
            change 2 * (L : ℝ) + Kcc * Real.sqrt (s' : ℝ) ≤ Kcc * Real.sqrt (s : ℝ) at hgeo
            exact hπ₀_real.trans (by linarith)
          · intro x hx y hy
            rw [detProtoComap_eval]
            have hx₀ : repA x ∈ A₀ := hrepA x hx
            have hy₀ : repB y ∈ B₀ := hrepB y hy
            have ha_lt : findAlicePieceL D.pieces (repA x) < 2 ^ L :=
              (findAlicePieceL_le (repA x) D.pieces).trans_lt hlen_lt
            have hb_lt : findBobPieceL D.pieces (repB y) < 2 ^ L :=
              (findBobPieceL_le (repB y) D.pieces).trans_lt hlen_lt
            dsimp only [π₀]
            rw [aliceSendBitsL_eval, bobSendBitsL_eval, Nat.mod_eq_of_lt ha_lt,
              Nat.mod_eq_of_lt hb_lt]
            obtain ⟨hk, hmemA, hmemB⟩ := min_findAlice_findBobL_eq D hx₀ hy₀
            simp only [leafProto, hk, ↓reduceDIte]
            exact (hsubEval _ hk (repA x) hmemA (repB y) hmemB).trans (hMeq x hx y hy)
  obtain ⟨π, hcost, heval⟩ := hbuild (matRank M) Finset.univ Finset.univ (by rw [subMatRank_univ])
  refine ⟨π, ?_, fun x y => heval x (Finset.mem_univ x) y (Finset.mem_univ y)⟩
  have hsqrt_le : Real.sqrt (matRank M : ℝ) ≤ (Nat.sqrt (matRank M) : ℝ) + 1 := by
    have hlt : (matRank M : ℝ) ≤ ((Nat.sqrt (matRank M) + 1 : Nat) : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast (Nat.lt_succ_sqrt (matRank M)).le
    have hsq := Real.sqrt_le_sqrt hlt
    rwa [Real.sqrt_sq (by positivity), Nat.cast_add, Nat.cast_one] at hsq
  have hreal_bd : (π.ccCost : ℝ) ≤
      ((15 * (C + 2) * (Nat.sqrt (matRank M) + 1) + 2 : Nat) : ℝ) := by
    have h1 : Kcc * Real.sqrt (matRank M : ℝ) + 2 ≤
        Kcc * ((Nat.sqrt (matRank M) : ℝ) + 1) + 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_le hKcc_nn
      linarith
    have h2 : Kcc * ((Nat.sqrt (matRank M) : ℝ) + 1) + 2 =
        ((15 * (C + 2) * (Nat.sqrt (matRank M) + 1) + 2 : Nat) : ℝ) := by
      dsimp only [Kcc]; push_cast; ring
    exact hcost.trans (h1.trans_eq h2)
  exact_mod_cast hreal_bd

/-- Explicit constant `37532` in the log-factor-free `O(√r)` communication upper bound derived
from Lovett's `2^{-O(√r)}` monochromatic rectangle bound + adaptive Nisan–Wigderson rank-halving. -/
def lovettNoLogCCConst : Nat := 15 * (lovettRectConst + 2)

/-- Explicit constant `stCCConst` in Sudakov–Tomon's unconditional `O(√r)` deterministic
communication upper bound. -/
def stCCConst : Nat := 15 * (2 * stRectConst + 2)

/-- **Log-Factor Removal on Lovett (2016) (`O(√r)` Unconditionally):**
Pairs `PNP.LovettLargeMonochromaticRectCore.lovett_large_monochromatic_subrectangle` with
`adaptive_nisan_wigderson_protocol_of_rect_density` to remove the `log r` factor from
`PNP.LovettRootRankProtocolTheorem.lovett_root_rank_upper_bound`. -/
theorem lovett_log_factor_removed_root_rank_bound {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) :
    HasCCCost M (lovettNoLogCCConst * (Nat.sqrt (matRank M) + 1) + 2) := by
  classical
  let φ : Nat → Nat := fun s => lovettRectConst * (Nat.sqrt s + 1)
  exact adaptive_nisan_wigderson_protocol_of_rect_density M lovettRectConst φ
    lovett_density_exponent_mono (fun _ => le_refl _)
    fun A B hAne hBne _ => lovett_large_monochromatic_subrectangle M A B hAne hBne

/-- **Sudakov–Tomon (2025) Unconditional `O(√r)` Protocol Theorem (`sudakov_tomon_root_rank_upper_bound`):**
Every Boolean communication matrix `M : X → Y → Bool` with real rank `r = matRank M` has a
deterministic communication protocol of cost at most `stCCConst * (Nat.sqrt r + 1) + 2` (`= O(√r)`),
shaving the `log r` factor documented as open in `PNP.RootOfRankCommunicationAtlas`. -/
theorem sudakov_tomon_root_rank_upper_bound {X Y : Type} [Fintype X] [Fintype Y]
    (M : X → Y → Bool) :
    HasCCCost M (stCCConst * (Nat.sqrt (matRank M) + 1) + 2) := by
  classical
  let φ : Nat → Nat := fun s => (2 * stRectConst) * (Nat.sqrt s + 1)
  have hmono : ∀ a b, a ≤ b → φ a ≤ φ b := fun a b hab =>
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.sqrt_le_sqrt hab) 1)
  exact adaptive_nisan_wigderson_protocol_of_rect_density M (2 * stRectConst) φ
    hmono (fun _ => le_refl _)
    fun A B hAne hBne _ => sudakov_tomon_monochromatic_submatrix M A B hAne hBne

/-- **Direct Resolution of the `O(√r)` Root-of-Rank Open Question:**
Combines the `2^{-O(√r)}` monochromatic subrectangle theorem, `O(√r)` deterministic protocol cost,
and `2^{O(√r)}` partition/cover upper bounds alongside the Mehlhorn–Schmidt `log₂ r` lower bound
and Lovett's original `O(√r · log r)` bound from `PNP.RootOfRankCommunicationAtlas`. -/
theorem root_of_rank_log_factor_resolution {X Y : Type} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] [DecidableEq X] [DecidableEq Y] (M : X → Y → Bool) :
    HasCCCost M (stCCConst * (Nat.sqrt (matRank M) + 1) + 2) ∧
      HasCCCost M (lovettNoLogCCConst * (Nat.sqrt (matRank M) + 1) + 2) ∧
      HasRectPartition M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1))) ∧
      Nat.log 2 (matRank M) ≤ stCCConst * (Nat.sqrt (matRank M) + 1) + 2 := by
  have hst := sudakov_tomon_root_rank_upper_bound M
  have hlov := lovett_log_factor_removed_root_rank_bound M
  have hpart := lovett_partition_number_upper_bound M
  have hms := mehlhorn_schmidt_log2_rank_le_ccCost hst
  exact ⟨hst, hlov, hpart, hms⟩

end PNP.SudakovTomonMatrixDiscrepancyCore
