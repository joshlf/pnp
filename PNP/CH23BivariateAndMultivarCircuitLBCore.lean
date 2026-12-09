/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import PNP.Nisan91NonCommABPCore
import PNP.HWYNCStructureAndTensorDecompCore
import PNP.CH23NonCommWeightedChainRuleCore

/-!
# Bivariate and Multivariate Homogeneous Non-Commutative Circuit Lower Bounds (Chatterjee–Hrubeš)

This module develops the interval-projection measure, degree-2 derivative/Nisan rank bounds,
constructive de Bruijn sequences via directed Eulerian tours, and explicit bivariate and
multivariate homogeneous non-commutative circuit lower bounds over **every** field `F`:

1. **Interval Projection `intervalProj`, `μ_ℓ`, Lemma 6, & Remark 7:**
   - Linear interval projections `intervalProj a b f`, span `polyIntervalSpan ℓ d f`, and
     subspace dimension `muPoly ℓ d f` / `muFamily ℓ d f`.
   - **Lemma 6** (`lemma6_homog_mu_le`): `muFamily ℓ d f ≤ (ℓ - 1) * C.nonScalarSize` for
     every `ℓ ≥ 2`.
   - **Remark 7** (`remark7_muPoly_upper_bound`): `muPoly ℓ d f ≤ min (d - ℓ + 1) (n ^ ℓ)`.

2. **Degree-2 Non-Scalar Size Bounds & Non-Triviality (`[CH23-E2]`, `[CH23-E3]`):**
   - `homog_deg2_nonScalarSize_ge_firstDeriv_finrank` and `homog_deg2_nonScalarSize_ge_nisanMat_rank`
     for homogeneous degree-2 polynomials over every field `F`.
   - `homog_nonZero_deg_ge2_nonScalarSize_pos`: any homogeneous circuit computing a nonzero
     homogeneous polynomial of degree `d ≥ 2` has `1 ≤ C.nonScalarSize`.

3. **Directed Eulerian Tours & Constructive De Bruijn Sequences:**
   - Self-contained Hierholzer directed Eulerian circuit theorem (`eulerianTour_exists`) on
     balanced strongly connected transition graphs `V × Fin n → V`.
   - Constructive de Bruijn sequences `deBruijnSeq n k hn hk` (`length = n ^ k`) with an exact
     bijection `Fin (n ^ k) ≃ (Fin k → Fin n)` of cyclic length-`k` windows.

4. **Monomial & Explicit Multivariate Lower and Upper Bounds:**
   - **Proposition 8** (`prop8_monomial_sq_lb`): `∏_{i, j} (x_i x_j)` requires `s_× ≥ n ^ 2`.
   - **Proposition 9 & Theorem 1** (`prop9_biv_deBruijn_lb`, `thm1_bivariate_homog_lb`, `[CH23-E2]`):
     explicit degree-`d` bivariate de Bruijn monomial requiring
     `(Nat.clog 2 d - 1) * s_× ≥ d - Nat.clog 2 d + 1` (`(d : ℝ) ≤ 2 * Real.logb 2 d * s_×`).
   - **Remark 10** (`remark10_monomial_ub`): complementary `O(d log n / log d)` and `O(d / log d)`
     homogeneous upper bounds for every monomial.
   - **Theorem 2** (`thm2_multivar_homog_lb`, `[CH23-E3]`): explicit `n`-variate degree-`d`
     polynomial requiring `n - 1 ≤ s_×` (`d = 2`), `n * (d - 2) ≤ 2 * s_×` (`3 ≤ d ≤ n`), and
     `n * d ≤ 8 * Nat.clog n d * s_×` (`d > n`).
-/

set_option autoImplicit false

namespace PNP.CH23BivariateAndMultivarCircuitLBCore

open scoped BigOperators
open Matrix
open PNP.Nisan91NonCommABPCore
open PNP.HWYNCStructureAndTensorDecompCore
open PNP.CH23NonCommWeightedChainRuleCore

/-! ## Section 1: Interval Projection `intervalProj`, Subspace Dimension `μ_ℓ`, Lemma 6, & Remark 7 -/

/-- Sum of all monomial coefficients of `f : NCPoly F n` (used for the empty-interval
specialization `f^∅`). -/
noncomputable def sumCoeffs {F : Type*} [Semiring F] {n : Nat} (f : NCPoly F n) : F :=
  f.coeff.sum fun _ c => c

/-- `sumCoeffs` of `0` is `0`. -/
@[simp] theorem sumCoeffs_zero {F : Type*} [Semiring F] {n : Nat} :
    sumCoeffs (0 : NCPoly F n) = 0 := by
  simp [sumCoeffs]

/-- `sumCoeffs` of a single monomial `ncMonomial w c` is `c`. -/
@[simp] theorem sumCoeffs_ncMonomial {F : Type*} [Semiring F] {n : Nat}
    (w : List (Fin n)) (c : F) : sumCoeffs (ncMonomial w c) = c := by
  simp [sumCoeffs, ncMonomial]

/-- Linear interval projection `f^[a, b)`: restricts every word `w` in `f` to its contiguous
subword `(w.drop a).take (b - a)` (positions `[a, b)`). -/
noncomputable def intervalProj {F : Type*} [Semiring F] {n : Nat}
    (a b : Nat) (f : NCPoly F n) : NCPoly F n :=
  f.coeff.sum fun m c => ncMonomial (((FreeMonoid.toList m).drop a).take (b - a)) c

/-- `intervalProj` of `0` is `0`. -/
@[simp] theorem intervalProj_zero {F : Type*} [Semiring F] {n : Nat} (a b : Nat) :
    intervalProj a b (0 : NCPoly F n) = 0 := by
  simp [intervalProj]

/-- `intervalProj` of a single monomial `ncMonomial w c`. -/
@[simp] theorem intervalProj_ncMonomial {F : Type*} [Semiring F] {n : Nat}
    (a b : Nat) (w : List (Fin n)) (c : F) :
    intervalProj a b (ncMonomial w c) = ncMonomial ((w.drop a).take (b - a)) c := by
  unfold intervalProj
  by_cases hc : c = 0
  · subst hc
    have h0 : ncMonomial (F := F) (n := n) w 0 = 0 := ncCoeff_ext fun u => by simp
    have h0' : ncMonomial (F := F) (n := n) ((w.drop a).take (b - a)) 0 = 0 :=
      ncCoeff_ext fun u => by simp
    rw [h0, h0']
    simp
  · unfold ncMonomial
    simp [Finsupp.sum_single_index]

/-- `intervalProj` distributes over addition. -/
@[simp] theorem intervalProj_add {F : Type*} [Semiring F] {n : Nat}
    (a b : Nat) (f g : NCPoly F n) :
    intervalProj a b (f + g) = intervalProj a b f + intervalProj a b g := by
  unfold intervalProj
  rw [MonoidAlgebra.coeff_add, Finsupp.sum_add_index']
  · intro m
    apply ncCoeff_ext; intro u; simp
  · intro m c₁ c₂
    apply ncCoeff_ext; intro u
    simp [ncCoeff_add]
    split_ifs <;> simp

/-- `intervalProj` commutes with scalar multiplication over a commutative semiring. -/
@[simp] theorem intervalProj_smul {F : Type*} [CommSemiring F] {n : Nat}
    (a b : Nat) (c : F) (f : NCPoly F n) :
    intervalProj a b (c • f) = c • intervalProj a b f := by
  classical
  unfold intervalProj
  have hsub : (c • f.coeff).support ⊆ f.coeff.support := Finsupp.support_smul
  have h1 :
      (c • f).coeff.sum (fun m r => ncMonomial (((FreeMonoid.toList m).drop a).take (b - a)) r) =
      ∑ m ∈ f.coeff.support,
        ncMonomial (((FreeMonoid.toList m).drop a).take (b - a)) (c * f.coeff m) := by
    change ∑ m ∈ (c • f.coeff).support,
        ncMonomial (((FreeMonoid.toList m).drop a).take (b - a)) ((c • f.coeff) m) = _
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m _ => rfl
    · intro m _ hmnot
      have hz : (c • f.coeff) m = 0 := Finsupp.notMem_support_iff.mp hmnot
      rw [hz]
      apply ncCoeff_ext; intro u; simp
  rw [h1]
  have h2 : ∀ m : FreeMonoid (Fin n),
      ncMonomial (((FreeMonoid.toList m).drop a).take (b - a)) (c * f.coeff m) =
      c • ncMonomial (((FreeMonoid.toList m).drop a).take (b - a)) (f.coeff m) := by
    intro m; apply ncCoeff_ext; intro u; simp
  simp_rw [h2, ← Finset.smul_sum]
  rfl

/-- Interval projection distributes over finite sums. -/
theorem intervalProj_finset_sum {F : Type*} [Semiring F] {n : Nat} {ι : Type*}
    (a b : Nat) (s : Finset ι) (g : ι → NCPoly F n) :
    intervalProj a b (∑ i ∈ s, g i) = ∑ i ∈ s, intervalProj a b (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, intervalProj_add, ih]

/-- Left-interval decomposition (`b ≤ d₁`): `(f₁ * f₂)^[a, b) = sumCoeffs f₂ • f₁^[a, b)`
when `f₁` is homogeneous of degree `d₁`. -/
theorem intervalProj_mul_left {F : Type*} [CommSemiring F] {n d₁ : Nat}
    {f₁ f₂ : NCPoly F n} (hf₁ : IsHomogNCPoly d₁ f₁) {a b : Nat} (hb : b ≤ d₁) :
    intervalProj a b (f₁ * f₂) = sumCoeffs f₂ • intervalProj a b f₁ := by
  classical
  have h1 : f₁ = ∑ m₁ ∈ f₁.coeff.support, ncMonomial (FreeMonoid.toList m₁) (f₁.coeff m₁) :=
    ncPoly_eq_sum_support f₁
  have h2 : f₂ = ∑ m₂ ∈ f₂.coeff.support, ncMonomial (FreeMonoid.toList m₂) (f₂.coeff m₂) :=
    ncPoly_eq_sum_support f₂
  rw [h1, h2, Finset.sum_mul]
  simp_rw [Finset.mul_sum, intervalProj_finset_sum]
  have hL : ∀ m₁ ∈ f₁.coeff.support,
      ∑ m₂ ∈ f₂.coeff.support,
        intervalProj a b (ncMonomial (FreeMonoid.toList m₁) (f₁.coeff m₁) *
          ncMonomial (FreeMonoid.toList m₂) (f₂.coeff m₂)) =
      sumCoeffs f₂ • intervalProj a b (ncMonomial (FreeMonoid.toList m₁) (f₁.coeff m₁)) := by
    intro m₁ hm₁
    have hm1_len : (FreeMonoid.toList m₁).length = d₁ :=
      hf₁ (FreeMonoid.toList m₁) (Finsupp.mem_support_iff.mp hm₁)
    have hterm : ∀ m₂ ∈ f₂.coeff.support,
        intervalProj a b (ncMonomial (FreeMonoid.toList m₁) (f₁.coeff m₁) *
          ncMonomial (FreeMonoid.toList m₂) (f₂.coeff m₂)) =
        f₂.coeff m₂ • intervalProj a b (ncMonomial (FreeMonoid.toList m₁) (f₁.coeff m₁)) := by
      intro m₂ _
      rw [ncMonomial_mul_ncMonomial, intervalProj_ncMonomial, intervalProj_ncMonomial]
      have hdrop : (((FreeMonoid.toList m₁ ++ FreeMonoid.toList m₂).drop a).take (b - a)) =
          ((FreeMonoid.toList m₁).drop a).take (b - a) := by
        by_cases hab : a ≤ b
        · rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
          rw [List.length_drop]; omega
        · have hba : b - a = 0 := by omega
          simp [hba]
      rw [hdrop]
      apply ncCoeff_ext; intro u; simp [mul_comm]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    rfl
  rw [Finset.sum_congr rfl hL, ← Finset.smul_sum, ← intervalProj_finset_sum, ← h1]
  rw [← h2]

/-- Right-interval decomposition (`d₁ ≤ a`): `(f₁ * f₂)^[a, b) = sumCoeffs f₁ • f₂^[a - d₁, b - d₁)`
when `f₁` is homogeneous of degree `d₁`. -/
theorem intervalProj_mul_right {F : Type*} [CommSemiring F] {n d₁ : Nat}
    {f₁ f₂ : NCPoly F n} (hf₁ : IsHomogNCPoly d₁ f₁) {a b : Nat} (ha : d₁ ≤ a) :
    intervalProj a b (f₁ * f₂) = sumCoeffs f₁ • intervalProj (a - d₁) (b - d₁) f₂ := by
  classical
  have h1 : f₁ = ∑ m₁ ∈ f₁.coeff.support, ncMonomial (FreeMonoid.toList m₁) (f₁.coeff m₁) :=
    ncPoly_eq_sum_support f₁
  have h2 : f₂ = ∑ m₂ ∈ f₂.coeff.support, ncMonomial (FreeMonoid.toList m₂) (f₂.coeff m₂) :=
    ncPoly_eq_sum_support f₂
  rw [h1, h2, Finset.sum_mul]
  simp_rw [Finset.mul_sum, intervalProj_finset_sum]
  have hL : ∀ m₁ ∈ f₁.coeff.support,
      ∑ m₂ ∈ f₂.coeff.support,
        intervalProj a b (ncMonomial (FreeMonoid.toList m₁) (f₁.coeff m₁) *
          ncMonomial (FreeMonoid.toList m₂) (f₂.coeff m₂)) =
      f₁.coeff m₁ • intervalProj (a - d₁) (b - d₁) f₂ := by
    intro m₁ hm₁
    have hm1_len : (FreeMonoid.toList m₁).length = d₁ :=
      hf₁ (FreeMonoid.toList m₁) (Finsupp.mem_support_iff.mp hm₁)
    have hterm : ∀ m₂ ∈ f₂.coeff.support,
        intervalProj a b (ncMonomial (FreeMonoid.toList m₁) (f₁.coeff m₁) *
          ncMonomial (FreeMonoid.toList m₂) (f₂.coeff m₂)) =
        f₁.coeff m₁ • intervalProj (a - d₁) (b - d₁)
          (ncMonomial (FreeMonoid.toList m₂) (f₂.coeff m₂)) := by
      intro m₂ _
      rw [ncMonomial_mul_ncMonomial, intervalProj_ncMonomial, intervalProj_ncMonomial]
      have hdrop : (((FreeMonoid.toList m₁ ++ FreeMonoid.toList m₂).drop a).take (b - a)) =
          ((FreeMonoid.toList m₂).drop (a - d₁)).take ((b - d₁) - (a - d₁)) := by
        rw [List.drop_append]
        have hnil : (FreeMonoid.toList m₁).drop a = [] := List.drop_of_length_le (by omega)
        rw [hnil, List.nil_append, hm1_len, show b - d₁ - (a - d₁) = b - a by omega]
      rw [hdrop]
      apply ncCoeff_ext; intro u; simp
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← intervalProj_finset_sum, ← h2]
  rw [Finset.sum_congr rfl hL, ← Finset.sum_smul]
  rw [← h1, ← intervalProj_finset_sum, ← h2]
  rfl

/-- Left multiplication by `ncConst c` equals scalar multiplication `c • f`. -/
theorem ncConst_mul_eq_smul {F : Type*} [CommSemiring F] {n : Nat} (c : F) (f : NCPoly F n) :
    ncConst c * f = c • f := by
  apply ncCoeff_ext; intro u; rw [ncCoeff_mul]
  rw [Finset.sum_eq_single ⟨0, Nat.zero_lt_succ _⟩]
  · simp
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have hne : u.take j.val ≠ [] := fun hu => by
      have hlen : min j.val u.length = 0 := by simpa using congrArg List.length hu
      have hlt := j.isLt
      omega
    simp [ncCoeff_ncConst, hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Right multiplication by `ncConst c` equals scalar multiplication `c • f`. -/
theorem mul_ncConst_eq_smul {F : Type*} [CommSemiring F] {n : Nat} (f : NCPoly F n) (c : F) :
    f * ncConst c = c • f := by
  apply ncCoeff_ext; intro u; rw [ncCoeff_mul]
  rw [Finset.sum_eq_single ⟨u.length, Nat.lt_succ_self _⟩]
  · simp [mul_comm]
  · intro j _ hj
    have hdrop : u.drop j.val ≠ [] := fun hd => by
      have hlen : u.length - j.val = 0 := by simpa [List.length_drop] using congrArg List.length hd
      have hlt := j.isLt
      exact hj (Fin.ext (show j.val = u.length by omega))
    simp [ncCoeff_ncConst, hdrop]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Finite set `F_ℓ(f)` of length-`ℓ` interval projections of a homogeneous degree-`d` polynomial
`f` (`∅` when `d < ℓ`). -/
noncomputable def polyIntervalSet {F : Type*} [Semiring F] {n : Nat}
    (ℓ d : Nat) (f : NCPoly F n) : Finset (NCPoly F n) := by
  classical
  exact if ℓ ≤ d then (Finset.range (d - ℓ + 1)).image (fun a => intervalProj a (a + ℓ) f)
    else ∅

/-- Subspace spanned by `polyIntervalSet ℓ d f` inside `NCPoly F n`. -/
noncomputable def polyIntervalSpan {F : Type*} [Field F] {n : Nat}
    (ℓ d : Nat) (f : NCPoly F n) : Submodule F (NCPoly F n) :=
  Submodule.span F (polyIntervalSet ℓ d f : Set (NCPoly F n))

/-- Hardness measure `μ_ℓ(f)` for a single degree-`d` homogeneous polynomial `f`. -/
noncomputable def muPoly {F : Type*} [Field F] {n : Nat}
    (ℓ d : Nat) (f : NCPoly F n) : Nat :=
  Module.finrank F (polyIntervalSpan ℓ d f)

/-- Hardness measure `μ_ℓ(f₀, …, f_{m-1})` for a finite family of homogeneous polynomials. -/
noncomputable def muFamily {F : Type*} [Field F] {n : Nat} {ι : Type*} [Fintype ι]
    (ℓ : Nat) (d : ι → Nat) (f : ι → NCPoly F n) : Nat :=
  Module.finrank F ↥(⨆ i : ι, polyIntervalSpan ℓ (d i) (f i))

/-- `polyIntervalSpan ℓ d 0 = ⊥`. -/
theorem polyIntervalSpan_zero {F : Type*} [Field F] {n : Nat} (ℓ d : Nat) :
    polyIntervalSpan ℓ d (0 : NCPoly F n) = ⊥ := by
  unfold polyIntervalSpan
  rw [Submodule.span_eq_bot]
  intro x hx
  unfold polyIntervalSet at hx
  split_ifs at hx with hle
  · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨a, _, rfl⟩
    simp
  · simp at hx

/-- `polyIntervalSpan ℓ d f = ⊥` whenever `d < ℓ`. -/
theorem polyIntervalSpan_eq_bot_of_lt {F : Type*} [Field F] {n : Nat}
    {ℓ d : Nat} (h : d < ℓ) (f : NCPoly F n) :
    polyIntervalSpan ℓ d f = ⊥ := by
  have hnot : ¬ (ℓ ≤ d) := by omega
  simp [polyIntervalSpan, polyIntervalSet, hnot]

/-- Additivity of interval spans when `f₁, f₂, f₁ + f₂` all have degree `d`. -/
theorem polyIntervalSpan_add_le {F : Type*} [Field F] {n : Nat}
    (ℓ d : Nat) (f₁ f₂ : NCPoly F n) :
    polyIntervalSpan ℓ d (f₁ + f₂) ≤ polyIntervalSpan ℓ d f₁ ⊔ polyIntervalSpan ℓ d f₂ := by
  unfold polyIntervalSpan
  rw [Submodule.span_le]
  intro x hx
  unfold polyIntervalSet at hx
  split_ifs at hx with hle
  · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨a, ha, rfl⟩
    rw [intervalProj_add]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.subset_span (by
        simp [polyIntervalSet, hle]; exact ⟨a, by omega, rfl⟩)))
      (Submodule.mem_sup_right (Submodule.subset_span (by
        simp [polyIntervalSet, hle]; exact ⟨a, by omega, rfl⟩)))
  · simp at hx

/-- Scaling preserves `polyIntervalSpan ℓ d`. -/
theorem polyIntervalSpan_smul_le {F : Type*} [Field F] {n : Nat}
    (ℓ d : Nat) (c : F) (f : NCPoly F n) :
    polyIntervalSpan ℓ d (c • f) ≤ polyIntervalSpan ℓ d f := by
  unfold polyIntervalSpan
  rw [Submodule.span_le]
  intro x hx
  unfold polyIntervalSet at hx
  split_ifs at hx with hle
  · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨a, ha, rfl⟩
    rw [intervalProj_smul]
    exact Submodule.smul_mem _ c (Submodule.subset_span (by
      simp [polyIntervalSet, hle]; exact ⟨a, by omega, rfl⟩))
  · simp at hx

/-- Every finite `polyIntervalSpan ℓ d f` is finite-dimensional over `F`. -/
instance polyIntervalSpan_finite {F : Type*} [Field F] {n : Nat}
    (ℓ d : Nat) (f : NCPoly F n) : Module.Finite F (polyIntervalSpan ℓ d f) :=
  Module.Finite.span_of_finite F (Finset.finite_toSet _)

/-- Helper: `finrank (V ⊔ span T) ≤ finrank V + T.card` for finite-dimensional `V`. -/
private theorem finrank_sup_span_le {F : Type*} [Field F] {M : Type*} [AddCommGroup M]
    [Module F M] (V : Submodule F M) [Module.Finite F V] (T : Finset M) :
    Module.finrank F ↥(V ⊔ Submodule.span F (T : Set M)) ≤ Module.finrank F V + T.card := by
  have : Module.Finite F ↥(Submodule.span F (T : Set M)) :=
    Module.Finite.span_of_finite F T.finite_toSet
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span F (T : Set M))
  have hcard : Module.finrank F ↥(Submodule.span F (T : Set M)) ≤ T.card := by
    simpa using finrank_span_le_card (R := F) (T : Set M)
  omega

/-- **Lemma 6 (`lemma6_homog_mu_le`, Chatterjee–Hrubeš *CCC '23*):**
Over every field `F` and for every `ℓ ≥ 2`, if a semantically homogeneous DAG `C` computes a finite
family `f : ι → NCPoly F n` of homogeneous polynomials of degrees `d : ι → Nat`, then
`muFamily ℓ d f ≤ (ℓ - 1) * C.nonScalarSize`. -/
theorem lemma6_homog_mu_le {F : Type*} [Field F] {n : Nat} {ι : Type*} [Fintype ι]
    (ℓ : Nat) (hℓ : 2 ≤ ℓ) (C : NCArithDAG F n) (hWF : C.WellFormed = true)
    (hHom : C.IsHomogCircuit) (d : ι → Nat) (f : ι → NCPoly F n)
    (hf_hom : ∀ i : ι, IsHomogNCPoly (d i) (f i))
    (hcomp : C.ComputesFamily f) :
    muFamily ℓ d f ≤ (ℓ - 1) * C.nonScalarSize := by
  classical
  obtain ⟨S, wireMap, _, hns_le, hmap, _⟩ :=
    toSyntacticWHomogDAG C hWF (w := fun _ => 1) hHom
  let wireSpan (v : Nat) : Submodule F (NCPoly F n) :=
    if S.dag.evalWire v = 0 then ⊥
    else polyIntervalSpan ℓ (S.wt.getD v 0) (S.dag.evalWire v)
  have hwireFin : ∀ v : Nat, Module.Finite F (wireSpan v) := by
    intro v
    by_cases hv0 : S.dag.evalWire v = 0
    · have hw : wireSpan v = ⊥ := by dsimp only [wireSpan]; simp [hv0]
      rw [hw]; exact inferInstance
    · have hw : wireSpan v = polyIntervalSpan ℓ (S.wt.getD v 0) (S.dag.evalWire v) := by
        dsimp only [wireSpan]; simp [hv0]
      rw [hw]; exact polyIntervalSpan_finite _ _ _
  let prefSpan (k : Nat) : Submodule F (NCPoly F n) :=
    ⨆ v : Fin k, wireSpan v.val
  have hpref_succ : ∀ k : Nat, prefSpan (k + 1) = prefSpan k ⊔ wireSpan k := by
    intro k
    apply le_antisymm
    · refine iSup_le fun v => ?_
      refine Fin.lastCases le_sup_right (fun j => ?_) v
      exact le_trans (le_iSup (fun u : Fin k => wireSpan u.val) j) le_sup_left
    · refine sup_le (iSup_le fun j => ?_) ?_
      · exact le_iSup (fun u : Fin (k + 1) => wireSpan u.val) j.castSucc
      · exact le_iSup (fun u : Fin (k + 1) => wireSpan u.val) (Fin.last k)
  have hprefFin : ∀ k : Nat, Module.Finite F (prefSpan k) := by
    intro k
    induction k with
    | zero =>
        have hbot : prefSpan 0 = ⊥ := by
          unfold prefSpan; rw [eq_bot_iff, iSup_le_iff]; intro v; exact Fin.elim0 v
        rw [hbot]; exact inferInstance
    | succ k _ =>
        rw [hpref_succ k]
        exact Submodule.finite_sup (prefSpan k) (wireSpan k)
  let prefNonScalar (k : Nat) : Nat :=
    ((List.range k).filter (fun v => decide (S.dag.isNonScalarAt v))).length
  have hpref_bound : ∀ k : Nat, k ≤ S.dag.gates.length →
      Module.finrank F (prefSpan k) ≤ (ℓ - 1) * prefNonScalar k := by
    intro k
    induction k with
    | zero =>
        intro _
        have hbot : prefSpan 0 = ⊥ := by
          unfold prefSpan; rw [eq_bot_iff, iSup_le_iff]; intro v; exact Fin.elim0 v
        rw [hbot]; simp
    | succ k ih =>
        intro hk
        have ihk := ih (Nat.le_of_succ_le hk)
        have hsup : prefSpan (k + 1) = prefSpan k ⊔ wireSpan k := hpref_succ k
        have hk_ns : prefNonScalar (k + 1) =
            prefNonScalar k + (if S.dag.isNonScalarAt k then 1 else 0) := by
          unfold prefNonScalar
          rw [List.range_succ, List.filter_append, List.length_append]
          split_ifs with h <;> simp [h]
        have hmem_pref : ∀ u : Nat, u < k → wireSpan u ≤ prefSpan k :=
          fun u hu => le_iSup (fun v : Fin k => wireSpan v.val) ⟨u, hu⟩
        have hgk? : S.dag.gates[k]? = some (S.dag.gates[k]'hk) := List.getElem?_eq_getElem hk
        have hok := S.wt_ok k hk
        by_cases hk0 : S.dag.evalWire k = 0
        · have hwbot : wireSpan k = ⊥ := by simp [wireSpan, hk0]
          rw [hsup, hwbot, sup_bot_eq, hk_ns]
          exact le_trans ihk (Nat.mul_le_mul_left _ (by omega))
        · have hwire_eq : wireSpan k = polyIntervalSpan ℓ (S.wt.getD k 0) (S.dag.evalWire k) := by
            simp [wireSpan, hk0]
          cases hcg : S.dag.gates[k]'hk with
          | const c =>
              rw [hcg] at hok hgk?
              have hwt0 : S.wt.getD k 0 = 0 := by
                rcases hok with rfl | hw0
                · exfalso; apply hk0; rw [S.dag.evalWire_const 0 hgk?, ncConst_zero]
                · exact hw0
              have hwbot : wireSpan k = ⊥ := by
                rw [hwire_eq, hwt0]
                exact polyIntervalSpan_eq_bot_of_lt (by omega) _
              rw [hsup, hwbot, sup_bot_eq, hk_ns]
              exact le_trans ihk (Nat.mul_le_mul_left _ (by omega))
          | var i =>
              rw [hcg] at hok hgk?
              have hwbot : wireSpan k = ⊥ := by
                rw [hwire_eq, hok]
                exact polyIntervalSpan_eq_bot_of_lt (by omega) _
              rw [hsup, hwbot, sup_bot_eq, hk_ns]
              exact le_trans ihk (Nat.mul_le_mul_left _ (by omega))
          | add a b =>
              rw [hcg] at hok hgk?; dsimp only at hok
              have hva := flatGatesValid_at S.dag.gates 0 k S.wf hk (.add a b) hgk?
              simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
              have hev : S.dag.evalWire k = S.dag.evalWire a + S.dag.evalWire b :=
                S.dag.evalWire_add S.wf hgk?
              have hle_sup : wireSpan k ≤ prefSpan k := by
                rw [hwire_eq, hev]
                have hla : polyIntervalSpan ℓ (S.wt.getD k 0) (S.dag.evalWire a) ≤ prefSpan k := by
                  by_cases ha0 : S.dag.evalWire a = 0
                  · rw [ha0, polyIntervalSpan_zero]; exact bot_le
                  · have h1 := hmem_pref a hva.1
                    rw [← hok.1]
                    simpa [wireSpan, ha0] using h1
                have hlb : polyIntervalSpan ℓ (S.wt.getD k 0) (S.dag.evalWire b) ≤ prefSpan k := by
                  by_cases hb0 : S.dag.evalWire b = 0
                  · rw [hb0, polyIntervalSpan_zero]; exact bot_le
                  · have h1 := hmem_pref b hva.2
                    rw [← hok.2]
                    simpa [wireSpan, hb0] using h1
                exact (polyIntervalSpan_add_le ℓ (S.wt.getD k 0) _ _).trans (sup_le hla hlb)
              rw [hsup, sup_of_le_left hle_sup, hk_ns]
              exact le_trans ihk (Nat.mul_le_mul_left _ (by omega))
          | mul a b =>
              rw [hcg] at hok hgk?; dsimp only at hok
              have hva := flatGatesValid_at S.dag.gates 0 k S.wf hk (.mul a b) hgk?
              simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
              have hev : S.dag.evalWire k = S.dag.evalWire a * S.dag.evalWire b :=
                S.dag.evalWire_mul S.wf hgk?
              have ha0 : S.dag.evalWire a ≠ 0 := fun hz => hk0 (by rw [hev, hz, zero_mul])
              have hb0 : S.dag.evalWire b ≠ 0 := fun hz => hk0 (by rw [hev, hz, mul_zero])
              have ha_hom : IsHomogNCPoly (S.wt.getD a 0) (S.dag.evalWire a) := by
                rw [← isWHomogDeg_ones_iff]
                exact S.evalWire_isWHomogDeg a (Nat.lt_trans hva.1 hk)
              by_cases hca : NCArithDAG.IsConstNCPoly (S.dag.evalWire a)
              · rcases hca with ⟨ca, hca_eq⟩
                have hwa0 : S.wt.getD a 0 = 0 :=
                  isWHomogDeg_unique ha0 (by rwa [isWHomogDeg_ones_iff])
                    (hca_eq ▸ isWHomogDeg_ncConst _ ca)
                have hle_sup : wireSpan k ≤ prefSpan k := by
                  rw [hwire_eq, ← hok, hwa0, Nat.zero_add, hev, hca_eq, ncConst_mul_eq_smul]
                  refine (polyIntervalSpan_smul_le ℓ (S.wt.getD b 0) ca _).trans ?_
                  simpa [wireSpan, hb0] using hmem_pref b hva.2
                rw [hsup, sup_of_le_left hle_sup, hk_ns]
                exact le_trans ihk (Nat.mul_le_mul_left _ (by omega))
              · by_cases hcb : NCArithDAG.IsConstNCPoly (S.dag.evalWire b)
                · rcases hcb with ⟨cb, hcb_eq⟩
                  have hwb0 : S.wt.getD b 0 = 0 :=
                    isWHomogDeg_unique hb0
                      (by rw [isWHomogDeg_ones_iff]; rw [← isWHomogDeg_ones_iff]
                          exact S.evalWire_isWHomogDeg b (Nat.lt_trans hva.2 hk))
                      (hcb_eq ▸ isWHomogDeg_ncConst _ cb)
                  have hle_sup : wireSpan k ≤ prefSpan k := by
                    rw [hwire_eq, ← hok, hwb0, Nat.add_zero, hev, hcb_eq, mul_ncConst_eq_smul]
                    refine (polyIntervalSpan_smul_le ℓ (S.wt.getD a 0) cb _).trans ?_
                    simpa [wireSpan, ha0] using hmem_pref a hva.1
                  rw [hsup, sup_of_le_left hle_sup, hk_ns]
                  exact le_trans ihk (Nat.mul_le_mul_left _ (by omega))
                · have hns_k : S.dag.isNonScalarAt k := ⟨a, b, hgk?, hca, hcb⟩
                  simp only [hk_ns, hns_k, ↓reduceIte]
                  let d₁ := S.wt.getD a 0
                  let d₂ := S.wt.getD b 0
                  let dk := S.wt.getD k 0
                  have hdk : dk = d₁ + d₂ := hok.symm
                  let crossIdx := Finset.Ico (d₁ + 1 - ℓ) d₁
                  have hcross_card : crossIdx.card ≤ ℓ - 1 := by
                    dsimp only [crossIdx]; rw [Nat.card_Ico]; omega
                  let T : Finset (NCPoly F n) :=
                    crossIdx.image (fun j => intervalProj j (j + ℓ) (S.dag.evalWire k))
                  have hT_card : T.card ≤ ℓ - 1 := le_trans Finset.card_image_le hcross_card
                  have hsub_sup : wireSpan k ≤ prefSpan k ⊔ Submodule.span F (T : Set (NCPoly F n)) := by
                    rw [hwire_eq]
                    unfold polyIntervalSpan
                    rw [Submodule.span_le]
                    intro x hx
                    unfold polyIntervalSet at hx
                    split_ifs at hx with hle
                    · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx
                      rcases hx with ⟨j, hj, rfl⟩
                      by_cases hjL : j + ℓ ≤ d₁
                      · apply Submodule.mem_sup_left
                        rw [hev, intervalProj_mul_left ha_hom hjL]
                        refine Submodule.smul_mem _ _ (hmem_pref a hva.1 ?_)
                        have hℓd1 : ℓ ≤ S.wt.getD a 0 := by dsimp [d₁] at hjL; omega
                        simp only [wireSpan, ha0, ↓reduceIte]
                        apply Submodule.subset_span
                        simp only [polyIntervalSet, hℓd1, ↓reduceIte, Finset.mem_coe,
                          Finset.mem_image, Finset.mem_range]
                        exact ⟨j, by dsimp [d₁] at hjL; omega, rfl⟩
                      · by_cases hjR : d₁ ≤ j
                        · apply Submodule.mem_sup_left
                          rw [hev, intervalProj_mul_right ha_hom hjR,
                            show j + ℓ - S.wt.getD a 0 = (j - S.wt.getD a 0) + ℓ by
                              dsimp [d₁] at hjR; omega]
                          refine Submodule.smul_mem _ _ (hmem_pref b hva.2 ?_)
                          have hℓd2 : ℓ ≤ S.wt.getD b 0 := by
                            dsimp [dk, d₁, d₂] at hdk hle hjR; omega
                          simp only [wireSpan, hb0, ↓reduceIte]
                          apply Submodule.subset_span
                          simp only [polyIntervalSet, hℓd2, ↓reduceIte, Finset.mem_coe,
                            Finset.mem_image, Finset.mem_range]
                          exact ⟨j - d₁, by dsimp [dk, d₁, d₂] at hdk hj hjR; omega, rfl⟩
                        · apply Submodule.mem_sup_right
                          apply Submodule.subset_span
                          simp only [T, Finset.mem_coe, Finset.mem_image, crossIdx, Finset.mem_Ico]
                          exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
                    · simp at hx
                  have hcomb : prefSpan k ⊔ wireSpan k ≤
                      prefSpan k ⊔ Submodule.span F (T : Set (NCPoly F n)) :=
                    sup_le le_sup_left hsub_sup
                  have hfinP : Module.Finite F (prefSpan k) := hprefFin k
                  have hrank1 : Module.finrank F ↥(prefSpan (k + 1)) ≤
                      Module.finrank F ↥(prefSpan k ⊔ Submodule.span F (T : Set (NCPoly F n))) := by
                    rw [hsup]; exact Submodule.finrank_mono hcomb
                  have hrank2 := finrank_sup_span_le (prefSpan k) T
                  calc
                    Module.finrank F ↥(prefSpan (k + 1))
                      ≤ Module.finrank F ↥(prefSpan k) + T.card := le_trans hrank1 hrank2
                    _ ≤ (ℓ - 1) * prefNonScalar k + (ℓ - 1) := Nat.add_le_add ihk hT_card
                    _ = (ℓ - 1) * (prefNonScalar k + 1) := by ring
  have hfam_le : (⨆ i : ι, polyIntervalSpan ℓ (d i) (f i)) ≤ prefSpan S.dag.gates.length := by
    rw [iSup_le_iff]
    intro i
    by_cases hfi0 : f i = 0
    · rw [hfi0, polyIntervalSpan_zero]; exact bot_le
    · obtain ⟨v, hv, hfv⟩ := hcomp i
      obtain ⟨wlt, wev, _⟩ := hmap v hv
      have hweq : S.dag.evalWire (wireMap v) = f i := wev.trans hfv
      have hdeg_eq : S.wt.getD (wireMap v) 0 = d i := by
        have hs := S.evalWire_isWHomogDeg (wireMap v) wlt
        rw [hweq] at hs
        exact isWHomogDeg_unique hfi0 hs ((isWHomogDeg_ones_iff (d i) (f i)).mpr (hf_hom i))
      have hmem := le_iSup (fun u : Fin S.dag.gates.length => wireSpan u.val) ⟨wireMap v, wlt⟩
      have hws : wireSpan (wireMap v) = polyIntervalSpan ℓ (d i) (f i) := by
        dsimp only [wireSpan]
        simp only [hweq, hfi0, ↓reduceIte]
        rw [hdeg_eq]
      exact hws ▸ hmem
  have hfinAll : Module.Finite F ↥(prefSpan S.dag.gates.length) := hprefFin S.dag.gates.length
  have hmu_le : muFamily ℓ d f ≤ Module.finrank F ↥(prefSpan S.dag.gates.length) :=
    Submodule.finrank_mono hfam_le
  have hfull := hpref_bound S.dag.gates.length (le_refl _)
  have hns_eq : prefNonScalar S.dag.gates.length = S.dag.nonScalarSize := rfl
  rw [hns_eq] at hfull
  exact le_trans hmu_le (le_trans hfull (Nat.mul_le_mul_left (ℓ - 1) hns_le))

/-- Single-polynomial specialization of Lemma 6: `muPoly ℓ d f ≤ (ℓ - 1) * C.nonScalarSize`. -/
theorem lemma6_homog_muPoly_le {F : Type*} [Field F] {n : Nat}
    (ℓ : Nat) (hℓ : 2 ≤ ℓ) (C : NCArithDAG F n) (hWF : C.WellFormed = true)
    (hHom : C.IsHomogCircuit) {d : Nat} {f : NCPoly F n} (hf : IsHomogNCPoly d f)
    (hcomp : C.Computes f) :
    muPoly ℓ d f ≤ (ℓ - 1) * C.nonScalarSize := by
  have h6 := lemma6_homog_mu_le ℓ hℓ C hWF hHom (ι := Unit) (fun _ => d) (fun _ => f)
    (fun _ => hf) (fun _ => hcomp)
  have hsub : polyIntervalSpan ℓ d f ≤ ⨆ _ : Unit, polyIntervalSpan ℓ d f :=
    le_iSup (fun _ : Unit => polyIntervalSpan ℓ d f) ()
  have hfin : Module.Finite F ↥(⨆ _ : Unit, polyIntervalSpan ℓ d f) := by
    have : (⨆ _ : Unit, polyIntervalSpan ℓ d f) = polyIntervalSpan ℓ d f := by simp
    rw [this]; exact polyIntervalSpan_finite _ _ _
  exact le_trans (Submodule.finrank_mono hsub) h6

/-- Direct bridge of Lemma 6 to live `HWY.HomogNCCircuit` circuits. -/
theorem lemma6_homogNCCircuit_mu_le {F : Type*} [Field F] {n d : Nat}
    (ℓ : Nat) (hℓ : 2 ≤ ℓ) (C : HomogNCCircuit F n d) :
    muPoly ℓ d C.toNCCircuit.evalOut ≤
      (ℓ - 1) * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit :=
  lemma6_homog_muPoly_le ℓ hℓ (NCArithDAG.ofNCCircuit C.toNCCircuit)
    (NCArithDAG.ofNCCircuit_wellFormed C.toNCCircuit) (ofNCCircuit_homog_isHomogCircuit C)
    (by simpa [NCCircuit.evalOut, C.deg_out] using C.evalGate_isHomog C.toNCCircuit.out)
    (NCArithDAG.ofNCCircuit_computes_evalOut C.toNCCircuit)

/-- Interval projection of a homogeneous degree-`d` polynomial onto `[a, b)` is homogeneous of
degree `b - a` whenever `a ≤ b ≤ d`. -/
theorem intervalProj_isHomog {F : Type*} [Semiring F] {n d a b : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) (hab : a ≤ b) (hbd : b ≤ d) :
    IsHomogNCPoly (b - a) (intervalProj a b f) := by
  classical
  intro u hu
  rw [ncPoly_eq_sum_support f, intervalProj_finset_sum, ncCoeff_sum] at hu
  by_contra hlen
  apply hu
  apply Finset.sum_eq_zero
  intro m hm
  rw [intervalProj_ncMonomial, ncCoeff_ncMonomial]
  have hm_len : (FreeMonoid.toList m).length = d := hf _ (Finsupp.mem_support_iff.mp hm)
  have htake_len : (((FreeMonoid.toList m).drop a).take (b - a)).length = b - a := by
    rw [List.length_take, List.length_drop, hm_len]; omega
  have hne : ((FreeMonoid.toList m).drop a).take (b - a) ≠ u := fun h => hlen (by rw [← h, htake_len])
  simp [hne]

/-- **Remark 7 (`remark7_muPoly_upper_bound`, Chatterjee–Hrubeš *CCC '23*):**
For any homogeneous degree-`d` polynomial `f` in `n` variables, `muPoly ℓ d f` never exceeds
`d - ℓ + 1` (for `ℓ ≤ d`, and `0` otherwise) nor `n ^ ℓ`. -/
theorem remark7_muPoly_upper_bound {F : Type*} [Field F] {n d ℓ : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) :
    muPoly ℓ d f ≤ (if ℓ ≤ d then d - ℓ + 1 else 0) ∧ muPoly ℓ d f ≤ n ^ ℓ := by
  classical
  refine ⟨?_, ?_⟩
  · unfold muPoly polyIntervalSpan
    have hcard : (polyIntervalSet ℓ d f).card ≤ if ℓ ≤ d then d - ℓ + 1 else 0 := by
      unfold polyIntervalSet
      split_ifs with hle
      · exact le_trans Finset.card_image_le (by simp)
      · simp
    have hspan : Module.finrank F ↥(Submodule.span F (polyIntervalSet ℓ d f : Set (NCPoly F n))) ≤
        (polyIntervalSet ℓ d f).card := by
      simpa using finrank_span_le_card (R := F) (polyIntervalSet ℓ d f : Set (NCPoly F n))
    exact le_trans hspan hcard
  · by_cases hle : ℓ ≤ d
    · have hsub_hom : ∀ g ∈ polyIntervalSpan ℓ d f, IsHomogNCPoly ℓ g := by
        intro g hg
        unfold polyIntervalSpan at hg
        refine Submodule.span_induction ?_ (isHomogNCPoly_zero ℓ)
          (fun _ _ _ _ ha hb => isHomogNCPoly_add ha hb) (fun c x _ hx => ?_) hg
        · intro x hx
          unfold polyIntervalSet at hx
          simp only [hle, ↓reduceIte, Finset.mem_coe, Finset.mem_image, Finset.mem_range] at hx
          rcases hx with ⟨a, ha, rfl⟩
          simpa [Nat.add_sub_cancel_left] using
            intervalProj_isHomog hf (by omega : a ≤ a + ℓ) (by omega : a + ℓ ≤ d)
        · rw [← isWHomogDeg_ones_iff]
          exact isWHomogDeg_smul c ((isWHomogDeg_ones_iff ℓ x).mpr hx)
      let evalMap : polyIntervalSpan ℓ d f →ₗ[F] ((Fin ℓ → Fin n) → F) :=
        { toFun := fun g w => ncCoeff (List.ofFn w) g.val
          map_add' := fun g₁ g₂ => by ext w; simp [ncCoeff_add]
          map_smul' := fun c g => by ext w; simp }
      have hinj : Function.Injective evalMap := by
        rw [injective_iff_map_eq_zero]
        intro g hg
        apply Subtype.ext
        apply eq_of_isHomog_of_ncCoeff_ofFn (hsub_hom g.val g.property) (isHomogNCPoly_zero ℓ)
        intro w
        have h0 := congrFun hg w
        simpa [evalMap] using h0
      calc
        muPoly ℓ d f = Module.finrank F (polyIntervalSpan ℓ d f) := rfl
        _ ≤ Module.finrank F ((Fin ℓ → Fin n) → F) :=
          LinearMap.finrank_le_finrank_of_injective hinj
        _ = Fintype.card (Fin ℓ → Fin n) := by simp
        _ = n ^ ℓ := by simp
    · rw [muPoly, polyIntervalSpan_eq_bot_of_lt (by omega : d < ℓ), finrank_bot]
      exact Nat.zero_le _

/-! ## Section 2: Degree-2 Non-Scalar Size Bounds & Non-Triviality (`[CH23-E2]`, `[CH23-E3]`) -/

/-- **Shared Degree-2 Derivative-Span Lower Bound (`homog_deg2_nonScalarSize_ge_firstDeriv_finrank`):**
Over **every** field `F`, for any homogeneous degree-`2` polynomial `f` computed by a homogeneous
DAG `C`, `Module.finrank F ↥(Submodule.span F (Set.range fun k : Fin n => firstDeriv k f)) ≤ C.nonScalarSize`. -/
theorem homog_deg2_nonScalarSize_ge_firstDeriv_finrank {F : Type*} [Field F] {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) (hHom : C.IsHomogCircuit)
    {f : NCPoly F n} (hf : IsHomogNCPoly 2 f) (hcomp : C.Computes f) :
    Module.finrank F ↥(Submodule.span F (Set.range fun k : Fin n => firstDeriv k f)) ≤
      C.nonScalarSize := by
  classical
  obtain ⟨S, wireMap, _, hns_le, hmap, _⟩ := toSyntacticWHomogDAG C hWF (w := fun _ => 1) hHom
  let wireDerivSpan (v : Nat) : Submodule F (NCPoly F n) :=
    if S.dag.evalWire v = 0 then ⊥
    else if S.wt.getD v 0 = 2 then
      Submodule.span F (Set.range fun k : Fin n => firstDeriv k (S.dag.evalWire v))
    else ⊥
  have hwireFin : ∀ v : Nat, Module.Finite F (wireDerivSpan v) := by
    intro v
    by_cases hv0 : S.dag.evalWire v = 0
    · have hw : wireDerivSpan v = ⊥ := by dsimp only [wireDerivSpan]; simp only [hv0, ↓reduceIte]
      rw [hw]; exact inferInstance
    · by_cases hw2 : S.wt.getD v 0 = 2
      · have hw : wireDerivSpan v =
            Submodule.span F (Set.range fun k : Fin n => firstDeriv k (S.dag.evalWire v)) := by
          dsimp only [wireDerivSpan]; simp only [hv0, ↓reduceIte, hw2]
        rw [hw]; exact Module.Finite.span_of_finite F (Set.finite_range _)
      · have hw : wireDerivSpan v = ⊥ := by
          dsimp only [wireDerivSpan]; simp only [hv0, ↓reduceIte, hw2]
        rw [hw]; exact inferInstance
  let prefSpan (k : Nat) : Submodule F (NCPoly F n) := ⨆ v : Fin k, wireDerivSpan v.val
  have hpref_succ : ∀ k : Nat, prefSpan (k + 1) = prefSpan k ⊔ wireDerivSpan k := by
    intro k
    apply le_antisymm
    · refine iSup_le fun v => Fin.lastCases le_sup_right
        (fun j => le_trans (le_iSup (fun u : Fin k => wireDerivSpan u.val) j) le_sup_left) v
    · exact sup_le (iSup_le fun j => le_iSup (fun u : Fin (k + 1) => wireDerivSpan u.val) j.castSucc)
        (le_iSup (fun u : Fin (k + 1) => wireDerivSpan u.val) (Fin.last k))
  have hprefFin : ∀ k : Nat, Module.Finite F (prefSpan k) := by
    intro k
    induction k with
    | zero =>
        have hbot : prefSpan 0 = ⊥ := by
          unfold prefSpan; rw [eq_bot_iff, iSup_le_iff]; intro v; exact Fin.elim0 v
        rw [hbot]; exact inferInstance
    | succ k _ => rw [hpref_succ k]; exact Submodule.finite_sup _ _
  let prefNonScalar (k : Nat) : Nat :=
    ((List.range k).filter (fun v => decide (S.dag.isNonScalarAt v))).length
  have hpref_bound : ∀ k : Nat, k ≤ S.dag.gates.length →
      Module.finrank F (prefSpan k) ≤ prefNonScalar k := by
    intro k
    induction k with
    | zero =>
        intro _
        have hbot : prefSpan 0 = ⊥ := by
          unfold prefSpan; rw [eq_bot_iff, iSup_le_iff]; intro v; exact Fin.elim0 v
        rw [hbot]; simp
    | succ k ih =>
        intro hk
        have ihk := ih (Nat.le_of_succ_le hk)
        have hsup := hpref_succ k
        have hk_ns : prefNonScalar (k + 1) =
            prefNonScalar k + (if S.dag.isNonScalarAt k then 1 else 0) := by
          unfold prefNonScalar; rw [List.range_succ, List.filter_append, List.length_append]
          split_ifs with h <;> simp [h]
        have hmem_pref : ∀ u : Nat, u < k → wireDerivSpan u ≤ prefSpan k :=
          fun u hu => le_iSup (fun v : Fin k => wireDerivSpan v.val) ⟨u, hu⟩
        have hgk? : S.dag.gates[k]? = some (S.dag.gates[k]'hk) := List.getElem?_eq_getElem hk
        have hok := S.wt_ok k hk
        by_cases hk0 : S.dag.evalWire k = 0
        · have hw : wireDerivSpan k = ⊥ := by dsimp only [wireDerivSpan]; simp [hk0]
          rw [hsup, hw, sup_bot_eq, hk_ns]; omega
        · by_cases hw2 : S.wt.getD k 0 = 2
          · have hwk_eq : wireDerivSpan k =
                Submodule.span F (Set.range fun j : Fin n => firstDeriv j (S.dag.evalWire k)) := by
              dsimp only [wireDerivSpan]; simp only [hk0, ↓reduceIte, hw2]
            cases hcg : S.dag.gates[k]'hk with
            | const c =>
                rw [hcg] at hok hgk?
                exfalso; rcases hok with rfl | hwt0
                · apply hk0; rw [S.dag.evalWire_const 0 hgk?, ncConst_zero]
                · omega
            | var i => rw [hcg] at hok; omega
            | add a b =>
                rw [hcg] at hok hgk?; dsimp only at hok
                have hva := flatGatesValid_at S.dag.gates 0 k S.wf hk (.add a b) hgk?
                simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
                have hle : wireDerivSpan k ≤ prefSpan k := by
                  rw [hwk_eq, Submodule.span_le]
                  rintro _ ⟨j, rfl⟩
                  dsimp only
                  rw [S.dag.evalWire_add S.wf hgk?, firstDeriv_add]
                  refine Submodule.add_mem _ ?_ ?_
                  · by_cases ha0 : S.dag.evalWire a = 0
                    · rw [ha0, firstDeriv_zero]; exact Submodule.zero_mem _
                    · refine hmem_pref a hva.1 ?_
                      dsimp only [wireDerivSpan]; simp only [ha0, ↓reduceIte, hok.1, hw2]
                      exact Submodule.subset_span ⟨j, rfl⟩
                  · by_cases hb0 : S.dag.evalWire b = 0
                    · rw [hb0, firstDeriv_zero]; exact Submodule.zero_mem _
                    · refine hmem_pref b hva.2 ?_
                      dsimp only [wireDerivSpan]; simp only [hb0, ↓reduceIte, hok.2, hw2]
                      exact Submodule.subset_span ⟨j, rfl⟩
                rw [hsup, sup_of_le_left hle, hk_ns]; omega
            | mul a b =>
                rw [hcg] at hok hgk?; dsimp only at hok
                have hva := flatGatesValid_at S.dag.gates 0 k S.wf hk (.mul a b) hgk?
                simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
                have hev : S.dag.evalWire k = S.dag.evalWire a * S.dag.evalWire b :=
                  S.dag.evalWire_mul S.wf hgk?
                have ha0 : S.dag.evalWire a ≠ 0 := fun hz => hk0 (by rw [hev, hz, zero_mul])
                have hb0 : S.dag.evalWire b ≠ 0 := fun hz => hk0 (by rw [hev, hz, mul_zero])
                by_cases hca : NCArithDAG.IsConstNCPoly (S.dag.evalWire a)
                · rcases hca with ⟨ca, hca_eq⟩
                  have hwa0 : S.wt.getD a 0 = 0 := isWHomogDeg_unique ha0
                    (S.evalWire_isWHomogDeg a (Nat.lt_trans hva.1 hk)) (hca_eq ▸ isWHomogDeg_ncConst _ ca)
                  have hwb2 : S.wt.getD b 0 = 2 := by omega
                  have hle : wireDerivSpan k ≤ prefSpan k := by
                    rw [hwk_eq, Submodule.span_le]
                    rintro _ ⟨j, rfl⟩
                    dsimp only
                    rw [hev, hca_eq, firstDeriv_mul, firstDeriv_ncConst, zero_mul, zero_add]
                    simp only [ncCoeff_ncConst, ↓reduceIte]
                    refine Submodule.smul_mem _ _ (hmem_pref b hva.2 ?_)
                    dsimp only [wireDerivSpan]; simp only [hb0, ↓reduceIte, hwb2]
                    exact Submodule.subset_span ⟨j, rfl⟩
                  rw [hsup, sup_of_le_left hle, hk_ns]; omega
                · by_cases hcb : NCArithDAG.IsConstNCPoly (S.dag.evalWire b)
                  · rcases hcb with ⟨cb, hcb_eq⟩
                    have hwb0 : S.wt.getD b 0 = 0 := isWHomogDeg_unique hb0
                      (S.evalWire_isWHomogDeg b (Nat.lt_trans hva.2 hk)) (hcb_eq ▸ isWHomogDeg_ncConst _ cb)
                    have hwa2 : S.wt.getD a 0 = 2 := by omega
                    have hle : wireDerivSpan k ≤ prefSpan k := by
                      rw [hwk_eq, Submodule.span_le]
                      rintro _ ⟨j, rfl⟩
                      dsimp only
                      rw [hev, hcb_eq, firstDeriv_mul, firstDeriv_ncConst, smul_zero, add_zero,
                        mul_ncConst_eq_smul]
                      refine Submodule.smul_mem _ _ (hmem_pref a hva.1 ?_)
                      dsimp only [wireDerivSpan]; simp only [ha0, ↓reduceIte, hwa2]
                      exact Submodule.subset_span ⟨j, rfl⟩
                    rw [hsup, sup_of_le_left hle, hk_ns]; omega
                  · have hns_k : S.dag.isNonScalarAt k := ⟨a, b, hgk?, hca, hcb⟩
                    have ha_deg : 0 < S.wt.getD a 0 :=
                      (ncCoeff_nil_eq_zero_of_isWHomogDeg_pos (fun _ => Nat.zero_lt_one)
                        (S.evalWire_isWHomogDeg a (Nat.lt_trans hva.1 hk)) hca).1
                    have hb_deg : 0 < S.wt.getD b 0 :=
                      (ncCoeff_nil_eq_zero_of_isWHomogDeg_pos (fun _ => Nat.zero_lt_one)
                        (S.evalWire_isWHomogDeg b (Nat.lt_trans hva.2 hk)) hcb).1
                    have ha1 : S.wt.getD a 0 = 1 := by omega
                    have hanil : ncCoeff [] (S.dag.evalWire a) = 0 :=
                      (ncCoeff_nil_eq_zero_of_isWHomogDeg_pos (fun _ => Nat.zero_lt_one)
                        (S.evalWire_isWHomogDeg a (Nat.lt_trans hva.1 hk)) hca).2
                    have hle : wireDerivSpan k ≤
                        prefSpan k ⊔ Submodule.span F ({S.dag.evalWire b} : Set (NCPoly F n)) := by
                      rw [hwk_eq, Submodule.span_le]
                      rintro _ ⟨j, rfl⟩
                      apply Submodule.mem_sup_right
                      dsimp only
                      rw [hev, firstDeriv_mul, hanil, zero_smul, add_zero]
                      have hda_c : firstDeriv j (S.dag.evalWire a) =
                          ncConst (ncCoeff [j] (S.dag.evalWire a)) := by
                        have h0 : IsWHomogDeg (fun _ => 1) 0 (firstDeriv j (S.dag.evalWire a)) := by
                          have h1 := firstDeriv_isWHomogDeg j
                            (S.evalWire_isWHomogDeg a (Nat.lt_trans hva.1 hk))
                          rwa [ha1] at h1
                        apply ncCoeff_ext; intro u
                        by_cases hu : u = []
                        · subst hu; simp [ncCoeff_ncConst]
                        · have hz : ncCoeff u (firstDeriv j (S.dag.evalWire a)) = 0 := by
                            by_contra hne
                            have := h0 u hne
                            cases u with
                            | nil => exact hu rfl
                            | cons x xs => simp [ncWordWeight_cons] at this
                          simp [hz, hu, ncCoeff_ncConst]
                      rw [hda_c, ncConst_mul_eq_smul]
                      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
                    have hcomb := sup_le le_sup_left hle
                    have hfinP := hprefFin k
                    have hfinS : Module.Finite F
                        ↥(Submodule.span F ({S.dag.evalWire b} : Set (NCPoly F n))) :=
                      Module.Finite.span_of_finite F (Set.finite_singleton _)
                    have hfinSup : Module.Finite F
                        ↥(prefSpan k ⊔ Submodule.span F ({S.dag.evalWire b} : Set (NCPoly F n))) :=
                      Submodule.finite_sup _ _
                    have hrank1 : Module.finrank F ↥(prefSpan (k + 1)) ≤ Module.finrank F
                        ↥(prefSpan k ⊔ Submodule.span F ({S.dag.evalWire b} : Set (NCPoly F n))) := by
                      rw [hsup]; exact Submodule.finrank_mono hcomb
                    have hrank2 := Submodule.finrank_sup_add_finrank_inf_eq
                      (prefSpan k) (Submodule.span F ({S.dag.evalWire b} : Set (NCPoly F n)))
                    have hcard : Module.finrank F
                        ↥(Submodule.span F ({S.dag.evalWire b} : Set (NCPoly F n))) ≤ 1 := by
                      simpa using finrank_span_le_card (R := F) ({S.dag.evalWire b} : Set (NCPoly F n))
                    simp only [hk_ns, hns_k, ↓reduceIte]
                    omega
          · have hw : wireDerivSpan k = ⊥ := by
              dsimp only [wireDerivSpan]; simp only [hk0, ↓reduceIte, hw2]
            rw [hsup, hw, sup_bot_eq, hk_ns]; omega
  obtain ⟨v, hv, hfv⟩ := hcomp
  obtain ⟨wlt, wev, _⟩ := hmap v hv
  have hweq : S.dag.evalWire (wireMap v) = f := wev.trans hfv
  have hle_all : Submodule.span F (Set.range fun k : Fin n => firstDeriv k f) ≤
      prefSpan S.dag.gates.length := by
    by_cases hf0 : f = 0
    · rw [hf0, Submodule.span_le]; rintro _ ⟨_, rfl⟩; dsimp only; rw [firstDeriv_zero]
      exact Submodule.zero_mem _
    · have hdeg : S.wt.getD (wireMap v) 0 = 2 := by
        have hs := S.evalWire_isWHomogDeg (wireMap v) wlt
        rw [hweq] at hs
        exact isWHomogDeg_unique hf0 hs (by rwa [isWHomogDeg_ones_iff])
      have hmem := le_iSup (fun u : Fin S.dag.gates.length => wireDerivSpan u.val) ⟨wireMap v, wlt⟩
      have hws : wireDerivSpan (wireMap v) =
          Submodule.span F (Set.range fun k : Fin n => firstDeriv k f) := by
        dsimp only [wireDerivSpan]
        simp only [hweq, hf0, ↓reduceIte, hdeg]
      exact hws ▸ hmem
  have hfinAll := hprefFin S.dag.gates.length
  have hfull := hpref_bound S.dag.gates.length (le_refl _)
  have hns_eq : prefNonScalar S.dag.gates.length = S.dag.nonScalarSize := rfl
  rw [hns_eq] at hfull
  exact le_trans (Submodule.finrank_mono hle_all) (le_trans hfull hns_le)

/-- **Nisan Degree-2 Rank Lower Bound (`homog_deg2_nonScalarSize_ge_nisanMat_rank`):**
Over **every** field `F`, `(nisanMat f 2 1).rank ≤ C.nonScalarSize` for any homogeneous degree-`2`
polynomial `f` computed by a homogeneous DAG `C`. -/
theorem homog_deg2_nonScalarSize_ge_nisanMat_rank {F : Type*} [Field F] {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) (hHom : C.IsHomogCircuit)
    {f : NCPoly F n} (hf : IsHomogNCPoly 2 f) (hcomp : C.Computes f) :
    (nisanMat f 2 1).rank ≤ C.nonScalarSize := by
  classical
  let V : Submodule F (NCPoly F n) :=
    Submodule.span F (Set.range fun k : Fin n => firstDeriv k f)
  let evalRow : V →ₗ[F] ((Fin 1 → Fin n) → F) :=
    { toFun := fun g j => ncCoeff [j 0] g.val
      map_add' := fun g₁ g₂ => by ext j; simp [ncCoeff_add]
      map_smul' := fun c g => by ext j; simp }
  have hle_rank : (nisanMat f 2 1).rank ≤ Module.finrank F V := by
    rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
    have hsub : Submodule.span F (Set.range fun r : Fin 1 → Fin n =>
        fun j : Fin 1 → Fin n => (nisanMat f 2 1)ᵀ j r) ≤ LinearMap.range evalRow := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      refine ⟨⟨firstDeriv (r 0) f, Submodule.subset_span ⟨r 0, rfl⟩⟩, ?_⟩
      ext j
      change ncCoeff [j 0] (firstDeriv (r 0) f) = (nisanMat f 2 1)ᵀ j r
      rw [ncCoeff_firstDeriv, Matrix.transpose_apply, nisanMat]
      have hof : ∀ u : Fin 1 → Fin n, List.ofFn u = [u 0] := fun u => by simp
      rw [hof r, hof j]
      rfl
    have hfinV : Module.Finite F V := Module.Finite.span_of_finite F (Set.finite_range _)
    exact le_trans (Submodule.finrank_mono hsub) (LinearMap.finrank_range_le evalRow)
  exact le_trans hle_rank (homog_deg2_nonScalarSize_ge_firstDeriv_finrank C hWF hHom hf hcomp)

/-- Direct bridge of the degree-2 Nisan rank lower bound to live `HWY.HomogNCCircuit`. -/
theorem homogNCCircuit_deg2_nonScalarSize_ge_nisanMat_rank {F : Type*} [Field F] {n : Nat}
    (C : HomogNCCircuit F n 2) :
    (nisanMat C.toNCCircuit.evalOut 2 1).rank ≤
      NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit :=
  homog_deg2_nonScalarSize_ge_nisanMat_rank (NCArithDAG.ofNCCircuit C.toNCCircuit)
    (NCArithDAG.ofNCCircuit_wellFormed C.toNCCircuit) (ofNCCircuit_homog_isHomogCircuit C)
    (by simpa [NCCircuit.evalOut, C.deg_out] using C.evalGate_isHomog C.toNCCircuit.out)
    (NCArithDAG.ofNCCircuit_computes_evalOut C.toNCCircuit)

/-- Any homogeneous DAG circuit computing a nonzero homogeneous polynomial of degree `d ≥ 2` over
any field `F` must contain at least `1` non-scalar multiplication gate (`[CH23-E2]`, `[CH23-E3]`). -/
theorem homog_nonZero_deg_ge2_nonScalarSize_pos {F : Type*} [Field F] {n d : Nat}
    (hd : 2 ≤ d) (C : NCArithDAG F n) (hWF : C.WellFormed = true) (hHom : C.IsHomogCircuit)
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) (hf0 : f ≠ 0) (hcomp : C.Computes f) :
    1 ≤ C.nonScalarSize := by
  by_contra hlt
  have hC0 : C.nonScalarSize = 0 := by omega
  obtain ⟨S, wireMap, _, hns_le, hmap, _⟩ := toSyntacticWHomogDAG C hWF (w := fun _ => 1) hHom
  have hS0 : S.dag.nonScalarSize = 0 := by omega
  have hnoNS : ∀ k : Nat, k < S.dag.gates.length → ¬ S.dag.isNonScalarAt k := by
    intro k hk hns
    have hpos : 0 < S.dag.nonScalarSize := by
      unfold NCArithDAG.nonScalarSize
      refine List.length_pos_of_mem (a := k) ?_
      rw [List.mem_filter]; exact ⟨List.mem_range.mpr hk, by simp [hns]⟩
    omega
  have hwt_le1 : ∀ k : Nat, k < S.dag.gates.length → S.dag.evalWire k ≠ 0 → S.wt.getD k 0 ≤ 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk hknz
        have hok := S.wt_ok k hk
        have hgk? : S.dag.gates[k]? = some (S.dag.gates[k]'hk) := List.getElem?_eq_getElem hk
        cases hcg : S.dag.gates[k]'hk with
        | const c =>
            rw [hcg] at hok hgk?
            rcases hok with rfl | hw0
            · exact absurd (by rw [S.dag.evalWire_const 0 hgk?, ncConst_zero]) hknz
            · omega
        | var i => rw [hcg] at hok; omega
        | add a b =>
            rw [hcg] at hok hgk?; dsimp only at hok
            have hva := flatGatesValid_at S.dag.gates 0 k S.wf hk (.add a b) hgk?
            simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
            have hev : S.dag.evalWire k = S.dag.evalWire a + S.dag.evalWire b :=
              S.dag.evalWire_add S.wf hgk?
            by_cases ha0 : S.dag.evalWire a = 0
            · have hb0 : S.dag.evalWire b ≠ 0 := fun hb => hknz (by rw [hev, ha0, hb, add_zero])
              have hle := ih b hva.2 (Nat.lt_trans hva.2 hk) hb0
              omega
            · have hle := ih a hva.1 (Nat.lt_trans hva.1 hk) ha0
              omega
        | mul a b =>
            rw [hcg] at hok hgk?; dsimp only at hok
            have hva := flatGatesValid_at S.dag.gates 0 k S.wf hk (.mul a b) hgk?
            simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
            have hev : S.dag.evalWire k = S.dag.evalWire a * S.dag.evalWire b :=
              S.dag.evalWire_mul S.wf hgk?
            have ha0 : S.dag.evalWire a ≠ 0 := fun hz => hknz (by rw [hev, hz, zero_mul])
            have hb0 : S.dag.evalWire b ≠ 0 := fun hz => hknz (by rw [hev, hz, mul_zero])
            have hnotNS := hnoNS k hk
            by_cases hca : NCArithDAG.IsConstNCPoly (S.dag.evalWire a)
            · rcases hca with ⟨ca, hca_eq⟩
              have hwa0 : S.wt.getD a 0 = 0 := isWHomogDeg_unique ha0
                (S.evalWire_isWHomogDeg a (Nat.lt_trans hva.1 hk)) (hca_eq ▸ isWHomogDeg_ncConst _ ca)
              have hwb := ih b hva.2 (Nat.lt_trans hva.2 hk) hb0
              omega
            · have hcb : NCArithDAG.IsConstNCPoly (S.dag.evalWire b) := by
                by_contra hncb; exact hnotNS ⟨a, b, hgk?, hca, hncb⟩
              rcases hcb with ⟨cb, hcb_eq⟩
              have hwb0 : S.wt.getD b 0 = 0 := isWHomogDeg_unique hb0
                (S.evalWire_isWHomogDeg b (Nat.lt_trans hva.2 hk)) (hcb_eq ▸ isWHomogDeg_ncConst _ cb)
              have hwa := ih a hva.1 (Nat.lt_trans hva.1 hk) ha0
              omega
  obtain ⟨v, hv, hfv⟩ := hcomp
  obtain ⟨wlt, wev, _⟩ := hmap v hv
  have hweq : S.dag.evalWire (wireMap v) = f := wev.trans hfv
  have hdeg : S.wt.getD (wireMap v) 0 = d := by
    have hs := S.evalWire_isWHomogDeg (wireMap v) wlt
    rw [hweq] at hs
    exact isWHomogDeg_unique hf0 hs ((isWHomogDeg_ones_iff d f).mpr hf)
  have hle1 := hwt_le1 (wireMap v) wlt (hweq ▸ hf0)
  omega

/-! ## Section 3: Hierholzer Directed Eulerian Circuits & Constructive De Bruijn Sequences -/

section HierholzerDeBruijn

/-- A directed walk/trail in a labeled transition graph with vertices `V` and edge alphabet `Fin n`,
starting at vertex `u` and ending at vertex `w`, where edge `(v, a)` goes from `v` to `nextV v a`. -/
def IsTrailFromTo {V : Type*} {n : Nat} (nextV : V → Fin n → V) :
    V → V → List (V × Fin n) → Prop
  | u, w, [] => u = w
  | u, w, e :: es => e.1 = u ∧ IsTrailFromTo nextV (nextV e.1 e.2) w es

/-- Concatenation of two contiguous trails forms a trail between the outer endpoints. -/
theorem isTrailFromTo_append {V : Type*} {n : Nat} {nextV : V → Fin n → V}
    {u v w : V} {es₁ es₂ : List (V × Fin n)}
    (h₁ : IsTrailFromTo nextV u v es₁) (h₂ : IsTrailFromTo nextV v w es₂) :
    IsTrailFromTo nextV u w (es₁ ++ es₂) := by
  induction es₁ generalizing u with
  | nil => simp only [IsTrailFromTo] at h₁; subst h₁; exact h₂
  | cons e es ih =>
      simp only [IsTrailFromTo, List.cons_append] at h₁ ⊢
      exact ⟨h₁.1, ih h₁.2⟩

/-- Splitting a trail at any intermediate vertex `v` lying on the trail (`u = v`, `w = v`, or `e.1 = v`
for some edge `e ∈ es`). -/
theorem isTrailFromTo_split {V : Type*} {n : Nat} {nextV : V → Fin n → V}
    {u w v : V} {es : List (V × Fin n)} (ht : IsTrailFromTo nextV u w es)
    (hv : u = v ∨ w = v ∨ ∃ e ∈ es, e.1 = v) :
    ∃ es₁ es₂, es = es₁ ++ es₂ ∧ IsTrailFromTo nextV u v es₁ ∧ IsTrailFromTo nextV v w es₂ := by
  induction es generalizing u with
  | nil =>
      simp only [IsTrailFromTo] at ht
      rcases hv with rfl | rfl | ⟨e, he, _⟩
      · exact ⟨[], [], rfl, rfl, ht⟩
      · exact ⟨[], [], rfl, ht, rfl⟩
      · simp at he
  | cons e es ih =>
      simp only [IsTrailFromTo] at ht
      rcases ht with ⟨he1, htl⟩
      by_cases huv : u = v
      · subst huv
        exact ⟨[], e :: es, rfl, rfl, ⟨he1, htl⟩⟩
      · have hv_tail : nextV e.1 e.2 = v ∨ w = v ∨ ∃ x ∈ es, x.1 = v := by
          rcases hv with h0 | h0 | ⟨x, hx, hxv⟩
          · exact absurd h0 huv
          · exact Or.inr (Or.inl h0)
          · rcases List.mem_cons.mp hx with rfl | hxt
            · exact absurd (he1.symm.trans hxv) huv
            · exact Or.inr (Or.inr ⟨x, hxt, hxv⟩)
        obtain ⟨es₁, es₂, hcat, h1, h2⟩ := ih htl hv_tail
        exact ⟨e :: es₁, es₂, by simp [hcat], ⟨he1, h1⟩, h2⟩

/-- Every edge target `nextV e.1 e.2` of a closed trail starting and ending at `u` appears as `u` or
as the source of an edge in the trail. -/
theorem isTrailFromTo_closed_dst_mem {V : Type*} {n : Nat} {nextV : V → Fin n → V}
    {u : V} {es : List (V × Fin n)} (ht : IsTrailFromTo nextV u u es) :
    ∀ e ∈ es, nextV e.1 e.2 = u ∨ ∃ x ∈ es, x.1 = nextV e.1 e.2 := by
  have aux : ∀ a b (xs : List (V × Fin n)), IsTrailFromTo nextV a b xs →
      ∀ e ∈ xs, nextV e.1 e.2 = b ∨ ∃ x ∈ xs, x.1 = nextV e.1 e.2 := by
    intro a b xs hxs
    induction xs generalizing a with
    | nil => intro e he; simp at he
    | cons y ys ih =>
        simp only [IsTrailFromTo] at hxs
        intro e he
        rcases List.mem_cons.mp he with rfl | he_tl
        · cases ys with
          | nil =>
              simp only [IsTrailFromTo] at hxs
              exact Or.inl hxs.2
          | cons z zs =>
              simp only [IsTrailFromTo] at hxs
              exact Or.inr ⟨z, by simp, hxs.2.1⟩
        · rcases ih (nextV y.1 y.2) hxs.2 e he_tl with h | ⟨x, hx, hxeq⟩
          · exact Or.inl h
          · exact Or.inr ⟨x, by simp [hx], hxeq⟩
  exact aux u u es ht

/-- Along any trail from a vertex satisfying `P` to a vertex violating `P`, there exists an edge in
the trail whose source satisfies `P` and whose target violates `P`. -/
theorem isTrailFromTo_exit_edge {V : Type*} {n : Nat} {nextV : V → Fin n → V}
    (P : V → Prop) {a b : V} {es : List (V × Fin n)}
    (ht : IsTrailFromTo nextV a b es) (ha : P a) (hb : ¬ P b) :
    ∃ e ∈ es, P e.1 ∧ ¬ P (nextV e.1 e.2) := by
  induction es generalizing a with
  | nil =>
      simp only [IsTrailFromTo] at ht
      exact absurd (ht ▸ ha) hb
  | cons e es ih =>
      simp only [IsTrailFromTo] at ht
      by_cases hnext : P (nextV e.1 e.2)
      · obtain ⟨x, hx, hx1, hx2⟩ := ih ht.2 hnext
        exact ⟨x, by simp [hx], hx1, hx2⟩
      · exact ⟨e, by simp, ht.1 ▸ ha, hnext⟩

/-- Degree-balance identity along any directed walk `es` from `u` to `w`. -/
theorem trail_deg_balance {V : Type*} [DecidableEq V] {n : Nat} (nextV : V → Fin n → V)
    {u w : V} {es : List (V × Fin n)} (ht : IsTrailFromTo nextV u w es) (x : V) :
    es.countP (fun e => decide (e.1 = x)) + (if w = x then 1 else 0) =
      es.countP (fun e => decide (nextV e.1 e.2 = x)) + (if u = x then 1 else 0) := by
  induction es generalizing u with
  | nil =>
      simp only [IsTrailFromTo] at ht
      subst ht; simp
  | cons e es ih =>
      simp only [IsTrailFromTo] at ht
      have iht := ih ht.2
      have hc1 : (e :: es).countP (fun y => decide (y.1 = x)) =
          es.countP (fun y => decide (y.1 = x)) + (if u = x then 1 else 0) := by
        rw [List.countP_cons, ht.1]
        by_cases h : u = x <;> simp [h]
      have hc2 : (e :: es).countP (fun y => decide (nextV y.1 y.2 = x)) =
          es.countP (fun y => decide (nextV y.1 y.2 = x)) + (if nextV e.1 e.2 = x then 1 else 0) := by
        rw [List.countP_cons]
        by_cases h : nextV e.1 e.2 = x <;> simp [h]
      rw [hc1, hc2]
      omega

/-- For any `Nodup` list `l`, `l.countP p` equals the cardinality of `l.toFinset.filter (p · = true)`. -/
theorem nodup_countP_eq_card_filter {α : Type*} [DecidableEq α] (l : List α)
    (hl : l.Nodup) (p : α → Bool) :
    l.countP p = (l.toFinset.filter (fun x => p x = true)).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.nodup_cons] at hl
      have hat : a ∉ t.toFinset := by simpa using hl.1
      rw [List.countP_cons, List.toFinset_cons, Finset.filter_insert, ih hl.2]
      by_cases hpa : p a = true
      · have hnot : a ∉ t.toFinset.filter (fun x => p x = true) := by
          simp [hat]
        simp [hpa, Finset.card_insert_of_notMem hnot, Nat.add_comm]
      · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
        simp [hpa']

/-- A finite edge set `S ⊆ V × Fin n` is balanced when every vertex has equal in-degree and
out-degree in `S`. -/
def IsBalanced {V : Type*} [DecidableEq V] {n : Nat} (nextV : V → Fin n → V)
    (S : Finset (V × Fin n)) : Prop :=
  ∀ v : V, (S.filter (fun e => e.1 = v)).card = (S.filter (fun e => nextV e.1 e.2 = v)).card

/-- Removing a closed `Nodup` trail preserves vertex degree balance. -/
theorem isBalanced_sdiff_closed_trail {V : Type*} [DecidableEq V] {n : Nat}
    (nextV : V → Fin n → V) {S : Finset (V × Fin n)} (hbal : IsBalanced nextV S)
    {u : V} {C : List (V × Fin n)} (ht : IsTrailFromTo nextV u u C)
    (hnodup : C.Nodup) (hsub : C.toFinset ⊆ S) :
    IsBalanced nextV (S \ C.toFinset) := by
  intro v
  have hC_bal : (C.toFinset.filter (fun e => e.1 = v)).card =
      (C.toFinset.filter (fun e => nextV e.1 e.2 = v)).card := by
    have htb := trail_deg_balance nextV ht v
    rw [nodup_countP_eq_card_filter C hnodup, nodup_countP_eq_card_filter C hnodup] at htb
    have h1 : ∀ l : Finset (V × Fin n),
        (l.filter (fun e => decide (e.1 = v) = true)).card = (l.filter (fun e => e.1 = v)).card := by
      intro l; congr 1; ext e; simp
    have h2 : ∀ l : Finset (V × Fin n),
        (l.filter (fun e => decide (nextV e.1 e.2 = v) = true)).card =
          (l.filter (fun e => nextV e.1 e.2 = v)).card := by
      intro l; congr 1; ext e; simp
    rw [h1, h2] at htb
    omega
  have hsplit1 : (S.filter (fun e => e.1 = v)).card =
      ((S \ C.toFinset).filter (fun e => e.1 = v)).card +
        (C.toFinset.filter (fun e => e.1 = v)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · intro ⟨heS, hev⟩
        by_cases heC : e ∈ C.toFinset
        · exact Or.inr ⟨heC, hev⟩
        · exact Or.inl ⟨⟨heS, heC⟩, hev⟩
      · rintro (⟨⟨heS, _⟩, hev⟩ | ⟨heC, hev⟩)
        · exact ⟨heS, hev⟩
        · exact ⟨hsub heC, hev⟩
    · rw [Finset.disjoint_left]; intro e he1 he2
      simp only [Finset.mem_filter, Finset.mem_sdiff] at he1 he2
      exact he1.1.2 he2.1
  have hsplit2 : (S.filter (fun e => nextV e.1 e.2 = v)).card =
      ((S \ C.toFinset).filter (fun e => nextV e.1 e.2 = v)).card +
        (C.toFinset.filter (fun e => nextV e.1 e.2 = v)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · intro ⟨heS, hev⟩
        by_cases heC : e ∈ C.toFinset
        · exact Or.inr ⟨heC, hev⟩
        · exact Or.inl ⟨⟨heS, heC⟩, hev⟩
      · rintro (⟨⟨heS, _⟩, hev⟩ | ⟨heC, hev⟩)
        · exact ⟨heS, hev⟩
        · exact ⟨hsub heC, hev⟩
    · rw [Finset.disjoint_left]; intro e he1 he2
      simp only [Finset.mem_filter, Finset.mem_sdiff] at he1 he2
      exact he1.1.2 he2.1
  have hS := hbal v
  omega

/-- Every nonempty balanced edge set `R` containing an edge out of `u₀` admits a nonempty closed
`Nodup` trail from `u₀` to `u₀` inside `R`. -/
theorem exists_nonempty_closed_trail_of_balanced {V : Type*} [DecidableEq V] {n : Nat}
    (nextV : V → Fin n → V) {R : Finset (V × Fin n)} (hbal : IsBalanced nextV R)
    {u₀ : V} (e₀ : V × Fin n) (he₀R : e₀ ∈ R) (he₀u : e₀.1 = u₀) :
    ∃ C : List (V × Fin n), C ≠ [] ∧ C.Nodup ∧ C.toFinset ⊆ R ∧ IsTrailFromTo nextV u₀ u₀ C := by
  classical
  let GoodLen (k : Nat) : Prop :=
    ∃ w : V, ∃ es : List (V × Fin n),
      es.length = k ∧ 1 ≤ k ∧ es.Nodup ∧ es.toFinset ⊆ R ∧ IsTrailFromTo nextV u₀ w es
  have hbound : ∀ k, GoodLen k → k ≤ R.card := by
    rintro k ⟨w, es, rfl, _, hnd, hsub, _⟩
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  have hex1 : GoodLen 1 := ⟨nextV e₀.1 e₀.2, [e₀], rfl, le_refl 1, List.nodup_singleton _,
    by simpa [Finset.singleton_subset_iff] using he₀R, ⟨he₀u, rfl⟩⟩
  let Slen : Finset Nat := (Finset.range (R.card + 1)).filter GoodLen
  have h1S : 1 ∈ Slen := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound 1 hex1; omega), hex1⟩
  let kmax := Slen.max' ⟨1, h1S⟩
  have hkmax_mem : kmax ∈ Slen := Finset.max'_mem Slen ⟨1, h1S⟩
  obtain ⟨w, es, hlen, hk1, hnd, hsub, htr⟩ := (Finset.mem_filter.mp hkmax_mem).2
  by_cases hwu : w = u₀
  · subst hwu
    refine ⟨es, ?_, hnd, hsub, htr⟩
    intro hnil; subst hnil; simp at hlen; omega
  · exfalso
    have htb := trail_deg_balance nextV htr w
    rw [nodup_countP_eq_card_filter es hnd, nodup_countP_eq_card_filter es hnd] at htb
    have hwu_if : (if w = w then 1 else 0) = 1 := by simp
    have huu_if : (if u₀ = w then 1 else 0) = 0 := by simp [Ne.symm hwu]
    rw [hwu_if, huu_if] at htb
    have hsub_in : es.toFinset.filter (fun e => nextV e.1 e.2 = w) ⊆
        R.filter (fun e => nextV e.1 e.2 = w) := by
      intro e he
      simp only [Finset.mem_filter] at he ⊢
      exact ⟨hsub he.1, he.2⟩
    have hcard_in : (es.toFinset.filter (fun e => nextV e.1 e.2 = w)).card ≤
        (R.filter (fun e => nextV e.1 e.2 = w)).card := Finset.card_le_card hsub_in
    have h1 : (es.toFinset.filter (fun e => decide (e.1 = w) = true)).card =
        (es.toFinset.filter (fun e => e.1 = w)).card := by congr 1; ext e; simp
    have h2 : (es.toFinset.filter (fun e => decide (nextV e.1 e.2 = w) = true)).card =
        (es.toFinset.filter (fun e => nextV e.1 e.2 = w)).card := by congr 1; ext e; simp
    rw [h1, h2] at htb
    have hbal_w := hbal w
    have hlt_out : (es.toFinset.filter (fun e => e.1 = w)).card <
        (R.filter (fun e => e.1 = w)).card := by omega
    have hex_unused : ∃ e_new ∈ R, e_new ∉ es.toFinset ∧ e_new.1 = w := by
      by_contra hnone
      push Not at hnone
      have hle_out : (R.filter (fun e => e.1 = w)).card ≤
          (es.toFinset.filter (fun e => e.1 = w)).card := by
        apply Finset.card_le_card
        intro e he
        simp only [Finset.mem_filter] at he ⊢
        by_contra hnot
        have hnot' : e ∉ es.toFinset := fun hm => hnot ⟨hm, he.2⟩
        exact hnone e he.1 hnot' he.2
      omega
    obtain ⟨e_new, heR, he_not_es, hew⟩ := hex_unused
    have hne_list : e_new ∉ es := fun hm => he_not_es (List.mem_toFinset.mpr hm)
    have hnd' : (es ++ [e_new]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton _, fun a ha b hb hab => by
        subst hab; simp at hb; subst hb; exact hne_list ha⟩
    have hsub' : (es ++ [e_new]).toFinset ⊆ R := by
      intro x hx
      rw [List.mem_toFinset, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hsub (List.mem_toFinset.mpr hx)
      · exact heR
    have htr' : IsTrailFromTo nextV u₀ (nextV e_new.1 e_new.2) (es ++ [e_new]) :=
      isTrailFromTo_append htr ⟨hew, rfl⟩
    have hgood' : GoodLen (kmax + 1) :=
      ⟨nextV e_new.1 e_new.2, es ++ [e_new], by simp [hlen], by omega, hnd', hsub', htr'⟩
    have hmem' : kmax + 1 ∈ Slen :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound _ hgood'; omega), hgood'⟩
    have hle' := Finset.le_max' Slen (kmax + 1) hmem'
    omega

/-- **Hierholzer's Directed Eulerian Tour Theorem (`eulerianCycle_exists`):**
Every nonempty finite balanced edge set `S ⊆ V × Fin n` whose source/target transitions can reach any
vertex from any vertex using edges of `S` admits a closed `Nodup` trail visiting every edge of `S`
exactly once. -/
theorem eulerianCycle_exists {V : Type*} [DecidableEq V] {n : Nat}
    (nextV : V → Fin n → V) (S : Finset (V × Fin n)) (hne : S.Nonempty)
    (hbal : IsBalanced nextV S)
    (hconn : ∀ a b : V, ∃ P : List (V × Fin n),
      (∀ e ∈ P, e ∈ S) ∧ IsTrailFromTo nextV a b P) :
    ∃ (u₀ : V) (C : List (V × Fin n)),
      C.length = S.card ∧ C.Nodup ∧ (∀ e, e ∈ C ↔ e ∈ S) ∧ IsTrailFromTo nextV u₀ u₀ C := by
  classical
  let GoodCyc (k : Nat) : Prop :=
    ∃ (u : V) (C : List (V × Fin n)),
      C.length = k ∧ 1 ≤ k ∧ C.Nodup ∧ C.toFinset ⊆ S ∧ IsTrailFromTo nextV u u C
  have hbound : ∀ k, GoodCyc k → k ≤ S.card := by
    rintro k ⟨u, C, rfl, _, hnd, hsub, _⟩
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨C₀, hC₀ne, hC₀nd, hC₀sub, hC₀tr⟩ :=
    exists_nonempty_closed_trail_of_balanced nextV hbal e₀ he₀ rfl
  have hex0 : GoodCyc C₀.length :=
    ⟨e₀.1, C₀, rfl, List.length_pos_iff.mpr hC₀ne, hC₀nd, hC₀sub, hC₀tr⟩
  let Scyc : Finset Nat := (Finset.range (S.card + 1)).filter GoodCyc
  have h0S : C₀.length ∈ Scyc :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound _ hex0; omega), hex0⟩
  let kmax := Scyc.max' ⟨C₀.length, h0S⟩
  have hkmax_mem : kmax ∈ Scyc := Finset.max'_mem Scyc ⟨C₀.length, h0S⟩
  obtain ⟨u₀, C, hClen, hk1, hCnd, hCsub, hCtr⟩ := (Finset.mem_filter.mp hkmax_mem).2
  by_cases hfull : C.toFinset = S
  · refine ⟨u₀, C, ?_, hCnd, ?_, hCtr⟩
    · rw [← hfull, List.toFinset_card_of_nodup hCnd]
    · intro e; rw [← List.mem_toFinset, hfull]
  · exfalso
    have hRne : (S \ C.toFinset).Nonempty := by
      by_contra hrempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrempty
      exact hfull (Finset.Subset.antisymm hCsub hrempty)
    obtain ⟨e_rem, he_rem⟩ := hRne
    have he_rem_S : e_rem ∈ S := (Finset.mem_sdiff.mp he_rem).1
    let VC (x : V) : Prop := x = u₀ ∨ ∃ e ∈ C, e.1 = x
    obtain ⟨P, hPS, hPtr⟩ := hconn u₀ e_rem.1
    have hex_hit : ∃ e_hit ∈ S \ C.toFinset, VC e_hit.1 := by
      by_cases hrem_in : VC e_rem.1
      · exact ⟨e_rem, he_rem, hrem_in⟩
      · obtain ⟨e_exit, heP, heVC, hnotVC⟩ :=
          isTrailFromTo_exit_edge VC hPtr (Or.inl rfl) hrem_in
        refine ⟨e_exit, Finset.mem_sdiff.mpr ⟨hPS e_exit heP, fun hmem => ?_⟩, heVC⟩
        rw [List.mem_toFinset] at hmem
        exact hnotVC (isTrailFromTo_closed_dst_mem hCtr e_exit hmem)
    obtain ⟨e_hit, he_hit_R, hVC_hit⟩ := hex_hit
    have hRbal : IsBalanced nextV (S \ C.toFinset) :=
      isBalanced_sdiff_closed_trail nextV hbal hCtr hCnd hCsub
    obtain ⟨D, hDne, hDnd, hDsub, hDtr⟩ :=
      exists_nonempty_closed_trail_of_balanced nextV hRbal e_hit he_hit_R rfl
    have hVC_split : u₀ = e_hit.1 ∨ u₀ = e_hit.1 ∨ ∃ e ∈ C, e.1 = e_hit.1 := by
      rcases hVC_hit with h | ⟨e, he, h1⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨e, he, h1⟩)
    obtain ⟨C₁, C₂, hCeq, hC1tr, hC2tr⟩ := isTrailFromTo_split hCtr hVC_split
    let C' : List (V × Fin n) := C₁ ++ D ++ C₂
    have hCnd' : C'.Nodup := by
      have hC12nd : (C₁ ++ C₂).Nodup := hCeq ▸ hCnd
      have hC1nd : C₁.Nodup := (List.nodup_append.mp hC12nd).1
      have hC2nd : C₂.Nodup := (List.nodup_append.mp hC12nd).2.1
      have hdisj12 : ∀ a ∈ C₁, ∀ b ∈ C₂, a ≠ b := (List.nodup_append.mp hC12nd).2.2
      have hDdisjC : ∀ x ∈ D, x ∉ C := by
        intro x hxD hxC
        have hxR := hDsub (List.mem_toFinset.mpr hxD)
        exact (Finset.mem_sdiff.mp hxR).2 (List.mem_toFinset.mpr hxC)
      have hdisj1D : ∀ a ∈ C₁, ∀ b ∈ D, a ≠ b := by
        intro x hx1 y hxD hxy; subst hxy; exact hDdisjC x hxD (hCeq ▸ List.mem_append_left C₂ hx1)
      have hdisj1D_C2 : ∀ a ∈ C₁ ++ D, ∀ b ∈ C₂, a ≠ b := by
        intro x hx1D y hx2 hxy; subst hxy
        rcases List.mem_append.mp hx1D with hx1 | hxD
        · exact hdisj12 x hx1 x hx2 rfl
        · exact hDdisjC x hxD (hCeq ▸ List.mem_append_right C₁ hx2)
      exact List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hC1nd, hDnd, hdisj1D⟩, hC2nd, hdisj1D_C2⟩
    have hCsub' : C'.toFinset ⊆ S := by
      intro x hx
      rw [List.mem_toFinset] at hx
      dsimp only [C'] at hx
      rw [List.mem_append, List.mem_append] at hx
      rcases hx with (hx1 | hxD) | hx2
      · exact hCsub (List.mem_toFinset.mpr (hCeq ▸ List.mem_append_left C₂ hx1))
      · exact (Finset.mem_sdiff.mp (hDsub (List.mem_toFinset.mpr hxD))).1
      · exact hCsub (List.mem_toFinset.mpr (hCeq ▸ List.mem_append_right C₁ hx2))
    have hCtr' : IsTrailFromTo nextV u₀ u₀ C' :=
      isTrailFromTo_append (isTrailFromTo_append hC1tr hDtr) hC2tr
    have hDlen_pos : 1 ≤ D.length := List.length_pos_iff.mpr hDne
    have hC'len : C'.length = kmax + D.length := by
      have h12 : C.length = C₁.length + C₂.length := by rw [hCeq, List.length_append]
      dsimp only [C']
      rw [List.length_append, List.length_append]
      omega
    have hgood' : GoodCyc C'.length :=
      ⟨u₀, C', rfl, by omega, hCnd', hCsub', hCtr'⟩
    have hmem' : C'.length ∈ Scyc :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hbound _ hgood'; omega), hgood'⟩
    have hle' := Finset.le_max' Scyc C'.length hmem'
    omega

/-- De Bruijn shift transition function on vertices `Fin m → Fin n`: drop the oldest symbol and
append the incoming symbol `a`. -/
def dbNext (n m : Nat) (v : Fin m → Fin n) (a : Fin n) : Fin m → Fin n :=
  fun i => if h : i.val + 1 < m then v ⟨i.val + 1, h⟩ else a

/-- Complete De Bruijn edge set `Finset.univ` is balanced for `dbNext` when `0 < m`. -/
theorem dbNext_isBalanced (n m : Nat) (hm : 0 < m) :
    IsBalanced (dbNext n m) (Finset.univ : Finset ((Fin m → Fin n) × Fin n)) := by
  intro v
  have h1 : (Finset.univ.filter fun e : (Fin m → Fin n) × Fin n => e.1 = v).card = n := by
    have heq : (Finset.univ.filter fun e : (Fin m → Fin n) × Fin n => e.1 = v) =
        Finset.univ.image (fun a : Fin n => (v, a)) := by
      ext e; simp [Prod.ext_iff, eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun a b hab => by simpa using congrArg Prod.snd hab)]
    simp
  have h2 : (Finset.univ.filter fun e : (Fin m → Fin n) × Fin n => dbNext n m e.1 e.2 = v).card = n := by
    let f : Fin n → (Fin m → Fin n) × Fin n := fun x =>
      (fun i => if i.val = 0 then x else v ⟨i.val - 1, by omega⟩, v ⟨m - 1, by omega⟩)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have := congrFun (congrArg Prod.fst hxy) ⟨0, hm⟩
      simpa [f] using this
    have heq : (Finset.univ.filter fun e : (Fin m → Fin n) × Fin n => dbNext n m e.1 e.2 = v) =
        Finset.univ.image f := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hdb
        refine ⟨e.1 ⟨0, hm⟩, ?_⟩
        apply Prod.ext
        · funext i
          dsimp only [f]
          split_ifs with hi0
          · exact congrArg e.1 (Fin.ext hi0.symm)
          · have hlt : (i.val - 1) + 1 < m := by omega
            have h := congrFun hdb ⟨i.val - 1, by omega⟩
            simp only [dbNext, hlt, ↓reduceDIte] at h
            exact h.symm.trans (congrArg e.1 (Fin.ext (by dsimp; omega)))
        · dsimp only [f]
          have hnot : ¬ ((m - 1) + 1 < m) := by omega
          have h := congrFun hdb ⟨m - 1, by omega⟩
          simp only [dbNext, hnot, ↓reduceDIte] at h
          exact h.symm
      · rintro ⟨x, rfl⟩
        funext i
        dsimp only [dbNext, f]
        by_cases hlt : i.val + 1 < m
        · simp only [hlt, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            Nat.add_sub_cancel]
        · simp only [hlt, ↓reduceDIte]
          have := i.isLt
          exact congrArg v (Fin.ext (by dsimp; omega))
    rw [heq, Finset.card_image_of_injective _ hf_inj]
    simp
  omega

/-- Every vertex `w` is reachable from every vertex `u` in `m` De Bruijn transitions. -/
theorem dbNext_isStronglyConnected (n m : Nat) :
    ∀ u w : Fin m → Fin n, ∃ P : List ((Fin m → Fin n) × Fin n),
      (∀ e ∈ P, e ∈ (Finset.univ : Finset ((Fin m → Fin n) × Fin n))) ∧
      IsTrailFromTo (dbNext n m) u w P := by
  intro u w
  let st (t : Nat) : Fin m → Fin n := fun i =>
    if h : t + i.val < m then u ⟨t + i.val, h⟩
    else w ⟨(t + i.val - m) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have hstep : ∀ (t : Nat) (ht : t < m),
      dbNext n m (st t) (w ⟨t, ht⟩) = st (t + 1) := by
    intro t ht
    funext i
    dsimp only [dbNext, st]
    by_cases h1 : i.val + 1 < m
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : t + (i.val + 1) < m
      · have h2' : (t + 1) + i.val < m := by omega
        simp only [h2, h2', ↓reduceDIte]
        exact congrArg u (Fin.ext (by dsimp; omega))
      · have h2' : ¬ ((t + 1) + i.val < m) := by omega
        simp only [h2, h2', ↓reduceDIte]
        exact congrArg w (Fin.ext (by dsimp; rw [show t + (i.val + 1) - m = (t + 1) + i.val - m by omega]))
    · have h2' : ¬ ((t + 1) + i.val < m) := by have := i.isLt; omega
      simp only [h1, h2', ↓reduceDIte]
      have him : i.val = m - 1 := by have := i.isLt; omega
      exact congrArg w (Fin.ext (by
        dsimp
        rw [show (t + 1) + i.val - m = t by omega, Nat.mod_eq_of_lt ht]))
  have hbuild : ∀ (r : Nat) (hr : r ≤ m), ∃ P : List ((Fin m → Fin n) × Fin n),
      IsTrailFromTo (dbNext n m) (st (m - r)) (st m) P := by
    intro r
    induction r with
    | zero =>
        intro _; exact ⟨[], by simp [IsTrailFromTo]⟩
    | succ r ih =>
        intro hr
        obtain ⟨P, hP⟩ := ih (Nat.le_of_succ_le hr)
        have hlt : m - (r + 1) < m := by omega
        have hsucc : m - (r + 1) + 1 = m - r := by omega
        refine ⟨(st (m - (r + 1)), w ⟨m - (r + 1), hlt⟩) :: P, rfl, ?_⟩
        rw [hstep (m - (r + 1)) hlt, hsucc]
        exact hP
  obtain ⟨P, hP⟩ := hbuild m (le_refl m)
  refine ⟨P, fun _ _ => Finset.mem_univ _, ?_⟩
  have hst0 : st (m - m) = u := by
    funext i
    simp only [Nat.sub_self, Nat.zero_add, st, i.isLt, ↓reduceDIte]
  have hstm : st m = w := by
    funext i
    have h1 : ¬ (m + i.val < m) := by omega
    simp only [st, h1, ↓reduceDIte, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt i.isLt]
  rwa [hst0, hstm] at hP

/-- Cyclic order-`k` De Bruijn sequence over alphabet `Fin n` (for `0 < n` and `0 < k`), constructed
via `eulerianCycle_exists` (`dbNext_isBalanced`, `dbNext_isStronglyConnected`). -/
noncomputable def deBruijnSeq (n k : Nat) (hn : 0 < n) (hk : 0 < k) : List (Fin n) :=
  match k with
  | 0 => []
  | 1 => List.finRange n
  | m + 2 =>
      let S : Finset ((Fin (m + 1) → Fin n) × Fin n) := Finset.univ
      have hne : S.Nonempty := ⟨(fun _ => ⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
      have hex := eulerianCycle_exists (dbNext n (m + 1)) S hne
        (dbNext_isBalanced n (m + 1) (Nat.succ_pos m)) (dbNext_isStronglyConnected n (m + 1))
      (Classical.choose (Classical.choose_spec hex)).map Prod.snd

/-- Exact length `n ^ k` of `deBruijnSeq n k hn hk`. -/
theorem deBruijnSeq_length (n k : Nat) (hn : 0 < n) (hk : 0 < k) :
    (deBruijnSeq n k hn hk).length = n ^ k := by
  cases k with
  | zero => omega
  | succ k =>
      cases k with
      | zero => simp [deBruijnSeq]
      | succ m =>
          unfold deBruijnSeq
          dsimp only
          set S : Finset ((Fin (m + 1) → Fin n) × Fin n) := Finset.univ
          have hne : S.Nonempty := ⟨(fun _ => ⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
          have hex := eulerianCycle_exists (dbNext n (m + 1)) S hne
            (dbNext_isBalanced n (m + 1) (Nat.succ_pos m)) (dbNext_isStronglyConnected n (m + 1))
          have hlen := (Classical.choose_spec (Classical.choose_spec hex)).1
          rw [List.length_map, hlen]
          simp [S, Nat.pow_succ]

/-- Cyclic length-`k` window of `deBruijnSeq n k hn hk` starting at position `j : Fin (n ^ k)`. -/
noncomputable def deBruijnWindow (n k : Nat) (hn : 0 < n) (hk : 0 < k)
    (j : Fin (n ^ k)) (t : Fin k) : Fin n :=
  (deBruijnSeq n k hn hk)[(j.val + t.val) % (n ^ k)]'(by
    rw [deBruijnSeq_length n k hn hk]
    exact Nat.mod_lt _ (Nat.pow_pos hn))

/-- Every pattern `w : Fin k → Fin n` appears at a cyclic starting position in `deBruijnSeq`. -/
theorem deBruijnWindow_surjective (n k : Nat) (hn : 0 < n) (hk : 0 < k) :
    Function.Surjective (deBruijnWindow n k hn hk) := by
  intro w
  cases k with
  | zero => omega
  | succ k =>
      cases k with
      | zero =>
          refine ⟨⟨(w 0).val, by simp⟩, ?_⟩
          funext t
          have ht : t = 0 := Fin.ext (by omega)
          subst ht
          apply Fin.ext
          simp [deBruijnWindow, deBruijnSeq, Nat.mod_eq_of_lt (w 0).isLt]
      | succ m =>
          let N := n ^ (m + 2)
          have hNpos : 0 < N := Nat.pow_pos hn
          set S : Finset ((Fin (m + 1) → Fin n) × Fin n) := Finset.univ
          have hne : S.Nonempty := ⟨(fun _ => ⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
          have hex := eulerianCycle_exists (dbNext n (m + 1)) S hne
            (dbNext_isBalanced n (m + 1) (Nat.succ_pos m)) (dbNext_isStronglyConnected n (m + 1))
          let u₀ := Classical.choose hex
          let C := Classical.choose (Classical.choose_spec hex)
          obtain ⟨hClen, _, hCmem, hCtr⟩ := Classical.choose_spec (Classical.choose_spec hex)
          have hN_card : N = C.length := by
            rw [hClen]
            simp [N, S, Nat.pow_succ]
          have hCpos : 0 < C.length := hN_card ▸ hNpos
          have hdb_eq : deBruijnSeq n (m + 2) hn hk = C.map Prod.snd := rfl
          let vC (r : Nat) : Fin (m + 1) → Fin n := (C[r % C.length]'(Nat.mod_lt _ hCpos)).1
          let aC (r : Nat) : Fin n := (C[r % C.length]'(Nat.mod_lt _ hCpos)).2
          have hC_step : ∀ (i : Nat) (hi : i < C.length),
              dbNext n (m + 1) (C[i]'hi).1 (C[i]'hi).2 =
                if h : i + 1 < C.length then (C[i + 1]'h).1 else u₀ := by
            have aux : ∀ (a b : Fin (m + 1) → Fin n) (xs : List ((Fin (m + 1) → Fin n) × Fin n)),
                IsTrailFromTo (dbNext n (m + 1)) a b xs →
                ∀ (i : Nat) (hi : i < xs.length),
                  dbNext n (m + 1) (xs[i]'hi).1 (xs[i]'hi).2 =
                    if h : i + 1 < xs.length then (xs[i + 1]'h).1 else b := by
              intro a b xs hxs
              induction xs generalizing a with
              | nil => intro i hi; simp at hi
              | cons y ys ih =>
                  intro i hi
                  simp only [IsTrailFromTo] at hxs
                  cases i with
                  | zero =>
                      cases ys with
                      | nil => simp only [IsTrailFromTo] at hxs; simp [hxs.2]
                      | cons z zs => simp only [IsTrailFromTo] at hxs; simp [hxs.2.1]
                  | succ i =>
                      simpa using ih (dbNext n (m + 1) y.1 y.2) hxs.2 i (by simpa using hi)
            exact fun i hi => aux u₀ u₀ C hCtr i hi
          have hu₀_start : ∀ h : 0 < C.length, (C[0]'h).1 = u₀ := by
            have aux0 : ∀ xs, IsTrailFromTo (dbNext n (m + 1)) u₀ u₀ xs →
                ∀ h : 0 < xs.length, (xs[0]'h).1 = u₀ := fun xs htr h => by
              cases xs with
              | nil => simp at h
              | cons y ys => exact htr.1
            exact aux0 C hCtr
          have list_get_congr : ∀ {i j : Nat}
              (hi : i < C.length) (hj : j < C.length), i = j → C[i]'hi = C[j]'hj := by
            intro i j hi hj hij; subst hij; rfl
          have hvstep : ∀ r : Nat, dbNext n (m + 1) (vC r) (aC r) = vC (r + 1) := by
            intro r
            have hrlt := Nat.mod_lt r hCpos
            have hs := hC_step (r % C.length) hrlt
            dsimp only [vC, aC]
            rw [hs]
            by_cases hlt1 : r % C.length + 1 < C.length
            · have hmod1 : (r + 1) % C.length = r % C.length + 1 := by
                rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < C.length)]
                exact Nat.mod_eq_of_lt hlt1
              simp only [hlt1, ↓reduceDIte]
              exact congrArg Prod.fst (list_get_congr hlt1 (Nat.mod_lt _ hCpos) hmod1.symm)
            · have heq_last : r % C.length + 1 = C.length := by omega
              have hmod0 : (r + 1) % C.length = 0 := by
                rw [← Nat.mod_add_mod, heq_last, Nat.mod_self]
              simp only [hlt1, ↓reduceDIte]
              exact (hu₀_start hCpos).symm.trans
                (congrArg Prod.fst (list_get_congr hCpos (Nat.mod_lt _ hCpos) hmod0.symm))
          have hshift : ∀ s r (hs : s < m + 1),
              vC (r + 1 + s) ⟨m + 1 - 1 - s, by omega⟩ = aC r := by
            intro s
            induction s with
            | zero =>
                intro r _
                have hsub0 : (⟨m + 1 - 1 - 0, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ :=
                  Fin.ext (by dsimp)
                rw [Nat.add_zero, hsub0, ← hvstep r]
                have hnot : ¬ (m + 1 < m + 1) := Nat.lt_irrefl _
                simp only [dbNext, hnot, ↓reduceDIte]
            | succ s ih =>
                intro r hs
                have hlt_m : (m + 1 - 1 - (s + 1)) + 1 < m + 1 := by omega
                rw [show r + 1 + (s + 1) = (r + 1 + s) + 1 by omega, ← hvstep (r + 1 + s)]
                simp only [dbNext, hlt_m, ↓reduceDIte]
                convert ih r (by omega) using 2
                exact Fin.ext (by dsimp; omega)
          let v_tgt : Fin (m + 1) → Fin n := fun i => w ⟨i.val, by omega⟩
          let a_tgt : Fin n := w ⟨m + 1, by omega⟩
          have he_mem : (v_tgt, a_tgt) ∈ C := (hCmem (v_tgt, a_tgt)).mpr (Finset.mem_univ _)
          obtain ⟨p, hp, hC_p⟩ := List.mem_iff_getElem.mp he_mem
          let q : Nat := (p + (m + 1) * (N - 1)) % N
          refine ⟨⟨q, Nat.mod_lt _ hNpos⟩, ?_⟩
          funext t
          have h_idx_mod : (q + t.val) % N = (p + (m + 1) * (N - 1) + t.val) % C.length := by
            dsimp only [q]; rw [Nat.mod_add_mod, hN_card]
          have hlen_c : (q + t.val) % N < C.length := hN_card ▸ Nat.mod_lt _ hNpos
          have ha_eq : deBruijnWindow n (m + 2) hn hk ⟨q, Nat.mod_lt _ hNpos⟩ t =
              aC (p + (m + 1) * (N - 1) + t.val) := by
            apply Option.some.inj
            dsimp only [deBruijnWindow, aC]
            rw [← List.getElem?_eq_getElem, hdb_eq, List.getElem?_map,
              List.getElem?_eq_getElem hlen_c, Option.map_some]
            congr 1
            exact congrArg Prod.snd (list_get_congr hlen_c (Nat.mod_lt _ hCpos) h_idx_mod)
          have hv_p : vC p = v_tgt := by
            dsimp only [vC]
            exact (congrArg Prod.fst (list_get_congr (Nat.mod_lt _ hCpos) hp
              (Nat.mod_eq_of_lt hp))).trans (congrArg Prod.fst hC_p)
          have ha_p : aC p = a_tgt := by
            dsimp only [aC]
            exact (congrArg Prod.snd (list_get_congr (Nat.mod_lt _ hCpos) hp
              (Nat.mod_eq_of_lt hp))).trans (congrArg Prod.snd hC_p)
          have hN_mul : ∀ x : Nat, (x + (m + 1) * N) % C.length = x % C.length := by
            intro x; rw [hN_card, Nat.add_mul_mod_self_right]
          have hvC_per : ∀ x : Nat, vC (x + (m + 1) * N) = vC x := by
            intro x; dsimp only [vC]
            exact congrArg Prod.fst (list_get_congr (Nat.mod_lt _ hCpos)
              (Nat.mod_lt _ hCpos) (hN_mul x))
          have haC_per : ∀ x : Nat, aC (x + (m + 1) * N) = aC x := by
            intro x; dsimp only [aC]
            exact congrArg Prod.snd (list_get_congr (Nat.mod_lt _ hCpos)
              (Nat.mod_lt _ hCpos) (hN_mul x))
          rw [ha_eq]
          by_cases ht_lt : t.val < m + 1
          · have hsh := hshift (m + 1 - 1 - t.val) (p + (m + 1) * (N - 1) + t.val) (by omega)
            have heq_sum :
                (p + (m + 1) * (N - 1) + t.val) + 1 + (m + 1 - 1 - t.val) = p + (m + 1) * N := by
              have : 1 ≤ N := hNpos
              calc (p + (m + 1) * (N - 1) + t.val) + 1 + (m + 1 - 1 - t.val)
                  = p + (m + 1) * (N - 1) + (m + 1) := by omega
                _ = p + (m + 1) * ((N - 1) + 1) := by ring
                _ = p + (m + 1) * N := by rw [Nat.sub_add_cancel hNpos]
            rw [← hsh, heq_sum, hvC_per, hv_p]
            have hidx : (⟨m + 1 - 1 - (m + 1 - 1 - t.val), by omega⟩ : Fin (m + 1)) =
                ⟨t.val, ht_lt⟩ := Fin.ext (by dsimp; omega)
            rw [hidx]
          · have htm : t.val = m + 1 := by omega
            have heq_sum : p + (m + 1) * (N - 1) + t.val = p + (m + 1) * N := by
              calc p + (m + 1) * (N - 1) + t.val = p + (m + 1) * (N - 1) + (m + 1) := by omega
                _ = p + (m + 1) * ((N - 1) + 1) := by ring
                _ = p + (m + 1) * N := by rw [Nat.sub_add_cancel hNpos]
            rw [heq_sum, haC_per, ha_p]
            dsimp only [a_tgt]
            exact congrArg w (Fin.ext htm.symm)

/-- `deBruijnWindow` gives a bijection between starting positions `Fin (n ^ k)` and all length-`k`
patterns `Fin k → Fin n`. -/
noncomputable def deBruijnWindowEquiv (n k : Nat) (hn : 0 < n) (hk : 0 < k) :
    Fin (n ^ k) ≃ (Fin k → Fin n) :=
  Equiv.ofBijective (deBruijnWindow n k hn hk)
    ((Fintype.bijective_iff_surjective_and_card (deBruijnWindow n k hn hk)).mpr
      ⟨deBruijnWindow_surjective n k hn hk, by simp⟩)

/-- Every two non-wrapping length-`k` substrings of `deBruijnSeq n k hn hk` at distinct offsets
`a ≠ b` (with `a + k ≤ n^k`, `b + k ≤ n^k`) are distinct lists. -/
theorem deBruijnSeq_nonWrapping_inj (n k : Nat) (hn : 0 < n) (hk : 0 < k)
    {a b : Nat} (ha : a + k ≤ n ^ k) (hb : b + k ≤ n ^ k)
    (heq : ((deBruijnSeq n k hn hk).drop a).take k = ((deBruijnSeq n k hn hk).drop b).take k) :
    a = b := by
  have ha_lt : a < n ^ k := by omega
  have hb_lt : b < n ^ k := by omega
  have hwin : deBruijnWindow n k hn hk ⟨a, ha_lt⟩ = deBruijnWindow n k hn hk ⟨b, hb_lt⟩ := by
    funext t
    dsimp only [deBruijnWindow]
    have hma : (a + t.val) % (n ^ k) = a + t.val := Nat.mod_eq_of_lt (by omega)
    have hmb : (b + t.val) % (n ^ k) = b + t.val := Nat.mod_eq_of_lt (by omega)
    simp only [hma, hmb]
    have ht1 := congrArg (fun l => l[t.val]?) heq
    have hlen : (deBruijnSeq n k hn hk).length = n ^ k := deBruijnSeq_length n k hn hk
    have ha_len : a + t.val < (deBruijnSeq n k hn hk).length := by
      have := t.isLt; rw [hlen]; omega
    have hb_len : b + t.val < (deBruijnSeq n k hn hk).length := by
      have := t.isLt; rw [hlen]; omega
    have ha_get : (((deBruijnSeq n k hn hk).drop a).take k)[t.val]? =
        some ((deBruijnSeq n k hn hk)[a + t.val]'ha_len) := by
      rw [List.getElem?_take]
      simp only [t.isLt, ↓reduceIte, List.getElem?_drop, List.getElem?_eq_getElem ha_len]
    have hb_get : (((deBruijnSeq n k hn hk).drop b).take k)[t.val]? =
        some ((deBruijnSeq n k hn hk)[b + t.val]'hb_len) := by
      rw [List.getElem?_take]
      simp only [t.isLt, ↓reduceIte, List.getElem?_drop, List.getElem?_eq_getElem hb_len]
    rw [ha_get, hb_get, Option.some.injEq] at ht1
    exact ht1
  have hinj := (deBruijnWindowEquiv n k hn hk).injective hwin
  exact congrArg Fin.val hinj

end HierholzerDeBruijn

/-! ## Section 4: Bivariate & Multivariate Homogeneous Lower Bounds (`[CH23-E2]`, `[CH23-E3]`) -/

section BivariateMultivarLB

/-- Linear independence via upper-triangular coefficient evaluation: if each `g i` has a probe word
`w i` with nonzero coefficient on the diagonal and zero coefficient on every `g j` with `i < j`,
then the family `g` is `F`-linearly independent over any field `F`. -/
theorem linearIndependent_of_triangularWord {F : Type*} [Field F] {n m : Nat}
    (g : Fin m → NCPoly F n) (w : Fin m → List (Fin n))
    (hdiag : ∀ i : Fin m, ncCoeff (w i) (g i) ≠ 0)
    (htri : ∀ i j : Fin m, i < j → ncCoeff (w i) (g j) = 0) :
    LinearIndependent F g := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero : ∀ k : Nat, ∀ hk : k < m, c ⟨k, hk⟩ = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have hcomb := congrArg (ncCoeff (w ⟨k, hk⟩)) hc
        rw [ncCoeff_sum, ncCoeff_zero] at hcomb
        have hterm : ∀ i : Fin m, ncCoeff (w ⟨k, hk⟩) (c i • g i) =
            if i = ⟨k, hk⟩ then c ⟨k, hk⟩ * ncCoeff (w ⟨k, hk⟩) (g ⟨k, hk⟩) else 0 := by
          intro i
          rw [ncCoeff_smul]
          by_cases hik : i = ⟨k, hk⟩
          · subst hik; simp
          · simp only [hik, ↓reduceIte]
            by_cases hlt : i.val < k
            · rw [ih i.val hlt i.isLt]; simp
            · have hki : (⟨k, hk⟩ : Fin m) < i := by
                show k < i.val
                have hne : i.val ≠ k := fun h => hik (Fin.ext h)
                omega
              rw [htri ⟨k, hk⟩ i hki, mul_zero]
        simp_rw [hterm] at hcomb
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcomb
        rcases mul_eq_zero.mp hcomb with h0 | hne
        · exact h0
        · exact absurd hne (hdiag ⟨k, hk⟩)
  exact fun i => hzero i.val i.isLt

/-- Special case of `linearIndependent_of_triangularWord` for pairwise dual probe words. -/
theorem linearIndependent_of_dualWord {F : Type*} [Field F] {n m : Nat}
    (g : Fin m → NCPoly F n) (w : Fin m → List (Fin n))
    (hdual : ∀ i j : Fin m, ncCoeff (w i) (g j) = if i = j then 1 else 0) :
    LinearIndependent F g := by
  refine linearIndependent_of_triangularWord g w
    (fun i => by rw [hdual i i]; simp)
    (fun i j hij => by rw [hdual i j, ite_eq_right_iff.mpr (fun h => absurd h (Fin.ne_of_lt hij))])

/-- Constant-chunk slice lemma for `List.flatMap`. -/
theorem list_flatMap_drop_take_const {α β : Type*} (l : List α) (f : α → List β) (c : Nat)
    (hf : ∀ x ∈ l, (f x).length = c) (p : Nat) (hp : p < l.length) :
    ((l.flatMap f).drop (p * c)).take c = f (l[p]'hp) := by
  induction l generalizing p with
  | nil => simp at hp
  | cons a t ih =>
      rw [List.flatMap_cons]
      have ha_len : (f a).length = c := hf a (by simp)
      cases p with
      | zero =>
          simp only [Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
          rw [List.take_append_of_le_length (le_of_eq ha_len.symm), ← ha_len, List.take_length]
      | succ p =>
          have hp' : p < t.length := by simpa using hp
          have hdrop : (p + 1) * c = (f a).length + p * c := by
            rw [ha_len]; ring
          have hnil : (f a).drop ((p + 1) * c) = [] := List.drop_of_length_le (by omega)
          rw [List.drop_append, hnil, List.nil_append, ha_len,
            show (p + 1) * c - c = p * c by omega, List.getElem_cons_succ]
          exact ih (fun x hx => hf x (by simp [hx])) p hp'

/-- Constant-chunk length formula for `List.flatMap`. -/
theorem list_length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (c : Nat)
    (hf : ∀ x ∈ l, (f x).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.flatMap_cons, List.length_append, hf a (by simp),
        ih (fun x hx => hf x (by simp [hx])), List.length_cons, Nat.succ_mul]
      omega

/-- Explicit `2 * n^2`-degree word listing all ordered pairs `(x_i, x_j)` for `i, j : Fin n`. -/
def sqAllPairsWord (n : Nat) : List (Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j => [i, j]

/-- Exact length `2 * (n * n)` of `sqAllPairsWord n`. -/
theorem sqAllPairsWord_length (n : Nat) : (sqAllPairsWord n).length = 2 * (n * n) := by
  unfold sqAllPairsWord
  rw [list_length_flatMap_const _ _ (n * 2) (fun i _ => by
    rw [list_length_flatMap_const _ _ 2 (fun _ _ => rfl), List.length_finRange])]
  rw [List.length_finRange]
  ring

/-- The degree-`2 * n^2` monomial `∏_{i,j} (x_i x_j)` from CH '23 Proposition 8. -/
noncomputable def sqAllPairsMonomial (F : Type*) [Semiring F] (n : Nat) : NCPoly F n :=
  ncMonomial (sqAllPairsWord n) 1

/-- `sqAllPairsMonomial F n` is homogeneous of degree `2 * n^2`. -/
theorem sqAllPairsMonomial_isHomog (F : Type*) [Semiring F] (n : Nat) :
    IsHomogNCPoly (2 * (n * n)) (sqAllPairsMonomial F n) := by
  rw [← sqAllPairsWord_length n]
  exact isHomogNCPoly_ncMonomial (sqAllPairsWord n) 1

/-- **CH '23 Proposition 8 (`prop8_monomial_sq_lb`):**
Any homogeneous arithmetic DAG over any field `F` computing `∏_{i,j < n} (x_i x_j)` requires at
least `n^2` non-scalar product gates. -/
theorem prop8_monomial_sq_lb {F : Type*} [Field F] {n : Nat}
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) (hHom : C.IsHomogCircuit)
    (hcomp : C.Computes (sqAllPairsMonomial F n)) :
    n * n ≤ C.nonScalarSize := by
  classical
  have h6 := lemma6_homog_muPoly_le 2 (le_refl 2) C hWF hHom (sqAllPairsMonomial_isHomog F n) hcomp
  simp only [Nat.reduceSub, Nat.one_mul] at h6
  let idx (k : Fin (n * n)) : Fin n × Fin n :=
    (⟨k.val / n, (Nat.div_lt_iff_lt_mul (by
      by_contra h0; push Not at h0; have hn0 : n = 0 := by omega
      subst hn0; exact Fin.elim0 k)).mpr k.isLt⟩,
     ⟨k.val % n, Nat.mod_lt _ (by
      by_contra h0; push Not at h0; have hn0 : n = 0 := by omega
      subst hn0; exact Fin.elim0 k)⟩)
  let g (k : Fin (n * n)) : NCPoly F n :=
    ncMonomial [(idx k).1, (idx k).2] 1
  let w (k : Fin (n * n)) : List (Fin n) := [(idx k).1, (idx k).2]
  have hind : LinearIndependent F g := by
    refine linearIndependent_of_dualWord g w fun i j => ?_
    dsimp only [g, w]
    rw [ncCoeff_ncMonomial]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : ([(idx j).1, (idx j).2] : List (Fin n)) ≠ [(idx i).1, (idx i).2] := by
        intro heq
        have h1 := List.cons.inj heq
        have h2 := List.cons.inj h1.2
        apply hij
        apply Fin.ext
        have hdiv : (idx j).1.val = (idx i).1.val := congrArg Fin.val h1.1
        have hmod : (idx j).2.val = (idx i).2.val := congrArg Fin.val h2.1
        dsimp only [idx] at hdiv hmod
        rw [← Nat.div_add_mod i.val n, ← Nat.div_add_mod j.val n, hdiv, hmod]
      simp [hij, hne]
  have hsub : ∀ k : Fin (n * n), g k ∈ (polyIntervalSet 2 (2 * (n * n)) (sqAllPairsMonomial F n) :
      Set (NCPoly F n)) := by
    intro k
    unfold polyIntervalSet
    have hle : 2 ≤ 2 * (n * n) := by
      have hpos : 0 < n * n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
      omega
    simp only [hle, ↓reduceIte, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    refine ⟨2 * k.val, by have := k.isLt; omega, ?_⟩
    unfold sqAllPairsMonomial
    rw [intervalProj_ncMonomial]
    dsimp only [g]
    congr 1
    have hinner : ∀ x : Fin n, ((List.finRange n).flatMap fun j : Fin n => [x, j]).length = 2 * n := by
      intro x
      rw [list_length_flatMap_const _ _ 2 (fun _ _ => rfl), List.length_finRange]
      ring
    have hrow : ((sqAllPairsWord n).drop ((idx k).1.val * (2 * n))).take (2 * n) =
        (List.finRange n).flatMap fun j : Fin n => [(idx k).1, j] := by
      have hp : (idx k).1.val < (List.finRange n).length := by simp
      have hres := list_flatMap_drop_take_const (List.finRange n)
        (fun i : Fin n => (List.finRange n).flatMap fun j : Fin n => [i, j]) (2 * n)
        (fun x _ => hinner x) (idx k).1.val hp
      simpa [sqAllPairsWord] using hres
    have hcol : (((List.finRange n).flatMap fun j : Fin n => [(idx k).1, j]).drop
        ((idx k).2.val * 2)).take 2 = [(idx k).1, (idx k).2] := by
      have hp : (idx k).2.val < (List.finRange n).length := by simp
      have hres := list_flatMap_drop_take_const (List.finRange n)
        (fun j : Fin n => [(idx k).1, j]) 2 (fun _ _ => rfl) (idx k).2.val hp
      simpa using hres
    have hsplit : 2 * k.val = (idx k).1.val * (2 * n) + (idx k).2.val * 2 := by
      dsimp only [idx]
      have hdm := Nat.div_add_mod k.val n
      linarith
    have hdrop_take : ∀ (l : List (Fin n)) (A B L₁ L₂ : Nat), B + L₂ ≤ L₁ →
        ((l.drop (A + B)).take L₂) = (((l.drop A).take L₁).drop B).take L₂ := by
      intro l A B L₁ L₂ hbl
      rw [List.drop_take, List.drop_drop, List.take_take, min_eq_left (by omega)]
    calc (((sqAllPairsWord n).drop (2 * k.val)).take (2 * k.val + 2 - 2 * k.val))
        = ((sqAllPairsWord n).drop ((idx k).1.val * (2 * n) + (idx k).2.val * 2)).take 2 := by
            rw [hsplit, Nat.add_sub_cancel_left]
      _ = ((((sqAllPairsWord n).drop ((idx k).1.val * (2 * n))).take (2 * n)).drop
            ((idx k).2.val * 2)).take 2 := hdrop_take _ _ _ _ _ (by have := (idx k).2.isLt; omega)
      _ = [(idx k).1, (idx k).2] := by rw [hrow, hcol]
  have hle_span : n * n ≤ Module.finrank F (polyIntervalSpan 2 (2 * (n * n)) (sqAllPairsMonomial F n)) := by
    have hspan_g : Submodule.span F (Set.range g) ≤
        polyIntervalSpan 2 (2 * (n * n)) (sqAllPairsMonomial F n) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span (hsub k)
    have hfin : Module.Finite F (polyIntervalSpan 2 (2 * (n * n)) (sqAllPairsMonomial F n)) :=
      polyIntervalSpan_finite _ _ _
    have hrank_g : Fintype.card (Fin (n * n)) = Module.finrank F ↥(Submodule.span F (Set.range g)) :=
      (finrank_span_eq_card hind).symm
    calc n * n = Fintype.card (Fin (n * n)) := (Fintype.card_fin _).symm
      _ = Module.finrank F ↥(Submodule.span F (Set.range g)) := hrank_g
      _ ≤ Module.finrank F (polyIntervalSpan 2 (2 * (n * n)) (sqAllPairsMonomial F n)) :=
          Submodule.finrank_mono hspan_g
  exact le_trans hle_span h6

/-- Antitonicity of `Nat.clog` in its base (`1 < b₁ ≤ b₂ → Nat.clog b₂ x ≤ Nat.clog b₁ x`). -/
theorem nat_clog_antitone_base {b₁ b₂ x : Nat} (hb₁ : 1 < b₁) (hb : b₁ ≤ b₂) :
    Nat.clog b₂ x ≤ Nat.clog b₁ x := by
  rw [Nat.clog_le_iff_le_pow (by omega)]
  exact le_trans (Nat.le_pow_clog hb₁ x) (Nat.pow_le_pow_left hb _)

/-- Arithmetic bound `2 * (k - 1) ≤ d` whenever `k = Nat.clog b d` with `b ≥ 2` and `d ≥ 3`. -/
theorem two_mul_clog_pred_le {b d : Nat} (hb : 2 ≤ b) (hd : 3 ≤ d) :
    2 * (Nat.clog b d - 1) ≤ d := by
  have hc_le : Nat.clog b d ≤ Nat.clog 2 d := nat_clog_antitone_base (by decide) hb
  have h2 : 2 * (Nat.clog 2 d - 1) ≤ d := by
    set ℓ := Nat.clog 2 d
    by_cases hd4 : d ≤ 4
    · rcases (by omega : d = 3 ∨ d = 4) with rfl | rfl <;> decide
    · have hlt : 2 ^ (ℓ - 1) < d := Nat.pow_pred_clog_lt_self (by decide) (by omega)
      have hpow_ge : ∀ x : Nat, 2 ≤ x → 2 * x ≤ 2 ^ x := by
        intro x hx
        induction x with
        | zero => omega
        | succ x ih =>
            cases x with
            | zero => omega
            | succ y =>
                cases y with
                | zero => decide
                | succ z =>
                    have hIH := ih (by omega)
                    have hpow4 : 2 ≤ 2 ^ (z + 2) :=
                      Nat.le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
                    have hnext : 2 ^ (z + 3) = 2 ^ (z + 2) * 2 := by rw [Nat.pow_succ]
                    omega
      have hℓ3 : 3 ≤ ℓ := by
        rw [← Nat.lt_iff_add_one_le]
        exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
      exact le_trans (hpow_ge (ℓ - 1) (by omega)) (by omega)
  omega

/-- Arithmetic bound `4 * (1 + Nat.clog 2 (d - 1)) ≤ 3 * d` for every `d ≥ 3`, implying both
`1 + Nat.clog n (d - 1) ≤ d - 1` and `d ≤ 4 * (d - (1 + Nat.clog n (d - 1)))`. -/
theorem four_mul_clog_bound {d : Nat} (hd : 3 ≤ d) :
    4 * (1 + Nat.clog 2 (d - 1)) ≤ 3 * d := by
  set c := Nat.clog 2 (d - 1)
  have hc_pos : 1 ≤ c := Nat.clog_pos (by decide) (by omega)
  by_cases hc1 : c = 1
  · rw [hc1]; omega
  · by_cases hc2 : c = 2
    · have hd4 : 4 ≤ d := by
        by_contra hlt
        have hd3 : d = 3 := by omega
        subst hd3; revert hc2; decide
      rw [hc2]; omega
    · by_cases hc3 : c = 3
      · have hlt : 2 ^ (c - 1) < d - 1 := Nat.pow_pred_clog_lt_self (by decide) (by omega)
        rw [hc3] at hlt ⊢; omega
      · have hc4 : 4 ≤ c := by omega
        have hlt : 2 ^ (c - 1) < d - 1 := Nat.pow_pred_clog_lt_self (by decide) (by omega)
        have hpow : ∀ k : Nat, 4 * (k + 4) + 4 ≤ 3 * (2 ^ (k + 3) + 2) := by
          intro k
          induction k with
          | zero => decide
          | succ k ih =>
              have hpow8 : 2 ^ 3 ≤ 2 ^ (k + 3) :=
                Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega)
              have hstep : 2 ^ (k + 1 + 3) = 2 ^ (k + 3) * 2 := by
                rw [show k + 1 + 3 = (k + 3) + 1 by omega, Nat.pow_succ]
              rw [hstep]
              change 4 * (k + 1 + 4) + 4 ≤ 3 * (2 ^ (k + 3) * 2 + 2)
              omega
        have hmain := hpow (c - 4)
        rw [show (c - 4) + 4 = c + 1 - 1 by omega, show (c - 4) + 3 = c - 1 by omega] at hmain
        have hd_ge : 2 ^ (c - 1) + 2 ≤ d := by omega
        omega

/-- Constructive degree-`d` bivariate De Bruijn monomial `B_d(x₀, x₁)` of order `⌈log₂ d⌉`
(for `d ≥ 2`). -/
noncomputable def bivDeBruijnWord (d : Nat) (hd : 2 ≤ d) : List (Fin 2) :=
  let ℓ := Nat.clog 2 d
  (deBruijnSeq 2 ℓ (by decide) (Nat.clog_pos (by decide) (by omega))).take d

/-- Exact length `d` of `bivDeBruijnWord d hd`. -/
theorem bivDeBruijnWord_length (d : Nat) (hd : 2 ≤ d) : (bivDeBruijnWord d hd).length = d := by
  unfold bivDeBruijnWord
  have hlen : (deBruijnSeq 2 (Nat.clog 2 d) (by decide) (Nat.clog_pos (by decide) (by omega))).length =
      2 ^ Nat.clog 2 d := deBruijnSeq_length _ _ _ _
  rw [List.length_take, hlen, min_eq_left (Nat.le_pow_clog (by decide) d)]

/-- Bivariate De Bruijn monomial `B_d(x₀, x₁) ∈ F⟨x₀, x₁⟩`. -/
noncomputable def bivDeBruijnMonomial (F : Type*) [Semiring F] (d : Nat) (hd : 2 ≤ d) :
    NCPoly F 2 :=
  ncMonomial (bivDeBruijnWord d hd) 1

/-- `bivDeBruijnMonomial F d hd` is homogeneous of degree `d`. -/
theorem bivDeBruijnMonomial_isHomog (F : Type*) [Semiring F] (d : Nat) (hd : 2 ≤ d) :
    IsHomogNCPoly d (bivDeBruijnMonomial F d hd) := by
  have hh := isHomogNCPoly_ncMonomial (bivDeBruijnWord d hd) (1 : F)
  rwa [bivDeBruijnWord_length d hd] at hh

/-- **CH '23 Proposition 9 with `[CH23-E2]` Boundary Repair (`prop9_biv_deBruijn_lb`):**
For every `d ≥ 2`, `bivDeBruijnMonomial F d hd` satisfies:
- at `d = 2`: any homogeneous DAG requires `1 ≤ C.nonScalarSize`;
- at `3 ≤ d` (`ℓ = Nat.clog 2 d`): `(d - ℓ + 1) ≤ (ℓ - 1) * C.nonScalarSize`;
- uniformly for all `d ≥ 2`: `(d : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) * (C.nonScalarSize : ℝ)`. -/
theorem prop9_biv_deBruijn_lb {F : Type*} [Field F] {d : Nat} (hd : 2 ≤ d)
    (C : NCArithDAG F 2) (hWF : C.WellFormed = true) (hHom : C.IsHomogCircuit)
    (hcomp : C.Computes (bivDeBruijnMonomial F d hd)) :
    (d = 2 → 1 ≤ C.nonScalarSize) ∧
    (3 ≤ d → d - Nat.clog 2 d + 1 ≤ (Nat.clog 2 d - 1) * C.nonScalarSize) ∧
    (d : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) * (C.nonScalarSize : ℝ) := by
  classical
  have h1_pos : 1 ≤ C.nonScalarSize :=
    homog_nonZero_deg_ge2_nonScalarSize_pos hd C hWF hHom
      (bivDeBruijnMonomial_isHomog F d hd)
      (by
        unfold bivDeBruijnMonomial
        intro h0
        have := congrArg (ncCoeff (bivDeBruijnWord d hd)) h0
        simp at this)
      hcomp
  have h_ge3 : 3 ≤ d → d - Nat.clog 2 d + 1 ≤ (Nat.clog 2 d - 1) * C.nonScalarSize := by
    intro hd3
    set ℓ := Nat.clog 2 d
    have hℓ_ge2 : 2 ≤ ℓ := by
      rw [← Nat.lt_iff_add_one_le]
      exact (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
    have h6 := lemma6_homog_muPoly_le ℓ hℓ_ge2 C hWF hHom (bivDeBruijnMonomial_isHomog F d hd) hcomp
    have hd_le_pow : d ≤ 2 ^ ℓ := Nat.le_pow_clog (by decide) d
    have hℓ_le_d : ℓ ≤ d := by
      have := two_mul_clog_pred_le (b := 2) (le_refl 2) hd3
      omega
    have hℓ_pos : 0 < ℓ := by omega
    let σ := deBruijnSeq 2 ℓ (by decide) hℓ_pos
    let mcnt := d - ℓ + 1
    let g (a : Fin mcnt) : NCPoly F 2 :=
      ncMonomial ((σ.drop a.val).take ℓ) 1
    let w (a : Fin mcnt) : List (Fin 2) := (σ.drop a.val).take ℓ
    have hind : LinearIndependent F g := by
      refine linearIndependent_of_dualWord g w fun i j => ?_
      dsimp only [g, w]
      rw [ncCoeff_ncMonomial]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (σ.drop j.val).take ℓ ≠ (σ.drop i.val).take ℓ := by
          intro hl
          have hinj := deBruijnSeq_nonWrapping_inj 2 ℓ (by decide) hℓ_pos
            (a := j.val) (b := i.val) (by have := j.isLt; omega) (by have := i.isLt; omega) hl
          exact hij (Fin.ext hinj.symm)
        simp [hij, hne]
    have hsub : ∀ a : Fin mcnt, g a ∈ (polyIntervalSet ℓ d (bivDeBruijnMonomial F d hd) :
        Set (NCPoly F 2)) := by
      intro a
      unfold polyIntervalSet
      simp only [hℓ_le_d, ↓reduceIte, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      refine ⟨a.val, by have := a.isLt; omega, ?_⟩
      unfold bivDeBruijnMonomial bivDeBruijnWord
      rw [intervalProj_ncMonomial]
      dsimp only [g]
      congr 1
      rw [Nat.add_sub_cancel_left, List.drop_take, List.take_take,
        min_eq_left (by have := a.isLt; omega)]
    have hspan : mcnt ≤ Module.finrank F (polyIntervalSpan ℓ d (bivDeBruijnMonomial F d hd)) := by
      have hsub_sp : Submodule.span F (Set.range g) ≤
          polyIntervalSpan ℓ d (bivDeBruijnMonomial F d hd) := by
        rw [Submodule.span_le]
        rintro _ ⟨a, rfl⟩
        exact Submodule.subset_span (hsub a)
      have hfin := polyIntervalSpan_finite ℓ d (bivDeBruijnMonomial F d hd)
      have hcard := (finrank_span_eq_card hind).symm
      rw [Fintype.card_fin] at hcard
      exact le_trans hcard.le (Submodule.finrank_mono hsub_sp)
    exact le_trans hspan h6
  refine ⟨fun _ => h1_pos, h_ge3, ?_⟩
  by_cases hd2 : d = 2
  · subst hd2
    have h1r : (1 : ℝ) ≤ (C.nonScalarSize : ℝ) := by exact_mod_cast h1_pos
    have hlog : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    push_cast
    rw [hlog]
    linarith
  · have hd3 : 3 ≤ d := by omega
    have hnat := h_ge3 hd3
    set ℓ := Nat.clog 2 d
    have h2lin : 2 * (ℓ - 1) ≤ d := two_mul_clog_pred_le (le_refl 2) hd3
    have h_doub : d ≤ 2 * (d - ℓ + 1) := by omega
    have hnat_le : d ≤ 2 * ((ℓ - 1) * C.nonScalarSize) :=
      le_trans h_doub (Nat.mul_le_mul_left 2 hnat)
    have hreal_le : (d : ℝ) ≤ 2 * (((ℓ - 1 : Nat) : ℝ) * (C.nonScalarSize : ℝ)) := by
      exact_mod_cast hnat_le
    have hlt_pow : (2 : ℝ) ^ ((ℓ - 1 : Nat) : ℝ) < (d : ℝ) := by
      have h1 : 2 ^ (ℓ - 1) < d := Nat.pow_pred_clog_lt_self (by decide) (by omega)
      exact_mod_cast h1
    have hlog_gt : ((ℓ - 1 : Nat) : ℝ) < Real.logb 2 (d : ℝ) :=
      (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr hlt_pow
    have hns_nn : (0 : ℝ) ≤ (C.nonScalarSize : ℝ) := by positivity
    nlinarith

/-- **CH '23 Theorem 1 (`thm1_bivariate_homog_lb`, `[CH23-E2]`):**
For every `d ≥ 2` and every field `F`, there exists a bivariate homogeneous polynomial `f` of degree
`d` whose homogeneous algebraic circuit non-scalar size satisfies `(d : ℝ) ≤ 2 * log₂ d * s_×`
(and hence `C.nonInputSize` satisfies the same bound). -/
theorem thm1_bivariate_homog_lb (F : Type*) [Field F] (d : Nat) (hd : 2 ≤ d) :
    ∃ f : NCPoly F 2, IsHomogNCPoly d f ∧
      ∀ C : NCArithDAG F 2, C.WellFormed = true → C.IsHomogCircuit → C.Computes f →
        (d : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) * (C.nonScalarSize : ℝ) ∧
        (d : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) * (C.nonInputSize : ℝ) := by
  refine ⟨bivDeBruijnMonomial F d hd, bivDeBruijnMonomial_isHomog F d hd, fun C hWF hHom hcomp => ?_⟩
  have h1 := (prop9_biv_deBruijn_lb hd C hWF hHom hcomp).2.2
  have hle : (C.nonScalarSize : ℝ) ≤ (C.nonInputSize : ℝ) := by
    exact_mod_cast C.nonScalarSize_le_nonInputSize
  have hlog_nn : 0 ≤ Real.logb 2 (d : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ d))
  exact ⟨h1, le_trans h1 (by gcongr)⟩

/-- Direct bridge of Theorem 1 to live `HWY.HomogNCCircuit` circuits. -/
theorem thm1_bivariate_homogNCCircuit_lb (F : Type*) [Field F] (d : Nat) (hd : 2 ≤ d) :
    ∃ f : NCPoly F 2, IsHomogNCPoly d f ∧
      ∀ C : HomogNCCircuit F 2 d, C.toNCCircuit.evalOut = f →
        (d : ℝ) ≤ 2 * Real.logb 2 (d : ℝ) * (NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit : ℝ) := by
  refine ⟨bivDeBruijnMonomial F d hd, bivDeBruijnMonomial_isHomog F d hd, fun C hev => ?_⟩
  have hcomp : (NCArithDAG.ofNCCircuit C.toNCCircuit).Computes (bivDeBruijnMonomial F d hd) := by
    simpa [hev] using NCArithDAG.ofNCCircuit_computes_evalOut C.toNCCircuit
  exact (prop9_biv_deBruijn_lb hd (NCArithDAG.ofNCCircuit C.toNCCircuit)
    (NCArithDAG.ofNCCircuit_wellFormed C.toNCCircuit)
    (ofNCCircuit_homog_isHomogCircuit C) hcomp).2.2

/-- Constructive `n`-variate De Bruijn word of length `d` and order `Nat.clog n d`. -/
noncomputable def multivarMonoWord (n d : Nat) (hn : 2 ≤ n) (hd : 2 ≤ d) : List (Fin n) :=
  (deBruijnSeq n (Nat.clog n d) (by omega) (Nat.clog_pos (by omega) (by omega))).take d

/-- Exact length `d` of `multivarMonoWord n d hn hd`. -/
theorem multivarMonoWord_length (n d : Nat) (hn : 2 ≤ n) (hd : 2 ≤ d) :
    (multivarMonoWord n d hn hd).length = d := by
  unfold multivarMonoWord
  rw [List.length_take, deBruijnSeq_length, min_eq_left (Nat.le_pow_clog (by omega) d)]

/-- **CH '23 Remark 10 Lower Bound (`remark10_multivar_monomial_lb`):**
For any `n ≥ 2`, `d ≥ n`, and field `F`, there exists a single `n`-variate degree-`d` monomial `f`
requiring `(d : ℝ) * (Real.log n / Real.log d) ≤ 2 * C.nonScalarSize` (`Ω(d log n / log d)`), and
whenever `n < d`, `d - Nat.clog n d + 1 ≤ (Nat.clog n d - 1) * C.nonScalarSize`. -/
theorem remark10_multivar_monomial_lb (F : Type*) [Field F] {n d : Nat}
    (hn : 2 ≤ n) (hdn : n ≤ d) :
    ∃ f : NCPoly F n, IsHomogNCPoly d f ∧
      ∀ C : NCArithDAG F n, C.WellFormed = true → C.IsHomogCircuit → C.Computes f →
        (n < d → d - Nat.clog n d + 1 ≤ (Nat.clog n d - 1) * C.nonScalarSize) ∧
        (d : ℝ) * (Real.log n / Real.log d) ≤ 2 * (C.nonScalarSize : ℝ) := by
  classical
  by_cases hnd_lt : n < d
  · have hd3 : 3 ≤ d := by omega
    set k := Nat.clog n d
    have hk_ge2 : 2 ≤ k := by
      rw [← Nat.lt_iff_add_one_le]
      exact (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by simpa using hnd_lt)
    let f : NCPoly F n := ncMonomial (multivarMonoWord n d hn (by omega)) 1
    have hf_hom : IsHomogNCPoly d f := by
      rw [← multivarMonoWord_length n d hn (by omega)]
      exact isHomogNCPoly_ncMonomial _ 1
    refine ⟨f, hf_hom, fun C hWF hHom hcomp => ?_⟩
    have hk_nat : d - k + 1 ≤ (k - 1) * C.nonScalarSize := by
      have h6 := lemma6_homog_muPoly_le k hk_ge2 C hWF hHom hf_hom hcomp
      have hd_le_pow : d ≤ n ^ k := Nat.le_pow_clog (by omega) d
      have hk_le_d : k ≤ d := by
        have := two_mul_clog_pred_le hn hd3; omega
      let σ := deBruijnSeq n k (by omega) (by omega)
      let mcnt := d - k + 1
      let g (a : Fin mcnt) : NCPoly F n :=
        ncMonomial ((σ.drop a.val).take k) 1
      let w (a : Fin mcnt) : List (Fin n) := (σ.drop a.val).take k
      have hind : LinearIndependent F g := by
        refine linearIndependent_of_dualWord g w fun i j => ?_
        dsimp only [g, w]
        rw [ncCoeff_ncMonomial]
        by_cases hij : i = j
        · subst hij; simp
        · have hne : (σ.drop j.val).take k ≠ (σ.drop i.val).take k := by
            intro hl
            have hinj := deBruijnSeq_nonWrapping_inj n k (by omega) (by omega)
              (a := j.val) (b := i.val) (by have := j.isLt; omega) (by have := i.isLt; omega) hl
            exact hij (Fin.ext hinj.symm)
          simp [hij, hne]
      have hsub : ∀ a : Fin mcnt, g a ∈ (polyIntervalSet k d f : Set (NCPoly F n)) := by
        intro a
        unfold polyIntervalSet
        simp only [hk_le_d, ↓reduceIte, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
        refine ⟨a.val, by have := a.isLt; omega, ?_⟩
        dsimp only [f]; unfold multivarMonoWord
        rw [intervalProj_ncMonomial]
        dsimp only [g]
        congr 1
        rw [Nat.add_sub_cancel_left, List.drop_take, List.take_take,
          min_eq_left (by have := a.isLt; omega)]
      have hspan : mcnt ≤ Module.finrank F (polyIntervalSpan k d f) := by
        have hsub_sp : Submodule.span F (Set.range g) ≤ polyIntervalSpan k d f := by
          rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact Submodule.subset_span (hsub a)
        have hfin := polyIntervalSpan_finite k d f
        have hcard := (finrank_span_eq_card hind).symm
        rw [Fintype.card_fin] at hcard
        exact le_trans hcard.le (Submodule.finrank_mono hsub_sp)
      exact le_trans hspan h6
    refine ⟨fun _ => hk_nat, ?_⟩
    have h2lin : 2 * (k - 1) ≤ d := two_mul_clog_pred_le hn hd3
    have h_doub : d ≤ 2 * (d - k + 1) := by omega
    have hnat_le : d ≤ 2 * ((k - 1) * C.nonScalarSize) :=
      le_trans h_doub (Nat.mul_le_mul_left 2 hk_nat)
    have hreal_le : (d : ℝ) ≤ 2 * (((k - 1 : Nat) : ℝ) * (C.nonScalarSize : ℝ)) := by
      exact_mod_cast hnat_le
    have hlt_pow : (n : ℝ) ^ ((k - 1 : Nat) : ℝ) < (d : ℝ) := by
      have h1 : n ^ (k - 1) < d := Nat.pow_pred_clog_lt_self (by omega) (by omega)
      exact_mod_cast h1
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hlog_gt : ((k - 1 : Nat) : ℝ) < Real.logb (n : ℝ) (d : ℝ) :=
      (Real.lt_logb_iff_rpow_lt hn_gt1 (by positivity)).mpr hlt_pow
    have hns_nn : (0 : ℝ) ≤ (C.nonScalarSize : ℝ) := by positivity
    have hstep1 : (d : ℝ) ≤ 2 * Real.logb (n : ℝ) (d : ℝ) * (C.nonScalarSize : ℝ) := by nlinarith
    have hlogb_eq : Real.logb (n : ℝ) (d : ℝ) = Real.log (d : ℝ) / Real.log (n : ℝ) := rfl
    rw [hlogb_eq] at hstep1
    have hmul : (d : ℝ) * Real.log (n : ℝ) ≤ 2 * Real.log (d : ℝ) * (C.nonScalarSize : ℝ) := by
      calc (d : ℝ) * Real.log (n : ℝ)
          ≤ (2 * (Real.log (d : ℝ) / Real.log (n : ℝ)) * (C.nonScalarSize : ℝ)) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hstep1 hlog_n_pos.le
        _ = 2 * Real.log (d : ℝ) * (C.nonScalarSize : ℝ) := by
            field_simp [hlog_n_pos.ne']
    calc (d : ℝ) * (Real.log (n : ℝ) / Real.log (d : ℝ))
        = ((d : ℝ) * Real.log (n : ℝ)) / Real.log (d : ℝ) := by ring
      _ ≤ (2 * Real.log (d : ℝ) * (C.nonScalarSize : ℝ)) / Real.log (d : ℝ) :=
          div_le_div_of_nonneg_right hmul hlog_d_pos.le
      _ = 2 * (C.nonScalarSize : ℝ) := by field_simp [hlog_d_pos.ne']
  · have hdn_eq : d = n := by omega
    subst hdn_eq
    let f : NCPoly F d := ncMonomial (List.finRange d) 1
    have hf_hom : IsHomogNCPoly d f := by
      simpa using isHomogNCPoly_ncMonomial (F := F) (List.finRange d) 1
    refine ⟨f, hf_hom, fun C hWF hHom hcomp => ⟨fun hlt => absurd hlt (Nat.lt_irrefl d), ?_⟩⟩
    have h6 := lemma6_homog_muPoly_le 2 (le_refl 2) C hWF hHom hf_hom hcomp
    simp only [Nat.reduceSub, Nat.one_mul] at h6
    let g (a : Fin (d - 1)) : NCPoly F d :=
      ncMonomial [⟨a.val, by omega⟩, ⟨a.val + 1, by omega⟩] 1
    let w (a : Fin (d - 1)) : List (Fin d) := [⟨a.val, by omega⟩, ⟨a.val + 1, by omega⟩]
    have hind : LinearIndependent F g := by
      refine linearIndependent_of_dualWord g w fun i j => ?_
      dsimp only [g, w]
      rw [ncCoeff_ncMonomial]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : ([⟨j.val, by omega⟩, ⟨j.val + 1, by omega⟩] : List (Fin d)) ≠
            [⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩] := by
          intro heq
          have h1 := List.cons.inj heq
          exact hij (Fin.ext (congrArg Fin.val h1.1).symm)
        simp [hij, hne]
    have hsub : ∀ a : Fin (d - 1), g a ∈ (polyIntervalSet 2 d f : Set (NCPoly F d)) := by
      intro a
      unfold polyIntervalSet
      simp only [hn, ↓reduceIte, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
      refine ⟨a.val, by have := a.isLt; omega, ?_⟩
      dsimp only [f]
      rw [intervalProj_ncMonomial]
      dsimp only [g]
      congr 1
      rw [Nat.add_sub_cancel_left]
      apply List.ext_getElem
      · simp [Nat.min_eq_left (by omega : 2 ≤ d - a.val)]
      · intro k hk1 hk2
        have hk2' : k < 2 := by simpa using hk2
        cases k with
        | zero => simp [List.getElem_take, List.getElem_drop, List.getElem_finRange]
        | succ k =>
            have hk0 : k = 0 := by omega
            subst hk0
            simp [List.getElem_take, List.getElem_drop, List.getElem_finRange]
    have hspan : d - 1 ≤ Module.finrank F (polyIntervalSpan 2 d f) := by
      have hsub_sp : Submodule.span F (Set.range g) ≤ polyIntervalSpan 2 d f := by
        rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩; exact Submodule.subset_span (hsub a)
      have hfin := polyIntervalSpan_finite 2 d f
      have hcard := (finrank_span_eq_card hind).symm
      rw [Fintype.card_fin] at hcard
      exact le_trans hcard.le (Submodule.finrank_mono hsub_sp)
    have hns_lb : d - 1 ≤ C.nonScalarSize := le_trans hspan h6
    have hd_le2 : d ≤ 2 * C.nonScalarSize := by omega
    have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
    have hdiv1 : Real.log (d : ℝ) / Real.log (d : ℝ) = 1 := div_self hlog_pos.ne'
    rw [hdiv1, mul_one]
    exact_mod_cast hd_le2

/-- Base-`n` positional encoding of a word `w : List (Fin n)`. -/
def wordCode (n : Nat) (w : List (Fin n)) : Nat :=
  w.foldl (fun acc a => acc * n + a.val) 0

/-- `wordCode` recurrence on right-appending a symbol `a : Fin n`. -/
theorem wordCode_append_singleton (n : Nat) (w : List (Fin n)) (a : Fin n) :
    wordCode n (w ++ [a]) = wordCode n w * n + a.val := by
  simp [wordCode]

/-- Strict upper bound `wordCode n w < n ^ w.length` whenever `0 < n`. -/
theorem wordCode_lt {n : Nat} (_hn : 0 < n) (w : List (Fin n)) :
    wordCode n w < n ^ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [wordCode]
  | append_singleton w a ih =>
      rw [wordCode_append_singleton, List.length_append, List.length_singleton, Nat.pow_succ]
      have ha : a.val < n := a.isLt
      calc wordCode n w * n + a.val
          < wordCode n w * n + n := by omega
        _ = (wordCode n w + 1) * n := by ring
        _ ≤ n ^ w.length * n := Nat.mul_le_mul_right n ih

/-- Total wire count of stages `1 .. t - 1` in the Remark 10 monomial table. -/
def wordOffset (n t : Nat) : Nat :=
  ∑ s ∈ Finset.Ico 1 t, n ^ s

/-- `wordOffset n 1 = 0`. -/
@[simp] theorem wordOffset_one (n : Nat) : wordOffset n 1 = 0 := by
  simp [wordOffset]

/-- `wordOffset n 2 = n`. -/
@[simp] theorem wordOffset_two (n : Nat) : wordOffset n 2 = n := by
  simp [wordOffset]

/-- Step recurrence `wordOffset n (t + 1) = wordOffset n t + n ^ t` for `1 ≤ t`. -/
theorem wordOffset_succ {n t : Nat} (ht : 1 ≤ t) :
    wordOffset n (t + 1) = wordOffset n t + n ^ t := by
  unfold wordOffset
  rw [Finset.sum_Ico_succ_top ht]

/-- Lower bound `n ≤ wordOffset n t` whenever `2 ≤ t`. -/
private theorem wordOffset_ge_self (n t : Nat) (ht : 2 ≤ t) : n ≤ wordOffset n t := by
  induction t with
  | zero => omega
  | succ t ih =>
      cases t with
      | zero => omega
      | succ r =>
          cases r with
          | zero => simp
          | succ s =>
              rw [wordOffset_succ (by omega : 1 ≤ s + 2)]
              exact le_trans (ih (by omega)) (Nat.le_add_right _ _)

private theorem flatGatesValid_of_forall {F : Type*} {n : Nat} :
    ∀ (k : Nat) (gs : List (NCFlatGate F n)),
      (∀ (j : Nat) (hj : j < gs.length), (gs[j]'hj).valid (k + j) = true) →
      flatGatesValid k gs = true
  | _, [], _ => rfl
  | k, g :: gs, h => by
      simp only [flatGatesValid, Bool.and_eq_true]
      refine ⟨by simpa using h 0 (Nat.zero_lt_succ _), flatGatesValid_of_forall (k + 1) gs fun j hj => ?_⟩
      have h' := h (j + 1) (Nat.succ_lt_succ hj)
      rwa [show k + (j + 1) = k + 1 + j by omega] at h'

/-- Multiplication-only gate sequence computing every nonempty monomial of degree `1 .. k` over
`Fin n`. -/
def monomialTableGates (F : Type*) (n : Nat) : Nat → List (NCFlatGate F n)
  | 0 => (List.finRange n).map NCFlatGate.var
  | 1 => (List.finRange n).map NCFlatGate.var
  | t + 2 =>
      monomialTableGates F n (t + 1) ++
        ((List.range (n ^ (t + 2))).map fun idx =>
          NCFlatGate.mul (wordOffset n (t + 1) + idx / n) (idx % n))

/-- Exact length `wordOffset n (k + 1)` of `monomialTableGates F n k` for `1 ≤ k`. -/
theorem monomialTableGates_length (F : Type*) (n : Nat) {k : Nat} (hk : 1 ≤ k) :
    (monomialTableGates F n k).length = wordOffset n (k + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => simp [monomialTableGates]
      | succ m =>
          rw [monomialTableGates, List.length_append, List.length_map, List.length_range,
            ih (Nat.succ_pos m)]
          exact (wordOffset_succ (by omega : 1 ≤ m + 2)).symm

/-- Exact non-input gate count `∑ t ∈ Ico 2 (k + 1), n ^ t` of `monomialTableGates F n k`. -/
theorem monomialTableGates_nonInputSize (F : Type*) (n : Nat) {k : Nat} (hk : 1 ≤ k) :
    (⟨monomialTableGates F n k⟩ : NCArithDAG F n).nonInputSize =
      ∑ t ∈ Finset.Ico 2 (k + 1), n ^ t := by
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          simp only [NCArithDAG.nonInputSize, monomialTableGates]
          have hf : ∀ g ∈ List.map (NCFlatGate.var (F := F)) (List.finRange n),
              g.isNonInput = false := by
            rintro g hg
            rw [List.mem_map] at hg
            rcases hg with ⟨i, _, rfl⟩
            rfl
          rw [List.filter_eq_nil_iff.mpr (fun g hg => by simp [hf g hg])]
          simp
      | succ m =>
          rw [NCArithDAG.nonInputSize, monomialTableGates, List.filter_append, List.length_append]
          have h1 : ((monomialTableGates F n (m + 1)).filter NCFlatGate.isNonInput).length =
              ∑ t ∈ Finset.Ico 2 (m + 2), n ^ t := ih (Nat.succ_pos m)
          have h2 : (((List.range (n ^ (m + 2))).map fun idx =>
              (NCFlatGate.mul (wordOffset n (m + 1) + idx / n) (idx % n) : NCFlatGate F n)).filter
              NCFlatGate.isNonInput).length = n ^ (m + 2) := by
            rw [List.filter_eq_self.mpr (by
              intro g hg
              rw [List.mem_map] at hg
              rcases hg with ⟨idx, _, rfl⟩
              rfl),
              List.length_map, List.length_range]
          rw [h1, h2, ← Finset.sum_Ico_succ_top (by omega : 2 ≤ m + 2)]

/-- `⟨monomialTableGates F n k⟩` is well-formed for every `1 ≤ k` and `0 < n`. -/
theorem monomialTableGates_wellFormed (F : Type*) {n : Nat} (hn : 0 < n) {k : Nat} (hk : 1 ≤ k) :
    (⟨monomialTableGates F n k⟩ : NCArithDAG F n).WellFormed = true := by
  unfold NCArithDAG.WellFormed
  induction k with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          refine flatGatesValid_of_forall 0 _ fun j hj => ?_
          simp only [monomialTableGates, List.length_map, List.length_finRange] at hj
          simp only [monomialTableGates, List.getElem_map, List.getElem_finRange]
          rfl
      | succ m =>
          have ih' := ih (Nat.succ_pos m)
          rw [monomialTableGates, flatGatesValid_append, ih', Bool.true_and]
          rw [monomialTableGates_length F n (Nat.succ_pos m), Nat.zero_add]
          refine flatGatesValid_of_forall _ _ fun j hj => ?_
          simp only [List.length_map, List.length_range] at hj
          simp only [List.getElem_map, List.getElem_range, NCFlatGate.valid, Bool.and_eq_true,
            decide_eq_true_eq]
          have hdiv : j / n < n ^ (m + 1) :=
            (Nat.div_lt_iff_lt_mul hn).mpr (by rw [← Nat.pow_succ]; exact hj)
          have hmod : j % n < n := Nat.mod_lt j hn
          have hwo1 : wordOffset n (m + 1) + n ^ (m + 1) = wordOffset n (m + 2) :=
            (wordOffset_succ (by omega)).symm
          have hn_le : n ≤ wordOffset n (m + 2) := wordOffset_ge_self n (m + 2) (by omega)
          have hle_wo : wordOffset n (m + 2) ≤ wordOffset n (m + 3) := by
            rw [wordOffset_succ (by omega : 1 ≤ m + 2)]
            exact Nat.le_add_right _ _
          show (wordOffset n (m + 1) + j / n < wordOffset n (m + 2) + j) ∧
              j % n < wordOffset n (m + 2) + j
          omega

/-- Every gate in `monomialTableGates F n k` computes a homogeneous polynomial. -/
theorem monomialTableGates_isHomog {F : Type*} [Field F] {n : Nat} (hn : 0 < n) {k : Nat} (hk : 1 ≤ k) :
    (⟨monomialTableGates F n k⟩ : NCArithDAG F n).IsHomogCircuit := by
  have hWF := monomialTableGates_wellFormed F hn hk
  intro v hv
  induction v using Nat.strong_induction_on with
  | h v ih =>
      have hnot_ca : ∀ t, 1 ≤ t → ∀ u < (monomialTableGates F n t).length,
          (∃ i, (monomialTableGates F n t)[u]? = some (.var i)) ∨
          (∃ a b, (monomialTableGates F n t)[u]? = some (.mul a b)) := by
        intro t ht
        induction t with
        | zero => omega
        | succ t ih_t =>
            cases t with
            | zero =>
                intro u hu
                simp only [monomialTableGates, List.length_map, List.length_finRange] at hu
                refine Or.inl ⟨⟨u, hu⟩, ?_⟩
                simp [monomialTableGates, hu]
            | succ m =>
                intro u hu
                rw [monomialTableGates, List.length_append] at hu
                by_cases hu1 : u < (monomialTableGates F n (m + 1)).length
                · simp only [monomialTableGates, List.getElem?_append_left hu1]
                  exact ih_t (Nat.succ_pos m) u hu1
                · have hu2 : u - (monomialTableGates F n (m + 1)).length < n ^ (m + 2) := by
                    simp only [List.length_map, List.length_range] at hu; omega
                  refine Or.inr ⟨wordOffset n (m + 1) + (u - (monomialTableGates F n (m + 1)).length) / n,
                    (u - (monomialTableGates F n (m + 1)).length) % n, ?_⟩
                  rw [monomialTableGates, List.getElem?_append_right (by omega)]
                  simp [hu2]
      rcases hnot_ca k hk v hv with ⟨i, hi⟩ | ⟨a, b, hab⟩
      · rw [(⟨monomialTableGates F n k⟩ : NCArithDAG F n).evalWire_var i hi]
        exact ⟨1, (isWHomogDeg_ones_iff 1 (ncVar F i)).mpr (isHomogNCPoly_ncMonomial [i] 1)⟩
      · have hva := flatGatesValid_at (monomialTableGates F n k) 0 v hWF hv (.mul a b) hab
        simp only [NCFlatGate.valid, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq] at hva
        obtain ⟨da, hda⟩ := ih a hva.1 (Nat.lt_trans hva.1 hv)
        obtain ⟨db, hdb⟩ := ih b hva.2 (Nat.lt_trans hva.2 hv)
        rw [(⟨monomialTableGates F n k⟩ : NCArithDAG F n).evalWire_mul hWF hab]
        exact ⟨da + db, isWHomogDeg_mul hda hdb⟩

/-- Correctness of `monomialTableGates F n k`: every word `w` of length `1 ≤ w.length ≤ k` is
computed at wire `wordOffset n w.length + wordCode n w`. -/
theorem monomialTableGates_eval {F : Type*} [Field F] {n : Nat} (hn : 0 < n) :
    ∀ k : Nat, 1 ≤ k → ∀ w : List (Fin n), 1 ≤ w.length → w.length ≤ k →
      (⟨monomialTableGates F n k⟩ : NCArithDAG F n).evalWire (wordOffset n w.length + wordCode n w) =
        ncMonomial w 1 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      intro w hw1 hwk
      cases k with
      | zero =>
          have hw_eq1 : w.length = 1 := by omega
          rcases List.length_eq_one_iff.mp hw_eq1 with ⟨a, rfl⟩
          simp only [List.length_singleton, wordOffset_one, Nat.zero_add, wordCode,
            List.foldl_cons, List.foldl_nil, Nat.zero_mul]
          have hg : (monomialTableGates F n 1)[a.val]? = some (.var a) := by
            simp [monomialTableGates, a.isLt]
          rw [(⟨monomialTableGates F n 1⟩ : NCArithDAG F n).evalWire_var a hg]
          rfl
      | succ m =>
          have hk1 : 1 ≤ m + 1 := Nat.succ_pos m
          by_cases hle : w.length ≤ m + 1
          · have hlt_pref : wordOffset n w.length + wordCode n w <
                (monomialTableGates F n (m + 1)).length := by
              have hlen1 : (monomialTableGates F n (m + 1)).length = wordOffset n (m + 2) :=
                monomialTableGates_length F n hk1
              rw [hlen1]
              have hcode := wordCode_lt hn w
              have hwo := wordOffset_succ (n := n) hw1
              have hmono : wordOffset n (w.length + 1) ≤ wordOffset n (m + 2) := by
                unfold wordOffset
                exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))
              omega
            rw [monomialTableGates, NCArithDAG.evalWire_append_left _ _ hlt_pref]
            exact ih hk1 w hw1 hle
          · have hlen_eq : w.length = m + 2 := by omega
            have hne : w ≠ [] := by intro h; subst h; simp at hlen_eq
            let w0 := w.dropLast
            let a := w.getLast hne
            have hw_split : w0 ++ [a] = w := List.dropLast_append_getLast hne
            have hw0_len : w0.length = m + 1 := by
              have hcat := congrArg List.length hw_split
              simp only [List.length_append, List.length_singleton] at hcat
              omega
            have hcode_w : wordCode n w = wordCode n w0 * n + a.val := by
              rw [← hw_split, wordCode_append_singleton]
            have hcode_lt : wordCode n w < n ^ (m + 2) := hlen_eq ▸ wordCode_lt hn w
            have hdiv : wordCode n w / n = wordCode n w0 := by
              rw [hcode_w, Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt a.isLt,
                Nat.zero_add]
            have hmod : wordCode n w % n = a.val := by
              rw [hcode_w, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a.isLt]
            have hWF := monomialTableGates_wellFormed F hn (by omega : 1 ≤ m + 2)
            have hlen1 : (monomialTableGates F n (m + 1)).length = wordOffset n (m + 2) :=
              monomialTableGates_length F n hk1
            have hg : (monomialTableGates F n (m + 2))[wordOffset n (m + 2) + wordCode n w]? =
                some (.mul (wordOffset n (m + 1) + wordCode n w0) a.val) := by
              rw [monomialTableGates, List.getElem?_append_right (by rw [hlen1]; exact Nat.le_add_right _ _)]
              rw [hlen1, Nat.add_sub_cancel_left]
              simp only [List.getElem?_map, List.getElem?_range, hcode_lt, Option.map_some, hdiv, hmod]
            rw [hlen_eq, (⟨monomialTableGates F n (m + 2)⟩ : NCArithDAG F n).evalWire_mul hWF hg]
            have hw0_lt_pref : wordOffset n (m + 1) + wordCode n w0 <
                (monomialTableGates F n (m + 1)).length := by
              rw [hlen1]
              have hc0 := wordCode_lt hn w0
              rw [hw0_len] at hc0
              rw [wordOffset_succ (by omega : 1 ≤ m + 1)]
              omega
            have hev_a : (⟨monomialTableGates F n (m + 2)⟩ : NCArithDAG F n).evalWire a.val =
                ncVar F a := by
              have hga : (monomialTableGates F n (m + 2))[a.val]? = some (.var a) := by
                have hga0 : ∀ t (ht : 1 ≤ t),
                    (monomialTableGates F n t)[a.val]? = some (.var a) := by
                  intro t ht
                  induction t with
                  | zero => omega
                  | succ t iht =>
                      cases t with
                      | zero => simp [monomialTableGates, a.isLt]
                      | succ r =>
                          have ha_r : a.val < (monomialTableGates F n (r + 1)).length := by
                            have hlenr : (monomialTableGates F n (r + 1)).length =
                                wordOffset n (r + 2) := monomialTableGates_length F n (Nat.succ_pos r)
                            rw [hlenr]
                            have hn_le : n ≤ wordOffset n (r + 2) :=
                              wordOffset_ge_self n (r + 2) (by omega)
                            omega
                          rw [monomialTableGates, List.getElem?_append_left ha_r]
                          exact iht (Nat.succ_pos r)
                exact hga0 (m + 2) (by omega)
              exact (⟨monomialTableGates F n (m + 2)⟩ : NCArithDAG F n).evalWire_var a hga
            dsimp only [monomialTableGates] at hev_a
            rw [monomialTableGates, NCArithDAG.evalWire_append_left _ _ hw0_lt_pref, hev_a]
            have hw0_ev := ih hk1 w0 (by omega) (by omega)
            rw [hw0_len] at hw0_ev
            rw [hw0_ev]
            change ncMonomial w0 (1 : F) * ncMonomial [a] 1 = ncMonomial w 1
            rw [ncMonomial_mul_ncMonomial, one_mul, hw_split]

/-- Extend a DAG `D` containing a length-`≤ k` monomial lookup table by chaining chunks of size
`k` for any nonempty word `β`, adding at most `(β.length - 1) / k` multiplication gates. -/
theorem chain_monomial_chunks {F : Type*} [Field F] {n : Nat} (k : Nat) (hk : 1 ≤ k)
    (D0 : NCArithDAG F n) (hWF0 : D0.WellFormed = true) (hHom0 : D0.IsHomogCircuit)
    (htab : ∀ u : List (Fin n), 1 ≤ u.length → u.length ≤ k →
      ∃ v < D0.gates.length, D0.evalWire v = ncMonomial u 1) :
    ∀ m : Nat, ∀ β : List (Fin n), β.length = m → 1 ≤ β.length →
      ∃ (extra : List (NCFlatGate F n)) (vout : Nat),
        let D := (⟨D0.gates ++ extra⟩ : NCArithDAG F n)
        D.WellFormed = true ∧ D.IsHomogCircuit ∧ vout < D.gates.length ∧
        (extra.filter NCFlatGate.isNonInput).length ≤ (β.length - 1) / k ∧
        D.evalWire vout = ncMonomial β 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro β hm hb1
      by_cases hle : β.length ≤ k
      · obtain ⟨v, hv, hev⟩ := htab β hb1 hle
        exact ⟨[], v, by simpa using hWF0, by simpa using hHom0, by simpa using hv, by simp,
          by simpa using hev⟩
      · let head := β.take k
        let tail := β.drop k
        have hhead_len : head.length = k := by simp [head]; omega
        have htail_len : tail.length = m - k := by simp [tail, hm]
        have htail_pos : 1 ≤ tail.length := by omega
        have htail_lt : tail.length < m := by omega
        obtain ⟨extra1, vtail, hWF1, hHom1, hvtail_lt, hcnt1, hev1⟩ :=
          ih tail.length htail_lt tail rfl htail_pos
        let D1 : NCArithDAG F n := ⟨D0.gates ++ extra1⟩
        change vtail < D1.gates.length at hvtail_lt
        obtain ⟨vhead, hvhead_lt, hev_head0⟩ := htab head (by omega) (by omega)
        have hvhead_lt1 : vhead < D1.gates.length := by simp [D1]; omega
        have hev_head1 : D1.evalWire vhead = ncMonomial head 1 := by
          simpa [D1, NCArithDAG.evalWire_append_left D0.gates extra1 hvhead_lt] using hev_head0
        let gateMul : NCFlatGate F n := .mul vhead vtail
        let extra2 := extra1 ++ [gateMul]
        let D2 : NCArithDAG F n := ⟨D0.gates ++ extra2⟩
        have hD2_eq : D2 = ⟨D1.gates ++ [gateMul]⟩ := by simp [D2, D1, extra2, List.append_assoc]
        have hWF2 : D2.WellFormed = true := by
          rw [hD2_eq]
          unfold NCArithDAG.WellFormed at hWF1 ⊢
          rw [flatGatesValid_append, hWF1, Bool.true_and, Nat.zero_add]
          simp [flatGatesValid, NCFlatGate.valid, hvhead_lt1, hvtail_lt, gateMul]
        have hHom2 : D2.IsHomogCircuit := by
          intro v hv
          rw [hD2_eq] at hv ⊢
          simp only [List.length_append, List.length_singleton] at hv
          by_cases hv1 : v < D1.gates.length
          · rw [NCArithDAG.evalWire_append_left D1.gates [gateMul] hv1]
            exact hHom1 v hv1
          · have hveq : v = D1.gates.length := by omega
            subst hveq
            have hg : (⟨D1.gates ++ [gateMul]⟩ : NCArithDAG F n).gates[D1.gates.length]? =
                some gateMul := by simp
            rw [(⟨D1.gates ++ [gateMul]⟩ : NCArithDAG F n).evalWire_mul
              (hD2_eq ▸ hWF2) hg]
            have ha := hHom1 vhead hvhead_lt1
            have hb := hHom1 vtail hvtail_lt
            rw [NCArithDAG.evalWire_append_left D1.gates [gateMul] hvhead_lt1,
              NCArithDAG.evalWire_append_left D1.gates [gateMul] hvtail_lt]
            obtain ⟨d1, hd1⟩ := ha
            obtain ⟨d2, hd2⟩ := hb
            exact ⟨d1 + d2, isWHomogDeg_mul hd1 hd2⟩
        refine ⟨extra2, D1.gates.length, hWF2, hHom2, ?_, ?_, ?_⟩
        · change D1.gates.length < D2.gates.length
          rw [hD2_eq]; simp
        · dsimp only [extra2]
          rw [List.filter_append, List.length_append]
          have hf1 : ([gateMul].filter NCFlatGate.isNonInput).length = 1 := by rfl
          have hdiv_step : (tail.length - 1) / k + 1 = (β.length - 1) / k := by
            have h1 : β.length - 1 = k + (tail.length - 1) := by omega
            rw [h1, Nat.add_div_left _ hk, Nat.add_comm]
          omega
        · change D2.evalWire D1.gates.length = ncMonomial β 1
          rw [hD2_eq]
          have hg : (⟨D1.gates ++ [gateMul]⟩ : NCArithDAG F n).gates[D1.gates.length]? =
              some gateMul := by simp
          rw [(⟨D1.gates ++ [gateMul]⟩ : NCArithDAG F n).evalWire_mul (hD2_eq ▸ hWF2) hg,
            NCArithDAG.evalWire_append_left D1.gates [gateMul] hvhead_lt1,
            NCArithDAG.evalWire_append_left D1.gates [gateMul] hvtail_lt,
            hev_head1, hev1, ncMonomial_mul_ncMonomial, one_mul, List.take_append_drop]

/-- **CH '23 Remark 10 Upper Bound (`remark10_monomial_ub`):**
Every word `α : List (Fin n)` of degree `d = α.length ≥ 2` over `n ≥ 2` variables can be computed by
a homogeneous multiplication-only `NCArithDAG F n` of size at most
`(∑ t ∈ Finset.Ico 2 (k + 1), n ^ t) + α.length / k` for any parameter `1 ≤ k`, and in particular
with `(C.nonInputSize : ℝ) ≤ 6 * (α.length : ℝ) / Real.logb (n : ℝ) (α.length : ℝ)`
(`O(d log n / log d)`). -/
theorem remark10_monomial_ub {F : Type*} [Field F] {n : Nat} (hn : 2 ≤ n)
    (α : List (Fin n)) (hd : 2 ≤ α.length) :
    (∀ k : Nat, 1 ≤ k → ∃ C : NCArithDAG F n,
      C.WellFormed = true ∧ C.IsHomogCircuit ∧
      C.nonInputSize ≤ (∑ t ∈ Finset.Ico 2 (k + 1), n ^ t) + α.length / k ∧
      C.Computes (ncMonomial α 1)) ∧
    (∃ C : NCArithDAG F n,
      C.WellFormed = true ∧ C.IsHomogCircuit ∧
      (C.nonInputSize : ℝ) ≤ 6 * (α.length : ℝ) / Real.logb (n : ℝ) (α.length : ℝ) ∧
      C.Computes (ncMonomial α 1)) := by
  have hparam : ∀ k : Nat, 1 ≤ k → ∃ C : NCArithDAG F n,
      C.WellFormed = true ∧ C.IsHomogCircuit ∧
      C.nonInputSize ≤ (∑ t ∈ Finset.Ico 2 (k + 1), n ^ t) + α.length / k ∧
      C.Computes (ncMonomial α 1) := by
    intro k hk
    let D0 : NCArithDAG F n := ⟨monomialTableGates F n k⟩
    have hWF0 := monomialTableGates_wellFormed F (by omega : 0 < n) hk
    have hHom0 := monomialTableGates_isHomog (F := F) (by omega : 0 < n) hk
    have htab : ∀ u : List (Fin n), 1 ≤ u.length → u.length ≤ k →
        ∃ v < D0.gates.length, D0.evalWire v = ncMonomial u 1 := by
      intro u hu1 huk
      refine ⟨wordOffset n u.length + wordCode n u, ?_,
        monomialTableGates_eval (by omega : 0 < n) k hk u hu1 huk⟩
      dsimp only [D0]
      rw [monomialTableGates_length F n hk]
      have hcode := wordCode_lt (by omega : 0 < n) u
      have hwo := wordOffset_succ (n := n) hu1
      have hmono : wordOffset n (u.length + 1) ≤ wordOffset n (k + 1) := by
        unfold wordOffset; exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))
      omega
    obtain ⟨extra, vout, hWF, hHom, hvout_lt, hcnt, hev⟩ :=
      chain_monomial_chunks k hk D0 hWF0 hHom0 htab α.length α rfl (by omega)
    refine ⟨⟨D0.gates ++ extra⟩, hWF, hHom, ?_, ⟨vout, hvout_lt, hev⟩⟩
    have hni0 : D0.nonInputSize = ∑ t ∈ Finset.Ico 2 (k + 1), n ^ t :=
      monomialTableGates_nonInputSize F n hk
    have hni : (⟨D0.gates ++ extra⟩ : NCArithDAG F n).nonInputSize =
        D0.nonInputSize + (extra.filter NCFlatGate.isNonInput).length := by
      simp [NCArithDAG.nonInputSize, D0, List.filter_append]
    have hdiv : (α.length - 1) / k ≤ α.length / k := Nat.div_le_div_right (Nat.sub_le _ 1)
    rw [hni, hni0]
    omega
  refine ⟨hparam, ?_⟩
  set d := α.length
  set m := Nat.log n d
  set k := max 1 (m / 2)
  have hk_pos : 1 ≤ k := le_max_left 1 (m / 2)
  obtain ⟨C, hWF, hHom, hsz, hcomp⟩ := hparam k hk_pos
  refine ⟨C, hWF, hHom, ?_, hcomp⟩
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_pos : 0 < Real.logb (n : ℝ) (d : ℝ) :=
    Real.logb_pos hn_gt1 (by exact_mod_cast (by omega : 1 < d))
  have hlt_pow : d < n ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) d
  have hlog_lt : Real.logb (n : ℝ) (d : ℝ) < ((m + 1 : Nat) : ℝ) :=
    (Real.logb_lt_iff_lt_rpow hn_gt1 (by positivity)).mpr (by exact_mod_cast hlt_pow)
  have hsum_le : ∀ r : Nat, (∑ t ∈ Finset.Ico 2 (r + 1), n ^ t) ≤ 2 * n ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
        cases r with
        | zero => simp
        | succ q =>
            rw [Finset.sum_Ico_succ_top (by omega)]
            have hpow : n ^ (q + 2) = n * n ^ (q + 1) := Nat.pow_succ'
            have h2n : 2 + n ≤ 2 * n := by omega
            have hmul : (2 + n) * n ^ (q + 1) ≤ (2 * n) * n ^ (q + 1) :=
              Nat.mul_le_mul_right _ h2n
            nlinarith
  have hnat_bound : C.nonInputSize * (m + 1) ≤ 6 * d := by
    by_cases hm3 : m ≤ 3
    · have hk1 : k = 1 := by simp [k]; omega
      rw [hk1] at hsz
      simp only [Finset.Ico_self, Finset.sum_empty, Nat.div_one, Nat.zero_add] at hsz
      have hmul : C.nonInputSize * (m + 1) ≤ d * 4 := Nat.mul_le_mul hsz (by omega)
      omega
    · have hm4 : 4 ≤ m := by omega
      have hk_eq : k = m / 2 := by simp [k]; omega
      have htable : (∑ t ∈ Finset.Ico 2 (k + 1), n ^ t) ≤ 2 * n ^ k := hsum_le k
      have hpow_m : n ^ m ≤ d := Nat.pow_log_le_self n (by omega)
      have hsplit_pow : n ^ k * n ^ (m - k) = n ^ m := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega : k ≤ m)]
      have h2_pow : 2 ^ (m - k) ≤ n ^ (m - k) := Nat.pow_le_pow_left hn (m - k)
      have hrem : 2 * (m + 1) ≤ 3 * 2 ^ (m - k) := by
        have hmk_val : m - k = (m + 1) / 2 := by rw [hk_eq]; omega
        rw [hmk_val]
        have hind_p : ∀ r : Nat, 4 ≤ r → 2 * (r + 1) ≤ 3 * 2 ^ ((r + 1) / 2) := by
          intro r hr
          induction r using Nat.strong_induction_on with
          | h r ihr =>
              by_cases hr5 : r ≤ 5
              · interval_cases r <;> decide
              · have hIH := ihr (r - 2) (by omega) (by omega)
                have hdiv2 : (r + 1) / 2 = (r - 2 + 1) / 2 + 1 := by omega
                rw [hdiv2, Nat.pow_succ]
                omega
        exact hind_p m hm4
      have hpart1 : (∑ t ∈ Finset.Ico 2 (k + 1), n ^ t) * (m + 1) ≤ 3 * d := by
        calc (∑ t ∈ Finset.Ico 2 (k + 1), n ^ t) * (m + 1)
            ≤ (2 * n ^ k) * (m + 1) := Nat.mul_le_mul_right (m + 1) htable
          _ = n ^ k * (2 * (m + 1)) := by ring
          _ ≤ n ^ k * (3 * 2 ^ (m - k)) := Nat.mul_le_mul_left _ hrem
          _ ≤ n ^ k * (3 * n ^ (m - k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 3 h2_pow)
          _ = 3 * (n ^ k * n ^ (m - k)) := by ring
          _ = 3 * n ^ m := by rw [hsplit_pow]
          _ ≤ 3 * d := Nat.mul_le_mul_left 3 hpow_m
      have hm_3k : m + 1 ≤ 3 * k := by rw [hk_eq]; omega
      have hpart2 : (d / k) * (m + 1) ≤ 3 * d := by
        calc (d / k) * (m + 1) ≤ (d / k) * (3 * k) := Nat.mul_le_mul_left _ hm_3k
          _ = 3 * (k * (d / k)) := by ring
          _ ≤ 3 * d := Nat.mul_le_mul_left 3 (Nat.mul_div_le d k)
      calc C.nonInputSize * (m + 1)
          ≤ ((∑ t ∈ Finset.Ico 2 (k + 1), n ^ t) + d / k) * (m + 1) :=
            Nat.mul_le_mul_right _ hsz
        _ = (∑ t ∈ Finset.Ico 2 (k + 1), n ^ t) * (m + 1) + (d / k) * (m + 1) := by ring
        _ ≤ 3 * d + 3 * d := Nat.add_le_add hpart1 hpart2
        _ = 6 * d := by ring
  have hreal_bound : (C.nonInputSize : ℝ) * Real.logb (n : ℝ) (d : ℝ) ≤ 6 * (d : ℝ) := by
    have h1 : (C.nonInputSize : ℝ) * ((m + 1 : Nat) : ℝ) ≤ 6 * (d : ℝ) := by
      exact_mod_cast hnat_bound
    have h2 : (C.nonInputSize : ℝ) * Real.logb (n : ℝ) (d : ℝ) ≤
        (C.nonInputSize : ℝ) * ((m + 1 : Nat) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog_lt.le (by positivity)
    exact le_trans h2 h1
  exact (le_div_iff₀ hlog_pos).mpr hreal_bound

/-- Explicit homogeneous degree-`2` polynomial `OS_n^2 = ∑_{i < j} x_i x_j` from CH '23 Remark 13
and Theorem 2 (`d = 2`). -/
noncomputable def orderedSym2 (F : Type*) [Semiring F] (n : Nat) : NCPoly F n :=
  ∑ i : Fin n, ∑ j : Fin n, if i.val < j.val then ncVar F i * ncVar F j else 0

/-- `orderedSym2 F n` is homogeneous of degree `2`. -/
theorem orderedSym2_isHomog (F : Type*) [Semiring F] (n : Nat) :
    IsHomogNCPoly 2 (orderedSym2 F n) := by
  refine isHomogNCPoly_sum _ _ fun i _ => isHomogNCPoly_sum _ _ fun j _ => ?_
  split_ifs
  · exact isHomogNCPoly_mul (isHomogNCPoly_ncMonomial [i] 1) (isHomogNCPoly_ncMonomial [j] 1)
  · exact isHomogNCPoly_zero 2

/-- First-position derivative of `orderedSym2 F n`: `∂_u (OS_n^2) = ∑_{j > u} x_j`. -/
theorem firstDeriv_orderedSym2 {F : Type*} [Semiring F] (n : Nat) (u : Fin n) :
    firstDeriv u (orderedSym2 F n) =
      ∑ j : Fin n, if u.val < j.val then ncVar F j else 0 := by
  unfold orderedSym2
  simp_rw [firstDeriv_finset_sum]
  rw [Finset.sum_eq_single u]
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : u.val < j.val
    · simp only [hlt, ↓reduceIte]
      change firstDeriv u (ncMonomial [u] 1 * ncMonomial [j] 1) = ncMonomial [j] 1
      rw [ncMonomial_mul_ncMonomial, one_mul, List.singleton_append, firstDeriv_ncMonomial]
      simp
    · simp [hlt]
  · intro i _ hi
    apply Finset.sum_eq_zero; intro j _
    by_cases hlt : i.val < j.val
    · simp only [hlt, ↓reduceIte]
      change firstDeriv u (ncMonomial [i] 1 * ncMonomial [j] 1) = 0
      rw [ncMonomial_mul_ncMonomial, one_mul, List.singleton_append, firstDeriv_ncMonomial]
      simp [hi]
    · simp [hlt]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **CH '23 Remark 13 & Theorem 2 (`d = 2`, `[CH23-E3]`):**
Over any field `F` and `n ≥ 2`, `orderedSym2 F n` requires `n - 1 ≤ C.nonScalarSize`. -/
theorem orderedSym2_nonScalarSize_lb {F : Type*} [Field F] {n : Nat} (hn : 2 ≤ n)
    (C : NCArithDAG F n) (hWF : C.WellFormed = true) (hHom : C.IsHomogCircuit)
    (hcomp : C.Computes (orderedSym2 F n)) :
    n - 1 ≤ C.nonScalarSize := by
  have hdeg2 := homog_deg2_nonScalarSize_ge_firstDeriv_finrank C hWF hHom
    (orderedSym2_isHomog F n) hcomp
  let g (i : Fin (n - 1)) : NCPoly F n := firstDeriv ⟨i.val, by omega⟩ (orderedSym2 F n)
  let w (i : Fin (n - 1)) : List (Fin n) := [⟨i.val + 1, by omega⟩]
  have hind : LinearIndependent F g := by
    refine linearIndependent_of_triangularWord g w ?_ ?_
    · intro i
      dsimp only [g, w]
      rw [firstDeriv_orderedSym2, ncCoeff_sum]
      rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · simp [ncCoeff_ncVar]
      · intro j _ hj
        split_ifs with hlt
        · rw [ncCoeff_ncVar]
          exact ite_eq_right_iff.mpr fun heq => absurd (Fin.ext (congrArg Fin.val (List.cons.inj heq).1).symm) hj
        · exact ncCoeff_zero _
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i j hij
      dsimp only [g, w]
      rw [firstDeriv_orderedSym2, ncCoeff_sum]
      apply Finset.sum_eq_zero; intro v _
      split_ifs with hlt
      · dsimp only at hlt
        rw [ncCoeff_ncVar]
        exact ite_eq_right_iff.mpr fun heq => by
          have hv : v.val = i.val + 1 := (congrArg Fin.val (List.cons.inj heq).1).symm
          change i.val < j.val at hij
          omega
      · exact ncCoeff_zero _
  have hle : n - 1 ≤ Module.finrank F ↥(Submodule.span F (Set.range fun k : Fin n =>
      firstDeriv k (orderedSym2 F n))) := by
    have hsub : Submodule.span F (Set.range g) ≤
        Submodule.span F (Set.range fun k : Fin n => firstDeriv k (orderedSym2 F n)) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨⟨i.val, by omega⟩, rfl⟩
    have hfin : Module.Finite F ↥(Submodule.span F (Set.range fun k : Fin n =>
        firstDeriv k (orderedSym2 F n))) := Module.Finite.span_of_finite F (Set.finite_range _)
    have hcard := (finrank_span_eq_card hind).symm
    rw [Fintype.card_fin] at hcard
    exact le_trans hcard.le (Submodule.finrank_mono hsub)
  exact le_trans hle hdeg2

/-- Hard explicit degree-`d` polynomial from CH '23 Theorem 2 for `n ≥ 2` and `d ≥ 3`:
`∑_{i=0}^{n-1} x_i · α_i`, where `α_0, …, α_{n-1}` are consecutive `(d - 1)`-blocks of an order-`k`
De Bruijn sequence over `[n]` with `k = 1 + ⌈log_n (d - 1)⌉`. -/
noncomputable def multivarDeBruijnPoly (F : Type*) [Semiring F] (n d : Nat)
    (hn : 2 ≤ n) (_hd : 3 ≤ d) : NCPoly F n :=
  let k := 1 + Nat.clog n (d - 1)
  let σ := deBruijnSeq n k (by omega) (by omega)
  ∑ i : Fin n, ncVar F i * ncMonomial ((σ.drop (i.val * (d - 1))).take (d - 1)) 1

/-- `multivarDeBruijnPoly F n d hn hd` is homogeneous of degree `d`. -/
theorem multivarDeBruijnPoly_isHomog (F : Type*) [Semiring F] (n d : Nat)
    (hn : 2 ≤ n) (hd : 3 ≤ d) :
    IsHomogNCPoly d (multivarDeBruijnPoly F n d hn hd) := by
  refine isHomogNCPoly_sum _ _ fun i _ => ?_
  have h1 : IsHomogNCPoly 1 (ncVar F i : NCPoly F n) := isHomogNCPoly_ncMonomial [i] 1
  have hle_pow : d - 1 ≤ n ^ Nat.clog n (d - 1) := Nat.le_pow_clog (by omega) (d - 1)
  have hk_pow : n * (d - 1) ≤ n ^ (1 + Nat.clog n (d - 1)) := by
    rw [Nat.pow_add, Nat.pow_one]
    exact Nat.mul_le_mul_left n hle_pow
  have hσ_len : (deBruijnSeq n (1 + Nat.clog n (d - 1)) (by omega) (by omega)).length =
      n ^ (1 + Nat.clog n (d - 1)) := deBruijnSeq_length _ _ _ _
  have htake_len : (((deBruijnSeq n (1 + Nat.clog n (d - 1)) (by omega) (by omega)).drop
      (i.val * (d - 1))).take (d - 1)).length = d - 1 := by
    rw [List.length_take, List.length_drop, hσ_len, min_eq_left]
    have hi := i.isLt
    have hmul : i.val * (d - 1) + (d - 1) ≤ n * (d - 1) := by
      calc i.val * (d - 1) + (d - 1) = (i.val + 1) * (d - 1) := by ring
        _ ≤ n * (d - 1) := Nat.mul_le_mul_right _ hi
    omega
  have h2 : IsHomogNCPoly (d - 1) (ncMonomial
      (((deBruijnSeq n (1 + Nat.clog n (d - 1)) (by omega) (by omega)).drop
        (i.val * (d - 1))).take (d - 1)) (1 : F)) := by
    have hh := isHomogNCPoly_ncMonomial
      (((deBruijnSeq n (1 + Nat.clog n (d - 1)) (by omega) (by omega)).drop
        (i.val * (d - 1))).take (d - 1)) (1 : F)
    rwa [htake_len] at hh
  simpa [show 1 + (d - 1) = d by omega] using isHomogNCPoly_mul h1 h2

/-- First-position derivative of `multivarDeBruijnPoly F n d hn hd` equals the `(d - 1)`-block
monomial `α_u`. -/
theorem firstDeriv_multivarDeBruijnPoly {F : Type*} [Semiring F] (n d : Nat)
    (hn : 2 ≤ n) (hd : 3 ≤ d) (u : Fin n) :
    firstDeriv u (multivarDeBruijnPoly F n d hn hd) =
      ncMonomial
        (((deBruijnSeq n (1 + Nat.clog n (d - 1)) (by omega) (by omega)).drop
          (u.val * (d - 1))).take (d - 1)) 1 := by
  unfold multivarDeBruijnPoly
  rw [firstDeriv_finset_sum, Finset.sum_eq_single u]
  · change firstDeriv u (ncMonomial [u] 1 * ncMonomial _ 1) = _
    rw [ncMonomial_mul_ncMonomial, one_mul, List.singleton_append, firstDeriv_ncMonomial]
    simp
  · intro i _ hi
    change firstDeriv u (ncMonomial [i] 1 * ncMonomial _ 1) = 0
    rw [ncMonomial_mul_ncMonomial, one_mul, List.singleton_append, firstDeriv_ncMonomial]
    simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper isolating the `muFamily` linear-independence bound over an abstract injective-window
sequence `σ` so `deBruijnSeq` is never unfolded during `isDefEq`. -/
private theorem thm2_interval_span_aux {F : Type*} [Field F] {n d k C_ns : Nat}
    (hk2 : 2 ≤ k) (hkd : k ≤ d - 1) (_hn : 2 ≤ n) (hd3 : 3 ≤ d)
    (σ : List (Fin n)) (hσ_len : σ.length = n ^ k) (hk_pow : n * (d - 1) ≤ n ^ k)
    (hσ_inj : ∀ a b, a + k ≤ n ^ k → b + k ≤ n ^ k → (σ.drop a).take k = (σ.drop b).take k → a = b)
    (C' : NCArithDAG F n) (hWF' : C'.WellFormed = true) (hHom' : C'.IsHomogCircuit)
    (hns' : C'.nonScalarSize ≤ 2 * C_ns)
    (hcomp_α : ∀ i : Fin n, C'.Computes (ncMonomial ((σ.drop (i.val * (d - 1))).take (d - 1)) 1)) :
    n * (d - k) ≤ 2 * (k - 1) * C_ns := by
  let αWord (i : Fin n) : List (Fin n) := (σ.drop (i.val * (d - 1))).take (d - 1)
  let α (i : Fin n) : NCPoly F n := ncMonomial (αWord i) 1
  have hα_len : ∀ i : Fin n, (αWord i).length = d - 1 := by
    intro i
    dsimp only [αWord]
    rw [List.length_take, List.length_drop, hσ_len, min_eq_left]
    have hi := i.isLt
    have hmul : i.val * (d - 1) + (d - 1) ≤ n * (d - 1) := by
      calc i.val * (d - 1) + (d - 1) = (i.val + 1) * (d - 1) := by ring
        _ ≤ n * (d - 1) := Nat.mul_le_mul_right _ hi
    omega
  have hα_hom : ∀ i : Fin n, IsHomogNCPoly (d - 1) (α i) := fun i => by
    have hh := isHomogNCPoly_ncMonomial (αWord i) (1 : F)
    rwa [hα_len i] at hh
  have h6 := lemma6_homog_mu_le k hk2 C' hWF' hHom' (fun _ => d - 1) α hα_hom hcomp_α
  let mcnt := n * (d - k)
  let decIdx (p : Fin mcnt) : Fin n × Fin (d - k) :=
    (⟨p.val / (d - k), (Nat.div_lt_iff_lt_mul (by omega)).mpr p.isLt⟩,
     ⟨p.val % (d - k), Nat.mod_lt _ (by omega)⟩)
  let posOf (p : Fin mcnt) : Nat := (decIdx p).1.val * (d - 1) + (decIdx p).2.val
  let g (p : Fin mcnt) : NCPoly F n := ncMonomial ((σ.drop (posOf p)).take k) 1
  let w (p : Fin mcnt) : List (Fin n) := (σ.drop (posOf p)).take k
  have hpos_bound : ∀ p : Fin mcnt, posOf p + k ≤ n ^ k := by
    intro p
    have hi := (decIdx p).1.isLt
    have hj := (decIdx p).2.isLt
    dsimp only [posOf]
    have hmul : (decIdx p).1.val * (d - 1) + (d - 1) ≤ n * (d - 1) := by
      calc (decIdx p).1.val * (d - 1) + (d - 1) = ((decIdx p).1.val + 1) * (d - 1) := by ring
        _ ≤ n * (d - 1) := Nat.mul_le_mul_right _ hi
    omega
  have hind : LinearIndependent F g := by
    refine linearIndependent_of_dualWord g w fun i j => ?_
    dsimp only [g, w]
    rw [ncCoeff_ncMonomial]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (σ.drop (posOf j)).take k ≠ (σ.drop (posOf i)).take k := by
        intro hl
        have hpeq := hσ_inj (posOf j) (posOf i) (hpos_bound j) (hpos_bound i) hl
        dsimp only [posOf] at hpeq
        have hj1 := (decIdx j).2.isLt
        have hi1 := (decIdx i).2.isLt
        have hq : (decIdx j).1.val = (decIdx i).1.val := by
          have hdiv_j : (posOf j) / (d - 1) = (decIdx j).1.val := by
            dsimp only [posOf]
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
              Nat.zero_add]
          have hdiv_i : (posOf i) / (d - 1) = (decIdx i).1.val := by
            dsimp only [posOf]
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega),
              Nat.zero_add]
          exact hdiv_j.symm.trans ((congrArg (· / (d - 1)) hpeq).trans hdiv_i)
        rw [hq] at hpeq
        have hr : (decIdx j).2.val = (decIdx i).2.val := by omega
        apply hij
        apply Fin.ext
        dsimp only [decIdx] at hq hr
        rw [← Nat.div_add_mod i.val (d - k), ← Nat.div_add_mod j.val (d - k), hq, hr]
      simp [hij, hne]
  have hsub : ∀ p : Fin mcnt,
      g p ∈ ((⨆ i : Fin n, polyIntervalSpan k (d - 1) (α i) : Submodule F (NCPoly F n)) :
        Set (NCPoly F n)) := by
    intro p
    refine SetLike.mem_coe.mpr (Submodule.mem_iSup_of_mem (decIdx p).1 ?_)
    apply Submodule.subset_span
    unfold polyIntervalSet
    simp only [hkd, ↓reduceIte, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
    refine ⟨(decIdx p).2.val, by have := (decIdx p).2.isLt; omega, ?_⟩
    dsimp only [α, αWord]
    rw [intervalProj_ncMonomial]
    dsimp only [g, posOf]
    congr 1
    rw [Nat.add_sub_cancel_left, List.drop_take, List.drop_drop, List.take_take,
      min_eq_left (by have := (decIdx p).2.isLt; omega)]
  have hspan : mcnt ≤ muFamily k (fun _ => d - 1) α := by
    unfold muFamily
    let allS : Set (NCPoly F n) :=
      ⋃ i : Fin n, (polyIntervalSet k (d - 1) (α i) : Set (NCPoly F n))
    have hall_eq : (⨆ i : Fin n, polyIntervalSpan k (d - 1) (α i)) = Submodule.span F allS := by
      unfold polyIntervalSpan
      rw [Submodule.span_iUnion]
    rw [hall_eq]
    have hsub_sp : Submodule.span F (Set.range g) ≤ Submodule.span F allS := by
      rw [← hall_eq, Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact hsub p
    have hfin : Module.Finite F ↥(Submodule.span F allS) :=
      Module.Finite.span_of_finite F
        (Set.finite_iUnion fun i => (polyIntervalSet k (d - 1) (α i)).finite_toSet)
    have hcard := (finrank_span_eq_card hind).symm
    rw [Fintype.card_fin] at hcard
    exact le_trans hcard.le (Submodule.finrank_mono hsub_sp)
  have hle_ns : mcnt ≤ (k - 1) * C'.nonScalarSize := le_trans hspan h6
  have hmul2 : (k - 1) * C'.nonScalarSize ≤ 2 * (k - 1) * C_ns := by
    calc (k - 1) * C'.nonScalarSize ≤ (k - 1) * (2 * C_ns) := Nat.mul_le_mul_left _ hns'
      _ = 2 * (k - 1) * C_ns := by ring
  exact le_trans hle_ns hmul2

/-- **CH '23 Theorem 2 (`thm2_multivar_homog_lb`, `[CH23-E3]`):**
For every `n ≥ 2`, `d ≥ 2`, and field `F`, there exists an explicit `n`-variate homogeneous degree-`d`
polynomial `f` such that every homogeneous DAG `C` computing `f` satisfies:
- at `d = 2`: `n - 1 ≤ C.nonScalarSize`;
- at `3 ≤ d ≤ n`: `n * (d - 2) ≤ 2 * C.nonScalarSize`;
- at `3 ≤ d`: `n * d ≤ 8 * Nat.clog n d * C.nonScalarSize`;
- at `n < d`: `(n * d : ℝ) * (Real.log n / Real.log d) ≤ 16 * (C.nonScalarSize : ℝ)`. -/
theorem thm2_multivar_homog_lb (F : Type*) [Field F] {n d : Nat} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ f : NCPoly F n, IsHomogNCPoly d f ∧
      ∀ C : NCArithDAG F n, C.WellFormed = true → C.IsHomogCircuit → C.Computes f →
        (d = 2 → n - 1 ≤ C.nonScalarSize) ∧
        (3 ≤ d → d ≤ n → n * (d - 2) ≤ 2 * C.nonScalarSize) ∧
        (3 ≤ d → n * d ≤ 8 * Nat.clog n d * C.nonScalarSize) ∧
        (n < d → (n * d : ℝ) * (Real.log n / Real.log d) ≤ 16 * (C.nonScalarSize : ℝ)) := by
  classical
  by_cases hd2 : d = 2
  · subst hd2
    refine ⟨orderedSym2 F n, orderedSym2_isHomog F n, fun C hWF hHom hcomp => ?_⟩
    exact ⟨fun _ => orderedSym2_nonScalarSize_lb hn C hWF hHom hcomp,
      fun h => by omega, fun h => by omega, fun hlt => by omega⟩
  · have hd3 : 3 ≤ d := by omega
    set k := 1 + Nat.clog n (d - 1)
    let f := multivarDeBruijnPoly F n d hn hd3
    have hk_bound : 4 * k ≤ 3 * d := by
      have hc : Nat.clog n (d - 1) ≤ Nat.clog 2 (d - 1) := nat_clog_antitone_base (by decide) hn
      have h4 := four_mul_clog_bound hd3
      omega
    have hk_le_dm1 : k ≤ d - 1 := by omega
    have hk_ge2 : 2 ≤ k := by
      have hcp : 1 ≤ Nat.clog n (d - 1) := Nat.clog_pos (by omega) (by omega)
      omega
    have hk_pos : 0 < k := by omega
    let σ := deBruijnSeq n k (by omega) hk_pos
    have hle_pow : d - 1 ≤ n ^ Nat.clog n (d - 1) := Nat.le_pow_clog (by omega) (d - 1)
    have hk_pow : n * (d - 1) ≤ n ^ k := by
      change n * (d - 1) ≤ n ^ (1 + Nat.clog n (d - 1))
      rw [Nat.pow_add, Nat.pow_one]
      exact Nat.mul_le_mul_left n hle_pow
    have hσ_len : σ.length = n ^ k := deBruijnSeq_length _ _ _ _
    refine ⟨f, multivarDeBruijnPoly_isHomog F n d hn hd3, fun C hWF hHom hcomp => ?_⟩
    have hmaster : n * (d - k) ≤ 2 * (k - 1) * C.nonScalarSize := by
      obtain ⟨v₀, hv₀, hfv₀⟩ := hcomp
      obtain ⟨C', outs, hWF', hHom', _, hns', hderiv⟩ :=
        lemma11_homog_firstDeriv C hWF hHom v₀ hv₀
      rw [hfv₀] at hderiv
      have hcomp_α : ∀ i : Fin n,
          C'.Computes (ncMonomial ((σ.drop (i.val * (d - 1))).take (d - 1)) 1) := fun i =>
        ⟨outs i, (hderiv i).1, (hderiv i).2.trans (firstDeriv_multivarDeBruijnPoly n d hn hd3 i)⟩
      exact thm2_interval_span_aux hk_ge2 hk_le_dm1 hn hd3 σ hσ_len hk_pow
        (fun a b ha hb hl => deBruijnSeq_nonWrapping_inj n k (by omega) hk_pos ha hb hl)
        C' hWF' hHom' hns' hcomp_α
    refine ⟨fun h => by omega, fun _ hdn => ?_, fun _ => ?_, fun hnd => ?_⟩
    · have hk2 : k = 2 := by
        have hc : Nat.clog n (d - 1) = 1 := le_antisymm
          (Nat.clog_le_iff_le_pow (by omega) |>.mpr (by simpa using (by omega : d - 1 ≤ n)))
          (Nat.clog_pos (by omega) (by omega))
        simp [k, hc]
      rw [hk2] at hmaster
      simpa using hmaster
    · have hc_le : k - 1 ≤ Nat.clog n d := by
        have h1 : k - 1 = Nat.clog n (d - 1) := by omega
        rw [h1]
        exact Nat.clog_mono_right n (by omega)
      calc n * d ≤ n * (4 * (d - k)) := Nat.mul_le_mul_left n (by omega)
        _ = 4 * (n * (d - k)) := by ring
        _ ≤ 4 * (2 * (k - 1) * C.nonScalarSize) := Nat.mul_le_mul_left 4 hmaster
        _ = 8 * (k - 1) * C.nonScalarSize := by ring
        _ ≤ 8 * Nat.clog n d * C.nonScalarSize :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hc_le)
    · have hd_le4 : n * d ≤ 8 * (k - 1) * C.nonScalarSize := by
        calc n * d ≤ n * (4 * (d - k)) := Nat.mul_le_mul_left n (by omega)
          _ = 4 * (n * (d - k)) := by ring
          _ ≤ 4 * (2 * (k - 1) * C.nonScalarSize) := Nat.mul_le_mul_left 4 hmaster
          _ = 8 * (k - 1) * C.nonScalarSize := by ring
      have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
      have hlog_d_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
      have h1_lt_logb : 1 < Real.logb (n : ℝ) (d : ℝ) :=
        (Real.lt_logb_iff_rpow_lt hn_gt1 (by positivity)).mpr (by simpa using (by exact_mod_cast hnd : (n : ℝ) < d))
      have hlt_pow : (n : ℝ) ^ ((k - 1 - 1 : Nat) : ℝ) < (d : ℝ) := by
        have h1 : n ^ (Nat.clog n (d - 1) - 1) < d - 1 :=
          Nat.pow_pred_clog_lt_self (by omega) (by omega)
        have h1' : n ^ ((k - 1) - 1) < d - 1 := by simpa [k] using h1
        have h2 : n ^ ((k - 1) - 1) < d := Nat.lt_trans h1' (by omega)
        exact_mod_cast h2
      have hlog_gt : ((k - 1 - 1 : Nat) : ℝ) < Real.logb (n : ℝ) (d : ℝ) :=
        (Real.lt_logb_iff_rpow_lt hn_gt1 (by positivity)).mpr hlt_pow
      have hk1_pos : 1 ≤ k - 1 := by omega
      have hk_real : ((k - 1 : Nat) : ℝ) < 2 * Real.logb (n : ℝ) (d : ℝ) := by
        have hcast : ((k - 1 : Nat) : ℝ) = ((k - 1 - 1 : Nat) : ℝ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel hk1_pos).symm
        linarith
      have hns_nn : (0 : ℝ) ≤ (C.nonScalarSize : ℝ) := by positivity
      have hreal0 : ((n * d : Nat) : ℝ) ≤ 8 * ((k - 1 : Nat) : ℝ) * (C.nonScalarSize : ℝ) := by
        exact_mod_cast hd_le4
      have hstep1 : ((n * d : Nat) : ℝ) ≤ 16 * Real.logb (n : ℝ) (d : ℝ) * (C.nonScalarSize : ℝ) := by
        nlinarith
      have hlogb_eq : Real.logb (n : ℝ) (d : ℝ) = Real.log (d : ℝ) / Real.log (n : ℝ) := rfl
      rw [hlogb_eq] at hstep1
      have hmul : ((n : ℝ) * d) * Real.log (n : ℝ) ≤
          16 * Real.log (d : ℝ) * (C.nonScalarSize : ℝ) := by
        have hcast_nd : ((n * d : Nat) : ℝ) = (n : ℝ) * d := by push_cast; rfl
        rw [hcast_nd] at hstep1
        calc ((n : ℝ) * d) * Real.log (n : ℝ)
            ≤ (16 * (Real.log (d : ℝ) / Real.log (n : ℝ)) * (C.nonScalarSize : ℝ)) * Real.log (n : ℝ) :=
              mul_le_mul_of_nonneg_right hstep1 hlog_n_pos.le
          _ = 16 * Real.log (d : ℝ) * (C.nonScalarSize : ℝ) := by field_simp [hlog_n_pos.ne']
      calc ((n : ℝ) * d) * (Real.log (n : ℝ) / Real.log (d : ℝ))
          = (((n : ℝ) * d) * Real.log (n : ℝ)) / Real.log (d : ℝ) := by ring
        _ ≤ (16 * Real.log (d : ℝ) * (C.nonScalarSize : ℝ)) / Real.log (d : ℝ) :=
            div_le_div_of_nonneg_right hmul hlog_d_pos.le
        _ = 16 * (C.nonScalarSize : ℝ) := by field_simp [hlog_d_pos.ne']

/-- Direct bridge of Theorem 2 to live `HWY.HomogNCCircuit` circuits. -/
theorem thm2_multivar_homogNCCircuit_lb (F : Type*) [Field F] {n d : Nat}
    (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ∃ f : NCPoly F n, IsHomogNCPoly d f ∧
      ∀ C : HomogNCCircuit F n d, C.toNCCircuit.evalOut = f →
        (d = 2 → n - 1 ≤ NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
        (3 ≤ d → d ≤ n → n * (d - 2) ≤ 2 * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
        (3 ≤ d → n * d ≤ 8 * Nat.clog n d * NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit) ∧
        (n < d → (n * d : ℝ) * (Real.log n / Real.log d) ≤
          16 * (NCArithDAG.ncCircuitNonScalarSize C.toNCCircuit : ℝ)) := by
  obtain ⟨f, hf_hom, hf_lb⟩ := thm2_multivar_homog_lb F hn hd
  refine ⟨f, hf_hom, fun C hev => ?_⟩
  have hcomp : (NCArithDAG.ofNCCircuit C.toNCCircuit).Computes f := by
    simpa [hev] using NCArithDAG.ofNCCircuit_computes_evalOut C.toNCCircuit
  exact hf_lb (NCArithDAG.ofNCCircuit C.toNCCircuit)
    (NCArithDAG.ofNCCircuit_wellFormed C.toNCCircuit)
    (ofNCCircuit_homog_isHomogCircuit C) hcomp

end BivariateMultivarLB

end PNP.CH23BivariateAndMultivarCircuitLBCore
