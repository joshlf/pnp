/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumPinskerSDPEntropyCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Vovk-Wang E-Merging Admissibility, Arithmetic-Mean Uniqueness, and U-Statistic IE-Merging

This module formalizes the mathematical theory of combining multiple e-values under arbitrary
dependence (`e`-merging) and under mutual independence (`ie`-merging), following Vladimir Vovk
and Ruodu Wang (2021):

1. **`e`-Merging Functions, Admissibility, and Affine Domination (`Section 1` & `Section 2`):**
   - Defines coordinatewise nonnegative vectors `IsNonnegVec`, valid `e`-merging functions
     `IsEMerging F` on `[0, \infty)^K` over arbitrary finite joint probability distributions,
     admissible `e`-merging functions `IsAdmissibleEMerging F`, permutation symmetry
     `IsSymmetricMerging F`, sub-convex affine mergers `affineEMerge w0 w`, and the arithmetic
     mean `arithMean K` (`M_K(e) = (1 / K) \sum_{k=1}^K e_k`).
   - Proves **Vovk-Wang Affine Domination** (`vovk_wang_domination_by_affine`, Vovk and Wang 2021,
     Theorem 3.1 forward direction): via geometric Hahn-Banach separation of the open upper-right
     deficiency quadrant `{ (x, y) | (\forall k, x_k < 1) \land 1 < y }` from the finite-mixture
     expectation hull `{ (E_P[E], E_P[F(E)]) }`, every `e`-merging function `F` is pointwise
     dominated on `[0, \infty)^K` by an affine `e`-merging function `w0 + \sum_k w_k e_k` with
     `w0 >= 0`, `w_k >= 0`, and `w0 + \sum_k w_k = 1`.
   - Proves **Admissibility of Every Simplex Affine Merger** (`affineEMerge_isAdmissible`,
     Theorem 3.1 converse) via an explicit `(K + 1)`-outcome adversarial joint law placing small
     mass `\epsilon = 1 / (2 + \sum_k e*_k)` at `e*` and equal compensating weights on the `K`
     coordinate spikes, yielding the exact biconditional `admissible_eMerging_iff_affine`.
   - Proves **Essential Uniqueness of the Arithmetic Mean `M_K`**
     (`symmetric_eMerging_dominated_by_arithMean_convex`,
     `symmetric_admissible_eMerging_iff_convex_arithMean`,
     `arithMean_unique_zero_preserving_symmetric_admissible`, Proposition 3.1): every symmetric
     `e`-merging function (`K >= 1`) is dominated by `(1 - \lambda) + \lambda M_K` for some
     `\lambda \in [0, 1]`, and `M_K` is the unique zero-preserving symmetric admissible
     `e`-merging function.
2. **Dominance of `M_K` over Geometric and Harmonic Means & Product Failure (`Section 3`):**
   - Defines `geomMean K`, `harmMean K`, and `prodMerge K`.
   - Proves the pointwise chain `0 <= harmMean K e <= geomMean K e <= arithMean K e`
     (`harmMean_le_geomMean_le_arithMean`), establishing that both `geomMean K` and `harmMean K`
     are valid symmetric `e`-merging functions under arbitrary dependence, yet **strictly
     inadmissible** for all `K >= 2` (`geomMean_and_harmMean_isEMerging_but_inadmissible`).
   - Proves that the coordinate product `prodMerge K` fails `IsEMerging` for every `K >= 2`
     (`prodMerge_not_isEMerging`) via maximally dependent fair-coin `(2, 0)` e-variables whose
     product expectation is `2^{K-1} >= 2 > 1`.
3. **Independent `ie`-Merging, Admissible Multilinear Cone, and U-Statistics `U_n` (`Section 4`):**
   - Defines independent `ie`-merging (`IsIEMerging F`) and admissibility
     (`IsAdmissibleIEMerging F`) over finite product probability spaces `\prod_{k=1}^K \Omega_k`.
   - Proves `isEMerging_imp_isIEMerging`, the exact multilinear product-expectation identity
     `subsetProd_product_expectation`, and **Admissibility of the Full `2^K`-Simplex Multilinear
     Cone** (`multilinearCone_isAdmissibleIEMerging`, Proposition 4.2) via an explicit `2^K`
     two-point independent product law with tight marginal expectations equal to `1`.
   - Deduced as symmetric special cases: every degree-`n` U-statistic `uStat K n` (`0 <= n <= K`,
     interpolating `U_0 = 1`, `U_1 = M_K`, and `U_K = \prod_k e_k`) is a symmetric admissible
     `ie`-merging function (`uStat_isSymmetric_and_admissibleIEMerging`), strictly separating
     `ie`-merging from `e`-merging and exhibiting pairwise incomparable admissible `ie`-mergers
     (`ieMerging_strictly_larger_and_incomparable_frontier`).

## Literature & Prior-Art Attribution

- Vladimir Vovk and Ruodu Wang (2021), *E-values: Calibration, combination and applications*,
  *The Annals of Statistics* **49**(3):1736-1754 (`doi:10.1214/20-aos2020`).
- Related Lean 4 formalizations explicitly credited and deducted: `google-deepmind/formal-papers`
  (`PVariable`, `Calibrator`, `Adjuster`, and `MultipleTesting/EValue`, covering foundational
  p-variable / e-value calibration definitions) and `facebookresearch/atlas-lean`
  (`MergingFunction`, `UniversalInference`, and `MultipleTesting/Adaptive/EValues`, covering
  p-merging functions and adaptive multiple-testing procedures). Here we prove the Hahn-Banach
  essential uniqueness characterization of admissible `e`-merging functions and `M_K`, strict
  inadmissibility of geometric and harmonic `e`-mergers under arbitrary dependence, and
  admissibility of the independent `ie`-merging multilinear / U-statistic cone `U_n`.
-/

set_option autoImplicit false

namespace PNP.VovkWangEMergingAdmissibilityCore

open scoped BigOperators
open PNP.QuantumPinskerSDPEntropyCore

/-! ## Section 1: `e`-Merging Functions, Admissibility, Symmetry, and Affine Mergers -/

/-- A `K`-vector `e : Fin K -> ℝ` lies in the nonnegative orthant `[0, \infty)^K`. -/
def IsNonnegVec {K : ℕ} (e : Fin K → ℝ) : Prop :=
  ∀ k : Fin K, 0 ≤ e k

/-- Coordinatewise monotonicity of `F : (Fin K -> ℝ) -> ℝ` on `[0, \infty)^K`. -/
def IsMonotoneOnNonneg {K : ℕ} (F : (Fin K → ℝ) → ℝ) : Prop :=
  ∀ e₁ e₂ : Fin K → ℝ, IsNonnegVec e₁ → (∀ k : Fin K, e₁ k ≤ e₂ k) → F e₁ ≤ F e₂

/-- A function `F : (Fin K -> ℝ) -> ℝ` is a valid **`e`-merging function** under arbitrary
dependence (Vovk and Wang 2021, Definition 2.1) if on `[0, \infty)^K` it is nonnegative,
coordinatewise nondecreasing, and maps every `K`-tuple of e-variables on any finite probability
space `(Fin m, P)` to an e-variable (`E_P[F(E_1, ..., E_K)] <= 1`). -/
def IsEMerging {K : ℕ} (F : (Fin K → ℝ) → ℝ) : Prop :=
  (∀ e : Fin K → ℝ, IsNonnegVec e → 0 ≤ F e) ∧
  IsMonotoneOnNonneg F ∧
  ∀ (m : ℕ) (P : ProbDist m) (E : Fin K → Fin m → ℝ),
    (∀ (k : Fin K) (i : Fin m), 0 ≤ E k i) →
    (∀ k : Fin K, ∑ i : Fin m, P.val i * E k i ≤ 1) →
      ∑ i : Fin m, P.val i * F (fun k => E k i) ≤ 1

/-- An `e`-merging function `F` is **admissible** on `[0, \infty)^K` if it is valid and no valid
`e`-merging function `G` pointwise dominates `F` on `[0, \infty)^K` strictly at any nonnegative
input vector. -/
def IsAdmissibleEMerging {K : ℕ} (F : (Fin K → ℝ) → ℝ) : Prop :=
  IsEMerging F ∧
  ∀ G : (Fin K → ℝ) → ℝ, IsEMerging G →
    (∀ e : Fin K → ℝ, IsNonnegVec e → F e ≤ G e) →
      ∀ e : Fin K → ℝ, IsNonnegVec e → G e = F e

/-- A merging function `F : (Fin K -> ℝ) -> ℝ` is **symmetric** if it is invariant under all
coordinate permutations `\sigma \in S_K`. -/
def IsSymmetricMerging {K : ℕ} (F : (Fin K → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin K)) (e : Fin K → ℝ), F (e ∘ σ) = F e

/-- Affine combination `w0 + \sum_{k < K} w_k e_k` with intercept `w0` and weights `w`. -/
def affineEMerge {K : ℕ} (w₀ : ℝ) (w : Fin K → ℝ) (e : Fin K → ℝ) : ℝ :=
  w₀ + ∑ k : Fin K, w k * e k

/-- The symmetric **arithmetic-mean `e`-merging function** `M_K(e) = (1 / K) \sum_{k < K} e_k`. -/
noncomputable def arithMean (K : ℕ) (e : Fin K → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, e k

/-- Every simplex-weighted affine combination `w0 + \sum_k w_k e_k` (`w0 >= 0`, `w_k >= 0`,
`w0 + \sum_k w_k <= 1`) is a valid `e`-merging function under arbitrary dependence. -/
theorem affineEMerge_isEMerging {K : ℕ} {w₀ : ℝ} {w : Fin K → ℝ}
    (hw₀ : 0 ≤ w₀) (hw : ∀ k : Fin K, 0 ≤ w k)
    (hsum : w₀ + ∑ k : Fin K, w k ≤ 1) :
    IsEMerging (affineEMerge w₀ w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    unfold affineEMerge
    exact add_nonneg hw₀ (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (he k))
  · intro e₁ e₂ _ hle
    unfold affineEMerge
    have hsum_le : ∑ k : Fin K, w k * e₁ k ≤ ∑ k : Fin K, w k * e₂ k :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hle k) (hw k)
    linarith
  · intro m P E _ hE
    have hexp : ∑ i : Fin m, P.val i * affineEMerge w₀ w (fun k => E k i) =
        w₀ * (∑ i : Fin m, P.val i) +
          ∑ k : Fin K, w k * (∑ i : Fin m, P.val i * E k i) := by
      unfold affineEMerge
      calc ∑ i : Fin m, P.val i * (w₀ + ∑ k : Fin K, w k * E k i)
          = (∑ i : Fin m, P.val i * w₀) +
              ∑ i : Fin m, P.val i * (∑ k : Fin K, w k * E k i) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ = w₀ * (∑ i : Fin m, P.val i) +
              ∑ k : Fin K, w k * (∑ i : Fin m, P.val i * E k i) := by
            congr 1
            · rw [← Finset.sum_mul, mul_comm]
            · simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, P.sum_one, mul_one]
    have hk_le : ∑ k : Fin K, w k * (∑ i : Fin m, P.val i * E k i) ≤
        ∑ k : Fin K, w k * 1 :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hE k) (hw k)
    simp only [mul_one] at hk_le
    linarith

/-- For `K >= 1`, `arithMean K` coincides with `affineEMerge 0 (fun _ => 1 / K)`. -/
theorem arithMean_eq_affineEMerge {K : ℕ} (e : Fin K → ℝ) :
    arithMean K e = affineEMerge 0 (fun _ : Fin K => 1 / (K : ℝ)) e := by
  unfold arithMean affineEMerge
  rw [zero_add, Finset.mul_sum]

/-- For `K >= 1`, the arithmetic mean `M_K` is a symmetric `e`-merging function. -/
theorem arithMean_isSymmetric_and_isEMerging {K : ℕ} (hK : 0 < K) :
    IsSymmetricMerging (arithMean K) ∧ IsEMerging (arithMean K) := by
  constructor
  · intro σ e
    unfold arithMean
    congr 1
    exact Equiv.sum_comp σ e
  · have hfun : arithMean K = affineEMerge 0 (fun _ : Fin K => 1 / (K : ℝ)) := by
      funext e
      exact arithMean_eq_affineEMerge e
    rw [hfun]
    refine affineEMerge_isEMerging le_rfl (fun _ => by positivity) ?_
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
    simp [hKne]

/-! ## Section 2: Hahn-Banach Affine Domination, Theorem 3.1, and Essential Uniqueness of `M_K` -/

/-- Helper: every continuous linear functional `f` on `(Fin K -> ℝ) × ℝ` decomposes as
`f (x, y) = (\sum_k x_k * f(e_k, 0)) + y * f(0, 1)`. -/
private theorem strongDual_prod_pi_decomp {K : ℕ}
    (f : StrongDual ℝ ((Fin K → ℝ) × ℝ)) (x : Fin K → ℝ) (y : ℝ) :
    f (x, y) =
      (∑ k : Fin K, x k * f (Pi.single k (1 : ℝ), (0 : ℝ))) +
        y * f ((0 : Fin K → ℝ), (1 : ℝ)) := by
  have hdecomp : (x, y) =
      (∑ k : Fin K, x k • (Pi.single k (1 : ℝ), (0 : ℝ))) +
        y • ((0 : Fin K → ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · funext k
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  conv_lhs => rw [hdecomp]
  rw [map_add, map_sum, map_smul, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]

/-- **Vovk-Wang Affine Domination Theorem (`vovk_wang_domination_by_affine`):**
Every valid `e`-merging function `F : (Fin K -> ℝ) -> ℝ` under arbitrary dependence is pointwise
dominated on `[0, \infty)^K` by an affine `e`-merging function `w0 + \sum_{k < K} w_k e_k` with
`w0 >= 0`, `w_k >= 0`, and `w0 + \sum_{k < K} w_k = 1`
(Vovk and Wang 2021, Theorem 3.1, forward direction). -/
theorem vovk_wang_domination_by_affine {K : ℕ} {F : (Fin K → ℝ) → ℝ}
    (hF : IsEMerging F) :
    ∃ (w₀ : ℝ) (w : Fin K → ℝ),
      0 ≤ w₀ ∧ (∀ k : Fin K, 0 ≤ w k) ∧ w₀ + ∑ k : Fin K, w k = 1 ∧
      ∀ e : Fin K → ℝ, IsNonnegVec e → F e ≤ affineEMerge w₀ w e := by
  rcases hF with ⟨hnn, _, hvalid⟩
  let s : Set ((Fin K → ℝ) × ℝ) :=
    {p : (Fin K → ℝ) × ℝ | (∀ k : Fin K, p.1 k < 1) ∧ 1 < p.2}
  let t : Set ((Fin K → ℝ) × ℝ) :=
    {p : (Fin K → ℝ) × ℝ |
      ∃ (m : ℕ) (P : ProbDist m) (E : Fin K → Fin m → ℝ),
        (∀ (k : Fin K) (i : Fin m), 0 ≤ E k i) ∧
        (∀ k : Fin K, p.1 k = ∑ i : Fin m, P.val i * E k i) ∧
        p.2 = ∑ i : Fin m, P.val i * F (fun k => E k i)}
  have hs_conv : Convex ℝ s := by
    intro p hp q hq a b ha hb hab
    rcases hp with ⟨hp1, hp2⟩
    rcases hq with ⟨hq1, hq2⟩
    constructor
    · intro k
      change a * p.1 k + b * q.1 k < 1
      have hpk := hp1 k
      have hqk := hq1 k
      rcases eq_or_lt_of_le ha with rfl | hapos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]; exact hqk
      · nlinarith
    · change 1 < a * p.2 + b * q.2
      rcases eq_or_lt_of_le ha with rfl | hapos
      · simp only [zero_mul, zero_add] at hab ⊢
        rw [hab, one_mul]; exact hq2
      · nlinarith
  have hs_open : IsOpen s := by
    have hset : s =
        (⋂ k : Fin K, {p : (Fin K → ℝ) × ℝ | p.1 k < 1}) ∩
          {p : (Fin K → ℝ) × ℝ | 1 < p.2} := by
      ext p
      simp [s]
    rw [hset]
    refine IsOpen.inter ?_ (isOpen_lt continuous_const continuous_snd)
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt ((continuous_apply k).comp continuous_fst) continuous_const
  have ht_conv : Convex ℝ t := by
    intro p hp q hq a b ha hb hab
    rcases hp with ⟨m₁, P₁, E₁, hE₁_nn, hp1, hp2⟩
    rcases hq with ⟨m₂, P₂, E₂, hE₂_nn, hq1, hq2⟩
    let valP : Fin (m₁ + m₂) → ℝ :=
      Fin.addCases (fun i => a * P₁.val i) (fun j => b * P₂.val j)
    let Pcomb : ProbDist (m₁ + m₂) :=
      { val := valP
        nonneg := fun idx =>
          Fin.addCases (m := m₁) (n := m₂) (motive := fun t => 0 ≤ valP t)
            (fun i => by simp [valP, mul_nonneg ha (P₁.nonneg i)])
            (fun j => by simp [valP, mul_nonneg hb (P₂.nonneg j)]) idx
        sum_one := by
          dsimp only [valP]
          rw [Fin.sum_univ_add]
          simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum,
            P₁.sum_one, P₂.sum_one, mul_one, hab] }
    let Ecomb : Fin K → Fin (m₁ + m₂) → ℝ :=
      fun k => Fin.addCases (E₁ k) (E₂ k)
    refine ⟨m₁ + m₂, Pcomb, Ecomb, ?_, ?_, ?_⟩
    · intro k idx
      exact Fin.addCases (m := m₁) (n := m₂) (motive := fun t => 0 ≤ Ecomb k t)
        (fun i => by simp [Ecomb, hE₁_nn k i]) (fun j => by simp [Ecomb, hE₂_nn k j]) idx
    · intro k
      change a * p.1 k + b * q.1 k = ∑ idx : Fin (m₁ + m₂), Pcomb.val idx * Ecomb k idx
      rw [Fin.sum_univ_add]
      simp only [Pcomb, valP, Ecomb, Fin.addCases_left, Fin.addCases_right]
      have h1 : (∑ i : Fin m₁, a * P₁.val i * E₁ k i) =
          a * (∑ i : Fin m₁, P₁.val i * E₁ k i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h2 : (∑ j : Fin m₂, b * P₂.val j * E₂ k j) =
          b * (∑ j : Fin m₂, P₂.val j * E₂ k j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, ← hp1 k, ← hq1 k]
    · change a * p.2 + b * q.2 =
        ∑ idx : Fin (m₁ + m₂), Pcomb.val idx * F (fun k => Ecomb k idx)
      rw [Fin.sum_univ_add]
      simp only [Pcomb, valP, Ecomb, Fin.addCases_left, Fin.addCases_right]
      have h1 : (∑ i : Fin m₁, a * P₁.val i * F (fun k => E₁ k i)) =
          a * (∑ i : Fin m₁, P₁.val i * F (fun k => E₁ k i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      have h2 : (∑ j : Fin m₂, b * P₂.val j * F (fun k => E₂ k j)) =
          b * (∑ j : Fin m₂, P₂.val j * F (fun k => E₂ k j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, h2, ← hp2, ← hq2]
  have hdisj : Disjoint s t := by
    rw [Set.disjoint_left]
    intro p hp_s hp_t
    rcases hp_s with ⟨hp1_lt, hp2_gt⟩
    rcases hp_t with ⟨m, P, E, hE_nn, hp1_eq, hp2_eq⟩
    have hle1 : ∀ k : Fin K, ∑ i : Fin m, P.val i * E k i ≤ 1 := fun k => by
      linarith [hp1_lt k, hp1_eq k]
    have hFp_le : p.2 ≤ 1 := by
      rw [hp2_eq]
      exact hvalid m P E hE_nn hle1
    linarith
  have hdirac : ∀ e : Fin K → ℝ, IsNonnegVec e → (e, F e) ∈ t := by
    intro e he
    let P1 : ProbDist 1 :=
      { val := fun _ => 1
        nonneg := fun _ => zero_le_one
        sum_one := by simp }
    refine ⟨1, P1, fun k _ => e k, fun k _ => he k, ?_, ?_⟩
    · intro k; simp [P1]
    · simp [P1]
  obtain ⟨f, u, h_lt, h_le⟩ := geometric_hahn_banach_open hs_conv hs_open ht_conv hdisj
  let α : Fin K → ℝ := fun k => f (Pi.single k (1 : ℝ), (0 : ℝ))
  let c : ℝ := -f ((0 : Fin K → ℝ), (1 : ℝ))
  have hf_eval : ∀ (x : Fin K → ℝ) (y : ℝ),
      f (x, y) = (∑ k : Fin K, x k * α k) - y * c := by
    intro x y
    rw [strongDual_prod_pi_decomp f x y]
    dsimp [α, c]
    ring
  have h_corner : (∑ k : Fin K, α k) - c ≤ u := by
    by_contra hnot
    have hgt : u < (∑ k : Fin K, α k) - c := lt_of_not_ge hnot
    set δ : ℝ := (∑ k : Fin K, α k) - c - u
    have hδ : 0 < δ := by linarith
    set S : ℝ := ∑ k : Fin K, α k
    by_cases hSc : S + c ≤ 0
    · have hmem : ((fun _ : Fin K => (0 : ℝ)), (2 : ℝ)) ∈ s := ⟨fun _ => zero_lt_one, one_lt_two⟩
      have hlt := h_lt _ hmem
      rw [hf_eval] at hlt
      have hsum0 : (∑ k : Fin K, (0 : ℝ) * α k) = 0 := by simp
      rw [hsum0] at hlt
      linarith
    · have hSc_pos : 0 < S + c := lt_of_not_ge hSc
      set ε : ℝ := δ / (2 * (S + c))
      have hε : 0 < ε := div_pos hδ (by linarith)
      have hmem : ((fun _ : Fin K => 1 - ε), 1 + ε) ∈ s :=
        ⟨fun _ => by linarith, by linarith⟩
      have hlt := h_lt _ hmem
      rw [hf_eval] at hlt
      have hsum_eps : (∑ k : Fin K, (1 - ε) * α k) = (1 - ε) * S := by
        rw [← Finset.mul_sum]
      rw [hsum_eps] at hlt
      have heps_mul : ε * (S + c) = δ / 2 := by
        dsimp [ε]
        have hne : S + c ≠ 0 := by linarith
        field_simp [hne]
      linarith
  have hα_nn : ∀ k₀ : Fin K, 0 ≤ α k₀ := by
    intro k₀
    by_contra hneg
    have hα_lt : α k₀ < 0 := lt_of_not_ge hneg
    set M : ℝ := max 1 ((|u + 2 * c| + 1) / (-α k₀))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hmem : (Pi.single k₀ (-M), (2 : ℝ)) ∈ s := by
      refine ⟨fun k => ?_, one_lt_two⟩
      by_cases hk : k = k₀
      · subst hk; simp; linarith
      · simp [Pi.single_eq_of_ne hk]
    have hlt := h_lt _ hmem
    rw [hf_eval] at hlt
    have hsingle_sum : (∑ k : Fin K, (Pi.single k₀ (-M) : Fin K → ℝ) k * α k) = -M * α k₀ := by
      rw [Fintype.sum_eq_single k₀]
      · simp
      · intro k hk; simp [Pi.single_eq_of_ne hk]
    rw [hsingle_sum] at hlt
    have hM_ge : (|u + 2 * c| + 1) / (-α k₀) ≤ M := le_max_right _ _
    have hmul : |u + 2 * c| + 1 ≤ M * (-α k₀) := by
      have hpos : 0 < -α k₀ := by linarith
      exact (div_le_iff₀ hpos).mp hM_ge
    have habs : u + 2 * c ≤ |u + 2 * c| := le_abs_self _
    linarith
  have hc_nn : 0 ≤ c := by
    by_contra hneg
    have hc_lt : c < 0 := lt_of_not_ge hneg
    set M : ℝ := max 2 ((|u| + 1) / (-c))
    have hM_gt1 : 1 < M := lt_of_lt_of_le one_lt_two (le_max_left _ _)
    have hmem : ((0 : Fin K → ℝ), M) ∈ s := ⟨fun _ => zero_lt_one, hM_gt1⟩
    have hlt := h_lt _ hmem
    rw [hf_eval] at hlt
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub] at hlt
    have hM_ge : (|u| + 1) / (-c) ≤ M := le_max_right _ _
    have hmul : |u| + 1 ≤ M * (-c) := by
      have hpos : 0 < -c := by linarith
      exact (div_le_iff₀ hpos).mp hM_ge
    have habs : u ≤ |u| := le_abs_self _
    linarith
  have h0_mem : ((0 : Fin K → ℝ), F 0) ∈ t := hdirac 0 (fun _ => le_rfl)
  have hu_le_0 : u ≤ -F 0 * c := by
    have h := h_le _ h0_mem
    rw [hf_eval] at h
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_sub] at h
    linarith
  have hc_pos : 0 < c := by
    rcases eq_or_lt_of_le hc_nn with hc0 | hcpos
    · exfalso
      have hu_nonpos : u ≤ 0 := by
        rw [← hc0] at hu_le_0; linarith
      have hsum_nonpos : ∑ k : Fin K, α k ≤ 0 := by
        rw [← hc0] at h_corner; linarith
      have hsum_nn : 0 ≤ ∑ k : Fin K, α k := Finset.sum_nonneg fun k _ => hα_nn k
      have hsum_zero : ∑ k : Fin K, α k = 0 := le_antisymm hsum_nonpos hsum_nn
      have hmem_s : ((0 : Fin K → ℝ), (2 : ℝ)) ∈ s := ⟨fun _ => zero_lt_one, one_lt_two⟩
      have hlt_s := h_lt _ hmem_s
      rw [hf_eval, ← hc0] at hlt_s
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, sub_self] at hlt_s
      linarith
    · exact hcpos
  have hu_nonpos : u ≤ 0 := by
    have hF0_nn : 0 ≤ F 0 := hnn 0 (fun _ => le_rfl)
    have hprod_nn : 0 ≤ F 0 * c := mul_nonneg hF0_nn hc_pos.le
    linarith
  let w : Fin K → ℝ := fun k => α k / c
  let w₀ : ℝ := 1 - ∑ k : Fin K, w k
  have hw_nn : ∀ k : Fin K, 0 ≤ w k := fun k => div_nonneg (hα_nn k) hc_pos.le
  have hw_sum_eq : ∑ k : Fin K, w k = (∑ k : Fin K, α k) / c := by
    dsimp [w]
    rw [← Finset.sum_div]
  have hw₀_nn : 0 ≤ w₀ := by
    dsimp [w₀]
    rw [hw_sum_eq]
    have hsum_le_c : ∑ k : Fin K, α k ≤ c := by linarith
    have hdiv_le : (∑ k : Fin K, α k) / c ≤ 1 := (div_le_one hc_pos).mpr hsum_le_c
    linarith
  refine ⟨w₀, w, hw₀_nn, hw_nn, ?_, ?_⟩
  · dsimp [w₀]; ring
  · intro e he
    have h_et := h_le _ (hdirac e he)
    rw [hf_eval] at h_et
    have hFc_le : F e * c ≤ (-u) + ∑ k : Fin K, e k * α k := by linarith
    have h_neg_u_le : -u ≤ c - ∑ k : Fin K, α k := by linarith
    have hFc_le' : F e * c ≤ (c - ∑ k : Fin K, α k) + ∑ k : Fin K, e k * α k := by linarith
    have hrhs_eq : ((c - ∑ k : Fin K, α k) + ∑ k : Fin K, e k * α k) / c =
        affineEMerge w₀ w e := by
      unfold affineEMerge
      dsimp [w₀, w]
      rw [hw_sum_eq]
      have hc_ne : c ≠ 0 := hc_pos.ne'
      have hsum_div : (∑ k : Fin K, α k / c * e k) = (∑ k : Fin K, e k * α k) / c := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        field_simp [hc_ne]
      rw [hsum_div]
      field_simp [hc_ne]
    rw [← hrhs_eq]
    exact (le_div_iff₀ hc_pos).mpr hFc_le'

/-- Helper: if `0 <= a_i <= b_i` for every `i : Fin m` and `\sum_i b_i <= \sum_i a_i`, then
`a_i = b_i` at every coordinate `i`. -/
private theorem eq_of_le_of_sum_le {m : ℕ} {a b : Fin m → ℝ}
    (hle : ∀ i : Fin m, a i ≤ b i)
    (hsum : ∑ i : Fin m, b i ≤ ∑ i : Fin m, a i) (i₀ : Fin m) :
    a i₀ = b i₀ := by
  have hdiff_nn : ∀ i : Fin m, 0 ≤ b i - a i := fun i => sub_nonneg.mpr (hle i)
  have hsingle : b i₀ - a i₀ ≤ ∑ i : Fin m, (b i - a i) :=
    Finset.single_le_sum (fun i _ => hdiff_nn i) (Finset.mem_univ i₀)
  rw [Finset.sum_sub_distrib] at hsingle
  linarith [hle i₀]

/-- Helper: pointwise product monotonicity `0 <= f_i <= g_i` on a `Finset`. -/
private theorem finset_prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f g : ι → ℝ} (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_nn : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hga_nn : 0 ≤ g a := le_trans ha_nn ha_le
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hs_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul ha_le hs_le hs_nn hga_nn

/-- **Admissibility of Every Simplex Affine `e`-Merger (`affineEMerge_isAdmissible`):**
Whenever `w0 >= 0`, `w_k >= 0`, and `w0 + \sum_{k < K} w_k = 1`, `affineEMerge w0 w` is an
admissible `e`-merging function under arbitrary dependence (Vovk and Wang 2021, Theorem 3.1,
converse direction). -/
theorem affineEMerge_isAdmissible {K : ℕ} {w₀ : ℝ} {w : Fin K → ℝ}
    (hw₀ : 0 ≤ w₀) (hw : ∀ k : Fin K, 0 ≤ w k)
    (hsum : w₀ + ∑ k : Fin K, w k = 1) :
    IsAdmissibleEMerging (affineEMerge w₀ w) := by
  refine ⟨affineEMerge_isEMerging hw₀ hw hsum.le, ?_⟩
  intro G hG hdom e_star he_star
  rcases hG with ⟨_, _, hG_valid⟩
  by_cases hK0 : K = 0
  · subst hK0
    have hw0_eq : w₀ = 1 := by simpa using hsum
    have haff1 : affineEMerge w₀ w e_star = 1 := by
      unfold affineEMerge; simp [hw0_eq]
    let P1 : ProbDist 1 :=
      { val := fun _ => 1
        nonneg := fun _ => zero_le_one
        sum_one := by simp }
    have hG_le1 : G e_star ≤ 1 := by
      have hv := hG_valid 1 P1 (fun k _ => e_star k)
        (fun k => Fin.elim0 k) (fun k => Fin.elim0 k)
      have heq_e : (fun k : Fin 0 => e_star k) = e_star := rfl
      simpa [P1, heq_e] using hv
    have h1_le_G : 1 ≤ G e_star := by
      rw [← haff1]
      exact hdom e_star he_star
    linarith
  · have hK_pos : 0 < K := Nat.pos_of_ne_zero hK0
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK0
    have hK_real_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have hsum_estar_nn : 0 ≤ ∑ k : Fin K, e_star k :=
      Finset.sum_nonneg fun k _ => he_star k
    set D : ℝ := 2 + ∑ k : Fin K, e_star k
    have hD_pos : 0 < D := by linarith
    set ε : ℝ := 1 / D
    have hε_pos : 0 < ε := div_pos zero_lt_one hD_pos
    have hε_lt1 : ε < 1 := by
      dsimp [ε]
      rw [div_lt_one hD_pos]
      linarith
    have h1mε_pos : 0 < 1 - ε := by linarith
    have hε_estar_le1 : ∀ k : Fin K, ε * e_star k ≤ 1 := by
      intro k
      have hk_le : e_star k ≤ ∑ j : Fin K, e_star j :=
        Finset.single_le_sum (fun j _ => he_star j) (Finset.mem_univ k)
      dsimp [ε]
      rw [one_div, inv_mul_le_iff₀ hD_pos, mul_one]
      dsimp [D]; linarith
    let valP : Fin (K + 1) → ℝ := Fin.cases ε (fun _ => (1 - ε) / (K : ℝ))
    let P : ProbDist (K + 1) :=
      { val := valP
        nonneg := fun idx =>
          Fin.cases (motive := fun i => 0 ≤ valP i)
            (by simp [valP, hε_pos.le])
            (fun _ => by simp [valP, div_nonneg h1mε_pos.le hK_real_pos.le]) idx
        sum_one := by
          dsimp only [valP]
          rw [Fin.sum_univ_succ]
          simp only [Fin.cases_zero, Fin.cases_succ, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          field_simp [hKne]
          ring }
    let E : Fin K → Fin (K + 1) → ℝ :=
      fun j => Fin.cases (e_star j) (fun k =>
        if j = k then (K : ℝ) * (1 - ε * e_star j) / (1 - ε) else 0)
    have hE_nn : ∀ (j : Fin K) (idx : Fin (K + 1)), 0 ≤ E j idx := by
      intro j idx
      refine Fin.cases (motive := fun i => 0 ≤ E j i) (he_star j) (fun k => ?_) idx
      dsimp [E]
      split_ifs
      · exact div_nonneg (mul_nonneg hK_real_pos.le (by linarith [hε_estar_le1 j])) h1mε_pos.le
      · exact le_rfl
    have hE_exp_one : ∀ j : Fin K, ∑ idx : Fin (K + 1), P.val idx * E j idx = 1 := by
      intro j
      rw [Fin.sum_univ_succ]
      simp only [P, valP, E, Fin.cases_zero, Fin.cases_succ]
      have hrest : (∑ k : Fin K, ((1 - ε) / (K : ℝ)) *
          (if j = k then (K : ℝ) * (1 - ε * e_star j) / (1 - ε) else 0)) =
          1 - ε * e_star j := by
        rw [Fintype.sum_eq_single j]
        · simp only [↓reduceIte]
          have h1m_ne : 1 - ε ≠ 0 := h1mε_pos.ne'
          field_simp [hKne, h1m_ne]
        · intro k hk
          have hne : j ≠ k := hk.symm
          simp [hne]
      rw [hrest]
      ring
    have haff_exp_one :
        ∑ idx : Fin (K + 1), P.val idx * affineEMerge w₀ w (fun j => E j idx) = 1 := by
      have hexp : ∑ idx : Fin (K + 1), P.val idx * affineEMerge w₀ w (fun j => E j idx) =
          w₀ * (∑ idx : Fin (K + 1), P.val idx) +
            ∑ j : Fin K, w j * (∑ idx : Fin (K + 1), P.val idx * E j idx) := by
        unfold affineEMerge
        calc ∑ idx : Fin (K + 1), P.val idx * (w₀ + ∑ j : Fin K, w j * E j idx)
            = (∑ idx : Fin (K + 1), P.val idx * w₀) +
                ∑ idx : Fin (K + 1), P.val idx * (∑ j : Fin K, w j * E j idx) := by
              simp_rw [mul_add, Finset.sum_add_distrib]
          _ = w₀ * (∑ idx : Fin (K + 1), P.val idx) +
                ∑ j : Fin K, w j * (∑ idx : Fin (K + 1), P.val idx * E j idx) := by
              congr 1
              · rw [← Finset.sum_mul, mul_comm]
              · simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                refine Finset.sum_congr rfl fun idx _ => by ring
      rw [hexp, P.sum_one, mul_one]
      simp_rw [hE_exp_one, mul_one]
      exact hsum
    have hG_exp_le1 : ∑ idx : Fin (K + 1), P.val idx * G (fun j => E j idx) ≤ 1 :=
      hG_valid (K + 1) P E hE_nn (fun j => (hE_exp_one j).le)
    have hterm_le : ∀ idx : Fin (K + 1),
        P.val idx * affineEMerge w₀ w (fun j => E j idx) ≤
          P.val idx * G (fun j => E j idx) := fun idx =>
      mul_le_mul_of_nonneg_left (hdom (fun j => E j idx) (fun j => hE_nn j idx)) (P.nonneg idx)
    have heq0 := eq_of_le_of_sum_le hterm_le (by linarith) (0 : Fin (K + 1))
    have hE0 : (fun j : Fin K => E j 0) = e_star := by
      funext j; simp [E]
    have hP0 : P.val 0 = ε := by simp [P, valP]
    rw [hP0, hE0] at heq0
    exact (mul_left_cancel₀ hε_pos.ne' heq0).symm

/-- **Vovk-Wang Theorem 3.1 (`admissible_eMerging_iff_affine`):**
A function `F : (Fin K -> ℝ) -> ℝ` is an admissible `e`-merging function under arbitrary
dependence if and only if `F` is valid and coincides on `[0, \infty)^K` with a simplex-weighted
affine combination `w0 + \sum_{k < K} w_k e_k` (`w0 >= 0`, `w_k >= 0`, `w0 + \sum_k w_k = 1`). -/
theorem admissible_eMerging_iff_affine {K : ℕ} (F : (Fin K → ℝ) → ℝ) :
    IsAdmissibleEMerging F ↔
      IsEMerging F ∧
      ∃ (w₀ : ℝ) (w : Fin K → ℝ),
        0 ≤ w₀ ∧ (∀ k : Fin K, 0 ≤ w k) ∧ w₀ + ∑ k : Fin K, w k = 1 ∧
        ∀ e : Fin K → ℝ, IsNonnegVec e → F e = affineEMerge w₀ w e := by
  constructor
  · intro hadm
    refine ⟨hadm.1, ?_⟩
    obtain ⟨w₀, w, hw₀, hw, hsum, hdom⟩ := vovk_wang_domination_by_affine hadm.1
    have haff_em : IsEMerging (affineEMerge w₀ w) :=
      affineEMerge_isEMerging hw₀ hw hsum.le
    have heq := hadm.2 (affineEMerge w₀ w) haff_em hdom
    exact ⟨w₀, w, hw₀, hw, hsum, fun e he => (heq e he).symm⟩
  · rintro ⟨hF_em, w₀, w, hw₀, hw, hsum, heq⟩
    refine ⟨hF_em, ?_⟩
    intro G hG hFG e he
    have haff_adm := affineEMerge_isAdmissible hw₀ hw hsum
    have haff_le_G : ∀ x : Fin K → ℝ, IsNonnegVec x → affineEMerge w₀ w x ≤ G x := by
      intro x hx
      rw [← heq x hx]
      exact hFG x hx
    rw [heq e he]
    exact haff_adm.2 G hG haff_le_G e he

/-- **Vovk-Wang Proposition 3.1 (`symmetric_eMerging_dominated_by_arithMean_convex`):**
For `K >= 1`, every symmetric `e`-merging function `F` is pointwise dominated on `[0, \infty)^K`
by `(1 - \lambda) + \lambda M_K(e)` for some `\lambda \in [0, 1]`. -/
theorem symmetric_eMerging_dominated_by_arithMean_convex {K : ℕ} (hK : 0 < K)
    {F : (Fin K → ℝ) → ℝ} (hF : IsEMerging F) (hsym : IsSymmetricMerging F) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      ∀ e : Fin K → ℝ, IsNonnegVec e → F e ≤ (1 - lam) + lam * arithMean K e := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hK)
  obtain ⟨w₀, w, hw₀, hw, hsum, hdom⟩ := vovk_wang_domination_by_affine hF
  have hw_sum : ∑ j : Fin (n + 1), w j = 1 - w₀ := by linarith
  have hw₀_le1 : w₀ ≤ 1 := by
    have hwnn : 0 ≤ ∑ j : Fin (n + 1), w j := Finset.sum_nonneg fun j _ => hw j
    linarith
  refine ⟨1 - w₀, by linarith, by linarith, ?_⟩
  intro e he
  have hshift : ∀ r : Fin (n + 1),
      F e ≤ w₀ + ∑ j : Fin (n + 1), w j * e (j + r) := by
    intro r
    have he_shift : IsNonnegVec (e ∘ Equiv.addRight r) := fun j => he (j + r)
    have hd := hdom (e ∘ Equiv.addRight r) he_shift
    rw [hsym (Equiv.addRight r) e] at hd
    exact hd
  have hsum_r : ∑ _r : Fin (n + 1), F e ≤
      ∑ r : Fin (n + 1), (w₀ + ∑ j : Fin (n + 1), w j * e (j + r)) :=
    Finset.sum_le_sum fun r _ => hshift r
  have hlhs : (∑ _r : Fin (n + 1), F e) = ((n + 1 : ℕ) : ℝ) * F e := by
    simp
  have hrhs : (∑ r : Fin (n + 1), (w₀ + ∑ j : Fin (n + 1), w j * e (j + r))) =
      ((n + 1 : ℕ) : ℝ) * (w₀ + (1 - w₀) * arithMean (n + 1) e) := by
    rw [Finset.sum_add_distrib]
    have hw0_sum : (∑ _r : Fin (n + 1), w₀) = ((n + 1 : ℕ) : ℝ) * w₀ := by simp
    have hdouble : (∑ r : Fin (n + 1), ∑ j : Fin (n + 1), w j * e (j + r)) =
        (1 - w₀) * ∑ m : Fin (n + 1), e m := by
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin (n + 1),
          (∑ r : Fin (n + 1), w j * e (j + r)) = w j * ∑ m : Fin (n + 1), e m := by
        intro j
        rw [← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp (Equiv.addLeft j) e
      rw [Finset.sum_congr rfl fun j _ => hinner j, ← Finset.sum_mul, hw_sum]
    rw [hw0_sum, hdouble]
    unfold arithMean
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  rw [hlhs, hrhs] at hsum_r
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hle := le_of_mul_le_mul_left hsum_r hpos
  linarith

/-- For `K >= 1`, `arithMean K` is an admissible `e`-merging function. -/
theorem arithMean_isAdmissibleEMerging {K : ℕ} (hK : 0 < K) :
    IsAdmissibleEMerging (arithMean K) := by
  have hfun : arithMean K = affineEMerge 0 (fun _ : Fin K => 1 / (K : ℝ)) := by
    funext e
    exact arithMean_eq_affineEMerge e
  rw [hfun]
  refine affineEMerge_isAdmissible le_rfl (fun _ => by positivity) ?_
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  simp [hKne]

/-- **Characterization of Symmetric Admissible `e`-Mergers
(`symmetric_admissible_eMerging_iff_convex_arithMean`):**
For `K >= 1`, a symmetric function `F` is an admissible `e`-merging function if and only if `F` is
valid and coincides on `[0, \infty)^K` with `(1 - \lambda) + \lambda M_K` for some
`\lambda \in [0, 1]`. -/
theorem symmetric_admissible_eMerging_iff_convex_arithMean {K : ℕ} (hK : 0 < K)
    {F : (Fin K → ℝ) → ℝ} (hsym : IsSymmetricMerging F) :
    IsAdmissibleEMerging F ↔
      IsEMerging F ∧
      ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
        ∀ e : Fin K → ℝ, IsNonnegVec e → F e = (1 - lam) + lam * arithMean K e := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  constructor
  · intro hadm
    refine ⟨hadm.1, ?_⟩
    obtain ⟨lam, hlam0, hlam1, hdom⟩ :=
      symmetric_eMerging_dominated_by_arithMean_convex hK hadm.1 hsym
    have hconv_eq : (fun e : Fin K → ℝ => (1 - lam) + lam * arithMean K e) =
        affineEMerge (1 - lam) (fun _ : Fin K => lam / (K : ℝ)) := by
      funext e
      unfold arithMean affineEMerge
      rw [← Finset.mul_sum]
      ring
    have hconv_em : IsEMerging (fun e : Fin K → ℝ => (1 - lam) + lam * arithMean K e) := by
      rw [hconv_eq]
      refine affineEMerge_isEMerging (by linarith)
        (fun _ => div_nonneg hlam0 (Nat.cast_nonneg K)) ?_
      have hsum_w : (∑ _k : Fin K, lam / (K : ℝ)) = lam := by
        simp [div_eq_mul_inv, mul_left_comm, hKne]
      linarith
    have heq := hadm.2 _ hconv_em hdom
    exact ⟨lam, hlam0, hlam1, fun e he => (heq e he).symm⟩
  · rintro ⟨hF_em, lam, hlam0, hlam1, heq⟩
    rw [admissible_eMerging_iff_affine]
    refine ⟨hF_em, 1 - lam, fun _ : Fin K => lam / (K : ℝ), by linarith,
      fun _ => div_nonneg hlam0 (Nat.cast_nonneg K), ?_, ?_⟩
    · have hsum_w : (∑ _k : Fin K, lam / (K : ℝ)) = lam := by
        simp [div_eq_mul_inv, mul_left_comm, hKne]
      linarith
    · intro e he
      rw [heq e he]
      unfold arithMean affineEMerge
      rw [← Finset.mul_sum]
      ring

/-- **Essential Uniqueness of the Arithmetic Mean `M_K`
(`arithMean_unique_zero_preserving_symmetric_admissible`):**
For `K >= 1`, `arithMean K` is the unique symmetric admissible `e`-merging function satisfying
`F(0) = 0` on `[0, \infty)^K`. -/
theorem arithMean_unique_zero_preserving_symmetric_admissible {K : ℕ} (hK : 0 < K)
    {F : (Fin K → ℝ) → ℝ} (hsym : IsSymmetricMerging F)
    (hadm : IsAdmissibleEMerging F) (hzero : F 0 = 0) :
    ∀ e : Fin K → ℝ, IsNonnegVec e → F e = arithMean K e := by
  rw [symmetric_admissible_eMerging_iff_convex_arithMean hK hsym] at hadm
  rcases hadm with ⟨_, lam, _, _, heq⟩
  have h0 := heq 0 (fun _ => le_rfl)
  have har0 : arithMean K 0 = 0 := by unfold arithMean; simp
  rw [hzero, har0, mul_zero, add_zero] at h0
  have hlam : lam = 1 := by linarith
  intro e he
  rw [heq e he, hlam]
  ring

/-! ## Section 3: Dominance of `M_K` over Geometric & Harmonic Means and Product Failure -/

/-- The **geometric-mean `e`-merging function**
`GM_K(e) = \prod_{k < K} (\max(0, e_k))^{1 / K}`. -/
noncomputable def geomMean (K : ℕ) (e : Fin K → ℝ) : ℝ :=
  ∏ k : Fin K, (max 0 (e k)) ^ (1 / (K : ℝ))

/-- The **harmonic-mean `e`-merging function**
`HM_K(e) = K / \sum_{k < K} e_k^{-1}` on `(0, \infty)^K` (extended continuously by `0` on the
boundary where any `e_k <= 0`). -/
noncomputable def harmMean (K : ℕ) (e : Fin K → ℝ) : ℝ :=
  if ∀ k : Fin K, 0 < e k then (K : ℝ) / (∑ k : Fin K, (e k)⁻¹) else 0

/-- The coordinatewise **product function** `\Pi_K(e) = \prod_{k < K} e_k`. -/
def prodMerge (K : ℕ) (e : Fin K → ℝ) : ℝ :=
  ∏ k : Fin K, e k

/-- **Harmonic-Geometric-Arithmetic Mean Inequality (`harmMean_le_geomMean_le_arithMean`):**
For every `K >= 1` and every nonnegative vector `e \in [0, \infty)^K`,
`0 <= harmMean K e <= geomMean K e <= arithMean K e`. -/
theorem harmMean_le_geomMean_le_arithMean {K : ℕ} (hK : 0 < K)
    {e : Fin K → ℝ} (he : IsNonnegVec e) :
    0 ≤ harmMean K e ∧ harmMean K e ≤ geomMean K e ∧ geomMean K e ≤ arithMean K e := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hgm_am : ∀ x : Fin K → ℝ, IsNonnegVec x → geomMean K x ≤ arithMean K x := by
    intro x hx
    unfold geomMean arithMean
    have hmax : (∏ k : Fin K, (max 0 (x k)) ^ (1 / (K : ℝ))) =
        ∏ k : Fin K, (x k) ^ (1 / (K : ℝ)) :=
      Finset.prod_congr rfl fun k _ => by rw [max_eq_right (hx k)]
    rw [hmax, Finset.mul_sum]
    exact Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin K => 1 / (K : ℝ)) x
      (fun _ _ => by positivity)
      (by simp [hKne])
      (fun k _ => hx k)
  refine ⟨?_, ?_, hgm_am e he⟩
  · unfold harmMean
    split_ifs with hpos
    · have hinv_pos : 0 < ∑ k : Fin K, (e k)⁻¹ :=
        Finset.sum_pos (fun k _ => inv_pos.mpr (hpos k))
          ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      exact div_nonneg hKpos.le hinv_pos.le
    · exact le_rfl
  · unfold harmMean
    split_ifs with hpos
    · have hinv_nn : IsNonnegVec (fun k : Fin K => (e k)⁻¹) :=
        fun k => inv_nonneg.mpr (he k)
      have ham_inv := hgm_am (fun k => (e k)⁻¹) hinv_nn
      have hprod_one : geomMean K (fun k => (e k)⁻¹) * geomMean K e = 1 := by
        unfold geomMean
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun k _ => ?_
        rw [max_eq_right (hinv_nn k), max_eq_right (he k)]
        rw [← Real.mul_rpow (hinv_nn k) (he k), inv_mul_cancel₀ (hpos k).ne', Real.one_rpow]
      have hgm_pos : 0 ≤ geomMean K e :=
        Finset.prod_nonneg fun k _ => Real.rpow_nonneg (le_max_left 0 (e k)) _
      have hmul_le : 1 ≤ arithMean K (fun k => (e k)⁻¹) * geomMean K e := by
        rw [← hprod_one]
        exact mul_le_mul_of_nonneg_right ham_inv hgm_pos
      have hsum_inv_pos : 0 < ∑ k : Fin K, (e k)⁻¹ :=
        Finset.sum_pos (fun k _ => inv_pos.mpr (hpos k))
          ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      unfold arithMean at hmul_le
      have hrw : (1 / (K : ℝ)) * (∑ k : Fin K, (e k)⁻¹) * geomMean K e =
          ((∑ k : Fin K, (e k)⁻¹) / (K : ℝ)) * geomMean K e := by ring
      rw [hrw] at hmul_le
      rw [div_le_iff₀ hsum_inv_pos]
      have hmulK := mul_le_mul_of_nonneg_left hmul_le hKpos.le
      have hsimp : (K : ℝ) * (((∑ k : Fin K, (e k)⁻¹) / (K : ℝ)) * geomMean K e) =
          geomMean K e * ∑ k : Fin K, (e k)⁻¹ := by
        field_simp [hKne]
      linarith
    · exact Finset.prod_nonneg fun k _ => Real.rpow_nonneg (le_max_left 0 (e k)) _

/-- **Inadmissibility of Geometric and Harmonic `e`-Merging (`K >= 2`):**
For every `K >= 2`, both `geomMean K` and `harmMean K` are valid symmetric `e`-merging functions
under arbitrary dependence, yet **strictly inadmissible** (strictly dominated by `arithMean K`). -/
theorem geomMean_and_harmMean_isEMerging_but_inadmissible {K : ℕ} (hK : 2 ≤ K) :
    IsEMerging (geomMean K) ∧ IsEMerging (harmMean K) ∧
    ¬IsAdmissibleEMerging (geomMean K) ∧ ¬IsAdmissibleEMerging (harmMean K) := by
  have hKpos : 0 < K := by omega
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hKpos)
  have hKreal_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  have har_em : IsEMerging (arithMean K) := (arithMean_isSymmetric_and_isEMerging hKpos).2
  have hgm_em : IsEMerging (geomMean K) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he; exact le_trans (harmMean_le_geomMean_le_arithMean hKpos he).1
        (harmMean_le_geomMean_le_arithMean hKpos he).2.1
    · intro e₁ e₂ he₁ hle
      unfold geomMean
      refine finset_prod_le_prod_nonneg Finset.univ
        (fun k _ => Real.rpow_nonneg (le_max_left 0 (e₁ k)) _) fun k _ => ?_
      rw [max_eq_right (he₁ k), max_eq_right (le_trans (he₁ k) (hle k))]
      exact Real.rpow_le_rpow (he₁ k) (hle k) (by positivity)
    · intro m P E hE_nn hE_le
      have hterm : ∑ i : Fin m, P.val i * geomMean K (fun k => E k i) ≤
          ∑ i : Fin m, P.val i * arithMean K (fun k => E k i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (harmMean_le_geomMean_le_arithMean hKpos (fun k => hE_nn k i)).2.2 (P.nonneg i)
      exact le_trans hterm (har_em.2.2 m P E hE_nn hE_le)
  have hhm_em : IsEMerging (harmMean K) := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he; exact (harmMean_le_geomMean_le_arithMean hKpos he).1
    · intro e₁ e₂ _ hle
      unfold harmMean
      split_ifs with hpos₁ hpos₂ hpos₂'
      · have hsum_pos₂ : 0 < ∑ k : Fin K, (e₂ k)⁻¹ :=
          Finset.sum_pos (fun k _ => inv_pos.mpr (hpos₂ k)) ⟨⟨0, hKpos⟩, Finset.mem_univ _⟩
        have hinv_le : ∑ k : Fin K, (e₂ k)⁻¹ ≤ ∑ k : Fin K, (e₁ k)⁻¹ :=
          Finset.sum_le_sum fun k _ => inv_anti₀ (hpos₁ k) (hle k)
        exact div_le_div_of_nonneg_left hKreal_pos.le hsum_pos₂ hinv_le
      · exfalso
        exact hpos₂ fun k => lt_of_lt_of_le (hpos₁ k) (hle k)
      · have hsum_pos₂ : 0 < ∑ k : Fin K, (e₂ k)⁻¹ :=
          Finset.sum_pos (fun k _ => inv_pos.mpr (hpos₂' k)) ⟨⟨0, hKpos⟩, Finset.mem_univ _⟩
        exact div_nonneg hKreal_pos.le hsum_pos₂.le
      · exact le_rfl
    · intro m P E hE_nn hE_le
      have hterm : ∑ i : Fin m, P.val i * harmMean K (fun k => E k i) ≤
          ∑ i : Fin m, P.val i * arithMean K (fun k => E k i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (le_trans (harmMean_le_geomMean_le_arithMean hKpos (fun k => hE_nn k i)).2.1
            (harmMean_le_geomMean_le_arithMean hKpos (fun k => hE_nn k i)).2.2) (P.nonneg i)
      exact le_trans hterm (har_em.2.2 m P E hE_nn hE_le)
  let k0 : Fin K := ⟨0, by omega⟩
  let k1 : Fin K := ⟨1, by omega⟩
  let e_wit : Fin K → ℝ := fun k => if k = k0 then (K : ℝ) else 0
  have he_wit_nn : IsNonnegVec e_wit := by
    intro k; dsimp [e_wit]; split_ifs <;> positivity
  have har_wit : arithMean K e_wit = 1 := by
    unfold arithMean
    have hsum_K : (∑ k : Fin K, e_wit k) = (K : ℝ) := by
      rw [Fintype.sum_eq_single k0]
      · simp [e_wit]
      · intro k hk; simp [e_wit, hk]
    rw [hsum_K]
    field_simp [hKne]
  have hgm_wit : geomMean K e_wit = 0 := by
    unfold geomMean
    refine Finset.prod_eq_zero (Finset.mem_univ k1) ?_
    have hne10 : k1 ≠ k0 := by
      intro h; have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
    simp only [e_wit, hne10, ↓reduceIte, max_self, one_div]
    exact Real.zero_rpow (inv_ne_zero hKne)
  have hhm_wit : harmMean K e_wit = 0 := by
    unfold harmMean
    have hnot_pos : ¬(∀ k : Fin K, 0 < e_wit k) := by
      intro hall
      have h1 := hall k1
      have hne10 : k1 ≠ k0 := by
        intro h; have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
      simp [e_wit, hne10] at h1
    simp [hnot_pos]
  refine ⟨hgm_em, hhm_em, ?_, ?_⟩
  · intro hadm
    have heq := hadm.2 (arithMean K) har_em
      (fun e he => (harmMean_le_geomMean_le_arithMean hKpos he).2.2) e_wit he_wit_nn
    linarith
  · intro hadm
    have heq := hadm.2 (arithMean K) har_em
      (fun e he => le_trans (harmMean_le_geomMean_le_arithMean hKpos he).2.1
        (harmMean_le_geomMean_le_arithMean hKpos he).2.2) e_wit he_wit_nn
    linarith

/-- **Product Merger Failure under Arbitrary Dependence (`prodMerge_not_isEMerging`):**
For every `K >= 2`, the coordinate product `prodMerge K` (`\prod_{k < K} e_k`) is NOT a valid
`e`-merging function under arbitrary dependence. -/
theorem prodMerge_not_isEMerging {K : ℕ} (hK : 2 ≤ K) :
    ¬IsEMerging (prodMerge K) := by
  intro hprod
  rcases hprod with ⟨_, _, hvalid⟩
  let P : ProbDist 2 :=
    { val := fun _ => 1 / 2
      nonneg := fun _ => by norm_num
      sum_one := by simp }
  let E : Fin K → Fin 2 → ℝ := fun _ i => if i = 0 then 2 else 0
  have hE_nn : ∀ (k : Fin K) (i : Fin 2), 0 ≤ E k i := by
    intro _ i; dsimp [E]; split_ifs <;> norm_num
  have hE_le : ∀ k : Fin K, ∑ i : Fin 2, P.val i * E k i ≤ 1 := by
    intro k
    rw [Fin.sum_univ_two]
    norm_num [P, E]
  have hv := hvalid 2 P E hE_nn hE_le
  rw [Fin.sum_univ_two] at hv
  have h0 : prodMerge K (fun k => E k 0) = (2 : ℝ) ^ K := by
    unfold prodMerge; simp [E]
  have h1 : prodMerge K (fun k => E k 1) = 0 := by
    unfold prodMerge
    have hK_ne0 : K ≠ 0 := by omega
    simp [E, zero_pow hK_ne0]
  rw [h0, h1] at hv
  have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ K := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [pow_add]
    have hd_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  dsimp [P] at hv
  linarith

/-! ## Section 4: Independent `ie`-Merging, Admissible Multilinear Cone, and U-Statistics `U_n` -/

/-- A function `F : (Fin K -> ℝ) -> ℝ` is an **independent `e`-merging (`ie`-merging) function**
(Vovk and Wang 2021, Section 4) if on `[0, \infty)^K` it is nonnegative, coordinatewise
nondecreasing, and maps every `K`-tuple of mutually independent marginal e-variables across any
finite product probability space `\prod_{k < K} (Fin (m k), P_k)` to an e-variable. -/
def IsIEMerging {K : ℕ} (F : (Fin K → ℝ) → ℝ) : Prop :=
  (∀ e : Fin K → ℝ, IsNonnegVec e → 0 ≤ F e) ∧
  IsMonotoneOnNonneg F ∧
  ∀ (m : Fin K → ℕ) (P : ∀ k : Fin K, ProbDist (m k))
    (E : ∀ k : Fin K, Fin (m k) → ℝ),
    (∀ (k : Fin K) (i : Fin (m k)), 0 ≤ E k i) →
    (∀ k : Fin K, ∑ i : Fin (m k), (P k).val i * E k i ≤ 1) →
      ∑ ω : (∀ k : Fin K, Fin (m k)),
        (∏ k : Fin K, (P k).val (ω k)) * F (fun k => E k (ω k)) ≤ 1

/-- An `ie`-merging function `F` is **admissible** within `IsIEMerging` if no `ie`-merging
function `G` pointwise dominates `F` on `[0, \infty)^K` strictly at any nonnegative vector. -/
def IsAdmissibleIEMerging {K : ℕ} (F : (Fin K → ℝ) → ℝ) : Prop :=
  IsIEMerging F ∧
  ∀ G : (Fin K → ℝ) → ℝ, IsIEMerging G →
    (∀ e : Fin K → ℝ, IsNonnegVec e → F e ≤ G e) →
      ∀ e : Fin K → ℝ, IsNonnegVec e → G e = F e

/-- Multilinear subset monomial `\prod_{k \in S} e_k` for `S \subseteq Fin K`. -/
def subsetProd {K : ℕ} (S : Finset (Fin K)) (e : Fin K → ℝ) : ℝ :=
  ∏ k ∈ S, e k

/-- Multilinear convex combination `\sum_{S \subseteq Fin K} c_S \prod_{k \in S} e_k`. -/
def multilinearCone {K : ℕ} (c : Finset (Fin K) → ℝ) (e : Fin K → ℝ) : ℝ :=
  ∑ S : Finset (Fin K), c S * subsetProd S e

/-- The symmetric degree-`n` **U-statistic `ie`-merging function**
`U_n(e) = \binom{K}{n}^{-1} \sum_{|S| = n} \prod_{k \in S} e_k` (Vovk and Wang 2021, Equation 4.1). -/
noncomputable def uStat (K n : ℕ) (e : Fin K → ℝ) : ℝ :=
  (1 / (Nat.choose K n : ℝ)) *
    ∑ S ∈ (Finset.univ : Finset (Fin K)).powersetCard n, subsetProd S e

/-- **Exact Product Expectation of Subset Monomials (`subsetProd_product_expectation`):**
Under any finite product law `\prod_{k < K} P_k`, the expectation of `subsetProd S` factors
into the product of marginal expectations `\prod_{k \in S} E_{P_k}[E_k]`. -/
theorem subsetProd_product_expectation {K : ℕ} (S : Finset (Fin K))
    (m : Fin K → ℕ) (P : ∀ k : Fin K, ProbDist (m k))
    (E : ∀ k : Fin K, Fin (m k) → ℝ) :
    (∑ ω : (∀ k : Fin K, Fin (m k)),
      (∏ k : Fin K, (P k).val (ω k)) * subsetProd S (fun k => E k (ω k))) =
    ∏ k ∈ S, (∑ i : Fin (m k), (P k).val i * E k i) := by
  let g : ∀ k : Fin K, Fin (m k) → ℝ :=
    fun k i => if k ∈ S then (P k).val i * E k i else (P k).val i
  have hpoint : ∀ ω : (∀ k : Fin K, Fin (m k)),
      (∏ k : Fin K, (P k).val (ω k)) * subsetProd S (fun k => E k (ω k)) =
        ∏ k : Fin K, g k (ω k) := by
    intro ω
    unfold subsetProd
    have hite : (∏ k ∈ S, E k (ω k)) =
        ∏ k : Fin K, (if k ∈ S then E k (ω k) else 1) := by
      rw [Finset.prod_ite_mem]
      simp
    rw [hite, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp [g]
    split_ifs <;> ring
  simp_rw [hpoint]
  rw [← Fintype.prod_sum g]
  have hsum_g : ∀ k : Fin K,
      (∑ i : Fin (m k), g k i) =
        if k ∈ S then ∑ i : Fin (m k), (P k).val i * E k i else 1 := by
    intro k
    dsimp [g]
    split_ifs with hk
    · rfl
    · exact (P k).sum_one
  simp_rw [hsum_g]
  rw [Finset.prod_ite_mem]
  simp

/-- Every `e`-merging function under arbitrary dependence is an `ie`-merging function under
independence (`isEMerging_imp_isIEMerging`). -/
theorem isEMerging_imp_isIEMerging {K : ℕ} {F : (Fin K → ℝ) → ℝ}
    (hF : IsEMerging F) : IsIEMerging F := by
  rcases hF with ⟨hnn, hmono, hvalid⟩
  refine ⟨hnn, hmono, ?_⟩
  intro m P E hE_nn hE_le
  let Ω := ∀ k : Fin K, Fin (m k)
  let eqv : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  let Pprod : ProbDist (Fintype.card Ω) :=
    { val := fun idx => ∏ k : Fin K, (P k).val (eqv.symm idx k)
      nonneg := fun idx => Finset.prod_nonneg fun k _ => (P k).nonneg _
      sum_one := by
        rw [eqv.symm.sum_comp (fun ω : Ω => ∏ k : Fin K, (P k).val (ω k))]
        have h0 := subsetProd_product_expectation (∅ : Finset (Fin K)) m P E
        unfold subsetProd at h0
        simpa using h0 }
  let Eprod : Fin K → Fin (Fintype.card Ω) → ℝ :=
    fun k idx => E k (eqv.symm idx k)
  have hEprod_le : ∀ k₀ : Fin K,
      ∑ idx : Fin (Fintype.card Ω), Pprod.val idx * Eprod k₀ idx ≤ 1 := by
    intro k₀
    rw [eqv.symm.sum_comp (fun ω : Ω => (∏ k : Fin K, (P k).val (ω k)) * E k₀ (ω k₀))]
    have h1 := subsetProd_product_expectation ({k₀} : Finset (Fin K)) m P E
    unfold subsetProd at h1
    simp only [Finset.prod_singleton] at h1
    rw [h1]
    exact hE_le k₀
  have hv := hvalid (Fintype.card Ω) Pprod Eprod (fun k idx => hE_nn k _) hEprod_le
  rwa [eqv.symm.sum_comp (fun ω : Ω =>
    (∏ k : Fin K, (P k).val (ω k)) * F (fun k => E k (ω k)))] at hv

/-- Every simplex-weighted multilinear combination `\sum_{S \subseteq Fin K} c_S \prod_{k \in S} e_k`
(`c_S >= 0`, `\sum_S c_S <= 1`) is a valid `ie`-merging function. -/
theorem multilinearCone_isIEMerging {K : ℕ} {c : Finset (Fin K) → ℝ}
    (hc_nn : ∀ S : Finset (Fin K), 0 ≤ c S)
    (hc_sum : ∑ S : Finset (Fin K), c S ≤ 1) :
    IsIEMerging (multilinearCone c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    unfold multilinearCone subsetProd
    exact Finset.sum_nonneg fun S _ =>
      mul_nonneg (hc_nn S) (Finset.prod_nonneg fun k _ => he k)
  · intro e₁ e₂ he₁ hle
    unfold multilinearCone subsetProd
    refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (hc_nn S)
    exact finset_prod_le_prod_nonneg S (fun k _ => he₁ k) (fun k _ => hle k)
  · intro m P E hE_nn hE_le
    have hswap :
        (∑ ω : (∀ k : Fin K, Fin (m k)),
          (∏ k : Fin K, (P k).val (ω k)) * multilinearCone c (fun k => E k (ω k))) =
        ∑ S : Finset (Fin K), c S *
          (∑ ω : (∀ k : Fin K, Fin (m k)),
            (∏ k : Fin K, (P k).val (ω k)) * subsetProd S (fun k => E k (ω k))) := by
      unfold multilinearCone
      calc (∑ ω : (∀ k : Fin K, Fin (m k)),
            (∏ k : Fin K, (P k).val (ω k)) *
              (∑ S : Finset (Fin K), c S * subsetProd S (fun k => E k (ω k))))
          = ∑ ω : (∀ k : Fin K, Fin (m k)), ∑ S : Finset (Fin K),
              (∏ k : Fin K, (P k).val (ω k)) *
                (c S * subsetProd S (fun k => E k (ω k))) :=
            Finset.sum_congr rfl fun ω _ => Finset.mul_sum _ _ _
        _ = ∑ S : Finset (Fin K), ∑ ω : (∀ k : Fin K, Fin (m k)),
              (∏ k : Fin K, (P k).val (ω k)) *
                (c S * subsetProd S (fun k => E k (ω k))) :=
            Finset.sum_comm
        _ = ∑ S : Finset (Fin K), c S *
              (∑ ω : (∀ k : Fin K, Fin (m k)),
                (∏ k : Fin K, (P k).val (ω k)) * subsetProd S (fun k => E k (ω k))) := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ω _ => by ring
    rw [hswap]
    have hS_le1 : ∀ S : Finset (Fin K),
        (∑ ω : (∀ k : Fin K, Fin (m k)),
          (∏ k : Fin K, (P k).val (ω k)) * subsetProd S (fun k => E k (ω k))) ≤ 1 := by
      intro S
      rw [subsetProd_product_expectation]
      calc ∏ k ∈ S, (∑ i : Fin (m k), (P k).val i * E k i)
          ≤ ∏ _k ∈ S, (1 : ℝ) :=
            finset_prod_le_prod_nonneg S
              (fun k _ => Finset.sum_nonneg fun i _ => mul_nonneg ((P k).nonneg i) (hE_nn k i))
              (fun k _ => hE_le k)
        _ = 1 := Finset.prod_const_one
    have hsum_le :
        ∑ S : Finset (Fin K), c S *
          (∑ ω : (∀ k : Fin K, Fin (m k)),
            (∏ k : Fin K, (P k).val (ω k)) * subsetProd S (fun k => E k (ω k))) ≤
        ∑ S : Finset (Fin K), c S * 1 :=
      Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hS_le1 S) (hc_nn S)
    simp only [mul_one] at hsum_le
    linarith

/-- **Vovk-Wang Proposition 4.2 (`multilinearCone_isAdmissibleIEMerging`):**
Every normalized nonnegative multilinear combination `\sum_{S \subseteq Fin K} c_S \prod_{k \in S} e_k`
(`c_S >= 0`, `\sum_S c_S = 1`) is an **admissible `ie`-merging function**. -/
theorem multilinearCone_isAdmissibleIEMerging {K : ℕ} {c : Finset (Fin K) → ℝ}
    (hc_nn : ∀ S : Finset (Fin K), 0 ≤ c S)
    (hc_sum : ∑ S : Finset (Fin K), c S = 1) :
    IsAdmissibleIEMerging (multilinearCone c) := by
  refine ⟨multilinearCone_isIEMerging hc_nn hc_sum.le, ?_⟩
  intro G hG hdom e_star he_star
  rcases hG with ⟨_, _, hG_valid⟩
  let ε : Fin K → ℝ := fun k => 1 / (2 + e_star k)
  have hε_pos : ∀ k : Fin K, 0 < ε k := fun k => by
    have := he_star k; dsimp [ε]; positivity
  have h1mε_pos : ∀ k : Fin K, 0 < 1 - ε k := fun k => by
    have hD : 2 ≤ 2 + e_star k := by linarith [he_star k]
    have hle : ε k ≤ 1 / 2 := by
      dsimp [ε]
      exact one_div_le_one_div_of_le (by norm_num) hD
    linarith
  have hε_e_le1 : ∀ k : Fin K, ε k * e_star k ≤ 1 := fun k => by
    have hDpos : 0 < 2 + e_star k := by linarith [he_star k]
    dsimp [ε]
    rw [one_div, inv_mul_le_iff₀ hDpos, mul_one]
    linarith
  let m : Fin K → ℕ := fun _ => 2
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let P : ∀ k : Fin K, ProbDist 2 := fun k =>
    { val := fun i => if i = 0 then ε k else 1 - ε k
      nonneg := fun idx => by split_ifs <;> linarith [hε_pos k, h1mε_pos k]
      sum_one := by
        rw [Fin.sum_univ_two]
        simp [h10] }
  let E : ∀ k : Fin K, Fin 2 → ℝ := fun k i =>
    if i = 0 then e_star k else (1 - ε k * e_star k) / (1 - ε k)
  have hE_nn : ∀ (k : Fin K) (i : Fin 2), 0 ≤ E k i := by
    intro k i
    dsimp [E]
    split_ifs
    · exact he_star k
    · exact div_nonneg (by linarith [hε_e_le1 k]) (h1mε_pos k).le
  have hE_exp_one : ∀ k : Fin K, ∑ i : Fin 2, (P k).val i * E k i = 1 := by
    intro k
    rw [Fin.sum_univ_two]
    simp only [P, E, h10, ↓reduceIte]
    have hne : 1 - ε k ≠ 0 := (h1mε_pos k).ne'
    field_simp [hne]
    ring
  have hcone_exp_one :
      (∑ ω : (∀ k : Fin K, Fin 2),
        (∏ k : Fin K, (P k).val (ω k)) * multilinearCone c (fun k => E k (ω k))) = 1 := by
    unfold multilinearCone
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hS : ∀ S : Finset (Fin K),
        (∑ ω : (∀ k : Fin K, Fin 2),
          (∏ k : Fin K, (P k).val (ω k)) * (c S * subsetProd S (fun k => E k (ω k)))) = c S := by
      intro S
      have hpull :
          (∑ ω : (∀ k : Fin K, Fin 2),
            (∏ k : Fin K, (P k).val (ω k)) * (c S * subsetProd S (fun k => E k (ω k)))) =
          c S * (∑ ω : (∀ k : Fin K, Fin 2),
            (∏ k : Fin K, (P k).val (ω k)) * subsetProd S (fun k => E k (ω k))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω _ => by ring
      rw [hpull, subsetProd_product_expectation]
      simp_rw [hE_exp_one, Finset.prod_const_one, mul_one]
    rw [Finset.sum_congr rfl fun S _ => hS S, hc_sum]
  have hG_exp_le1 :
      ∑ ω : (∀ k : Fin K, Fin 2),
        (∏ k : Fin K, (P k).val (ω k)) * G (fun k => E k (ω k)) ≤ 1 :=
    hG_valid m P E hE_nn (fun k => (hE_exp_one k).le)
  let Ω := ∀ k : Fin K, Fin 2
  let eqv : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
  have hle_fin : ∀ idx : Fin (Fintype.card Ω),
      (∏ k : Fin K, (P k).val (eqv.symm idx k)) *
        multilinearCone c (fun k => E k (eqv.symm idx k)) ≤
      (∏ k : Fin K, (P k).val (eqv.symm idx k)) *
        G (fun k => E k (eqv.symm idx k)) := fun idx =>
    mul_le_mul_of_nonneg_left
      (hdom (fun k => E k (eqv.symm idx k)) (fun k => hE_nn k _))
      (Finset.prod_nonneg fun k _ => (P k).nonneg _)
  have hsum_cone_fin :
      (∑ idx : Fin (Fintype.card Ω),
        (∏ k : Fin K, (P k).val (eqv.symm idx k)) *
          multilinearCone c (fun k => E k (eqv.symm idx k))) = 1 := by
    rwa [eqv.symm.sum_comp (fun ω : Ω =>
      (∏ k : Fin K, (P k).val (ω k)) * multilinearCone c (fun k => E k (ω k)))]
  have hsum_G_fin :
      (∑ idx : Fin (Fintype.card Ω),
        (∏ k : Fin K, (P k).val (eqv.symm idx k)) *
          G (fun k => E k (eqv.symm idx k))) ≤ 1 := by
    rwa [eqv.symm.sum_comp (fun ω : Ω =>
      (∏ k : Fin K, (P k).val (ω k)) * G (fun k => E k (ω k)))]
  let ω₀ : Ω := fun _ => 0
  have heq_ω₀ := eq_of_le_of_sum_le hle_fin (by linarith) (eqv ω₀)
  simp only [Equiv.symm_apply_apply] at heq_ω₀
  have hE_ω₀ : (fun k : Fin K => E k (ω₀ k)) = e_star := by
    funext k; simp [ω₀, E]
  have hw_pos : 0 < ∏ k : Fin K, (P k).val (ω₀ k) :=
    Finset.prod_pos fun k _ => by simp [ω₀, P, hε_pos k]
  rw [hE_ω₀] at heq_ω₀
  exact (mul_left_cancel₀ hw_pos.ne' heq_ω₀).symm

/-- Boundary specializations of `uStat K n`: `U_0 = 1`, `U_1 = M_K`, and `U_K = \prod_{k < K} e_k`. -/
theorem uStat_boundary_identities (K : ℕ) (e : Fin K → ℝ) :
    uStat K 0 e = 1 ∧
    (0 < K → uStat K 1 e = arithMean K e) ∧
    uStat K K e = prodMerge K e := by
  refine ⟨?_, ?_, ?_⟩
  · unfold uStat subsetProd
    simp
  · intro _
    unfold uStat arithMean subsetProd
    rw [Nat.choose_one_right, Finset.powersetCard_one]
    simp
  · unfold uStat prodMerge subsetProd
    have hps : (Finset.univ : Finset (Fin K)).powersetCard K = {Finset.univ} := by
      simpa [Fintype.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin K))
    rw [hps, Nat.choose_self]
    simp

/-- **Symmetry and `ie`-Admissibility of Every U-Statistic `U_n` (`0 <= n <= K`):**
For every `0 <= n <= K`, `uStat K n` is symmetric and an admissible `ie`-merging function. -/
theorem uStat_isSymmetric_and_admissibleIEMerging {K n : ℕ} (hn : n ≤ K) :
    IsSymmetricMerging (uStat K n) ∧ IsAdmissibleIEMerging (uStat K n) := by
  have hchoose_pos : 0 < Nat.choose K n := Nat.choose_pos hn
  have hchoose_ne : (Nat.choose K n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hchoose_pos)
  constructor
  · intro σ e
    unfold uStat
    congr 1
    let permSet : Finset (Fin K) ≃ Finset (Fin K) :=
      { toFun := fun S => S.map σ.toEmbedding
        invFun := fun S => S.map σ.symm.toEmbedding
        left_inv := fun S => by ext x; simp
        right_inv := fun S => by ext x; simp }
    have hmem : ∀ S : Finset (Fin K),
        permSet S ∈ (Finset.univ : Finset (Fin K)).powersetCard n ↔
          S ∈ (Finset.univ : Finset (Fin K)).powersetCard n := by
      intro S
      simp [permSet, Finset.mem_powersetCard]
    refine Finset.sum_bij (fun S _ => permSet S) (fun S hS => (hmem S).mpr hS)
      (fun S₁ _ S₂ _ h => permSet.injective h)
      (fun T hT => ⟨permSet.symm T, ?_, permSet.apply_symm_apply T⟩) ?_
    · have h := (hmem (permSet.symm T)).mp
      rw [permSet.apply_symm_apply] at h
      exact h hT
    · intro S _
      unfold subsetProd
      dsimp [permSet]
      rw [Finset.prod_map]
      rfl
  · let c : Finset (Fin K) → ℝ :=
      fun S => if S.card = n then 1 / (Nat.choose K n : ℝ) else 0
    have hfun : uStat K n = multilinearCone c := by
      funext e
      unfold uStat multilinearCone
      dsimp [c]
      rw [Finset.mul_sum]
      have hfilter : ((Finset.univ : Finset (Fin K)).powersetCard n) =
          (Finset.univ : Finset (Finset (Fin K))).filter (fun S => S.card = n) := by
        ext S
        simp [Finset.mem_powersetCard]
      rw [hfilter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    rw [hfun]
    refine multilinearCone_isAdmissibleIEMerging
      (fun S => by dsimp [c]; split_ifs <;> positivity) ?_
    dsimp [c]
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ : Finset (Finset (Fin K))).filter (fun S => S.card = n) =
        (Finset.univ : Finset (Fin K)).powersetCard n := by
      ext S
      simp [Finset.mem_powersetCard]
    rw [hfilter, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    simp [hchoose_ne]

/-- **Strict Separation Between `ie`-Merging and `e`-Merging & Pairwise Incomparability of `U_n`
(`ieMerging_strictly_larger_and_incomparable_frontier`):**
1. For every `K >= 2`, `uStat K K` (`\prod_{k < K} e_k`) is a symmetric admissible `ie`-merging
   function that is NOT a valid `e`-merging function under arbitrary dependence.
2. On `K = 2`, the symmetric admissible `ie`-mergers `U_1 = M_2` and `U_2 = e_1 e_2` are strictly
   incomparable: `U_1(2, 2) = 2 < 4 = U_2(2, 2)` while `U_2(4, 0) = 0 < 2 = U_1(4, 0)`. -/
theorem ieMerging_strictly_larger_and_incomparable_frontier :
    (∀ K : ℕ, 2 ≤ K →
      IsAdmissibleIEMerging (uStat K K) ∧ ¬IsEMerging (uStat K K)) ∧
    (uStat 2 1 ![2, 2] = 2 ∧ uStat 2 2 ![2, 2] = 4 ∧
      uStat 2 2 ![4, 0] = 0 ∧ uStat 2 1 ![4, 0] = 2) := by
  constructor
  · intro K hK
    refine ⟨(uStat_isSymmetric_and_admissibleIEMerging (le_refl K)).2, ?_⟩
    have hprod_eq : uStat K K = prodMerge K := by
      funext e; exact (uStat_boundary_identities K e).2.2
    rw [hprod_eq]
    exact prodMerge_not_isEMerging hK
  · have h1_22 : uStat 2 1 ![2, 2] = 2 := by
      rw [(uStat_boundary_identities 2 ![2, 2]).2.1 (by decide)]
      unfold arithMean
      rw [Fin.sum_univ_two]
      norm_num
    have h2_22 : uStat 2 2 ![2, 2] = 4 := by
      rw [(uStat_boundary_identities 2 ![2, 2]).2.2]
      unfold prodMerge
      rw [Fin.prod_univ_two]
      norm_num
    have h2_40 : uStat 2 2 ![4, 0] = 0 := by
      rw [(uStat_boundary_identities 2 ![4, 0]).2.2]
      unfold prodMerge
      rw [Fin.prod_univ_two]
      norm_num
    have h1_40 : uStat 2 1 ![4, 0] = 2 := by
      rw [(uStat_boundary_identities 2 ![4, 0]).2.1 (by decide)]
      unfold arithMean
      rw [Fin.sum_univ_two]
      norm_num
    exact ⟨h1_22, h2_22, h2_40, h1_40⟩

/-- Kernel-checked `decide` arithmetic receipts for `M_2`, `U_2`, and the fair-coin `(2, 0)`
product-merger counterexample (`E_P[E_1 E_2] = 2 > 1`). -/
theorem decide_vovk_wang_merging_receipts :
    ((2 + 2) / 2 == 2) = true ∧
    (2 * 2 == 4) = true ∧
    ((4 + 0) / 2 == 2) = true ∧
    (4 * 0 == 0) = true ∧
    (1 * (2 * 2) + 1 * (0 * 0) > 2 * 1) = true := by
  decide

end PNP.VovkWangEMergingAdmissibilityCore
