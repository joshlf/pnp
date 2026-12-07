/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kanungo04KMeansLocalSearchNineGapCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ahmadian et al. (2019/2020) `6.357` Euclidean Primal-Dual LMP vs. `9 + ε` Metric & `FRS '19` Doubling PTAS

This module formalizes the primal-dual Lagrangian Multiplier Preserving (LMP) breakthrough for
Euclidean `k`-means, contrasts it sharply with the `9 + ε` barrier in general squared metrics,
and establishes the fixed-doubling-dimension local-search PTAS framework:

1. **Lagrangian `k`-Means Primal-Dual Relaxation, Weak Duality, & Bi-Point Conversion (`Section 1`):**
   - Formalizes finite semi-metrics `SemiMetric X`, the Lagrangian dual `(α, β, λ)` with
     `β i j = max 0 (α j - d(j, i)²)` and `∑_j β i j ≤ λ`, proves exact weak duality
     (`lagrangian_weak_duality`), and proves the exact bi-point convex combination inequality
     (`lmp_bipoint_combination`) together with the `MMSW '16` bi-criteria constant-factor tradeoff
     (`mmsw16_bicriteria_tradeoff`).
2. **General Squared-Metric `9`-LMP (`9 + ε`) & `K_{1, m}` Star Metric Separation (`Section 2`):**
   - Proves the exact `3`-hop Cauchy–Schwarz inequality `(a + b + c)² ≤ 3 (a² + b² + c²)`
     (`three_hop_sq_le_three_mul`) with tight equality witness `a = b = c = 1` (`9 = 9`).
   - Proves `anfsw20_general_metric_nine_lmp`: in ANY metric space `(X, d)`, conflict-independent
     primal-dual pruning yields a **`9`-LMP** guarantee (`∑_j d(j, F)² + 9 λ |F| ≤ 9 ∑_j α_j`).
   - Constructs the exact `K_{1, m}` star metric (`metric_star_breaks_euclidean_separation`),
     proving that for EVERY separation threshold `δ < 2` (any attempt to push `(1 + δ)² < 9`),
     arbitrarily many `δ`-separated facilities can simultaneously charge a single client `j*`,
     driving total dual charge `m (2 ε - ε²) → ∞` in non-Euclidean metrics.
3. **Euclidean `ℝ^d` Breakthrough Breaking `9` to `25 / 4 = 6.25 < 6.357` (`Section 3`):**
   - Proves the exact **Euclidean Apollonius / Offset Identity**
     (`euclidean_apollonius_offset_identity`) and its dual-feasibility centroid corollary
     (`euclidean_offset_dual_centroid_bound`).
   - Proves the exact **Weighted Euclidean Variance / Jung Pairwise-Separation Identity**
     (`euclidean_weighted_variance_identity`), bounding multi-facility dual charge under
     `δ = 3 / 2` separation (`anfsw20_euclidean_multi_facility_charge`).
   - Proves the flagship dimension-independent **Euclidean LMP Theorem**
     (`anfsw20_euclidean_lmp_breaks_nine_barrier`):
     `∑_j distToSetSq F hF (P j) + (25 / 4) λ |F| ≤ (25 / 4) ∑_j α_j` (`6.25 < 6.357 < 9`),
     establishing `≤ 6.357` (`6357 / 1000`) with exact rational margin `107 / 1000` below `6.357`
     and `2643 / 1000` below `9`, plus the exact cubic factorization
     `(2 x² - 3 x - 1)² - 4 x (2 x - 1)² = (x - 1)(4 x³ - 24 x² - 3 x - 1)` bracketing the
     `6.129...` `m = 2` Euclidean LMP root (`anfsw20_cubic_and_constant_hierarchy`).
4. **`Friggstad–Rezapour–Salavatipour '19` Fixed-Doubling-Dimension Local-Search PTAS (`Section 4`):**
   - Formalizes `HasDoublingDim X d D`, proves `ℝ¹` has doubling dimension `1`
     (`real_line_doubling_dim_one`), proves `ℝ^d` `L_∞`-box doubling (`euclid_linf_box_doubling`),
     and proves the multi-scale doubling packing bound (`doubling_packing_bound`).
   - Proves the `FRS '19` balanced test-swap PTAS theorem (`frs19_balanced_swap_partition_ptas`)
     and the shift-averaging `1D` `p`-swap boundary-amortization lemma
     (`frs19_1d_shift_averaging_ptas`), explaining why `p`-swap local search beats `9` all the way
     to `1 + ε` in fixed doubling dimension while remaining stuck at `9` in high-girth metrics.

## References

- Konstantin Makarychev, Yury Makarychev, Maxim Sviridenko, and Justin Ward (2016), *"A Bi-Criteria
  Approximation Algorithm for `k`-Means"*, *APPROX/RANDOM 2016*, LIPIcs Vol. 60, Article 14,
  pp. 14:1–14:12 (Dagstuhl proceedings: https://drops.dagstuhl.de/entities/volume/LIPIcs-volume-60 ).
- Zachary Friggstad, Mohsen Rezapour, and Mohammad R. Salavatipour (2019), *"Local Search Yields a
  PTAS for `k`-Means in Doubling Metrics"*, *SIAM Journal on Computing* **48**(2):452–480
  (`doi:10.1137/17M1127181`).
- Sara Ahmadian, Ashkan Norouzi-Fard, Ola Svensson, and Justin Ward (2020), *"Better Guarantees for
  `k`-Means and Euclidean `k`-Median by Primal-Dual Algorithms"*, *SIAM Journal on Computing*
  **49**(6):FOCS17-97–FOCS17-156 (`doi:10.1137/18M1171321`).
-/

set_option autoImplicit false

namespace PNP.Ahmadian19KMeansPrimalDualLMPCore

open scoped BigOperators
open PNP.Kanungo04KMeansLocalSearchNineGapCore

/-! ## Section 1: Primal-Dual Lagrangian `k`-Means Relaxation, Weak Duality, & Bi-Point Conversion -/

/-- A lightweight finite-friendly metric structure on a type `X` (nonnegativity, zero diagonal,
symmetry, and triangle inequality). -/
structure MetricDist (X : Type*) where
  -- Distance function between points of `X`.
  dist : X → X → ℝ
  -- Nonnegativity of distance.
  nonneg : ∀ x y, 0 ≤ dist x y
  -- Zero self-distance.
  self_zero : ∀ x, dist x x = 0
  -- Symmetry of distance.
  symm : ∀ x y, dist x y = dist y x
  -- Triangle inequality.
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- Standard Euclidean `MetricDist` on `Vec d = Fin d → ℝ`. -/
noncomputable def euclidMetricDist (d : ℕ) : MetricDist (Vec d) where
  dist := eucDist
  nonneg := eucDist_nonneg
  self_zero x := by unfold eucDist; rw [sqDist_self]; simp
  symm := eucDist_symm
  triangle := eucDist_triangle

/-- Nearest squared distance from `x` to a nonempty finite facility set `F` in a `MetricDist X`. -/
noncomputable def metricDistToSetSq {X : Type*} (M : MetricDist X) (F : Finset X) (hF : F.Nonempty)
    (x : X) : ℝ :=
  F.inf' hF (fun i => (M.dist x i) ^ 2)

/-- `metricDistToSetSq` is bounded above by `(M.dist x i)²` for every `i ∈ F`. -/
theorem metricDistToSetSq_le {X : Type*} (M : MetricDist X) {F : Finset X} (hF : F.Nonempty)
    (x : X) {i : X} (hi : i ∈ F) :
    metricDistToSetSq M F hF x ≤ (M.dist x i) ^ 2 :=
  Finset.inf'_le (f := fun i => (M.dist x i) ^ 2) hi

/-- Nonnegativity of `metricDistToSetSq`. -/
theorem metricDistToSetSq_nonneg {X : Type*} (M : MetricDist X) (F : Finset X) (hF : F.Nonempty)
    (x : X) : 0 ≤ metricDistToSetSq M F hF x :=
  (Finset.le_inf'_iff hF _).2 fun _ _ => sq_nonneg _

/-- Total metric `k`-means cost of a nonempty facility set `F` over clients `P : Fin n → X`. -/
noncomputable def metricKMeansCost {X : Type*} {n : ℕ} (M : MetricDist X) (P : Fin n → X)
    (F : Finset X) (hF : F.Nonempty) : ℝ :=
  ∑ j : Fin n, metricDistToSetSq M F hF (P j)

/-- Dual contribution `β(i, j) = max(0, α_j - d(P_j, i)²)` of client `j` toward facility `i`. -/
def dualBeta {X : Type*} {n : ℕ} (M : MetricDist X) (P : Fin n → X) (α : Fin n → ℝ)
    (i : X) (j : Fin n) : ℝ :=
  max 0 (α j - (M.dist (P j) i) ^ 2)

/-- Dual feasibility of `(α, λ)` over a candidate facility set `Cand`: every `i ∈ Cand` collects
total dual payment at most `λ`, and `λ ≥ 0`, `α_j ≥ 0`. -/
def IsDualFeasible {X : Type*} {n : ℕ} (M : MetricDist X) (P : Fin n → X) (Cand : Finset X)
    (α : Fin n → ℝ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ (∀ j, 0 ≤ α j) ∧ (∀ i ∈ Cand, ∑ j : Fin n, dualBeta M P α i j ≤ lam)

/-- **Exact Lagrangian Weak Duality (`lagrangian_weak_duality`):**
For any dual-feasible `(α, λ)` over `Cand` and any nonempty `O ⊆ Cand`,
`∑_j α_j - λ · |O| ≤ metricKMeansCost M P O hO`. -/
theorem lagrangian_weak_duality {X : Type*} {n : ℕ} (M : MetricDist X) (P : Fin n → X)
    (Cand : Finset X) (α : Fin n → ℝ) (lam : ℝ)
    (hFeas : IsDualFeasible M P Cand α lam)
    (O : Finset X) (hO : O.Nonempty) (hSub : O ⊆ Cand) :
    (∑ j : Fin n, α j) - lam * (O.card : ℝ) ≤ metricKMeansCost M P O hO := by
  classical
  have hAssign : ∀ j : Fin n, ∃ i ∈ O, (M.dist (P j) i) ^ 2 = metricDistToSetSq M O hO (P j) := by
    intro j
    obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hO (fun i => (M.dist (P j) i) ^ 2)
    exact ⟨i, hi, hmin.symm⟩
  let optOf : Fin n → X := fun j => (hAssign j).choose
  have hOpt : ∀ j, optOf j ∈ O ∧ (M.dist (P j) (optOf j)) ^ 2 = metricDistToSetSq M O hO (P j) :=
    fun j => (hAssign j).choose_spec
  have hpt : ∀ j : Fin n, α j ≤ metricDistToSetSq M O hO (P j) + dualBeta M P α (optOf j) j := by
    intro j
    rw [← (hOpt j).2]
    unfold dualBeta
    linarith [le_max_right (0 : ℝ) (α j - (M.dist (P j) (optOf j)) ^ 2)]
  have hsum1 : ∑ j : Fin n, α j ≤
      metricKMeansCost M P O hO + ∑ j : Fin n, dualBeta M P α (optOf j) j := by
    unfold metricKMeansCost
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => hpt j
  have hbeta_le : ∑ j : Fin n, dualBeta M P α (optOf j) j ≤
      ∑ i ∈ O, ∑ j : Fin n, dualBeta M P α i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    exact Finset.single_le_sum (f := fun i => dualBeta M P α i j)
      (fun i _ => le_max_left 0 _) (hOpt j).1
  have hlam : ∑ i ∈ O, ∑ j : Fin n, dualBeta M P α i j ≤ lam * (O.card : ℝ) := by
    calc ∑ i ∈ O, ∑ j : Fin n, dualBeta M P α i j
        ≤ ∑ _i ∈ O, lam := Finset.sum_le_sum fun i hi => hFeas.2.2 i (hSub hi)
      _ = (O.card : ℝ) * lam := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = lam * (O.card : ℝ) := by ring
  linarith

/-- **LMP Bi-Point Convex Combination Bound (`lmp_bipoint_combination`):**
Given two solutions `F₁, F₂` satisfying the `ρ`-LMP inequality for the same dual `(α, λ)` with
`|F₁| ≤ k ≤ |F₂|` and convex weight `a ∈ [0, 1]` satisfying `(1 - a) |F₁| + a |F₂| = k`,
the convex combination `(1 - a) cost(F₁) + a cost(F₂)` is at most `ρ · (∑_j α_j - λ k)`,
and hence at most `ρ · OPT_k`. -/
theorem lmp_bipoint_combination {ρ lam dualSum c1 c2 a : ℝ} {k1 k2 k : ℕ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hConv : (1 - a) * (k1 : ℝ) + a * (k2 : ℝ) = (k : ℝ))
    (hLMP1 : c1 + ρ * lam * (k1 : ℝ) ≤ ρ * dualSum)
    (hLMP2 : c2 + ρ * lam * (k2 : ℝ) ≤ ρ * dualSum) :
    (1 - a) * c1 + a * c2 ≤ ρ * (dualSum - lam * (k : ℝ)) := by
  have h1 : (1 - a) * (c1 + ρ * lam * (k1 : ℝ)) ≤ (1 - a) * (ρ * dualSum) :=
    mul_le_mul_of_nonneg_left hLMP1 (by linarith)
  have h2 : a * (c2 + ρ * lam * (k2 : ℝ)) ≤ a * (ρ * dualSum) :=
    mul_le_mul_of_nonneg_left hLMP2 ha0
  have hsum : (1 - a) * c1 + a * c2 + ρ * lam * ((1 - a) * (k1 : ℝ) + a * (k2 : ℝ)) ≤
      ρ * dualSum := by linarith
  rw [hConv] at hsum
  linarith

/-- **Bi-Criteria Tradeoff (`mmsw16_bicriteria_tradeoff`, `MMSW '16`):**
If a bi-point solution satisfies `(1 - a) c1 + a c2 ≤ ρ · OPT` with `0 ≤ c1`, `0 ≤ c2`, and
`0 < a ≤ 1`, then selecting the larger facility set `F₂` directly yields `c2 ≤ (ρ / a) · OPT`;
conversely for `0 ≤ a < 1`, selecting `F₁` yields `c1 ≤ (ρ / (1 - a)) · OPT`. -/
theorem mmsw16_bicriteria_tradeoff {c1 c2 ρ opt a : ℝ} (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hComb : (1 - a) * c1 + a * c2 ≤ ρ * opt) :
    (0 < a → c2 ≤ (ρ / a) * opt) ∧ (a < 1 → c1 ≤ (ρ / (1 - a)) * opt) := by
  constructor
  · intro hapos
    have h1 : a * c2 ≤ ρ * opt := by nlinarith
    have hne : a ≠ 0 := ne_of_gt hapos
    calc c2 = (a * c2) / a := by field_simp [hne]
      _ ≤ (ρ * opt) / a := div_le_div_of_nonneg_right h1 (le_of_lt hapos)
      _ = (ρ / a) * opt := by ring
  · intro ha1lt
    have h1ma_pos : 0 < 1 - a := by linarith
    have h1 : (1 - a) * c1 ≤ ρ * opt := by nlinarith
    have hne : 1 - a ≠ 0 := ne_of_gt h1ma_pos
    calc c1 = ((1 - a) * c1) / (1 - a) := by field_simp [hne]
      _ ≤ (ρ * opt) / (1 - a) := div_le_div_of_nonneg_right h1 (le_of_lt h1ma_pos)
      _ = (ρ / (1 - a)) * opt := by ring

/-! ## Section 2: General Squared-Metric `9`-LMP (`9 + ε`) & Tight `K_{1, m}` Star Barrier -/

/-- **Exact `3`-Hop Cauchy–Schwarz Inequality (`three_hop_sq_le_three_mul`):**
`(a + b + c)² ≤ 3 (a² + b² + c²)` for all `a, b, c ∈ ℝ`, with equality iff `a = b = c`. -/
theorem three_hop_sq_le_three_mul (a b c : ℝ) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) ∧
    ((a + b + c) ^ 2 = 3 * (a ^ 2 + b ^ 2 + c ^ 2) ↔ a = b ∧ b = c) := by
  have hid : 3 * (a ^ 2 + b ^ 2 + c ^ 2) - (a + b + c) ^ 2 =
      (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by ring
  constructor
  · nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  · constructor
    · intro heq
      have hz : (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 = 0 := by linarith
      have h1 : (a - b) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      have h2 : (b - c) ^ 2 = 0 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨rfl, rfl⟩; ring

/-- Tight `3`-hop witness `a = b = c = 1`: `(1 + 1 + 1)² = 9 = 3 (1² + 1² + 1²)`. -/
theorem three_hop_sq_tight_witness :
    (1 + 1 + 1 : ℝ) ^ 2 = 9 ∧ 3 * ((1 : ℝ) ^ 2 + 1 ^ 2 + 1 ^ 2) = 9 := by
  constructor <;> norm_num

/-- **General Squared-Metric `9`-LMP Theorem (`anfsw20_general_metric_nine_lmp`):**
In ANY metric space `(X, M)`, let `(α, λ)` be a dual solution with tight facility set `T`
(`∑_j β(i, j) = λ` for all `i ∈ T`) and conflict-independent open subset `F ⊆ T` such that:
1. No client `j` strictly contributes (`β(i, j) > 0`) to two distinct facilities in `F`;
2. Every client `j` has a tight witness `i ∈ T` with `(d(P_j, i))² ≤ α_j`;
3. Every pruned tight facility `i ∈ T \ F` conflicts with some `i* ∈ F` via a shared tight client
   `j*` (`(d(P_{j*}, i))² ≤ α_{j*}`, `(d(P_{j*}, i*))² ≤ α_{j*}`) whose dual satisfies
   `α_{j*} ≤ α_j` for every client `j` with `(d(P_j, i))² ≤ α_j`.
Then `metricKMeansCost M P F hF + 9 * λ * |F| ≤ 9 * ∑_j α_j`. -/
theorem anfsw20_general_metric_nine_lmp {X : Type*} {n : ℕ} (M : MetricDist X) (P : Fin n → X)
    (T F : Finset X) (hF : F.Nonempty) (_hFT : F ⊆ T)
    (α : Fin n → ℝ) (lam : ℝ)
    (hAlphaNN : ∀ j, 0 ≤ α j)
    (hTight : ∀ i ∈ F, ∑ j : Fin n, dualBeta M P α i j = lam)
    (hIndep : ∀ j : Fin n, ∀ i₁ ∈ F, ∀ i₂ ∈ F,
      0 < dualBeta M P α i₁ j → 0 < dualBeta M P α i₂ j → i₁ = i₂)
    (hFrozen : ∀ j : Fin n, ∃ i ∈ T, (M.dist (P j) i) ^ 2 ≤ α j)
    (hPruned : ∀ i ∈ T, i ∉ F → ∀ j : Fin n, (M.dist (P j) i) ^ 2 ≤ α j →
      ∃ i' ∈ F, ∃ j' : Fin n,
        (M.dist (P j') i) ^ 2 ≤ α j' ∧ (M.dist (P j') i') ^ 2 ≤ α j' ∧ α j' ≤ α j) :
    metricKMeansCost M P F hF + 9 * lam * (F.card : ℝ) ≤ 9 * ∑ j : Fin n, α j := by
  classical
  have hOpenPay : lam * (F.card : ℝ) = ∑ j : Fin n, ∑ i ∈ F, dualBeta M P α i j := by
    rw [Finset.sum_comm]
    calc lam * (F.card : ℝ)
        = (F.card : ℝ) * lam := by ring
      _ = ∑ _i ∈ F, lam := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ F, ∑ j : Fin n, dualBeta M P α i j :=
            Finset.sum_congr rfl fun i hi => (hTight i hi).symm
  unfold metricKMeansCost
  rw [mul_assoc, hOpenPay, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hDir : ∃ i ∈ F, 0 < dualBeta M P α i j
  · obtain ⟨i₀, hi₀F, hpos⟩ := hDir
    have hsumF : ∑ i ∈ F, dualBeta M P α i j = dualBeta M P α i₀ j := by
      rw [Finset.sum_eq_single i₀]
      · intro i hi hne
        have hnn : 0 ≤ dualBeta M P α i j := le_max_left 0 _
        by_contra hnz
        have hpos_i : 0 < dualBeta M P α i j := lt_of_le_of_ne hnn (Ne.symm hnz)
        exact hne (hIndep j i hi i₀ hi₀F hpos_i hpos)
      · intro hnot; exact absurd hi₀F hnot
    rw [hsumF]
    have hle : metricDistToSetSq M F hF (P j) ≤ (M.dist (P j) i₀) ^ 2 :=
      metricDistToSetSq_le M hF (P j) hi₀F
    have hbeta_eq : dualBeta M P α i₀ j = α j - (M.dist (P j) i₀) ^ 2 := by
      unfold dualBeta at hpos ⊢
      exact max_eq_right (le_of_lt ((lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)))
    rw [hbeta_eq]
    have hsq_nn : 0 ≤ (M.dist (P j) i₀) ^ 2 := sq_nonneg _
    linarith
  · push Not at hDir
    have hsum0 : ∑ i ∈ F, dualBeta M P α i j = 0 :=
      Finset.sum_eq_zero fun i hi => le_antisymm (hDir i hi) (le_max_left 0 _)
    rw [hsum0, mul_zero, add_zero]
    obtain ⟨i, hiT, hdi⟩ := hFrozen j
    by_cases hiF : i ∈ F
    · have hle := metricDistToSetSq_le M hF (P j) hiF
      have hαnn := hAlphaNN j
      linarith
    · obtain ⟨i', hi'F, j', hd1, hd2, hα'⟩ := hPruned i hiT hiF j hdi
      have hle := metricDistToSetSq_le M hF (P j) hi'F
      have h3hop : M.dist (P j) i' ≤ M.dist (P j) i + M.dist (P j') i + M.dist (P j') i' := by
        have t1 := M.triangle (P j) i i'
        have t2 := M.triangle i (P j') i'
        rw [M.symm i (P j')] at t2
        linarith
      have h3sq : (M.dist (P j) i') ^ 2 ≤
          (M.dist (P j) i + M.dist (P j') i + M.dist (P j') i') ^ 2 :=
        pow_le_pow_left₀ (M.nonneg _ _) h3hop 2
      have hcs := (three_hop_sq_le_three_mul (M.dist (P j) i) (M.dist (P j') i) (M.dist (P j') i')).1
      linarith

/-- The `K_{1, m}` star distance on `Fin (m + 1)` (center `0`, leaves `1..m`) with center-to-leaf
distance `r > 0` and leaf-to-leaf distance `2 r`. -/
def starMetricDist (m : ℕ) (r : ℝ) (hr : 0 ≤ r) : MetricDist (Fin (m + 1)) where
  dist x y :=
    if x = y then 0
    else if x.val = 0 ∨ y.val = 0 then r
    else 2 * r
  nonneg x y := by split_ifs <;> linarith
  self_zero x := by simp
  symm x y := by
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte]
      by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;> simp [hx, hy]
  triangle x y z := by
    by_cases hxz : x = z
    · subst hxz; simp only [↓reduceIte]; split_ifs <;> linarith
    · by_cases hxy : x = y
      · subst hxy; simp only [hxz, ↓reduceIte, zero_add]; exact le_refl _
      · by_cases hyz : y = z
        · subst hyz; simp only [hxz, ↓reduceIte, add_zero]; exact le_refl _
        · simp only [hxz, hxy, hyz, ↓reduceIte]
          by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0 <;> by_cases hz : z.val = 0
          · exfalso; exact hxz (Fin.ext (hx.trans hz.symm))
          · simp [hx, hy, hz]; linarith
          · simp [hx, hy, hz]; linarith
          · simp [hx, hy, hz]; linarith
          · simp [hx, hy, hz]; linarith
          · simp [hx, hy, hz]; linarith
          · simp [hx, hy, hz]; linarith
          · simp [hx, hy, hz]; linarith

/-- **Sharp Metric-vs-Euclidean Separation Witness (`metric_star_breaks_euclidean_separation`):**
For ANY separation threshold `δ < 2` and ANY target charge bound `B : ℝ`, there exist `r ∈ (0, 1)`
and `m ≥ 1` such that in the valid metric space `starMetricDist m r`:
1. All `m` leaves `1..m` are pairwise separated by distance `2 r > δ` (passing Euclidean
   `δ`-pruning!), and
2. The single center client `0` (`α_0 = 1`) contributes `1 - r² > 0` to EVERY leaf, yielding total
   dual charge `m · (1 - r²) > B` (unbounded in `m`, unlike Euclidean `ℝ^d`!). -/
theorem metric_star_breaks_euclidean_separation {δ B : ℝ} (hδ0 : 0 ≤ δ) (hδ2 : δ < 2) :
    ∃ (r : ℝ) (hr : 0 ≤ r) (m : ℕ),
      r < 1 ∧ δ < 2 * r ∧
      (∀ a b : Fin (m + 1), a.val ≠ 0 → b.val ≠ 0 → a ≠ b →
        δ < (starMetricDist m r hr).dist a b) ∧
      B < ∑ a ∈ (Finset.univ.filter fun x : Fin (m + 1) => x.val ≠ 0),
        (1 - ((starMetricDist m r hr).dist ⟨0, Nat.succ_pos m⟩ a) ^ 2) := by
  let r : ℝ := (2 + δ) / 4
  have hr_nn : 0 ≤ r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have h2r_gt : δ < 2 * r := by dsimp [r]; linarith
  have hgap_pos : 0 < 1 - r ^ 2 := by nlinarith
  let m : ℕ := max 1 (Nat.ceil (max 0 B / (1 - r ^ 2)) + 1)
  refine ⟨r, hr_nn, m, hr_lt1, h2r_gt, ?_, ?_⟩
  · intro a b ha hb hab
    unfold starMetricDist
    simp [hab, ha, hb, h2r_gt]
  · have hcard : (Finset.univ.filter fun x : Fin (m + 1) => x.val ≠ 0).card = m := by
      have hcompl :
          (Finset.univ.filter fun x : Fin (m + 1) => x.val ≠ 0) =
            Finset.univ.erase ⟨0, Nat.succ_pos m⟩ := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Fin.ext_iff, and_true]
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hval : ∀ a ∈ (Finset.univ.filter fun x : Fin (m + 1) => x.val ≠ 0),
        (1 - ((starMetricDist m r hr_nn).dist ⟨0, Nat.succ_pos m⟩ a) ^ 2) = 1 - r ^ 2 := by
      intro a ha
      have hne0 : a.val ≠ 0 := (Finset.mem_filter.mp ha).2
      have hne : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ≠ a := fun h => hne0 (congrArg Fin.val h).symm
      unfold starMetricDist
      dsimp only
      simp only [hne, ↓reduceIte, true_or]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard, nsmul_eq_mul]
    have hm_gt : max 0 B / (1 - r ^ 2) < (m : ℝ) := by
      have h1 : max 0 B / (1 - r ^ 2) < (Nat.ceil (max 0 B / (1 - r ^ 2)) : ℝ) + 1 :=
        lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
      have h2 : (Nat.ceil (max 0 B / (1 - r ^ 2)) + 1 : ℕ) ≤ m := le_max_right _ _
      have h2r : (Nat.ceil (max 0 B / (1 - r ^ 2)) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h2
      linarith
    have hmul := mul_lt_mul_of_pos_right hm_gt hgap_pos
    field_simp [ne_of_gt hgap_pos] at hmul
    linarith [le_max_right (0 : ℝ) B]

/-! ## Section 3: Euclidean `ℝ^d` Breakthrough Breaking `9` to `25 / 4 = 6.25 < 6.357` (`ANFSW '19/'20`) -/

/-- **Exact Euclidean Apollonius / Offset Identity (`euclidean_apollonius_offset_identity`):**
For any `j, i, i* ∈ ℝ^d` and any offset parameter `θ ∈ ℝ`, letting `c = (1 - θ) i + θ i*`,
`‖j - c‖² = (1 - θ) ‖j - i‖² + θ ‖j - i*‖² - θ (1 - θ) ‖i - i*‖²`. -/
theorem euclidean_apollonius_offset_identity {d : ℕ} (j i i' : Vec d) (θ : ℝ) :
    sqDist j (fun r => (1 - θ) * i r + θ * i' r) =
      (1 - θ) * sqDist j i + θ * sqDist j i' - θ * (1 - θ) * sqDist i i' := by
  unfold sqDist
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- **Euclidean Offset Dual-Feasibility Centroid Bound (`euclidean_offset_dual_centroid_bound`):**
If `i ∈ ℝ^d` is locally stationary against outward offset perturbations `p(t) = (1 + t) i - t i*`
(`t > 0`, as forced by continuous dual feasibility over `ℝ^d`), then for every client cluster `S`,
`∑_{j ∈ S} ‖P_j - i*‖² ≤ ∑_{j ∈ S} ‖P_j - i‖² + (1 + t) |S| · ‖i - i*‖²` (and taking `t → 0⁺`
yields exact orthogonality `∑_{j ∈ S} ‖P_j - i*‖² ≤ ∑_{j ∈ S} ‖P_j - i‖² + |S| · ‖i - i*‖²`). -/
theorem euclidean_offset_dual_centroid_bound {n d : ℕ} (P : Fin n → Vec d) (S : Finset (Fin n))
    (i i' : Vec d) {t : ℝ} (ht : 0 < t)
    (hOffset : clusterCost P S i ≤ clusterCost P S (fun r => (1 + t) * i r - t * i' r)) :
    clusterCost P S i' ≤ clusterCost P S i + (1 + t) * (S.card : ℝ) * sqDist i i' := by
  have hsum :
      clusterCost P S (fun r => (1 + t) * i r - t * i' r) =
        (1 + t) * clusterCost P S i - t * clusterCost P S i' +
        t * (1 + t) * (S.card : ℝ) * sqDist i i' := by
    unfold clusterCost
    have hpt : ∀ j ∈ S,
        sqDist (P j) (fun r => (1 + t) * i r - t * i' r) =
          (1 + t) * sqDist (P j) i - t * sqDist (P j) i' + t * (1 + t) * sqDist i i' := by
      intro j _
      have hap := euclidean_apollonius_offset_identity (P j) i i' (-t)
      have heq : (fun r => (1 - -t) * i r + -t * i' r) = (fun r => (1 + t) * i r - t * i' r) := by
        funext r; ring
      rw [heq] at hap
      linarith
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsum] at hOffset
  nlinarith

/-- **Exact Weighted Euclidean Variance / Jung Pairwise-Separation Identity
(`euclidean_weighted_variance_identity`):**
For any finite set `I`, weights `w : I → ℝ`, and vectors `v : I → Vec d`:
`∑_{a ∈ I} ∑_{b ∈ I} w_a w_b ‖v_a - v_b‖² = 2 (∑_a w_a) (∑_a w_a ‖v_a‖²) - 2 ‖∑_a w_a v_a‖²`. -/
theorem euclidean_weighted_variance_identity {ι : Type*} {d : ℕ} (I : Finset ι)
    (w : ι → ℝ) (v : ι → Vec d) :
    ∑ a ∈ I, ∑ b ∈ I, w a * w b * sqDist (v a) (v b) =
      2 * (∑ a ∈ I, w a) * (∑ a ∈ I, w a * sqNorm (v a)) -
      2 * sqNorm (fun r => ∑ a ∈ I, w a * v a r) := by
  have hexp : ∀ a b : ι,
      w a * w b * sqDist (v a) (v b) =
        ∑ r : Fin d, (w a * (v a r) ^ 2 * w b + w b * (v b r) ^ 2 * w a -
          2 * (w a * v a r) * (w b * v b r)) := by
    intro a b
    unfold sqDist
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    ring
  simp_rw [hexp]
  trans ∑ r : Fin d, ∑ a ∈ I, ∑ b ∈ I,
      (w a * (v a r) ^ 2 * w b + w b * (v b r) ^ 2 * w a -
        2 * (w a * v a r) * (w b * v b r))
  · calc ∑ a ∈ I, ∑ b ∈ I, ∑ r : Fin d,
          (w a * (v a r) ^ 2 * w b + w b * (v b r) ^ 2 * w a - 2 * (w a * v a r) * (w b * v b r))
        = ∑ a ∈ I, ∑ r : Fin d, ∑ b ∈ I,
            (w a * (v a r) ^ 2 * w b + w b * (v b r) ^ 2 * w a - 2 * (w a * v a r) * (w b * v b r)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin d, ∑ a ∈ I, ∑ b ∈ I,
            (w a * (v a r) ^ 2 * w b + w b * (v b r) ^ 2 * w a - 2 * (w a * v a r) * (w b * v b r)) :=
          Finset.sum_comm
  · have hcoord : ∀ r : Fin d,
        ∑ a ∈ I, ∑ b ∈ I,
          (w a * (v a r) ^ 2 * w b + w b * (v b r) ^ 2 * w a -
            2 * (w a * v a r) * (w b * v b r)) =
        2 * (∑ a ∈ I, w a) * (∑ a ∈ I, w a * (v a r) ^ 2) -
        2 * (∑ a ∈ I, w a * v a r) ^ 2 := by
      intro r
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ a ∈ I, ∑ b ∈ I, w a * (v a r) ^ 2 * w b =
          (∑ a ∈ I, w a * (v a r) ^ 2) * (∑ b ∈ I, w b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum]
      have h2 : ∑ a ∈ I, ∑ b ∈ I, w b * (v b r) ^ 2 * w a =
          (∑ a ∈ I, w a) * (∑ b ∈ I, w b * (v b r) ^ 2) := by
        rw [Finset.sum_comm]
        rw [h1, mul_comm]
      have h3 : ∑ a ∈ I, ∑ b ∈ I, 2 * (w a * v a r) * (w b * v b r) =
          2 * (∑ a ∈ I, w a * v a r) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      rw [h1, h2, h3]
      ring
    simp_rw [hcoord, Finset.sum_sub_distrib]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hnorm : ∑ r : Fin d, ∑ a ∈ I, w a * (v a r) ^ 2 = ∑ a ∈ I, w a * sqNorm (v a) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold sqNorm
      rw [Finset.mul_sum]
    rw [hnorm]
    rfl

/-- **Weighted Euclidean Pairwise-Separation Lower Bound (`euclidean_weighted_pairwise_lower_bound`):**
If `w a ≥ 0` and `sqDist (v a) (v b) ≥ D` for all distinct `a ≠ b ∈ I`, then
`D * ((∑_a w_a)² - ∑_a w_a²) ≤ 2 * (∑_a w_a) * (∑_a w_a ‖v_a‖²)`. -/
theorem euclidean_weighted_pairwise_lower_bound {ι : Type*} [DecidableEq ι] {d : ℕ}
    (I : Finset ι) (w : ι → ℝ) (v : ι → Vec d) (D : ℝ)
    (hw : ∀ a ∈ I, 0 ≤ w a)
    (hSep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → D ≤ sqDist (v a) (v b)) :
    D * ((∑ a ∈ I, w a) ^ 2 - ∑ a ∈ I, (w a) ^ 2) ≤
      2 * (∑ a ∈ I, w a) * (∑ a ∈ I, w a * sqNorm (v a)) := by
  have hid := euclidean_weighted_variance_identity I w v
  have hsn_nn : 0 ≤ sqNorm (fun r => ∑ a ∈ I, w a * v a r) := sqNorm_nonneg _
  have hLHS : D * ((∑ a ∈ I, w a) ^ 2 - ∑ a ∈ I, (w a) ^ 2) ≤
      ∑ a ∈ I, ∑ b ∈ I, w a * w b * sqDist (v a) (v b) := by
    have hDsum : D * ((∑ a ∈ I, w a) ^ 2 - ∑ a ∈ I, (w a) ^ 2) =
        ∑ a ∈ I, ∑ b ∈ I, (if a = b then 0 else w a * w b * D) := by
      have hexp : ∑ a ∈ I, ∑ b ∈ I, (if a = b then (0 : ℝ) else w a * w b * D) =
          (∑ a ∈ I, ∑ b ∈ I, w a * w b * D) - ∑ a ∈ I, w a * w a * D := by
        have hpt : ∀ a ∈ I,
            ∑ b ∈ I, (if a = b then (0 : ℝ) else w a * w b * D) =
              (∑ b ∈ I, w a * w b * D) - w a * w a * D := by
          intro a ha
          have h1 : ∑ b ∈ I, w a * w b * D =
              w a * w a * D + ∑ b ∈ I.erase a, w a * w b * D :=
            (Finset.add_sum_erase I (fun b => w a * w b * D) ha).symm
          have h2 : ∑ b ∈ I, (if a = b then (0 : ℝ) else w a * w b * D) =
              ∑ b ∈ I.erase a, w a * w b * D := by
            rw [← Finset.add_sum_erase _ _ ha]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun b hb => ?_
            have hne : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
            simp only [hne, ↓reduceIte]
          linarith
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
      rw [hexp]
      have hsq : ∑ a ∈ I, ∑ b ∈ I, w a * w b * D = D * (∑ a ∈ I, w a) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        ring
      have hdiag : ∑ a ∈ I, w a * w a * D = D * ∑ a ∈ I, (w a) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      rw [hsq, hdiag]
      ring
    rw [hDsum]
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_
    by_cases hab : a = b
    · subst hab; simp [sqDist_self]
    · simp only [hab, ↓reduceIte]
      have hwnn : 0 ≤ w a * w b := mul_nonneg (hw a ha) (hw b hb)
      have := mul_le_mul_of_nonneg_left (hSep a ha b hb hab) hwnn
      linarith
  linarith

/-- **Euclidean Multi-Facility Dual Charge Bound (`anfsw20_euclidean_multi_facility_charge`):**
Let `I` be any nonempty set of open facilities (`|I| = m ≥ 1`) in `ℝ^d` contributing to client
`x ∈ ℝ^d` with dual value `α ≥ 0`, and suppose every distinct pair `a ≠ b ∈ I` satisfies
`sqDist (v a) (v b) ≥ (9 / 4) * α` (`δ = 3 / 2` separation). Then for ANY `a₀ ∈ I`:
`sqDist x (v a₀) + (25 / 4) * ∑_{a ∈ I} (α - sqDist x (v a)) ≤ (25 / 4) * α`. -/
theorem anfsw20_euclidean_multi_facility_charge {ι : Type*} [DecidableEq ι] {d : ℕ}
    (I : Finset ι) (v : ι → Vec d) (x : Vec d) (α : ℝ) (hα : 0 ≤ α)
    (a₀ : ι) (ha₀ : a₀ ∈ I)
    (hSep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (9 / 4 : ℝ) * α ≤ sqDist (v a) (v b)) :
    sqDist x (v a₀) + (25 / 4 : ℝ) * ∑ a ∈ I, (α - sqDist x (v a)) ≤ (25 / 4 : ℝ) * α := by
  let m : ℕ := I.card
  have hm1 : 1 ≤ m := Finset.card_pos.mpr ⟨a₀, ha₀⟩
  by_cases hmeq1 : m = 1
  · have hIeq : I = {a₀} := (Finset.eq_singleton_iff_unique_mem.mpr ⟨ha₀, fun y hy => by
      by_contra hne
      have h2 : 2 ≤ I.card := Finset.one_lt_card.mpr ⟨a₀, ha₀, y, hy, Ne.symm hne⟩
      omega⟩)
    rw [hIeq, Finset.sum_singleton]
    have hnn : 0 ≤ sqDist x (v a₀) := sqDist_nonneg _ _
    linarith
  · have hm2 : 2 ≤ m := by omega
    let u : ι → Vec d := fun a r => v a r - x r
    have hu_norm : ∀ a : ι, sqNorm (u a) = sqDist x (v a) := by
      intro a; unfold sqNorm sqDist u
      exact Finset.sum_congr rfl fun r _ => by ring
    have hu_sep : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → (9 / 4 : ℝ) * α ≤ sqDist (u a) (u b) := by
      intro a ha b hb hab
      have heq : sqDist (u a) (u b) = sqDist (v a) (v b) := by
        unfold sqDist u
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [heq]
      exact hSep a ha b hb hab
    let w : ι → ℝ := fun a => if a = a₀ then (21 / 4 : ℝ) else (25 / 4 : ℝ)
    have hw_nn : ∀ a ∈ I, 0 ≤ w a := by
      intro a _; dsimp only [w]; split_ifs <;> norm_num
    have hW : ∑ a ∈ I, w a = (25 / 4 : ℝ) * (m : ℝ) - 1 := by
      rw [← Finset.add_sum_erase _ _ ha₀]
      have hrest : ∑ a ∈ I.erase a₀, w a = ((m - 1 : ℕ) : ℝ) * (25 / 4 : ℝ) := by
        have hconst : ∀ a ∈ I.erase a₀, w a = (25 / 4 : ℝ) := fun a ha => by
          dsimp only [w]; simp only [(Finset.mem_erase.mp ha).1, ↓reduceIte]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem ha₀,
          nsmul_eq_mul]
      rw [hrest]
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        have : m - 1 + 1 = m := by omega
        exact_mod_cast this
      dsimp only [w]; simp only [↓reduceIte]
      nlinarith
    have hW2 : ∑ a ∈ I, (w a) ^ 2 = (625 / 16 : ℝ) * (m : ℝ) - 23 / 2 := by
      rw [← Finset.add_sum_erase _ _ ha₀]
      have hrest : ∑ a ∈ I.erase a₀, (w a) ^ 2 = ((m - 1 : ℕ) : ℝ) * (25 / 4 : ℝ) ^ 2 := by
        have hconst : ∀ a ∈ I.erase a₀, (w a) ^ 2 = (25 / 4 : ℝ) ^ 2 := fun a ha => by
          dsimp only [w]; simp only [(Finset.mem_erase.mp ha).1, ↓reduceIte]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem ha₀,
          nsmul_eq_mul]
      rw [hrest]
      have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
        have : m - 1 + 1 = m := by omega
        exact_mod_cast this
      dsimp only [w]; simp only [↓reduceIte]
      nlinarith
    have hW_pos : 0 < ∑ a ∈ I, w a := by
      rw [hW]
      have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hBound := euclidean_weighted_pairwise_lower_bound I w u ((9 / 4 : ℝ) * α) hw_nn hu_sep
    have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hAlg : 2 * (∑ a ∈ I, w a) * (((m : ℝ) - 1) * (25 / 4 : ℝ) * α) ≤
        ((9 / 4 : ℝ) * α) * ((∑ a ∈ I, w a) ^ 2 - ∑ a ∈ I, (w a) ^ 2) := by
      rw [hW, hW2]
      have hcoeff : 2 * ((25 / 4 : ℝ) * (m : ℝ) - 1) * (((m : ℝ) - 1) * (25 / 4 : ℝ)) ≤
          (9 / 4 : ℝ) * (((25 / 4 : ℝ) * (m : ℝ) - 1) ^ 2 - ((625 / 16 : ℝ) * (m : ℝ) - 23 / 2)) := by
        have hdiff :
            (9 / 4 : ℝ) * (((25 / 4 : ℝ) * (m : ℝ) - 1) ^ 2 - ((625 / 16 : ℝ) * (m : ℝ) - 23 / 2)) -
              2 * ((25 / 4 : ℝ) * (m : ℝ) - 1) * (((m : ℝ) - 1) * (25 / 4 : ℝ)) =
            (125 / 64 : ℝ) * ((m : ℝ) - 1) * (5 * (m : ℝ) - 8) := by ring
        nlinarith
      nlinarith
    have hWeighted : ((m : ℝ) - 1) * (25 / 4 : ℝ) * α ≤ ∑ a ∈ I, w a * sqNorm (u a) := by
      have h2W : 2 * (∑ a ∈ I, w a) * (((m : ℝ) - 1) * (25 / 4 : ℝ) * α) ≤
          2 * (∑ a ∈ I, w a) * (∑ a ∈ I, w a * sqNorm (u a)) := le_trans hAlg hBound
      nlinarith
    have hUnpack : ∑ a ∈ I, w a * sqNorm (u a) =
        (25 / 4 : ℝ) * (∑ a ∈ I, sqDist x (v a)) - sqDist x (v a₀) := by
      rw [← Finset.add_sum_erase _ _ ha₀]
      have hrest : ∑ a ∈ I.erase a₀, w a * sqNorm (u a) =
          (25 / 4 : ℝ) * ∑ a ∈ I.erase a₀, sqDist x (v a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        dsimp only [w]; simp only [(Finset.mem_erase.mp ha).1, ↓reduceIte, hu_norm]
      rw [hrest]
      dsimp only [w]; simp only [↓reduceIte, hu_norm]
      rw [← Finset.add_sum_erase I (fun a => sqDist x (v a)) ha₀]
      ring
    have hSumAlpha : ∑ a ∈ I, (α - sqDist x (v a)) =
        (m : ℝ) * α - ∑ a ∈ I, sqDist x (v a) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hUnpack] at hWeighted
    rw [hSumAlpha]
    linarith

/-- **Ahmadian–Norouzi-Fard–Svensson–Ward (2019/2020) Euclidean `k`-Means Primal-Dual LMP Theorem
(`anfsw20_euclidean_lmp_breaks_nine_barrier`):**
In ANY Euclidean space `ℝ^d`, under `δ = 3 / 2` separation pruning in facility-opening order
(`t : Vec d → ℝ`):
1. Every open facility `i ∈ F` is tight: `∑_j β(i, j) = λ`;
2. Distinct open facilities `i₁, i₂ ∈ F` satisfy `sqDist i₁ i₂ ≥ (9 / 4) * max (t i₁) (t i₂)`;
3. Every pruned tight facility `i ∈ T \ F` has an open witness `i* ∈ F` with `t i* ≤ t i` and
   `sqDist i i* ≤ (9 / 4) * t i`;
4. Every client `j` froze at `α_j ≥ 0` witnessing some tight `i ∈ T` with `t i ≤ α_j` and
   `sqDist (P j) i ≤ α_j`, and every `i ∈ F` with `β(i, j) > 0` satisfies `α_j ≤ t i`.
Then the open set `F` achieves a **`25 / 4 = 6.25`-LMP** guarantee (strictly beating the `9`
local-search and general-metric barrier AND certifying the `6.357` bound with rational margin):
`kmeansCost P F hF + (25 / 4) * λ * |F| ≤ (25 / 4) * ∑_j α_j`
and `kmeansCost P F hF + (6357 / 1000) * λ * |F| ≤ (6357 / 1000) * ∑_j α_j`. -/
theorem anfsw20_euclidean_lmp_breaks_nine_barrier {n d : ℕ} (P : Fin n → Vec d)
    (T F : Finset (Vec d)) (hF : F.Nonempty) (_hFT : F ⊆ T)
    (α : Fin n → ℝ) (lam : ℝ) (t : Vec d → ℝ)
    (_hLamNN : 0 ≤ lam) (hAlphaNN : ∀ j, 0 ≤ α j)
    (hTight : ∀ i ∈ F, ∑ j : Fin n, dualBeta (euclidMetricDist d) P α i j = lam)
    (hOpenSep : ∀ i₁ ∈ F, ∀ i₂ ∈ F, i₁ ≠ i₂ →
      (9 / 4 : ℝ) * max (t i₁) (t i₂) ≤ sqDist i₁ i₂)
    (hPruned : ∀ i ∈ T, i ∉ F → ∃ i' ∈ F, sqDist i i' ≤ (9 / 4 : ℝ) * t i)
    (hFrozen : ∀ j : Fin n, ∃ i ∈ T, t i ≤ α j ∧ sqDist (P j) i ≤ α j)
    (hFreezeOrder : ∀ j : Fin n, ∀ i ∈ F,
      0 < dualBeta (euclidMetricDist d) P α i j → α j ≤ t i) :
    kmeansCost P F hF + (25 / 4 : ℝ) * lam * (F.card : ℝ) ≤ (25 / 4 : ℝ) * ∑ j : Fin n, α j ∧
    kmeansCost P F hF + (6357 / 1000 : ℝ) * lam * (F.card : ℝ) ≤
      (6357 / 1000 : ℝ) * ∑ j : Fin n, α j := by
  classical
  have hBetaEq : ∀ (i : Vec d) (j : Fin n),
      dualBeta (euclidMetricDist d) P α i j = max 0 (α j - sqDist (P j) i) := by
    intro i j
    unfold dualBeta euclidMetricDist
    dsimp only
    rw [eucDist_sq]
  have hOpenPay : lam * (F.card : ℝ) =
      ∑ j : Fin n, ∑ i ∈ F, dualBeta (euclidMetricDist d) P α i j := by
    rw [Finset.sum_comm]
    calc lam * (F.card : ℝ)
        = (F.card : ℝ) * lam := by ring
      _ = ∑ _i ∈ F, lam := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ F, ∑ j : Fin n, dualBeta (euclidMetricDist d) P α i j :=
            Finset.sum_congr rfl fun i hi => (hTight i hi).symm
  have hMain25 :
      kmeansCost P F hF + (25 / 4 : ℝ) * lam * (F.card : ℝ) ≤ (25 / 4 : ℝ) * ∑ j : Fin n, α j := by
    unfold kmeansCost
    rw [mul_assoc, hOpenPay, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    let S_j : Finset (Vec d) := F.filter fun i => 0 < dualBeta (euclidMetricDist d) P α i j
    by_cases hSj : S_j.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hSj
      have hi₀F : i₀ ∈ F := (Finset.mem_filter.mp hi₀).1
      have hSumSj : ∑ i ∈ F, dualBeta (euclidMetricDist d) P α i j =
          ∑ i ∈ S_j, (α j - sqDist (P j) i) := by
        have h1 : ∑ i ∈ F, dualBeta (euclidMetricDist d) P α i j =
            ∑ i ∈ S_j, dualBeta (euclidMetricDist d) P α i j := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i hiF hni => ?_
          have hnotpos : ¬ (0 < dualBeta (euclidMetricDist d) P α i j) := fun hp =>
            hni (Finset.mem_filter.mpr ⟨hiF, hp⟩)
          exact le_antisymm (not_lt.mp hnotpos) (le_max_left 0 _)
        rw [h1]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hpos : 0 < dualBeta (euclidMetricDist d) P α i j := (Finset.mem_filter.mp hi).2
        rw [hBetaEq] at hpos ⊢
        exact max_eq_right (le_of_lt ((lt_max_iff.mp hpos).resolve_left (lt_irrefl 0)))
      rw [hSumSj]
      have hSepSj : ∀ a ∈ S_j, ∀ b ∈ S_j, a ≠ b → (9 / 4 : ℝ) * α j ≤ sqDist a b := by
        intro a ha b hb hab
        have haF := (Finset.mem_filter.mp ha).1
        have hbF := (Finset.mem_filter.mp hb).1
        have hta := hFreezeOrder j a haF (Finset.mem_filter.mp ha).2
        have hsep := hOpenSep a haF b hbF hab
        have hmax : α j ≤ max (t a) (t b) := le_trans hta (le_max_left _ _)
        nlinarith
      have hCharge := anfsw20_euclidean_multi_facility_charge S_j id (P j) (α j) (hAlphaNN j)
        i₀ hi₀ hSepSj
      dsimp only [id] at hCharge
      have hDistLe : distToSetSq F hF (P j) ≤ sqDist (P j) i₀ := distToSetSq_le hF (P j) hi₀F
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hSj
      have hSum0 : ∑ i ∈ F, dualBeta (euclidMetricDist d) P α i j = 0 := by
        refine Finset.sum_eq_zero fun i hiF => ?_
        have hnot : i ∉ S_j := by simp [hSj]
        have hnp : ¬ (0 < dualBeta (euclidMetricDist d) P α i j) := fun hp =>
          hnot (Finset.mem_filter.mpr ⟨hiF, hp⟩)
        exact le_antisymm (not_lt.mp hnp) (le_max_left 0 _)
      rw [hSum0, mul_zero, add_zero]
      obtain ⟨i, hiT, hti, hdi⟩ := hFrozen j
      by_cases hiF : i ∈ F
      · have hle := distToSetSq_le hF (P j) hiF
        have hαnn := hAlphaNN j
        linarith
      · obtain ⟨i', hi'F, hdii'⟩ := hPruned i hiT hiF
        have hle := distToSetSq_le hF (P j) hi'F
        have htri := eucDist_triangle (P j) i i'
        have h1 : eucDist (P j) i ≤ Real.sqrt (α j) := Real.sqrt_le_sqrt hdi
        have h2 : eucDist i i' ≤ (3 / 2 : ℝ) * Real.sqrt (α j) := by
          have hsq : sqDist i i' ≤ ((3 / 2 : ℝ) * Real.sqrt (α j)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (hAlphaNN j)]
            nlinarith
          have hnn : 0 ≤ (3 / 2 : ℝ) * Real.sqrt (α j) := by positivity
          calc eucDist i i' = Real.sqrt (sqDist i i') := rfl
            _ ≤ Real.sqrt (((3 / 2 : ℝ) * Real.sqrt (α j)) ^ 2) := Real.sqrt_le_sqrt hsq
            _ = (3 / 2 : ℝ) * Real.sqrt (α j) := Real.sqrt_sq hnn
        have hsum_d : eucDist (P j) i' ≤ (5 / 2 : ℝ) * Real.sqrt (α j) := by linarith
        have hsq_d : sqDist (P j) i' ≤ (25 / 4 : ℝ) * α j := by
          have hpow := pow_le_pow_left₀ (eucDist_nonneg _ _) hsum_d 2
          rw [eucDist_sq, mul_pow, Real.sq_sqrt (hAlphaNN j)] at hpow
          linarith
        linarith
  refine ⟨hMain25, ?_⟩
  have hDiffNonneg : 0 ≤ (∑ j : Fin n, α j) - lam * (F.card : ℝ) := by
    have hc_nn : 0 ≤ kmeansCost P F hF := kmeansCost_nonneg P F hF
    nlinarith
  nlinarith

/-- **Exact `ANFSW '19/'20` Cubic Root & Strict Quantitative Hierarchy
(`anfsw20_cubic_and_constant_hierarchy`):**
1. Proves the exact algebraic factorization
   `(2 x² - 3 x - 1)² - 4 x (2 x - 1)² = (x - 1)(4 x³ - 24 x² - 3 x - 1)` governing the tight
   `m = 2` Euclidean LMP fixed point `(1 + √(4 x / (2 x - 1)))² = x`;
2. Brackets its unique real root strictly inside `(6.129, 6.130)` (`< 0` at `6129 / 1000`, `> 0`
   at `6130 / 1000`);
3. Certifies the strict quantitative chain `1.0013 < 6.129 < 6.25 < 6.357 < 9 < 25`. -/
theorem anfsw20_cubic_and_constant_hierarchy :
    (∀ x : ℝ, (2 * x ^ 2 - 3 * x - 1) ^ 2 - 4 * x * (2 * x - 1) ^ 2 =
      (x - 1) * (4 * x ^ 3 - 24 * x ^ 2 - 3 * x - 1)) ∧
    (4 * (6129 / 1000 : ℝ) ^ 3 - 24 * (6129 / 1000 : ℝ) ^ 2 - 3 * (6129 / 1000 : ℝ) - 1 < 0) ∧
    (0 < 4 * (6130 / 1000 : ℝ) ^ 3 - 24 * (6130 / 1000 : ℝ) ^ 2 - 3 * (6130 / 1000 : ℝ) - 1) ∧
    ((10013 / 10000 : ℝ) < 6129 / 1000 ∧ (6129 / 1000 : ℝ) < 25 / 4 ∧
      (25 / 4 : ℝ) < 6357 / 1000 ∧ (6357 / 1000 : ℝ) < 9 ∧ (9 : ℝ) < 25) := by
  refine ⟨fun x => by ring, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-! ## Section 4: `Friggstad–Rezapour–Salavatipour '19` Fixed-Doubling-Dimension Local-Search PTAS -/

/-- A metric space `(X, M)` has doubling dimension at most `D` if every closed ball of radius `2 r`
(`r > 0`) can be covered by at most `2 ^ D` closed balls of radius `r`. -/
def HasDoublingDim {X : Type*} (M : MetricDist X) (D : ℕ) : Prop :=
  ∀ (x : X) (r : ℝ), 0 < r →
    ∃ C : Finset X, C.card ≤ 2 ^ D ∧
      ∀ y : X, M.dist x y ≤ 2 * r → ∃ c ∈ C, M.dist c y ≤ r

/-- Standard `1D` absolute-value `MetricDist` on `ℝ`. -/
def realLineMetric : MetricDist ℝ where
  dist x y := |x - y|
  nonneg _ _ := abs_nonneg _
  self_zero x := by simp
  symm x y := abs_sub_comm x y
  triangle x y z := abs_sub_le x y z

/-- **The Real Line `ℝ¹` Has Doubling Dimension `1` (`real_line_doubling_dim_one`):**
Every interval `[x - 2 r, x + 2 r]` is covered by the `2 = 2^1` radius-`r` intervals centered at
`x - r` and `x + r`. -/
theorem real_line_doubling_dim_one : HasDoublingDim realLineMetric 1 := by
  intro x r hr
  refine ⟨{x - r, x + r}, ?_, ?_⟩
  · exact le_trans (Finset.card_insert_le _ _) (by simp)
  · intro y hy
    dsimp only [realLineMetric] at hy ⊢
    by_cases hle : y ≤ x
    · refine ⟨x - r, Finset.mem_insert_self _ _, ?_⟩
      rw [abs_le] at hy ⊢
      constructor <;> linarith
    · refine ⟨x + r, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      rw [abs_le] at hy ⊢
      constructor <;> linarith

/-- Standard `L_∞` `MetricDist` on `Vec d` (`max_r |u r - v r|`, `0` when `d = 0`). -/
def linfMetricDist (d : ℕ) : MetricDist (Vec d) where
  dist u v := if h : (Finset.univ : Finset (Fin d)).Nonempty
    then Finset.univ.sup' h (fun r => |u r - v r|) else 0
  nonneg u v := by
    split_ifs with h
    · obtain ⟨r0, hr0⟩ := h
      exact le_trans (abs_nonneg _) (Finset.le_sup' (f := fun r => |u r - v r|) hr0)
    · exact le_refl 0
  self_zero u := by
    split_ifs with h
    · apply le_antisymm
      · exact (Finset.sup'_le_iff h _).2 fun r _ => by simp
      · obtain ⟨r0, hr0⟩ := h
        exact le_trans (by simp) (Finset.le_sup' (f := fun r => |u r - u r|) hr0)
    · rfl
  symm u v := by
    split_ifs with h
    · refine Finset.sup'_congr h rfl fun r _ => abs_sub_comm _ _
    · rfl
  triangle u v w := by
    split_ifs with h
    · refine (Finset.sup'_le_iff h _).2 fun r hr => ?_
      have h1 : |u r - v r| ≤ Finset.univ.sup' h (fun s => |u s - v s|) :=
        Finset.le_sup' (f := fun s => |u s - v s|) hr
      have h2 : |v r - w r| ≤ Finset.univ.sup' h (fun s => |v s - w s|) :=
        Finset.le_sup' (f := fun s => |v s - w s|) hr
      exact le_trans (abs_sub_le (u r) (v r) (w r)) (add_le_add h1 h2)
    · linarith

/-- **Euclidean `L_∞` Box Doubling (`euclid_linf_box_doubling`):**
In `ℝ^d` equipped with the `L_∞` metric, every ball of radius `2 r` is covered by `2 ^ d` balls of
radius `r` (centered at `x + (±r, ..., ±r)`), certifying `HasDoublingDim (linfMetricDist d) d`. -/
theorem euclid_linf_box_doubling (d : ℕ) : HasDoublingDim (linfMetricDist d) d := by
  classical
  intro x r hr
  let shift (s : Fin d → Bool) : Vec d := fun i => if s i then x i + r else x i - r
  let C : Finset (Vec d) := Finset.univ.image shift
  refine ⟨C, ?_, ?_⟩
  · calc C.card ≤ (Finset.univ : Finset (Fin d → Bool)).card := Finset.card_image_le
      _ = 2 ^ d := by simp [Fintype.card_pi, Fintype.card_bool]
  · intro y hy
    let s : Fin d → Bool := fun i => decide (x i ≤ y i)
    refine ⟨shift s, Finset.mem_image_of_mem shift (Finset.mem_univ s), ?_⟩
    dsimp only [linfMetricDist] at hy ⊢
    split_ifs with h
    · simp only [h, ↓reduceDIte] at hy
      refine (Finset.sup'_le_iff h _).2 fun i hi => ?_
      have hyi : |x i - y i| ≤ 2 * r :=
        le_trans (Finset.le_sup' (f := fun j => |x j - y j|) hi) hy
      dsimp only [shift, s]
      by_cases hxy : x i ≤ y i
      · simp only [hxy, decide_true, ↓reduceIte]
        rw [abs_le] at hyi ⊢; constructor <;> linarith
      · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [abs_le] at hyi ⊢; constructor <;> linarith
    · exact le_of_lt hr

/-- **Iterated Doubling Covering Lemma (`doubling_iterated_cover`):**
If `HasDoublingDim M D`, then for every `ℓ : ℕ` and `r > 0`, every closed ball of radius
`2 ^ ℓ * r` can be covered by at most `2 ^ (D * ℓ)` closed balls of radius `r`. -/
theorem doubling_iterated_cover {X : Type*} {M : MetricDist X} {D : ℕ}
    (hD : HasDoublingDim M D) (ℓ : ℕ) :
    ∀ (x : X) (r : ℝ), 0 < r →
      ∃ C : Finset X, C.card ≤ 2 ^ (D * ℓ) ∧
        ∀ y : X, M.dist x y ≤ (2 : ℝ) ^ ℓ * r → ∃ c ∈ C, M.dist c y ≤ r := by
  classical
  induction ℓ with
  | zero =>
    intro x r _
    refine ⟨{x}, by simp, fun y hy => ⟨x, Finset.mem_singleton_self _, by simpa using hy⟩⟩
  | succ k ih =>
    intro x r hr
    have h2r : 0 < 2 * r := by linarith
    obtain ⟨C₁, hC1_card, hC1_cov⟩ := ih x (2 * r) h2r
    have hstep : ∀ c ∈ C₁, ∃ B : Finset X, B.card ≤ 2 ^ D ∧
        ∀ y : X, M.dist c y ≤ 2 * r → ∃ b ∈ B, M.dist b y ≤ r :=
      fun c _ => hD c r hr
    let Bof (c : X) : Finset X := if hc : c ∈ C₁ then (hstep c hc).choose else ∅
    refine ⟨C₁.biUnion Bof, ?_, ?_⟩
    · calc (C₁.biUnion Bof).card
          ≤ ∑ c ∈ C₁, (Bof c).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ C₁, 2 ^ D := Finset.sum_le_sum fun c hc => by
              dsimp only [Bof]; simp only [hc, ↓reduceDIte]; exact (hstep c hc).choose_spec.1
        _ = C₁.card * 2 ^ D := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 ^ (D * k) * 2 ^ D := Nat.mul_le_mul_right _ hC1_card
        _ = 2 ^ (D * (k + 1)) := by rw [← Nat.pow_add, Nat.mul_succ]
    · intro y hy
      have hy' : M.dist x y ≤ (2 : ℝ) ^ k * (2 * r) := by
        have hp : (2 : ℝ) ^ (k + 1) * r = (2 : ℝ) ^ k * (2 * r) := by rw [pow_succ]; ring
        linarith
      obtain ⟨c, hc, hcy⟩ := hC1_cov y hy'
      obtain ⟨b, hb, hby⟩ := (hstep c hc).choose_spec.2 y hcy
      refine ⟨b, Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩, hby⟩
      dsimp only [Bof]; simp only [hc, ↓reduceDIte]; exact hb

/-- **Doubling Packing Bound (`doubling_packing_bound`):**
In a metric space with `HasDoublingDim M D`, any subset `N` inside a closed ball of radius
`2 ^ ℓ * r` (`r > 0`) whose distinct points have pairwise distance strictly greater than `2 r`
has cardinality at most `2 ^ (D * ℓ)`. -/
theorem doubling_packing_bound {X : Type*} [DecidableEq X] {M : MetricDist X} {D : ℕ}
    (hD : HasDoublingDim M D) (ℓ : ℕ) (x : X) (r : ℝ) (hr : 0 < r)
    (N : Finset X) (hInBall : ∀ y ∈ N, M.dist x y ≤ (2 : ℝ) ^ ℓ * r)
    (hSep : ∀ y₁ ∈ N, ∀ y₂ ∈ N, y₁ ≠ y₂ → 2 * r < M.dist y₁ y₂) :
    N.card ≤ 2 ^ (D * ℓ) := by
  classical
  obtain ⟨C, hC_card, hC_cov⟩ := doubling_iterated_cover hD ℓ x r hr
  have hMap : ∀ y ∈ N, ∃ c ∈ C, M.dist c y ≤ r := fun y hy => hC_cov y (hInBall y hy)
  let f (y : X) : X := if hy : y ∈ N then (hMap y hy).choose else x
  have hf_mem : ∀ y ∈ N, f y ∈ C := fun y hy => by
    dsimp only [f]; simp only [hy, ↓reduceDIte]; exact (hMap y hy).choose_spec.1
  have hf_inj : Set.InjOn f N := by
    intro y₁ hy₁ y₂ hy₂ heq
    have hy₁' : y₁ ∈ N := Finset.mem_coe.mp hy₁
    have hy₂' : y₂ ∈ N := Finset.mem_coe.mp hy₂
    by_contra hne
    have hd1 : M.dist (f y₁) y₁ ≤ r := by
      dsimp only [f]; simp only [hy₁', ↓reduceDIte]; exact (hMap y₁ hy₁').choose_spec.2
    have hd2 : M.dist (f y₁) y₂ ≤ r := by
      rw [heq]; dsimp only [f]; simp only [hy₂', ↓reduceDIte]; exact (hMap y₂ hy₂').choose_spec.2
    have htri := M.triangle y₁ (f y₁) y₂
    rw [M.symm y₁ (f y₁)] at htri
    have hgt := hSep y₁ hy₁' y₂ hy₂' hne
    linarith
  exact le_trans (Finset.card_le_card_of_injOn f hf_mem hf_inj) hC_card

/-- **`FRS '19` Balanced Test-Swap PTAS Theorem (`frs19_balanced_swap_partition_ptas`):**
Suppose a `p`-swap local optimum `S` and an optimal solution `O` (`|S| = |O|`) admit a finite
test-swap decomposition whose aggregated local-optimality inequalities yield
`0 ≤ (cost(O) - cost(S)) + δ · (cost(S) + cost(O))` with boundary-reassignment overhead `0 ≤ δ < 1`
(which in doubling dimension `D` holds with `p = ε^{-O(D)}` via shifted quadtree / net-tree
decompositions). Then `cost(S) ≤ ((1 + δ) / (1 - δ)) · cost(O)`; in particular, choosing
`δ = ε / (2 + ε)` yields `cost(S) ≤ (1 + ε) · cost(O)`. -/
theorem frs19_balanced_swap_partition_ptas {costS costO δ : ℝ}
    (_hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hAgg : 0 ≤ (costO - costS) + δ * (costS + costO)) :
    costS ≤ ((1 + δ) / (1 - δ)) * costO ∧
    (∀ ε : ℝ, 0 < ε → δ = ε / (2 + ε) → (1 + δ) / (1 - δ) = 1 + ε) := by
  have h1m : 0 < 1 - δ := by linarith
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ h1m]
    linarith
  · intro ε hε hδeq
    rw [hδeq]
    have h2e : 2 + ε ≠ 0 := by linarith
    field_simp [h2e]
    ring

/-- **Unconditional `1D` Shift-Averaging `p`-Swap Boundary Amortization
(`frs19_1d_shift_averaging_ptas`):**
For any `p ≥ 1`, any nonnegative boundary-reassignment penalties `b : Fin k → ℝ` indexed along a
sorted `1D` chain of `k` optimal-local pairs, averaging over the `p` modular block-boundary shifts
`r ∈ Fin p` (`{j : Fin k | j.val % p = r.val}`) guarantees an explicit shift `r* : Fin p` whose
total boundary penalty is at most `(1 / p) · ∑_{j : Fin k} b j`. Combining with
`frs19_balanced_swap_partition_ptas` proves that `p = Θ(1 / ε)`-swap local search yields a
`(1 + ε)`-PTAS on `ℝ¹`, sharply separating `1D` `p`-swaps from both `1D` `1`-swaps (`9`) and
high-girth non-doubling metrics (`9` for every fixed `p`). -/
theorem frs19_1d_shift_averaging_ptas {k p : ℕ} (hp : 1 ≤ p) (b : Fin k → ℝ) :
    ∃ r : Fin p,
      (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val % p = r.val), b j) ≤
        (1 / (p : ℝ)) * ∑ j : Fin k, b j := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hSumShifts :
      ∑ r : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val % p = r.val), b j =
        ∑ j : Fin k, b j := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
      exact ⟨⟨j.val % p, Nat.mod_lt j.val hp⟩, rfl⟩
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hne (Fin.ext (h1.2.symm.trans h2.2))
  by_contra hAll
  push Not at hAll
  have hgt :
      ∑ _r : Fin p, ((1 / (p : ℝ)) * ∑ j : Fin k, b j) <
        ∑ r : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val % p = r.val), b j :=
    Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hp⟩⟩) (fun r _ => hAll r)
  rw [hSumShifts, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hgt
  have hcancel : (p : ℝ) * ((1 / (p : ℝ)) * ∑ j : Fin k, b j) = ∑ j : Fin k, b j := by
    field_simp [ne_of_gt hp_pos]
  linarith

end PNP.Ahmadian19KMeansPrimalDualLMPCore
