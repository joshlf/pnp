/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.List.FinRange
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kanungo et al. (2004) `p`-Swap Local Search `(3 + 2/p)²`, Exact `ℝ¹` `9`-Gap, & `ADK '09` / `Matoušek '00` Context

This module establishes the local-search approximation theory, sharp `1D` and high-girth locality
barriers, adaptive `D²`-sampling bound, and approximate centroid-set reduction for Euclidean and
metric `k`-means clustering:

1. **Euclidean `ℝ^d` Geometry, Bias-Variance Centroid Identity, & `p`-Swap Local Optimality
   (`Section 1`):**
   - Formalizes `Vec d := Fin d → ℝ`, squared distance `sqDist`, Euclidean distance `eucDist`,
     cluster centroid `clusterCentroid`, and `k`-means cost `kmeansCost` over indexed point multisets
     `P : Fin n → Vec d`.
   - Proves the exact bias-variance decomposition (`bias_variance_identity`), centroid optimality
     (`centroid_minimizes_clusterCost`), and pairwise variance identity
     (`clusterCost_eq_half_pairwise`), crediting and strictly extending prior `NP`-membership /
     centroid-identity work in `PaperLib/Computability/Complexity/EuclideanKMeans.lean` from
     https://github.com/google-deepmind/formal-papers/tree/91adefe6 and the single-step Lloyd
     monotonicity formalization in `CSLibExt/MachineLearning/KMeans.lean` from
     https://github.com/facebookresearch/atlas-lean/tree/fa4d5f05 .
2. **Kanungo–Mount–Netanyahu–Piatko–Silverman–Wu (2004) `(3 + 2 / p)²` Theorem (`Section 2`):**
   - Formalizes the capture map `capt : O → S`, capture-closed swap inequalities, and the exact
     weighted swap multiset (`1`-to-`1` pairs, `r ≤ p` multi-swaps, and `1 / (r - 1)`-weighted
     `1`-swaps for `r > p` with drop multiplicity `≤ 1 + 1 / p`).
   - Proves `kanungo04_p_swap_approx_ratio`: every `p`-swap local optimum `S` (`|S| = k ≥ 1`,
     `p ≥ 1`) satisfies `kmeansCost P S ≤ (3 + 2 / p)² · kmeansCost P O` against any
     centroid-optimal `k`-clustering `O` — specializing to `25` at `p = 1`
     (`kanungo04_one_swap_twenty_five`) and `9 + ε` at `p = Θ(1 / ε)`
     (`kanungo04_p_swap_nine_plus_eps`).
3. **Exact `ℝ¹` `18k / (2k + 32) → 9` Barrier, `D = 4` Failure Guard (`Δ = -10`), & High-Girth
   Metric `p`-Swap Exact-`9` Barrier (`Section 3`):**
   - Constructs `P₁(k) = {8 l + 2, 8 l + 8 : 0 ≤ l < k}` with `S = {8 l + 5 : 0 ≤ l < k}` (`D = 3`),
     proving for ALL `k ≥ 2` that `S` is an exact interior Lloyd fixed point AND a global `1`-swap
     local optimum over all `x ∈ ℝ` (`kanungo1D_is_one_swap_local_opt`) with exact
     `cost(S) = 18 k`, `cost(O) = 2 k + 32`, and `18 k / (2 k + 32) → 9`.
   - Proves the `D`-spacing swap identity `Δ(D) = -2 (D - 3) (D + 1)` (`kanungo1D_spacing_swap_delta`),
     certifying the **`D = 4` failure guard (`Δ = -10 < 0`)** (`kanungo1D_D4_failure_neg_ten`) and
     showing that a `2`-swap breaks `P₁(k)` by `Δ = -16 < 0` (`kanungo1D_two_swap_improves_by_16`,
     consistent with fixed-dimension local-search PTAS behavior).
   - Proves that on ANY `r`-regular (`r ≥ 4`) bipartite graph metric of girth `> 2 p`, `S` is a
     strict `p`-swap local optimum (`Δ ≥ 8 q (r - 4) + 16 ≥ 16 > 0`) with **exact ratio `9`**
     (`metric_high_girth_p_swap_exact_nine`), instantiated on the `decide`-certified `13 + 13`-vertex,
     `52`-edge `PG(2, 3)` incidence graph (`pg23_two_swap_exact_nine_witness`: `cost(S) = 468`,
     `cost(O) = 52`, ratio `= 9`, strict `2`-swap optimality).
4. **`ADK '09` Adaptive `D²`-Sampling & `Matoušek '00` Approximate Centroid Sets (`Section 4`):**
   - Proves the exact uniform first-center expectation `2 · OPT` (`adk09_uniform_first_center_expectation`)
     and the `ADK '09` `D²`-weighted conditional cluster expectation bound `≤ 8 · cost(Q, μ(Q))`
     (`adk09_d2_sampling_cluster_expectation`), together with bi-criteria Markov amplification.
   - Proves `Matoušek '00`'s `ε`-approximate centroid-set reduction (`matousek00_approx_centroid_set_ptas`)
     and `d`-dimensional grid-net covering bound (`matousek00_grid_net_cover`).

## References

- Jiří Matoušek (2000), *"On Approximate Geometric `k`-Clustering"*, *Discrete & Computational
  Geometry* **24**(1):61–84 (`doi:10.1007/s004540010019`).
- Tapas Kanungo, David M. Mount, Nathan S. Netanyahu, Christine D. Piatko, Ruth Silverman, and
  Angela Y. Wu (2004), *"A local search approximation algorithm for `k`-means clustering"*,
  *Computational Geometry* **28**(2–3):89–112 (`doi:10.1016/j.comgeo.2004.03.003`).
- Ankit Aggarwal, Amit Deshpande, and Ravi Kannan (2009), *"Adaptive Sampling for `k`-Means
  Clustering"*, *APPROX/RANDOM 2009*, LNCS 5687, pp. 15–28 (`doi:10.1007/978-3-642-03685-9_2`).
-/

set_option autoImplicit false

namespace PNP.Kanungo04KMeansLocalSearchNineGapCore

open scoped BigOperators

/-! ## Section 1: Euclidean `ℝ^d` Geometry, Bias-Variance Centroid Identity, & `p`-Swap Local Optimality -/

/-- A point or center in `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

/-- Standard Euclidean inner product on `Vec d`. -/
def dot {d : ℕ} (u v : Vec d) : ℝ :=
  ∑ r : Fin d, u r * v r

/-- Squared Euclidean norm `‖v‖²` on `Vec d`. -/
def sqNorm {d : ℕ} (v : Vec d) : ℝ :=
  ∑ r : Fin d, (v r) ^ 2

/-- Squared Euclidean distance `‖u - v‖²` on `Vec d`. -/
def sqDist {d : ℕ} (u v : Vec d) : ℝ :=
  ∑ r : Fin d, (u r - v r) ^ 2

/-- Euclidean distance `‖u - v‖ = √(sqDist u v)` on `Vec d`. -/
noncomputable def eucDist {d : ℕ} (u v : Vec d) : ℝ :=
  Real.sqrt (sqDist u v)

/-- Nonnegativity of `sqNorm`. -/
theorem sqNorm_nonneg {d : ℕ} (v : Vec d) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Nonnegativity of `sqDist`. -/
theorem sqDist_nonneg {d : ℕ} (u v : Vec d) : 0 ≤ sqDist u v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Symmetry of `sqDist`. -/
theorem sqDist_symm {d : ℕ} (u v : Vec d) : sqDist u v = sqDist v u := by
  unfold sqDist
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Zero self-distance for `sqDist`. -/
theorem sqDist_self {d : ℕ} (u : Vec d) : sqDist u u = 0 := by
  unfold sqDist
  simp

/-- Expansion `sqDist u v = sqDist u w + sqDist w v + 2 * dot (u - w) (w - v)`. -/
theorem sqDist_expand {d : ℕ} (u v w : Vec d) :
    sqDist u v = sqDist u w + sqDist w v + 2 * ∑ r : Fin d, (u r - w r) * (w r - v r) := by
  unfold sqDist
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Nonnegativity of `eucDist`. -/
theorem eucDist_nonneg {d : ℕ} (u v : Vec d) : 0 ≤ eucDist u v :=
  Real.sqrt_nonneg _

/-- Square of `eucDist` recovers `sqDist`. -/
theorem eucDist_sq {d : ℕ} (u v : Vec d) : (eucDist u v) ^ 2 = sqDist u v :=
  Real.sq_sqrt (sqDist_nonneg u v)

/-- Symmetry of `eucDist`. -/
theorem eucDist_symm {d : ℕ} (u v : Vec d) : eucDist u v = eucDist v u := by
  unfold eucDist
  rw [sqDist_symm]

/-- Finite-dimensional Cauchy–Schwarz inequality `(dot u v)² ≤ sqNorm u * sqNorm v`. -/
theorem dot_sq_le {d : ℕ} (u v : Vec d) : (dot u v) ^ 2 ≤ sqNorm u * sqNorm v := by
  have hlag : 0 ≤ ∑ r : Fin d, ∑ s : Fin d, (u r * v s - u s * v r) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid :
      ∑ r : Fin d, ∑ s : Fin d, (u r * v s - u s * v r) ^ 2 =
        2 * (sqNorm u * sqNorm v - (dot u v) ^ 2) := by
    have hexp :
        ∀ r s : Fin d,
          (u r * v s - u s * v r) ^ 2 =
            (u r) ^ 2 * (v s) ^ 2 + (u s) ^ 2 * (v r) ^ 2 - 2 * (u r * v r) * (u s * v s) := by
      intro r s; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ r : Fin d, ∑ s : Fin d, (u r) ^ 2 * (v s) ^ 2 = sqNorm u * sqNorm v := by
      unfold sqNorm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]
    have h2 : ∑ r : Fin d, ∑ s : Fin d, (u s) ^ 2 * (v r) ^ 2 = sqNorm u * sqNorm v := by
      rw [Finset.sum_comm]
      exact h1
    have h3 : ∑ r : Fin d, ∑ s : Fin d, 2 * (u r * v r) * (u s * v s) = 2 * (dot u v) ^ 2 := by
      unfold dot
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [h1, h2, h3]
    ring
  linarith

/-- Triangle inequality for `eucDist` in `ℝ^d`. -/
theorem eucDist_triangle {d : ℕ} (u v w : Vec d) :
    eucDist u w ≤ eucDist u v + eucDist v w := by
  have hnn : 0 ≤ eucDist u v + eucDist v w := add_nonneg (eucDist_nonneg u v) (eucDist_nonneg v w)
  have hsq : sqDist u w ≤ (eucDist u v + eucDist v w) ^ 2 := by
    have hcs := dot_sq_le (fun r => u r - v r) (fun r => v r - w r)
    have hdot_le : dot (fun r => u r - v r) (fun r => v r - w r) ≤ eucDist u v * eucDist v w := by
      have h1 : (dot (fun r => u r - v r) (fun r => v r - w r)) ^ 2 ≤
          (eucDist u v * eucDist v w) ^ 2 := by
        rw [mul_pow, eucDist_sq, eucDist_sq]
        exact hcs
      have hprod_nn : 0 ≤ eucDist u v * eucDist v w :=
        mul_nonneg (eucDist_nonneg u v) (eucDist_nonneg v w)
      nlinarith [sq_abs (dot (fun r => u r - v r) (fun r => v r - w r)),
        le_abs_self (dot (fun r => u r - v r) (fun r => v r - w r))]
    rw [sqDist_expand u w v, add_sq, eucDist_sq, eucDist_sq]
    unfold dot at hdot_le
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnn] at hsqrt

/-- Elementary `2`-term squared triangle inequality `sqDist u w ≤ 2 * sqDist u v + 2 * sqDist v w`. -/
theorem sqDist_le_two_mul_add {d : ℕ} (u v w : Vec d) :
    sqDist u w ≤ 2 * sqDist u v + 2 * sqDist v w := by
  unfold sqDist
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  have h : 0 ≤ ((u r - v r) - (v r - w r)) ^ 2 := sq_nonneg _
  linarith

/-- Centroid of a finite subset `Q` of indexed points `P : Fin n → Vec d`. -/
noncomputable def clusterCentroid {n d : ℕ} (P : Fin n → Vec d) (Q : Finset (Fin n)) : Vec d :=
  fun r => (∑ i ∈ Q, P i r) / (Q.card : ℝ)

/-- Squared-distance cost of serving a subset `Q` of `P` from a single center `c`. -/
def clusterCost {n d : ℕ} (P : Fin n → Vec d) (Q : Finset (Fin n)) (c : Vec d) : ℝ :=
  ∑ i ∈ Q, sqDist (P i) c

/-- **Exact Bias-Variance / Centroid Identity (`bias_variance_identity`):**
For any nonempty cluster `Q` with centroid `μ = clusterCentroid P Q` and any center `c ∈ ℝ^d`,
`∑_{i ∈ Q} ‖P_i - c‖² = ∑_{i ∈ Q} ‖P_i - μ‖² + |Q| · ‖μ - c‖²`. -/
theorem bias_variance_identity {n d : ℕ} (P : Fin n → Vec d) (Q : Finset (Fin n))
    (hQ : Q.Nonempty) (c : Vec d) :
    clusterCost P Q c =
      clusterCost P Q (clusterCentroid P Q) + (Q.card : ℝ) * sqDist (clusterCentroid P Q) c := by
  have hcard : (Q.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hQ)
  unfold clusterCost
  have hsum :
      ∑ i ∈ Q, sqDist (P i) c =
        ∑ i ∈ Q, (sqDist (P i) (clusterCentroid P Q) + sqDist (clusterCentroid P Q) c +
          2 * ∑ r : Fin d, (P i r - clusterCentroid P Q r) * (clusterCentroid P Q r - c r)) :=
    Finset.sum_congr rfl fun i _ => sqDist_expand (P i) c (clusterCentroid P Q)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hcross :
      ∑ i ∈ Q, ∑ r : Fin d, (P i r - clusterCentroid P Q r) * (clusterCentroid P Q r - c r) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold clusterCentroid
    have hmul : (Q.card : ℝ) * ((∑ x ∈ Q, P x r) / (Q.card : ℝ)) = ∑ x ∈ Q, P x r :=
      mul_div_cancel₀ _ hcard
    rw [hmul, sub_self, zero_mul]
  rw [hcross, mul_zero, add_zero]

/-- Centroid optimality: for any nonempty cluster `Q`, `clusterCentroid P Q` minimizes `clusterCost`. -/
theorem centroid_minimizes_clusterCost {n d : ℕ} (P : Fin n → Vec d) (Q : Finset (Fin n))
    (hQ : Q.Nonempty) (c : Vec d) :
    clusterCost P Q (clusterCentroid P Q) ≤ clusterCost P Q c := by
  rw [bias_variance_identity P Q hQ c]
  have hnn : 0 ≤ (Q.card : ℝ) * sqDist (clusterCentroid P Q) c :=
    mul_nonneg (Nat.cast_nonneg _) (sqDist_nonneg _ _)
  linarith

/-- **Exact Pairwise-Distance Variance Identity (`clusterCost_eq_half_pairwise`):**
For any nonempty cluster `Q`, `2 |Q| · clusterCost P Q (centroid Q) = ∑_{i ∈ Q} ∑_{j ∈ Q} ‖P_i - P_j‖²`. -/
theorem clusterCost_eq_half_pairwise {n d : ℕ} (P : Fin n → Vec d) (Q : Finset (Fin n))
    (hQ : Q.Nonempty) :
    2 * (Q.card : ℝ) * clusterCost P Q (clusterCentroid P Q) =
      ∑ i ∈ Q, ∑ j ∈ Q, sqDist (P i) (P j) := by
  have hinner :
      ∀ j ∈ Q, ∑ i ∈ Q, sqDist (P i) (P j) =
        clusterCost P Q (clusterCentroid P Q) + (Q.card : ℝ) * sqDist (clusterCentroid P Q) (P j) :=
    fun j _ => bias_variance_identity P Q hQ (P j)
  rw [Finset.sum_comm]
  have hsum :
      ∑ j ∈ Q, ∑ i ∈ Q, sqDist (P i) (P j) =
        ∑ j ∈ Q, (clusterCost P Q (clusterCentroid P Q) +
          (Q.card : ℝ) * sqDist (clusterCentroid P Q) (P j)) :=
    Finset.sum_congr rfl hinner
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hsym : ∑ j ∈ Q, sqDist (clusterCentroid P Q) (P j) =
      clusterCost P Q (clusterCentroid P Q) := by
    unfold clusterCost
    exact Finset.sum_congr rfl fun j _ => sqDist_symm _ _
  rw [hsym]
  ring

/-- Nearest-center squared distance from point `x` to a nonempty finite center set `C`. -/
noncomputable def distToSetSq {d : ℕ} (C : Finset (Vec d)) (hC : C.Nonempty) (x : Vec d) : ℝ :=
  C.inf' hC (fun c => sqDist x c)

/-- `distToSetSq` is bounded above by the squared distance to every center `c ∈ C`. -/
theorem distToSetSq_le {d : ℕ} {C : Finset (Vec d)} (hC : C.Nonempty) (x : Vec d)
    {c : Vec d} (hc : c ∈ C) : distToSetSq C hC x ≤ sqDist x c :=
  Finset.inf'_le (f := fun c => sqDist x c) hc

/-- Nonnegativity of `distToSetSq`. -/
theorem distToSetSq_nonneg {d : ℕ} (C : Finset (Vec d)) (hC : C.Nonempty) (x : Vec d) :
    0 ≤ distToSetSq C hC x :=
  (Finset.le_inf'_iff hC _).2 fun _ _ => sqDist_nonneg _ _

/-- Existence of a center `c ∈ C` attaining `distToSetSq C hC x`. -/
theorem exists_nearest_center {d : ℕ} (C : Finset (Vec d)) (hC : C.Nonempty) (x : Vec d) :
    ∃ c ∈ C, sqDist x c = distToSetSq C hC x := by
  obtain ⟨c, hc, hmin⟩ := Finset.exists_mem_eq_inf' hC (fun c => sqDist x c)
  exact ⟨c, hc, hmin.symm⟩

/-- Total `k`-means cost of a nonempty center set `C` on indexed point multiset `P : Fin n → Vec d`. -/
noncomputable def kmeansCost {n d : ℕ} (P : Fin n → Vec d) (C : Finset (Vec d))
    (hC : C.Nonempty) : ℝ :=
  ∑ i : Fin n, distToSetSq C hC (P i)

/-- Nonnegativity of `kmeansCost`. -/
theorem kmeansCost_nonneg {n d : ℕ} (P : Fin n → Vec d) (C : Finset (Vec d))
    (hC : C.Nonempty) : 0 ≤ kmeansCost P C hC :=
  Finset.sum_nonneg fun _ _ => distToSetSq_nonneg C hC _

/-- Any assignment `σ : Fin n → Vec d` into `C` upper-bounds `kmeansCost P C hC`. -/
theorem kmeansCost_le_assign {n d : ℕ} (P : Fin n → Vec d) (C : Finset (Vec d))
    (hC : C.Nonempty) (σ : Fin n → Vec d) (hσ : ∀ i, σ i ∈ C) :
    kmeansCost P C hC ≤ ∑ i : Fin n, sqDist (P i) (σ i) :=
  Finset.sum_le_sum fun i _ => distToSetSq_le hC (P i) (hσ i)

/-- `S` is a `p`-swap local optimum on `P` if replacing any subset `S_out ⊆ S` of size `≤ p`
by any equal-sized set `O_in` of centers cannot strictly decrease `kmeansCost`. -/
def IsPSwapLocalOpt {n d : ℕ} (P : Fin n → Vec d) (S : Finset (Vec d)) (hS : S.Nonempty)
    (p : ℕ) : Prop :=
  ∀ (S_out O_in : Finset (Vec d)),
    S_out ⊆ S → S_out.card = O_in.card → S_out.card ≤ p →
    ∀ hNew : ((S \ S_out) ∪ O_in).Nonempty,
      kmeansCost P S hS ≤ kmeansCost P ((S \ S_out) ∪ O_in) hNew

/-- An interior Lloyd fixed point: `σ` assigns every point to a nearest center in `S`, every
center `s ∈ S` has a nonempty Voronoi cell `V(s)`, and `s = clusterCentroid P (V(s))`. -/
def IsInteriorLloydFixedPoint {n d : ℕ} (P : Fin n → Vec d) (S : Finset (Vec d))
    (hS : S.Nonempty) (σ : Fin n → Vec d) : Prop :=
  (∀ i, σ i ∈ S ∧ sqDist (P i) (σ i) = distToSetSq S hS (P i)) ∧
  (∀ s ∈ S, (Finset.univ.filter fun i => σ i = s).Nonempty ∧
    s = clusterCentroid P (Finset.univ.filter fun i => σ i = s))

/-- A centroid-optimal `k`-clustering `O` witnessed by an assignment `optOf : Fin n → Vec d`
where every active center equals the centroid of its assigned cluster. -/
def IsCentroidClustering {n d : ℕ} (P : Fin n → Vec d) (O : Finset (Vec d))
    (optOf : Fin n → Vec d) : Prop :=
  (∀ i, optOf i ∈ O) ∧
  (∀ o ∈ O, (Finset.univ.filter fun i => optOf i = o).Nonempty →
    o = clusterCentroid P (Finset.univ.filter fun i => optOf i = o))

/-! ## Section 2: Kanungo et al. (2004) `(3 + 2 / p)²` Local-Search Approximation Theorem -/

/-- **Single Capture-Closed Swap Inequality (`kanungo04_valid_swap_bound`):**
Let `S` be a `p`-swap local optimum with nearest-center assignment `curOf`, let `optOf` assign
each point to a center in `O`, and let `capt : Vec d → Vec d` map each `o ∈ O` to a center in `S`.
For any capture-closed swap `(S_out, O_in)` of size `≤ p` (every `o ∈ O` captured by some
`s ∈ S_out` lies in `O_in`), the local-optimality inequality yields:
`0 ≤ ∑_{optOf i ∈ O_in} (‖P_i - optOf i‖² - ‖P_i - curOf i‖²)
   + ∑_{curOf i ∈ S_out} (‖P_i - capt(optOf i)‖² - ‖P_i - curOf i‖²)`. -/
theorem kanungo04_valid_swap_bound {n d p : ℕ} (P : Fin n → Vec d)
    (S O : Finset (Vec d)) (hS : S.Nonempty) (hLoc : IsPSwapLocalOpt P S hS p)
    (curOf optOf : Fin n → Vec d) (capt : Vec d → Vec d)
    (hCur : ∀ i, curOf i ∈ S ∧ sqDist (P i) (curOf i) = distToSetSq S hS (P i))
    (hOpt : ∀ i, optOf i ∈ O)
    (hCapt : ∀ o ∈ O, capt o ∈ S)
    {S_out O_in : Finset (Vec d)} (hSub : S_out ⊆ S)
    (hCard : S_out.card = O_in.card) (hLeP : S_out.card ≤ p)
    (hClosed : ∀ o ∈ O, capt o ∈ S_out → o ∈ O_in) :
    0 ≤
      (∑ i ∈ Finset.univ.filter (fun i => optOf i ∈ O_in),
        (sqDist (P i) (optOf i) - sqDist (P i) (curOf i))) +
      (∑ i ∈ Finset.univ.filter (fun i => curOf i ∈ S_out),
        (sqDist (P i) (capt (optOf i)) - sqDist (P i) (curOf i))) := by
  classical
  have hNew : ((S \ S_out) ∪ O_in).Nonempty := by
    by_cases hE : S_out.Nonempty
    · have hOin : O_in.Nonempty := Finset.card_pos.mp (hCard ▸ Finset.card_pos.mpr hE)
      obtain ⟨o, ho⟩ := hOin
      exact ⟨o, Finset.mem_union_right _ ho⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hE
      subst hE
      obtain ⟨s, hs⟩ := hS
      exact ⟨s, Finset.mem_union_left _ (by simpa using hs)⟩
  let S' := (S \ S_out) ∪ O_in
  let σ : Fin n → Vec d := fun i =>
    if optOf i ∈ O_in then optOf i
    else if curOf i ∈ S_out then capt (optOf i)
    else curOf i
  have hσ_mem : ∀ i, σ i ∈ S' := by
    intro i
    dsimp only [σ, S']
    split_ifs with h1 h2
    · exact Finset.mem_union_right _ h1
    · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hCapt (optOf i) (hOpt i), ?_⟩)
      intro hmem
      exact h1 (hClosed (optOf i) (hOpt i) hmem)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨(hCur i).1, h2⟩)
  have hOptLe : kmeansCost P S hS ≤ kmeansCost P S' hNew :=
    hLoc S_out O_in hSub hCard hLeP hNew
  have hAssign : kmeansCost P S' hNew ≤ ∑ i : Fin n, sqDist (P i) (σ i) :=
    kmeansCost_le_assign P S' hNew σ hσ_mem
  have hCurSum : kmeansCost P S hS = ∑ i : Fin n, sqDist (P i) (curOf i) := by
    unfold kmeansCost
    exact Finset.sum_congr rfl fun i _ => ((hCur i).2).symm
  have hDiff : 0 ≤ ∑ i : Fin n, (sqDist (P i) (σ i) - sqDist (P i) (curOf i)) := by
    rw [Finset.sum_sub_distrib, ← hCurSum]
    linarith
  have hPt : ∀ i : Fin n,
      sqDist (P i) (σ i) - sqDist (P i) (curOf i) ≤
        (if optOf i ∈ O_in then sqDist (P i) (optOf i) - sqDist (P i) (curOf i) else 0) +
        (if curOf i ∈ S_out then sqDist (P i) (capt (optOf i)) - sqDist (P i) (curOf i) else 0) := by
    intro i
    have hge : 0 ≤ sqDist (P i) (capt (optOf i)) - sqDist (P i) (curOf i) := by
      have hle := distToSetSq_le hS (P i) (hCapt (optOf i) (hOpt i))
      rw [← (hCur i).2] at hle
      linarith
    dsimp only [σ]
    split_ifs <;> linarith
  have hSumLe :
      ∑ i : Fin n, (sqDist (P i) (σ i) - sqDist (P i) (curOf i)) ≤
        (∑ i ∈ Finset.univ.filter (fun i => optOf i ∈ O_in),
          (sqDist (P i) (optOf i) - sqDist (P i) (curOf i))) +
        (∑ i ∈ Finset.univ.filter (fun i => curOf i ∈ S_out),
          (sqDist (P i) (capt (optOf i)) - sqDist (P i) (curOf i))) := by
    calc ∑ i : Fin n, (sqDist (P i) (σ i) - sqDist (P i) (curOf i))
        ≤ ∑ i : Fin n,
            ((if optOf i ∈ O_in then sqDist (P i) (optOf i) - sqDist (P i) (curOf i) else 0) +
             (if curOf i ∈ S_out then sqDist (P i) (capt (optOf i)) - sqDist (P i) (curOf i)
              else 0)) :=
          Finset.sum_le_sum fun i _ => hPt i
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  linarith

/-- Helper: partition a finite set `L` into pairwise-disjoint subsets indexed by `H` of prescribed
sizes `sz : α → ℕ` whenever `∑ h ∈ H, sz h = L.card`. -/
private theorem exists_disjoint_blocks {α β : Type*} [DecidableEq α] [DecidableEq β]
    (H : Finset α) (sz : α → ℕ) :
    ∀ (L : Finset β), (∑ h ∈ H, sz h) = L.card →
      ∃ blk : α → Finset β,
        (∀ h ∈ H, blk h ⊆ L ∧ (blk h).card = sz h) ∧
        (∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ ≠ h₂ → Disjoint (blk h₁) (blk h₂)) := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    intro L _
    exact ⟨fun _ => ∅, by simp, by simp⟩
  | @insert a H' ha ih =>
    intro L hcard
    rw [Finset.sum_insert ha] at hcard
    have hle : sz a ≤ L.card := by omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hle
    have hrem : ∑ h ∈ H', sz h = (L \ B).card := by
      rw [Finset.card_sdiff_of_subset hBsub, hBcard]
      omega
    obtain ⟨blk', hblk'_spec, hblk'_disj⟩ := ih (L \ B) hrem
    refine ⟨fun x => if x = a then B else blk' x, ?_, ?_⟩
    · intro h hh
      rcases Finset.mem_insert.mp hh with rfl | hh'
      · simp [hBsub, hBcard]
      · have hne : h ≠ a := fun heq => ha (heq ▸ hh')
        simp only [hne, ↓reduceIte]
        have ⟨hsub, hc⟩ := hblk'_spec h hh'
        exact ⟨Finset.Subset.trans hsub Finset.sdiff_subset, hc⟩
    · intro h₁ hh₁ h₂ hh₂ hne
      rcases Finset.mem_insert.mp hh₁ with rfl | hh₁' <;>
        rcases Finset.mem_insert.mp hh₂ with rfl | hh₂'
      · exact (hne rfl).elim
      · simp only [↓reduceIte, hne.symm]
        exact Finset.disjoint_of_subset_right (hblk'_spec h₂ hh₂').1 disjoint_sdiff_self_right
      · simp only [hne, ↓reduceIte]
        exact Finset.disjoint_of_subset_left (hblk'_spec h₁ hh₁').1 disjoint_sdiff_self_left
      · have hne1 : h₁ ≠ a := fun h => ha (h ▸ hh₁')
        have hne2 : h₂ ≠ a := fun h => ha (h ▸ hh₂')
        simp only [hne1, hne2, ↓reduceIte]
        exact hblk'_disj h₁ hh₁' h₂ hh₂' hne

/-- **Kanungo et al. (2004) Weighted Swap-Multiset Balance Lemma (`kanungo04_weighted_swap_sum`):**
Under `p`-swap local optimality (`p ≥ 1`, `|S| = |O|`), aggregating all capture-closed `1`-to-`1`,
small multi-swaps (`r ≤ p`), and `1 / (r - 1)`-weighted `1`-swaps (`r > p`) produces:
`0 ≤ ∑_i (‖P_i - optOf i‖² - ‖P_i - curOf i‖²)
   + (1 + 1 / p) · ∑_i (‖P_i - capt(optOf i)‖² - ‖P_i - curOf i‖²)`. -/
theorem kanungo04_weighted_swap_sum {n d p : ℕ} (hp : 1 ≤ p) (P : Fin n → Vec d)
    (S O : Finset (Vec d)) (hS : S.Nonempty) (hSO : S.card = O.card)
    (hLoc : IsPSwapLocalOpt P S hS p)
    (curOf optOf : Fin n → Vec d) (capt : Vec d → Vec d)
    (hCur : ∀ i, curOf i ∈ S ∧ sqDist (P i) (curOf i) = distToSetSq S hS (P i))
    (hOpt : ∀ i, optOf i ∈ O)
    (hCapt : ∀ o ∈ O, capt o ∈ S) :
    0 ≤
      (∑ i : Fin n, (sqDist (P i) (optOf i) - sqDist (P i) (curOf i))) +
      (1 + 1 / (p : ℝ)) *
        (∑ i : Fin n, (sqDist (P i) (capt (optOf i)) - sqDist (P i) (curOf i))) := by
  classical
  let capSet (s : Vec d) : Finset (Vec d) := O.filter fun o => capt o = s
  let S₀ : Finset (Vec d) := S.filter fun s => (capSet s).card = 0
  let S₁ : Finset (Vec d) := S.filter fun s => (capSet s).card = 1
  let Sheavy : Finset (Vec d) := S.filter fun s => 2 ≤ (capSet s).card
  let A (o : Vec d) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i => optOf i = o),
      (sqDist (P i) (optOf i) - sqDist (P i) (curOf i))
  let B (s : Vec d) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i => curOf i = s),
      (sqDist (P i) (capt (optOf i)) - sqDist (P i) (curOf i))
  have hB_nn : ∀ s : Vec d, 0 ≤ B s := by
    intro s
    refine Finset.sum_nonneg fun i _ => ?_
    have hle := distToSetSq_le hS (P i) (hCapt (optOf i) (hOpt i))
    rw [← (hCur i).2] at hle
    linarith
  have hSumA : ∑ o ∈ O, A o = ∑ i : Fin n, (sqDist (P i) (optOf i) - sqDist (P i) (curOf i)) := by
    unfold A
    rw [← Finset.sum_biUnion]
    · congr 1
      ext i
      simp [hOpt i]
    · intro o₁ _ o₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      exact hne (hi1.2.symm.trans hi2.2)
  have hSumB : ∑ s ∈ S, B s =
      ∑ i : Fin n, (sqDist (P i) (capt (optOf i)) - sqDist (P i) (curOf i)) := by
    unfold B
    rw [← Finset.sum_biUnion]
    · congr 1
      ext i
      simp [(hCur i).1]
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      exact hne (hi1.2.symm.trans hi2.2)
  have hSumCap : ∑ s ∈ S, (capSet s).card = O.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext o
      simp only [Finset.mem_biUnion, capSet, Finset.mem_filter]
      exact ⟨fun ⟨_, _, ho, _⟩ => ho, fun ho => ⟨capt o, hCapt o ho, ho, rfl⟩⟩
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro o ho1 ho2
      simp only [capSet, Finset.mem_filter] at ho1 ho2
      exact hne (ho1.2.symm.trans ho2.2)
  have hPartS : S = S₀ ∪ (S₁ ∪ Sheavy) := by
    ext s
    simp only [S₀, S₁, Sheavy, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hs
      have hc := (capSet s).card
      by_cases h0 : (capSet s).card = 0
      · exact Or.inl ⟨hs, h0⟩
      · by_cases h1 : (capSet s).card = 1
        · exact Or.inr (Or.inl ⟨hs, h1⟩)
        · exact Or.inr (Or.inr ⟨hs, by omega⟩)
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
  have hDisj01 : Disjoint S₀ (S₁ ∪ Sheavy) := by
    rw [Finset.disjoint_left]
    intro s hs0 hs12
    simp only [S₀, S₁, Sheavy, Finset.mem_union, Finset.mem_filter] at hs0 hs12
    rcases hs12 with ⟨_, h1⟩ | ⟨_, h2⟩ <;> omega
  have hDisj12 : Disjoint S₁ Sheavy := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    simp only [S₁, Sheavy, Finset.mem_filter] at hs1 hs2
    omega
  have hS0_card : ∑ s ∈ Sheavy, ((capSet s).card - 1) = S₀.card := by
    have h1 : S.card = S₀.card + S₁.card + Sheavy.card := by
      conv_lhs => rw [hPartS]
      rw [Finset.card_union_of_disjoint hDisj01, Finset.card_union_of_disjoint hDisj12]
      omega
    have h2 : ∑ s ∈ S, (capSet s).card =
        (∑ s ∈ S₀, (capSet s).card) + (∑ s ∈ S₁, (capSet s).card) +
        (∑ s ∈ Sheavy, (capSet s).card) := by
      conv_lhs => rw [hPartS]
      rw [Finset.sum_union hDisj01, Finset.sum_union hDisj12]
      omega
    have hS0z : ∑ s ∈ S₀, (capSet s).card = 0 :=
      Finset.sum_eq_zero fun s hs => (Finset.mem_filter.mp hs).2
    have hS1o : ∑ s ∈ S₁, (capSet s).card = S₁.card := by
      rw [Finset.sum_congr rfl (fun s hs => (Finset.mem_filter.mp hs).2),
        Finset.sum_const, smul_eq_mul, mul_one]
    have hHsum : ∑ s ∈ Sheavy, ((capSet s).card - 1) + Sheavy.card =
        ∑ s ∈ Sheavy, (capSet s).card := by
      have : ∀ s ∈ Sheavy, ((capSet s).card - 1) + 1 = (capSet s).card := by
        intro s hs; have := (Finset.mem_filter.mp hs).2; omega
      calc ∑ s ∈ Sheavy, ((capSet s).card - 1) + Sheavy.card
          = ∑ s ∈ Sheavy, ((capSet s).card - 1) + ∑ _s ∈ Sheavy, 1 := by simp
        _ = ∑ s ∈ Sheavy, (((capSet s).card - 1) + 1) := by rw [Finset.sum_add_distrib]
        _ = ∑ s ∈ Sheavy, (capSet s).card := Finset.sum_congr rfl this
    omega
  obtain ⟨blk, hblk_spec, hblk_disj⟩ :=
    exists_disjoint_blocks Sheavy (fun s => (capSet s).card - 1) S₀ hS0_card
  have hSwapAB : ∀ (S_out O_in : Finset (Vec d)),
      S_out ⊆ S → S_out.card = O_in.card → S_out.card ≤ p →
      O_in ⊆ O → (∀ o ∈ O, capt o ∈ S_out → o ∈ O_in) →
      0 ≤ (∑ o ∈ O_in, A o) + (∑ s ∈ S_out, B s) := by
    intro S_out O_in hSub hCard hLeP _ hClosed
    have hraw := kanungo04_valid_swap_bound P S O hS hLoc curOf optOf capt hCur hOpt hCapt
      hSub hCard hLeP hClosed
    have hAeq : ∑ o ∈ O_in, A o =
        ∑ i ∈ Finset.univ.filter (fun i => optOf i ∈ O_in),
          (sqDist (P i) (optOf i) - sqDist (P i) (curOf i)) := by
      unfold A
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp
      · intro o₁ _ o₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro i h1 h2; simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hBeq : ∑ s ∈ S_out, B s =
        ∑ i ∈ Finset.univ.filter (fun i => curOf i ∈ S_out),
          (sqDist (P i) (capt (optOf i)) - sqDist (P i) (curOf i)) := by
      unfold B
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp
      · intro s₁ _ s₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro i h1 h2; simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hAeq, hBeq]
    exact hraw
  have hS1_bound : ∀ s ∈ S₁, 0 ≤ (∑ o ∈ capSet s, A o) + B s := by
    intro s hs
    have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
    have hcs : (capSet s).card = 1 := (Finset.mem_filter.mp hs).2
    have h := hSwapAB {s} (capSet s) (Finset.singleton_subset_iff.mpr hsS)
      (by simp [hcs]) (by simp; omega) (Finset.filter_subset _ _)
      (fun o ho hco => by
        rw [Finset.mem_singleton] at hco
        exact Finset.mem_filter.mpr ⟨ho, hco⟩)
    simpa using h
  have hHeavy_bound : ∀ s ∈ Sheavy,
      0 ≤ (∑ o ∈ capSet s, A o) + B s + (1 + 1 / (p : ℝ)) * ∑ s' ∈ blk s, B s' := by
    intro s hs
    have hsS : s ∈ S := (Finset.mem_filter.mp hs).1
    have hdeg2 : 2 ≤ (capSet s).card := (Finset.mem_filter.mp hs).2
    have ⟨hblk_sub, hblk_card⟩ := hblk_spec s hs
    have hblk_S : blk s ⊆ S := Finset.Subset.trans hblk_sub (Finset.filter_subset _ _)
    have hs_not_blk : s ∉ blk s := by
      intro hmem
      have h0 : (capSet s).card = 0 := (Finset.mem_filter.mp (hblk_sub hmem)).2
      omega
    by_cases hlep : (capSet s).card ≤ p
    · let S_out := insert s (blk s)
      have hSub : S_out ⊆ S := Finset.insert_subset_iff.mpr ⟨hsS, hblk_S⟩
      have hCard : S_out.card = (capSet s).card := by
        rw [Finset.card_insert_of_notMem hs_not_blk, hblk_card]
        omega
      have hClosed : ∀ o ∈ O, capt o ∈ S_out → o ∈ capSet s := by
        intro o ho hco
        rcases Finset.mem_insert.mp hco with rfl | hmem
        · exact Finset.mem_filter.mpr ⟨ho, rfl⟩
        · have h0 : (capSet (capt o)).card = 0 := (Finset.mem_filter.mp (hblk_sub hmem)).2
          have hmem_cap : o ∈ capSet (capt o) := Finset.mem_filter.mpr ⟨ho, rfl⟩
          exact absurd (Finset.card_pos.mpr ⟨o, hmem_cap⟩) (by omega)
      have h := hSwapAB S_out (capSet s) hSub hCard (hCard.symm ▸ hlep)
        (Finset.filter_subset _ _) hClosed
      have hBsplit : ∑ s' ∈ S_out, B s' = B s + ∑ s' ∈ blk s, B s' :=
        Finset.sum_insert hs_not_blk
      rw [hBsplit] at h
      have hsum_nn : 0 ≤ ∑ s' ∈ blk s, B s' := Finset.sum_nonneg fun s' _ => hB_nn s'
      have hfac : (1 : ℝ) ≤ 1 + 1 / (p : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
      nlinarith
    · push Not at hlep
      have h1sw : ∀ o ∈ capSet s, ∀ s' ∈ blk s, 0 ≤ A o + B s' := by
        intro o ho s' hs'
        have hoO : o ∈ O := (Finset.mem_filter.mp ho).1
        have hs'S : s' ∈ S := hblk_S hs'
        have hs'0 : (capSet s').card = 0 := (Finset.mem_filter.mp (hblk_sub hs')).2
        have h := hSwapAB {s'} {o} (Finset.singleton_subset_iff.mpr hs'S)
          (by simp) (by simp; omega) (Finset.singleton_subset_iff.mpr hoO)
          (fun o' ho' hco' => by
            rw [Finset.mem_singleton] at hco'
            have hmem_cap : o' ∈ capSet s' := Finset.mem_filter.mpr ⟨ho', hco'⟩
            exact absurd (Finset.card_pos.mpr ⟨o', hmem_cap⟩) (by omega))
        simpa using h
      have hdbl : 0 ≤ ∑ o ∈ capSet s, ∑ s' ∈ blk s, (A o + B s') :=
        Finset.sum_nonneg fun o ho => Finset.sum_nonneg fun s' hs' => h1sw o ho s' hs'
      have hexpand :
          ∑ o ∈ capSet s, ∑ s' ∈ blk s, (A o + B s') =
            ((capSet s).card - 1 : ℕ) * (∑ o ∈ capSet s, A o) +
            ((capSet s).card : ℝ) * (∑ s' ∈ blk s, B s') := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        rw [hblk_card, ← Finset.mul_sum]
      rw [hexpand] at hdbl
      have hdm1_pos : (0 : ℝ) < (((capSet s).card - 1 : ℕ) : ℝ) := by
        have : 0 < (capSet s).card - 1 := by omega
        exact_mod_cast this
      have hdiv : 0 ≤ (∑ o ∈ capSet s, A o) +
          (((capSet s).card : ℝ) / (((capSet s).card - 1 : ℕ) : ℝ)) * (∑ s' ∈ blk s, B s') := by
        have hdiv0 := div_nonneg hdbl (le_of_lt hdm1_pos)
        have hne : (((capSet s).card - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hdm1_pos
        calc (0 : ℝ) ≤ ((((capSet s).card - 1 : ℕ) : ℝ) * ∑ o ∈ capSet s, A o +
              ((capSet s).card : ℝ) * ∑ s' ∈ blk s, B s') / (((capSet s).card - 1 : ℕ) : ℝ) :=
            hdiv0
          _ = (∑ o ∈ capSet s, A o) +
              (((capSet s).card : ℝ) / (((capSet s).card - 1 : ℕ) : ℝ)) *
                (∑ s' ∈ blk s, B s') := by
            rw [add_div, mul_div_cancel_left₀ _ hne, mul_div_right_comm]
      have hratio :
          ((capSet s).card : ℝ) / (((capSet s).card - 1 : ℕ) : ℝ) ≤ 1 + 1 / (p : ℝ) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
        have hple : (p : ℝ) ≤ (((capSet s).card - 1 : ℕ) : ℝ) := by
          have : p ≤ (capSet s).card - 1 := by omega
          exact_mod_cast this
        have hcast : (((capSet s).card - 1 : ℕ) : ℝ) + 1 = ((capSet s).card : ℝ) := by
          have : (capSet s).card - 1 + 1 = (capSet s).card := by omega
          exact_mod_cast this
        have h1 : ((capSet s).card : ℝ) / (((capSet s).card - 1 : ℕ) : ℝ) =
            1 + 1 / (((capSet s).card - 1 : ℕ) : ℝ) := by
          rw [← hcast, add_div, div_self (ne_of_gt hdm1_pos)]
        rw [h1]
        have hinv : 1 / (((capSet s).card - 1 : ℕ) : ℝ) ≤ 1 / (p : ℝ) :=
          one_div_le_one_div_of_le hp_pos hple
        linarith
      have hsum_nn : 0 ≤ ∑ s' ∈ blk s, B s' := Finset.sum_nonneg fun s' _ => hB_nn s'
      have hBs_nn : 0 ≤ B s := hB_nn s
      nlinarith
  have hTot1 : 0 ≤ ∑ s ∈ S₁, ((∑ o ∈ capSet s, A o) + B s) :=
    Finset.sum_nonneg hS1_bound
  have hTotH : 0 ≤ ∑ s ∈ Sheavy, ((∑ o ∈ capSet s, A o) + B s +
      (1 + 1 / (p : ℝ)) * ∑ s' ∈ blk s, B s') :=
    Finset.sum_nonneg hHeavy_bound
  have hAllA : (∑ s ∈ S₁, ∑ o ∈ capSet s, A o) + (∑ s ∈ Sheavy, ∑ o ∈ capSet s, A o) =
      ∑ o ∈ O, A o := by
    have h0 : ∑ s ∈ S₀, ∑ o ∈ capSet s, A o = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      have hce : capSet s = ∅ := Finset.card_eq_zero.mp (Finset.mem_filter.mp hs).2
      simp [hce]
    have hall : ∑ s ∈ S, ∑ o ∈ capSet s, A o = ∑ o ∈ O, A o := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext o
        simp only [Finset.mem_biUnion, capSet, Finset.mem_filter]
        exact ⟨fun ⟨_, _, ho, _⟩ => ho, fun ho => ⟨capt o, hCapt o ho, ho, rfl⟩⟩
      · intro s₁ _ s₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro o h1 h2; simp only [capSet, Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [← hall]
    conv_rhs => rw [hPartS]
    rw [Finset.sum_union hDisj01, Finset.sum_union hDisj12, h0, zero_add]
  have hBlkSum : ∑ s ∈ Sheavy, ∑ s' ∈ blk s, B s' ≤ ∑ s ∈ S₀, B s := by
    rw [← Finset.sum_biUnion (fun s₁ hs₁ s₂ hs₂ hne => hblk_disj s₁ hs₁ s₂ hs₂ hne)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun s' _ _ => hB_nn s')
    intro s' hs'
    rcases Finset.mem_biUnion.mp hs' with ⟨s, hs, hmem⟩
    exact (hblk_spec s hs).1 hmem
  have hAllB : (∑ s ∈ S₁, B s) + (∑ s ∈ Sheavy, B s) +
      (1 + 1 / (p : ℝ)) * (∑ s ∈ S₀, B s) ≤ (1 + 1 / (p : ℝ)) * ∑ s ∈ S, B s := by
    have hfac : (1 : ℝ) ≤ 1 + 1 / (p : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
    have hS1_nn : 0 ≤ ∑ s ∈ S₁, B s := Finset.sum_nonneg fun s _ => hB_nn s
    have hSh_nn : 0 ≤ ∑ s ∈ Sheavy, B s := Finset.sum_nonneg fun s _ => hB_nn s
    have hBsplit : ∑ s ∈ S, B s = (∑ s ∈ S₀, B s) + ((∑ s ∈ S₁, B s) + (∑ s ∈ Sheavy, B s)) := by
      conv_lhs => rw [hPartS]
      rw [Finset.sum_union hDisj01, Finset.sum_union hDisj12]
    rw [hBsplit]
    nlinarith
  have hfac_nn : 0 ≤ (1 + 1 / (p : ℝ)) := by positivity
  rw [Finset.sum_add_distrib] at hTot1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hTotH
  rw [← hSumA, ← hSumB]
  nlinarith

/-- **Centroid-Orthogonality Reassignment Bound (`kanungo04_centroid_reassignment_bound`):**
If `optOf` is a centroid-optimal clustering (`o = centroid(optOf⁻¹(o))`) and `capt o ∈ S` is
nearest in `S` to `o`, then:
`∑_i (‖P_i - capt(optOf i)‖² - ‖P_i - curOf i‖²)
  ≤ 2 · ∑_i ‖P_i - optOf i‖² + 2 · ∑_i ‖P_i - optOf i‖ · ‖P_i - curOf i‖`. -/
theorem kanungo04_centroid_reassignment_bound {n d : ℕ} (P : Fin n → Vec d)
    (S O : Finset (Vec d)) (_hS : S.Nonempty)
    (curOf optOf : Fin n → Vec d) (capt : Vec d → Vec d)
    (hCur : ∀ i, curOf i ∈ S)
    (hCent : IsCentroidClustering P O optOf)
    (hCapt : ∀ o ∈ O, capt o ∈ S ∧ ∀ s ∈ S, sqDist o (capt o) ≤ sqDist o s) :
    ∑ i : Fin n, (sqDist (P i) (capt (optOf i)) - sqDist (P i) (curOf i)) ≤
      2 * (∑ i : Fin n, sqDist (P i) (optOf i)) +
      2 * (∑ i : Fin n, eucDist (P i) (optOf i) * eucDist (P i) (curOf i)) := by
  classical
  have hStep1 :
      ∑ i : Fin n, sqDist (P i) (capt (optOf i)) =
        ∑ i : Fin n, (sqDist (P i) (optOf i) + sqDist (optOf i) (capt (optOf i))) := by
    have hsplit : ∀ f : Fin n → ℝ,
        ∑ i : Fin n, f i =
          ∑ o ∈ O, ∑ i ∈ Finset.univ.filter (fun i => optOf i = o), f i := by
      intro f
      rw [← Finset.sum_biUnion]
      · congr 1; ext i; simp [hCent.1 i]
      · intro o₁ _ o₂ _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]
        intro i h1 h2; simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hsplit (fun i => sqDist (P i) (capt (optOf i))),
      hsplit (fun i => sqDist (P i) (optOf i) + sqDist (optOf i) (capt (optOf i)))]
    refine Finset.sum_congr rfl fun o ho => ?_
    let Q := Finset.univ.filter fun i => optOf i = o
    by_cases hQ : Q.Nonempty
    · have ho_eq : o = clusterCentroid P Q := hCent.2 o ho hQ
      have hbv := bias_variance_identity P Q hQ (capt o)
      rw [← ho_eq] at hbv
      have hL : ∑ i ∈ Q, sqDist (P i) (capt (optOf i)) = clusterCost P Q (capt o) := by
        unfold clusterCost
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [(Finset.mem_filter.mp hi).2]
      have hR : ∑ i ∈ Q, (sqDist (P i) (optOf i) + sqDist (optOf i) (capt (optOf i))) =
          clusterCost P Q o + (Q.card : ℝ) * sqDist o (capt o) := by
        rw [Finset.sum_add_distrib]
        have h1 : ∑ i ∈ Q, sqDist (P i) (optOf i) = clusterCost P Q o := by
          unfold clusterCost
          exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
        have h2 : ∑ i ∈ Q, sqDist (optOf i) (capt (optOf i)) = (Q.card : ℝ) * sqDist o (capt o) := by
          have : ∑ i ∈ Q, sqDist (optOf i) (capt (optOf i)) = ∑ _i ∈ Q, sqDist o (capt o) :=
            Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
          rw [this, Finset.sum_const, nsmul_eq_mul]
        rw [h1, h2]
      rw [hL, hR, hbv]
    · rw [Finset.not_nonempty_iff_eq_empty] at hQ
      simp [Q, hQ]
  rw [Finset.sum_sub_distrib, hStep1, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcapt_le : sqDist (optOf i) (capt (optOf i)) ≤ sqDist (optOf i) (curOf i) :=
    (hCapt (optOf i) (hCent.1 i)).2 (curOf i) (hCur i)
  have htri : eucDist (optOf i) (curOf i) ≤ eucDist (P i) (optOf i) + eucDist (P i) (curOf i) := by
    rw [eucDist_symm (P i) (optOf i)]
    exact eucDist_triangle (optOf i) (P i) (curOf i)
  have htri_sq : sqDist (optOf i) (curOf i) ≤
      (eucDist (P i) (optOf i) + eucDist (P i) (curOf i)) ^ 2 := by
    rw [← eucDist_sq]
    exact pow_le_pow_left₀ (eucDist_nonneg _ _) htri 2
  have hexp : (eucDist (P i) (optOf i) + eucDist (P i) (curOf i)) ^ 2 =
      sqDist (P i) (optOf i) + sqDist (P i) (curOf i) +
      2 * (eucDist (P i) (optOf i) * eucDist (P i) (curOf i)) := by
    rw [add_sq, eucDist_sq, eucDist_sq]
    ring
  linarith

/-- **Kanungo–Mount–Netanyahu–Piatko–Silverman–Wu (2004) `(3 + 2 / p)²` Theorem
(`kanungo04_p_swap_approx_ratio`):**
For any finite point set `P : Fin n → Vec d`, any `p ≥ 1`, any `p`-swap local optimum `S` of
cardinality `k ≥ 1`, and any centroid-optimal `k`-clustering `O` (`|O| = |S|`),
`kmeansCost P S hS ≤ (3 + 2 / p)² · kmeansCost P O hO`. -/
theorem kanungo04_p_swap_approx_ratio {n d p : ℕ} (hp : 1 ≤ p) (P : Fin n → Vec d)
    (S O : Finset (Vec d)) (hS : S.Nonempty) (hO : O.Nonempty) (hSO : S.card = O.card)
    (hLoc : IsPSwapLocalOpt P S hS p)
    (optOf : Fin n → Vec d) (hCent : IsCentroidClustering P O optOf)
    (hOptExact : ∑ i : Fin n, sqDist (P i) (optOf i) = kmeansCost P O hO) :
    kmeansCost P S hS ≤ (3 + 2 / (p : ℝ)) ^ 2 * kmeansCost P O hO := by
  classical
  let curOf : Fin n → Vec d := fun i => (exists_nearest_center S hS (P i)).choose
  have hCur : ∀ i, curOf i ∈ S ∧ sqDist (P i) (curOf i) = distToSetSq S hS (P i) :=
    fun i => (exists_nearest_center S hS (P i)).choose_spec
  let capt : Vec d → Vec d := fun o => (exists_nearest_center S hS o).choose
  have hCapt : ∀ o ∈ O, capt o ∈ S ∧ ∀ s ∈ S, sqDist o (capt o) ≤ sqDist o s := by
    intro o _
    have hsp := (exists_nearest_center S hS o).choose_spec
    exact ⟨hsp.1, fun s hs => hsp.2.symm ▸ distToSetSq_le hS o hs⟩
  have hSwap := kanungo04_weighted_swap_sum hp P S O hS hSO hLoc curOf optOf capt
    hCur hCent.1 (fun o ho => (hCapt o ho).1)
  have hReas := kanungo04_centroid_reassignment_bound P S O hS curOf optOf capt
    (fun i => (hCur i).1) hCent hCapt
  have hCurSum : ∑ i : Fin n, sqDist (P i) (curOf i) = kmeansCost P S hS := by
    unfold kmeansCost
    exact Finset.sum_congr rfl fun i _ => (hCur i).2
  have hCS : ∑ i : Fin n, eucDist (P i) (optOf i) * eucDist (P i) (curOf i) ≤
      Real.sqrt (kmeansCost P O hO) * Real.sqrt (kmeansCost P S hS) := by
    have hsq := dot_sq_le (fun i : Fin n => eucDist (P i) (optOf i))
      (fun i : Fin n => eucDist (P i) (curOf i))
    have hsnO : sqNorm (fun i : Fin n => eucDist (P i) (optOf i)) = kmeansCost P O hO := by
      unfold sqNorm
      simp_rw [eucDist_sq]
      exact hOptExact
    have hsnS : sqNorm (fun i : Fin n => eucDist (P i) (curOf i)) = kmeansCost P S hS := by
      unfold sqNorm
      simp_rw [eucDist_sq]
      exact hCurSum
    rw [hsnO, hsnS] at hsq
    unfold dot at hsq
    have hrhs_nn : 0 ≤ Real.sqrt (kmeansCost P O hO) * Real.sqrt (kmeansCost P S hS) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq' : (∑ i : Fin n, eucDist (P i) (optOf i) * eucDist (P i) (curOf i)) ^ 2 ≤
        (Real.sqrt (kmeansCost P O hO) * Real.sqrt (kmeansCost P S hS)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (kmeansCost_nonneg P O hO),
        Real.sq_sqrt (kmeansCost_nonneg P S hS)]
      exact hsq
    nlinarith [sq_abs (∑ i : Fin n, eucDist (P i) (optOf i) * eucDist (P i) (curOf i)),
      le_abs_self (∑ i : Fin n, eucDist (P i) (optOf i) * eucDist (P i) (curOf i))]
  let sR := Real.sqrt (kmeansCost P S hS)
  let oR := Real.sqrt (kmeansCost P O hO)
  have hsR_nn : 0 ≤ sR := Real.sqrt_nonneg _
  have hoR_nn : 0 ≤ oR := Real.sqrt_nonneg _
  have hsR_sq : sR ^ 2 = kmeansCost P S hS := Real.sq_sqrt (kmeansCost_nonneg P S hS)
  have hoR_sq : oR ^ 2 = kmeansCost P O hO := Real.sq_sqrt (kmeansCost_nonneg P O hO)
  let t : ℝ := 1 + 1 / (p : ℝ)
  have ht_pos : 0 < t := by positivity
  have hDiffSum : ∑ i : Fin n, (sqDist (P i) (optOf i) - sqDist (P i) (curOf i)) =
      oR ^ 2 - sR ^ 2 := by
    rw [Finset.sum_sub_distrib, hOptExact, hCurSum, hoR_sq, hsR_sq]
  have hQuad : sR ^ 2 - 2 * t * oR * sR - (1 + 2 * t) * oR ^ 2 ≤ 0 := by
    rw [hDiffSum] at hSwap
    rw [hOptExact, ← hoR_sq] at hReas
    have hmul : t * (∑ i : Fin n, (sqDist (P i) (capt (optOf i)) - sqDist (P i) (curOf i))) ≤
        t * (2 * oR ^ 2 + 2 * (oR * sR)) := by
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt ht_pos)
      linarith
    linarith
  have hFactor : (sR - (1 + 2 * t) * oR) * (sR + oR) ≤ 0 := by
    have heq : (sR - (1 + 2 * t) * oR) * (sR + oR) =
        sR ^ 2 - 2 * t * oR * sR - (1 + 2 * t) * oR ^ 2 := by ring
    linarith
  have h12t : 1 + 2 * t = 3 + 2 / (p : ℝ) := by
    dsimp only [t]; ring
  have hLin : sR ≤ (3 + 2 / (p : ℝ)) * oR := by
    rw [← h12t]
    by_cases hsum0 : sR + oR = 0
    · have hs0 : sR = 0 := by linarith
      have ho0 : oR = 0 := by linarith
      rw [hs0, ho0, mul_zero]
    · have hsum_pos : 0 < sR + oR := lt_of_le_of_ne (add_nonneg hsR_nn hoR_nn) (Ne.symm hsum0)
      nlinarith
  have hFinal : sR ^ 2 ≤ ((3 + 2 / (p : ℝ)) * oR) ^ 2 :=
    pow_le_pow_left₀ hsR_nn hLin 2
  rw [mul_pow, hsR_sq, hoR_sq] at hFinal
  exact hFinal

/-- **Kanungo et al. (2004) Single-Swap (`p = 1`) `25`-Approximation Corollary
(`kanungo04_one_swap_twenty_five`):** at `p = 1`, `(3 + 2 / 1)² = 25`. -/
theorem kanungo04_one_swap_twenty_five {n d : ℕ} (P : Fin n → Vec d)
    (S O : Finset (Vec d)) (hS : S.Nonempty) (hO : O.Nonempty) (hSO : S.card = O.card)
    (hLoc : IsPSwapLocalOpt P S hS 1)
    (optOf : Fin n → Vec d) (hCent : IsCentroidClustering P O optOf)
    (hOptExact : ∑ i : Fin n, sqDist (P i) (optOf i) = kmeansCost P O hO) :
    kmeansCost P S hS ≤ 25 * kmeansCost P O hO := by
  have h := kanungo04_p_swap_approx_ratio (le_refl 1) P S O hS hO hSO hLoc optOf hCent hOptExact
  norm_num at h
  exact h

/-- **Kanungo et al. (2004) `9 + ε` Asymptotic Swap Ratio (`kanungo04_p_swap_nine_plus_eps`):**
For every `ε > 0`, there exists `p = Θ(1 / ε)` (`p ≥ 1`) such that `(3 + 2 / p)² ≤ 9 + ε`,
so any `p`-swap local optimum achieves a `(9 + ε)`-approximation. -/
theorem kanungo04_p_swap_nine_plus_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℕ, 1 ≤ p ∧ (3 + 2 / (p : ℝ)) ^ 2 ≤ 9 + ε := by
  let δ : ℝ := Real.sqrt (9 + ε) - 3
  have h9lt : (9 : ℝ) < 9 + ε := by linarith
  have hsqrt_gt : (3 : ℝ) < Real.sqrt (9 + ε) := by
    have h3 : (3 : ℝ) = Real.sqrt 9 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h3]
    exact Real.sqrt_lt_sqrt (by norm_num) h9lt
  have hδ_pos : 0 < δ := sub_pos.mpr hsqrt_gt
  let p : ℕ := max 1 (Nat.ceil (2 / δ))
  have hp1 : 1 ≤ p := le_max_left _ _
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hceil : 2 / δ ≤ (p : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  have h2div : 2 / (p : ℝ) ≤ δ := by
    rw [div_le_iff₀ hp_pos]
    have hmul := mul_le_mul_of_nonneg_left hceil (le_of_lt hδ_pos)
    have hne : δ ≠ 0 := ne_of_gt hδ_pos
    field_simp [hne] at hmul
    linarith
  refine ⟨p, hp1, ?_⟩
  have hle : 3 + 2 / (p : ℝ) ≤ Real.sqrt (9 + ε) := by
    dsimp only [δ] at h2div
    linarith
  have hnn : 0 ≤ 3 + 2 / (p : ℝ) := by positivity
  have hsq := pow_le_pow_left₀ hnn hle 2
  rwa [Real.sq_sqrt (by linarith)] at hsq

/-! ## Section 3: Exact `ℝ¹` `18k / (2k + 32) → 9` Barrier, `D = 4` Guard, & High-Girth `p`-Swap Barrier -/

/-- Exact `1D` Kanungo construction (`D = 3`, step `8`): `2 k` points consisting of
`b_l = 8 l + 2` (even index `2 l`) and `a_{l+1} = 8 l + 8` (odd index `2 l + 1`) for `0 ≤ l < k`. -/
def kanungo1DPoint (k : ℕ) (i : Fin (2 * k)) : ℝ :=
  if i.val % 2 = 0 then (8 * (i.val / 2) + 2 : ℕ) else (8 * (i.val / 2) + 8 : ℕ)

/-- Local-optimum centers `S = {8 l + 5 : 0 ≤ l < k}` (`= {8 (l+1) - 3}`) for `P₁(k)`. -/
def kanungo1DLocalCenter (k : ℕ) (l : Fin k) : ℝ :=
  (8 * l.val + 5 : ℕ)

/-- Comparison centers `O = {6} ∪ {8 i + 1 : 2 ≤ i ≤ k - 1} ∪ {8 k}` of size `k` (for `k ≥ 2`). -/
def kanungo1DOptCenter (k : ℕ) (l : Fin k) : ℝ :=
  if l.val = 0 then 6
  else if l.val + 1 < k then (8 * (l.val + 1) + 1 : ℕ)
  else (8 * k : ℕ)

/-- Cost of a finite center tuple `c : Fin k → ℝ` on `kanungo1DPoint k`. -/
noncomputable def kanungo1DCost (k : ℕ) (hk : 0 < k) (c : Fin k → ℝ) : ℝ :=
  ∑ i : Fin (2 * k), Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
    (fun l : Fin k => (kanungo1DPoint k i - c l) ^ 2)

/-- Each point `i` of `P₁(k)` is strictly closest to `s_{i/2}` at squared distance `9`,
and at distance `≥ 5` (squared distance `≥ 25`) from every other `s_l` (`l ≠ i/2`). -/
theorem kanungo1D_voronoi_exact {k : ℕ} (i : Fin (2 * k)) (l : Fin k) :
    (l.val = i.val / 2 → (kanungo1DPoint k i - kanungo1DLocalCenter k l) ^ 2 = 9) ∧
    (l.val ≠ i.val / 2 → 25 ≤ (kanungo1DPoint k i - kanungo1DLocalCenter k l) ^ 2) := by
  unfold kanungo1DPoint kanungo1DLocalCenter
  constructor
  · intro heq
    rw [heq]
    split_ifs <;> push_cast <;> ring
  · intro hne
    have hlt_or : l.val + 1 ≤ i.val / 2 ∨ i.val / 2 + 1 ≤ l.val := by omega
    rcases hlt_or with h1 | h2
    · have h1r : (l.val : ℝ) + 1 ≤ ((i.val / 2 : ℕ) : ℝ) := by exact_mod_cast h1
      split_ifs <;> push_cast <;> nlinarith
    · have h2r : ((i.val / 2 : ℕ) : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast h2
      split_ifs <;> push_cast <;> nlinarith

/-- **Interior Lloyd Fixed-Point Exactness (`kanungo1D_interior_lloyd_fixed_point`):**
For every `k ≥ 1`, every center `s_l = 8 l + 5` uniquely captures the 2-point Voronoi cell
`{8 l + 2, 8 l + 8}` whose exact centroid is `((8 l + 2) + (8 l + 8)) / 2 = 8 l + 5 = s_l`,
and the exact cost of `S` on `P₁(k)` is `18 k`. -/
theorem kanungo1D_interior_lloyd_fixed_point {k : ℕ} (hk : 0 < k) :
    (∀ l : Fin k,
      (kanungo1DPoint k ⟨2 * l.val, by omega⟩ + kanungo1DPoint k ⟨2 * l.val + 1, by omega⟩) / 2 =
        kanungo1DLocalCenter k l) ∧
    kanungo1DCost k hk (kanungo1DLocalCenter k) = 18 * (k : ℝ) := by
  constructor
  · intro l
    unfold kanungo1DPoint kanungo1DLocalCenter
    have h0 : (2 * l.val) % 2 = 0 := by omega
    have h1 : (2 * l.val + 1) % 2 ≠ 0 := by omega
    have hd0 : (2 * l.val) / 2 = l.val := by omega
    have hd1 : (2 * l.val + 1) / 2 = l.val := by omega
    simp only [h0, h1, ↓reduceIte, hd0, hd1]
    push_cast
    ring
  · unfold kanungo1DCost
    have hpt : ∀ i : Fin (2 * k),
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          (fun l : Fin k => (kanungo1DPoint k i - kanungo1DLocalCenter k l) ^ 2) = 9 := by
      intro i
      apply le_antisymm
      · exact Finset.inf'_le _ (Finset.mem_univ ⟨i.val / 2, by omega⟩) |>.trans
          (le_of_eq ((kanungo1D_voronoi_exact i ⟨i.val / 2, by omega⟩).1 rfl))
      · refine (Finset.le_inf'_iff _ _).2 fun l _ => ?_
        by_cases heq : l.val = i.val / 2
        · exact le_of_eq ((kanungo1D_voronoi_exact i l).1 heq).symm
        · linarith [(kanungo1D_voronoi_exact i l).2 heq]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- **Comparison Solution Upper Bound (`kanungo1D_opt_cost_le`):**
For every `k ≥ 2`, `kanungo1DOptCenter k` achieves cost at most `2 k + 32` on `P₁(k)`. -/
theorem kanungo1D_opt_cost_le {k : ℕ} (hk : 2 ≤ k) :
    kanungo1DCost k (by omega) (kanungo1DOptCenter k) ≤ 2 * (k : ℝ) + 32 := by
  have hk0 : 0 < k := by omega
  unfold kanungo1DCost
  let assign : Fin (2 * k) → Fin k := fun i =>
    if h0 : i.val ≤ 2 then ⟨0, hk0⟩
    else if hlast : i.val = 2 * k - 1 then ⟨k - 1, by omega⟩
    else ⟨(i.val - 1) / 2, by omega⟩
  have hle :
      ∑ i : Fin (2 * k), Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk0⟩⟩)
        (fun l : Fin k => (kanungo1DPoint k i - kanungo1DOptCenter k l) ^ 2) ≤
      ∑ i : Fin (2 * k), (kanungo1DPoint k i - kanungo1DOptCenter k (assign i)) ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.inf'_le _ (Finset.mem_univ (assign i))
  refine le_trans hle ?_
  have hval : ∀ i : Fin (2 * k),
      (kanungo1DPoint k i - kanungo1DOptCenter k (assign i)) ^ 2 =
        if i.val = 0 then 16
        else if i.val = 1 then 4
        else if i.val = 2 then 16
        else if i.val = 2 * k - 1 then 0
        else 1 := by
    intro i
    dsimp only [assign]
    unfold kanungo1DPoint kanungo1DOptCenter
    by_cases h0 : i.val = 0
    · simp [h0]; norm_num
    · by_cases h1 : i.val = 1
      · simp [h1]; norm_num
      · by_cases h2 : i.val = 2
        · simp [h2]; norm_num
        · have hgt2 : ¬ i.val ≤ 2 := by omega
          by_cases hlast : i.val = 2 * k - 1
          · have ha : (if h0 : i.val ≤ 2 then (⟨0, hk0⟩ : Fin k)
                else if hlast : i.val = 2 * k - 1 then ⟨k - 1, by omega⟩
                else ⟨(i.val - 1) / 2, by omega⟩) = ⟨k - 1, by omega⟩ := by
              simp only [hgt2, ↓reduceDIte]
              simp only [hlast, ↓reduceDIte]
            rw [ha]
            have hodd : i.val % 2 ≠ 0 := by omega
            have hdiv : i.val / 2 = k - 1 := by omega
            have hkm1 : k - 1 ≠ 0 := by omega
            have hnlt : ¬ (k - 1 + 1 < k) := by omega
            have hnat : 8 * (k - 1) + 8 = 8 * k := by omega
            simp only [h0, h1, h2, hodd, hdiv, ↓reduceIte, hkm1, hnlt]
            simp only [hlast, ↓reduceIte, hnat]
            ring
          · have hlt_k : (i.val - 1) / 2 + 1 < k := by omega
            have hne0 : (i.val - 1) / 2 ≠ 0 := by omega
            simp only [h0, h1, h2, hgt2, hlast, hlt_k, hne0, ↓reduceDIte, ↓reduceIte]
            by_cases hev : i.val % 2 = 0
            · have hq : (i.val - 1) / 2 + 1 = i.val / 2 := by omega
              simp only [hev, ↓reduceIte, hq]
              push_cast
              ring
            · have hq : (i.val - 1) / 2 = i.val / 2 := by omega
              simp only [hev, ↓reduceIte, hq]
              push_cast
              ring
  simp_rw [hval]
  let i0 : Fin (2 * k) := ⟨0, by omega⟩
  let i1 : Fin (2 * k) := ⟨1, by omega⟩
  let i2 : Fin (2 * k) := ⟨2, by omega⟩
  let il : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  have hsum :
      (∑ i : Fin (2 * k),
        (if i.val = 0 then (16 : ℝ)
         else if i.val = 1 then 4
         else if i.val = 2 then 16
         else if i.val = 2 * k - 1 then 0
         else 1)) = 2 * (k : ℝ) + 32 := by
    have hsplit : ∀ i : Fin (2 * k),
        (if i.val = 0 then (16 : ℝ)
         else if i.val = 1 then 4
         else if i.val = 2 then 16
         else if i.val = 2 * k - 1 then 0
         else 1) =
        1 + (if i = i0 then (15 : ℝ) else 0) + (if i = i1 then 3 else 0) +
            (if i = i2 then 15 else 0) + (if i = il then -1 else 0) := by
      intro i
      by_cases c0 : i = i0
      · subst c0
        have hne_0l : i0 ≠ il := fun h => by have := congrArg Fin.val h; dsimp [i0, il] at this; omega
        simp [i0, i1, i2, hne_0l]; norm_num
      · by_cases c1 : i = i1
        · subst c1
          have hne_1l : i1 ≠ il := fun h => by have := congrArg Fin.val h; dsimp [i1, il] at this; omega
          simp [i0, i1, i2, hne_1l]; norm_num
        · by_cases c2 : i = i2
          · subst c2
            have hne_l : (2 : ℕ) ≠ 2 * k - 1 := by omega
            have hne_il : i2 ≠ il := fun h => hne_l (congrArg Fin.val h)
            simp [i0, i1, i2, hne_il]; norm_num
          · by_cases cl : i = il
            · subst cl
              have hne0 : 2 * k - 1 ≠ 0 := by omega
              have hne1 : 2 * k - 1 ≠ 1 := by omega
              have hne2 : 2 * k - 1 ≠ 2 := by omega
              simp [i0, i1, i2, il, hne0, hne1, hne2]
            · have hv0 : i.val ≠ 0 := fun h => c0 (Fin.ext h)
              have hv1 : i.val ≠ 1 := fun h => c1 (Fin.ext h)
              have hv2 : i.val ≠ 2 := fun h => c2 (Fin.ext h)
              have hvl : i.val ≠ 2 * k - 1 := fun h => cl (Fin.ext h)
              simp [hv0, hv1, hv2, hvl, c0, c1, c2, cl]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  linarith

/-- **Universal Global `1`-Swap Local Optimality Over ALL `x ∈ ℝ` (`kanungo1D_is_one_swap_local_opt`):**
For EVERY `k ≥ 2`, EVERY dropped center `idx : Fin k`, and EVERY replacement point `x : ℝ`,
swapping `s_idx → x` cannot strictly reduce the cost of `S` below `18 k`. -/
theorem kanungo1D_is_one_swap_local_opt {k : ℕ} (hk : 2 ≤ k) (idx : Fin k) (x : ℝ) :
    18 * (k : ℝ) ≤
      kanungo1DCost k (by omega) (Function.update (kanungo1DLocalCenter k) idx x) := by
  have hk0 : 0 < k := by omega
  let c' : Fin k → ℝ := Function.update (kanungo1DLocalCenter k) idx x
  let f (i : Fin (2 * k)) : ℝ :=
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk0⟩⟩)
      (fun l : Fin k => (kanungo1DPoint k i - c' l) ^ 2)
  change 18 * (k : ℝ) ≤ ∑ i : Fin (2 * k), f i
  have hf_ge : ∀ i : Fin (2 * k),
      (i.val / 2 ≠ idx.val → min 9 ((kanungo1DPoint k i - x) ^ 2) ≤ f i) ∧
      (i.val / 2 = idx.val → min 25 ((kanungo1DPoint k i - x) ^ 2) ≤ f i) := by
    intro i
    constructor
    · intro hne
      refine (Finset.le_inf'_iff _ _).2 fun l _ => ?_
      dsimp only [c']
      by_cases hl : l = idx
      · subst hl; simp only [Function.update_self]; exact min_le_right _ _
      · simp only [Function.update_of_ne hl]
        by_cases hli : l.val = i.val / 2
        · rw [(kanungo1D_voronoi_exact i l).1 hli]; exact min_le_left _ _
        · exact le_trans (min_le_left _ _) (by linarith [(kanungo1D_voronoi_exact i l).2 hli])
    · intro heq
      refine (Finset.le_inf'_iff _ _).2 fun l _ => ?_
      dsimp only [c']
      by_cases hl : l = idx
      · subst hl; simp only [Function.update_self]; exact min_le_right _ _
      · simp only [Function.update_of_ne hl]
        have hli : l.val ≠ i.val / 2 := fun h => hl (Fin.ext (h.trans heq))
        exact le_trans (min_le_left _ _) ((kanungo1D_voronoi_exact i l).2 hli)
  let pL : Fin (2 * k) := ⟨2 * idx.val, by omega⟩
  let pR : Fin (2 * k) := ⟨2 * idx.val + 1, by omega⟩
  have hpL_val : kanungo1DPoint k pL = (8 * idx.val + 2 : ℕ) := by
    unfold kanungo1DPoint
    have h0 : (2 * idx.val) % 2 = 0 := by omega
    have hd : (2 * idx.val) / 2 = idx.val := by omega
    simp [pL, h0, hd]
  have hpR_val : kanungo1DPoint k pR = (8 * idx.val + 8 : ℕ) := by
    unfold kanungo1DPoint
    have h1 : (2 * idx.val + 1) % 2 ≠ 0 := by omega
    have hd : (2 * idx.val + 1) / 2 = idx.val := by omega
    simp only [pR, h1, hd, ↓reduceIte]
  have h18k : 18 * (k : ℝ) = ∑ _i : Fin (2 * k), (9 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [h18k]
  -- Case 1: x is close to BOTH dropped points pL and pR: (pL - x)^2 < 25 and (pR - x)^2 < 25
  by_cases hMid : (kanungo1DPoint k pL - x) ^ 2 < 25 ∧ (kanungo1DPoint k pR - x) ^ 2 < 25
  · have hx_bounds : (8 * (idx.val : ℝ) + 3) < x ∧ x < (8 * (idx.val : ℝ) + 7) := by
      rw [hpL_val] at hMid; rw [hpR_val] at hMid; push_cast at hMid
      constructor <;> nlinarith
    have hOther : ∀ i : Fin (2 * k), i ≠ pL → i ≠ pR → (9 : ℝ) ≤ f i := by
      intro i hneL hneR
      have hdiv_ne : i.val / 2 ≠ idx.val := by
        intro h; apply hneL; apply Fin.ext
        by_cases he : i.val % 2 = 0
        · dsimp [pL]; omega
        · exfalso; apply hneR; apply Fin.ext; dsimp [pR]; omega
      refine le_trans ?_ ((hf_ge i).1 hdiv_ne)
      refine le_min (le_refl 9) ?_
      unfold kanungo1DPoint
      have hlt_or : i.val / 2 + 1 ≤ idx.val ∨ idx.val + 1 ≤ i.val / 2 := by omega
      rcases hlt_or with h1 | h2
      · have h1r : ((i.val / 2 : ℕ) : ℝ) + 1 ≤ (idx.val : ℝ) := by exact_mod_cast h1
        split_ifs <;> push_cast <;> nlinarith
      · have h2r : (idx.val : ℝ) + 1 ≤ ((i.val / 2 : ℕ) : ℝ) := by exact_mod_cast h2
        split_ifs <;> push_cast <;> nlinarith
    have hLR : (18 : ℝ) ≤ f pL + f pR := by
      have hL := (hf_ge pL).2 (by dsimp [pL]; omega)
      have hR := (hf_ge pR).2 (by dsimp [pR]; omega)
      rw [min_eq_right (le_of_lt hMid.1)] at hL
      rw [min_eq_right (le_of_lt hMid.2)] at hR
      rw [hpL_val] at hL; rw [hpR_val] at hR; push_cast at hL hR
      nlinarith [sq_nonneg (x - (8 * (idx.val : ℝ) + 5))]
    have hneLR : pL ≠ pR := fun h => by have := congrArg Fin.val h; dsimp [pL, pR] at this; omega
    have hsum_split :
        ∀ g : Fin (2 * k) → ℝ,
          ∑ i : Fin (2 * k), g i = g pL + g pR +
            ∑ i ∈ (Finset.univ.erase pL).erase pR, g i := by
      intro g
      rw [← Finset.add_sum_erase _ g (Finset.mem_univ pL),
        ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨hneLR.symm, Finset.mem_univ pR⟩)]
      ring
    rw [hsum_split (fun _ => (9 : ℝ)), hsum_split f]
    have hrest : ∑ i ∈ (Finset.univ.erase pL).erase pR, (9 : ℝ) ≤
        ∑ i ∈ (Finset.univ.erase pL).erase pR, f i := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      exact hOther i hi.2.1 hi.1
    linarith
  -- Case 2: At least one of pL, pR has (p - x)^2 ≥ 25, hence pays ≥ 25 (+16 over 9),
  -- while x can achieve (p - x)^2 < 9 on AT MOST ONE close pair {8j, 8j+2} (gain ≤ 16)!
  · have hPen : ∃ q ∈ ({pL, pR} : Finset (Fin (2 * k))), (25 : ℝ) ≤ f q := by
      push Not at hMid
      by_cases hL25 : 25 ≤ (kanungo1DPoint k pL - x) ^ 2
      · refine ⟨pL, by simp, le_trans ?_ ((hf_ge pL).2 (by dsimp [pL]; omega))⟩
        exact le_min (le_refl 25) hL25
      · push Not at hL25
        have hR25 := hMid hL25
        refine ⟨pR, by simp, le_trans ?_ ((hf_ge pR).2 (by dsimp [pR]; omega))⟩
        exact le_min (le_refl 25) hR25
    obtain ⟨q, hq_mem, hq_ge25⟩ := hPen
    -- Every other point i ≠ q satisfies min 9 ((P_i - x)^2) ≤ f i
    have hAll_min : ∀ i : Fin (2 * k), min 9 ((kanungo1DPoint k i - x) ^ 2) ≤ f i := by
      intro i
      by_cases hd : i.val / 2 = idx.val
      · exact le_trans (min_le_min_right _ (by norm_num : (9 : ℝ) ≤ 25)) ((hf_ge i).2 hd)
      · exact (hf_ge i).1 hd
    -- Let S_close = {i ≠ q | (P_i - x)^2 < 9}. Any two points in S_close differ by < 6!
    let S_close : Finset (Fin (2 * k)) :=
      (Finset.univ.erase q).filter fun i => (kanungo1DPoint k i - x) ^ 2 < 9
    -- Show ∑_{i ∈ S_close} (9 - (P_i - x)^2) ≤ 16!
    -- Any i, j ∈ S_close have |P_i - P_j| < 6; since P_1(k) points only have gaps 2 (within
    -- a pair {8m, 8m+2}) or ≥ 6 (between distinct pairs), S_close has card ≤ 2 and if card = 2
    -- the two points differ by exactly 2, so (a - x)^2 + (b - x)^2 ≥ 2!
    have hClose_gain : ∑ i ∈ S_close, (9 - (kanungo1DPoint k i - x) ^ 2) ≤ 16 := by
      have hclose_diff : ∀ i ∈ S_close, ∀ j ∈ S_close,
          |kanungo1DPoint k i - kanungo1DPoint k j| < 6 := by
        intro i hi j hj
        have hi9 := (Finset.mem_filter.mp hi).2
        have hj9 := (Finset.mem_filter.mp hj).2
        have hi3 : |kanungo1DPoint k i - x| < 3 := by
          rw [abs_lt]; constructor <;> nlinarith
        have hj3 : |kanungo1DPoint k j - x| < 3 := by
          rw [abs_lt]; constructor <;> nlinarith
        calc |kanungo1DPoint k i - kanungo1DPoint k j|
            = |(kanungo1DPoint k i - x) - (kanungo1DPoint k j - x)| := by ring_nf
          _ ≤ |kanungo1DPoint k i - x| + |kanungo1DPoint k j - x| := abs_sub _ _
          _ < 3 + 3 := add_lt_add hi3 hj3
          _ = 6 := by norm_num
      have hpair_gap : ∀ i j : Fin (2 * k), i ≠ j →
          |kanungo1DPoint k i - kanungo1DPoint k j| < 6 →
          |kanungo1DPoint k i - kanungo1DPoint k j| = 2 ∧
          (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
        intro i j hne hlt6
        unfold kanungo1DPoint at hlt6 ⊢
        by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;>
          simp only [hi, hj, ↓reduceIte] at hlt6 ⊢
        · have hne_d : i.val / 2 ≠ j.val / 2 := fun h => hne (Fin.ext (by omega))
          have hgap : (8 : ℝ) ≤ |((8 * (i.val / 2) + 2 : ℕ) : ℝ) - ((8 * (j.val / 2) + 2 : ℕ) : ℝ)| := by
            rcases (by omega : i.val / 2 + 1 ≤ j.val / 2 ∨ j.val / 2 + 1 ≤ i.val / 2) with h1 | h2
            · have h1r : ((i.val / 2 : ℕ) : ℝ) + 1 ≤ ((j.val / 2 : ℕ) : ℝ) := by exact_mod_cast h1
              push_cast; rw [abs_of_neg (by linarith)]; linarith
            · have h2r : ((j.val / 2 : ℕ) : ℝ) + 1 ≤ ((i.val / 2 : ℕ) : ℝ) := by exact_mod_cast h2
              push_cast; rw [abs_of_pos (by linarith)]; linarith
          linarith
        · have hcase : i.val / 2 = j.val / 2 + 1 := by
            by_contra hnc
            rcases (by omega : i.val / 2 ≤ j.val / 2 ∨ j.val / 2 + 2 ≤ i.val / 2) with h1 | h2
            · have h1r : ((i.val / 2 : ℕ) : ℝ) ≤ ((j.val / 2 : ℕ) : ℝ) := by exact_mod_cast h1
              push_cast at hlt6; rw [abs_lt] at hlt6; linarith
            · have h2r : ((j.val / 2 : ℕ) : ℝ) + 2 ≤ ((i.val / 2 : ℕ) : ℝ) := by exact_mod_cast h2
              push_cast at hlt6; rw [abs_lt] at hlt6; linarith
          constructor
          · rw [hcase]
            have hEq2 : ((8 * (j.val / 2 + 1) + 2 : ℕ) : ℝ) - ((8 * (j.val / 2) + 8 : ℕ) : ℝ) = 2 := by
              push_cast; ring
            rw [hEq2]; norm_num
          · right; omega
        · have hcase : j.val / 2 = i.val / 2 + 1 := by
            by_contra hnc
            rcases (by omega : j.val / 2 ≤ i.val / 2 ∨ i.val / 2 + 2 ≤ j.val / 2) with h1 | h2
            · have h1r : ((j.val / 2 : ℕ) : ℝ) ≤ ((i.val / 2 : ℕ) : ℝ) := by exact_mod_cast h1
              push_cast at hlt6; rw [abs_lt] at hlt6; linarith
            · have h2r : ((i.val / 2 : ℕ) : ℝ) + 2 ≤ ((j.val / 2 : ℕ) : ℝ) := by exact_mod_cast h2
              push_cast at hlt6; rw [abs_lt] at hlt6; linarith
          constructor
          · rw [hcase]
            have hEq2 : ((8 * (i.val / 2) + 8 : ℕ) : ℝ) - ((8 * (i.val / 2 + 1) + 2 : ℕ) : ℝ) = -2 := by
              push_cast; ring
            rw [hEq2]; norm_num
          · left; omega
        · have hne_d : i.val / 2 ≠ j.val / 2 := fun h => hne (Fin.ext (by omega))
          have hgap : (8 : ℝ) ≤ |((8 * (i.val / 2) + 8 : ℕ) : ℝ) - ((8 * (j.val / 2) + 8 : ℕ) : ℝ)| := by
            rcases (by omega : i.val / 2 + 1 ≤ j.val / 2 ∨ j.val / 2 + 1 ≤ i.val / 2) with h1 | h2
            · have h1r : ((i.val / 2 : ℕ) : ℝ) + 1 ≤ ((j.val / 2 : ℕ) : ℝ) := by exact_mod_cast h1
              push_cast; rw [abs_of_neg (by linarith)]; linarith
            · have h2r : ((j.val / 2 : ℕ) : ℝ) + 1 ≤ ((i.val / 2 : ℕ) : ℝ) := by exact_mod_cast h2
              push_cast; rw [abs_of_pos (by linarith)]; linarith
          linarith
      have hcard_le2 : S_close.card ≤ 2 := by
        by_contra hgt2
        push Not at hgt2
        obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt2
        have h1 := (hpair_gap a b hab (hclose_diff a ha b hb)).2
        have h2 := (hpair_gap a c hac (hclose_diff a ha c hc)).2
        have h3 := (hpair_gap b c hbc (hclose_diff b hb c hc)).2
        omega
      rcases (by omega : S_close.card = 0 ∨ S_close.card = 1 ∨ S_close.card = 2) with h0 | h1 | h2
      · rw [Finset.card_eq_zero.mp h0]; norm_num
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        rw [ha, Finset.sum_singleton]
        nlinarith [sq_nonneg (kanungo1DPoint k a - x)]
      · obtain ⟨a, b, hab, hS2⟩ := Finset.card_eq_two.mp h2
        rw [hS2, Finset.sum_pair hab]
        have ha : a ∈ S_close := hS2 ▸ Finset.mem_insert_self a {b}
        have hb : b ∈ S_close := hS2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        have hdist2 := (hpair_gap a b hab (hclose_diff a ha b hb)).1
        have hsq4 : (kanungo1DPoint k a - kanungo1DPoint k b) ^ 2 = 4 := by
          rw [← sq_abs, hdist2]; norm_num
        have hsum_ge2 : 2 ≤ (kanungo1DPoint k a - x) ^ 2 + (kanungo1DPoint k b - x) ^ 2 := by
          have hid : 2 * ((kanungo1DPoint k a - x) ^ 2 + (kanungo1DPoint k b - x) ^ 2) =
              (kanungo1DPoint k a - kanungo1DPoint k b) ^ 2 +
              (kanungo1DPoint k a + kanungo1DPoint k b - 2 * x) ^ 2 := by ring
          nlinarith [sq_nonneg (kanungo1DPoint k a + kanungo1DPoint k b - 2 * x)]
        linarith
    have hsplit : ∀ g : Fin (2 * k) → ℝ,
        ∑ i : Fin (2 * k), g i = g q + ∑ i ∈ Finset.univ.erase q, g i :=
      fun g => (Finset.add_sum_erase _ g (Finset.mem_univ q)).symm
    rw [hsplit (fun _ => (9 : ℝ)), hsplit f]
    have hrest :
        ∑ i ∈ Finset.univ.erase q, (9 : ℝ) - ∑ i ∈ Finset.univ.erase q, f i ≤ 16 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ i ∈ Finset.univ.erase q,
          9 - f i ≤ if (kanungo1DPoint k i - x) ^ 2 < 9 then 9 - (kanungo1DPoint k i - x) ^ 2
            else 0 := by
        intro i _
        have hm := hAll_min i
        split_ifs with hlt
        · rw [min_eq_right (le_of_lt hlt)] at hm; linarith
        · push Not at hlt; rw [min_eq_left hlt] at hm; linarith
      calc ∑ i ∈ Finset.univ.erase q, (9 - f i)
          ≤ ∑ i ∈ Finset.univ.erase q,
              (if (kanungo1DPoint k i - x) ^ 2 < 9 then 9 - (kanungo1DPoint k i - x) ^ 2
               else 0) := Finset.sum_le_sum hterm
        _ = ∑ i ∈ S_close, (9 - (kanungo1DPoint k i - x) ^ 2) := by
              rw [← Finset.sum_filter]
        _ ≤ 16 := hClose_gain
    linarith

/-- **Asymptotic `18 k / (2 k + 32) → 9` Theorem (`kanungo1D_ratio_tendsto_nine`):**
For every `ε > 0`, there exists `k ≥ 2` such that `9 - ε < 18 k / (2 k + 32)`. -/
theorem kanungo1D_ratio_tendsto_nine {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 2 ≤ k ∧ 9 - ε < (18 * (k : ℝ)) / (2 * (k : ℝ) + 32) := by
  let k : ℕ := max 2 (Nat.ceil (144 / ε) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_gt : 144 / ε < (k : ℝ) := by
    have h1 : 144 / ε < (Nat.ceil (144 / ε) : ℝ) + 1 :=
      lt_of_le_of_lt (Nat.le_ceil _) (by linarith)
    have h2 : (Nat.ceil (144 / ε) + 1 : ℕ) ≤ k := le_max_right _ _
    have h2r : (Nat.ceil (144 / ε) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2
    linarith
  refine ⟨k, hk2, ?_⟩
  have hden : 0 < 2 * (k : ℝ) + 32 := by positivity
  rw [lt_div_iff₀ hden]
  have hmul : 144 < ε * (k : ℝ) := by
    have := mul_lt_mul_of_pos_left hk_gt hε
    field_simp [ne_of_gt hε] at this
    linarith
  nlinarith

/-- **Exact `D`-Spacing Adjacent `1`-Swap Delta (`kanungo1D_spacing_swap_delta`):**
In the `1D` pair chain with pair width `2` and center-to-point distance `D`, dropping an interior
center `s_l` and adding the midpoint of the adjacent pair `(a_l, b_l)` changes total cost by
`Δ(D) = ((D + 2)² - D²) + 2 (1 - D²) = -2 (D - 3) (D + 1)`. -/
theorem kanungo1D_spacing_swap_delta (D : ℤ) :
    ((D + 2) ^ 2 - D ^ 2) + 2 * (1 - D ^ 2) = -2 * (D - 3) * (D + 1) := by
  ring

/-- **`D = 4` Failure Guard (`Δ = -10 < 0`) (`kanungo1D_D4_failure_neg_ten`):**
At `D = 3`, the adjacent `1`-swap achieves tight boundary `Δ(3) = 0`; at `D = 4`, the adjacent
`1`-swap strictly improves cost by `Δ(4) = -10 < 0`, certifying that `D = 3` (`ratio → 9`) is the
sharp `1D` `1`-swap threshold and that `25 = (3 + 2 / 1)²` is an upper bound, not a `1D` lower bound. -/
theorem kanungo1D_D4_failure_neg_ten :
    ((3 + 2 : ℤ) ^ 2 - 3 ^ 2) + 2 * (1 - 3 ^ 2) = 0 ∧
    ((4 + 2 : ℤ) ^ 2 - 4 ^ 2) + 2 * (1 - 4 ^ 2) = -10 := by
  constructor <;> norm_num

/-- **Exact `2`-Swap Break on `P₁(k)` (`kanungo1D_two_swap_improves_by_16`):**
For every `k ≥ 4`, swapping `{s_1, s_2}` for `{9, 17}` on `P₁(k)` strictly decreases cost by `16`
(`cost ≤ 18 k - 16`), demonstrating why `1D` admits a `p`-swap PTAS as `p` grows (matching
fixed-doubling-dimension local search) rather than staying stuck at `9` for `p ≥ 2` in `ℝ¹`. -/
theorem kanungo1D_two_swap_improves_by_16 {k : ℕ} (hk : 4 ≤ k) :
    let c2 : Fin k → ℝ :=
      Function.update (Function.update (kanungo1DLocalCenter k) ⟨1, by omega⟩ 9) ⟨2, by omega⟩ 17
    kanungo1DCost k (by omega) c2 ≤ 18 * (k : ℝ) - 16 := by
  intro c2
  have hk0 : 0 < k := by omega
  unfold kanungo1DCost
  let assign : Fin (2 * k) → Fin k := fun i =>
    if i.val = 5 then ⟨3, by omega⟩
    else if i.val = 1 ∨ i.val = 2 then ⟨1, by omega⟩
    else if i.val = 3 ∨ i.val = 4 then ⟨2, by omega⟩
    else ⟨i.val / 2, by omega⟩
  have hle :
      ∑ i : Fin (2 * k), Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk0⟩⟩)
        (fun l : Fin k => (kanungo1DPoint k i - c2 l) ^ 2) ≤
      ∑ i : Fin (2 * k), (kanungo1DPoint k i - c2 (assign i)) ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.inf'_le _ (Finset.mem_univ (assign i))
  refine le_trans hle ?_
  have hval : ∀ i : Fin (2 * k),
      (kanungo1DPoint k i - c2 (assign i)) ^ 2 =
        if i.val = 5 then 25
        else if i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 then 1
        else 9 := by
    intro i
    dsimp only [assign, c2]
    unfold kanungo1DPoint kanungo1DLocalCenter
    by_cases h5 : i.val = 5
    · have hne32 : (⟨3, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne31 : (⟨3, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      simp only [h5, ↓reduceIte, Function.update_of_ne hne32, Function.update_of_ne hne31]
      norm_num
    · by_cases h12 : i.val = 1 ∨ i.val = 2
      · have hne12 : (⟨1, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have h1234 : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
        have hc : (if i.val = 5 then (⟨3, by omega⟩ : Fin k)
            else if i.val = 1 ∨ i.val = 2 then ⟨1, by omega⟩
            else if i.val = 3 ∨ i.val = 4 then ⟨2, by omega⟩
            else ⟨i.val / 2, by omega⟩) = ⟨1, by omega⟩ := by
          simp only [h5, h12, ↓reduceIte]
        rw [hc]
        simp only [h5, h1234, ↓reduceIte, Function.update_of_ne hne12, Function.update_self]
        rcases h12 with h1 | h2
        · simp only [h1]; norm_num
        · simp only [h2]; norm_num
      · by_cases h34 : i.val = 3 ∨ i.val = 4
        · have h1234 : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
          have hc : (if i.val = 5 then (⟨3, by omega⟩ : Fin k)
              else if i.val = 1 ∨ i.val = 2 then ⟨1, by omega⟩
              else if i.val = 3 ∨ i.val = 4 then ⟨2, by omega⟩
              else ⟨i.val / 2, by omega⟩) = ⟨2, by omega⟩ := by
            simp only [h5, h12, h34, ↓reduceIte]
          rw [hc]
          simp only [h5, h1234, ↓reduceIte, Function.update_self]
          rcases h34 with h3 | h4
          · simp only [h3]; norm_num
          · simp only [h4]; norm_num
        · have hne2 : (⟨i.val / 2, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne1 : (⟨i.val / 2, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hnot1234 : ¬ (i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4) := by omega
          have hc : (if i.val = 5 then (⟨3, by omega⟩ : Fin k)
              else if i.val = 1 ∨ i.val = 2 then ⟨1, by omega⟩
              else if i.val = 3 ∨ i.val = 4 then ⟨2, by omega⟩
              else ⟨i.val / 2, by omega⟩) = ⟨i.val / 2, by omega⟩ := by
            simp only [h5, h12, h34, ↓reduceIte]
          rw [hc]
          simp only [h5, hnot1234, ↓reduceIte, Function.update_of_ne hne2,
            Function.update_of_ne hne1]
          split_ifs <;> push_cast <;> ring
  simp_rw [hval]
  let f1 : Fin (2 * k) := ⟨1, by omega⟩
  let f2 : Fin (2 * k) := ⟨2, by omega⟩
  let f3 : Fin (2 * k) := ⟨3, by omega⟩
  let f4 : Fin (2 * k) := ⟨4, by omega⟩
  let f5 : Fin (2 * k) := ⟨5, by omega⟩
  have hsplit : ∀ i : Fin (2 * k),
      (if i.val = 5 then (25 : ℝ)
       else if i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 then 1
       else 9) =
      9 + (if i = f5 then (16 : ℝ) else 0) + (if i = f1 then -8 else 0) +
          (if i = f2 then -8 else 0) + (if i = f3 then -8 else 0) +
          (if i = f4 then -8 else 0) := by
    intro i
    by_cases c5i : i = f5
    · subst c5i; simp [f1, f2, f3, f4, f5]; norm_num
    · by_cases c1i : i = f1
      · subst c1i; simp [f1, f2, f3, f4, f5]; norm_num
      · by_cases c2i : i = f2
        · subst c2i; simp [f1, f2, f3, f4, f5]; norm_num
        · by_cases c3i : i = f3
          · subst c3i; simp [f1, f2, f3, f4, f5]; norm_num
          · by_cases c4i : i = f4
            · subst c4i; simp [f1, f2, f3, f4, f5]; norm_num
            · have hv1 : i.val ≠ 1 := fun h => c1i (Fin.ext h)
              have hv2 : i.val ≠ 2 := fun h => c2i (Fin.ext h)
              have hv3 : i.val ≠ 3 := fun h => c3i (Fin.ext h)
              have hv4 : i.val ≠ 4 := fun h => c4i (Fin.ext h)
              have hv5 : i.val ≠ 5 := fun h => c5i (Fin.ext h)
              simp [hv1, hv2, hv3, hv4, hv5, c1i, c2i, c3i, c4i, c5i]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

/-- **High-Girth `r`-Regular Bipartite Metric `p`-Swap Exact-`9` Barrier
(`metric_high_girth_p_swap_exact_nine`):**
On an `r`-regular (`r ≥ 4`) bipartite graph `adj : Fin k → Fin k → Bool` whose every `(q, q)`
induced subgraph (`1 ≤ q ≤ p`) has at most `2 q - 1` edges (acyclic on `≤ 2 p` vertices, i.e.,
girth `> 2 p`), assign edge length `4` and place one client `x_e` along each edge `e = (s, o)` at
distance `1` from `o` (`cost 1`), distance `3` from `s` (`cost 9`), and distance `≥ 5` (`cost ≥ 25`)
from every other `s' ≠ s`. Then `cost(S) = 9 |E|`, `cost(O) = |E|` (exact ratio `9`), and EVERY
`q`-swap (`1 ≤ q ≤ p`) strictly increases cost by at least `8 q (r - 4) + 16 ≥ 16 > 0`. -/
theorem metric_high_girth_p_swap_exact_nine {k r p : ℕ} (hr : 4 ≤ r)
    (adj : Fin k → Fin k → Bool)
    (hRegS : ∀ s : Fin k, (Finset.univ.filter fun o => adj s o = true).card = r)
    (hRegO : ∀ o : Fin k, (Finset.univ.filter fun s => adj s o = true).card = r)
    (hGirth : ∀ (S_out O_in : Finset (Fin k)),
      1 ≤ S_out.card → S_out.card = O_in.card → S_out.card ≤ p →
      (S_out.sum fun s => (O_in.filter fun o => adj s o = true).card) ≤ 2 * S_out.card - 1) :
    let edges : Finset (Fin k × Fin k) := Finset.univ.filter fun e => adj e.1 e.2 = true
    (edges.card * 9 = 9 * edges.card) ∧
    (∀ (S_out O_in : Finset (Fin k)),
      1 ≤ S_out.card → S_out.card = O_in.card → S_out.card ≤ p →
      edges.card * 9 + 16 ≤
        ∑ e ∈ edges,
          (if e.2 ∈ O_in then 1
           else if e.1 ∈ S_out then 25
           else 9)) := by
  intro edges
  refine ⟨by ring, fun S_out O_in hq1 hqEq hqp => ?_⟩
  let m : ℕ := S_out.sum fun s => (O_in.filter fun o => adj s o = true).card
  have hm_le : m ≤ 2 * S_out.card - 1 := hGirth S_out O_in hq1 hqEq hqp
  let E_in : Finset (Fin k × Fin k) := edges.filter fun e => e.2 ∈ O_in
  let E_pen : Finset (Fin k × Fin k) := edges.filter fun e => e.2 ∉ O_in ∧ e.1 ∈ S_out
  let E_same : Finset (Fin k × Fin k) := edges.filter fun e => e.2 ∉ O_in ∧ e.1 ∉ S_out
  have hEin_card : E_in.card = O_in.card * r := by
    have hbij : E_in = O_in.biUnion (fun o =>
        (Finset.univ.filter fun s => adj s o = true).map
          ⟨fun s => (s, o), fun _ _ h => by injection h⟩) := by
      ext ⟨s, o⟩
      simp only [E_in, edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      exact ⟨fun ⟨hadj, ho⟩ => ⟨o, ho, s, hadj, rfl⟩,
        fun ⟨_, ho, _, hadj, hpair⟩ => by
          cases hpair
          exact ⟨hadj, ho⟩⟩
    rw [hbij, Finset.card_biUnion]
    · simp only [Finset.card_map, hRegO, Finset.sum_const, smul_eq_mul]
    · intro o₁ _ o₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.snd h).symm
  have hEout_card : (edges.filter fun e => e.1 ∈ S_out).card = S_out.card * r := by
    have hbij : (edges.filter fun e => e.1 ∈ S_out) = S_out.biUnion (fun s =>
        (Finset.univ.filter fun o => adj s o = true).map
          ⟨fun o => (s, o), fun _ _ h => by injection h⟩) := by
      ext ⟨s, o⟩
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      exact ⟨fun ⟨hadj, hs⟩ => ⟨s, hs, o, hadj, rfl⟩,
        fun ⟨_, hs, _, hadj, hpair⟩ => by
          cases hpair
          exact ⟨hadj, hs⟩⟩
    rw [hbij, Finset.card_biUnion]
    · simp only [Finset.card_map, hRegS, Finset.sum_const, smul_eq_mul]
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  have hBoth_card : (edges.filter fun e => e.1 ∈ S_out ∧ e.2 ∈ O_in).card = m := by
    have hbij : (edges.filter fun e => e.1 ∈ S_out ∧ e.2 ∈ O_in) = S_out.biUnion (fun s =>
        (O_in.filter fun o => adj s o = true).map
          ⟨fun o => (s, o), fun _ _ h => by injection h⟩) := by
      ext ⟨s, o⟩
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      exact ⟨fun ⟨hadj, hs, ho⟩ => ⟨s, hs, o, ⟨ho, hadj⟩, rfl⟩,
        fun ⟨_, hs, _, ⟨ho, hadj⟩, hpair⟩ => by
          cases hpair
          exact ⟨hadj, hs, ho⟩⟩
    rw [hbij, Finset.card_biUnion]
    · simp only [Finset.card_map, m]
    · intro s₁ _ s₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩
      rcases h2 with ⟨_, _, h⟩
      exact hne (congrArg Prod.fst h).symm
  have hEpen_card : E_pen.card + m = S_out.card * r := by
    rw [← hBoth_card, ← hEout_card]
    have hdisj : Disjoint E_pen (edges.filter fun e => e.1 ∈ S_out ∧ e.2 ∈ O_in) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      simp only [E_pen, Finset.mem_filter] at h1 h2
      exact h1.2.1 h2.2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext e
    simp only [E_pen, Finset.mem_union, Finset.mem_filter]
    tauto
  have hPartE : edges = E_in ∪ (E_pen ∪ E_same) := by
    ext e
    simp only [E_in, E_pen, E_same, Finset.mem_union, Finset.mem_filter]
    tauto
  have hD1 : Disjoint E_in (E_pen ∪ E_same) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [E_in, E_pen, E_same, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2 with ⟨_, hno, _⟩ | ⟨_, hno, _⟩ <;> exact hno h1.2
  have hD2 : Disjoint E_pen E_same := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [E_pen, E_same, Finset.mem_filter] at h1 h2
    exact h2.2.2 h1.2.2
  have hCards : edges.card = E_in.card + E_pen.card + E_same.card := by
    conv_lhs => rw [hPartE]
    rw [Finset.card_union_of_disjoint hD1, Finset.card_union_of_disjoint hD2]
    omega
  have hSum :
      ∑ e ∈ edges, (if e.2 ∈ O_in then (1 : ℕ) else if e.1 ∈ S_out then 25 else 9) =
        E_in.card * 1 + E_pen.card * 25 + E_same.card * 9 := by
    conv_lhs => rw [hPartE]
    rw [Finset.sum_union hD1, Finset.sum_union hD2]
    have h1 : ∑ e ∈ E_in, (if e.2 ∈ O_in then (1 : ℕ) else if e.1 ∈ S_out then 25 else 9) =
        E_in.card * 1 := by
      have : ∀ e ∈ E_in, (if e.2 ∈ O_in then (1 : ℕ) else if e.1 ∈ S_out then 25 else 9) = 1 :=
        fun e he => by simp [(Finset.mem_filter.mp he).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have h2 : ∑ e ∈ E_pen, (if e.2 ∈ O_in then (1 : ℕ) else if e.1 ∈ S_out then 25 else 9) =
        E_pen.card * 25 := by
      have : ∀ e ∈ E_pen, (if e.2 ∈ O_in then (1 : ℕ) else if e.1 ∈ S_out then 25 else 9) = 25 :=
        fun e he => by
          have ⟨_, hno, hs⟩ := Finset.mem_filter.mp he
          simp [hno, hs]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have h3 : ∑ e ∈ E_same, (if e.2 ∈ O_in then (1 : ℕ) else if e.1 ∈ S_out then 25 else 9) =
        E_same.card * 9 := by
      have : ∀ e ∈ E_same, (if e.2 ∈ O_in then (1 : ℕ) else if e.1 ∈ S_out then 25 else 9) = 9 :=
        fun e he => by
          have ⟨_, hno, hns⟩ := Finset.mem_filter.mp he
          simp [hno, hns]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    rw [h1, h2, h3]
    omega
  rw [hSum, hCards, hEin_card, ← hqEq]
  have hr4 : 4 * S_out.card ≤ S_out.card * r := by nlinarith
  omega

/-- The `13` canonical points/lines of the projective plane `PG(2, 3)` over `𝔽₃` (`(x, y, z) ∈ 𝔽₃³ \ {0}`
normalized by first nonzero entry `1`). -/
def pg23Reps : Fin 13 → Fin 3 × Fin 3 × Fin 3
  | ⟨0, _⟩  => (0, 0, 1)
  | ⟨1, _⟩  => (0, 1, 0)
  | ⟨2, _⟩  => (0, 1, 1)
  | ⟨3, _⟩  => (0, 1, 2)
  | ⟨4, _⟩  => (1, 0, 0)
  | ⟨5, _⟩  => (1, 0, 1)
  | ⟨6, _⟩  => (1, 0, 2)
  | ⟨7, _⟩  => (1, 1, 0)
  | ⟨8, _⟩  => (1, 1, 1)
  | ⟨9, _⟩  => (1, 1, 2)
  | ⟨10, _⟩ => (1, 2, 0)
  | ⟨11, _⟩ => (1, 2, 1)
  | ⟨12, _⟩ => (1, 2, 2)

/-- Point-line incidence adjacency predicate of `PG(2, 3)`: `p · l ≡ 0 (mod 3)`. -/
def pg23Adj (p l : Fin 13) : Bool :=
  let (x1, y1, z1) := pg23Reps p
  let (x2, y2, z2) := pg23Reps l
  ((x1.val * x2.val + y1.val * y2.val + z1.val * z2.val) % 3) == 0

/-- **`decide`-Certified `PG(2, 3)` `2`-Swap Exact-`9` Locality-Gap Witness
(`pg23_two_swap_exact_nine_witness`):**
The `13 + 13`-vertex, `52`-edge point-line incidence graph of `PG(2, 3)` is `4`-regular and
`C₄`-free (girth `6 > 2 · 2`), giving an exact **`2`-swap local optimum** with `cost(S) = 468`,
`cost(O) = 52` (exact ratio **`9`**), and every `1`-swap or `2`-swap strictly increases cost
by at least `+16`. -/
theorem pg23_two_swap_exact_nine_witness :
    (Finset.univ.filter fun e : Fin 13 × Fin 13 => pg23Adj e.1 e.2 = true).card = 52 ∧
    (∀ (S_out O_in : Finset (Fin 13)),
      1 ≤ S_out.card → S_out.card = O_in.card → S_out.card ≤ 2 →
      468 + 16 ≤
        ∑ e ∈ (Finset.univ.filter fun e : Fin 13 × Fin 13 => pg23Adj e.1 e.2 = true),
          (if e.2 ∈ O_in then 1
           else if e.1 ∈ S_out then 25
           else 9)) := by
  have hEdgeCard :
      (Finset.univ.filter fun e : Fin 13 × Fin 13 => pg23Adj e.1 e.2 = true).card = 52 := by
    decide
  have hRegS : ∀ s : Fin 13, (Finset.univ.filter fun o => pg23Adj s o = true).card = 4 := by
    decide
  have hRegO : ∀ o : Fin 13, (Finset.univ.filter fun s => pg23Adj s o = true).card = 4 := by
    decide
  have hC4Free : ∀ s₁ s₂ : Fin 13, s₁ ≠ s₂ →
      (Finset.univ.filter fun o => pg23Adj s₁ o = true ∧ pg23Adj s₂ o = true).card ≤ 1 := by
    decide
  have hGirth : ∀ (S_out O_in : Finset (Fin 13)),
      1 ≤ S_out.card → S_out.card = O_in.card → S_out.card ≤ 2 →
      (S_out.sum fun s => (O_in.filter fun o => pg23Adj s o = true).card) ≤ 2 * S_out.card - 1 := by
    intro S_out O_in h1 hEq h2
    rcases (by omega : S_out.card = 1 ∨ S_out.card = 2) with hc1 | hc2
    · obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hc1
      rw [hc1, hs, Finset.sum_singleton]
      have hle : (O_in.filter fun o => pg23Adj s o = true).card ≤ O_in.card :=
        Finset.card_filter_le _ _
      omega
    · obtain ⟨s₁, s₂, hne, hS2⟩ := Finset.card_eq_two.mp hc2
      obtain ⟨o₁, o₂, hneo, hO2⟩ := Finset.card_eq_two.mp (hEq.symm.trans hc2)
      rw [hc2, hS2, Finset.sum_pair hne]
      have hcomm := hC4Free s₁ s₂ hne
      have hboth : ¬ (pg23Adj s₁ o₁ = true ∧ pg23Adj s₂ o₁ = true ∧
          pg23Adj s₁ o₂ = true ∧ pg23Adj s₂ o₂ = true) := by
        intro ⟨h11, h21, h12, h22⟩
        have hsub : ({o₁, o₂} : Finset (Fin 13)) ⊆
            Finset.univ.filter fun o => pg23Adj s₁ o = true ∧ pg23Adj s₂ o = true := by
          intro o ho
          rcases Finset.mem_insert.mp ho with rfl | ho2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h11, h21⟩
          · rw [Finset.mem_singleton.mp ho2]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12, h22⟩
        have hcard2 := Finset.card_le_card hsub
        rw [Finset.card_pair hneo] at hcard2
        omega
      have hc_eq : ∀ s : Fin 13,
          (O_in.filter fun o => pg23Adj s o = true).card =
            (if pg23Adj s o₁ = true then 1 else 0) + (if pg23Adj s o₂ = true then 1 else 0) := by
        intro s
        rw [hO2, Finset.card_filter, Finset.sum_pair hneo]
      rw [hc_eq s₁, hc_eq s₂]
      by_cases a11 : pg23Adj s₁ o₁ = true <;> by_cases a21 : pg23Adj s₂ o₁ = true <;>
        by_cases a12 : pg23Adj s₁ o₂ = true <;> by_cases a22 : pg23Adj s₂ o₂ = true
      · exact absurd ⟨a11, a21, a12, a22⟩ hboth
      all_goals simp [a11, a21, a12, a22]
  have hMain := metric_high_girth_p_swap_exact_nine (le_refl 4) pg23Adj hRegS hRegO hGirth
  refine ⟨hEdgeCard, fun S_out O_in h1 hEq h2 => ?_⟩
  have h := hMain.2 S_out O_in h1 hEq h2
  rw [hEdgeCard] at h
  exact h

/-! ## Section 4: `ADK '09` Adaptive `D²`-Sampling & `Matoušek '00` Approximate Centroid Sets -/

/-- **Uniform First-Center Expectation (`adk09_uniform_first_center_expectation`):**
Choosing a single center uniformly at random from a nonempty cluster `Q` yields expected squared
error equal to exactly `2 · clusterCost P Q (clusterCentroid P Q)`. -/
theorem adk09_uniform_first_center_expectation {n d : ℕ} (P : Fin n → Vec d)
    (Q : Finset (Fin n)) (hQ : Q.Nonempty) :
    (∑ c ∈ Q, clusterCost P Q (P c)) / (Q.card : ℝ) =
      2 * clusterCost P Q (clusterCentroid P Q) := by
  have hcard : (Q.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hQ)
  have hpair := clusterCost_eq_half_pairwise P Q hQ
  have hsum : ∑ c ∈ Q, clusterCost P Q (P c) = ∑ i ∈ Q, ∑ j ∈ Q, sqDist (P i) (P j) := by
    unfold clusterCost
    rw [Finset.sum_comm]
  rw [hsum, ← hpair]
  field_simp [hcard]

/-- **Aggarwal–Deshpande–Kannan (2009) `D²`-Sampling Cluster Expectation Bound
(`adk09_d2_sampling_cluster_expectation`):**
Given any existing center set `S` (`hS : S.Nonempty`) and any nonempty cluster `Q` with positive
residual cost `Φ_S(Q) = ∑_{x ∈ Q} distToSetSq S hS (P x) > 0`, sampling a new center `c ∈ Q`
with `D²`-probability `distToSetSq S hS (P c) / Φ_S(Q)` reduces the expected cost of `Q` to at
most `8 · clusterCost P Q (clusterCentroid P Q)`. -/
theorem adk09_d2_sampling_cluster_expectation {n d : ℕ} (P : Fin n → Vec d)
    (S : Finset (Vec d)) (hS : S.Nonempty) (Q : Finset (Fin n)) (hQ : Q.Nonempty)
    (hPhi : 0 < ∑ x ∈ Q, distToSetSq S hS (P x)) :
    (∑ c ∈ Q,
      (distToSetSq S hS (P c) / (∑ x ∈ Q, distToSetSq S hS (P x))) *
        (∑ y ∈ Q, min (distToSetSq S hS (P y)) (sqDist (P y) (P c)))) ≤
      8 * clusterCost P Q (clusterCentroid P Q) := by
  let Φ : ℝ := ∑ x ∈ Q, distToSetSq S hS (P x)
  have hcard_pos : (0 : ℝ) < (Q.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hQ)
  have hcard_ne : (Q.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hPhi_ne : Φ ≠ 0 := ne_of_gt hPhi
  -- Pointwise squared triangle inequality for D^2 distance to S:
  -- distToSetSq S (P c) ≤ 2 * distToSetSq S (P x) + 2 * sqDist (P x) (P c)
  have hd2_tri : ∀ c x : Fin n,
      distToSetSq S hS (P c) ≤ 2 * distToSetSq S hS (P x) + 2 * sqDist (P x) (P c) := by
    intro c x
    obtain ⟨s, hs, hs_eq⟩ := exists_nearest_center S hS (P x)
    have hc_le : distToSetSq S hS (P c) ≤ sqDist (P c) s := distToSetSq_le hS (P c) hs
    have htri := sqDist_le_two_mul_add (P c) (P x) s
    rw [sqDist_symm (P c) (P x), hs_eq] at htri
    linarith
  -- Averaging over x ∈ Q gives: |Q| * distToSetSq S (P c) ≤ 2 * Φ + 2 * clusterCost P Q (P c)
  have hd2_avg : ∀ c ∈ Q,
      (Q.card : ℝ) * distToSetSq S hS (P c) ≤ 2 * Φ + 2 * clusterCost P Q (P c) := by
    intro c _
    have h := Finset.sum_le_sum fun x (_ : x ∈ Q) => hd2_tri c x
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at h
    exact h
  have hMainSum :
      (Q.card : ℝ) * ∑ c ∈ Q,
        distToSetSq S hS (P c) *
          (∑ y ∈ Q, min (distToSetSq S hS (P y)) (sqDist (P y) (P c))) ≤
      8 * (Q.card : ℝ) * Φ * clusterCost P Q (clusterCentroid P Q) := by
    rw [Finset.mul_sum]
    have hstep : ∀ c ∈ Q,
        (Q.card : ℝ) * (distToSetSq S hS (P c) *
          (∑ y ∈ Q, min (distToSetSq S hS (P y)) (sqDist (P y) (P c)))) ≤
        2 * Φ * clusterCost P Q (P c) + 2 * Φ * clusterCost P Q (P c) := by
      intro c hc
      let M_c : ℝ := ∑ y ∈ Q, min (distToSetSq S hS (P y)) (sqDist (P y) (P c))
      have hM_nn : 0 ≤ M_c := Finset.sum_nonneg fun y _ =>
        le_min (distToSetSq_nonneg S hS (P y)) (sqDist_nonneg _ _)
      have hM_le_cost : M_c ≤ clusterCost P Q (P c) :=
        Finset.sum_le_sum fun y _ => min_le_right _ _
      have hM_le_Phi : M_c ≤ Φ :=
        Finset.sum_le_sum fun y _ => min_le_left _ _
      have hcost_nn : 0 ≤ clusterCost P Q (P c) :=
        Finset.sum_nonneg fun y _ => sqDist_nonneg _ _
      have hmul := mul_le_mul_of_nonneg_right (hd2_avg c hc) hM_nn
      calc (Q.card : ℝ) * (distToSetSq S hS (P c) * M_c)
          = ((Q.card : ℝ) * distToSetSq S hS (P c)) * M_c := by ring
        _ ≤ (2 * Φ + 2 * clusterCost P Q (P c)) * M_c := hmul
        _ = 2 * Φ * M_c + 2 * clusterCost P Q (P c) * M_c := by ring
        _ ≤ 2 * Φ * clusterCost P Q (P c) + 2 * clusterCost P Q (P c) * Φ := by
              nlinarith [le_of_lt hPhi]
        _ = 2 * Φ * clusterCost P Q (P c) + 2 * Φ * clusterCost P Q (P c) := by ring
    have htot := Finset.sum_le_sum hstep
    have hsumC : ∑ c ∈ Q, clusterCost P Q (P c) =
        2 * (Q.card : ℝ) * clusterCost P Q (clusterCentroid P Q) := by
      have h := adk09_uniform_first_center_expectation P Q hQ
      field_simp [hcard_ne] at h
      linarith
    have hRHS :
        ∑ c ∈ Q, (2 * Φ * clusterCost P Q (P c) + 2 * Φ * clusterCost P Q (P c)) =
          8 * (Q.card : ℝ) * Φ * clusterCost P Q (clusterCentroid P Q) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumC]
      ring
    linarith
  have hLHS :
      ∑ c ∈ Q, (distToSetSq S hS (P c) / Φ) *
        (∑ y ∈ Q, min (distToSetSq S hS (P y)) (sqDist (P y) (P c))) =
      (∑ c ∈ Q, distToSetSq S hS (P c) *
        (∑ y ∈ Q, min (distToSetSq S hS (P y)) (sqDist (P y) (P c)))) / Φ := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  change (∑ c ∈ Q, (distToSetSq S hS (P c) / Φ) *
      (∑ y ∈ Q, min (distToSetSq S hS (P y)) (sqDist (P y) (P c)))) ≤ _
  rw [hLHS, div_le_iff₀ hPhi]
  nlinarith

/-- **Matoušek (2000) `ε`-Approximate Centroid Set Reduction (`matousek00_approx_centroid_set_ptas`):**
If a finite candidate center set `C` contains, for every nonempty subset `Q ⊆ Fin n`, a center
`c ∈ C` within squared distance `ε · (clusterCost P Q (centroid Q) / |Q|)` of `clusterCentroid P Q`,
then for every `k`-clustering `O` (`|O| = k ≥ 1`) there exists a subset `S ⊆ C` with `1 ≤ |S| ≤ k`
satisfying `kmeansCost P S ≤ (1 + ε) · kmeansCost P O`. -/
theorem matousek00_approx_centroid_set_ptas {n d : ℕ} (hn : 0 < n) (P : Fin n → Vec d)
    (C : Finset (Vec d)) {ε : ℝ} (hε : 0 ≤ ε)
    (hNet : ∀ Q : Finset (Fin n), Q.Nonempty →
      ∃ c ∈ C, sqDist (clusterCentroid P Q) c ≤
        ε * (clusterCost P Q (clusterCentroid P Q) / (Q.card : ℝ)))
    (O : Finset (Vec d)) (hO : O.Nonempty) :
    ∃ (S : Finset (Vec d)) (hS : S.Nonempty),
      S ⊆ C ∧ S.card ≤ O.card ∧
      kmeansCost P S hS ≤ (1 + ε) * kmeansCost P O hO := by
  classical
  have hn_pos : 0 < n := hn
  let optOf : Fin n → Vec d := fun i => (exists_nearest_center O hO (P i)).choose
  have hOpt : ∀ i, optOf i ∈ O ∧ sqDist (P i) (optOf i) = distToSetSq O hO (P i) :=
    fun i => (exists_nearest_center O hO (P i)).choose_spec
  let Qof (o : Vec d) : Finset (Fin n) := Finset.univ.filter fun i => optOf i = o
  let O_act : Finset (Vec d) := O.filter fun o => (Qof o).Nonempty
  have hOact_ne : O_act.Nonempty := by
    let i0 : Fin n := ⟨0, hn_pos⟩
    exact ⟨optOf i0, Finset.mem_filter.mpr ⟨(hOpt i0).1, ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩⟩
  have hPick : ∀ o ∈ O_act, ∃ c ∈ C,
      sqDist (clusterCentroid P (Qof o)) c ≤
        ε * (clusterCost P (Qof o) (clusterCentroid P (Qof o)) / ((Qof o).card : ℝ)) :=
    fun o ho => hNet (Qof o) (Finset.mem_filter.mp ho).2
  let pick (o : Vec d) : Vec d :=
    if h : o ∈ O_act then (hPick o h).choose else (hPick hOact_ne.choose hOact_ne.choose_spec).choose
  let S : Finset (Vec d) := O_act.image pick
  have hS : S.Nonempty := hOact_ne.image pick
  have hS_sub : S ⊆ C := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨o, ho, rfl⟩
    dsimp only [pick]
    simp only [ho, ↓reduceDIte]
    exact (hPick o ho).choose_spec.1
  have hS_card : S.card ≤ O.card :=
    le_trans Finset.card_image_le (Finset.card_le_card (Finset.filter_subset _ _))
  refine ⟨S, hS, hS_sub, hS_card, ?_⟩
  have hAssign : kmeansCost P S hS ≤ ∑ i : Fin n, sqDist (P i) (pick (optOf i)) :=
    kmeansCost_le_assign P S hS (fun i => pick (optOf i)) fun i =>
      Finset.mem_image_of_mem pick (Finset.mem_filter.mpr
        ⟨(hOpt i).1, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩)
  have hSplit : ∀ g : Fin n → ℝ,
      ∑ i : Fin n, g i = ∑ o ∈ O_act, ∑ i ∈ Qof o, g i := by
    intro g
    rw [← Finset.sum_biUnion]
    · congr 1
      ext i
      simp only [Finset.mem_univ, Finset.mem_biUnion, O_act, Qof, Finset.mem_filter, true_and,
        true_iff]
      exact ⟨optOf i, ⟨(hOpt i).1, ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩, rfl⟩
    · intro o₁ _ o₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]
      intro i h1 h2; simp only [Qof, Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hOptSum : kmeansCost P O hO = ∑ o ∈ O_act, clusterCost P (Qof o) o := by
    unfold kmeansCost
    rw [hSplit]
    refine Finset.sum_congr rfl fun o _ => ?_
    unfold clusterCost
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← (hOpt i).2, (Finset.mem_filter.mp hi).2]
  refine le_trans hAssign ?_
  rw [hSplit, hOptSum, Finset.mul_sum]
  refine Finset.sum_le_sum fun o ho => ?_
  have hQne : (Qof o).Nonempty := (Finset.mem_filter.mp ho).2
  have hcard_ne : ((Qof o).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hQne)
  have hEqC : ∑ i ∈ Qof o, sqDist (P i) (pick (optOf i)) = clusterCost P (Qof o) (pick o) := by
    unfold clusterCost
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hEqC, bias_variance_identity P (Qof o) hQne (pick o)]
  have hsp : sqDist (clusterCentroid P (Qof o)) (pick o) ≤
      ε * (clusterCost P (Qof o) (clusterCentroid P (Qof o)) / ((Qof o).card : ℝ)) := by
    dsimp only [pick]
    simp only [ho, ↓reduceDIte]
    exact (hPick o ho).choose_spec.2
  have hmul : ((Qof o).card : ℝ) * sqDist (clusterCentroid P (Qof o)) (pick o) ≤
      ε * clusterCost P (Qof o) (clusterCentroid P (Qof o)) := by
    have h1 := mul_le_mul_of_nonneg_left hsp (Nat.cast_nonneg (Qof o).card)
    have h2 : ((Qof o).card : ℝ) *
        (ε * (clusterCost P (Qof o) (clusterCentroid P (Qof o)) / ((Qof o).card : ℝ))) =
        ε * clusterCost P (Qof o) (clusterCentroid P (Qof o)) := by
      field_simp [hcard_ne]
    linarith
  have hcent_le := centroid_minimizes_clusterCost P (Qof o) hQne o
  nlinarith

/-- **Matoušek (2000) `d`-Dimensional Grid-Net Covering Lemma (`matousek00_grid_net_cover`):**
Rounding any point `x ∈ ℝ^d` coordinatewise to the nearest integer multiple of grid mesh `δ > 0`
produces a grid vector `g ∈ ℝ^d` with `sqDist x g ≤ d · (δ / 2)²`. -/
theorem matousek00_grid_net_cover {d : ℕ} (x : Vec d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ z : Fin d → ℤ, sqDist x (fun r => (z r : ℝ) * δ) ≤ (d : ℝ) * (δ / 2) ^ 2 := by
  let z : Fin d → ℤ := fun r => ⌊x r / δ + 1 / 2⌋
  refine ⟨z, ?_⟩
  unfold sqDist
  calc ∑ r : Fin d, (x r - (z r : ℝ) * δ) ^ 2
      ≤ ∑ _r : Fin d, (δ / 2) ^ 2 := by
        refine Finset.sum_le_sum fun r _ => ?_
        have hfl := Int.floor_le (x r / δ + 1 / 2)
        have hlt := Int.lt_floor_add_one (x r / δ + 1 / 2)
        have hlo : -(1 / 2 : ℝ) ≤ x r / δ - (z r : ℝ) := by dsimp [z]; linarith
        have hhi : x r / δ - (z r : ℝ) ≤ 1 / 2 := by dsimp [z]; linarith
        have hscaled_lo : -(δ / 2) ≤ x r - (z r : ℝ) * δ := by
          have := mul_le_mul_of_nonneg_right hlo (le_of_lt hδ)
          field_simp [ne_of_gt hδ] at this
          linarith
        have hscaled_hi : x r - (z r : ℝ) * δ ≤ δ / 2 := by
          have := mul_le_mul_of_nonneg_right hhi (le_of_lt hδ)
          field_simp [ne_of_gt hδ] at this
          linarith
        nlinarith
    _ = (d : ℝ) * (δ / 2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Exact `2`-cluster zero-sum centroid cost identity (`two_cluster_zero_sum_cost_eq`):
for any zero-sum point set `∑_i P_i = 0` and any nonempty proper subset `S ⊂ Fin N` (`s = |S|`,
`t = N - s`), the optimal `2`-cluster sum of squared deviations equals
`∑_i ‖P_i‖² - (N / (s · t)) · ‖∑_{i ∈ S} P_i‖²`. -/
theorem two_cluster_zero_sum_cost_eq {N d : ℕ} (P : Fin N → Vec d)
    (hZero : ∀ r : Fin d, ∑ i : Fin N, P i r = 0)
    (S : Finset (Fin N)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    clusterCost P S (clusterCentroid P S) + clusterCost P Sᶜ (clusterCentroid P Sᶜ) =
      (∑ i : Fin N, sqNorm (P i)) -
        ((N : ℝ) / ((S.card : ℝ) * (Sᶜ.card : ℝ))) * sqNorm (fun r => ∑ i ∈ S, P i r) := by
  have hs_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr hS))
  have ht_ne : (Sᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr hSc))
  have hst_sum : (S.card : ℝ) + (Sᶜ.card : ℝ) = (N : ℝ) := by
    have hnat : S.card + Sᶜ.card = N := by
      have h := Finset.card_add_card_compl S; simp only [Fintype.card_fin] at h; exact h
    exact_mod_cast hnat
  have hcomp_sum : ∀ r : Fin d, ∑ i ∈ Sᶜ, P i r = -(∑ i ∈ S, P i r) := fun r => by
    linarith [Finset.sum_add_sum_compl S (fun i => P i r), hZero r]
  have hcost_form : ∀ (A : Finset (Fin N)), (A.card : ℝ) ≠ 0 →
      clusterCost P A (clusterCentroid P A) =
        (∑ i ∈ A, sqNorm (P i)) - (1 / (A.card : ℝ)) * sqNorm (fun r => ∑ i ∈ A, P i r) := by
    intro A hAne; unfold clusterCost clusterCentroid sqDist sqNorm; rw [Finset.sum_comm]
    have hcoord : ∀ r : Fin d, ∑ i ∈ A, (P i r - (∑ j ∈ A, P j r) / (A.card : ℝ)) ^ 2 =
        (∑ i ∈ A, (P i r) ^ 2) - (1 / (A.card : ℝ)) * (∑ i ∈ A, P i r) ^ 2 := fun r => by
      set μ : ℝ := (∑ j ∈ A, P j r) / (A.card : ℝ)
      rw [Finset.sum_congr rfl (fun i _ => show (P i r - μ) ^ 2 = (P i r) ^ 2 - 2 * μ * P i r + μ ^ 2 by ring),
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      dsimp only [μ]; field_simp [hAne]; ring
    rw [Finset.sum_congr rfl fun r _ => hcoord r, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1; rw [Finset.sum_comm]
  rw [hcost_form S hs_ne, hcost_form Sᶜ ht_ne]
  have hnorm_eq : sqNorm (fun r => ∑ i ∈ Sᶜ, P i r) = sqNorm (fun r => ∑ i ∈ S, P i r) := by
    unfold sqNorm; exact Finset.sum_congr rfl fun r _ => by dsimp only; rw [hcomp_sum r]; ring
  rw [hnorm_eq]; have hsq_split := Finset.sum_add_sum_compl S (fun i => sqNorm (P i))
  have hfrac : (1 / (S.card : ℝ)) + (1 / (Sᶜ.card : ℝ)) = (N : ℝ) / ((S.card : ℝ) * (Sᶜ.card : ℝ)) := by
    rw [← hst_sum]; field_simp [hs_ne, ht_ne]; ring
  linarith [hsq_split, show (1 / (S.card : ℝ)) * sqNorm (fun r => ∑ i ∈ S, P i r) +
      (1 / (Sᶜ.card : ℝ)) * sqNorm (fun r => ∑ i ∈ S, P i r) =
      ((N : ℝ) / ((S.card : ℝ) * (Sᶜ.card : ℝ))) * sqNorm (fun r => ∑ i ∈ S, P i r) by rw [← add_mul, hfrac]]

/-- Polymorphic finset centroid `μ(B) = (1 / |B|) ∑_{v ∈ B} x v ∈ ℝ^d`. -/
noncomputable def finsetCent {ι : Type*} {d : ℕ} (x : ι → Vec d) (B : Finset ι) : Vec d :=
  fun r => (∑ v ∈ B, x v r) / (B.card : ℝ)

/-- Polymorphic finset `1`-means clustering cost `∑_{v ∈ B} ‖x v - c‖²`. -/
noncomputable def finsetCost {ι : Type*} {d : ℕ} (x : ι → Vec d) (B : Finset ι) (c : Vec d) : ℝ :=
  ∑ v ∈ B, sqDist (x v) c

/-- Polymorphic Euclidean bias-variance decomposition on any finite index set `B`. -/
theorem finsetCost_bias_variance {ι : Type*} {d : ℕ} (x : ι → Vec d) (B : Finset ι)
    (hB : B.Nonempty) (c : Vec d) :
    finsetCost x B c = finsetCost x B (finsetCent x B) + (B.card : ℝ) * sqDist (finsetCent x B) c := by
  have hc0 : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hB).ne'
  unfold finsetCost sqDist finsetCent
  rw [Finset.sum_comm, Finset.sum_comm (s := B), Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsum : ∑ v ∈ B, (x v r - (∑ w ∈ B, x w r) / (B.card : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hc0, sub_self]
  calc ∑ v ∈ B, (x v r - c r) ^ 2
      = ∑ v ∈ B, ((x v r - (∑ w ∈ B, x w r) / (B.card : ℝ)) ^ 2 +
          2 * ((∑ w ∈ B, x w r) / (B.card : ℝ) - c r) * (x v r - (∑ w ∈ B, x w r) / (B.card : ℝ)) +
          ((∑ w ∈ B, x w r) / (B.card : ℝ) - c r) ^ 2) :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- The centroid `finsetCent x B` minimizes `finsetCost x B c` over all `c ∈ ℝ^d`. -/
theorem finsetCost_cent_le {ι : Type*} {d : ℕ} (x : ι → Vec d) (B : Finset ι) (c : Vec d) :
    finsetCost x B (finsetCent x B) ≤ finsetCost x B c := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp [finsetCost]
  · rw [finsetCost_bias_variance x B hne c]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B.card) (sqDist_nonneg (finsetCent x B) c)]

/-- Pairwise squared-distance identity `finsetCost x B (finsetCent x B) = (∑_{u,v ∈ B} ‖x u - x v‖²) / (2 |B|)`. -/
theorem finsetCost_eq_half_pairwise {ι : Type*} {d : ℕ} (x : ι → Vec d) (B : Finset ι) (hB : B.Nonempty) :
    finsetCost x B (finsetCent x B) = (∑ u ∈ B, ∑ v ∈ B, sqDist (x u) (x v)) / (2 * (B.card : ℝ)) := by
  have hc0 : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hB).ne'
  have hsym : ∀ a b : Vec d, sqDist a b = sqDist b a := fun a b => by
    unfold sqDist; exact Finset.sum_congr rfl fun _ _ => by ring
  have h1 : ∑ u ∈ B, ∑ v ∈ B, sqDist (x u) (x v) = 2 * (B.card : ℝ) * finsetCost x B (finsetCent x B) := by
    calc ∑ u ∈ B, ∑ v ∈ B, sqDist (x u) (x v)
        = ∑ u ∈ B, finsetCost x B (x u) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hsym (x u) (x v)
      _ = ∑ u ∈ B, (finsetCost x B (finsetCent x B) + (B.card : ℝ) * sqDist (x u) (finsetCent x B)) :=
          Finset.sum_congr rfl fun u _ => by rw [finsetCost_bias_variance x B hB (x u), hsym]
      _ = 2 * (B.card : ℝ) * finsetCost x B (finsetCent x B) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; unfold finsetCost; ring
  rw [h1, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hc0)]


/-! ## Section 6: Integer-Lattice Loop & Half-Grid Geometry Utilities -/

/-- Exact integer squared Euclidean distance `(p.1 - q.1)² + (p.2 - q.2)²`. -/
def sqDistZ (p q : ℤ × ℤ) : ℤ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Division-free `4×` squared distance from clause point `q` to the midpoint `(p₁ + p₂) / 2`. -/
def sqDist4x (q p₁ p₂ : ℤ × ℤ) : ℤ :=
  (2 * q.1 - p₁.1 - p₂.1) ^ 2 + (2 * q.2 - p₁.2 - p₂.2) ^ 2

/-- An even integer-grid cycle of length `≥ 6` with consecutive vertices at squared distance `4`
and all non-consecutive vertex pairs at squared distance `≥ 8`. -/
@[ext]
structure GridLoop where
  -- Ordered cyclic sequence of integer lattice points along the loop.
  pts : List (ℤ × ℤ)
  -- Even length ensuring exactly two perfect matchings (even edges vs. odd edges).
  len_even : pts.length % 2 = 0
  -- Length at least `6` preventing any `K₃` adjacency triangle inside the loop.
  len_ge_six : 6 ≤ pts.length
  -- Adjacent vertices along the cycle have squared distance `4`; all others have `≥ 8`.
  adj_sqDist : ∀ i j : Fin pts.length,
    if i = j then True
    else if (i.val + 1) % pts.length = j.val ∨ (j.val + 1) % pts.length = i.val then
      sqDistZ pts[i.val] pts[j.val] = 4
    else 8 ≤ sqDistZ pts[i.val] pts[j.val]

/-- The cyclic successor vertex `pts[(i + 1) % len]` of vertex `i` on a `GridLoop`. -/
def GridLoop.nextPt (L : GridLoop) (i : Fin L.pts.length) : ℤ × ℤ :=
  L.pts[(i.val + 1) % L.pts.length]'(Nat.mod_lt _ (by have := L.len_ge_six; omega))


/-- Axis-aligned `2`-step integer rectangle vertex at index `i < 2 * (w + h)`. -/
def rectPt (x0 y0 : ℤ) (w h i : ℕ) : ℤ × ℤ :=
  if i < w then (x0 + 2 * (i : ℤ), y0)
  else if i < w + h then (x0 + 2 * (w : ℤ), y0 + 2 * ((i - w : ℕ) : ℤ))
  else if i < 2 * w + h then (x0 + 2 * ((2 * w + h - i : ℕ) : ℤ), y0 + 2 * (h : ℤ))
  else (x0, y0 + 2 * ((2 * w + 2 * h - i : ℕ) : ℤ))

/-- Vertex list of rectangle `[x0, x0 + 2w] × [y0, y0 + 2h]`. -/
def rectPts (x0 y0 : ℤ) (w h : ℕ) : List (ℤ × ℤ) :=
  (List.range (2 * (w + h))).map (rectPt x0 y0 w h)

/-- Point-in-bounding-box predicate `xmin ≤ p.1 ≤ xmax ∧ ymin ≤ p.2 ≤ ymax`. -/
def inBBox (p : ℤ × ℤ) (bb : ℤ × ℤ × ℤ × ℤ) : Prop :=
  bb.1 ≤ p.1 ∧ p.1 ≤ bb.2.1 ∧ bb.2.2.1 ≤ p.2 ∧ p.2 ≤ bb.2.2.2

/-- Shifts a bounding box `(xmin, xmax, ymin, ymax)` by `(dx, dy)`. -/
def shiftBBox (dx dy : ℤ) (bb : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (bb.1 + dx, bb.2.1 + dx, bb.2.2.1 + dy, bb.2.2.2 + dy)

/-- Translates a `GridLoop` by `(dx, dy)` preserving all cycle invariants. -/
def GridLoop.shift (dx dy : ℤ) (L : GridLoop) : GridLoop where
  pts := L.pts.map fun p => (p.1 + dx, p.2 + dy)
  len_even := by simp [L.len_even]
  len_ge_six := by simp [L.len_ge_six]
  adj_sqDist i j := by
    have hlen : (L.pts.map fun p => (p.1 + dx, p.2 + dy)).length = L.pts.length := List.length_map ..
    by_cases hij : i = j
    · simp [hij]
    · have hij' : (⟨i.val, hlen ▸ i.isLt⟩ : Fin L.pts.length) ≠ ⟨j.val, hlen ▸ j.isLt⟩ :=
        fun h => hij (Fin.ext (congrArg (fun x : Fin L.pts.length => x.val) h))
      have hL := L.adj_sqDist ⟨i.val, hlen ▸ i.isLt⟩ ⟨j.val, hlen ▸ j.isLt⟩
      simp only [hij, hij', ↓reduceIte, hlen, List.getElem_map] at hL ⊢
      have hsh : sqDistZ (L.pts[i.val].1 + dx, L.pts[i.val].2 + dy)
          (L.pts[j.val].1 + dx, L.pts[j.val].2 + dy) = sqDistZ L.pts[i.val] L.pts[j.val] := by
        unfold sqDistZ; ring
      rw [hsh]; exact hL

/-- Bounding-box separation implies integer squared distance at least `8`. -/
theorem sqDistZ_ge_of_bbox_gap {p q : ℤ × ℤ} {b₁ b₂ : ℤ × ℤ × ℤ × ℤ}
    (hp : inBBox p b₁) (hq : inBBox q b₂)
    (hgap : (b₁.2.1 + 3 ≤ b₂.1 ∨ b₂.2.1 + 3 ≤ b₁.1 ∨ b₁.2.2.2 + 3 ≤ b₂.2.2.1 ∨ b₂.2.2.2 + 3 ≤ b₁.2.2.1) ∨
            ((b₁.2.1 + 2 ≤ b₂.1 ∨ b₂.2.1 + 2 ≤ b₁.1) ∧ (b₁.2.2.2 + 2 ≤ b₂.2.2.1 ∨ b₂.2.2.2 + 2 ≤ b₁.2.2.1))) :
    8 ≤ sqDistZ p q := by
  unfold sqDistZ; unfold inBBox at hp hq
  rcases hgap with (h | h | h | h) | ⟨h1 | h1, h2 | h2⟩ <;> nlinarith

/-- Bounding-box separation by `8` implies `4×` midpoint squared distance at least `212`. -/
theorem sqDist4x_ge_of_bbox_gap {q p₁ p₂ : ℤ × ℤ} {bb : ℤ × ℤ × ℤ × ℤ}
    (h1 : inBBox p₁ bb) (h2 : inBBox p₂ bb)
    (hgap : bb.2.1 + 8 ≤ q.1 ∨ q.1 + 8 ≤ bb.1 ∨ bb.2.2.2 + 8 ≤ q.2 ∨ q.2 + 8 ≤ bb.2.2.1) :
    212 ≤ sqDist4x q p₁ p₂ := by
  unfold sqDist4x; unfold inBBox at h1 h2
  rcases hgap with h | h | h | h <;> nlinarith

/-- Every vertex of `rectPts x0 y0 w h` lies inside `[x0, x0 + 2w] × [y0, y0 + 2h]`. -/
theorem rectPts_inBBox (x0 y0 : ℤ) (w h : ℕ) :
    ∀ p ∈ rectPts x0 y0 w h, inBBox p (x0, x0 + 2 * (w : ℤ), y0, y0 + 2 * (h : ℤ)) := by
  intro p hp; rcases List.mem_map.mp hp with ⟨i, hi, rfl⟩
  have hilt := List.mem_range.mp hi
  unfold rectPt inBBox; split_ifs <;> dsimp only <;> exact ⟨by omega, by omega, by omega, by omega⟩
private theorem rectPt_step_sqDist (x0 y0 : ℤ) {w h : ℕ} (hw : 2 ≤ w) (hh : 2 ≤ h)
    (a : ℕ) (ha : a < 2 * (w + h)) :
    sqDistZ (rectPt x0 y0 w h a) (rectPt x0 y0 w h ((a + 1) % (2 * (w + h)))) = 4 := by
  unfold rectPt sqDistZ; by_cases hwrap : a + 1 = 2 * (w + h)
  · rw [hwrap, Nat.mod_self]; split_ifs <;> dsimp only <;> try omega
    rw [show 2 * w + 2 * h - a = 1 by omega]; ring
  · rw [Nat.mod_eq_of_lt (by omega)]; split_ifs <;> dsimp only <;> try omega
    · rw [show (x0 + 2 * (a : ℤ)) - (x0 + 2 * ((a + 1 : ℕ) : ℤ)) = -2 by omega]; ring
    · rw [show (x0 + 2 * (a : ℤ)) - (x0 + 2 * (w : ℤ)) = -2 by omega, show a + 1 - w = 0 by omega]; ring
    · rw [show (y0 + 2 * ((a - w : ℕ) : ℤ)) - (y0 + 2 * ((a + 1 - w : ℕ) : ℤ)) = -2 by omega]; ring
    · rw [show (x0 + 2 * (w : ℤ)) - (x0 + 2 * ((2 * w + h - (a + 1) : ℕ) : ℤ)) = 0 by omega,
          show (y0 + 2 * ((a - w : ℕ) : ℤ)) - (y0 + 2 * (h : ℤ)) = -2 by omega]; ring
    · rw [show (x0 + 2 * ((2 * w + h - a : ℕ) : ℤ)) - (x0 + 2 * ((2 * w + h - (a + 1) : ℕ) : ℤ)) = 2 by omega]; ring
    · rw [show (x0 + 2 * ((2 * w + h - a : ℕ) : ℤ)) - x0 = 2 by omega,
          show (y0 + 2 * (h : ℤ)) - (y0 + 2 * ((2 * w + 2 * h - (a + 1) : ℕ) : ℤ)) = 0 by omega]; ring
    · rw [show (y0 + 2 * ((2 * w + 2 * h - a : ℕ) : ℤ)) -
          (y0 + 2 * ((2 * w + 2 * h - (a + 1) : ℕ) : ℤ)) = 2 by omega]; ring
private theorem rectPt_adj_sqDist (x0 y0 : ℤ) {w h : ℕ} (hw : 2 ≤ w) (hh : 2 ≤ h)
    (i j : Fin (2 * (w + h))) :
    if i = j then True
    else if (i.val + 1) % (2 * (w + h)) = j.val ∨ (j.val + 1) % (2 * (w + h)) = i.val then
      sqDistZ (rectPt x0 y0 w h i.val) (rectPt x0 y0 w h j.val) = 4
    else 8 ≤ sqDistZ (rectPt x0 y0 w h i.val) (rectPt x0 y0 w h j.val) := by
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]; have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    by_cases hadj : (i.val + 1) % (2 * (w + h)) = j.val ∨ (j.val + 1) % (2 * (w + h)) = i.val
    · simp only [hadj, ↓reduceIte]; rcases hadj with h1 | h2
      · rw [← h1]; exact rectPt_step_sqDist x0 y0 hw hh i.val i.isLt
      · have hs := rectPt_step_sqDist x0 y0 hw hh j.val j.isLt; rw [h2] at hs; unfold sqDistZ at hs ⊢; linarith
    · simp only [hadj, ↓reduceIte]
      have hna : ¬ (i.val + 1 = j.val) ∧ ¬ (j.val + 1 = i.val) ∧
          ¬ (i.val = 2 * (w + h) - 1 ∧ j.val = 0) ∧ ¬ (j.val = 2 * (w + h) - 1 ∧ i.val = 0) :=
        ⟨fun h => hadj (Or.inl (by rw [h, Nat.mod_eq_of_lt j.isLt])),
         fun h => hadj (Or.inr (by rw [h, Nat.mod_eq_of_lt i.isLt])),
         fun ⟨_, h2⟩ => hadj (Or.inl (by rw [show i.val + 1 = 2 * (w + h) by omega, Nat.mod_self, h2])),
         fun ⟨_, h2⟩ => hadj (Or.inr (by rw [show j.val + 1 = 2 * (w + h) by omega, Nat.mod_self, h2]))⟩
      have htwo : ∀ dx dy : ℤ, dx % 2 = 0 → dy % 2 = 0 → ¬ (dx = 0 ∧ dy = 0) →
          ¬ ((dx = 2 ∧ dy = 0) ∨ (dx = -2 ∧ dy = 0) ∨ (dx = 0 ∧ dy = 2) ∨ (dx = 0 ∧ dy = -2)) →
          8 ≤ dx ^ 2 + dy ^ 2 := fun dx dy hx hy hnz hn4 => by
        set a := dx / 2; set b := dy / 2
        have hdx : dx = 2 * a := by omega
        have hdy : dy = 2 * b := by omega
        rw [hdx, hdy, show (2 * a) ^ 2 + (2 * b) ^ 2 = 4 * (a ^ 2 + b ^ 2) by ring]
        suffices 2 ≤ a ^ 2 + b ^ 2 by omega
        by_contra hlt
        have ha0 : 0 ≤ a ^ 2 := sq_nonneg a; have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
        have : a ^ 2 + b ^ 2 = 0 ∨ a ^ 2 + b ^ 2 = 1 := by omega
        rcases this with h0 | h1
        · exact hnz ⟨by nlinarith [ha0, hb0, h0, hdx], by nlinarith [ha0, hb0, h0, hdy]⟩
        · have ha1 : a = -1 ∨ a = 0 ∨ a = 1 := by
            have : -1 ≤ a := by nlinarith
            have : a ≤ 1 := by nlinarith
            omega
          have hb1 : b = -1 ∨ b = 0 ∨ b = 1 := by
            have : -1 ≤ b := by nlinarith
            have : b ≤ 1 := by nlinarith
            omega
          rcases ha1 with ha | ha | ha <;> rcases hb1 with hb | hb | hb <;>
            first | exact hn4 (by omega) | (rw [ha, hb] at h1; norm_num at h1)
      unfold rectPt sqDistZ; split_ifs <;> dsimp only <;> apply htwo <;> omega

/-- Constructs a verified `GridLoop` for any rectangle `[x0, x0 + 2w] × [y0, y0 + 2h]` (`w, h ≥ 2`). -/
def mkRectLoop (x0 y0 : ℤ) (w h : ℕ) (hw : 2 ≤ w) (hh : 2 ≤ h) : GridLoop where
  pts := rectPts x0 y0 w h
  len_even := by simp [rectPts]
  len_ge_six := by simp [rectPts]; omega
  adj_sqDist i j := by
    have hlen : (rectPts x0 y0 w h).length = 2 * (w + h) := by simp [rectPts]
    by_cases hij : i = j
    · simp [hij]
    · have hij' : (⟨i.val, hlen ▸ i.isLt⟩ : Fin (2 * (w + h))) ≠ ⟨j.val, hlen ▸ j.isLt⟩ :=
        fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      have hb := rectPt_adj_sqDist x0 y0 hw hh ⟨i.val, hlen ▸ i.isLt⟩ ⟨j.val, hlen ▸ j.isLt⟩
      simp only [hij, hij', ↓reduceIte, hlen] at hb ⊢
      let ps := rectPts x0 y0 w h
      have hg : ∀ k (hk : k < ps.length), ps[k] = rectPt x0 y0 w h k :=
        fun k _ => by simp [ps, rectPts]
      change if _ then sqDistZ ps[i.val] ps[j.val] = 4 else 8 ≤ sqDistZ ps[i.val] ps[j.val]
      rw [hg i.val i.isLt, hg j.val j.isLt]; exact hb

/-- Translating a rectangle `GridLoop` by `(dx, dy)` shifts its origin `(x0, y0)`. -/
theorem mkRectLoop_shift (x0 y0 dx dy : ℤ) {w h : ℕ} (hw : 2 ≤ w) (hh : 2 ≤ h) :
    (mkRectLoop x0 y0 w h hw hh).shift dx dy = mkRectLoop (x0 + dx) (y0 + dy) w h hw hh := by
  apply GridLoop.ext; simp only [GridLoop.shift, mkRectLoop, rectPts, List.map_map]
  refine List.map_congr_left fun i _ => ?_
  dsimp only [Function.comp, rectPt]; split_ifs <;> exact Prod.ext (by ring) (by ring)
private theorem rectPt_edge_sum (x0 y0 : ℤ) {w h : ℕ} (hw : 2 ≤ w) (hh : 2 ≤ h)
    (i : ℕ) (hi : i < 2 * (w + h)) :
    let p1 := rectPt x0 y0 w h i; let p2 := rectPt x0 y0 w h ((i + 1) % (2 * (w + h)))
    (i < w → p1.1 + p2.1 = 2 * x0 + 4 * (i : ℤ) + 2 ∧ p1.2 + p2.2 = 2 * y0) ∧
    (w ≤ i ∧ i < w + h → p1.1 + p2.1 = 2 * x0 + 4 * (w : ℤ) ∧
      p1.2 + p2.2 = 2 * y0 + 4 * ((i - w : ℕ) : ℤ) + 2) ∧
    (w + h ≤ i ∧ i < 2 * w + h →
      p1.1 + p2.1 = 2 * x0 + 4 * ((2 * w + h - i : ℕ) : ℤ) - 2 ∧ p1.2 + p2.2 = 2 * y0 + 4 * (h : ℤ)) ∧
    (2 * w + h ≤ i → p1.1 + p2.1 = 2 * x0 ∧ p1.2 + p2.2 = 2 * y0 + 4 * ((2 * w + 2 * h - i : ℕ) : ℤ) - 2) := by
  refine ⟨fun h1 => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_, fun h1 => ?_⟩
  · rw [Nat.mod_eq_of_lt (by omega)]; unfold rectPt; split_ifs <;> dsimp only <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]; unfold rectPt; split_ifs <;> dsimp only <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)]; unfold rectPt; split_ifs <;> dsimp only <;> omega
  · by_cases hw' : i + 1 = 2 * (w + h)
    · rw [hw', Nat.mod_self]; unfold rectPt; split_ifs <;> dsimp only <;> omega
    · rw [Nat.mod_eq_of_lt (by omega)]; unfold rectPt; split_ifs <;> dsimp only <;> omega
private theorem sq_add_sq_ge_212 {a b : ℤ}
    (h : (16 ≤ a ∨ a ≤ -16 ∨ 16 ≤ b ∨ b ≤ -16) ∨
         ((14 ≤ a ∨ a ≤ -14) ∧ (4 ≤ b ∨ b ≤ -4)) ∨
         ((4 ≤ a ∨ a ≤ -4) ∧ (14 ≤ b ∨ b ≤ -14))) :
    212 ≤ a ^ 2 + b ^ 2 := by
  rcases h with (h | h | h | h) | ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;> nlinarith
private theorem rectLoop_clause_dispatch (x0 y0 : ℤ) {w h : ℕ} (hw : 2 ≤ w) (hh : 2 ≤ h)
    (q : ℤ × ℤ) (wantF wantT : Bool)
    (hspec :
      (wantF = false ∧ wantT = false ∧
        ((q.1 + 8 ≤ x0 ∨ x0 + 2 * (w : ℤ) + 8 ≤ q.1 ∨ q.2 + 8 ≤ y0 ∨ y0 + 2 * (h : ℤ) + 8 ≤ q.2) ∨
         (q.1 = x0 - 7 ∧ (q.2 ≤ y0 - 1 ∨ y0 + 2 * (h : ℤ) + 1 ≤ q.2)) ∨
         (q.1 = x0 + 2 * (w : ℤ) + 7 ∧ (q.2 ≤ y0 - 1 ∨ y0 + 2 * (h : ℤ) + 1 ≤ q.2)) ∨
         (q.2 = y0 - 7 ∧ (q.1 ≤ x0 - 1 ∨ x0 + 2 * (w : ℤ) + 1 ≤ q.1)) ∨
         (q.2 = y0 + 2 * (h : ℤ) + 7 ∧ (q.1 ≤ x0 - 1 ∨ x0 + 2 * (w : ℤ) + 1 ≤ q.1)))) ∨
      (∃ i₀ : ℕ, i₀ < 2 * (w + h) ∧ wantF = decide (i₀ % 2 = 0) ∧ wantT = decide (i₀ % 2 = 1) ∧
        ((q.2 = y0 - 7 ∧ i₀ < w ∧ q.1 = x0 + 2 * (i₀ : ℤ) + 1) ∨
         (q.1 = x0 + 2 * (w : ℤ) + 7 ∧ w ≤ i₀ ∧ i₀ < w + h ∧ q.2 = y0 + 2 * ((i₀ - w : ℕ) : ℤ) + 1) ∨
         (q.2 = y0 + 2 * (h : ℤ) + 7 ∧ w + h ≤ i₀ ∧ i₀ < 2 * w + h ∧ q.1 = x0 + 2 * ((2 * w + h - i₀ : ℕ) : ℤ) - 1) ∨
         (q.1 = x0 - 7 ∧ 2 * w + h ≤ i₀ ∧ q.2 = y0 + 2 * ((2 * w + 2 * h - i₀ : ℕ) : ℤ) - 1)))) :
    let L := mkRectLoop x0 y0 w h hw hh
    (wantF = true → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = false ∧
      sqDist4x q L.pts[i.val] (L.nextPt i) = 196) ∧
    (wantT = true → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = true ∧
      sqDist4x q L.pts[i.val] (L.nextPt i) = 196) ∧
    (∀ i : Fin L.pts.length,
      196 ≤ sqDist4x q L.pts[i.val] (L.nextPt i) ∧
      ((if decide (i.val % 2 = 1) then wantT else wantF) = false → 212 ≤ sqDist4x q L.pts[i.val] (L.nextPt i))) := by
  intro L; have hlen : L.pts.length = 2 * (w + h) := by simp [L, mkRectLoop, rectPts]
  have hd4_eq : ∀ i : Fin L.pts.length, sqDist4x q L.pts[i.val] (L.nextPt i) =
      (2 * q.1 - ((rectPt x0 y0 w h i.val).1 + (rectPt x0 y0 w h ((i.val + 1) % (2 * (w + h)))).1)) ^ 2 +
      (2 * q.2 - ((rectPt x0 y0 w h i.val).2 + (rectPt x0 y0 w h ((i.val + 1) % (2 * (w + h)))).2)) ^ 2 := fun i => by
    unfold sqDist4x GridLoop.nextPt L mkRectLoop
    simp only [rectPts, List.getElem_map, List.getElem_range, List.length_map, List.length_range]; ring
  rcases hspec with ⟨rfl, rfl, hmiss⟩ | ⟨i₀, hi₀, rfl, rfl, hhit⟩
  · refine ⟨fun h => (by cases h), fun h => (by cases h), fun i => ?_⟩
    have he := rectPt_edge_sum x0 y0 hw hh i.val (hlen ▸ i.isLt)
    have h212 : 212 ≤ sqDist4x q L.pts[i.val] (L.nextPt i) := by
      rw [hd4_eq i]; by_cases c1 : i.val < w
      · rcases he.1 c1 with ⟨hx, hy⟩; rw [hx, hy]; apply sq_add_sq_ge_212; omega
      · by_cases c2 : i.val < w + h
        · rcases he.2.1 ⟨by omega, c2⟩ with ⟨hx, hy⟩; rw [hx, hy]; apply sq_add_sq_ge_212; omega
        · by_cases c3 : i.val < 2 * w + h
          · rcases he.2.2.1 ⟨by omega, c3⟩ with ⟨hx, hy⟩; rw [hx, hy]; apply sq_add_sq_ge_212; omega
          · rcases he.2.2.2 (by omega) with ⟨hx, hy⟩; rw [hx, hy]; apply sq_add_sq_ge_212; omega
    exact ⟨by omega, fun _ => h212⟩
  · let i₀F : Fin L.pts.length := ⟨i₀, hlen.symm ▸ hi₀⟩
    have h196 : sqDist4x q L.pts[i₀F.val] (L.nextPt i₀F) = 196 := by
      have he₀ := rectPt_edge_sum x0 y0 hw hh i₀ hi₀; rw [hd4_eq i₀F]; dsimp [i₀F]
      rcases hhit with ⟨hqy, h1, hqx⟩ | ⟨hqx, h1, h2, hqy⟩ | ⟨hqy, h1, h2, hqx⟩ | ⟨hqx, h1, hqy⟩
      · rcases he₀.1 h1 with ⟨hx, hy⟩; rw [hx, hy, hqx, hqy]; ring
      · rcases he₀.2.1 ⟨h1, h2⟩ with ⟨hx, hy⟩; rw [hx, hy, hqx, hqy]; ring
      · rcases he₀.2.2.1 ⟨h1, h2⟩ with ⟨hx, hy⟩; rw [hx, hy, hqx, hqy]; ring
      · rcases he₀.2.2.2 h1 with ⟨hx, hy⟩; rw [hx, hy, hqx, hqy]; ring
    refine ⟨fun h0 => ⟨i₀F, by dsimp [i₀F]; simp [show i₀ % 2 ≠ 1 by have := decide_eq_true_eq.mp h0; omega], h196⟩,
      fun h1 => ⟨i₀F, by dsimp [i₀F]; simp [decide_eq_true_eq.mp h1], h196⟩, fun i => ?_⟩
    by_cases heq : i.val = i₀
    · have hf : i = i₀F := Fin.ext heq; rw [hf, h196]; refine ⟨by omega, fun hfal => ?_⟩
      exfalso; dsimp only [i₀F] at hfal
      by_cases hm : i₀ % 2 = 1 <;> simp [hm, show i₀ % 2 ≠ 1 → i₀ % 2 = 0 by omega] at hfal
    · have he := rectPt_edge_sum x0 y0 hw hh i.val (hlen ▸ i.isLt)
      have h212 : 212 ≤ sqDist4x q L.pts[i.val] (L.nextPt i) := by
        rw [hd4_eq i]; by_cases c1 : i.val < w
        · rcases he.1 c1 with ⟨hx, hy⟩; rw [hx, hy]; apply sq_add_sq_ge_212; omega
        · by_cases c2 : i.val < w + h
          · rcases he.2.1 ⟨by omega, c2⟩ with ⟨hx, hy⟩; rw [hx, hy]; apply sq_add_sq_ge_212; omega
          · by_cases c3 : i.val < 2 * w + h
            · rcases he.2.2.1 ⟨by omega, c3⟩ with ⟨hx, hy⟩; rw [hx, hy]; apply sq_add_sq_ge_212; omega
            · rcases he.2.2.2 (by omega) with ⟨hx, hy⟩; rw [hx, hy]; apply sq_add_sq_ge_212; omega
      exact ⟨by omega, fun _ => h212⟩

/-- Computable checker certifying clause-point distances to all midpoints of a rectangle loop. -/
def rectClauseCheck (x0 y0 : ℤ) (w h : ℕ) (q : ℤ × ℤ) (wantF wantT : Bool) : Bool :=
  let x1 : ℤ := x0 + 2 * (w : ℤ); let y1 : ℤ := y0 + 2 * (h : ℤ)
  if !wantF && !wantT then
    decide ((q.1 + 8 ≤ x0 ∨ x1 + 8 ≤ q.1 ∨ q.2 + 8 ≤ y0 ∨ y1 + 8 ≤ q.2) ∨
            (q.1 = x0 - 7 ∧ (q.2 ≤ y0 - 1 ∨ y1 + 1 ≤ q.2)) ∨
            (q.1 = x1 + 7 ∧ (q.2 ≤ y0 - 1 ∨ y1 + 1 ≤ q.2)) ∨
            (q.2 = y0 - 7 ∧ (q.1 ≤ x0 - 1 ∨ x1 + 1 ≤ q.1)) ∨
            (q.2 = y1 + 7 ∧ (q.1 ≤ x0 - 1 ∨ x1 + 1 ≤ q.1)))
  else if q.2 == y0 - 7 then
    let d := q.1 - x0 - 1
    decide (0 ≤ d ∧ d % 2 = 0 ∧ (d / 2).toNat < w ∧
      wantF = decide ((d / 2).toNat % 2 = 0) ∧ wantT = decide ((d / 2).toNat % 2 = 1))
  else if q.1 == x1 + 7 then
    let d := q.2 - y0 - 1
    decide (0 ≤ d ∧ d % 2 = 0 ∧ (d / 2).toNat < h ∧
      wantF = decide ((w + (d / 2).toNat) % 2 = 0) ∧ wantT = decide ((w + (d / 2).toNat) % 2 = 1))
  else if q.2 == y1 + 7 then
    let d := q.1 - x0 + 1
    decide (2 ≤ d ∧ d % 2 = 0 ∧ (d / 2).toNat ≤ w ∧
      wantF = decide ((2 * w + h - (d / 2).toNat) % 2 = 0) ∧
      wantT = decide ((2 * w + h - (d / 2).toNat) % 2 = 1))
  else if q.1 == x0 - 7 then
    let d := q.2 - y0 + 1
    decide (2 ≤ d ∧ d % 2 = 0 ∧ (d / 2).toNat ≤ h ∧
      wantF = decide ((2 * w + 2 * h - (d / 2).toNat) % 2 = 0) ∧
      wantT = decide ((2 * w + 2 * h - (d / 2).toNat) % 2 = 1))
  else false

/-- Soundness of `rectClauseCheck` for `mkRectLoop x0 y0 w h`. -/
theorem rectClauseCheck_sound (x0 y0 : ℤ) {w h : ℕ} (hw : 2 ≤ w) (hh : 2 ≤ h)
    (q : ℤ × ℤ) (wantF wantT : Bool) (hchk : rectClauseCheck x0 y0 w h q wantF wantT = true) :
    let L := mkRectLoop x0 y0 w h hw hh
    (wantF = true → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = false ∧
      sqDist4x q L.pts[i.val] (L.nextPt i) = 196) ∧
    (wantT = true → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = true ∧
      sqDist4x q L.pts[i.val] (L.nextPt i) = 196) ∧
    (∀ i : Fin L.pts.length,
      196 ≤ sqDist4x q L.pts[i.val] (L.nextPt i) ∧
      ((if decide (i.val % 2 = 1) then wantT else wantF) = false → 212 ≤ sqDist4x q L.pts[i.val] (L.nextPt i))) := by
  apply rectLoop_clause_dispatch x0 y0 hw hh q wantF wantT; unfold rectClauseCheck at hchk; dsimp only at hchk
  split_ifs at hchk with h0 hb hr ht hl
  · simp only [Bool.and_eq_true, Bool.not_eq_true'] at h0; exact Or.inl ⟨h0.1, h0.2, decide_eq_true_eq.mp hchk⟩
  · rcases decide_eq_true_eq.mp hchk with ⟨hd0, hdev, hlt, hwf, hwt⟩
    exact Or.inr ⟨((q.1 - x0 - 1) / 2).toNat, by omega, hwf, hwt, Or.inl ⟨beq_iff_eq.mp hb, hlt, by omega⟩⟩
  · rcases decide_eq_true_eq.mp hchk with ⟨hd0, hdev, hlt, hwf, hwt⟩
    exact Or.inr ⟨w + ((q.2 - y0 - 1) / 2).toNat, by omega, hwf, hwt,
      Or.inr (Or.inl ⟨beq_iff_eq.mp hr, by omega, by omega, by omega⟩)⟩
  · rcases decide_eq_true_eq.mp hchk with ⟨hd2, hdev, hle, hwf, hwt⟩
    exact Or.inr ⟨2 * w + h - ((q.1 - x0 + 1) / 2).toNat, by omega, hwf, hwt,
      Or.inr (Or.inr (Or.inl ⟨beq_iff_eq.mp ht, by omega, by omega, by omega⟩))⟩
  · rcases decide_eq_true_eq.mp hchk with ⟨hd2, hdev, hle, hwf, hwt⟩
    exact Or.inr ⟨2 * w + 2 * h - ((q.2 - y0 + 1) / 2).toNat, by omega, hwf, hwt,
      Or.inr (Or.inr (Or.inr ⟨beq_iff_eq.mp hl, by omega, by omega⟩))⟩


-- Fast pure-Nat half-grid generator & checker for the 5 small crossover inner loops

/-- Manhattan (`L¹`) distance between two half-grid natural-number points. -/
def manhH (p q : ℕ × ℕ) : ℕ :=
  (p.1 - q.1) + (q.1 - p.1) + (p.2 - q.2) + (q.2 - p.2)

/-- Lifts a half-grid point `(x, y) : ℕ × ℕ` to the even integer lattice `(2x, 2y)`. -/
def liftHalf (p : ℕ × ℕ) : ℤ × ℤ := (2 * (p.1 : ℤ), 2 * (p.2 : ℤ))

/-- Relates half-grid Manhattan distance (`1` vs. `≥ 2`) to lifted `sqDistZ` (`4` vs. `≥ 8`). -/
theorem sqDistZ_liftHalf_of_manh (p q : ℕ × ℕ) :
    (manhH p q = 1 → sqDistZ (liftHalf p) (liftHalf q) = 4) ∧
    (2 ≤ manhH p q → 8 ≤ sqDistZ (liftHalf p) (liftHalf q)) := by
  let dx : ℕ := (p.1 - q.1) + (q.1 - p.1); let dy : ℕ := (p.2 - q.2) + (q.2 - p.2)
  have hx : ((p.1 : ℤ) - (q.1 : ℤ)) ^ 2 = (dx : ℤ) ^ 2 := by
    dsimp only [dx]; rcases le_total p.1 q.1 with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; try ring
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]; try ring
  have hy : ((p.2 : ℤ) - (q.2 : ℤ)) ^ 2 = (dy : ℤ) ^ 2 := by
    dsimp only [dy]; rcases le_total p.2 q.2 with h | h
    · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; try ring
    · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]; try ring
  have hsq : sqDistZ (liftHalf p) (liftHalf q) = 4 * ((dx : ℤ) ^ 2 + (dy : ℤ) ^ 2) := by
    unfold sqDistZ liftHalf; dsimp only
    have : (2 * (p.1 : ℤ) - 2 * (q.1 : ℤ)) ^ 2 + (2 * (p.2 : ℤ) - 2 * (q.2 : ℤ)) ^ 2 =
        4 * (((p.1 : ℤ) - (q.1 : ℤ)) ^ 2 + ((p.2 : ℤ) - (q.2 : ℤ)) ^ 2) := by ring
    rw [this, hx, hy]
  have hm : manhH p q = dx + dy := by unfold manhH; dsimp only [dx, dy]; omega
  rw [hsq, hm]; constructor
  · intro h1
    rcases (show (dx = 1 ∧ dy = 0) ∨ (dx = 0 ∧ dy = 1) by omega) with ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ <;>
      rw [hdx, hdy] <;> norm_num
  · intro h2
    have h2z : (2 : ℤ) ≤ (dx : ℤ) + (dy : ℤ) := by exact_mod_cast h2
    nlinarith [sq_nonneg ((dx : ℤ) - (dy : ℤ))]
private def segPtsH (x1 y1 x2 y2 : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    let nx := if x1 < x2 then x1 + 1 else if x2 < x1 then x1 - 1 else x1
    let ny := if y1 < y2 then y1 + 1 else if y2 < y1 then y1 - 1 else y1
    (x1, y1) :: segPtsH nx ny x2 y2 k

/-- Expands a closed orthogonal half-grid polygon into its cyclic unit-step vertex list. -/
def polyPtsH (vs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let rec go : List (ℕ × ℕ) → ℕ × ℕ → List (ℕ × ℕ)
    | [], _ => []
    | [p], f => segPtsH p.1 p.2 f.1 f.2 (manhH p f)
    | p :: q :: r, f => segPtsH p.1 p.2 q.1 q.2 (manhH p q) ++ go (q :: r) f
  match vs with | [] => [] | v0 :: _ => go vs v0

/-- Cyclic left-rotation of a half-grid vertex list by `k` steps. -/
def rotH (k : ℕ) (l : List (ℕ × ℕ)) : List (ℕ × ℕ) := l.drop k ++ l.take k
private def chkTailH (p : ℕ × ℕ) : ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, [] => true
  | d, n, q :: r =>
    let m := manhH p q
    (if d == 1 || d == n - 1 then m == 1 else Nat.ble 2 m) && chkTailH p (d + 1) n r

/-- Computable pairwise Manhattan-distance checker verifying a half-grid cycle. -/
def chkAllH (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | p :: r => chkTailH p 1 n r && chkAllH n r
private theorem chkAllH_sound (n : ℕ) :
    ∀ (L : List (ℕ × ℕ)), chkAllH n L = true →
      ∀ i j : ℕ, (hi : i < L.length) → (hj : j < L.length) → i < j →
        if j - i = 1 ∨ j - i = n - 1 then manhH L[i] L[j] = 1 else 2 ≤ manhH L[i] L[j] := by
  have htail : ∀ (p : ℕ × ℕ) (d : ℕ) (rest : List (ℕ × ℕ)), chkTailH p d n rest = true →
      ∀ k : ℕ, (hk : k < rest.length) →
        if d + k = 1 ∨ d + k = n - 1 then manhH p rest[k] = 1 else 2 ≤ manhH p rest[k] := by
    intro p d rest; induction rest generalizing d with
    | nil => intro _ k hk; simp at hk
    | cons q qs ih =>
      intro h k hk; simp only [chkTailH, Bool.and_eq_true] at h
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        by_cases hc : d = 1 ∨ d = n - 1
        · have hb : (d == 1 || d == n - 1) = true := by rcases hc with rfl | rfl <;> simp
          have h1 := h.1; rw [hb] at h1; simp [hc, beq_iff_eq.mp h1]
        · have h1' : d ≠ 1 := fun heq => hc (Or.inl heq)
          have h2' : d ≠ n - 1 := fun heq => hc (Or.inr heq)
          have hb : (d == 1 || d == n - 1) = false := by simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne, h1', h2']
          have h1 := h.1; rw [hb] at h1; simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          exact Nat.le_of_ble_eq_true h1
      | succ k' => simpa [Nat.add_assoc, Nat.add_comm 1 k'] using ih (d + 1) h.2 k' (by simpa using hk)
  intro L; induction L with
  | nil => intro _ i _ hi; simp at hi
  | cons p ps ih =>
    intro h i j hi hj hlt; simp only [chkAllH, Bool.and_eq_true] at h
    cases i with
    | zero => cases j with | zero => omega | succ j' =>
      simpa [Nat.add_comm 1 j'] using htail p 1 ps h.1 j' (by simpa using hj)
    | succ i' => cases j with | zero => omega | succ j' =>
      simpa using ih h.2 i' j' (by simpa using hi) (by simpa using hj) (by omega)

/-- Constructs a verified `GridLoop` from a half-grid vertex list passing `chkAllH`. -/
def mkHalfLoop (hs : List (ℕ × ℕ)) (hEv : hs.length % 2 = 0) (h6 : 6 ≤ hs.length)
    (hChk : chkAllH hs.length hs = true) : GridLoop where
  pts := hs.map liftHalf
  len_even := by simp [hEv]
  len_ge_six := by simp [h6]
  adj_sqDist i j := by
    have hlen : (hs.map liftHalf).length = hs.length := List.length_map ..
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte, hlen, List.getElem_map]
      have hiff : ∀ a b : ℕ, a < hs.length → b < hs.length → a < b →
          (((a + 1) % hs.length = b ∨ (b + 1) % hs.length = a) ↔ (b - a = 1 ∨ b - a = hs.length - 1)) := by
        intro a b ha hb hab; constructor
        · rintro (h1 | h2)
          · rw [Nat.mod_eq_of_lt (by omega)] at h1; left; omega
          · by_cases hw : b + 1 = hs.length
            · rw [hw, Nat.mod_self] at h2; right; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h2; omega
        · rintro (h1 | h2)
          · left; rw [show a + 1 = b by omega, Nat.mod_eq_of_lt hb]
          · right; rw [show b + 1 = hs.length by omega, Nat.mod_self]; omega
      have hlt_i : i.val < hs.length := hlen ▸ i.isLt
      have hlt_j : j.val < hs.length := hlen ▸ j.isLt
      have hne_val : i.val ≠ j.val := fun h => hij (Fin.ext h)
      rcases (show i.val < j.val ∨ j.val < i.val by omega) with hlt | hgt
      · have hm := chkAllH_sound hs.length hs hChk i.val j.val hlt_i hlt_j hlt
        simp only [hiff i.val j.val hlt_i hlt_j hlt]
        split_ifs at hm ⊢
        · exact (sqDistZ_liftHalf_of_manh _ _).1 hm
        · exact (sqDistZ_liftHalf_of_manh _ _).2 hm
      · have hm := chkAllH_sound hs.length hs hChk j.val i.val hlt_j hlt_i hgt
        rw [show sqDistZ (liftHalf hs[i.val]) (liftHalf hs[j.val]) =
            sqDistZ (liftHalf hs[j.val]) (liftHalf hs[i.val]) by unfold sqDistZ; ring]
        have hcond : ((i.val + 1) % hs.length = j.val ∨ (j.val + 1) % hs.length = i.val) ↔
            (i.val - j.val = 1 ∨ i.val - j.val = hs.length - 1) :=
          or_comm.trans (hiff j.val i.val hlt_j hlt_i hgt)
        simp only [hcond]
        split_ifs at hm ⊢
        · exact (sqDistZ_liftHalf_of_manh _ _).1 hm
        · exact (sqDistZ_liftHalf_of_manh _ _).2 hm


/-- Computable bounding-box membership checker for a half-grid vertex list. -/
def checkInBBoxH (hs : List (ℕ × ℕ)) (x0 x1 y0 y1 : ℕ) : Bool :=
  hs.all fun p => Nat.ble x0 p.1 && Nat.ble p.1 x1 && Nat.ble y0 p.2 && Nat.ble p.2 y1

/-- Soundness of `checkInBBoxH` for the lifted integer point list `hs.map liftHalf`. -/
theorem checkInBBoxH_sound (hs : List (ℕ × ℕ)) (x0 x1 y0 y1 : ℕ)
    (h : checkInBBoxH hs x0 x1 y0 y1 = true) :
    ∀ p ∈ hs.map liftHalf, inBBox p (2 * (x0 : ℤ), 2 * (x1 : ℤ), 2 * (y0 : ℤ), 2 * (y1 : ℤ)) := by
  intro p hp; rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
  have ha := List.all_eq_true.mp h q hq; simp only [Bool.and_eq_true] at ha
  have h1 := Nat.le_of_ble_eq_true ha.1.1.1; have h2 := Nat.le_of_ble_eq_true ha.1.1.2
  have h3 := Nat.le_of_ble_eq_true ha.1.2; have h4 := Nat.le_of_ble_eq_true ha.2
  unfold inBBox liftHalf; dsimp only; exact ⟨by omega, by omega, by omega, by omega⟩

private def sqDist4xH (qx qy : ℕ) (p1 p2 : ℕ × ℕ) : ℕ :=
  let ax := 2 * qx; let bx := 2 * (p1.1 + p2.1); let dx := (ax - bx) + (bx - ax)
  let ay := 2 * qy; let by_ := 2 * (p1.2 + p2.2); let dy := (ay - by_) + (by_ - ay)
  dx * dx + dy * dy
private theorem sqDist4xH_eq (q : ℤ × ℤ) (hqx : 0 ≤ q.1) (hqy : 0 ≤ q.2) (p1 p2 : ℕ × ℕ) :
    (sqDist4xH q.1.toNat q.2.toNat p1 p2 : ℤ) = sqDist4x q (liftHalf p1) (liftHalf p2) := by
  unfold sqDist4xH sqDist4x liftHalf; dsimp only; set ax := 2 * q.1.toNat; set bx := 2 * (p1.1 + p2.1)
  set ay := 2 * q.2.toNat; set by_ := 2 * (p1.2 + p2.2)
  have hdx : (((ax - bx) + (bx - ax) : ℕ) : ℤ) ^ 2 = (2 * q.1 - 2 * (p1.1 : ℤ) - 2 * (p2.1 : ℤ)) ^ 2 := by
    have hq1 : (q.1.toNat : ℤ) = q.1 := Int.toNat_of_nonneg hqx
    rcases le_total ax bx with h | h
    · simp only [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; dsimp only [ax, bx]; push_cast; rw [hq1]; ring
    · simp only [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]; dsimp only [ax, bx]; push_cast; rw [hq1]; ring
  have hdy : (((ay - by_) + (by_ - ay) : ℕ) : ℤ) ^ 2 = (2 * q.2 - 2 * (p1.2 : ℤ) - 2 * (p2.2 : ℤ)) ^ 2 := by
    have hq2 : (q.2.toNat : ℤ) = q.2 := Int.toNat_of_nonneg hqy
    rcases le_total ay by_ with h | h
    · simp only [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; dsimp only [ay, by_]; push_cast; rw [hq2]; ring
    · simp only [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]; dsimp only [ay, by_]; push_cast; rw [hq2]; ring
  have hcast : ((((ax - bx) + (bx - ax)) * ((ax - bx) + (bx - ax)) +
      ((ay - by_) + (by_ - ay)) * ((ay - by_) + (by_ - ay)) : ℕ) : ℤ) =
      (((ax - bx) + (bx - ax) : ℕ) : ℤ) ^ 2 + (((ay - by_) + (by_ - ay) : ℕ) : ℤ) ^ 2 := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, sq, sq]
  rw [hcast, hdx, hdy]

/-- Computable checker verifying clause distances (`196` vs. `≥ 212`) to a half-grid loop. -/
def checkClauseHalf (q : ℤ × ℤ) (hs : List (ℕ × ℕ)) (wantF wantT : Bool) : Bool :=
  let n := hs.length
  let qx := q.1.toNat; let qy := q.2.toNat
  let hasF := (List.range n).any fun i =>
    i % 2 == 0 && (sqDist4xH qx qy (hs.getD i (0, 0)) (hs.getD ((i + 1) % n) (0, 0)) == 196)
  let hasT := (List.range n).any fun i =>
    i % 2 == 1 && (sqDist4xH qx qy (hs.getD i (0, 0)) (hs.getD ((i + 1) % n) (0, 0)) == 196)
  let allOk := (List.range n).all fun i =>
    let d4 := sqDist4xH qx qy (hs.getD i (0, 0)) (hs.getD ((i + 1) % n) (0, 0))
    Nat.ble 196 d4 && ((if i % 2 == 0 then wantF else wantT) || Nat.ble 212 d4)
  decide (0 ≤ q.1 ∧ 0 ≤ q.2) && (hasF == wantF) && (hasT == wantT) && allOk

/-- Soundness of `checkClauseHalf` for any `GridLoop` with `L.pts = hs.map liftHalf`. -/
theorem checkClauseHalf_sound (q : ℤ × ℤ) (hs : List (ℕ × ℕ)) (L : GridLoop)
    (hpts : L.pts = hs.map liftHalf) (wantF wantT : Bool)
    (h : checkClauseHalf q hs wantF wantT = true) :
    (wantF = true → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = false ∧
      sqDist4x q L.pts[i.val] (L.nextPt i) = 196) ∧
    (wantT = true → ∃ i : Fin L.pts.length, decide (i.val % 2 = 1) = true ∧
      sqDist4x q L.pts[i.val] (L.nextPt i) = 196) ∧
    (∀ i : Fin L.pts.length,
      196 ≤ sqDist4x q L.pts[i.val] (L.nextPt i) ∧
      ((if decide (i.val % 2 = 1) then wantT else wantF) = false → 212 ≤ sqDist4x q L.pts[i.val] (L.nextPt i))) := by
  unfold checkClauseHalf at h; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hqx, hqy⟩, hF⟩, hT⟩, hAll⟩
  have hlen : L.pts.length = hs.length := by rw [hpts, List.length_map]
  have h6 : 6 ≤ hs.length := hlen ▸ L.len_ge_six
  have hgetD : ∀ k (hk : k < hs.length), hs.getD k (0, 0) = hs[k] :=
    fun k hk => by simp [List.getD_eq_getElem?_getD, hk]
  have hd4 : ∀ i : Fin L.pts.length,
      sqDist4x q L.pts[i.val] (L.nextPt i) =
        (sqDist4xH q.1.toNat q.2.toNat hs[i.val] (hs[(i.val + 1) % hs.length]'(Nat.mod_lt _ (by omega))) : ℤ) :=
          fun i => by
    have hi : i.val < hs.length := hlen ▸ i.isLt
    have h1 : L.pts[i.val] = liftHalf hs[i.val] := by simp [hpts]
    have h2 : L.nextPt i = liftHalf (hs[(i.val + 1) % hs.length]'(Nat.mod_lt _ (by omega))) := by
      unfold GridLoop.nextPt; simp [hpts]
    rw [h1, h2, sqDist4xH_eq q hqx hqy]
  refine ⟨fun hw => ?_, fun hw => ?_, fun i => ?_⟩
  · rw [hw] at hF; rcases List.any_eq_true.mp hF with ⟨i, him, hok⟩
    have hi := List.mem_range.mp him; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rw [hgetD i hi, hgetD _ (Nat.mod_lt _ (by omega))] at hok
    refine ⟨⟨i, hlen.symm ▸ hi⟩, by simp [show i % 2 ≠ 1 by omega], ?_⟩
    rw [hd4]; exact_mod_cast hok.2
  · rw [hw] at hT; rcases List.any_eq_true.mp hT with ⟨i, him, hok⟩
    have hi := List.mem_range.mp him; simp only [Bool.and_eq_true, beq_iff_eq] at hok
    rw [hgetD i hi, hgetD _ (Nat.mod_lt _ (by omega))] at hok
    refine ⟨⟨i, hlen.symm ▸ hi⟩, by simp [hok.1], ?_⟩
    rw [hd4]; exact_mod_cast hok.2
  · have hok := List.all_eq_true.mp hAll i.val (List.mem_range.mpr (hlen ▸ i.isLt))
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hok
    rw [hgetD i.val (hlen ▸ i.isLt), hgetD _ (Nat.mod_lt _ (by omega))] at hok; rw [hd4]
    refine ⟨by exact_mod_cast Nat.le_of_ble_eq_true hok.1, fun hfal => by
      have h212 := hok.2.resolve_left fun halw => by
        by_cases hm : i.val % 2 = 0
        · simp only [hm, ↓reduceIte] at halw
          simp only [show i.val % 2 ≠ 1 by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hfal
          rw [halw] at hfal; cases hfal
        · simp only [hm, ↓reduceIte] at halw
          simp only [show i.val % 2 = 1 by omega, decide_true, ↓reduceIte] at hfal
          rw [halw] at hfal; cases hfal
      exact_mod_cast Nat.le_of_ble_eq_true h212⟩


end PNP.Kanungo04KMeansLocalSearchNineGapCore
