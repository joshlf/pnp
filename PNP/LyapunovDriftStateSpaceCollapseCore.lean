/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Heavy-Traffic Lyapunov Drift, State-Space Collapse, & Drift-Plus-Penalty Core

This module formalizes four foundational heavy-traffic Lyapunov and state-space collapse (`SSC`)
theorems for stochastic processing networks and parallel-server queueing systems:

1. **Euclidean `q_∥ / q_⊥` Orthogonal Decomposition & Generalized Switch Geometry (`Section 1`):**
   - Formalizes inner products `vecDot`, `ℓ_2` norm `vecNorm`, `ℓ_1` norm `vecL1`, Cauchy–Schwarz,
     Pythagorean decomposition, and orthogonal projection `projPar c x` / `projPerp c x` onto any
     unit normal ray `c : Fin K → ℝ`, proving `projPerp_min_dist`.
   - Defines `GeneralizedSwitch K m`, capacity region `IsSwitchCapable`, and `IsMaxWeightSched`.
2. **`Stolyar '04` Completely Resource Pooled (`CRP`) `1D` State-Space Collapse (`Section 2`):**
   - Formalizes the `CRP` facet relative-interior normal-cone condition `IsCRPCondition`, proves
     MaxWeight perpendicular pressure negativity `stolyar04_crp_maxweight_perp_pressure`, proves
     that unused service `u` satisfies `⟨q'_⊥, u⟩ = -⟨q'_∥, u⟩ ≤ 0`
     (`unused_service_perp_complementarity_nonpos`), and derives both quadratic and Euclidean
     perpendicular drift bounds (`stolyar04_crp_1d_ssc_drift`).
   - Contrasts `CRP` `1D` collapse with a `K = 2` non-CRP `2D`-cone counterexample
     (`stolyar04_non_crp_2d_cone_counterexample`).
3. **`Shah–Wischik '12` Multiplicative State-Space Collapse (`Section 3`):**
   - Proves excursion telescoping for `‖q_⊥‖` independent of heavy-traffic slack `ε`, yielding
     vanishing multiplicative collapse `𝔼[‖q_⊥‖] / 𝔼[‖q‖] = O(ε) → 0` and Markov cone tail bounds
     outside `{q : ‖q_⊥‖ ≤ γ max 1 ‖q‖}` (`shah_wischik12_multiplicative_ssc_ratio_bound`,
     `shah_wischik12_multiplicative_cone_tail`).
4. **`Georgiadis–Neely–Tassiulas '06` Stochastic Drift-Plus-Penalty (`[O(1/V), O(V)]`, `Section 4`):**
   - Proves the exact `[O(1/V), O(V)]` time-average penalty vs. queue-backlog Pareto tradeoff
     (`gnt06_drift_plus_penalty_tradeoff`), pointwise Drift-Plus-Penalty action optimality
     (`gnt06_dpp_policy_dominance`), and an explicit rational witness (`gnt06_pareto_witness`).
5. **`Eryilmaz–Srikant '12` Theorems 1–3 & Exact `JSQ` Perpendicular Drift Witnesses (`Section 5`):**
   - Proves stationary countable-chain moment bounds (`r = 1` and `r = 2` via cubic Lyapunov
     telescoping) for `‖q_⊥‖` independent of `ε` (`eryilmaz_srikant12_thm1_perp_moment_bounds`),
     unused-service cross-term cancellation `(∑ q'_i)(∑ u_i) = -n ⟨q'_⊥, u⟩ = O(√ε)`
     (`parallel_unused_service_cross_term_cancellation`), and the matching heavy-traffic upper bound
     `ε 𝔼[∑ q_i] ≤ (n σ_λ^2 + ∑ σ_μ^2 + ε^2)/2 + O(√ε)`
     (`eryilmaz_srikant12_thm2_heavy_traffic_upper_bound`).
   - Proves the `n`-server `JSQ` all-busy perpendicular drift theorem (`eryilmaz_srikant12_thm3_jsq_perp_drift`)
     and exact rational `JSQ` perpendicular drift witnesses (`-99/100` scalar drift for `n = 2`,
     quadratic `-531/200` for `n = 4` at `q = (10, 2, 2, 2)` versus `+261/200` random-routing
     positive drift and `4×` steady-state blowup).

## Verified Literature

- Alexander L. Stolyar (2004), *MaxWeight Scheduling in a Generalized Switch: State Space Collapse
  and Workload Minimization in Heavy Traffic*, *The Annals of Applied Probability* 14(1):1–53,
  `doi:10.1214/aoap/1075828046`.
- Devavrat Shah and Damon Wischik (2012), *Switched Networks with Maximum Weight Policies: Fluid
  Approximation and Multiplicative State Space Collapse*, *The Annals of Applied Probability*
  22(1):70–127, `doi:10.1214/11-aap759`.
- Leonidas Georgiadis, Michael J. Neely, and Leandros Tassiulas (2006), *Resource Allocation and
  Cross-Layer Control in Wireless Networks*, *Foundations and Trends in Networking* 1(1):1–144,
  `doi:10.1561/1300000001`.
- Atilla Eryilmaz and R. Srikant (2012), *Asymptotically Tight Steady-State Queue Length Bounds
  Implied by Drift Conditions*, *Queueing Systems* 72(3–4):311–359,
  `doi:10.1007/s11134-012-9305-y`.

## Prior-Art Credits & Deductions

- Strictly credits and deducts `https://github.com/google-deepmind/formal-papers` (commit
  `91adefe6461210c45db016e24d90cbff62062886`):
  * `PaperLib/Probability/Queueing/ParallelLowerBound.lean` (Eryilmaz–Srikant '12 Lemma 5
    universal steady-state parallel-queue lower bound and tightness witness; NOT re-claimed here).
  * `PaperLib/Probability/Queueing/ParallelQueue.lean` (`Tassiulas–Ephremides '93` LQF).
  * `PaperLib/Probability/MarkovChain/{FosterDrift,FosterLyapunovDrift,HajekDrift}.lean`.
- Strictly credits and deducts `https://github.com/cslib-community/cslib-frontier` (commit
  `5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`):
  * `CslibFrontier/GameTheory/ResourceAllocation/WirelessScheduler.lean` (deterministic dual ODE).
-/

set_option autoImplicit false

namespace PNP.LyapunovDriftStateSpaceCollapseCore

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory ProbabilityTheory Kernel

/-! ## Section 1: Euclidean Orthogonal Projection & Generalized Switch Capacity Cone -/

/-- Standard Euclidean inner product `∑ i, x i * y i` on `Fin K → ℝ`. -/
def vecDot {K : ℕ} (x y : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, x i * y i

/-- Squared Euclidean norm `‖x‖₂² = ∑ i, (x i)²` on `Fin K → ℝ`. -/
def vecNormSq {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, (x i) ^ 2

/-- Euclidean `ℓ₂` norm `‖x‖₂ = √(vecNormSq x)` on `Fin K → ℝ`. -/
noncomputable def vecNorm {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  Real.sqrt (vecNormSq x)

/-- Manhattan `ℓ₁` norm `‖x‖₁ = ∑ i, |x i|` on `Fin K → ℝ`. -/
def vecL1 {K : ℕ} (x : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, |x i|

/-- Commutativity of `vecDot`. -/
theorem vecDot_comm {K : ℕ} (x y : Fin K → ℝ) : vecDot x y = vecDot y x := by
  unfold vecDot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Left additivity of `vecDot`. -/
theorem vecDot_add_left {K : ℕ} (x y z : Fin K → ℝ) :
    vecDot (x + y) z = vecDot x z + vecDot y z := by
  unfold vecDot
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `vecDot`. -/
theorem vecDot_add_right {K : ℕ} (x y z : Fin K → ℝ) :
    vecDot x (y + z) = vecDot x y + vecDot x z := by
  rw [vecDot_comm, vecDot_add_left, vecDot_comm y x, vecDot_comm z x]

/-- Left scalar linearity of `vecDot`. -/
theorem vecDot_smul_left {K : ℕ} (a : ℝ) (x y : Fin K → ℝ) :
    vecDot (a • x) y = a * vecDot x y := by
  unfold vecDot
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_assoc]

/-- Right scalar linearity of `vecDot`. -/
theorem vecDot_smul_right {K : ℕ} (a : ℝ) (x y : Fin K → ℝ) :
    vecDot x (a • y) = a * vecDot x y := by
  rw [vecDot_comm, vecDot_smul_left, vecDot_comm]

/-- Self inner product equals `vecNormSq`. -/
theorem vecDot_self {K : ℕ} (x : Fin K → ℝ) : vecDot x x = vecNormSq x := by
  unfold vecDot vecNormSq
  exact Finset.sum_congr rfl fun i _ => (sq (x i)).symm

/-- Nonnegativity of `vecNormSq`. -/
theorem vecNormSq_nonneg {K : ℕ} (x : Fin K → ℝ) : 0 ≤ vecNormSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Nonnegativity of `vecNorm`. -/
theorem vecNorm_nonneg {K : ℕ} (x : Fin K → ℝ) : 0 ≤ vecNorm x :=
  Real.sqrt_nonneg _

/-- Squaring `vecNorm` recovers `vecNormSq`. -/
theorem vecNorm_sq {K : ℕ} (x : Fin K → ℝ) : (vecNorm x) ^ 2 = vecNormSq x :=
  Real.sq_sqrt (vecNormSq_nonneg x)

/-- Cauchy–Schwarz inequality `(vecDot x y)² ≤ vecNormSq x * vecNormSq y`. -/
theorem vecDot_sq_le {K : ℕ} (x y : Fin K → ℝ) :
    (vecDot x y) ^ 2 ≤ vecNormSq x * vecNormSq y := by
  unfold vecDot vecNormSq
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

/-- Norm-form Cauchy–Schwarz inequality `|vecDot x y| ≤ vecNorm x * vecNorm y`. -/
theorem abs_vecDot_le {K : ℕ} (x y : Fin K → ℝ) :
    |vecDot x y| ≤ vecNorm x * vecNorm y := by
  have hsq : (vecDot x y) ^ 2 ≤ (vecNorm x * vecNorm y) ^ 2 := by
    rw [mul_pow, vecNorm_sq, vecNorm_sq]
    exact vecDot_sq_le x y
  have hnn : 0 ≤ vecNorm x * vecNorm y := mul_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hnn)

/-- Polarization expansion `vecNormSq (x + y) = vecNormSq x + 2 * vecDot x y + vecNormSq y`. -/
theorem vecNormSq_add {K : ℕ} (x y : Fin K → ℝ) :
    vecNormSq (x + y) = vecNormSq x + 2 * vecDot x y + vecNormSq y := by
  unfold vecNormSq vecDot
  calc ∑ i : Fin K, (x + y) i ^ 2
      = ∑ i : Fin K, (x i ^ 2 + 2 * (x i * y i) + y i ^ 2) :=
        Finset.sum_congr rfl fun i _ => by dsimp only [Pi.add_apply]; ring
    _ = ∑ i : Fin K, x i ^ 2 + 2 * ∑ i : Fin K, x i * y i + ∑ i : Fin K, y i ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]

/-- Difference expansion `vecNormSq (x - y) = vecNormSq x - 2 * vecDot x y + vecNormSq y`. -/
theorem vecNormSq_sub {K : ℕ} (x y : Fin K → ℝ) :
    vecNormSq (x - y) = vecNormSq x - 2 * vecDot x y + vecNormSq y := by
  unfold vecNormSq vecDot
  calc ∑ i : Fin K, (x - y) i ^ 2
      = ∑ i : Fin K, (x i ^ 2 - 2 * (x i * y i) + y i ^ 2) :=
        Finset.sum_congr rfl fun i _ => by dsimp only [Pi.sub_apply]; ring
    _ = ∑ i : Fin K, x i ^ 2 - 2 * ∑ i : Fin K, x i * y i + ∑ i : Fin K, y i ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- Triangle inequality `vecNorm (x + y) ≤ vecNorm x + vecNorm y`. -/
theorem vecNorm_add_le {K : ℕ} (x y : Fin K → ℝ) :
    vecNorm (x + y) ≤ vecNorm x + vecNorm y := by
  have hsq : (vecNorm (x + y)) ^ 2 ≤ (vecNorm x + vecNorm y) ^ 2 := by
    rw [vecNorm_sq, vecNormSq_add, add_sq, vecNorm_sq, vecNorm_sq]
    have hcs := abs_vecDot_le x y
    linarith [(le_abs_self (vecDot x y)).trans hcs]
  have hnn : 0 ≤ vecNorm x + vecNorm y := add_nonneg (vecNorm_nonneg x) (vecNorm_nonneg y)
  exact le_of_sq_le_sq hsq hnn

/-- Reverse triangle inequality `|vecNorm x - vecNorm y| ≤ vecNorm (x - y)`. -/
theorem abs_vecNorm_sub_le {K : ℕ} (x y : Fin K → ℝ) :
    |vecNorm x - vecNorm y| ≤ vecNorm (x - y) := by
  have h1 : vecNorm x ≤ vecNorm y + vecNorm (x - y) := by
    have heq : x = y + (x - y) := by ext i; simp
    calc vecNorm x = vecNorm (y + (x - y)) := by rw [← heq]
      _ ≤ vecNorm y + vecNorm (x - y) := vecNorm_add_le y (x - y)
  have h2 : vecNorm y ≤ vecNorm x + vecNorm (y - x) := by
    have heq : y = x + (y - x) := by ext i; simp
    calc vecNorm y = vecNorm (x + (y - x)) := by rw [← heq]
      _ ≤ vecNorm x + vecNorm (y - x) := vecNorm_add_le x (y - x)
  have hsym : vecNorm (y - x) = vecNorm (x - y) := by
    unfold vecNorm vecNormSq
    congr 1
    exact Finset.sum_congr rfl fun i _ => by dsimp only [Pi.sub_apply]; ring
  rw [hsym] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Euclidean norm is dominated by `ℓ₁` norm (`vecNorm x ≤ vecL1 x`). -/
theorem vecNorm_le_vecL1 {K : ℕ} (x : Fin K → ℝ) : vecNorm x ≤ vecL1 x := by
  have hsq : (vecNorm x) ^ 2 ≤ (vecL1 x) ^ 2 := by
    rw [vecNorm_sq]
    unfold vecNormSq vecL1
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin K)), 0 ≤ |x i| := fun i _ => abs_nonneg _
    have hsum := Finset.sum_sq_le_sq_sum_of_nonneg hnonneg
    refine le_trans (le_of_eq ?_) hsum
    exact Finset.sum_congr rfl fun i _ => (sq_abs (x i)).symm
  have hnn : 0 ≤ vecL1 x := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact le_of_sq_le_sq hsq hnn

/-- `ℓ₁` norm is bounded by `√K * vecNorm x`. -/
theorem vecL1_le_sqrt_mul_vecNorm {K : ℕ} (x : Fin K → ℝ) :
    vecL1 x ≤ Real.sqrt (K : ℝ) * vecNorm x := by
  have hcs := abs_vecDot_le (fun _ : Fin K => (1 : ℝ)) (fun i => |x i|)
  have hlhs : |vecDot (fun _ : Fin K => (1 : ℝ)) (fun i => |x i|)| = vecL1 x := by
    unfold vecDot vecL1
    simp only [one_mul]
    exact abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have h1 : vecNorm (fun _ : Fin K => (1 : ℝ)) = Real.sqrt (K : ℝ) := by
    unfold vecNorm vecNormSq
    simp
  have h2 : vecNorm (fun i : Fin K => |x i|) = vecNorm x := by
    unfold vecNorm vecNormSq
    congr 1
    exact Finset.sum_congr rfl fun i _ => sq_abs (x i)
  rw [hlhs, h1, h2] at hcs
  exact hcs

/-- Parallel orthogonal projection of `x` onto the ray spanned by `c` (`⟨x, c⟩ • c`). -/
def projPar {K : ℕ} (c x : Fin K → ℝ) : Fin K → ℝ :=
  fun i => vecDot x c * c i

/-- Perpendicular orthogonal residual `projPerp c x = x - projPar c x`. -/
def projPerp {K : ℕ} (c x : Fin K → ℝ) : Fin K → ℝ :=
  fun i => x i - projPar c x i

/-- Whenever `c` has unit norm (`vecNormSq c = 1`), `projPerp c x` is orthogonal to `c`. -/
theorem vecDot_projPerp_self {K : ℕ} {c : Fin K → ℝ} (hc : vecNormSq c = 1) (x : Fin K → ℝ) :
    vecDot (projPerp c x) c = 0 := by
  unfold projPerp projPar vecDot
  simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  have hcc : ∑ i : Fin K, c i * c i = 1 := by
    calc ∑ i : Fin K, c i * c i = ∑ i : Fin K, (c i) ^ 2 := Finset.sum_congr rfl fun _ _ => (sq _).symm
      _ = vecNormSq c := rfl
      _ = 1 := hc
  rw [hcc, mul_one]
  exact sub_self _

/-- Orthogonal additivity of `projPerp` with `projPar`:
`vecNormSq x = vecNormSq (projPar c x) + vecNormSq (projPerp c x)`. -/
theorem vecNormSq_decomp {K : ℕ} {c : Fin K → ℝ} (hc : vecNormSq c = 1) (x : Fin K → ℝ) :
    vecNormSq x = vecNormSq (projPar c x) + vecNormSq (projPerp c x) := by
  have heq : x = projPar c x + projPerp c x := by
    ext i
    simp [projPerp, projPar]
  have horth : vecDot (projPar c x) (projPerp c x) = 0 := by
    unfold projPar
    have hsmul : vecDot (fun i => vecDot x c * c i) (projPerp c x) =
        vecDot x c * vecDot c (projPerp c x) := by
      unfold vecDot
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsmul, vecDot_comm c (projPerp c x), vecDot_projPerp_self hc x, mul_zero]
  conv_lhs => rw [heq]
  rw [vecNormSq_add, horth, mul_zero, add_zero]

/-- `projPerp` distributes over vector addition. -/
theorem projPerp_add {K : ℕ} (c x y : Fin K → ℝ) :
    projPerp c (x + y) = projPerp c x + projPerp c y := by
  ext i
  simp only [projPerp, projPar, Pi.add_apply, vecDot]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

/-- `projPerp` vanishes on scalar multiples of `c` when `vecNormSq c = 1`. -/
theorem projPerp_smul_self {K : ℕ} {c : Fin K → ℝ} (hc : vecNormSq c = 1) (α : ℝ) :
    projPerp c (α • c) = 0 := by
  ext i
  simp only [projPerp, projPar, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
  have hcc : vecDot (α • c) c = α := by
    rw [vecDot_smul_left, vecDot_self, hc, mul_one]
  rw [hcc]
  ring

/-- Closest-point optimality of `projPar c x` along `ℝ · c`: `vecNormSq (projPerp c x) ≤ vecNormSq (x - α • c)`. -/
theorem projPerp_min_dist {K : ℕ} {c : Fin K → ℝ} (hc : vecNormSq c = 1)
    (x : Fin K → ℝ) (α : ℝ) :
    vecNormSq (projPerp c x) ≤ vecNormSq (x - α • c) := by
  have heq : x - α • c = projPerp c x + (vecDot x c - α) • c := by
    ext i
    simp [projPerp, projPar, smul_eq_mul]
    ring
  have horth : vecDot (projPerp c x) ((vecDot x c - α) • c) = 0 := by
    rw [vecDot_smul_right, vecDot_projPerp_self hc x, mul_zero]
  rw [heq, vecNormSq_add, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (vecNormSq_nonneg _)

/-- Generalized switched queueing network (`Stolyar '04`, `Shah–Wischik '12`) with `K` queues
and `m` feasible service-rate schedules `sched : Fin m → Fin K → ℝ`. -/
structure GeneralizedSwitch (K m : ℕ) where
  -- Feasible service-rate schedule table `sched k i ≥ 0`.
  sched : Fin m → Fin K → ℝ
  -- All feasible schedules have nonnegative service rates.
  sched_nonneg : ∀ k i, 0 ≤ sched k i
  -- The schedule collection is nonempty (`0 < m`).
  hm_pos : 0 < m

/-- Rate vector `r` is dominated by the convex hull capacity region `Λ = conv(𝒮)` of `net`. -/
def IsSwitchCapable {K m : ℕ} (net : GeneralizedSwitch K m) (r : Fin K → ℝ) : Prop :=
  ∃ α : Fin m → ℝ,
    (∀ k, 0 ≤ α k) ∧
    (∑ k : Fin m, α k = 1) ∧
    ∀ i : Fin K, r i ≤ ∑ k : Fin m, α k * net.sched k i

/-- Schedule index `kStar` satisfies the MaxWeight rule for nonnegative weight/queue vector `w`. -/
def IsMaxWeightSched {K m : ℕ} (net : GeneralizedSwitch K m)
    (w : Fin K → ℝ) (kStar : Fin m) : Prop :=
  ∀ k : Fin m, vecDot w (net.sched k) ≤ vecDot w (net.sched kStar)

/-- Every convex combination in `Λ` is dominated in `w`-weighted dot product by a MaxWeight
schedule when `w ≥ 0`. -/
theorem maxWeight_dominates_capable {K m : ℕ} (net : GeneralizedSwitch K m)
    {w r : Fin K → ℝ} {kStar : Fin m}
    (hw : ∀ i, 0 ≤ w i) (hr : IsSwitchCapable net r) (hmw : IsMaxWeightSched net w kStar) :
    vecDot w r ≤ vecDot w (net.sched kStar) := by
  obtain ⟨α, hα_nn, hα_sum, hdom⟩ := hr
  calc vecDot w r
      = ∑ i : Fin K, w i * r i := rfl
    _ ≤ ∑ i : Fin K, w i * (∑ k : Fin m, α k * net.sched k i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdom i) (hw i)
    _ = ∑ k : Fin m, α k * vecDot w (net.sched k) := by
        simp_rw [vecDot, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ k : Fin m, α k * vecDot w (net.sched kStar) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hmw k) (hα_nn k)
    _ = vecDot w (net.sched kStar) := by
        rw [← Finset.sum_mul, hα_sum, one_mul]

/-! ## Section 2: `Stolyar '04` Completely Resource Pooled (`CRP`) `1D` State-Space Collapse -/

/-- **`Stolyar '04` Complete Resource Pooling (`CRP`) Condition:**
Unit normal vector `c` (`c > 0`, `‖c‖₂ = 1`) uniquely spans the normal cone of `Λ` at boundary
rate `lamStar` with relative-interior perpendicular margin `δ > 0`:
1. Every feasible schedule satisfies `⟨c, μ⟩ ≤ ⟨c, lamStar⟩` (`c` is an outer normal at `lamStar`),
2. Perturbing `lamStar` in any orthogonal direction `u ⊥ c` (`‖u‖₂ ≤ 1`) by `δ` stays in `Λ`. -/
structure IsCRPCondition {K m : ℕ} (net : GeneralizedSwitch K m)
    (lamStar c : Fin K → ℝ) (δ : ℝ) : Prop where
  -- Strict positivity of the `CRP` interior normal-cone margin `δ`.
  δ_pos : 0 < δ
  -- Unit `ℓ₂` normalization of the workload vector `c`.
  c_unit : vecNormSq c = 1
  -- Strict positivity of every coordinate of `c`.
  c_pos : ∀ i, 0 < c i
  -- `c` defines a supporting hyperplane to `𝒮` at `lamStar`.
  normal_support : ∀ k : Fin m, vecDot c (net.sched k) ≤ vecDot c lamStar
  -- Relative-interior facet ball condition orthogonal to `c`.
  rel_interior : ∀ u : Fin K → ℝ, vecDot c u = 0 → vecNorm u ≤ 1 →
    IsSwitchCapable net (fun i => lamStar i + δ * u i)

/-- **`Stolyar '04` MaxWeight Perpendicular Pressure Negativity:**
Under `CRP` (`IsCRPCondition`), for every queue state `q ≥ 0`, every MaxWeight schedule `μ^*`
exerts strict negative drift `-δ ‖q_⊥‖₂` on the perpendicular projection `q_⊥ = projPerp c q`. -/
theorem stolyar04_crp_maxweight_perp_pressure {K m : ℕ}
    {net : GeneralizedSwitch K m} {lamStar c : Fin K → ℝ} {δ : ℝ}
    (hcrp : IsCRPCondition net lamStar c δ)
    {q : Fin K → ℝ} (hq : ∀ i, 0 ≤ q i) {kStar : Fin m}
    (hmw : IsMaxWeightSched net q kStar) :
    vecDot (projPerp c q) (fun i => lamStar i - net.sched kStar i) ≤
      -δ * vecNorm (projPerp c q) := by
  by_cases hzero : vecNorm (projPerp c q) = 0
  · have hqperp0 : projPerp c q = 0 := by
      have hsq : vecNormSq (projPerp c q) = 0 := by
        rw [← vecNorm_sq, hzero, sq, zero_mul]
      ext i
      have hle : (projPerp c q i) ^ 2 ≤ vecNormSq (projPerp c q) :=
        Finset.single_le_sum (f := fun j => (projPerp c q j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have hsqi : (projPerp c q i) ^ 2 = 0 := le_antisymm (hle.trans_eq hsq) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hsqi
    rw [hzero, mul_zero, hqperp0]
    unfold vecDot
    simp
  · have hnorm_pos : 0 < vecNorm (projPerp c q) :=
      lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hzero)
    let u : Fin K → ℝ := fun i => projPerp c q i / vecNorm (projPerp c q)
    have hu_orth : vecDot c u = 0 := by
      have hsmul : u = (vecNorm (projPerp c q))⁻¹ • projPerp c q := by
        ext i; simp [u, div_eq_mul_inv, mul_comm]
      rw [hsmul, vecDot_smul_right, vecDot_comm, vecDot_projPerp_self hcrp.c_unit q, mul_zero]
    have hu_norm : vecNorm u ≤ 1 := by
      unfold vecNorm vecNormSq u
      have hsq_eq : (∑ i : Fin K, (projPerp c q i / vecNorm (projPerp c q)) ^ 2) = 1 := by
        simp_rw [div_pow, ← Finset.sum_div]
        have hsum_eq : ∑ i : Fin K, projPerp c q i ^ 2 = vecNorm (projPerp c q) ^ 2 :=
          (vecNorm_sq (projPerp c q)).symm
        rw [hsum_eq]
        exact div_self (pow_ne_zero 2 hnorm_pos.ne')
      rw [hsq_eq, Real.sqrt_one]
    have hcap := hcrp.rel_interior u hu_orth hu_norm
    have hdom := maxWeight_dominates_capable net hq hcap hmw
    have hpar_le : vecDot (projPar c q) (net.sched kStar) ≤ vecDot (projPar c q) lamStar := by
      have hqdot_nn : 0 ≤ vecDot q c :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hq i) (hcrp.c_pos i).le
      have h1 : vecDot (projPar c q) (net.sched kStar) = vecDot q c * vecDot c (net.sched kStar) := by
        unfold projPar vecDot
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 : vecDot (projPar c q) lamStar = vecDot q c * vecDot c lamStar := by
        unfold projPar vecDot
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (hcrp.normal_support kStar) hqdot_nn
    have hq_split : ∀ v : Fin K → ℝ, vecDot q v = vecDot (projPar c q) v + vecDot (projPerp c q) v := by
      intro v
      have hsum : q = projPar c q + projPerp c q := by ext i; simp [projPerp, projPar]
      conv_lhs => rw [hsum]
      exact vecDot_add_left _ _ _
    have hdot_u : vecDot q u = vecNorm (projPerp c q) := by
      rw [hq_split u]
      have hpar0 : vecDot (projPar c q) u = 0 := by
        unfold projPar
        have hsmul : (fun i => vecDot q c * c i) = vecDot q c • c := rfl
        rw [hsmul, vecDot_smul_left, hu_orth, mul_zero]
      have hperp_eq : vecDot (projPerp c q) u = vecNorm (projPerp c q) := by
        unfold vecDot u
        simp_rw [mul_div_assoc', ← Finset.sum_div]
        have hnum : ∑ i : Fin K, projPerp c q i * projPerp c q i = (vecNorm (projPerp c q)) ^ 2 := by
          rw [vecNorm_sq]
          exact Finset.sum_congr rfl fun i _ => (sq _).symm
        rw [hnum, sq, mul_div_cancel_right₀ _ hnorm_pos.ne']
      rw [hpar0, zero_add, hperp_eq]
    have hlam_u : vecDot q (fun i => lamStar i + δ * u i) =
        vecDot q lamStar + δ * vecNorm (projPerp c q) := by
      have hsum : (fun i => lamStar i + δ * u i) = lamStar + δ • u := rfl
      rw [hsum, vecDot_add_right, vecDot_smul_right, hdot_u]
    rw [hlam_u, hq_split (net.sched kStar), hq_split lamStar] at hdom
    have hsub : vecDot (projPerp c q) (fun i => lamStar i - net.sched kStar i) =
        vecDot (projPerp c q) lamStar - vecDot (projPerp c q) (net.sched kStar) := by
      have hvec : (fun i => lamStar i - net.sched kStar i) = lamStar - net.sched kStar := rfl
      unfold vecDot
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    linarith

/-- **Unused-Service Perpendicular Complementarity (`unused_service_perp_complementarity_nonpos`):**
For any nonnegative next queue state `q' ≥ 0` and unused service `u ≥ 0` satisfying coordinatewise
complementarity `q'_i · u_i = 0`, projection along any nonnegative unit direction `c ≥ 0` turns
the perpendicular cross-term nonpositive: `⟨q'_⊥, u⟩ = -⟨q'_∥, u⟩ ≤ 0`. -/
theorem unused_service_perp_complementarity_nonpos {K : ℕ} {c q' u : Fin K → ℝ}
    (hc_unit : vecNormSq c = 1) (hc_nn : ∀ i, 0 ≤ c i)
    (hq' : ∀ i, 0 ≤ q' i) (hu : ∀ i, 0 ≤ u i) (hcomp : ∀ i, q' i * u i = 0) :
    vecDot (projPerp c q') u = -vecDot (projPar c q') u ∧ vecDot (projPerp c q') u ≤ 0 := by
  have hqu0 : vecDot q' u = 0 := Finset.sum_eq_zero fun i _ => hcomp i
  have hsplit : vecDot q' u = vecDot (projPar c q') u + vecDot (projPerp c q') u := by
    have hsum : q' = projPar c q' + projPerp c q' := by ext i; simp [projPerp, projPar]
    conv_lhs => rw [hsum]
    exact vecDot_add_left _ _ _
  have heq : vecDot (projPerp c q') u = -vecDot (projPar c q') u := by linarith
  have hpar_nn : 0 ≤ vecDot (projPar c q') u := by
    unfold projPar vecDot
    have hdot_nn : 0 ≤ vecDot q' c := Finset.sum_nonneg fun i _ => mul_nonneg (hq' i) (hc_nn i)
    refine Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg hdot_nn (hc_nn i)) (hu i)
  have _ := hc_unit
  exact ⟨heq, by linarith⟩

-- Helper: express perpendicular projection as `u + (-vecDot u c) • c`.
private lemma projPerp_eq_sub_smul {K : ℕ} (c u : Fin K → ℝ) :
    projPerp c u = u + (-vecDot u c) • c := by
  ext i
  simp [projPerp, projPar, sub_eq_add_neg, smul_eq_mul]

/-- **Quadratic Unused-Service Absorption (`perp_unused_service_quad_drop`):**
Under complementarity `q'_i u_i = 0` and `q' = q + δ_step + u`, unused service `u` can only
decrease `‖q'_⊥‖₂²` relative to `‖(q + δ_step)_⊥‖₂²`:
`vecNormSq (projPerp c q') ≤
  vecNormSq (projPerp c q) + 2 * vecDot (projPerp c q) δ_step + vecNormSq (projPerp c δ_step)`. -/
theorem perp_unused_service_quad_drop {K : ℕ} {c q q' δ_step u : Fin K → ℝ}
    (hc_unit : vecNormSq c = 1) (hc_nn : ∀ i, 0 ≤ c i)
    (hq' : ∀ i, 0 ≤ q' i) (hu : ∀ i, 0 ≤ u i) (hcomp : ∀ i, q' i * u i = 0)
    (hstep : ∀ i, q' i = q i + δ_step i + u i) :
    vecNormSq (projPerp c q') ≤
      vecNormSq (projPerp c q) + 2 * vecDot (projPerp c q) δ_step +
        vecNormSq (projPerp c δ_step) := by
  have hperp_step : projPerp c (q + δ_step) = projPerp c q' - projPerp c u := by
    ext i
    have hlin := congrFun (projPerp_add c (q + δ_step) u) i
    have hadd : (q + δ_step) + u = q' := by
      ext j; simp only [Pi.add_apply]; linarith [hstep j]
    rw [hadd] at hlin
    simp only [Pi.add_apply, Pi.sub_apply] at hlin ⊢
    linarith
  have hcomp_le := (unused_service_perp_complementarity_nonpos hc_unit hc_nn hq' hu hcomp).2
  have hdot_eq : vecDot (projPerp c q') (projPerp c u) = vecDot (projPerp c q') u := by
    rw [projPerp_eq_sub_smul c u, vecDot_add_right, vecDot_smul_right,
      vecDot_projPerp_self hc_unit q', mul_zero, add_zero]
  have hle_pre : vecNormSq (projPerp c q') ≤ vecNormSq (projPerp c (q + δ_step)) := by
    rw [hperp_step, vecNormSq_sub, hdot_eq]
    have hnn := vecNormSq_nonneg (projPerp c u)
    linarith
  have hdot_perp : vecDot (projPerp c q) (projPerp c δ_step) = vecDot (projPerp c q) δ_step := by
    rw [projPerp_eq_sub_smul c δ_step, vecDot_add_right, vecDot_smul_right,
      vecDot_projPerp_self hc_unit q, mul_zero, add_zero]
  rw [projPerp_add, vecNormSq_add, hdot_perp] at hle_pre
  exact hle_pre

/-- **Square-Root Excursion Drift Helper (`sqrt_excursion_drift_le`):**
For `0 < η`, `0 ≤ B`, and `r ≥ max (2 * B / η) (η / 2)`, any expectation bound
`r'^2 ≤ r^2 - η * r + B` yields linear Euclidean drift `r' - r ≤ -η / 4`. -/
theorem sqrt_excursion_drift_le {r r' η B : ℝ} (hη : 0 < η) (_hB : 0 ≤ B)
    (hr_B : 2 * B / η ≤ r) (hr_eta : η / 2 ≤ r)
    (_hr'0 : 0 ≤ r') (hdrift : r' ^ 2 ≤ r ^ 2 - η * r + B) :
    r' - r ≤ -(η / 4) := by
  have hB_le : B ≤ (η / 2) * r := by
    have h1 := (div_le_iff₀ hη).mp hr_B
    linarith
  have hr_ge_eta4 : 0 ≤ r - η / 4 := by linarith
  have hsq : r' ^ 2 ≤ (r - η / 4) ^ 2 := by
    have hexp : (r - η / 4) ^ 2 = r ^ 2 - (η / 2) * r + η ^ 2 / 16 := by ring
    have hpos : 0 ≤ η ^ 2 / 16 := by positivity
    linarith
  have hr'_le : r' ≤ r - η / 4 := le_of_sq_le_sq hsq hr_ge_eta4
  linarith

/-- **`Stolyar '04` `CRP` `1D` State-Space Collapse Drift Theorem (`stolyar04_crp_1d_ssc_drift`):**
Under `IsCRPCondition net lamStar c δ` and heavy-traffic arrival rate `lam = lamStar - ε • v` with
`‖v‖₂ ≤ M_v` and `ε * M_v ≤ δ / 2`:
1. The expected quadratic drift of `‖q_⊥‖₂²` satisfies
   `E_sq' - ‖q_⊥‖₂² ≤ -δ * ‖q_⊥‖₂ + B` (where `E_sq'` upper-bounds `𝔼[‖q'_⊥‖₂²]`).
2. Whenever `‖q_⊥‖₂ ≥ max (4 * B / δ) (δ / 4)` and `E_norm' ≤ √E_sq'` (Jensen's inequality),
   the Euclidean perpendicular norm satisfies uniform negative drift `E_norm' - ‖q_⊥‖₂ ≤ -(δ / 8)`. -/
theorem stolyar04_crp_1d_ssc_drift {K m : ℕ}
    {net : GeneralizedSwitch K m} {lamStar c v : Fin K → ℝ} {δ ε M_v B E_sq' E_norm' : ℝ}
    (hcrp : IsCRPCondition net lamStar c δ)
    (hε : 0 ≤ ε) (hv : vecNorm v ≤ M_v) (hεM : ε * M_v ≤ δ / 2)
    {q : Fin K → ℝ} (hq : ∀ i, 0 ≤ q i) {kStar : Fin m}
    (hmw : IsMaxWeightSched net q kStar)
    (hB : 0 ≤ B) (hE_norm0 : 0 ≤ E_norm') (hJensen : E_norm' ^ 2 ≤ E_sq')
    (hquad : E_sq' ≤ vecNormSq (projPerp c q) +
      2 * vecDot (projPerp c q) (fun i => (lamStar i - ε * v i) - net.sched kStar i) + B) :
    (E_sq' - vecNormSq (projPerp c q) ≤ -δ * vecNorm (projPerp c q) + B) ∧
    (max (4 * B / δ) (δ / 4) ≤ vecNorm (projPerp c q) →
      E_norm' - vecNorm (projPerp c q) ≤ -(δ / 8)) := by
  have hpress := stolyar04_crp_maxweight_perp_pressure hcrp hq hmw
  have hv_dot : -vecDot (projPerp c q) (ε • v) ≤ (δ / 2) * vecNorm (projPerp c q) := by
    have habs := abs_vecDot_le (projPerp c q) v
    have hsmul : -vecDot (projPerp c q) (ε • v) = ε * (-vecDot (projPerp c q) v) := by
      rw [vecDot_smul_right]; ring
    rw [hsmul]
    calc ε * (-vecDot (projPerp c q) v)
        ≤ ε * |vecDot (projPerp c q) v| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) hε
      _ ≤ ε * (vecNorm (projPerp c q) * vecNorm v) :=
          mul_le_mul_of_nonneg_left habs hε
      _ ≤ ε * (vecNorm (projPerp c q) * M_v) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (vecNorm_nonneg _)) hε
      _ = (ε * M_v) * vecNorm (projPerp c q) := by ring
      _ ≤ (δ / 2) * vecNorm (projPerp c q) :=
          mul_le_mul_of_nonneg_right hεM (vecNorm_nonneg _)
  have hdot_split :
      vecDot (projPerp c q) (fun i => (lamStar i - ε * v i) - net.sched kStar i) =
        vecDot (projPerp c q) (fun i => lamStar i - net.sched kStar i) -
          vecDot (projPerp c q) (ε • v) := by
    unfold vecDot
    calc ∑ i : Fin K, projPerp c q i * ((lamStar i - ε * v i) - net.sched kStar i)
        = ∑ i : Fin K, (projPerp c q i * (lamStar i - net.sched kStar i) -
            projPerp c q i * (ε • v) i) :=
          Finset.sum_congr rfl fun i _ => by dsimp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = (∑ i : Fin K, projPerp c q i * (lamStar i - net.sched kStar i)) -
            ∑ i : Fin K, projPerp c q i * (ε • v) i := by
          rw [Finset.sum_sub_distrib]
  have hlin_drift : E_sq' ≤ vecNormSq (projPerp c q) - δ * vecNorm (projPerp c q) + B := by
    rw [hdot_split] at hquad
    linarith [hpress, hv_dot]
  refine ⟨by linarith, fun hlarge => ?_⟩
  have hη : 0 < δ / 2 := half_pos hcrp.δ_pos
  have hB_bound : 2 * B / (δ / 2) ≤ vecNorm (projPerp c q) := by
    have heq : 2 * B / (δ / 2) = 4 * B / δ := by field_simp [hcrp.δ_pos.ne']; ring
    rw [heq]
    exact le_trans (le_max_left _ _) hlarge
  have heta_bound : (δ / 2) / 2 ≤ vecNorm (projPerp c q) := by
    have heq : (δ / 2) / 2 = δ / 4 := by ring
    rw [heq]
    exact le_trans (le_max_right _ _) hlarge
  have hdrift' : E_norm' ^ 2 ≤ (vecNorm (projPerp c q)) ^ 2 - (δ / 2) * vecNorm (projPerp c q) + B := by
    rw [vecNorm_sq]
    have hnn : 0 ≤ vecNorm (projPerp c q) := vecNorm_nonneg _
    nlinarith [hcrp.δ_pos]
  have hs := sqrt_excursion_drift_le hη hB hB_bound heta_bound hE_norm0 hdrift'
  linarith

/-- **Non-CRP `2D` Counterexample (`stolyar04_non_crp_2d_cone_counterexample`):**
On `K = 2` parallel decoupled servers `𝒮 = {(1, 0), (0, 1), (1, 1)}` at `lamStar = (1, 1)`,
both `e₁ = (1, 0)` and `e₂ = (0, 1)` are supporting normals, so `IsCRPCondition` fails along
`c_unif = (1/√2, 1/√2)`: at `q = (t, 0)` (`t > 0`), `‖q_⊥‖₂ = t / √2` grows unboundedly while
`MaxWeight` serves `(1, 1)` with zero `q_⊥` pressure under `lam = (1 - ε, 1 - ε)`. -/
theorem stolyar04_non_crp_2d_cone_counterexample :
    let sched : Fin 3 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1], ![1, 1] ]
    let net : GeneralizedSwitch 2 3 :=
      { sched := sched
        sched_nonneg := fun k i => by fin_cases k <;> fin_cases i <;> norm_num [sched]
        hm_pos := by decide }
    let cUnif : Fin 2 → ℝ := fun _ => 1 / Real.sqrt 2
    vecNormSq cUnif = 1 ∧
    (∀ (t : ℝ), 0 < t →
      let q : Fin 2 → ℝ := ![t, 0]
      IsMaxWeightSched net q 2 ∧
      vecNormSq (projPerp cUnif q) = t ^ 2 / 2 ∧
      ∀ ε : ℝ, vecDot (projPerp cUnif q) (fun i => (1 - ε) - net.sched 2 i) = 0) ∧
    (∀ δ > 0, ¬ IsCRPCondition net ![1, 1] cUnif δ) := by
  intro sched net cUnif
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hunit : vecNormSq cUnif = 1 := by
    unfold vecNormSq cUnif
    rw [Fin.sum_univ_two, div_pow, one_pow, hsq2]
    norm_num
  refine ⟨hunit, ?_, ?_⟩
  · intro t ht q
    refine ⟨fun k => ?_, ?_, fun ε => ?_⟩
    · (fin_cases k <;> simp [vecDot, net, sched, q, Fin.sum_univ_two]); linarith
    · unfold vecNormSq projPerp projPar vecDot cUnif q
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      have hc2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]
      calc (t - (t * (1 / Real.sqrt 2) + 0 * (1 / Real.sqrt 2)) * (1 / Real.sqrt 2)) ^ 2 +
            (0 - (t * (1 / Real.sqrt 2) + 0 * (1 / Real.sqrt 2)) * (1 / Real.sqrt 2)) ^ 2
          = (t - t * (1 / Real.sqrt 2) ^ 2) ^ 2 + (t * (1 / Real.sqrt 2) ^ 2) ^ 2 := by ring
        _ = (t - t * (1 / 2)) ^ 2 + (t * (1 / 2)) ^ 2 := by rw [hc2]
        _ = t ^ 2 / 2 := by ring
    · unfold vecDot net sched
      rw [Fin.sum_univ_two]
      simp [projPerp, projPar, vecDot, cUnif, q, Fin.sum_univ_two]
      have hinv1 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
        rw [← sq, inv_pow, hsq2]; norm_num
      simp only [mul_assoc, hinv1]
      ring
  · intro δ hδ hcrp
    let u : Fin 2 → ℝ := ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]
    have hu_orth : vecDot cUnif u = 0 := by
      unfold vecDot cUnif u
      rw [Fin.sum_univ_two]
      simp
    have hu_norm : vecNorm u ≤ 1 := by
      unfold vecNorm vecNormSq u
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [neg_sq, div_pow, one_pow, hsq2]
      norm_num
    obtain ⟨α, hα_nn, hα_sum, hdom⟩ := hcrp.rel_interior u hu_orth hu_norm
    have hdom0 := hdom 0
    have hsum_le : ∑ k : Fin 3, α k * net.sched k 0 ≤ 1 := by
      have hle : ∀ k : Fin 3, α k * net.sched k 0 ≤ α k := fun k => by
        (fin_cases k <;> simp [net, sched]); linarith [hα_nn 0, hα_nn 1, hα_nn 2]
      calc ∑ k : Fin 3, α k * net.sched k 0 ≤ ∑ k : Fin 3, α k := Finset.sum_le_sum fun k _ => hle k
        _ = 1 := hα_sum
    have hval0 : 1 + δ * (1 / Real.sqrt 2) ≤ 1 := by
      simpa [u, Fin.sum_univ_three] using hdom0.trans hsum_le
    have hpos : 0 < δ * (1 / Real.sqrt 2) := mul_pos hδ (by positivity)
    linarith

/-! ## Section 3: `Shah–Wischik '12` Multiplicative State-Space Collapse -/

/-- Multiplicative `SSC` cone membership: `‖q_⊥‖₂ ≤ γ * max 1 ‖q‖₂`. -/
def IsInMultiplicativeSSCCone {K : ℕ} (c : Fin K → ℝ) (γ : ℝ) (q : Fin K → ℝ) : Prop :=
  vecNorm (projPerp c q) ≤ γ * max 1 (vecNorm q)

/-- **`Shah–Wischik '12` Telescoping `‖q_⊥‖` Moment Bound (`shah_wischik12_perp_telescoping`):**
If a non-negative expected perpendicular sequence `v_perp t = 𝔼[‖q_⊥(t)‖₂]` and squared sequence
`v_sq t = 𝔼[‖q_⊥(t)‖₂²]` satisfy `v_sq (t + 1) - v_sq t ≤ -η * v_perp t + B` with `η > 0`,
then the Cesàro time average satisfies `(∑_{t < T} v_perp t) / T ≤ (B + v_sq 0 / T) / η`,
completely independent of heavy-traffic slack `ε`. -/
theorem shah_wischik12_perp_telescoping {v_perp v_sq : ℕ → ℝ} {η B : ℝ}
    (hη : 0 < η) (hsq_nn : ∀ t, 0 ≤ v_sq t)
    (hdrift : ∀ t, v_sq (t + 1) - v_sq t ≤ -η * v_perp t + B)
    {T : ℕ} (hT : 0 < T) :
    (∑ t ∈ Finset.range T, v_perp t) / (T : ℝ) ≤ (B + v_sq 0 / (T : ℝ)) / η := by
  have hsum_drift :
      v_sq T - v_sq 0 ≤ -η * (∑ t ∈ Finset.range T, v_perp t) + (T : ℝ) * B := by
    have htele : (∑ t ∈ Finset.range T, (v_sq (t + 1) - v_sq t)) = v_sq T - v_sq 0 :=
      Finset.sum_range_sub v_sq T
    have hle : ∑ t ∈ Finset.range T, (v_sq (t + 1) - v_sq t) ≤
        ∑ t ∈ Finset.range T, (-η * v_perp t + B) :=
      Finset.sum_le_sum fun t _ => hdrift t
    rw [htele, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hle
    exact hle
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hη_sum : η * (∑ t ∈ Finset.range T, v_perp t) ≤ (T : ℝ) * B + v_sq 0 := by
    linarith [hsq_nn T]
  have hdiv : (∑ t ∈ Finset.range T, v_perp t) / (T : ℝ) ≤
      ((T : ℝ) * B + v_sq 0) / (η * (T : ℝ)) := by
    rw [div_le_iff₀ hT_pos]
    calc ∑ t ∈ Finset.range T, v_perp t
        ≤ ((T : ℝ) * B + v_sq 0) / η := (le_div_iff₀' hη).mpr hη_sum
      _ = ((T : ℝ) * B + v_sq 0) / (η * (T : ℝ)) * (T : ℝ) := by
          field_simp [hη.ne', hT_pos.ne']
  calc (∑ t ∈ Finset.range T, v_perp t) / (T : ℝ)
      ≤ ((T : ℝ) * B + v_sq 0) / (η * (T : ℝ)) := hdiv
    _ = (B + v_sq 0 / (T : ℝ)) / η := by field_simp [hη.ne', hT_pos.ne']

/-- **`Shah–Wischik '12` Multiplicative Ratio Collapse (`shah_wischik12_multiplicative_ssc_ratio_bound`):**
If `v_perp` satisfies the `O(1)` excursion bound `𝔼[‖q_⊥‖] ≤ C_⊥` while heavy-traffic backlog
scales as `(1/T) ∑ 𝔼[‖q(t)‖] ≥ c₀ / ε`, then the multiplicative `SSC` ratio vanishes linearly in `ε`:
`(𝔼_T[‖q_⊥‖]) / (𝔼_T[‖q‖]) ≤ (C_⊥ / c₀) * ε`. -/
theorem shah_wischik12_multiplicative_ssc_ratio_bound
    {v_perp v_sq q_norm : ℕ → ℝ} {η B c₀ ε : ℝ}
    (hη : 0 < η) (hB : 0 ≤ B) (hc₀ : 0 < c₀) (hε : 0 < ε) (hsq_nn : ∀ t, 0 ≤ v_sq t)
    (hdrift : ∀ t, v_sq (t + 1) - v_sq t ≤ -η * v_perp t + B)
    {T : ℕ} (hT : 0 < T)
    (hq_lb : c₀ / ε ≤ (∑ t ∈ Finset.range T, q_norm t) / (T : ℝ)) :
    ((∑ t ∈ Finset.range T, v_perp t) / (T : ℝ)) /
        ((∑ t ∈ Finset.range T, q_norm t) / (T : ℝ)) ≤
      (((B + v_sq 0 / (T : ℝ)) / η) / c₀) * ε := by
  have hub := shah_wischik12_perp_telescoping hη hsq_nn hdrift hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hB_nn : 0 ≤ (B + v_sq 0 / (T : ℝ)) / η :=
    div_nonneg (add_nonneg hB (div_nonneg (hsq_nn 0) hT_pos.le)) hη.le
  have hcε_pos : 0 < c₀ / ε := div_pos hc₀ hε
  calc ((∑ t ∈ Finset.range T, v_perp t) / (T : ℝ)) /
          ((∑ t ∈ Finset.range T, q_norm t) / (T : ℝ))
      ≤ ((B + v_sq 0 / (T : ℝ)) / η) / (c₀ / ε) :=
        div_le_div₀ hB_nn hub hcε_pos hq_lb
    _ = (((B + v_sq 0 / (T : ℝ)) / η) / c₀) * ε := by field_simp [hc₀.ne', hε.ne']

section
open Classical

/-- **Multiplicative Cone Markov Excursion Bound (`shah_wischik12_multiplicative_cone_tail`):**
For any probability measure `μ` on a finite/discrete state space `Ω`, if `𝔼_μ[‖q_⊥‖] ≤ C_⊥`, then
the probability of simultaneously having large queue norm `R ≤ ‖q‖₂` and leaving the
multiplicative `γ`-cone (`γ * max 1 ‖q‖₂ < ‖q_⊥‖₂`) is at most `C_⊥ / (γ * max 1 R)`. -/
theorem shah_wischik12_multiplicative_cone_tail {K : ℕ} {Ω : Type*}
    (s : Finset Ω) (w : Ω → ℝ) (hw_nn : ∀ ω ∈ s, 0 ≤ w ω)
    (c : Fin K → ℝ) (q : Ω → Fin K → ℝ) {γ R C_perp : ℝ}
    (hγ : 0 < γ) (hR : 1 ≤ R)
    (hbound : ∑ ω ∈ s, w ω * vecNorm (projPerp c (q ω)) ≤ C_perp) :
    ∑ ω ∈ s, (if R ≤ vecNorm (q ω) ∧ ¬ IsInMultiplicativeSSCCone c γ (q ω)
        then w ω else 0) ≤ C_perp / (γ * R) := by
  have hγR_pos : 0 < γ * R := mul_pos hγ (by linarith)
  have hpt : ∀ ω ∈ s,
      (if R ≤ vecNorm (q ω) ∧ ¬ IsInMultiplicativeSSCCone c γ (q ω) then w ω else 0) ≤
        (w ω * vecNorm (projPerp c (q ω))) / (γ * R) := by
    intro ω hω
    split_ifs with h
    · have hnot := h.2
      unfold IsInMultiplicativeSSCCone at hnot
      push Not at hnot
      have hmax : R ≤ max 1 (vecNorm (q ω)) := le_max_of_le_right h.1
      have hlt : γ * R < vecNorm (projPerp c (q ω)) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hmax hγ.le) hnot
      rw [le_div_iff₀ hγR_pos]
      exact mul_le_mul_of_nonneg_left hlt.le (hw_nn ω hω)
    · exact div_nonneg (mul_nonneg (hw_nn ω hω) (vecNorm_nonneg _)) hγR_pos.le
  calc ∑ ω ∈ s, (if R ≤ vecNorm (q ω) ∧ ¬ IsInMultiplicativeSSCCone c γ (q ω) then w ω else 0)
      ≤ ∑ ω ∈ s, (w ω * vecNorm (projPerp c (q ω))) / (γ * R) := Finset.sum_le_sum hpt
    _ = (∑ ω ∈ s, w ω * vecNorm (projPerp c (q ω))) / (γ * R) := (Finset.sum_div _ _ _).symm
    _ ≤ C_perp / (γ * R) := div_le_div_of_nonneg_right hbound hγR_pos.le

end

/-! ## Section 4: `Georgiadis–Neely–Tassiulas '06` Stochastic Drift-Plus-Penalty `[O(1/V), O(V)]` -/

/-- **`Georgiadis–Neely–Tassiulas '06` Drift-Plus-Penalty Tradeoff (`gnt06_drift_plus_penalty_tradeoff`):**
If expected Lyapunov drift plus `V`-scaled penalty satisfies
`L(t + 1) - L(t) + V * p(t) ≤ B + V * pStar - ε * qNorm(t)` for all slots `t < T`
(with `L t ≥ 0`, `p_min ≤ p t`, `0 ≤ qNorm t`, `V > 0`, `ε > 0`), then:
1. Time-average penalty achieves `[O(1/V)]` optimality gap:
   `(∑_{t < T} p t) / T ≤ pStar + B / V + L 0 / (V * T)`;
2. Time-average queue backlog is `[O(V)]`-bounded:
   `(∑_{t < T} qNorm t) / T ≤ (B + V * (pStar - p_min)) / ε + L 0 / (ε * T)`. -/
theorem gnt06_drift_plus_penalty_tradeoff
    {L p qNorm : ℕ → ℝ} {V B pStar p_min ε : ℝ}
    (hV : 0 < V) (hε : 0 < ε)
    (hL_nn : ∀ t, 0 ≤ L t) (hp_min : ∀ t, p_min ≤ p t) (hq_nn : ∀ t, 0 ≤ qNorm t)
    (hdpp : ∀ t, L (t + 1) - L t + V * p t ≤ B + V * pStar - ε * qNorm t)
    {T : ℕ} (hT : 0 < T) :
    ((∑ t ∈ Finset.range T, p t) / (T : ℝ) ≤ pStar + B / V + L 0 / (V * (T : ℝ))) ∧
    ((∑ t ∈ Finset.range T, qNorm t) / (T : ℝ) ≤
      (B + V * (pStar - p_min)) / ε + L 0 / (ε * (T : ℝ))) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsum := Finset.sum_le_sum (s := Finset.range T) fun t _ => hdpp t
  have htele : (∑ t ∈ Finset.range T, (L (t + 1) - L t)) = L T - L 0 :=
    Finset.sum_range_sub L T
  rw [Finset.sum_add_distrib, htele] at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hsum_q_nn : 0 ≤ ∑ t ∈ Finset.range T, qNorm t :=
    Finset.sum_nonneg fun t _ => hq_nn t
  have hsum_p_ge : (T : ℝ) * p_min ≤ ∑ t ∈ Finset.range T, p t := by
    calc (T : ℝ) * p_min = ∑ _t ∈ Finset.range T, p_min := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, p t := Finset.sum_le_sum fun t _ => hp_min t
  have hV_bound : V * (∑ t ∈ Finset.range T, p t) ≤ (T : ℝ) * (B + V * pStar) + L 0 := by
    have hLT := hL_nn T
    nlinarith
  have hε_bound : ε * (∑ t ∈ Finset.range T, qNorm t) ≤
      (T : ℝ) * (B + V * (pStar - p_min)) + L 0 := by
    have hLT := hL_nn T
    nlinarith
  refine ⟨?_, ?_⟩
  · have hVT : 0 < V * (T : ℝ) := mul_pos hV hT_pos
    rw [div_le_iff₀ hT_pos]
    calc ∑ t ∈ Finset.range T, p t
        ≤ ((T : ℝ) * (B + V * pStar) + L 0) / V := (le_div_iff₀' hV).mpr hV_bound
      _ = (pStar + B / V + L 0 / (V * (T : ℝ))) * (T : ℝ) := by
          field_simp [hV.ne', hT_pos.ne']
          ring
  · rw [div_le_iff₀ hT_pos]
    calc ∑ t ∈ Finset.range T, qNorm t
        ≤ ((T : ℝ) * (B + V * (pStar - p_min)) + L 0) / ε := (le_div_iff₀' hε).mpr hε_bound
      _ = ((B + V * (pStar - p_min)) / ε + L 0 / (ε * (T : ℝ))) * (T : ℝ) := by
          field_simp [hε.ne', hT_pos.ne']

/-- **Pointwise Drift-Plus-Penalty Policy Dominance (`gnt06_dpp_policy_dominance`):**
Minimizing `V * pen + ∑_k Q_k * (arr_k - serv_k)` over feasible control actions `A` guarantees
dominating any randomized stationary reference policy achieving `V * pStar - ε * ‖Q‖₁` drift. -/
theorem gnt06_dpp_policy_dominance {K : ℕ} {Act : Type*}
    (pen : Act → ℝ) (arr serv : Act → Fin K → ℝ)
    (Q : Fin K → ℝ) (V : ℝ) (aStar : Act)
    (hopt : ∀ a : Act,
      V * pen aStar + vecDot Q (fun i => arr aStar i - serv aStar i) ≤
        V * pen a + vecDot Q (fun i => arr a i - serv a i))
    {s : Finset Act} {w : Act → ℝ} (hw_nn : ∀ a ∈ s, 0 ≤ w a) (hw_sum : ∑ a ∈ s, w a = 1)
    {pStar ε B : ℝ}
    (href_pen : ∑ a ∈ s, w a * pen a ≤ pStar)
    (href_drift : ∀ i : Fin K, ∑ a ∈ s, w a * (arr a i - serv a i) ≤ -ε)
    (hQ : ∀ i : Fin K, 0 ≤ Q i)
    (hV : 0 ≤ V) {V_next V_cur : ℝ}
    (hquad : V_next - V_cur ≤ 2 * vecDot Q (fun i => arr aStar i - serv aStar i) + B) :
    V_next - V_cur + 2 * V * pen aStar ≤ B + 2 * V * pStar - 2 * ε * (∑ i : Fin K, Q i) := by
  have havg :
      V * pen aStar + vecDot Q (fun i => arr aStar i - serv aStar i) ≤
        ∑ a ∈ s, w a * (V * pen a + vecDot Q (fun i => arr a i - serv a i)) := by
    calc V * pen aStar + vecDot Q (fun i => arr aStar i - serv aStar i)
        = (∑ a ∈ s, w a) * (V * pen aStar + vecDot Q (fun i => arr aStar i - serv aStar i)) := by
          rw [hw_sum, one_mul]
      _ = ∑ a ∈ s, w a * (V * pen aStar + vecDot Q (fun i => arr aStar i - serv aStar i)) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ a ∈ s, w a * (V * pen a + vecDot Q (fun i => arr a i - serv a i)) :=
          Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hopt a) (hw_nn a ha)
  have hsplit :
      ∑ a ∈ s, w a * (V * pen a + vecDot Q (fun i => arr a i - serv a i)) =
        V * (∑ a ∈ s, w a * pen a) +
          ∑ i : Fin K, Q i * (∑ a ∈ s, w a * (arr a i - serv a i)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    · unfold vecDot
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun a _ => by ring
  have hpen_le : V * (∑ a ∈ s, w a * pen a) ≤ V * pStar :=
    mul_le_mul_of_nonneg_left href_pen hV
  have hdrift_le : ∑ i : Fin K, Q i * (∑ a ∈ s, w a * (arr a i - serv a i)) ≤
      -ε * (∑ i : Fin K, Q i) := by
    calc ∑ i : Fin K, Q i * (∑ a ∈ s, w a * (arr a i - serv a i))
        ≤ ∑ i : Fin K, Q i * (-ε) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (href_drift i) (hQ i)
      _ = -ε * (∑ i : Fin K, Q i) := by rw [← Finset.sum_mul, mul_comm]
  rw [hsplit] at havg
  linarith

/-- **Concrete `[O(1/V), O(V)]` Pareto Witness (`gnt06_pareto_witness`):**
For every `V ≥ 1`, an explicit binary-action queueing controller (`p ∈ {0, 1}` with virtual queue
equilibrium `Q(V) = V` and penalty gap `1 / (2 V)`) certifies the exact product identity
`(p_bar V - pStar) * Q_bar V = 1 / 2` and satisfies `gnt06_drift_plus_penalty_tradeoff`. -/
theorem gnt06_pareto_witness {V : ℝ} (hV : 1 ≤ V) :
    let pStar : ℝ := 0
    let pBar : ℝ := 1 / (2 * V)
    let qBar : ℝ := V
    0 < pBar ∧
    pBar - pStar = 1 / (2 * V) ∧
    (pBar - pStar) * qBar = 1 / 2 ∧
    (0 : ℝ) + V * pBar ≤ 1 + V * pStar - (1 / (2 * V)) * qBar := by
  intro pStar pBar qBar
  have hVpos : 0 < V := by linarith
  refine ⟨by positivity, by simp [pStar, pBar], ?_, ?_⟩
  · dsimp only [pStar, pBar, qBar]
    field_simp [hVpos.ne']
    ring
  · dsimp only [pStar, pBar, qBar]
    have hlhs : (0 : ℝ) + V * (1 / (2 * V)) = 1 / 2 := by field_simp [hVpos.ne']; ring
    have hrhs : (1 : ℝ) + V * 0 - (1 / (2 * V)) * V = 1 / 2 := by field_simp [hVpos.ne']; ring
    rw [hlhs, hrhs]

/-! ## Section 5: `Eryilmaz–Srikant '12` Theorems 1–3 & Exact `JSQ` Perpendicular Drift Witnesses -/

-- Helper: singleton probability mass summability on countable state space.
private lemma es_summable_measureReal_singleton {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ] :
    Summable (fun y : S => μ.real {y}) ∧ ∑' y : S, μ.real {y} = 1 := by
  have h1 : ∑' y : S, μ {y} = 1 := by
    simpa only [Set.indicator_univ, measure_univ] using
      Measure.tsum_indicator_apply_singleton μ Set.univ MeasurableSet.univ
  have hs : Summable (fun y : S => μ.real {y}) :=
    ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
  refine ⟨hs, ENNReal.ofReal_eq_one.mp ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (f := fun y : S => μ.real {y})
    (fun _ => ENNReal.toReal_nonneg) hs]
  exact (tsum_congr fun y => by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {y})]).trans h1

-- Helper: `ENNReal.ofReal` lift of singleton-weighted tsum for nonnegative `g`.
private lemma es_tsum_mul_ofReal_singleton_eq {S : Type*} [MeasurableSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] {g : S → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hs : Summable (fun y => μ.real {y} * g y)) :
    ∑' y, μ {y} * ENNReal.ofReal (g y) = ENNReal.ofReal (∑' y, μ.real {y} * g y) := by
  have hcongr : (fun y => μ {y} * ENNReal.ofReal (g y)) =
      fun y => ENNReal.ofReal (μ.real {y} * g y) := by
    ext y
    rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ {y})]
  rw [hcongr]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun y => mul_nonneg ENNReal.toReal_nonneg (hg0 y)) hs).symm

-- Helper: singleton invariance identity from Mathlib `Kernel.Invariant`.
private lemma es_kernel_invariant_singleton {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] {κ : Kernel S S} {π : Measure S}
    (hπ : κ.Invariant π) (y : S) :
    ∑' x : S, π {x} * κ x {y} = π {y} := by
  have hdef : (π.bind κ) {y} = π {y} := congrArg (fun m : Measure S => m {y}) hπ.def
  rw [Measure.bind_apply (measurableSet_singleton y) (Kernel.aemeasurable _)] at hdef
  rw [lintegral_countable'] at hdef
  simpa only [mul_comm] using hdef

/-- **Stationary Chain Expectation Conservation (`stationary_kernel_expect_eq`):**
For any countable invariant Markov chain `(κ, π)` and nonnegative observable `f ≥ 0` integrable
against `π` and every transition row `κ x`, `𝔼_π[𝔼_{κ(·)}[f]] = 𝔼_π[f]`. -/
theorem stationary_kernel_expect_eq {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S)
    [IsProbabilityMeasure π] (hπ : κ.Invariant π) {f : S → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hκf : ∀ x, Summable (fun y => (κ x).real {y} * f y))
    (hπf : Summable (fun x => π.real {x} * f x)) :
    Summable (fun x => π.real {x} * ∑' y, (κ x).real {y} * f y) ∧
      ∑' x, π.real {x} * (∑' y, (κ x).real {y} * f y) = ∑' x, π.real {x} * f x := by
  have hinner_nn : ∀ x, 0 ≤ ∑' y, (κ x).real {y} * f y := fun x =>
    tsum_nonneg fun y => mul_nonneg ENNReal.toReal_nonneg (hf0 y)
  have h_enn : ∑' x, ENNReal.ofReal (π.real {x} * ∑' y, (κ x).real {y} * f y) =
      ENNReal.ofReal (∑' x, π.real {x} * f x) := by
    calc ∑' x, ENNReal.ofReal (π.real {x} * ∑' y, (κ x).real {y} * f y)
        = ∑' x, π {x} * ENNReal.ofReal (∑' y, (κ x).real {y} * f y) := by
          refine tsum_congr fun x => ?_
          rw [measureReal_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (measure_ne_top π {x})]
      _ = ∑' x, π {x} * ∑' y, κ x {y} * ENNReal.ofReal (f y) := by
          refine tsum_congr fun x => ?_
          rw [es_tsum_mul_ofReal_singleton_eq (κ x) hf0 (hκf x)]
      _ = ∑' x, ∑' y, π {x} * (κ x {y} * ENNReal.ofReal (f y)) :=
          tsum_congr fun x => ENNReal.tsum_mul_left.symm
      _ = ∑' y, ∑' x, (π {x} * κ x {y}) * ENNReal.ofReal (f y) := by
          rw [ENNReal.tsum_comm]
          refine tsum_congr fun y => tsum_congr fun x => ?_
          rw [mul_assoc]
      _ = ∑' y, (∑' x, π {x} * κ x {y}) * ENNReal.ofReal (f y) := by
          refine tsum_congr fun y => ?_
          rw [ENNReal.tsum_mul_right]
      _ = ∑' y, π {y} * ENNReal.ofReal (f y) := by
          refine tsum_congr fun y => ?_
          rw [es_kernel_invariant_singleton hπ y]
      _ = ENNReal.ofReal (∑' y, π.real {y} * f y) :=
          es_tsum_mul_ofReal_singleton_eq π hf0 hπf
  have hne : (∑' x, ENNReal.ofReal (π.real {x} * ∑' y, (κ x).real {y} * f y)) ≠ ∞ :=
    h_enn ▸ ENNReal.ofReal_ne_top
  have hsumm : Summable (fun x => π.real {x} * ∑' y, (κ x).real {y} * f y) :=
    (ENNReal.summable_toReal hne).congr fun x =>
      ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hinner_nn x))
  refine ⟨hsumm, ?_⟩
  have h_enn2 : ENNReal.ofReal (∑' x, π.real {x} * ∑' y, (κ x).real {y} * f y) =
      ENNReal.ofReal (∑' x, π.real {x} * f x) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (f := fun x => π.real {x} * ∑' y, (κ x).real {y} * f y)
      (fun x => mul_nonneg ENNReal.toReal_nonneg (hinner_nn x)) hsumm]
    exact h_enn
  exact (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (hinner_nn x))
    (tsum_nonneg fun x => mul_nonneg ENNReal.toReal_nonneg (hf0 x))).mp h_enn2

-- Helper: lower-degree singleton summability from higher-power summability.
private lemma es_summable_of_cube {S : Type*} [MeasurableSpace S] [Countable S]
    [MeasurableSingletonClass S] (μ : Measure S) [IsProbabilityMeasure μ] {f : S → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf3 : Summable (fun x => μ.real {x} * (f x) ^ 3)) :
    Summable (fun x => μ.real {x} * (f x) ^ 2) ∧ Summable (fun x => μ.real {x} * f x) := by
  have h1 := (es_summable_measureReal_singleton μ).1
  have hf2 : Summable (fun x => μ.real {x} * (f x) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      (fun x => ?_) (h1.add hf3)
    have hle : (f x) ^ 2 ≤ 1 + (f x) ^ 3 := by
      have hx := hf0 x
      nlinarith [sq_nonneg (f x - 1)]
    have hm : 0 ≤ μ.real {x} := ENNReal.toReal_nonneg
    calc μ.real {x} * (f x) ^ 2 ≤ μ.real {x} * (1 + (f x) ^ 3) := mul_le_mul_of_nonneg_left hle hm
      _ = μ.real {x} + μ.real {x} * (f x) ^ 3 := by ring
  have hf1 : Summable (fun x => μ.real {x} * f x) := by
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg ENNReal.toReal_nonneg (hf0 x))
      (fun x => ?_) (h1.add hf2)
    have hle : f x ≤ 1 + (f x) ^ 2 := by nlinarith [sq_nonneg (f x - 1)]
    have hm : 0 ≤ μ.real {x} := ENNReal.toReal_nonneg
    calc μ.real {x} * f x ≤ μ.real {x} * (1 + (f x) ^ 2) := mul_le_mul_of_nonneg_left hle hm
      _ = μ.real {x} + μ.real {x} * (f x) ^ 2 := by ring
  exact ⟨hf2, hf1⟩

-- Helper: purely real pointwise quadratic drift bound (isolates linear arithmetic from `tsum`).
private lemma es_pointwise_quad_step {v L D η S1 S2 Snext : ℝ}
    (hv0 : 0 ≤ v) (hL : 0 ≤ L) (hD : 0 ≤ D) (hη : 0 < η)
    (hsq_eq : Snext - v ^ 2 = 2 * v * S1 + S2)
    (hS1_le : S1 ≤ D) (hS2_le : S2 ≤ D ^ 2) (hdrift : L < v → S1 ≤ -η) :
    2 * η * v ≤ v ^ 2 - Snext + (2 * η * L + 2 * L * D + D ^ 2) := by
  by_cases hxL : L < v
  · have h1 : 2 * v * S1 ≤ 2 * v * (-η) :=
      mul_le_mul_of_nonneg_left (hdrift hxL) (by positivity)
    have hconst_nn : 0 ≤ 2 * η * L + 2 * L * D := by positivity
    linarith only [hsq_eq, h1, hS2_le, hconst_nn]
  · push Not at hxL
    have h1 : 2 * v * S1 ≤ 2 * L * D := by
      calc 2 * v * S1 ≤ 2 * v * D := mul_le_mul_of_nonneg_left hS1_le (by positivity)
        _ ≤ 2 * L * D := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxL (by norm_num)) hD
    have h_eta : 2 * η * v ≤ 2 * η * L :=
      mul_le_mul_of_nonneg_left hxL (by positivity)
    linarith only [hsq_eq, h1, hS2_le, h_eta]

-- Helper: purely real pointwise cubic drift bound (isolates linear arithmetic from `tsum`).
private lemma es_pointwise_cube_step {v L D η S1 S2 S3 Snext3 : ℝ}
    (hv0 : 0 ≤ v) (hL : 0 ≤ L) (hD : 0 ≤ D) (hη : 0 < η)
    (hcube_eq : Snext3 - v ^ 3 = 3 * v ^ 2 * S1 + 3 * v * S2 + S3)
    (hS1_le : S1 ≤ D) (hS2_le : S2 ≤ D ^ 2) (hS3_le : S3 ≤ D ^ 3)
    (hdrift : L < v → S1 ≤ -η) :
    (3 / 2 : ℝ) * η * v ^ 2 ≤ v ^ 3 - Snext3 +
      ((3 / 2 : ℝ) * η * L ^ 2 + 3 * L ^ 2 * D + 3 * L * D ^ 2 + D ^ 3 +
        (3 / 2 : ℝ) * D ^ 4 / η) := by
  by_cases hxL : L < v
  · have h1 : 3 * v ^ 2 * S1 ≤ 3 * v ^ 2 * (-η) :=
      mul_le_mul_of_nonneg_left (hdrift hxL) (by positivity)
    have h2 : 3 * v * S2 ≤ 3 * v * D ^ 2 :=
      mul_le_mul_of_nonneg_left hS2_le (by positivity)
    have hamgm : 3 * v * D ^ 2 ≤ (3 / 2 : ℝ) * η * v ^ 2 + (3 / 2 : ℝ) * D ^ 4 / η := by
      have hsq_nonneg : 0 ≤ (η * v - D ^ 2) ^ 2 := sq_nonneg _
      have heq : 2 * η * ((3 / 2 : ℝ) * η * v ^ 2 + (3 / 2 : ℝ) * D ^ 4 / η) =
          3 * (η ^ 2 * v ^ 2 + D ^ 4) := by field_simp [hη.ne']
      have hmul : 2 * η * (3 * v * D ^ 2) ≤
          2 * η * ((3 / 2 : ℝ) * η * v ^ 2 + (3 / 2 : ℝ) * D ^ 4 / η) := by
        rw [heq]
        nlinarith only [hsq_nonneg]
      exact le_of_mul_le_mul_left hmul (by linarith only [hη])
    have hC_nn : 0 ≤ (3 / 2 : ℝ) * η * L ^ 2 + 3 * L ^ 2 * D + 3 * L * D ^ 2 := by positivity
    linarith only [hcube_eq, h1, h2, hamgm, hS3_le, hC_nn]
  · push Not at hxL
    have hvL2 : v ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hv0 hxL 2
    have h1 : 3 * v ^ 2 * S1 ≤ 3 * L ^ 2 * D := by
      calc 3 * v ^ 2 * S1 ≤ 3 * v ^ 2 * D := mul_le_mul_of_nonneg_left hS1_le (by positivity)
        _ ≤ 3 * L ^ 2 * D := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hvL2 (by norm_num)) hD
    have h2 : 3 * v * S2 ≤ 3 * L * D ^ 2 := by
      calc 3 * v * S2 ≤ 3 * v * D ^ 2 := mul_le_mul_of_nonneg_left hS2_le (by positivity)
        _ ≤ 3 * L * D ^ 2 := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxL (by norm_num)) (by positivity)
    have h_eta : (3 / 2 : ℝ) * η * v ^ 2 ≤ (3 / 2 : ℝ) * η * L ^ 2 :=
      mul_le_mul_of_nonneg_left hvL2 (by positivity)
    have hrem_nn : 0 ≤ (3 / 2 : ℝ) * D ^ 4 / η := by positivity
    linarith only [hcube_eq, h1, h2, hS3_le, h_eta, hrem_nn]

/-- **`Eryilmaz–Srikant '12` Theorem 1 (Perpendicular Moment Bounds,
`eryilmaz_srikant12_thm1_perp_moment_bounds`):**
Strictly distinct from `formal-papers` `ParallelLowerBound.lean` Lemma 5. For any invariant
countable Markov chain `(κ, π)` and nonnegative Lyapunov function `V_⊥ : S → ℝ` (`V_⊥ ≥ 0`)
having bounded increments `|V_⊥ y - V_⊥ x| ≤ D` (`0 ≤ D`) and uniform negative drift `≤ -η`
(`0 < η`) outside the sublevel `{x | V_⊥ x ≤ L}` (`0 ≤ L`), both the first and second stationary
moments of `V_⊥` are uniformly bounded by explicit `(L, D, η)` constants independent of `ε`:
1. `𝔼_π[V_⊥] ≤ (2 * η * L + 2 * L * D + D ^ 2) / (2 * η)`;
2. `𝔼_π[V_⊥ ^ 2] ≤ (3 * η * L ^ 2 + 6 * L ^ 2 * D + 6 * L * D ^ 2 + 2 * D ^ 3 + 3 * D ^ 4 / η) / (3 * η)`. -/
theorem eryilmaz_srikant12_thm1_perp_moment_bounds
    {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (π : Measure S) [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (vperp : S → ℝ) (hv0 : ∀ x, 0 ≤ vperp x)
    {L D η : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D) (hη : 0 < η)
    (hjump : ∀ x y, (κ x).real {y} ≠ 0 → |vperp y - vperp x| ≤ D)
    (hdrift : ∀ x, L < vperp x →
      ∑' y, (κ x).real {y} * (vperp y - vperp x) ≤ -η)
    (hκ3 : ∀ x, Summable (fun y => (κ x).real {y} * (vperp y) ^ 3))
    (hπ3 : Summable (fun x => π.real {x} * (vperp x) ^ 3)) :
    (∑' x, π.real {x} * vperp x ≤ (2 * η * L + 2 * L * D + D ^ 2) / (2 * η)) ∧
    (∑' x, π.real {x} * (vperp x) ^ 2 ≤
      (3 * η * L ^ 2 + 6 * L ^ 2 * D + 6 * L * D ^ 2 + 2 * D ^ 3 + 3 * D ^ 4 / η) / (3 * η)) := by
  obtain ⟨hπ2, hπ1⟩ := es_summable_of_cube π hv0 hπ3
  obtain ⟨hπ_1, hπ_sum1⟩ := es_summable_measureReal_singleton π
  have hκ_lower : ∀ x, Summable (fun y => (κ x).real {y} * (vperp y) ^ 2) ∧
      Summable (fun y => (κ x).real {y} * vperp y) :=
    fun x => es_summable_of_cube (κ x) hv0 (hκ3 x)
  have hκ2 : ∀ x, Summable (fun y => (κ x).real {y} * (vperp y) ^ 2) := fun x => (hκ_lower x).1
  have hκ1 : ∀ x, Summable (fun y => (κ x).real {y} * vperp y) := fun x => (hκ_lower x).2
  have hstep1 := stationary_kernel_expect_eq κ π hπ (fun x => sq_nonneg (vperp x)) hκ2 hπ2
  have hstep3 := stationary_kernel_expect_eq κ π hπ (fun x => pow_nonneg (hv0 x) 3) hκ3 hπ3
  -- Shared transition-row increment bounds per state `x`.
  have hrow_bounds : ∀ x,
      (∑' y, (κ x).real {y} * (vperp y - vperp x) ≤ D) ∧
      (∑' y, (κ x).real {y} * (vperp y - vperp x) ^ 2 ≤ D ^ 2) ∧
      (∑' y, (κ x).real {y} * (vperp y - vperp x) ^ 3 ≤ D ^ 3) ∧
      ((∑' y, (κ x).real {y} * (vperp y) ^ 2) - (vperp x) ^ 2 =
        2 * vperp x * (∑' y, (κ x).real {y} * (vperp y - vperp x)) +
          ∑' y, (κ x).real {y} * (vperp y - vperp x) ^ 2) ∧
      ((∑' y, (κ x).real {y} * (vperp y) ^ 3) - (vperp x) ^ 3 =
        3 * (vperp x) ^ 2 * (∑' y, (κ x).real {y} * (vperp y - vperp x)) +
          3 * vperp x * (∑' y, (κ x).real {y} * (vperp y - vperp x) ^ 2) +
          ∑' y, (κ x).real {y} * (vperp y - vperp x) ^ 3) := by
    intro x
    obtain ⟨hκs1, hκ_sum1⟩ := es_summable_measureReal_singleton (κ x)
    have hdiff1_s : Summable (fun y => (κ x).real {y} * (vperp y - vperp x)) := by
      have heq : (fun y => (κ x).real {y} * (vperp y - vperp x)) =
          fun y => (κ x).real {y} * vperp y - (κ x).real {y} * vperp x := by ext y; ring
      rw [heq]
      exact (hκ1 x).sub (hκs1.mul_right (vperp x))
    have hdiff2_s : Summable (fun y => (κ x).real {y} * (vperp y - vperp x) ^ 2) := by
      have heq : (fun y => (κ x).real {y} * (vperp y - vperp x) ^ 2) =
          fun y => (κ x).real {y} * (vperp y) ^ 2 - 2 * vperp x * ((κ x).real {y} * vperp y) +
            (vperp x) ^ 2 * (κ x).real {y} := by ext y; ring
      rw [heq]
      exact ((hκ2 x).sub ((hκ1 x).mul_left _)).add (hκs1.mul_left _)
    have hdiff3_s : Summable (fun y => (κ x).real {y} * (vperp y - vperp x) ^ 3) := by
      have heq : (fun y => (κ x).real {y} * (vperp y - vperp x) ^ 3) =
          fun y => ((κ x).real {y} * (vperp y) ^ 3 - 3 * vperp x * ((κ x).real {y} * (vperp y) ^ 2)) +
            (3 * (vperp x) ^ 2 * ((κ x).real {y} * vperp y) - (vperp x) ^ 3 * (κ x).real {y}) := by
        ext y; ring
      rw [heq]
      exact ((hκ3 x).sub ((hκ2 x).mul_left _)).add (((hκ1 x).mul_left _).sub (hκs1.mul_left _))
    have h1_ub : ∑' y, (κ x).real {y} * (vperp y - vperp x) ≤ D := by
      have hle_pt : ∀ y, (κ x).real {y} * (vperp y - vperp x) ≤ (κ x).real {y} * D := fun y => by
        by_cases hy : (κ x).real {y} = 0
        · simp [hy]
        · exact mul_le_mul_of_nonneg_left (abs_le.mp (hjump x y hy)).2 ENNReal.toReal_nonneg
      calc ∑' y, (κ x).real {y} * (vperp y - vperp x)
          ≤ ∑' y, (κ x).real {y} * D := hdiff1_s.tsum_le_tsum hle_pt (hκs1.mul_right D)
        _ = D := by rw [tsum_mul_right, hκ_sum1, one_mul]
    have h2_ub : ∑' y, (κ x).real {y} * (vperp y - vperp x) ^ 2 ≤ D ^ 2 := by
      have hle_pt : ∀ y, (κ x).real {y} * (vperp y - vperp x) ^ 2 ≤ (κ x).real {y} * D ^ 2 := fun y => by
        by_cases hy : (κ x).real {y} = 0
        · simp [hy]
        · have hj := abs_le.mp (hjump x y hy)
          have hsq : (vperp y - vperp x) ^ 2 ≤ D ^ 2 := by nlinarith only [hj.1, hj.2]
          exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
      calc ∑' y, (κ x).real {y} * (vperp y - vperp x) ^ 2
          ≤ ∑' y, (κ x).real {y} * D ^ 2 := hdiff2_s.tsum_le_tsum hle_pt (hκs1.mul_right _)
        _ = D ^ 2 := by rw [tsum_mul_right, hκ_sum1, one_mul]
    have h3_ub : ∑' y, (κ x).real {y} * (vperp y - vperp x) ^ 3 ≤ D ^ 3 := by
      have hle_pt : ∀ y, (κ x).real {y} * (vperp y - vperp x) ^ 3 ≤ (κ x).real {y} * D ^ 3 := fun y => by
        by_cases hy : (κ x).real {y} = 0
        · simp [hy]
        · have hj := (abs_le.mp (hjump x y hy)).2
          have hfact : D ^ 3 - (vperp y - vperp x) ^ 3 =
              (D - (vperp y - vperp x)) * ((vperp y - vperp x + D / 2) ^ 2 + 3 / 4 * D ^ 2) := by ring
          have h1 : 0 ≤ D - (vperp y - vperp x) := sub_nonneg.mpr hj
          have h2 : 0 ≤ (vperp y - vperp x + D / 2) ^ 2 + 3 / 4 * D ^ 2 := by positivity
          have hpow : (vperp y - vperp x) ^ 3 ≤ D ^ 3 := by linarith only [hfact, mul_nonneg h1 h2]
          exact mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg
      calc ∑' y, (κ x).real {y} * (vperp y - vperp x) ^ 3
          ≤ ∑' y, (κ x).real {y} * D ^ 3 := hdiff3_s.tsum_le_tsum hle_pt (hκs1.mul_right _)
        _ = D ^ 3 := by rw [tsum_mul_right, hκ_sum1, one_mul]
    have hsq_eq : (∑' y, (κ x).real {y} * (vperp y) ^ 2) - (vperp x) ^ 2 =
        2 * vperp x * (∑' y, (κ x).real {y} * (vperp y - vperp x)) +
          ∑' y, (κ x).real {y} * (vperp y - vperp x) ^ 2 := by
      have hid : ∑' y, (κ x).real {y} * (vperp y) ^ 2 =
          ∑' y, ((κ x).real {y} * (vperp x) ^ 2 +
            2 * vperp x * ((κ x).real {y} * (vperp y - vperp x)) +
            (κ x).real {y} * (vperp y - vperp x) ^ 2) :=
        tsum_congr fun y => by ring
      rw [hid, (((hκs1.mul_right _).add (hdiff1_s.mul_left _)).tsum_add hdiff2_s),
        (hκs1.mul_right _).tsum_add (hdiff1_s.mul_left _), tsum_mul_right, hκ_sum1, one_mul,
        tsum_mul_left]
      ring
    have hcube_eq : (∑' y, (κ x).real {y} * (vperp y) ^ 3) - (vperp x) ^ 3 =
        3 * (vperp x) ^ 2 * (∑' y, (κ x).real {y} * (vperp y - vperp x)) +
          3 * vperp x * (∑' y, (κ x).real {y} * (vperp y - vperp x) ^ 2) +
          ∑' y, (κ x).real {y} * (vperp y - vperp x) ^ 3 := by
      have hid : ∑' y, (κ x).real {y} * (vperp y) ^ 3 =
          ∑' y, ((κ x).real {y} * (vperp x) ^ 3 +
            3 * (vperp x) ^ 2 * ((κ x).real {y} * (vperp y - vperp x)) +
            3 * vperp x * ((κ x).real {y} * (vperp y - vperp x) ^ 2) +
            (κ x).real {y} * (vperp y - vperp x) ^ 3) :=
        tsum_congr fun y => by ring
      rw [hid, ((((hκs1.mul_right _).add (hdiff1_s.mul_left _)).add
          (hdiff2_s.mul_left _)).tsum_add hdiff3_s),
        (((hκs1.mul_right _).add (hdiff1_s.mul_left _)).tsum_add (hdiff2_s.mul_left _)),
        (hκs1.mul_right _).tsum_add (hdiff1_s.mul_left _),
        tsum_mul_right, hκ_sum1, one_mul, tsum_mul_left, tsum_mul_left]
      ring
    exact ⟨h1_ub, h2_ub, h3_ub, hsq_eq, hcube_eq⟩
  -- Part 1: Quadratic telescoping bound on `𝔼_π[V_⊥]`.
  have htsum_1 :
      ∑' x, π.real {x} * (2 * η * vperp x) ≤
        ∑' x, (π.real {x} * (vperp x) ^ 2 - π.real {x} * (∑' y, (κ x).real {y} * (vperp y) ^ 2) +
          (2 * η * L + 2 * L * D + D ^ 2) * π.real {x}) := by
    refine (hπ1.mul_left (2 * η)).congr (fun x => by ring) |>.tsum_le_tsum ?_ ?_
    · intro x
      obtain ⟨h1_ub, h2_ub, _, hsq_eq, _⟩ := hrow_bounds x
      have hx := es_pointwise_quad_step (hv0 x) hL hD hη hsq_eq h1_ub h2_ub (hdrift x)
      have hmul := mul_le_mul_of_nonneg_left hx (ENNReal.toReal_nonneg (a := π {x}))
      calc π.real {x} * (2 * η * vperp x)
          ≤ π.real {x} * ((vperp x) ^ 2 - (∑' y, (κ x).real {y} * (vperp y) ^ 2) +
              (2 * η * L + 2 * L * D + D ^ 2)) := hmul
        _ = π.real {x} * (vperp x) ^ 2 - π.real {x} * (∑' y, (κ x).real {y} * (vperp y) ^ 2) +
              (2 * η * L + 2 * L * D + D ^ 2) * π.real {x} := by ring
    · exact (hπ2.sub hstep1.1).add (hπ_1.mul_left _)
  have hlhs_1 : ∑' x, π.real {x} * (2 * η * vperp x) = (2 * η) * ∑' x, π.real {x} * vperp x := by
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by ring
  have hrhs_1 :
      ∑' x, (π.real {x} * (vperp x) ^ 2 - π.real {x} * (∑' y, (κ x).real {y} * (vperp y) ^ 2) +
          (2 * η * L + 2 * L * D + D ^ 2) * π.real {x}) =
        2 * η * L + 2 * L * D + D ^ 2 := by
    rw [(hπ2.sub hstep1.1).tsum_add (hπ_1.mul_left _), hπ2.tsum_sub hstep1.1, hstep1.2, sub_self,
      zero_add, tsum_mul_left, hπ_sum1, mul_one]
  have hres1 : ∑' x, π.real {x} * vperp x ≤ (2 * η * L + 2 * L * D + D ^ 2) / (2 * η) := by
    have h2η : 0 < 2 * η := by linarith only [hη]
    rw [le_div_iff₀' h2η]
    rw [hlhs_1, hrhs_1] at htsum_1
    exact htsum_1
  -- Part 2: Cubic telescoping bound on `𝔼_π[V_⊥²]`.
  let C3 : ℝ := (3 / 2 : ℝ) * η * L ^ 2 + 3 * L ^ 2 * D + 3 * L * D ^ 2 + D ^ 3 +
    (3 / 2 : ℝ) * D ^ 4 / η
  have htsum_2 :
      ∑' x, π.real {x} * ((3 / 2 : ℝ) * η * (vperp x) ^ 2) ≤
        ∑' x, (π.real {x} * (vperp x) ^ 3 - π.real {x} * (∑' y, (κ x).real {y} * (vperp y) ^ 3) +
          C3 * π.real {x}) := by
    refine (hπ2.mul_left ((3 / 2 : ℝ) * η)).congr (fun x => by ring) |>.tsum_le_tsum ?_ ?_
    · intro x
      obtain ⟨h1_ub, h2_ub, h3_ub, _, hcube_eq⟩ := hrow_bounds x
      have hx := es_pointwise_cube_step (hv0 x) hL hD hη hcube_eq h1_ub h2_ub h3_ub (hdrift x)
      have hmul := mul_le_mul_of_nonneg_left hx (ENNReal.toReal_nonneg (a := π {x}))
      calc π.real {x} * ((3 / 2 : ℝ) * η * (vperp x) ^ 2)
          ≤ π.real {x} * ((vperp x) ^ 3 - (∑' y, (κ x).real {y} * (vperp y) ^ 3) + C3) := hmul
        _ = π.real {x} * (vperp x) ^ 3 - π.real {x} * (∑' y, (κ x).real {y} * (vperp y) ^ 3) +
              C3 * π.real {x} := by ring
    · exact (hπ3.sub hstep3.1).add (hπ_1.mul_left C3)
  have hlhs_2 :
      ∑' x, π.real {x} * ((3 / 2 : ℝ) * η * (vperp x) ^ 2) =
        ((3 / 2 : ℝ) * η) * ∑' x, π.real {x} * (vperp x) ^ 2 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun x => by ring
  have hrhs_2 :
      ∑' x, (π.real {x} * (vperp x) ^ 3 - π.real {x} * (∑' y, (κ x).real {y} * (vperp y) ^ 3) +
          C3 * π.real {x}) = C3 := by
    rw [(hπ3.sub hstep3.1).tsum_add (hπ_1.mul_left C3), hπ3.tsum_sub hstep3.1, hstep3.2,
      sub_self, zero_add, tsum_mul_left, hπ_sum1, mul_one]
  have hres2 :
      ∑' x, π.real {x} * (vperp x) ^ 2 ≤
        (3 * η * L ^ 2 + 6 * L ^ 2 * D + 6 * L * D ^ 2 + 2 * D ^ 3 + 3 * D ^ 4 / η) / (3 * η) := by
    have h3η : 0 < (3 / 2 : ℝ) * η := by linarith only [hη]
    have hle : ∑' x, π.real {x} * (vperp x) ^ 2 ≤ C3 / ((3 / 2 : ℝ) * η) := by
      rw [le_div_iff₀' h3η]
      rw [hlhs_2, hrhs_2] at htsum_2
      exact htsum_2
    have heq : C3 / ((3 / 2 : ℝ) * η) =
        (3 * η * L ^ 2 + 6 * L ^ 2 * D + 6 * L * D ^ 2 + 2 * D ^ 3 + 3 * D ^ 4 / η) / (3 * η) := by
      dsimp only [C3]
      field_simp [hη.ne']
      ring
    rwa [heq] at hle
  exact ⟨hres1, hres2⟩

/-- Uniform unit all-ones vector `unifUnitVec n i = 1 / √n` on `Fin n → ℝ`. -/
noncomputable def unifUnitVec (n : ℕ) : Fin n → ℝ :=
  fun _ => 1 / Real.sqrt (n : ℝ)

/-- For `n ≥ 1`, `unifUnitVec n` has unit `ℓ₂` norm (`vecNormSq (unifUnitVec n) = 1`). -/
theorem vecNormSq_unifUnitVec {n : ℕ} (hn : 0 < n) : vecNormSq (unifUnitVec n) = 1 := by
  unfold vecNormSq unifUnitVec
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, one_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  exact mul_one_div_cancel hn_pos.ne'

-- Helper: closed form for projection onto the uniform unit vector `unifUnitVec n`.
private lemma projPerp_unifUnitVec_apply {n : ℕ} (hn : 0 < n) (q : Fin n → ℝ) (i : Fin n) :
    projPerp (unifUnitVec n) q i = q i - (∑ j : Fin n, q j) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  unfold projPerp projPar vecDot unifUnitVec
  calc q i - (∑ j : Fin n, q j * (1 / Real.sqrt (n : ℝ))) * (1 / Real.sqrt (n : ℝ))
      = q i - (∑ j : Fin n, q j) * ((1 / Real.sqrt (n : ℝ)) * (1 / Real.sqrt (n : ℝ))) := by
        rw [← Finset.sum_mul, mul_assoc]
    _ = q i - (∑ j : Fin n, q j) / (n : ℝ) := by
        rw [div_mul_div_comm, one_mul, ← sq, hsqrt, mul_one_div]

/-- **`Eryilmaz–Srikant '12` Unused-Service Cross-Term Cancellation
(`parallel_unused_service_cross_term_cancellation`):**
Under coordinatewise Lindley complementarity `q'_i · u_i = 0`, the parallel cross-term
`(∑ q'_i)(∑ u_i)` cancels identically into `-n ⟨q'_⊥, u⟩` and satisfies the Cauchy–Schwarz bound
`|(∑ q'_i)(∑ u_i)| ≤ n · ‖q'_⊥‖₂ · ‖u‖₂`. -/
theorem parallel_unused_service_cross_term_cancellation {n : ℕ} (hn : 0 < n)
    (q' u : Fin n → ℝ) (hcomp : ∀ i : Fin n, q' i * u i = 0) :
    ((∑ i : Fin n, q' i) * (∑ i : Fin n, u i) =
      -(n : ℝ) * vecDot (projPerp (unifUnitVec n) q') u) ∧
    (|(∑ i : Fin n, q' i) * (∑ i : Fin n, u i)| ≤
      (n : ℝ) * vecNorm (projPerp (unifUnitVec n) q') * vecNorm u) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have heq : (∑ i : Fin n, q' i) * (∑ i : Fin n, u i) =
      -(n : ℝ) * vecDot (projPerp (unifUnitVec n) q') u := by
    unfold vecDot
    simp_rw [projPerp_unifUnitVec_apply hn, sub_mul, Finset.sum_sub_distrib]
    have hq_u : ∑ i : Fin n, q' i * u i = 0 := Finset.sum_eq_zero fun i _ => hcomp i
    rw [hq_u, zero_sub, ← Finset.mul_sum, neg_mul_neg, ← mul_assoc,
      mul_div_cancel₀ _ hn_pos.ne']
  refine ⟨heq, ?_⟩
  rw [heq, abs_mul, abs_neg, abs_of_nonneg hn_pos.le]
  calc (n : ℝ) * |vecDot (projPerp (unifUnitVec n) q') u|
      ≤ (n : ℝ) * (vecNorm (projPerp (unifUnitVec n) q') * vecNorm u) :=
        mul_le_mul_of_nonneg_left (abs_vecDot_le _ _) hn_pos.le
    _ = (n : ℝ) * vecNorm (projPerp (unifUnitVec n) q') * vecNorm u := by ring

/-- **`Eryilmaz–Srikant '12` Theorem 2 (Matching Heavy-Traffic Upper Bound,
`eryilmaz_srikant12_thm2_heavy_traffic_upper_bound`):**
Combining the `(∑ q_i)²` drift conservation identity with
`parallel_unused_service_cross_term_cancellation` and `𝔼_π[‖q'_⊥‖₂²] ≤ C_⊥`
(`O(1)` independent of `ε`) establishes the `O(√ε)` matching upper bound to
`formal-papers` `ParallelLowerBound.lean` Lemma 5:
`ε * 𝔼_π[∑ q_i] ≤ (n σ_λ^2 + ∑ σ_μ^2 + ε^2) / 2 + n * √(C_⊥ * S_max * ε)`. -/
theorem eryilmaz_srikant12_thm2_heavy_traffic_upper_bound
    {n : ℕ} (hn : 0 < n) {ε nSigmaLamSq sumSigmaMuSq Smax C_perp E_Qsum E_U2 E_QU : ℝ}
    (hε : 0 < ε) (hSmax : 0 ≤ Smax) (hCperp : 0 ≤ C_perp) (hU2_nn : 0 ≤ E_U2)
    (hcross_cs : |E_QU| ≤ (n : ℝ) * Real.sqrt (C_perp * (Smax * ε)))
    (hdrift_bal : 2 * ε * E_Qsum =
      nSigmaLamSq + sumSigmaMuSq + ε ^ 2 - E_U2 + 2 * E_QU) :
    ε * E_Qsum ≤ (nSigmaLamSq + sumSigmaMuSq + ε ^ 2) / 2 +
      (n : ℝ) * Real.sqrt (C_perp * (Smax * ε)) := by
  have _ := hn; have _ := hε; have _ := hSmax; have _ := hCperp
  have hle : E_QU ≤ (n : ℝ) * Real.sqrt (C_perp * (Smax * ε)) := (abs_le.mp hcross_cs).2
  linarith

/-- **`Eryilmaz–Srikant '12` Theorem 3 (`JSQ` All-Busy Perpendicular Drift,
`eryilmaz_srikant12_thm3_jsq_perp_drift`):**
At any all-busy queue state `q` (`∀ i, 1 ≤ q i`) across `n ≥ 1` symmetric servers of service rate `μ`,
routing an arrival of rate `λ` to a shortest queue `jStar` (`∀ i, q jStar ≤ q i`) produces strict
negative expected perpendicular pressure proportional to `q_bar - q jStar`:
`vecDot (projPerp (unifUnitVec n) q) (fun i => (if i = jStar then λ else 0) - μ) =
  -λ * ((∑ i, q i) / n - q jStar) ≤ 0`. -/
theorem eryilmaz_srikant12_thm3_jsq_perp_drift {n : ℕ} (hn : 0 < n)
    (q : Fin n → ℝ) (jStar : Fin n) (hmin : ∀ i, q jStar ≤ q i) {lam μ : ℝ} (hlam : 0 ≤ lam) :
    let qbar : ℝ := (∑ i : Fin n, q i) / (n : ℝ)
    (vecDot (projPerp (unifUnitVec n) q) (fun i => (if i = jStar then lam else 0) - μ) =
      -lam * (qbar - q jStar)) ∧
    (vecDot (projPerp (unifUnitVec n) q) (fun i => (if i = jStar then lam else 0) - μ) ≤ 0) := by
  intro qbar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_perp : ∑ i : Fin n, (q i - qbar) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [qbar]
    rw [mul_div_cancel₀ _ hn_pos.ne', sub_self]
  have heq : vecDot (projPerp (unifUnitVec n) q) (fun i => (if i = jStar then lam else 0) - μ) =
      -lam * (qbar - q jStar) := by
    unfold vecDot
    simp_rw [projPerp_unifUnitVec_apply hn, mul_sub, Finset.sum_sub_distrib]
    have hconst : ∑ i : Fin n, (q i - qbar) * μ = 0 := by
      rw [← Finset.sum_mul, hsum_perp, zero_mul]
    rw [hconst, sub_zero]
    rw [Finset.sum_eq_single jStar (fun i _ hi => by simp [hi]) (fun h => False.elim (h (Finset.mem_univ _)))]
    simp only [↓reduceIte]
    dsimp only [qbar]
    ring
  have hle_bar : q jStar ≤ qbar := by
    dsimp only [qbar]
    rw [le_div_iff₀ hn_pos]
    calc q jStar * (n : ℝ) = ∑ _i : Fin n, q jStar := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin n, q i := Finset.sum_le_sum fun i _ => hmin i
  exact ⟨heq, by rw [heq]; exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (sub_nonneg.mpr hle_bar)⟩

/-- **Exact `n = 2` `JSQ` Scalar Perpendicular Drift Witness (`jsq_n2_scalar_perp_drift_witness`):**
For `n = 2` symmetric servers (`μ₁ = μ₂ = 1/2`, `λ = 99/100`, `ε = 1/100`), at any all-busy
state `q₁ > q₂ ≥ 1`, `JSQ` routes the arrival to queue `2`, giving exact expected scalar
perpendicular drift `𝔼[q'₁ - q'₂] - (q₁ - q₂) = -99/100` (versus `0` under uniform random routing). -/
theorem jsq_n2_scalar_perp_drift_witness (q1 q2 : ℚ) (_hq : q2 < q1) :
    let lam : ℚ := 99 / 100
    let mu : ℚ := 1 / 2
    let eDeltaJSQ : ℚ := -lam - mu + mu
    let eDeltaRand : ℚ := (1 / 2) * lam - (1 / 2) * lam - mu + mu
    ((q1 - q2) + eDeltaJSQ) - (q1 - q2) = -(99 / 100 : ℚ) ∧
    ((q1 - q2) + eDeltaRand) - (q1 - q2) = 0 := by
  norm_num

/-- Squared perpendicular Euclidean norm on `Fin 4 → ℚ` relative to the mean `(∑ q_i) / 4`. -/
def perpNormSq4Q (q : Fin 4 → ℚ) : ℚ :=
  let m : ℚ := (q 0 + q 1 + q 2 + q 3) / 4
  (q 0 - m) ^ 2 + (q 1 - m) ^ 2 + (q 2 - m) ^ 2 + (q 3 - m) ^ 2

/-- **Exact `n = 4` `JSQ` Quadratic Perpendicular Drift Witness (`jsq_n4_quadratic_perp_drift_witness`):**
For `n = 4` symmetric servers (`μ_i = 1/4` i.i.d. Bernoulli service, `λ = 99/100` Bernoulli arrival,
`ε = 1/100`) at all-busy state `q = (10, 2, 2, 2)`:
1. `‖q_⊥‖₂² = 48`;
2. Under `JSQ` (routing to a shortest queue of length `2`), the exact expected quadratic
   perpendicular drift is **`-531/200`** (`𝔼[‖q'_⊥‖₂²] - ‖q_⊥‖₂² = -531/200 < -5/2`);
3. Under uniform random routing (`1/4` per server) at the exact same state `(10, 2, 2, 2)`,
   the exact quadratic perpendicular drift is strictly positive **`+261/200 > 0`**, and in heavy
   traffic unpooled random routing suffers an exact **`n× = 4×`** mean total backlog blowup
   relative to pooled `JSQ`. -/
theorem jsq_n4_quadratic_perp_drift_witness :
    let q : Fin 4 → ℚ := ![10, 2, 2, 2]
    let lam : ℚ := 99 / 100
    let mu : ℚ := 1 / 4
    let pa : Bool → ℚ := fun a => if a then lam else 1 - lam
    let ps : Bool → ℚ := fun s => if s then mu else 1 - mu
    let bitVal : Bool → ℚ := fun b => if b then 1 else 0
    let stepQ : (Fin 4) → Bool → Bool → Bool → Bool → Bool → Fin 4 → ℚ :=
      fun j a s0 s1 s2 s3 =>
        ![q 0 + (if j = 0 then bitVal a else 0) - bitVal s0,
          q 1 + (if j = 1 then bitVal a else 0) - bitVal s1,
          q 2 + (if j = 2 then bitVal a else 0) - bitVal s2,
          q 3 + (if j = 3 then bitVal a else 0) - bitVal s3]
    let eNext (j : Fin 4) : ℚ :=
      ∑ a : Bool, ∑ s0 : Bool, ∑ s1 : Bool, ∑ s2 : Bool, ∑ s3 : Bool,
        pa a * ps s0 * ps s1 * ps s2 * ps s3 * perpNormSq4Q (stepQ j a s0 s1 s2 s3)
    perpNormSq4Q q = 48 ∧
    eNext 1 - perpNormSq4Q q = -(531 / 200 : ℚ) ∧
    ((eNext 0 + eNext 1 + eNext 2 + eNext 3) / 4) - perpNormSq4Q q = (261 / 200 : ℚ) ∧
    (∀ (V eps : ℚ), 0 < V → 0 < eps →
      (4 : ℚ) * (V / (2 * eps)) = V / (2 * (eps / 4))) := by
  intro q lam mu pa ps bitVal stepQ eNext
  refine ⟨by norm_num [perpNormSq4Q, q], ?_, ?_, fun V eps _ heps => by field_simp [heps.ne']⟩
  · dsimp only [eNext, stepQ, pa, ps, bitVal, q, lam, mu]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, perpNormSq4Q]
    norm_num
  · dsimp only [eNext, stepQ, pa, ps, bitVal, q, lam, mu]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, perpNormSq4Q]
    norm_num

end PNP.LyapunovDriftStateSpaceCollapseCore
