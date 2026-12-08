/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BertsekasAsyncBoxConvergenceCore
import PNP.ChazanMirankerChaoticSpectralCore
import PNP.Scott76FixedPointAndRetractTheorem
import PNP.AsyncConsensusFLP85Atlas
import PNP.CondonSSGStoppingContractionCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Frommer–Szyld (2000) Multisplittings, EKN (1992) Paracontractions, and Fixed-Point Atlas

This module completes the asynchronous fixed-point theory across Modules 1–3 and bridges it with
live domain-theoretic fixed points, asynchronous consensus impossibility, stochastic-game Bellman
contractions, and the repository's four P vs NP complexity barriers:

1. **Frommer–Szyld (2000) Asynchronous Multisplitting Convergence (`Section 1`,
   `doi:10.1016/s0377-0427(00)00409-x`):**
   - Defines linear matrix multisplittings `Multisplitting n p A` (`A = M l - N l`, `IsUnit (M l)`,
     nonnegative diagonal weighting matrices `E l = diag(weight l)` with `∑ l, weight l i = 1`)
     and totally asynchronous processor-delayed multisplitting executions
     `AsyncMultisplittingSchedule n p` / `asyncMultisplittingIter`.
   - Proves **common Perron-weight asynchronous convergence**
     (`frommerSzyld00_common_weight_async_convergence`): whenever every local splitting
     `B_l = (M l)⁻¹ N l` satisfies `(|B_l| *ᵥ v) i ≤ γ * v i` for a common `v > 0` and `γ < 1`,
     every totally asynchronous multisplitting execution converges geometrically to the unique
     solution `xStar` of `A *ᵥ x = b`.
   - Proves **weak regular `M`-matrix multisplitting convergence**
     (`frommerSzyld00_weak_regular_m_matrix_convergence`): whenever `A *ᵥ v > 0` for some `v > 0`
     and every splitting is weak regular (`(M l)⁻¹ ≥ 0`, `(M l)⁻¹ N l ≥ 0`), a common weighted
     max-norm contraction rate `γ < 1` exists automatically, guaranteeing convergence under all
     totally asynchronous schedules.
   - Proves **generalized diagonally dominant (`H`-matrix) Jacobi-multisplitting convergence**
     (`frommerSzyld00_h_matrix_jacobi_convergence`).

2. **Elsner–Koltracht–Neumann (1992) Nonlinear Paracontractions (`Section 2`,
   `doi:10.1007/bf01396232`):**
   - Defines continuous nonlinear paracontractions `IsParacontraction T` and sequential pool
     iterations `seqPoolIter`.
   - Proves **EKN (1992) Theorem 1 (`ekn92_sequential_paracontraction_pool_convergence`):**
     any finite pool of paracontracting operators with a nonempty (possibly infinite / non-unique)
     common fixed-point set converges to a common fixed point under every infinitely-often control
     sequence.
   - Proves **EKN (1992) Unbounded-Delay Totally Asynchronous Nonlinear Paracontraction Convergence
     (`ekn92_totally_async_nonlinear_paracontraction_convergence`):** via the compact gauge
     `φ(r) = sSup {‖F y - x*‖_v | ‖y - x*‖_v ≤ r} < r` and Bertsekas nested boxes `X(k)`, every
     strictly paracontracting operator converges under all discrete and continuous-time totally
     asynchronous schedules.
   - Exhibits two sharp separation witnesses:
     * `ekn92_non_contractive_paracontraction_witness`: `F(x) = (1 / (1 + ‖x‖)) • x` is a strict
       paracontraction converging under all totally asynchronous schedules despite failing every
       Banach contraction constant `γ < 1` (`F'(0) = 1`).
     * `ekn92_nonunique_averaging_pool_witness`: alternating pairwise averaging on `ℝ²` has a full
       continuum line of fixed points `{(c, c)}` yet converges sequentially to a common fixed point
       under every infinitely-often schedule.

3. **Live Fixed-Point, Distributed, Stochastic-Game & Four-Barrier Bridges (`Section 3`):**
   - **Condon SSG Asynchronous Value Iteration (`condon_ssg_totally_asynchronous_value_iteration_converges`):**
     Bridges `PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR_contractingWith` directly
     into totally asynchronous discrete and continuous-time value iteration for `0 < β ≤ 1`,
     contrasted with `unperturbed_beta_zero_continuum_guard` (`β = 0`).
   - **Fixed-Point & Distributed Atlas Bridge (`async_fixed_point_vs_scott76_flp85_condon_bridge`):**
     Unifies Modules 1–3 with live `PNP.Scott76FixedPointAndRetractTheorem` (`fixPomega_is_fixed`,
     `fixPomega_le_of_prefix`, `fixPomega_least`, `recNatFunDomain_unfold`,
     `recNatFunDomain_isRetract`), live `PNP.AsyncConsensusFLP85Atlas`
     (`flp_1985_grand_atlas_synthesis`), and live `PNP.CondonSSGStoppingContractionCore`.
   - **Peano-Free Unconditional Four-Barrier Atlas (`async_iteration_and_peano_free_barriers_atlas`)**
     and **Isolated Peano-Consistency Capstone (`async_iteration_and_four_barriers_peano_capstone`)**.
-/

set_option autoImplicit false

namespace PNP.FrommerSzyldMultisplittingAsyncAtlas

open Filter Topology
open PNP.BertsekasAsyncBoxConvergenceCore
open PNP.ChazanMirankerChaoticSpectralCore
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal ENNReal

/-! ## Section 1: Frommer–Szyld (2000) Asynchronous Multisplitting Convergence -/

section FrommerSzyld00

/-- **Matrix Multisplitting (`Multisplitting`):**
A `p`-way splitting of `A : Matrix (Fin n) (Fin n) ℝ` into `A = M l - N l` (`l : Fin p`) with
invertible `M l` and nonnegative diagonal weighting vectors `weight l` summing to `1` at every
coordinate (`∑ l, E l = I`). -/
structure Multisplitting (n p : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) where
  -- Left splitting factors `M_l`.
  M : Fin p → Matrix (Fin n) (Fin n) ℝ
  -- Right splitting factors `N_l`.
  N : Fin p → Matrix (Fin n) (Fin n) ℝ
  -- Diagonal weighting entries `(E_l)_{ii} = weight l i`.
  weight : Fin p → Fin n → ℝ
  -- Splitting identity `A = M_l - N_l` for each processor `l`.
  split_eq : ∀ l : Fin p, A = M l - N l
  -- Invertibility of each splitting matrix `M_l`.
  M_unit : ∀ l : Fin p, IsUnit (M l)
  -- Nonnegativity of all diagonal weighting entries.
  weight_nonneg : ∀ (l : Fin p) (i : Fin n), 0 ≤ weight l i
  -- Partition of unity: `∑_l (E_l)_{ii} = 1` for every coordinate `i`.
  weight_sum_one : ∀ i : Fin n, ∑ l : Fin p, weight l i = 1

/-- Local iteration matrix `B_l = M_l⁻¹ N_l` for processor `l` of a multisplitting. -/
noncomputable def localIterMat {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ms : Multisplitting n p A) (l : Fin p) : Matrix (Fin n) (Fin n) ℝ :=
  (ms.M l)⁻¹ * ms.N l

/-- Combined synchronous multisplitting iteration matrix `H = ∑_l E_l M_l⁻¹ N_l`. -/
noncomputable def multisplittingIterMat {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ms : Multisplitting n p A) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ l : Fin p, Matrix.diagonal (ms.weight l) * localIterMat ms l

/-- Local affine splitting map `T_l(x) = M_l⁻¹ (N_l x + b)` for processor `l`. -/
noncomputable def localSplitOp {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ms : Multisplitting n p A) (b : Fin n → ℝ) (l : Fin p) (x : Fin n → ℝ) : Fin n → ℝ :=
  (ms.M l)⁻¹ *ᵥ (ms.N l *ᵥ x + b)

/-- Every solution `A *ᵥ xStar = b` is a common fixed point of every local splitting operator
`localSplitOp ms b l`. -/
theorem localSplitOp_fixed_of_solution {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ms : Multisplitting n p A) {b xStar : Fin n → ℝ} (hsol : A *ᵥ xStar = b) (l : Fin p) :
    localSplitOp ms b l xStar = xStar := by
  dsimp [localSplitOp]
  have hMN : ms.N l *ᵥ xStar + b = ms.M l *ᵥ xStar := by
    have h1 := ms.split_eq l
    have h2 : (ms.M l - ms.N l) *ᵥ xStar = b := h1 ▸ hsol
    rw [Matrix.sub_mulVec] at h2
    ext i
    have hi := congrFun h2 i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢
    linarith
  rw [hMN, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul (ms.M l) ((Matrix.isUnit_iff_isUnit_det _).mp (ms.M_unit l)),
    Matrix.one_mulVec]

/-- Error propagation identity for each local splitting:
`localSplitOp ms b l x - xStar = localIterMat ms l *ᵥ (x - xStar)`. -/
theorem localSplitOp_sub_solution {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ms : Multisplitting n p A) {b xStar : Fin n → ℝ} (hsol : A *ᵥ xStar = b) (l : Fin p)
    (x : Fin n → ℝ) :
    localSplitOp ms b l x - xStar = localIterMat ms l *ᵥ (x - xStar) := by
  conv_lhs => rw [← localSplitOp_fixed_of_solution ms hsol l]
  dsimp [localSplitOp, localIterMat]
  rw [← Matrix.mulVec_sub, add_sub_add_right_eq_sub, ← Matrix.mulVec_sub, Matrix.mulVec_mulVec]

/-- Totally asynchronous processor-delayed multisplitting schedule:
each processor `l : Fin p` computing coordinate `i` at step `t` reads coordinate `j` from causal
timestamp `src t l i j ≤ t`. -/
structure AsyncMultisplittingSchedule (n p : ℕ) where
  -- Coordinates updated at step `t`.
  upd : ℕ → Finset (Fin n)
  -- Processor-specific causal source timestamp `src t l i j ≤ t`.
  src : ℕ → Fin p → Fin n → Fin n → ℕ
  -- Causality: reads come from present or past steps.
  causal : ∀ t l i j, src t l i j ≤ t
  -- Every coordinate is updated infinitely often.
  infinitely_often : ∀ i N, ∃ t ≥ N, i ∈ upd t
  -- Every processor's read timestamps tend to infinity.
  obsolescence : ∀ l i j M, ∃ T, ∀ t ≥ T, M ≤ src t l i j

/-- Totally asynchronous multisplitting iterate sequence `x : ℕ → Fin n → ℝ`:
at step `t`, each updated coordinate `i ∈ sched.upd t` combines the weighted local splitting
updates `∑ l, weight l i * localSplitOp ms b l (y_{t, l, i}) i` using processor-specific delayed
views `y_{t, l, i} j = x (sched.src t l i j) j`. -/
noncomputable def asyncMultisplittingIter {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ms : Multisplitting n p A) (b : Fin n → ℝ) (sched : AsyncMultisplittingSchedule n p)
    (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | t + 1 => fun i =>
    if i ∈ sched.upd t then
      ∑ l : Fin p, ms.weight l i *
        localSplitOp ms b l (fun j => asyncMultisplittingIter ms b sched x₀ (sched.src t l i j) j) i
    else
      asyncMultisplittingIter ms b sched x₀ t i
termination_by t => t
decreasing_by
  · exact Nat.lt_succ_of_le (sched.causal t l i j)
  · exact Nat.lt_succ_self t

/-- **Frommer–Szyld (2000) Common Weighted Max-Norm Asynchronous Multisplitting Convergence
(`frommerSzyld00_common_weight_async_convergence`):**
If `A *ᵥ xStar = b` and every local splitting `B_l = M_l⁻¹ N_l` satisfies
`(|B_l| *ᵥ v) i ≤ γ * v i` for a common positive weight vector `v > 0` and `0 ≤ γ < 1`, then:
1. `xStar` is the unique solution of `A *ᵥ x = b` (when `p ≥ 1`);
2. For **every** initial vector `x₀` and **every** totally asynchronous multisplitting schedule
   `sched`, `asyncMultisplittingIter ms b sched x₀` converges to `xStar` with explicit geometric
   stage bound `weightedMaxNorm v (x t - xStar) ≤ γ ^ k * weightedMaxNorm v (x₀ - xStar)`. -/
theorem frommerSzyld00_common_weight_async_convergence {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ms : Multisplitting n p A) (b xStar v : Fin n → ℝ) {γ : ℝ}
    (hsol : A *ᵥ xStar = b) (hv : ∀ i, 0 < v i) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hbound : ∀ (l : Fin p) (i : Fin n), (absMat (localIterMat ms l) *ᵥ v) i ≤ γ * v i) :
    (∀ y, A *ᵥ y = b → y = xStar) ∧
    ∀ (x₀ : Fin n → ℝ) (sched : AsyncMultisplittingSchedule n p),
      Tendsto (asyncMultisplittingIter ms b sched x₀) atTop (nhds xStar) ∧
      ∃ stage : ℕ → ℕ, stage 0 = 0 ∧ StrictMono stage ∧
        ∀ k t, stage k ≤ t →
          weightedMaxNorm v (asyncMultisplittingIter ms b sched x₀ t - xStar) ≤
            γ ^ k * weightedMaxNorm v (x₀ - xStar) := by
  have huniq : ∀ y, A *ᵥ y = b → y = xStar := by
    intro y hy
    by_cases hp : p = 0
    · subst hp
      ext i
      have h1 := ms.weight_sum_one i
      simp at h1
    · let l0 : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
      have hfix_y := localSplitOp_fixed_of_solution ms hy l0
      have hdiff : y - xStar = localIterMat ms l0 *ᵥ (y - xStar) := by
        have := localSplitOp_sub_solution ms hsol l0 y
        rwa [hfix_y] at this
      have hle : weightedMaxNorm v (y - xStar) ≤ γ * weightedMaxNorm v (y - xStar) := by
        rw [weightedMaxNorm_le_iff hv (mul_nonneg hγ0 (weightedMaxNorm_nonneg v _))]
        intro i
        change |(y - xStar) i| ≤ γ * weightedMaxNorm v (y - xStar) * v i
        conv_lhs => rw [hdiff, Matrix.mulVec, dotProduct]
        calc |∑ j : Fin n, localIterMat ms l0 i j * (y - xStar) j|
            ≤ ∑ j : Fin n, |localIterMat ms l0 i j| * |(y - xStar) j| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
              rw [abs_mul]
          _ ≤ ∑ j : Fin n, |localIterMat ms l0 i j| * (weightedMaxNorm v (y - xStar) * v j) :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (abs_le_weightedMaxNorm_mul hv (y - xStar) j) (abs_nonneg _)
          _ = weightedMaxNorm v (y - xStar) * (absMat (localIterMat ms l0) *ᵥ v) i := by
              rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by dsimp [absMat]; ring
          _ ≤ weightedMaxNorm v (y - xStar) * (γ * v i) :=
              mul_le_mul_of_nonneg_left (hbound l0 i) (weightedMaxNorm_nonneg v _)
          _ = γ * weightedMaxNorm v (y - xStar) * v i := by ring
      have h0 : weightedMaxNorm v (y - xStar) = 0 := by nlinarith [weightedMaxNorm_nonneg v (y - xStar)]
      ext i
      have hi : |y i - xStar i| ≤ 0 := by
        simpa [h0] using abs_le_weightedMaxNorm_mul hv (y - xStar) i
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)
  refine ⟨huniq, fun x₀ sched => ?_⟩
  let C : ℝ := weightedMaxNorm v (x₀ - xStar)
  have hC0 : 0 ≤ C := weightedMaxNorm_nonneg v _
  let x := asyncMultisplittingIter ms b sched x₀
  -- Step contraction for a single weighted multisplitting update at coordinate `i`.
  have hstep_coord : ∀ (k : ℕ) (i : Fin n) (y : Fin p → Fin n → ℝ),
      (∀ l j, |y l j - xStar j| ≤ γ ^ k * C * v j) →
      |(∑ l : Fin p, ms.weight l i * localSplitOp ms b l (y l) i) - xStar i| ≤
        γ ^ (k + 1) * C * v i := by
    intro k i y hy
    have hsum_eq : (∑ l : Fin p, ms.weight l i * localSplitOp ms b l (y l) i) - xStar i =
        ∑ l : Fin p, ms.weight l i * (localSplitOp ms b l (y l) i - xStar i) := by
      have h1 : xStar i = ∑ l : Fin p, ms.weight l i * xStar i := by
        rw [← Finset.sum_mul, ms.weight_sum_one i, one_mul]
      conv_lhs => rw [h1]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [hsum_eq]
    calc |∑ l : Fin p, ms.weight l i * (localSplitOp ms b l (y l) i - xStar i)|
        ≤ ∑ l : Fin p, |ms.weight l i * (localSplitOp ms b l (y l) i - xStar i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ l : Fin p, ms.weight l i * |localSplitOp ms b l (y l) i - xStar i| := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [abs_mul, abs_of_nonneg (ms.weight_nonneg l i)]
      _ ≤ ∑ l : Fin p, ms.weight l i * (γ ^ (k + 1) * C * v i) := by
          refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (ms.weight_nonneg l i)
          have hsub := congrFun (localSplitOp_sub_solution ms hsol l (y l)) i
          simp only [Pi.sub_apply] at hsub
          rw [hsub, Matrix.mulVec, dotProduct]
          calc |∑ j : Fin n, localIterMat ms l i j * (y l j - xStar j)|
              ≤ ∑ j : Fin n, |localIterMat ms l i j| * |y l j - xStar j| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
                rw [abs_mul]
            _ ≤ ∑ j : Fin n, |localIterMat ms l i j| * (γ ^ k * C * v j) :=
                Finset.sum_le_sum fun j _ =>
                  mul_le_mul_of_nonneg_left (hy l j) (abs_nonneg _)
            _ = γ ^ k * C * (absMat (localIterMat ms l) *ᵥ v) i := by
                rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by dsimp [absMat]; ring
            _ ≤ γ ^ k * C * (γ * v i) :=
                mul_le_mul_of_nonneg_left (hbound l i) (mul_nonneg (pow_nonneg hγ0 k) hC0)
            _ = γ ^ (k + 1) * C * v i := by rw [pow_succ']; ring
      _ = γ ^ (k + 1) * C * v i := by
          rw [← Finset.sum_mul, ms.weight_sum_one i, one_mul]
  -- Base stage `k = 0`: `∀ t i, |x t i - xStar i| ≤ C * v i`.
  have hbase : ∀ t i, |x t i - xStar i| ≤ γ ^ 0 * C * v i := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro i
      cases t with
      | zero =>
        dsimp [x]; rw [asyncMultisplittingIter]
        simpa [C] using abs_le_weightedMaxNorm_mul hv (x₀ - xStar) i
      | succ m =>
        dsimp [x]; rw [asyncMultisplittingIter]; dsimp only
        by_cases hi : i ∈ sched.upd m
        · simp only [hi, ↓reduceIte]
          have h1 := hstep_coord 0 i (fun l j => x (sched.src m l i j) j)
            (fun l j => ih (sched.src m l i j) (Nat.lt_succ_of_le (sched.causal m l i j)) j)
          refine le_trans h1 ?_
          have hCv : 0 ≤ C * v i := mul_nonneg hC0 (le_of_lt (hv i))
          simp only [zero_add, pow_zero, pow_one, one_mul]
          nlinarith
        · simp only [hi, ↓reduceIte]
          exact ih m (Nat.lt_succ_self m) i
  -- Inductive stage synchronization step `k → k + 1`.
  have hsync : ∀ k tk : ℕ, (∀ t ≥ tk, ∀ i, |x t i - xStar i| ≤ γ ^ k * C * v i) →
      ∃ tk1 : ℕ, tk < tk1 ∧ ∀ t ≥ tk1, ∀ i, |x t i - xStar i| ≤ γ ^ (k + 1) * C * v i := by
    intro k tk htk
    classical
    have hobs_all : ∀ q : Fin p × Fin n × Fin n, ∃ T, ∀ t ≥ T, tk ≤ sched.src t q.1 q.2.1 q.2.2 :=
      fun q => sched.obsolescence q.1 q.2.1 q.2.2 tk
    choose Tobs hTobs using hobs_all
    let s0 : ℕ := max tk (Finset.univ.sup Tobs)
    have hs0 : ∀ t ≥ s0, ∀ l i j, tk ≤ sched.src t l i j := fun t ht l i j =>
      hTobs (l, i, j) t (le_trans (le_trans (Finset.le_sup (Finset.mem_univ (l, i, j))) (le_max_right _ _)) ht)
    have hupd_ex : ∀ i : Fin n, ∃ ti ≥ s0, i ∈ sched.upd ti := fun i => sched.infinitely_often i s0
    choose t_i ht_i_ge ht_i_mem using hupd_ex
    let tk1 : ℕ := max (tk + 1) (Finset.univ.sup t_i + 1)
    refine ⟨tk1, by omega, fun t ht i => ?_⟩
    have hti_lt : t_i i < t := by
      have hle : t_i i ≤ Finset.univ.sup t_i := Finset.le_sup (Finset.mem_univ i)
      omega
    have hcoord : ∀ r : ℕ, t_i i < r → |x r i - xStar i| ≤ γ ^ (k + 1) * C * v i := by
      intro r hr
      induction r with
      | zero => omega
      | succ m ihm =>
        dsimp [x]; rw [asyncMultisplittingIter]; dsimp only
        by_cases hi : i ∈ sched.upd m
        · simp only [hi, ↓reduceIte]
          have hm_ge : s0 ≤ m := le_trans (ht_i_ge i) (Nat.lt_succ_iff.mp hr)
          exact hstep_coord k i (fun l j => x (sched.src m l i j) j)
            (fun l j => htk _ (hs0 m hm_ge l i j) j)
        · simp only [hi, ↓reduceIte]
          have hm_ne : m ≠ t_i i := fun h => hi (h ▸ ht_i_mem i)
          exact ihm (by omega)
    exact hcoord t hti_lt
  let recStage : ∀ k : ℕ, {t : ℕ // ∀ s ≥ t, ∀ i, |x s i - xStar i| ≤ γ ^ k * C * v i} :=
    Nat.rec ⟨0, fun s _ => hbase s⟩ fun k cur => by
      classical
      have hex := hsync k cur.1 cur.2
      exact ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
  have hstage_mono : StrictMono (fun k => (recStage k).1) :=
    strictMono_nat_of_lt_succ fun k =>
      (Classical.choose_spec (hsync k (recStage k).1 (recStage k).2)).1
  refine ⟨?_, fun k => (recStage k).1, rfl, hstage_mono, fun k t ht =>
    (weightedMaxNorm_le_iff hv (mul_nonneg (pow_nonneg hγ0 k) hC0)).mpr ((recStage k).2 t ht)⟩
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend : Tendsto (fun k : ℕ => γ ^ k * C * v i) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const C).mul_const (v i)
  obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  refine ⟨(recStage K).1, fun t ht => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((recStage K).2 t ht i) hK

/-- Weak regular splitting predicate for a multisplitting: every `M_l⁻¹` and every local iteration
matrix `B_l = M_l⁻¹ N_l` is entrywise nonnegative. -/
def IsWeakRegularMultisplitting {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ms : Multisplitting n p A) : Prop :=
  (∀ (l : Fin p) (i j : Fin n), 0 ≤ (ms.M l)⁻¹ i j) ∧
  (∀ (l : Fin p) (i j : Fin n), 0 ≤ localIterMat ms l i j)

/-- **Frommer–Szyld (2000) Weak Regular `M`-Matrix Asynchronous Multisplitting Convergence
(`frommerSzyld00_weak_regular_m_matrix_convergence`):**
If `ms` is a weak regular multisplitting of `A` and there exists a positive vector `v > 0` with
`A *ᵥ v > 0` (characterizing nonsingular `M`-matrices / positive-cone monotone matrices), then
there exists a common contraction factor `γ ∈ [0, 1)` such that
`(|localIterMat ms l| *ᵥ v) i ≤ γ * v i` for all `l, i`, so every totally asynchronous
multisplitting converges geometrically to the unique solution `xStar` of `A *ᵥ x = b`. -/
theorem frommerSzyld00_weak_regular_m_matrix_convergence {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (ms : Multisplitting n p A) (hwr : IsWeakRegularMultisplitting ms)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i) (hAv : ∀ i, 0 < (A *ᵥ v) i)
    (b xStar : Fin n → ℝ) (hsol : A *ᵥ xStar = b) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ < 1 ∧
      (∀ l i, (absMat (localIterMat ms l) *ᵥ v) i ≤ γ * v i) ∧
      (∀ y, A *ᵥ y = b → y = xStar) ∧
      ∀ (x₀ : Fin n → ℝ) (sched : AsyncMultisplittingSchedule n p),
        Tendsto (asyncMultisplittingIter ms b sched x₀) atTop (nhds xStar) := by
  -- Show `(B_l *ᵥ v) i < v i` strictly for every `(l, i)`.
  have hstrict : ∀ (l : Fin p) (i : Fin n), (localIterMat ms l *ᵥ v) i < v i := by
    intro l i
    have hid : (1 - localIterMat ms l) *ᵥ v = (ms.M l)⁻¹ *ᵥ (A *ᵥ v) := by
      have hAv_eq : A *ᵥ v = ms.M l *ᵥ v - ms.N l *ᵥ v := by
        rw [← Matrix.sub_mulVec, ← ms.split_eq l]
      rw [hAv_eq, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul (ms.M l) ((Matrix.isUnit_iff_isUnit_det _).mp (ms.M_unit l)),
        Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    have hpos_rhs : 0 < ((ms.M l)⁻¹ *ᵥ (A *ᵥ v)) i := by
      -- Since `(ms.M l)⁻¹ * ms.M l = 1`, row `i` of `(ms.M l)⁻¹` cannot be identically zero.
      have hex_nz : ∃ j : Fin n, (ms.M l)⁻¹ i j ≠ 0 := by
        by_contra hall
        push Not at hall
        have h1 := congrFun (congrFun
          (Matrix.nonsing_inv_mul (ms.M l) ((Matrix.isUnit_iff_isUnit_det _).mp (ms.M_unit l))) i) i
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
        have hsum0 : ∑ k : Fin n, (ms.M l)⁻¹ i k * ms.M l k i = 0 :=
          Finset.sum_eq_zero fun k _ => by rw [hall k, zero_mul]
        linarith
      obtain ⟨j0, hj0⟩ := hex_nz
      have hj0_pos : 0 < (ms.M l)⁻¹ i j0 := lt_of_le_of_ne (hwr.1 l i j0) (Ne.symm hj0)
      have hterm_pos : 0 < (ms.M l)⁻¹ i j0 * (A *ᵥ v) j0 := mul_pos hj0_pos (hAv j0)
      rw [Matrix.mulVec, dotProduct]
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (fun j _ => mul_nonneg (hwr.1 l i j) (le_of_lt (hAv j)))
          (Finset.mem_univ j0))
    have hsub := congrFun hid i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hsub
    simp only [Pi.sub_apply] at hsub
    linarith
  let γ : ℝ := Finset.univ.sup' ⟨none, by simp⟩ (fun o : Option (Fin p × Fin n) =>
    match o with | none => 0 | some q => (localIterMat ms q.1 *ᵥ v) q.2 / v q.2)
  have hγ0 : 0 ≤ γ := Finset.le_sup' (f := fun o : Option (Fin p × Fin n) =>
    match o with | none => 0 | some q => (localIterMat ms q.1 *ᵥ v) q.2 / v q.2)
    (Finset.mem_univ none)
  have hγ1 : γ < 1 := by
    refine (Finset.sup'_lt_iff _).mpr fun o _ => ?_
    cases o with
    | none => exact zero_lt_one
    | some q => exact (div_lt_one (hv q.2)).mpr (hstrict q.1 q.2)
  have hbound : ∀ (l : Fin p) (i : Fin n), (absMat (localIterMat ms l) *ᵥ v) i ≤ γ * v i := by
    intro l i
    have habs_eq : (absMat (localIterMat ms l) *ᵥ v) i = (localIterMat ms l *ᵥ v) i := by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [absMat]
      rw [abs_of_nonneg (hwr.2 l i j)]
    rw [habs_eq]
    have hle : (localIterMat ms l *ᵥ v) i / v i ≤ γ :=
      Finset.le_sup' (f := fun o : Option (Fin p × Fin n) =>
        match o with | none => 0 | some q => (localIterMat ms q.1 *ᵥ v) q.2 / v q.2)
        (Finset.mem_univ (some (l, i)))
    exact (div_le_iff₀ (hv i)).mp hle
  obtain ⟨huniq, hconv⟩ :=
    frommerSzyld00_common_weight_async_convergence ms b xStar v hsol hv hγ0 hγ1 hbound
  exact ⟨γ, hγ0, hγ1, hbound, huniq, fun x₀ sched => (hconv x₀ sched).1⟩

/-- **Frommer–Szyld (2000) Generalized Diagonally Dominant (`H`-Matrix) Jacobi Multisplitting
Corollary (`frommerSzyld00_h_matrix_jacobi_convergence`):**
If `A` is a generalized strictly diagonally dominant (`H`-matrix) with positive scaling `v > 0`
(`∑_{j ≠ i} |A i j| * v j < |A i i| * v i`), then its Jacobi splitting `M = diag(A)`,
`N = diag(A) - A` yields `ρ(|M⁻¹ N|) < 1`, so any single- or replicated-processor asynchronous
Jacobi multisplitting converges to the unique solution `xStar` of `A *ᵥ x = b`. -/
theorem frommerSzyld00_h_matrix_jacobi_convergence {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i)
    (hdom : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i, |A i j| * v j < |A i i| * v i)
    (b xStar : Fin n → ℝ) (hsol : A *ᵥ xStar = b) :
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i => A i i)
    let N : Matrix (Fin n) (Fin n) ℝ := D - A
    IsUnit D ∧ spectralRadius ℂ (absMatC (D⁻¹ * N)) < 1 ∧
    ∀ (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n),
      Tendsto (discreteAsyncIter (affineOp (D⁻¹ * N) (D⁻¹ *ᵥ b)) sched x₀) atTop (nhds xStar) := by
  intro D N
  have hdiag_ne : ∀ i : Fin n, A i i ≠ 0 := fun i h0 => by
    have hlt := hdom i
    rw [h0, abs_zero, zero_mul] at hlt
    have hnn : 0 ≤ ∑ j ∈ Finset.univ.erase i, |A i j| * v j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (le_of_lt (hv j))
    linarith
  have hDdet : IsUnit D.det := by
    dsimp [D]
    rw [Matrix.det_diagonal]
    exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ => hdiag_ne i)
  have hDunit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr hDdet
  have hDinv : D⁻¹ = Matrix.diagonal (fun i => (A i i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    dsimp [D]
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · exact mul_inv_cancel₀ (hdiag_ne i)
    · rfl
  have hrow_strict : ∀ i : Fin n, (absMat (D⁻¹ * N) *ᵥ v) i < v i := by
    intro i
    have hdiag_pos : 0 < |A i i| := abs_pos.mpr (hdiag_ne i)
    have hsum_eq : (absMat (D⁻¹ * N) *ᵥ v) i =
        (∑ j ∈ Finset.univ.erase i, |A i j| * v j) / |A i i| := by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hself : absMat (D⁻¹ * N) i i * v i = 0 := by
        dsimp [absMat, N]; rw [hDinv, Matrix.diagonal_mul]
        simp [D]
      rw [hself, zero_add, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      dsimp [absMat, N, D]
      rw [hDinv, Matrix.diagonal_mul, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hji.symm,
        zero_sub, mul_neg, abs_neg, abs_mul, abs_inv]
      ring
    rw [hsum_eq, div_lt_iff₀ hdiag_pos, mul_comm]
    exact hdom i
  let γ : ℝ := Finset.univ.sup' ⟨none, by simp⟩ (fun o : Option (Fin n) =>
    match o with | none => 0 | some i => (absMat (D⁻¹ * N) *ᵥ v) i / v i)
  have hγ0 : 0 ≤ γ := Finset.le_sup' (f := fun o : Option (Fin n) =>
    match o with | none => 0 | some i => (absMat (D⁻¹ * N) *ᵥ v) i / v i) (Finset.mem_univ none)
  have hγ1 : γ < 1 := by
    refine (Finset.sup'_lt_iff _).mpr fun o _ => ?_
    cases o with
    | none => exact zero_lt_one
    | some i => exact (div_lt_one (hv i)).mpr (hrow_strict i)
  have hbound : ∀ i : Fin n, (absMat (D⁻¹ * N) *ᵥ v) i ≤ γ * v i := fun i =>
    (div_le_iff₀ (hv i)).mp (Finset.le_sup' (f := fun o : Option (Fin n) =>
      match o with | none => 0 | some j => (absMat (D⁻¹ * N) *ᵥ v) j / v j)
      (Finset.mem_univ (some i)))
  have hρ : spectralRadius ℂ (absMatC (D⁻¹ * N)) < 1 :=
    spectralRadius_lt_one_of_weighted_bound (absMat (D⁻¹ * N)) (absMat_nonneg _) v hv hγ0 hγ1 hbound
  refine ⟨hDunit, hρ, fun x₀ sched => ?_⟩
  obtain ⟨⟨yStar, hyFix, hyUniq⟩, yStar', _, _, hyFix', _, _, _, _, hconv⟩ :=
    chazanMiranker69_sufficiency (D⁻¹ * N) hρ (D⁻¹ *ᵥ b)
  have hxFix : affineOp (D⁻¹ * N) (D⁻¹ *ᵥ b) xStar = xStar := by
    dsimp [affineOp, N]
    rw [Matrix.mul_sub, Matrix.nonsing_inv_mul D hDdet, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hsol]
    ext i; simp
  have heq : yStar' = xStar := (hyUniq yStar' hyFix').trans (hyUniq xStar hxFix).symm
  simpa [heq] using hconv x₀ sched

end FrommerSzyld00

/-! ## Section 2: Elsner–Koltracht–Neumann (1992) Nonlinear Paracontractions -/

section ElsnerKoltrachtNeumann92

/-- **Nonlinear Paracontraction (`IsParacontraction`):**
A continuous operator `T : (Fin n → ℝ) → (Fin n → ℝ)` is paracontracting (Elsner–Koltracht–Neumann
1992, Def. 1) if for every fixed point `z` of `T` and every `x`, `‖T x - z‖ ≤ ‖x - z‖`, with
equality only when `T x = x`. -/
def IsParacontraction {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  Continuous T ∧
  ∀ z x : Fin n → ℝ, T z = z → ‖T x - z‖ ≤ ‖x - z‖ ∧ (‖T x - z‖ = ‖x - z‖ → T x = x)

/-- Sequential pool iteration `x_{k + 1} = T_{ctrl k}(x_k)` for a pool `T : Fin m → E → E`. -/
def seqPoolIter {n m : ℕ} (T : Fin m → (Fin n → ℝ) → (Fin n → ℝ))
    (ctrl : ℕ → Fin m) (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => T (ctrl k) (seqPoolIter T ctrl x₀ k)

/-- **Elsner–Koltracht–Neumann (1992) Theorem 1 (`ekn92_sequential_paracontraction_pool_convergence`):**
Let `{T_i | i : Fin m}` be a finite pool of continuous nonlinear paracontractions on `Fin n → ℝ`
admitting at least one common fixed point `z` (`∀ i, T i z = z`; the common fixed-point set may be
infinite / non-unique). For every initial point `x₀` and every admissible control sequence `ctrl`
visiting every `i : Fin m` infinitely often, `seqPoolIter T ctrl x₀` converges to a common fixed
point `xStar` (`∀ i, T i xStar = xStar`). -/
theorem ekn92_sequential_paracontraction_pool_convergence {n m : ℕ}
    (T : Fin m → (Fin n → ℝ) → (Fin n → ℝ))
    (hpara : ∀ i : Fin m, IsParacontraction (T i))
    (hcommon : ∃ z : Fin n → ℝ, ∀ i : Fin m, T i z = z)
    (ctrl : ℕ → Fin m) (hadm : ∀ (i : Fin m) (N : ℕ), ∃ k ≥ N, ctrl k = i)
    (x₀ : Fin n → ℝ) :
    ∃ xStar : Fin n → ℝ, (∀ i : Fin m, T i xStar = xStar) ∧
      Tendsto (seqPoolIter T ctrl x₀) atTop (nhds xStar) := by
  let x := seqPoolIter T ctrl x₀
  obtain ⟨z0, hz0⟩ := hcommon
  -- Step 1: For any common fixed point `z`, `k ↦ ‖x k - z‖` is antitone and convergent.
  have hanti_z : ∀ z : Fin n → ℝ, (∀ i, T i z = z) → Antitone (fun k => ‖x k - z‖) := by
    intro z hz
    refine antitone_nat_of_succ_le fun k => ?_
    exact ((hpara (ctrl k)).2 z (x k) (hz (ctrl k))).1
  have hnorm_conv : ∀ z : Fin n → ℝ, (∀ i, T i z = z) →
      ∃ d : ℝ, Tendsto (fun k => ‖x k - z‖) atTop (nhds d) := by
    intro z hz
    exact ⟨_, tendsto_atTop_ciInf (hanti_z z hz) ⟨0, fun _ ⟨_, hr⟩ => hr ▸ norm_nonneg _⟩⟩
  obtain ⟨d0, hd0⟩ := hnorm_conv z0 hz0
  -- Step 2: `{x k}` lies in the compact closed ball around `z0`, so it has a cluster point `xStar`.
  have hball : ∀ k, x k ∈ Metric.closedBall z0 ‖x₀ - z0‖ := fun k => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hanti_z z0 hz0 (Nat.zero_le k)
  obtain ⟨xStar, _, φ, hφ_mono, hφ_tend⟩ := (isCompact_closedBall z0 ‖x₀ - z0‖).tendsto_subseq hball
  -- Step 3: Prove every `i : Fin m` fixes `xStar` (EKN '92 Lemma 1).
  have hfix_all : ∀ i : Fin m, T i xStar = xStar := by
    by_contra hnot
    push Not at hnot
    obtain ⟨i_bad, hi_bad⟩ := hnot
    classical
    -- For each `k`, let `τ k` be the first step `≥ φ k` where `ctrl (τ k)` does NOT fix `xStar`.
    have hex_tau : ∀ k : ℕ, ∃ r ≥ φ k, T (ctrl r) xStar ≠ xStar := fun k => by
      obtain ⟨r, hr, hctrl⟩ := hadm i_bad (φ k)
      exact ⟨r, hr, hctrl.symm ▸ hi_bad⟩
    let τ : ℕ → ℕ := fun k => Nat.find (hex_tau k)
    have hτ_ge : ∀ k, φ k ≤ τ k := fun k => (Nat.find_spec (hex_tau k)).1
    have hτ_bad : ∀ k, T (ctrl (τ k)) xStar ≠ xStar := fun k => (Nat.find_spec (hex_tau k)).2
    have hτ_min : ∀ k r, φ k ≤ r → r < τ k → T (ctrl r) xStar = xStar := fun k r h1 h2 => by
      by_contra hne
      exact Nat.find_min (hex_tau k) h2 ⟨h1, hne⟩
    -- Because every step between `φ k` and `τ k` fixes `xStar`, `‖x (τ k) - xStar‖ ≤ ‖x (φ k) - xStar‖`.
    have hdist_le : ∀ k, ‖x (τ k) - xStar‖ ≤ ‖x (φ k) - xStar‖ := fun k => by
      have hind : ∀ d : ℕ, φ k + d ≤ τ k → ‖x (φ k + d) - xStar‖ ≤ ‖x (φ k) - xStar‖ := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hd
          have hlt : φ k + d < τ k := by omega
          have hfix_step : T (ctrl (φ k + d)) xStar = xStar := hτ_min k (φ k + d) (by omega) hlt
          have hstep : ‖x (φ k + d + 1) - xStar‖ ≤ ‖x (φ k + d) - xStar‖ :=
            ((hpara (ctrl (φ k + d))).2 xStar (x (φ k + d)) hfix_step).1
          exact le_trans (by simpa [Nat.add_assoc] using hstep) (ih (by omega))
      have h := hind (τ k - φ k) (by have := hτ_ge k; omega)
      rwa [Nat.add_sub_of_le (hτ_ge k)] at h
    have hτ_tend : Tendsto (fun k => x (τ k)) atTop (nhds xStar) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hφ_zero : Tendsto (fun k => ‖x (φ k) - xStar‖) atTop (nhds 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hφ_tend
      exact squeeze_zero (fun _ => norm_nonneg _) hdist_le hφ_zero
    -- Pigeonhole on the finite set `Fin m`: some `j : Fin m` equals `ctrl (τ k)` infinitely often.
    have hex_j : ∃ j : Fin m, ∀ N : ℕ, ∃ k ≥ N, ctrl (τ k) = j := by
      by_contra hall
      push Not at hall
      choose B hB using hall
      let N0 : ℕ := Finset.univ.sup B
      have hj_le : B (ctrl (τ N0)) ≤ N0 := Finset.le_sup (Finset.mem_univ (ctrl (τ N0)))
      exact hB (ctrl (τ N0)) N0 hj_le rfl
    obtain ⟨j, hj_io⟩ := hex_j
    -- Build a strictly increasing subsequence `η` along which `ctrl (τ (η k)) = j`.
    have hstep_η : ∀ N : ℕ, ∃ k, N < k ∧ ctrl (τ k) = j := fun N => by
      obtain ⟨k, hk, hcj⟩ := hj_io (N + 1)
      exact ⟨k, by omega, hcj⟩
    let η : ℕ → ℕ := Nat.rec (Classical.choose (hj_io 0)) fun _ prev =>
      Classical.choose (hstep_η prev)
    have hη_mono : StrictMono η := strictMono_nat_of_lt_succ fun k =>
      (Classical.choose_spec (hstep_η (η k))).1
    have hη_eq : ∀ k, ctrl (τ (η k)) = j := fun k => by
      cases k with
      | zero => exact (Classical.choose_spec (hj_io 0)).2
      | succ k => exact (Classical.choose_spec (hstep_η (η k))).2
    -- Note `j` does not fix `xStar`, yet `‖T j xStar - z0‖ = d0 = ‖xStar - z0‖`, contradiction!
    have hj_bad : T j xStar ≠ xStar := (hη_eq 0) ▸ hτ_bad (η 0)
    have hτ_atTop : Tendsto (fun k => τ (η k)) atTop atTop :=
      tendsto_atTop_mono (fun k => hτ_ge (η k)) (hφ_mono.tendsto_atTop.comp hη_mono.tendsto_atTop)
    have hx_sub : Tendsto (fun k => x (τ (η k))) atTop (nhds xStar) :=
      hτ_tend.comp hη_mono.tendsto_atTop
    have hx_next : Tendsto (fun k => x (τ (η k) + 1)) atTop (nhds (T j xStar)) := by
      have heq : (fun k => x (τ (η k) + 1)) = (fun k => T j (x (τ (η k)))) := by
        funext k; dsimp [x, seqPoolIter]; rw [hη_eq k]
      rw [heq]
      exact ((hpara j).1.tendsto xStar).comp hx_sub
    have hnorm1 : Tendsto (fun k => ‖x (τ (η k)) - z0‖) atTop (nhds d0) :=
      hd0.comp hτ_atTop
    have hnorm1' : Tendsto (fun k => ‖x (τ (η k)) - z0‖) atTop (nhds ‖xStar - z0‖) :=
      (hx_sub.sub tendsto_const_nhds).norm
    have hnorm2 : Tendsto (fun k => ‖x (τ (η k) + 1) - z0‖) atTop (nhds d0) :=
      hd0.comp ((tendsto_add_atTop_nat 1).comp hτ_atTop)
    have hnorm2' : Tendsto (fun k => ‖x (τ (η k) + 1) - z0‖) atTop (nhds ‖T j xStar - z0‖) :=
      (hx_next.sub tendsto_const_nhds).norm
    have heq_norm : ‖T j xStar - z0‖ = ‖xStar - z0‖ :=
      (tendsto_nhds_unique hnorm2' hnorm2).trans (tendsto_nhds_unique hnorm1 hnorm1')
    exact hj_bad (((hpara j).2 z0 xStar (hz0 j)).2 heq_norm)
  -- Step 4: Since `xStar` is a common fixed point, `‖x k - xStar‖` is antitone with subsequence → 0.
  refine ⟨xStar, hfix_all, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hanti_star : Antitone (fun k => ‖x k - xStar‖) := hanti_z xStar hfix_all
  have hsub_zero : Tendsto (fun k => ‖x (φ k) - xStar‖) atTop (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hφ_tend
  rw [Metric.tendsto_atTop] at hsub_zero ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hsub_zero ε hε
  refine ⟨φ K, fun k hk => ?_⟩
  have hle : ‖x k - xStar‖ ≤ ‖x (φ K) - xStar‖ := hanti_star hk
  have hK' := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hK' ⊢
  exact lt_of_le_of_lt hle hK'

/-- **Elsner–Koltracht–Neumann (1992) Unbounded-Delay Totally Asynchronous Nonlinear
Paracontraction Theorem (`ekn92_totally_async_nonlinear_paracontraction_convergence`):**
If `F : (Fin n → ℝ) → (Fin n → ℝ)` is continuous with fixed point `xStar` and positive weight
`v > 0` satisfying strict weighted max-norm paracontractivity
(`∀ y ≠ xStar, weightedMaxNorm v (F y - xStar) < weightedMaxNorm v (y - xStar)`), then for **every**
initial point `x₀` and **every** discrete totally asynchronous schedule `sched` (with unbounded
delays!), `discreteAsyncIter F sched x₀` converges to `xStar`. -/
theorem ekn92_totally_async_nonlinear_paracontraction_convergence {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (v xStar : Fin n → ℝ)
    (hcont : Continuous F) (hv : ∀ i, 0 < v i) (hfix : F xStar = xStar)
    (hstrict : ∀ y : Fin n → ℝ, y ≠ xStar →
      weightedMaxNorm v (F y - xStar) < weightedMaxNorm v (y - xStar))
    (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n) :
    Tendsto (discreteAsyncIter F sched x₀) atTop (nhds xStar) := by
  have hw_cont : Continuous (fun y : Fin n → ℝ => weightedMaxNorm v (y - xStar)) := by
    let f_o : Option (Fin n) → (Fin n → ℝ) → ℝ := fun o y =>
      match o with | none => 0 | some i => |y i - xStar i| / v i
    have hcoord_cont : ∀ o : Option (Fin n), Continuous (f_o o) := by
      intro o
      cases o with
      | none => exact continuous_const
      | some i =>
        exact (((continuous_apply (A := fun _ : Fin n => ℝ) i).sub continuous_const).abs).div_const (v i)
    have hsup_cont : ∀ (s : Finset (Option (Fin n))) (hs : s.Nonempty),
        Continuous (fun y : Fin n → ℝ => s.sup' hs fun o => f_o o y) := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => simpa using hcoord_cont a
      | cons a s' ha hs' ih =>
        have heq : (fun y : Fin n → ℝ => (Finset.cons a s' ha).sup' (Finset.cons_nonempty _)
            fun o => f_o o y) = fun y => max (f_o a y) (s'.sup' hs' fun o => f_o o y) := by
          funext y
          exact Finset.sup'_cons hs' _
        rw [heq]
        exact (hcoord_cont a).max ih
    exact hsup_cont Finset.univ ⟨none, by simp⟩
  have hw_zero_iff : ∀ y : Fin n → ℝ, weightedMaxNorm v (y - xStar) = 0 ↔ y = xStar := fun y => by
    constructor
    · intro h0
      ext i
      have hi : |y i - xStar i| ≤ 0 := by
        simpa [h0] using abs_le_weightedMaxNorm_mul hv (y - xStar) i
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)
    · intro hy; subst hy
      exact le_antisymm ((weightedMaxNorm_le_iff hv le_rfl).mpr fun i => by simp)
        (weightedMaxNorm_nonneg v _)
  -- Compactness of weighted max-norm closed ball `{y | weightedMaxNorm v (y - xStar) ≤ r}`.
  let Bw : ℝ → Set (Fin n → ℝ) := fun r => {y | weightedMaxNorm v (y - xStar) ≤ r}
  have hBw_compact : ∀ r : ℝ, IsCompact (Bw r) := fun r => by
    let vmax : ℝ := Finset.univ.sup' ⟨none, by simp⟩ (fun o : Option (Fin n) =>
      match o with | none => 1 | some i => v i)
    have hvmax_ge : ∀ i, v i ≤ vmax := fun i =>
      Finset.le_sup' (f := fun o : Option (Fin n) =>
        match o with | none => 1 | some j => v j) (Finset.mem_univ (some i))
    have hvmax_nn : 0 ≤ vmax := le_trans zero_le_one
      (Finset.le_sup' (f := fun o : Option (Fin n) =>
        match o with | none => 1 | some j => v j) (Finset.mem_univ none))
    refine (isCompact_closedBall xStar (max r 0 * vmax)).of_isClosed_subset
      (isClosed_le hw_cont continuous_const) fun y hy => ?_
    rw [Metric.mem_closedBall, dist_eq_norm,
      pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right r 0) hvmax_nn)]
    intro i
    rw [Real.norm_eq_abs]
    calc |y i - xStar i| ≤ weightedMaxNorm v (y - xStar) * v i :=
          abs_le_weightedMaxNorm_mul hv (y - xStar) i
      _ ≤ max r 0 * vmax :=
          mul_le_mul (le_trans hy (le_max_left r 0)) (hvmax_ge i) (le_of_lt (hv i)) (le_max_right r 0)
  -- Define compact gauge `φ r = sSup (g '' Bw r)` where `g y = weightedMaxNorm v (F y - xStar)`.
  let g : (Fin n → ℝ) → ℝ := fun y => weightedMaxNorm v (F y - xStar)
  have hg_cont : Continuous g := hw_cont.comp hcont
  let φ : ℝ → ℝ := fun r => sSup (g '' Bw r)
  have hBw_ne : ∀ r ≥ 0, (Bw r).Nonempty := fun r hr =>
    ⟨xStar, by show weightedMaxNorm v (xStar - xStar) ≤ r; rw [(hw_zero_iff xStar).mpr rfl]; exact hr⟩
  have hφ_attains : ∀ r ≥ 0, ∃ y ∈ Bw r, g y = φ r ∧ ∀ z ∈ Bw r, g z ≤ g y := fun r hr => by
    obtain ⟨y, hyB, hyMax⟩ := (hBw_compact r).exists_isMaxOn (hBw_ne r hr) hg_cont.continuousOn
    have hcsSup : sSup (g '' Bw r) = g y :=
      le_antisymm (csSup_le ((hBw_ne r hr).image g) fun _ ⟨z, hz, hgz⟩ => hgz ▸ hyMax hz)
        (le_csSup ((hBw_compact r).image hg_cont).bddAbove ⟨y, hyB, rfl⟩)
    exact ⟨y, hyB, hcsSup.symm, fun z hz => hyMax hz⟩
  have hφ_nonneg : ∀ r ≥ 0, 0 ≤ φ r := fun r hr => by
    obtain ⟨y, _, hyEq, _⟩ := hφ_attains r hr
    rw [← hyEq]; exact weightedMaxNorm_nonneg v _
  have hφ_lt : ∀ r > 0, φ r < r := fun r hr => by
    obtain ⟨y, hyB, hyEq, _⟩ := hφ_attains r (le_of_lt hr)
    rw [← hyEq]
    by_cases hy : y = xStar
    · rw [hy]; dsimp [g]; rw [hfix, (hw_zero_iff xStar).mpr rfl]; exact hr
    · exact lt_of_lt_of_le (hstrict y hy) hyB
  have hφ_le : ∀ r ≥ 0, φ r ≤ r := fun r hr => by
    rcases eq_or_lt_of_le hr with rfl | hpos
    · obtain ⟨y, hyB, hyEq, _⟩ := hφ_attains 0 le_rfl
      have hy0 : y = xStar := (hw_zero_iff y).mp (le_antisymm hyB (weightedMaxNorm_nonneg v _))
      rw [← hyEq, hy0]; dsimp [g]; rw [hfix, (hw_zero_iff xStar).mpr rfl]
    · exact le_of_lt (hφ_lt r hpos)
  -- Iterated radii `rseq k = φ^[k] r₀` form an antitone sequence tending to `0`.
  let r₀ : ℝ := weightedMaxNorm v (x₀ - xStar)
  let rseq : ℕ → ℝ := fun k => φ^[k] r₀
  have hr_nn : ∀ k, 0 ≤ rseq k := fun k => by
    induction k with
    | zero => exact weightedMaxNorm_nonneg v _
    | succ k ih => simpa [rseq, Function.iterate_succ_apply'] using hφ_nonneg (rseq k) ih
  have hr_anti : Antitone rseq := antitone_nat_of_succ_le fun k => by
    simpa [rseq, Function.iterate_succ_apply'] using hφ_le (rseq k) (hr_nn k)
  have hr_tend_zero : Tendsto rseq atTop (nhds 0) := by
    let L : ℝ := ⨅ k : ℕ, rseq k
    have hL_tend : Tendsto rseq atTop (nhds L) :=
      tendsto_atTop_ciInf hr_anti ⟨0, fun _ ⟨k, hk⟩ => hk ▸ hr_nn k⟩
    have hL_nn : 0 ≤ L := ge_of_tendsto hL_tend (Eventually.of_forall hr_nn)
    have hL_eq0 : L = 0 := by
      by_contra hne
      have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hne)
      have hex_y : ∀ k, ∃ y ∈ Bw (rseq k), g y = rseq (k + 1) := fun k => by
        obtain ⟨y, hyB, hyEq, _⟩ := hφ_attains (rseq k) (hr_nn k)
        exact ⟨y, hyB, by simpa [rseq, Function.iterate_succ_apply'] using hyEq⟩
      choose yseq hyB hyG using hex_y
      have hy_in_B0 : ∀ k, yseq k ∈ Bw r₀ := fun k =>
        le_trans (hyB k) (hr_anti (Nat.zero_le k))
      obtain ⟨yStar, _, ψ, hψ_mono, hψ_tend⟩ := (hBw_compact r₀).tendsto_subseq hy_in_B0
      have hyStar_le : weightedMaxNorm v (yStar - xStar) ≤ L := by
        have h1 : Tendsto (fun k => weightedMaxNorm v (yseq (ψ k) - xStar)) atTop
            (nhds (weightedMaxNorm v (yStar - xStar))) :=
          (hw_cont.tendsto yStar).comp hψ_tend
        have h2 : Tendsto (fun k => rseq (ψ k)) atTop (nhds L) :=
          hL_tend.comp hψ_mono.tendsto_atTop
        exact le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun k => hyB (ψ k))
      have hg_yStar : g yStar = L := by
        have h1 : Tendsto (fun k => g (yseq (ψ k))) atTop (nhds (g yStar)) :=
          (hg_cont.tendsto yStar).comp hψ_tend
        have h2 : Tendsto (fun k => rseq (ψ k + 1)) atTop (nhds L) :=
          hL_tend.comp ((tendsto_add_atTop_nat 1).comp hψ_mono.tendsto_atTop)
        simp_rw [hyG] at h1
        exact tendsto_nhds_unique h1 h2
      obtain ⟨yL, _, hyLEq, hyLMax⟩ := hφ_attains L hL_nn
      have hle_φL : g yStar ≤ φ L := hyLEq ▸ hyLMax yStar hyStar_le
      linarith [hφ_lt L hL_pos]
    rwa [hL_eq0] at hL_tend
  -- Apply Bertsekas's discrete nested-box convergence theorem to `box k = Bw (rseq k)`.
  let box : ℕ → Set (Fin n → ℝ) := fun k => {y | ∀ i, |y i - xStar i| ≤ rseq k * v i}
  have hbox_eq_Bw : ∀ k y, y ∈ box k ↔ y ∈ Bw (rseq k) := fun k y =>
    (weightedMaxNorm_le_iff hv (hr_nn k)).symm
  obtain ⟨stage, _, _, hstage⟩ :=
    bertsekas83_discrete_box_convergence F sched x₀ box
      (fun k y hy i => le_trans (hy i)
        (mul_le_mul_of_nonneg_right (hr_anti (Nat.le_succ k)) (le_of_lt (hv i))))
      (fun k y => ⟨fun hy i => ⟨y, hy, rfl⟩, fun hall i => by
        obtain ⟨z, hz, hzeq⟩ := hall i; rw [hzeq]; exact hz i⟩)
      (fun k y hy => by
        rw [hbox_eq_Bw] at hy ⊢
        obtain ⟨yk, _, hykEq, hykMax⟩ := hφ_attains (rseq k) (hr_nn k)
        have hle : g y ≤ φ (rseq k) := hykEq ▸ hykMax y hy
        show g y ≤ rseq (k + 1)
        simpa [rseq, Function.iterate_succ_apply'] using hle)
      (fun i => by simpa [rseq, r₀] using abs_le_weightedMaxNorm_mul hv (x₀ - xStar) i)
  rw [tendsto_pi_nhds]
  intro i
  rw [Metric.tendsto_atTop]
  intro ε hε
  have htend_i : Tendsto (fun k => rseq k * v i) atTop (nhds 0) := by
    simpa using hr_tend_zero.mul_const (v i)
  obtain ⟨K, hK⟩ := (htend_i.eventually (gt_mem_nhds hε)).exists
  refine ⟨stage K, fun t ht => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hstage K t ht i) hK

/-- **Non-Contractive Paracontraction Witness (`ekn92_non_contractive_paracontraction_witness`):**
The smooth nonlinear map `F(x) = (1 / (1 + ‖x‖)) • x` on `Fin 1 → ℝ` is strictly paracontracting
with unique fixed point `0`, hence converges to `0` under every unbounded-delay totally
asynchronous schedule, yet fails **every** contraction constant `γ < 1` (`F'(0) = 1`). -/
theorem ekn92_non_contractive_paracontraction_witness :
    let F : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun x => (1 / (1 + ‖x‖)) • x
    (∀ γ < (1 : ℝ), ∃ x : Fin 1 → ℝ, γ * ‖x - 0‖ < ‖F x - F 0‖) ∧
    (∀ (x₀ : Fin 1 → ℝ) (sched : DiscreteAsyncSchedule 1),
      Tendsto (discreteAsyncIter F sched x₀) atTop (nhds 0)) := by
  intro F
  have hF0 : F 0 = 0 := by simp [F]
  refine ⟨fun γ hγ => ?_, fun x₀ sched => ?_⟩
  · -- Pick `x = fun _ => δ` with `0 < δ` small enough that `γ < 1 / (1 + δ)`.
    by_cases hγ0 : γ ≤ 0
    · refine ⟨fun _ => 1, ?_⟩
      have hnorm1 : ‖(fun _ : Fin 1 => (1 : ℝ))‖ = 1 := by simp [Pi.norm_def]
      rw [hF0, sub_zero, sub_zero, norm_smul, hnorm1, Real.norm_eq_abs]
      have hpos : (0 : ℝ) < |1 / (1 + 1)| * 1 := by norm_num
      linarith
    · push Not at hγ0
      let δ : ℝ := (1 - γ) / (2 * γ)
      have hδpos : 0 < δ := div_pos (by linarith) (by linarith)
      refine ⟨fun _ => δ, ?_⟩
      have hnormδ : ‖(fun _ : Fin 1 => δ)‖ = δ := by
        simp [Pi.norm_def, Real.norm_eq_abs, abs_of_pos hδpos]
      rw [hF0, sub_zero, sub_zero, norm_smul, hnormδ, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 + δ))]
      have hlt : γ < 1 / (1 + δ) := by
        rw [lt_div_iff₀ (by linarith)]
        have : γ * (1 + δ) = (1 + γ) / 2 := by dsimp [δ]; field_simp [ne_of_gt hγ0]; ring
        linarith
      nlinarith
  · have hcont : Continuous F := by
      have hdenom : Continuous (fun x : Fin 1 → ℝ => 1 + ‖x‖) :=
        continuous_const.add continuous_norm
      exact (continuous_const.div hdenom (fun x => ne_of_gt (by linarith [norm_nonneg x]))).smul
        continuous_id
    have hw_eq_norm : ∀ y : Fin 1 → ℝ, weightedMaxNorm (fun _ => 1) y = ‖y‖ := fun y => by
      have hnn : 0 ≤ ‖y‖ := norm_nonneg y
      refine le_antisymm ((weightedMaxNorm_le_iff (fun _ => zero_lt_one) hnn).mpr fun i => ?_) ?_
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
      · rw [pi_norm_le_iff_of_nonneg (weightedMaxNorm_nonneg _ _)]
        intro i
        simpa [Real.norm_eq_abs] using abs_le_weightedMaxNorm_mul (fun _ => zero_lt_one) y i
    refine ekn92_totally_async_nonlinear_paracontraction_convergence F (fun _ => 1) 0 hcont
      (fun _ => zero_lt_one) hF0 ?_ x₀ sched
    intro y hy
    rw [sub_zero, sub_zero, hw_eq_norm, hw_eq_norm]
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    dsimp [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (1 + ‖y‖))]
    have hlt1 : 1 / (1 + ‖y‖) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    nlinarith

private lemma isParacontraction_strictSymAvg {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    IsParacontraction (fun x : Fin 2 → ℝ => ![α * x 0 + (1 - α) * x 1, (1 - α) * x 0 + α * x 1]) := by
  let S : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![α * x 0 + (1 - α) * x 1, (1 - α) * x 0 + α * x 1]
  refine ⟨?_, fun z x hz => ?_⟩
  · refine continuous_pi fun j => ?_
    fin_cases j
    · change Continuous fun a : Fin 2 → ℝ => α * a 0 + (1 - α) * a 1
      exact (continuous_const.mul (continuous_apply (0 : Fin 2))).add
        (continuous_const.mul (continuous_apply (1 : Fin 2)))
    · change Continuous fun a : Fin 2 → ℝ => (1 - α) * a 0 + α * a 1
      exact (continuous_const.mul (continuous_apply (0 : Fin 2))).add
        (continuous_const.mul (continuous_apply (1 : Fin 2)))
  · have hz01 : z 0 = z 1 := by
      have h0eq := congrFun hz 0
      simp only [Matrix.cons_val_zero] at h0eq
      nlinarith
    have hM0 : |x 0 - z 0| ≤ ‖x - z‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - z) 0
    have hM1 : |x 1 - z 0| ≤ ‖x - z‖ := by
      rw [hz01]; simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - z) 1
    have hcoord0 : S x 0 - z 0 = α * (x 0 - z 0) + (1 - α) * (x 1 - z 0) := by
      simp only [S, Matrix.cons_val_zero]; ring
    have hcoord1 : S x 1 - z 1 = (1 - α) * (x 0 - z 0) + α * (x 1 - z 0) := by
      simp only [S, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [← hz01]; ring
    have h1mα : 0 < 1 - α := sub_pos.mpr h1
    have hle : ‖S x - z‖ ≤ ‖x - z‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      fin_cases j
      · change |S x 0 - z 0| ≤ ‖x - z‖
        rw [hcoord0]
        calc |α * (x 0 - z 0) + (1 - α) * (x 1 - z 0)|
            ≤ |α * (x 0 - z 0)| + |(1 - α) * (x 1 - z 0)| := abs_add_le _ _
          _ = α * |x 0 - z 0| + (1 - α) * |x 1 - z 0| := by
              rw [abs_mul α, abs_mul (1 - α), abs_of_pos h0, abs_of_pos h1mα]
          _ ≤ ‖x - z‖ := by nlinarith
      · change |S x 1 - z 1| ≤ ‖x - z‖
        rw [hcoord1]
        calc |(1 - α) * (x 0 - z 0) + α * (x 1 - z 0)|
            ≤ |(1 - α) * (x 0 - z 0)| + |α * (x 1 - z 0)| := abs_add_le _ _
          _ = (1 - α) * |x 0 - z 0| + α * |x 1 - z 0| := by
              rw [abs_mul (1 - α), abs_mul α, abs_of_pos h1mα, abs_of_pos h0]
          _ ≤ ‖x - z‖ := by nlinarith
    refine ⟨hle, fun heq => ?_⟩
    have hmax_eq : max |S x 0 - z 0| |S x 1 - z 1| = ‖x - z‖ := by
      rw [← heq, Pi.norm_def]
      have hsup : (Finset.univ.sup fun j : Fin 2 => ‖(S x - z) j‖₊) =
          max ‖(S x - z) 0‖₊ ‖(S x - z) 1‖₊ := by
        rw [Fin.univ_succ, Finset.sup_cons]
        simp
      rw [hsup, NNReal.coe_max, coe_nnnorm, coe_nnnorm, Real.norm_eq_abs, Real.norm_eq_abs]
      rfl
    have habs0 : -‖x - z‖ ≤ x 0 - z 0 ∧ x 0 - z 0 ≤ ‖x - z‖ := abs_le.mp hM0
    have habs1 : -‖x - z‖ ≤ x 1 - z 0 ∧ x 1 - z 0 ≤ ‖x - z‖ := abs_le.mp hM1
    have hx01 : x 0 = x 1 := by
      rcases max_choice |S x 0 - z 0| |S x 1 - z 1| with hch | hch
      · rw [hch, hcoord0] at hmax_eq
        rcases eq_or_eq_neg_of_abs_eq hmax_eq with hpos | hneg <;> nlinarith
      · rw [hch, hcoord1] at hmax_eq
        rcases eq_or_eq_neg_of_abs_eq hmax_eq with hpos | hneg <;> nlinarith
    ext j
    fin_cases j
    · change S x 0 = x 0
      simp only [S, Matrix.cons_val_zero]; rw [hx01]; ring
    · change S x 1 = x 1
      simp only [S, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [hx01]; ring

/-- **Non-Unique Fixed-Point Sequential Paracontraction Witness
(`ekn92_nonunique_averaging_pool_witness`):**
The two distinct symmetric averaging operators
`T₀(x₀, x₁) = ((2 x₀ + x₁)/3, (x₀ + 2 x₁)/3)` and
`T₁(x₀, x₁) = ((3 x₀ + x₁)/4, (x₀ + 3 x₁)/4)` on `ℝ²` are both nonlinear paracontractions sharing
the entire continuum diagonal `{(c, c) | c ∈ ℝ}` of common fixed points, and converge to a common
fixed point `(c*, c*)` under every infinitely-often sequential control sequence. -/
theorem ekn92_nonunique_averaging_pool_witness :
    let T : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun idx x =>
      if idx = 0 then
        ![(2 / 3 : ℝ) * x 0 + (1 - 2 / 3 : ℝ) * x 1, (1 - 2 / 3 : ℝ) * x 0 + (2 / 3 : ℝ) * x 1]
      else
        ![(3 / 4 : ℝ) * x 0 + (1 - 3 / 4 : ℝ) * x 1, (1 - 3 / 4 : ℝ) * x 0 + (3 / 4 : ℝ) * x 1]
    (∀ c : ℝ, ∀ i : Fin 2, T i (fun _ => c) = fun _ => c) ∧
    (∀ i : Fin 2, IsParacontraction (T i)) ∧
    ∀ (ctrl : ℕ → Fin 2) (_hadm : ∀ i N, ∃ k ≥ N, ctrl k = i) (x₀ : Fin 2 → ℝ),
      ∃ xStar : Fin 2 → ℝ, xStar 0 = xStar 1 ∧
        Tendsto (seqPoolIter T ctrl x₀) atTop (nhds xStar) := by
  intro T
  have hdiag : ∀ c : ℝ, ∀ i : Fin 2, T i (fun _ => c) = fun _ => c := fun c i => by
    fin_cases i <;> (ext j; fin_cases j <;> simp [T] <;> ring)
  have hpara : ∀ i : Fin 2, IsParacontraction (T i) := fun i => by
    fin_cases i
    · simpa [T] using isParacontraction_strictSymAvg (α := (2 / 3 : ℝ)) (by norm_num) (by norm_num)
    · simpa [T] using isParacontraction_strictSymAvg (α := (3 / 4 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨hdiag, hpara, fun ctrl hadm x₀ => ?_⟩
  obtain ⟨xStar, hfix, htend⟩ :=
    ekn92_sequential_paracontraction_pool_convergence T hpara ⟨fun _ => 0, hdiag 0⟩ ctrl hadm x₀
  have h01 : xStar 0 = xStar 1 := by
    have h0 := congrFun (hfix 0) 0
    simp only [T, ↓reduceIte, Matrix.cons_val_zero] at h0
    linarith
  exact ⟨xStar, h01, htend⟩

end ElsnerKoltrachtNeumann92

/-! ## Section 3: Live `Scott '76`, `FLP '85`, `Condon SSG`, and Four-Barrier Bridges -/

section LiveBridges

/-- **Condon SSG Totally Asynchronous Value Iteration (`condon_ssg_totally_asynchronous_value_iteration_converges`):**
Bridges `PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR_contractingWith` directly into
Bertsekas (1983) totally asynchronous iteration:
1. For every `WeightedChanceSSG n D` and `0 < β ≤ 1`, the `(1 - β)`-contractive Bellman operator
   `weightedBellmanOpR G β` converges geometrically at stage rate `(1 - β)^k` to its unique fixed
   point `vStar` under **every** discrete totally asynchronous schedule `sched` AND under **every**
   locally finite continuous-time `totallyAsynchronousIterationModel` execution;
2. By contrast, at `β = 0` (`unperturbed_beta_zero_continuum_guard`), every constant vector in
   `[0, 1]` is an exact fixed point of `bellmanOpR maxMinCycleGame 0`. -/
theorem condon_ssg_totally_asynchronous_value_iteration_converges :
    (∀ {n D : ℕ} (G : PNP.CondonSSGStoppingContractionCore.WeightedChanceSSG n D) {β : ℝ},
      0 < β → β ≤ 1 →
      ∃ vStar : Fin n → ℝ,
        PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β vStar = vStar ∧
        (∀ y, PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β y = y → y = vStar) ∧
        (∀ (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n),
          Tendsto (discreteAsyncIter
            (PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β) sched x₀)
            atTop (nhds vStar)) ∧
        (let X : Set (Fin n → EReal) := {y | ∀ i, y i ≠ ⊥ ∧ y i ≠ ⊤}
         let f : X → X := fun y =>
           ⟨fun i => (PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β
             (fun j => (y.val j).toReal) i : EReal),
             fun _ => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩
         ∀ (C : ℝ), 0 ≤ C → ∀ σ τ x,
           (σ, τ, x) ∈ (totallyAsynchronousIterationModel (Fin n) n id X f).1 →
           LocallyFiniteUpdates n σ τ →
           (∀ j i, ∃ r : ℝ, x 0 j i = (r : EReal) ∧ |r - vStar i| ≤ C) →
           ConvergenceQuestion (Fin n) n X f x
             ⟨fun i => (vStar i : EReal), fun _ => ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩⟩)) ∧
    (∀ c : ℝ, 0 ≤ c → c ≤ 1 →
      PNP.CondonSSGStoppingContractionCore.bellmanOpR
        PNP.CondonSSGStoppingContractionCore.maxMinCycleGame 0 (fun _ => c) = fun _ => c) := by
  refine ⟨?_, PNP.CondonSSGStoppingContractionCore.unperturbed_beta_zero_continuum_guard.1⟩
  intro n D G β hβ0 hβ1
  obtain ⟨hContr, ⟨vStar, hvFix, hvUniq⟩⟩ :=
    PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR_contractingWith G hβ0 hβ1
  have h1β0 : 0 ≤ 1 - β := by linarith
  have h1β1 : 1 - β < 1 := by linarith
  have hw_eq_norm : ∀ y : Fin n → ℝ, weightedMaxNorm (fun _ => 1) y = ‖y‖ := fun y => by
    refine le_antisymm ((weightedMaxNorm_le_iff (fun _ => zero_lt_one) (norm_nonneg y)).mpr fun i => ?_) ?_
    · simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
    · rw [pi_norm_le_iff_of_nonneg (weightedMaxNorm_nonneg _ _)]
      intro i
      simpa [Real.norm_eq_abs] using abs_le_weightedMaxNorm_mul (fun _ => zero_lt_one) y i
  have hlip : ∀ x : Fin n → ℝ,
      weightedMaxNorm (fun _ => 1)
        (PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β x - vStar) ≤
        (1 - β) * weightedMaxNorm (fun _ => 1) (x - vStar) := by
    intro x
    rw [hw_eq_norm, hw_eq_norm]
    have hd := hContr.2.dist_le_mul x vStar
    rw [hvFix, dist_eq_norm, dist_eq_norm] at hd
    exact hd
  refine ⟨vStar, hvFix, hvUniq, fun x₀ sched => ?_, fun C hC σ τ x hmod hlf hinit => ?_⟩
  · let C0 : ℝ := weightedMaxNorm (fun _ => 1) (x₀ - vStar)
    have hC0 : 0 ≤ C0 := weightedMaxNorm_nonneg _ _
    let box : ℕ → Set (Fin n → ℝ) := fun k => {y | ∀ i, |y i - vStar i| ≤ (1 - β) ^ k * C0}
    obtain ⟨stage, _, _, hstage⟩ :=
      bertsekas83_discrete_box_convergence
        (PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β) sched x₀ box
        (fun k y hy i => by
          refine le_trans (hy i) ?_
          have hpow : (1 - β) ^ (k + 1) ≤ (1 - β) ^ k := by
            rw [pow_succ]; nlinarith [pow_nonneg h1β0 k]
          exact mul_le_mul_of_nonneg_right hpow hC0)
        (fun k y => ⟨fun hy i => ⟨y, hy, rfl⟩, fun hall i => by
          obtain ⟨z, hz, hzeq⟩ := hall i; rw [hzeq]; exact hz i⟩)
        (fun k y hy => by
          have hy_n : weightedMaxNorm (fun _ => 1) (y - vStar) ≤ (1 - β) ^ k * C0 :=
            (weightedMaxNorm_le_iff (fun _ => zero_lt_one) (mul_nonneg (pow_nonneg h1β0 k) hC0)).mpr
              (fun i => by simpa using hy i)
          have hfy : weightedMaxNorm (fun _ => 1)
              (PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β y - vStar) ≤
              (1 - β) ^ (k + 1) * C0 := by
            calc weightedMaxNorm (fun _ => 1)
                    (PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β y - vStar)
                ≤ (1 - β) * weightedMaxNorm (fun _ => 1) (y - vStar) := hlip y
              _ ≤ (1 - β) * ((1 - β) ^ k * C0) := mul_le_mul_of_nonneg_left hy_n h1β0
              _ = (1 - β) ^ (k + 1) * C0 := by rw [pow_succ']; ring
          intro i
          simpa using (weightedMaxNorm_le_iff (fun _ => zero_lt_one)
            (mul_nonneg (pow_nonneg h1β0 (k + 1)) hC0)).mp hfy i)
        (fun i => by simpa [C0] using abs_le_weightedMaxNorm_mul (fun _ => zero_lt_one) (x₀ - vStar) i)
    rw [tendsto_pi_nhds]
    intro i
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend : Tendsto (fun k : ℕ => (1 - β) ^ k * C0) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1β0 h1β1).mul_const C0
    obtain ⟨K, hK⟩ := (htend.eventually (gt_mem_nhds hε)).exists
    refine ⟨stage K, fun t ht => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hstage K t ht i) hK
  · exact bertsekas83_weighted_max_contraction_continuous
      (PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β)
      (fun _ => 1) vStar (fun _ => zero_lt_one) h1β0 h1β1 hC hvFix hlip σ τ x hmod hlf
      (fun j i => by obtain ⟨r, hr, hle⟩ := hinit j i; exact ⟨r, hr, by simpa using hle⟩)

/-- **Fixed-Point, Consensus, and Stochastic-Game Bridge
(`async_fixed_point_vs_scott76_flp85_condon_bridge`):**
Unites the five asynchronous fixed-point foundations from Modules 1–3 (`Bertsekas '83`,
`Chazan–Miranker '69`, `Baudet '78`, `Frommer–Szyld '00`, `Elsner–Koltracht–Neumann '92`) with:
1. Order-theoretic Kleene fixed points and recursive domain retracts (`Scott '76`,
   `PNP.Scott76FixedPointAndRetractTheorem`);
2. Asynchronous consensus impossibility and synchronous/zero-fault sharpness (`FLP '85`,
   `PNP.AsyncConsensusFLP85Atlas`);
3. Condon Simple Stochastic Game asynchronous value iteration vs. `β = 0` continuum
   (`PNP.CondonSSGStoppingContractionCore`). -/
theorem async_fixed_point_vs_scott76_flp85_condon_bridge :
    -- (1) Bertsekas '83 continuous-time nested-box convergence + Euclidean non-box divergence:
    ((∀ {I : Type*} {n : ℕ} {owner : I → Fin n} {X : Set (I → EReal)} {f : X → X}
        {σ : Schedule n} {τ : TransmissionIntervals n} {x : BufferHistory I n},
        (σ, τ, x) ∈ (totallyAsynchronousIterationModel I n owner X f).1 →
        LocallyFiniteUpdates n σ τ →
        ∀ (S : BertsekasBoxSystem I n owner X f) {xStar : X},
          (∀ k, xStar.val ∈ S.box k) → ShrinksToCoordinatewise S.box xStar.val →
          (∀ j, x 0 j ∈ S.box 0) → ConvergenceQuestion I n X f x xStar) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        ‖euclideanCounterexampleMat.toEuclideanLin x‖ = (4 / 5 : ℝ) * ‖x‖)) ∧
    -- (2) Chazan–Miranker '69 both directions + sharp `ρ(|A|) = 1` boundary + Baudet '78:
    ((∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
        spectralRadius ℂ (absMatC A) < 1 ↔
          ∀ (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n),
            Tendsto (discreteAsyncIter (affineOp A 0) sched x₀) atTop (nhds 0)) ∧
      spectralRadius ℂ (absMatC cm69BoundaryMat) = 1 ∧
      (∀ {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (P : Matrix (Fin n) (Fin n) ℝ),
        IsPContraction F P →
        ∃ (v : Fin n → ℝ) (γ : ℝ) (xStar : Fin n → ℝ),
          (∀ i, 0 < v i) ∧ 0 < γ ∧ γ < 1 ∧
          (∀ x y, weightedMaxNorm v (F x - F y) ≤ γ * weightedMaxNorm v (x - y)) ∧
          (F xStar = xStar ∧ ∀ y, F y = y → y = xStar) ∧
          ∀ (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n),
            Tendsto (discreteAsyncIter F sched x₀) atTop (nhds xStar))) ∧
    -- (3) Frommer–Szyld '00 asynchronous multisplittings + EKN '92 nonlinear paracontractions:
    ((∀ {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (ms : Multisplitting n p A),
        IsWeakRegularMultisplitting ms →
        ∀ (v : Fin n → ℝ), (∀ i, 0 < v i) → (∀ i, 0 < (A *ᵥ v) i) →
        ∀ (b xStar : Fin n → ℝ), A *ᵥ xStar = b →
        ∀ (x₀ : Fin n → ℝ) (sched : AsyncMultisplittingSchedule n p),
          Tendsto (asyncMultisplittingIter ms b sched x₀) atTop (nhds xStar)) ∧
      (∀ {n m : ℕ} (T : Fin m → (Fin n → ℝ) → (Fin n → ℝ)),
        (∀ i, IsParacontraction (T i)) → (∃ z, ∀ i, T i z = z) →
        ∀ (ctrl : ℕ → Fin m), (∀ i N, ∃ k ≥ N, ctrl k = i) → ∀ x₀,
          ∃ xStar, (∀ i, T i xStar = xStar) ∧
            Tendsto (seqPoolIter T ctrl x₀) atTop (nhds xStar))) ∧
    -- (4) Live Scott '76 least fixed point and recursive domain retract (`Pω`):
    ((∀ {f : PNP.Scott76PomegaLatticeCore.Pomega →
          PNP.Scott76PomegaLatticeCore.Pomega},
        PNP.Scott76PomegaLatticeCore.ScottCont f →
        f (PNP.Scott76FixedPointAndRetractTheorem.fixPomega f) =
          PNP.Scott76FixedPointAndRetractTheorem.fixPomega f) ∧
      (∀ {f : PNP.Scott76PomegaLatticeCore.Pomega →
          PNP.Scott76PomegaLatticeCore.Pomega},
        Monotone f → ∀ {x}, f x = x →
          PNP.Scott76FixedPointAndRetractTheorem.fixPomega f ⊆ x) ∧
      PNP.Scott76FixedPointAndRetractTheorem.recNatFunDomain =
        PNP.Scott76FixedPointAndRetractTheorem.sumRetract
          PNP.Scott76FixedPointAndRetractTheorem.natRetract
          (PNP.Scott76FixedPointAndRetractTheorem.funRetract
            PNP.Scott76FixedPointAndRetractTheorem.recNatFunDomain
            PNP.Scott76FixedPointAndRetractTheorem.recNatFunDomain) ∧
      PNP.Scott76FixedPointAndRetractTheorem.IsRetract
        PNP.Scott76FixedPointAndRetractTheorem.recNatFunDomain) ∧
    -- (5) Live FLP '85 asynchronous consensus impossibility & Condon SSG async value iteration:
    ((∀ {N : ℕ} {State Msg : Type} [DecidableEq Msg],
        2 ≤ N → ∀ P : PNP.FLP85AsyncConsensusCore.ConsensusProtocol N State Msg,
          ¬ (PNP.FLP85AsyncConsensusCore.PartiallyCorrect P ∧
            PNP.FLP85AsyncConsensusCore.TotalCorrect P)) ∧
      (∀ {n D : ℕ} (G : PNP.CondonSSGStoppingContractionCore.WeightedChanceSSG n D) {β : ℝ},
        0 < β → β ≤ 1 →
        ∃ vStar : Fin n → ℝ,
          PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β vStar = vStar ∧
          ∀ (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n),
            Tendsto (discreteAsyncIter
              (PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β) sched x₀)
              atTop (nhds vStar)) ∧
      (∀ c : ℝ, 0 ≤ c → c ≤ 1 →
        PNP.CondonSSGStoppingContractionCore.bellmanOpR
          PNP.CondonSSGStoppingContractionCore.maxMinCycleGame 0 (fun _ => c) = fun _ => c)) := by
  refine ⟨⟨fun {_ _ _ _ _ _ _ _} hm hlf S {_} hxStar hshr hinit =>
        bertsekas83_totally_asynchronous_convergence hm hlf S hxStar hshr hinit,
      euclideanCounterexampleMat_l2_contraction.1⟩,
    ⟨fun {_} A => chazanMiranker69_chaotic_relaxation_iff A,
      chazanMiranker69_rho_eq_one_boundary_witness.2.1,
      fun {_} F P hP => by
        obtain ⟨v, γ, xStar, hv, hγ0, hγ1, hcontr, hfix, hconv⟩ :=
          baudet78_p_contraction_convergence F P hP
        exact ⟨v, γ, xStar, hv, hγ0, hγ1, hcontr, hfix, fun x₀ sched => (hconv x₀ sched).1⟩⟩,
    ⟨fun {_ _ _} ms hwr v hv hAv b xStar hsol x₀ sched => by
        obtain ⟨_, _, _, _, _, hconv⟩ :=
          frommerSzyld00_weak_regular_m_matrix_convergence ms hwr v hv hAv b xStar hsol
        exact hconv x₀ sched,
      fun {_ _} T hpara hcom ctrl hadm x₀ =>
        ekn92_sequential_paracontraction_pool_convergence T hpara hcom ctrl hadm x₀⟩,
    ⟨fun {_} hf => PNP.Scott76FixedPointAndRetractTheorem.fixPomega_is_fixed hf,
      fun {_} hm {_} hx => PNP.Scott76FixedPointAndRetractTheorem.fixPomega_least hm hx,
      PNP.Scott76FixedPointAndRetractTheorem.recNatFunDomain_unfold,
      PNP.Scott76FixedPointAndRetractTheorem.recNatFunDomain_isRetract⟩,
    ⟨PNP.AsyncConsensusFLP85Atlas.flp_1985_grand_atlas_synthesis.2.2.1.1,
      fun {_ _} G {_} hβ0 hβ1 => by
        obtain ⟨vStar, hvFix, _, hvConv, _⟩ :=
          condon_ssg_totally_asynchronous_value_iteration_converges.1 G hβ0 hβ1
        exact ⟨vStar, hvFix, hvConv⟩,
      condon_ssg_totally_asynchronous_value_iteration_converges.2⟩⟩

/-- **Unconditional Peano-Free Synthesis (`async_iteration_and_peano_free_barriers_atlas`):**
Master **Peano-consistency-free** theorem combining:
1. Full Bertsekas '83 / Chazan–Miranker '69 / Baudet '78 / Frommer–Szyld '00 / EKN '92 +
   Scott '76 + FLP '85 + Condon SSG asynchronous convergence atlas;
2. **All 4 Peano-free P vs NP complexity barriers:**
   - Barrier I (Relativization) & Barrier III (Algebrization) via
     `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`;
   - Barrier II (Razborov–Rudich Natural Proofs + anti-large trigger equivalence) via
     `PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff`;
   - Barrier IV (Second-Order Bounded Arithmetic `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` KPT & witnessing
     unprovability) via `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`
     and `v0_vtc0_vnc1_unconditional_witnessing_contrast`;
   - Choice-free constructive non-uniform circuit lower bound & 7-way `SAT` equivalence via
     `PNP.GrandBarrierSynthesis`. -/
theorem async_iteration_and_peano_free_barriers_atlas :
    -- (1) Asynchronous fixed-point core (`Bertsekas '83`, `CM '69`, `Baudet '78`, `FS '00`, `EKN '92`)
    --     paired with `Scott '76`, `FLP '85`, and `Condon SSG`:
    ((∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
        spectralRadius ℂ (absMatC A) < 1 ↔
          ∀ (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n),
            Tendsto (discreteAsyncIter (affineOp A 0) sched x₀) atTop (nhds 0)) ∧
      (∀ {N : ℕ} {State Msg : Type} [DecidableEq Msg],
        2 ≤ N → ∀ P : PNP.FLP85AsyncConsensusCore.ConsensusProtocol N State Msg,
          ¬ (PNP.FLP85AsyncConsensusCore.PartiallyCorrect P ∧
            PNP.FLP85AsyncConsensusCore.TotalCorrect P)) ∧
      PNP.Scott76FixedPointAndRetractTheorem.IsRetract
        PNP.Scott76FixedPointAndRetractTheorem.recNatFunDomain ∧
      (∀ {n D : ℕ} (G : PNP.CondonSSGStoppingContractionCore.WeightedChanceSSG n D) {β : ℝ},
        0 < β → β ≤ 1 →
        ∃ vStar : Fin n → ℝ,
          PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β vStar = vStar ∧
          ∀ (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n),
            Tendsto (discreteAsyncIter
              (PNP.CondonSSGStoppingContractionCore.weightedBellmanOpR G β) sched x₀)
              atTop (nhds vStar))) ∧
    -- (2) Barrier I (Relativization) & Barrier III (Algebrization):
    ((¬ ∃ e : ℕ, ∀ A : List Bool → Bool,
        (∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
        ∃ c k : ℕ, ∀ x : List Bool, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.OracleCircuit.Sat A x)) ∧
      (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
        ¬ PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.sepOracle)
          (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (3) Barrier II (Razborov–Rudich Natural Proofs & explicit anti-large trigger equivalence):
    ((∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ n : ℕ, 4 ≤ n →
        (PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
            (PNP.ConstructiveKarpLipton.evalTable n
              (PNP.NaturalProofsBarrier.switchedHardTable n (2 ^ n - 1)))
            n (2 ^ n - 1) ↔
          PNP.NaturalProofsBarrier.switchedCollapseTrigger n = true))) ∧
    -- (4) Barrier IV (Second-Order Bounded Arithmetic `V⁰`/`VTC⁰`/`VNC¹` KPT & Witnessing):
    ((∀ {cVar xVar wVar : ℕ}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
          nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : PNP.OracleCircuit.Word → Bool)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
          fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : ℕ → ℕ → ℕ) (s : ℕ → ℕ),
          (∃ e0 : ℕ, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
          (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
          (∀ n, 1 ≤ s n) →
          (∀ n (x : PNP.OracleCircuit.Word),
            PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
              (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
          PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
          IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
            [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
            [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
              (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
            [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
      (∀ (lenTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm) fBit,
        (∀ n : ℕ,
          let N := n + (5 * n + 1) + 2 + PNP.SecondOrderBoundedArith.circuitEncLen n (5 * n + 1)
          n + (5 * n + 1) ≤
            lenTerm.evalLen (fun _ => 0) (PNP.ParisWilkieAC0FregeIndependence.singleLen N)) →
        IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 lenTerm (PNP.PichVTC0AndVNC1Unprovability.witnessedCircuitLBMatrix fBit)])) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬ PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        ¬ PNP.SATCertificate.satExists.Evalb (M := ℕ) ![])) := by
  have hbr := async_fixed_point_vs_scott76_flp85_condon_bridge.{0}
  have h3b := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hv := PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have h7w := PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence
  exact ⟨⟨hbr.2.1.1, hbr.2.2.2.2.1, hbr.2.2.2.1.2.2.2, hbr.2.2.2.2.2.1⟩,
    ⟨h3b.1.2.2, ⟨h3b.2.2.2.2.2.1, h3b.2.2.2.2.2.2⟩⟩,
    ⟨fun F hSec P => h3b.2.1.1 F hSec P,
      fun n hn => PNP.NaturalProofsBarrier.switchedHardTable_collapses_iff n hn⟩,
    ⟨fun {_ _ _} hcx hcw hxw {_ _} hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hspos hfev hRes =>
        PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
          hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hPoly hn hs hspos hfev hRes,
      hv.2.1, hcf.2.1, h7w.1⟩⟩

section
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Isolated Peano-Consistency Capstone (`async_iteration_and_four_barriers_peano_capstone`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single
capstone theorem, uniting the complete asynchronous fixed-point atlas (`Bertsekas '83`,
`Chazan–Miranker '69`, `Baudet '78`, `Frommer–Szyld '00`, `Elsner–Koltracht–Neumann '92`,
`Scott '76`, `FLP '85`, `Condon SSG`) with live
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem async_iteration_and_four_barriers_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
      spectralRadius ℂ (absMatC A) < 1 ↔
        ∀ (x₀ : Fin n → ℝ) (sched : DiscreteAsyncSchedule n),
          Tendsto (discreteAsyncIter (affineOp A 0) sched x₀) atTop (nhds 0)) ∧
    (∀ {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (ms : Multisplitting n p A),
      IsWeakRegularMultisplitting ms →
      ∀ (v : Fin n → ℝ), (∀ i, 0 < v i) → (∀ i, 0 < (A *ᵥ v) i) →
      ∀ (b xStar : Fin n → ℝ), A *ᵥ xStar = b →
      ∀ (x₀ : Fin n → ℝ) (sched : AsyncMultisplittingSchedule n p),
        Tendsto (asyncMultisplittingIter ms b sched x₀) atTop (nhds xStar)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ q : List Bool, PNP.OracleCounterexample.counterexampleOracle q =
        PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : List Bool) (m T : ℕ),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
    (PNP.SATCertificate.InNP (fun x => !PNP.SATCertificate.satWord x) ↔
      PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := ℕ) ![]) := by
  have hbr := async_fixed_point_vs_scott76_flp85_condon_bridge.{0}
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h3p := PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample
  exact ⟨hbr.2.1.1, hbr.2.2.1.1, ⟨h3p.2.1, h3p.2.2.1, h3p.2.2.2.1⟩, hgb.2.2.1.1,
    hgb.2.2.2.2.2.2⟩

end

end LiveBridges

end PNP.FrommerSzyldMultisplittingAsyncAtlas
