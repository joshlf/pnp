/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Energy + Weighted Flow Time Speed Scaling, Fenchel-Conjugate Potentials & Fairness Trilemma

This module formalizes the amortized competitive analysis and fairness limits of continuous
speed scaling for minimizing total energy plus (weighted) flow time:

1. **`AF '07` Marginal Equilibrium (`doi:10.1145/1290672.1290686`):**
   Albers and Fujiwara (*Energy-Efficient Algorithms for Flow Time Minimization*, ACM TALG 3(4),
   2007) balance instantaneous power against active weight (`P(s) = W_a`). For any convex power
   function `P` with `P(0) = 0`, we prove the general Fenchel equilibrium lower bound
   `Cost(s) = p (P(s) + w) / s ≥ p P'(s_eq)` (attained at `s_eq P'(s_eq) - P(s_eq) = w`),
   its exact quadratic specialization `P(s^*) = w` (`Cost(s^*) = 2 p √w`), and its `P(s) = s^α`
   power-balancing specialization.
2. **`BPS '10` / `BCP '13` Arbitrary-Convex Fenchel-Conjugate Potential (`2`-Competitive
   Fractional Weighted `HDF`):**
   Following Bansal, Pruhs, and Stein (`BPS '10`, `doi:10.1137/08072125x`, *Speed Scaling for
   Weighted Flow Time*, SIAM J. Comput. 39(4), 2010) and Bansal, Chan, and Pruhs (`BCP '13`,
   `doi:10.1145/2438645.2438650`, *Speed Scaling with an Arbitrary Power Function*, ACM TALG
   9(2), 2013), we define the horizontal layer-cake Fenchel-conjugate potential
   `Φ(a, o) = 2 ∫_0^B P'(P^{-1}(Z(a, o, x))) dx` over arbitrary convex power functions
   `cp : ConvexPower` (`P(0) = P'(0) = 0`). We prove exact arrival invariance (`ΔΦ = 0`), exact
   `HDF` right-derivative `-2 P'(z) s_a`, simultaneous `(HDF, OPT)` upper right-derivative
   `≤ 2 P'(z) (s_o - s_a)`, the universal pointwise amortized running inequality
   `P(s_a) + A + 2 P'(z)(s_o - s_a) ≤ 2 (P(s_o) + O)`, the exact quadratic sum-of-squares
   identity `2 (s_o^2 + O) - (2 (O + z^2) + 4 z (s_o - z)) = 2 (z - s_o)^2 ≥ 0`, and integrated
   `2`-competitiveness `E(HDF) + F^{frac}(HDF) ≤ 2 (E(OPT) + F^{frac}(OPT))` via the Fundamental
   Theorem of Calculus.
3. **`(3 + ε)` Integral `HDF`, `OPT_solo` Lower Bound & `BPS '10` `(1 + δ)`-Speedup Theorem:**
   - Unconditional superadditivity `∑_j P(s_j) ≤ P(∑_j s_j)` and `OPT_solo` lower bound
     `∑_j w_j p_j / P^{-1}(w_j) ≤ E(OPT) + F^{int}(OPT)` for every convex power function.
   - Exact `(3 + ε)` integral `HDF` competitiveness combining `(2 + ε/2)`-competitive fractional
     `HDF` at `P(s_a) = (1 + ε/2) W_a^{frac}` with `(1 + ε/2)` solo-work excess.
   - Unconditional preemptive `BPS '10` `(1 + δ)`-speedup fractional-to-integral theorem:
     for every preemptive weighted job stream, `(1 + δ)`-speed `HDF` satisfies pointwise
     `W_A^{int}(t) ≤ (1 + 1 / δ) W_B^{frac}(t)`.
4. **Fixed-Speed `Ω(√w)` Blowup (`401 / 40 > 10×`):**
   Every fixed-speed scheduler `s_0 > 0` suffers `Ω(√w)` competitive blowup under `P(s) = s^2`,
   with concrete witness `s_0 = 1, w = 400, p = 1`: `Cost(1) = 401` vs `Cost(20) = 40`, ratio
   `401 / 40 > 10`.
5. **`ALW '10` Optimality–Fairness–Robustness Trilemma (`doi:10.1145/1811039.1811044`):**
   Following Andrew, Lin, and Wierman (*Optimality, Fairness, and Robustness in Speed Scaling
   Designs*, SIGMETRICS 2010), we prove on the `(L, k)` stream that `SRPT` minimizes total flow
   (`2 k + L`, proved optimal over all feasible unit-speed schedules) while starving the large job
   to unbounded slowdown `1 + k / L`, whereas `FIFO` achieves optimal large-job slowdown `1` at
   unbounded total flow `L + k (L + 1)`. At `L = 10, k = 100`: `SRPT` achieves flow `210` with
   slowdown `11`, whereas `FIFO` suffers flow `1,110` (`1,110 / 210 > 5×`).

## Prior-Art Credit & Scope Distinction

This module formalizes *continuous-speed* convex power scaling for energy plus weighted flow
time (`s ∈ ℝ≥0`, arbitrary convex `P(s)`). It is distinct from and explicitly credits prior Lean
formalizations of discrete-slot binary on/off sleep-state power-down scheduling in
`https://github.com/gbid/power-down-scheduling` (`47eaa7460f3726879d6eef91f77db179ba0de3a9`) and
`L_2`-norm parallel makespan barriers in `joangorting/ainders-l2-makespan-barrier`
(`ffcf6a8ed06aa9e678f9b95252a6f0efa9511e3b`).
-/

namespace PNP.EnergyPlusFlowTimeAmortizedCore

open scoped BigOperators

/-! ## Section 1: Abstract Convex Power Functions & `AF '07` Marginal Equilibrium -/

/-- Abstract strictly increasing differentiable convex power function `P : ℝ≥0 → ℝ≥0` with
`P(0) = 0`, marginal power `P'`, inverse `Pinv`, supporting-tangent convexity, and continuous
composite `w ↦ P'(Pinv w)` on `[0, ∞)` (`BCP '13`). -/
structure ConvexPower where
  -- Power consumption `P(s)` at processor speed `s ≥ 0`.
  P : ℝ → ℝ
  -- Marginal power / derivative `P'(s)` at speed `s ≥ 0`.
  P' : ℝ → ℝ
  -- Inverse power `P^{-1}(w)` mapping power `w ≥ 0` to speed `s ≥ 0`.
  Pinv : ℝ → ℝ
  -- Zero speed consumes zero power.
  P_zero : P 0 = 0
  -- Zero marginal power at zero speed (holds for all `P(s) = s^α`, `α > 1`).
  P'_zero : P' 0 = 0
  -- Zero power corresponds to zero speed.
  Pinv_zero : Pinv 0 = 0
  -- Power is nonnegative on `[0, ∞)`.
  P_nonneg : ∀ s, 0 ≤ s → 0 ≤ P s
  -- Marginal power is nonnegative on `[0, ∞)`.
  P'_nonneg : ∀ s, 0 ≤ s → 0 ≤ P' s
  -- Marginal power is nondecreasing on `[0, ∞)` (convexity).
  P'_mono : ∀ s₁ s₂, 0 ≤ s₁ → s₁ ≤ s₂ → P' s₁ ≤ P' s₂
  -- Inverse power is nonnegative on `[0, ∞)`.
  Pinv_nonneg : ∀ w, 0 ≤ w → 0 ≤ Pinv w
  -- Inverse power is nondecreasing on `[0, ∞)`.
  Pinv_mono : ∀ w₁ w₂, 0 ≤ w₁ → w₁ ≤ w₂ → Pinv w₁ ≤ Pinv w₂
  -- Right inverse identity `P (Pinv w) = w` for `w ≥ 0`.
  P_Pinv : ∀ w, 0 ≤ w → P (Pinv w) = w
  -- Left inverse identity `Pinv (P s) = s` for `s ≥ 0`.
  Pinv_P : ∀ s, 0 ≤ s → Pinv (P s) = s
  -- Convex supporting tangent: `P z + P' z * (s - z) ≤ P s` for `s, z ≥ 0`.
  tangent : ∀ s z, 0 ≤ s → 0 ≤ z → P z + P' z * (s - z) ≤ P s
  -- Continuity of `w ↦ P' (Pinv w)` on `[0, ∞)` for interval integrability.
  cont_P'_Pinv : ContinuousOn (fun w => P' (Pinv w)) (Set.Ici 0)

/-- The canonical quadratic power function `P(s) = s ^ 2` (`P'(s) = 2 s`, `Pinv(w) = √w`). -/
noncomputable def quadPower : ConvexPower where
  P s := s ^ 2
  P' s := 2 * s
  Pinv w := Real.sqrt w
  P_zero := by norm_num
  P'_zero := by norm_num
  Pinv_zero := Real.sqrt_zero
  P_nonneg s _ := sq_nonneg s
  P'_nonneg s hs := by linarith
  P'_mono _ _ _ hle := by linarith
  Pinv_nonneg w _ := Real.sqrt_nonneg w
  Pinv_mono _ _ _ hle := Real.sqrt_le_sqrt hle
  P_Pinv w hw := Real.sq_sqrt hw
  Pinv_P s hs := Real.sqrt_sq hs
  tangent s z _ _ := by nlinarith [sq_nonneg (s - z)]
  cont_P'_Pinv := (continuous_const.mul Real.continuous_sqrt).continuousOn

/-- The monomial power function `P(s) = s ^ α` for any real `α > 1` (`P'(s) = α s ^ (α - 1)`,
`Pinv(w) = w ^ (1 / α)`). -/
noncomputable def rpowPower (α : ℝ) (hα : 1 < α) : ConvexPower where
  P s := s ^ α
  P' s := α * s ^ (α - 1)
  Pinv w := w ^ (1 / α)
  P_zero := Real.zero_rpow (by linarith)
  P'_zero := by rw [Real.zero_rpow (by linarith), mul_zero]
  Pinv_zero := Real.zero_rpow (one_div_ne_zero (by linarith))
  P_nonneg _ hs := Real.rpow_nonneg hs α
  P'_nonneg _ hs := mul_nonneg (by linarith) (Real.rpow_nonneg hs _)
  P'_mono _ _ hs₁ hle :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs₁ hle (by linarith)) (by linarith)
  Pinv_nonneg _ hw := Real.rpow_nonneg hw _
  Pinv_mono _ _ hw₁ hle :=
    Real.rpow_le_rpow hw₁ hle (one_div_nonneg.mpr (by linarith))
  P_Pinv w hw := by
    rw [← Real.rpow_mul hw, one_div_mul_cancel (by linarith : α ≠ 0), Real.rpow_one]
  Pinv_P s hs := by
    rw [← Real.rpow_mul hs, mul_one_div_cancel (by linarith : α ≠ 0), Real.rpow_one]
  tangent s z hs hz := by
    have hα0 : 0 < α := by linarith
    have hα1 : 0 < α - 1 := by linarith
    have hconj : Real.HolderConjugate α (α / (α - 1)) := by
      rw [Real.holderConjugate_iff]
      refine ⟨hα, ?_⟩
      field_simp [hα0.ne', hα1.ne']
      ring
    have hy := Real.young_inequality_of_nonneg hs (Real.rpow_nonneg hz (α - 1)) hconj
    have ht2 : (z ^ (α - 1)) ^ (α / (α - 1)) / (α / (α - 1)) = ((α - 1) / α) * z ^ α := by
      rw [← Real.rpow_mul hz, mul_div_cancel₀ α hα1.ne']
      field_simp [hα0.ne', hα1.ne']
    rw [ht2] at hy
    have hmul := mul_le_mul_of_nonneg_left hy hα0.le
    have hrhs : α * (s ^ α / α + (α - 1) / α * z ^ α) = s ^ α + (α - 1) * z ^ α := by
      field_simp [hα0.ne']
    have hzmul : z ^ (α - 1) * z = z ^ α := by
      by_cases hz0 : z = 0
      · subst hz0; rw [Real.zero_rpow hα1.ne', zero_mul, Real.zero_rpow hα0.ne']
      · have hzpos : 0 < z := lt_of_le_of_ne hz (Ne.symm hz0)
        calc z ^ (α - 1) * z = z ^ (α - 1) * z ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = z ^ ((α - 1) + 1) := (Real.rpow_add hzpos (α - 1) 1).symm
          _ = z ^ α := by ring_nf
    have hexp : α * z ^ (α - 1) * (s - z) = α * (s * z ^ (α - 1)) - α * (z ^ (α - 1) * z) := by
      ring
    rw [hrhs] at hmul
    rw [hexp, hzmul]
    linarith
  cont_P'_Pinv := by
    have hα0 : 0 < α := by linarith
    have hα1 : 0 < α - 1 := by linarith
    have hcont1 : ContinuousOn (fun w : ℝ => w ^ (1 / α)) (Set.Ici 0) :=
      (Real.continuous_rpow_const (one_div_nonneg.mpr hα0.le)).continuousOn
    have hcont2 : ContinuousOn (fun u : ℝ => α * u ^ (α - 1)) (Set.Ici 0) :=
      (continuous_const.mul (Real.continuous_rpow_const hα1.le)).continuousOn
    exact hcont2.comp hcont1 (fun w hw => Real.rpow_nonneg hw _)

/-- **Euler / Tangent Inequality for Convex Power (`P(s) ≤ s * P'(s)`):**
Every `cp : ConvexPower` with `P(0) = 0` satisfies `cp.P s ≤ s * cp.P' s` for all `s ≥ 0`. -/
theorem ConvexPower.P_le_mul_P' (cp : ConvexPower) {s : ℝ} (hs : 0 ≤ s) :
    cp.P s ≤ s * cp.P' s := by
  have ht := cp.tangent 0 s le_rfl hs
  rw [cp.P_zero] at ht
  linarith

/-- **Superadditivity of Every `ConvexPower` (`P(s₁) + P(s₂) ≤ P(s₁ + s₂)`):**
Because `P` is convex and `P(0) = 0`, running two workloads concurrently at combined speed
`s₁ + s₂` consumes at least as much power as the sum of their individual powers. -/
theorem ConvexPower.superadditive (cp : ConvexPower) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    cp.P s₁ + cp.P s₂ ≤ cp.P (s₁ + s₂) := by
  rcases le_total s₂ s₁ with hle | hle
  · have h1 := cp.P_le_mul_P' hs₂
    have h2 := mul_le_mul_of_nonneg_left (cp.P'_mono s₂ s₁ hs₂ hle) hs₂
    have h3 := cp.tangent (s₁ + s₂) s₁ (by linarith) hs₁
    linarith
  · have h1 := cp.P_le_mul_P' hs₁
    have h2 := mul_le_mul_of_nonneg_left (cp.P'_mono s₁ s₂ hs₁ hle) hs₁
    have h3 := cp.tangent (s₁ + s₂) s₂ (by linarith) hs₂
    linarith

/-- **Finite-Sum Superadditivity of `ConvexPower` (`∑_j P(s_j) ≤ P(∑_j s_j)`):**
For any finite index set `S` and nonnegative speeds `s : ι → ℝ`, `∑ j ∈ S, P(s j) ≤ P(∑ j ∈ S, s j)`.
-/
theorem ConvexPower.sum_P_le_P_sum {ι : Type*} [DecidableEq ι] (cp : ConvexPower)
    (S : Finset ι) (s : ι → ℝ) (hs : ∀ j ∈ S, 0 ≤ s j) :
    (∑ j ∈ S, cp.P (s j)) ≤ cp.P (∑ j ∈ S, s j) := by
  induction S using Finset.induction_on with
  | empty => simp [cp.P_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ s a := hs a (Finset.mem_insert_self a S)
    have hS0 : ∀ j ∈ S, 0 ≤ s j := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have hsum0 : 0 ≤ ∑ j ∈ S, s j := Finset.sum_nonneg hS0
    have hih := ih hS0
    have hsup := cp.superadditive ha0 hsum0
    linarith

/-- Energy plus weighted flow cost `p * (P(s) + w) / s` of processing a single job of size `p`
and weight `w` at constant speed `s > 0` under convex power function `cp`. -/
noncomputable def soloCost (cp : ConvexPower) (p w s : ℝ) : ℝ :=
  p * (cp.P s + w) / s

/-- **General `AF '07` Fenchel-Equilibrium Lower Bound:**
For any `cp : ConvexPower`, job size `p ≥ 0`, weight `w ≥ 0`, speed `s > 0`, and equilibrium speed
`s_eq > 0` solving `s_eq * P'(s_eq) - P(s_eq) = w`, we have `p * P'(s_eq) ≤ soloCost cp p w s`,
with exact equality at `s = s_eq`. -/
theorem af07_general_fenchel_lower_bound (cp : ConvexPower) {p w s s_eq : ℝ}
    (hp : 0 ≤ p) (hs : 0 < s) (hseq : 0 < s_eq)
    (heq : s_eq * cp.P' s_eq - cp.P s_eq = w) :
    p * cp.P' s_eq ≤ soloCost cp p w s ∧ soloCost cp p w s_eq = p * cp.P' s_eq := by
  constructor
  · unfold soloCost
    have htan := cp.tangent s s_eq hs.le hseq.le
    have h1 : cp.P' s_eq * s ≤ cp.P s + w := by linarith
    have h2 : cp.P' s_eq ≤ (cp.P s + w) / s := (le_div_iff₀ hs).mpr h1
    have h3 := mul_le_mul_of_nonneg_left h2 hp
    linarith [mul_div_assoc p (cp.P s + w) s]
  · unfold soloCost
    have hnum : cp.P s_eq + w = s_eq * cp.P' s_eq := by linarith
    rw [hnum]
    field_simp [hseq.ne']

/-- **`AF '07` Quadratic Marginal Equilibrium (`P(s) = W_a`):**
Under `P(s) = s^2`, the speed `s^* = √w` satisfies exact power-weight equilibrium `P(s^*) = w`,
minimizes `soloCost quadPower p w s` globally at `2 * p * √w`, and balances energy and flow
equally (`p * P(s^*) / s^* = p * w / s^* = p * √w`). -/
theorem af07_quadratic_marginal_equilibrium {p w s : ℝ} (hp : 0 ≤ p) (hw : 0 < w) (hs : 0 < s) :
    quadPower.P (Real.sqrt w) = w ∧
    2 * p * Real.sqrt w ≤ soloCost quadPower p w s ∧
    soloCost quadPower p w (Real.sqrt w) = 2 * p * Real.sqrt w ∧
    p * quadPower.P (Real.sqrt w) / Real.sqrt w = p * w / Real.sqrt w := by
  have hsqrt_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hP : quadPower.P (Real.sqrt w) = w := Real.sq_sqrt hw.le
  have heq : Real.sqrt w * quadPower.P' (Real.sqrt w) - quadPower.P (Real.sqrt w) = w := by
    simp only [quadPower]
    have hsq : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw.le
    nlinarith
  have hgen := af07_general_fenchel_lower_bound quadPower hp hs hsqrt_pos heq
  have hP' : quadPower.P' (Real.sqrt w) = 2 * Real.sqrt w := rfl
  rw [hP'] at hgen
  refine ⟨hP, ?_, ?_, ?_⟩
  · linarith [hgen.1]
  · linarith [hgen.2]
  · rw [hP]

/-- **`AF '07` Power-Law Equilibrium (`P(s) = s ^ α`, `α > 1`):**
1. The exact Fenchel-optimal speed `s^* = (w / (α - 1)) ^ (1 / α)` minimizes `soloCost` globally
   at `p * α * (w / (α - 1)) ^ ((α - 1) / α)`.
2. The `AF '07` power-balancing speed `s_AF = w ^ (1 / α)` satisfies `P(s_AF) = w` and exact
   energy-flow balance `p * P(s_AF) / s_AF = p * w / s_AF = p * w ^ ((α - 1) / α)`. -/
theorem af07_rpow_equilibrium_and_balance {α p w s : ℝ} (hα : 1 < α)
    (hp : 0 ≤ p) (hw : 0 < w) (hs : 0 < s) :
    let cp := rpowPower α hα
    let sOpt := (w / (α - 1)) ^ (1 / α)
    let sAF := w ^ (1 / α)
    p * cp.P' sOpt ≤ soloCost cp p w s ∧
    soloCost cp p w sOpt = p * cp.P' sOpt ∧
    cp.P sAF = w ∧
    soloCost cp p w sAF = 2 * p * w ^ ((α - 1) / α) := by
  intro cp sOpt sAF
  have hα0 : 0 < α := by linarith
  have hα1 : 0 < α - 1 := by linarith
  have hsOpt_pos : 0 < sOpt := Real.rpow_pos_of_pos (div_pos hw hα1) _
  have hsAF_pos : 0 < sAF := Real.rpow_pos_of_pos hw _
  have hP_sOpt : cp.P sOpt = w / (α - 1) := by
    simp only [cp, rpowPower, sOpt]
    rw [← Real.rpow_mul (div_pos hw hα1).le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hmul_sOpt : sOpt * sOpt ^ (α - 1) = sOpt ^ α := by
    calc sOpt * sOpt ^ (α - 1) = sOpt ^ (1 : ℝ) * sOpt ^ (α - 1) := by rw [Real.rpow_one]
      _ = sOpt ^ (1 + (α - 1)) := (Real.rpow_add hsOpt_pos 1 (α - 1)).symm
      _ = sOpt ^ α := by ring_nf
  have heq : sOpt * cp.P' sOpt - cp.P sOpt = w := by
    have h1 : sOpt * cp.P' sOpt = α * cp.P sOpt := by
      simp only [cp, rpowPower]
      calc sOpt * (α * sOpt ^ (α - 1)) = α * (sOpt * sOpt ^ (α - 1)) := by ring
        _ = α * sOpt ^ α := by rw [hmul_sOpt]
    rw [h1, hP_sOpt]
    field_simp [hα1.ne']
  have hgen := af07_general_fenchel_lower_bound cp hp hs hsOpt_pos heq
  have hP_sAF : cp.P sAF = w := by
    simp only [cp, rpowPower, sAF]
    rw [← Real.rpow_mul hw.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hcost_sAF : soloCost cp p w sAF = 2 * p * w ^ ((α - 1) / α) := by
    unfold soloCost
    rw [hP_sAF]
    have hdiv : w / sAF = w ^ ((α - 1) / α) := by
      simp only [sAF]
      calc w / w ^ (1 / α) = w ^ (1 : ℝ) / w ^ (1 / α) := by rw [Real.rpow_one]
        _ = w ^ (1 - 1 / α) := (Real.rpow_sub hw 1 (1 / α)).symm
        _ = w ^ ((α - 1) / α) := by
              congr 1; field_simp [hα0.ne']
    calc p * (w + w) / sAF = 2 * p * (w / sAF) := by ring
      _ = 2 * p * w ^ ((α - 1) / α) := by rw [hdiv]
  exact ⟨hgen.1, hgen.2, hP_sAF, hcost_sAF⟩

/-! ## Section 2: `BPS '10` / `BCP '13` Horizontal Layer-Cake Potential & `2`-Competitive `HDF` -/

/-- Tail remaining work `∑_{i ≥ k} a_i` in density classes at or above class `k : Fin m`. -/
def tailWork {m : ℕ} (a : Fin m → ℝ) (k : Fin m) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => k.val ≤ i.val), a i

/-- Total fractional weight `W(a) = ∑_k Δq_k * tailWork a k = ∑_i q_i * a_i`, where
`q_i = ∑_{k ≤ i} Δq_k` is the positive density of class `i`. -/
def fracWeight {m : ℕ} (Δq a : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, Δq k * tailWork a k

/-- Tail work deficit `D_k(a, o) = max 0 (tailWork a k - tailWork o k)` of `HDF` relative to `OPT`
at density threshold `k : Fin m`. -/
def tailDeficit {m : ℕ} (a o : Fin m → ℝ) (k : Fin m) : ℝ :=
  max 0 (tailWork a k - tailWork o k)

/-- Horizontal layer-cake excess weight `Z(a, o, x) = ∑_k Δq_k * max 0 (D_k(a, o) - x)` at work
depth `x ≥ 0`. -/
def layerExcess {m : ℕ} (Δq a o : Fin m → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin m, Δq k * max 0 (tailDeficit a o k - x)

/-- **`BCP '13` Horizontal Layer-Cake Fenchel-Conjugate Potential:**
`Φ_B(a, o) = 2 * ∫ x in 0..B, P'(Pinv (Z(a, o, x)))`. For any `B ≥ max_k D_k(a, o)`, this equals
the full improper integral `2 ∫_0^∞ P'(Pinv (Z(a, o, x))) dx` since `P'(Pinv 0) = 0`. -/
noncomputable def bcpPotential {m : ℕ} (cp : ConvexPower) (Δq a o : Fin m → ℝ) (B : ℝ) : ℝ :=
  2 * ∫ x in (0 : ℝ)..B, cp.P' (cp.Pinv (layerExcess Δq a o x))

/-- Nonnegativity of `layerExcess Δq a o x` whenever `Δq k ≥ 0`. -/
theorem layerExcess_nonneg {m : ℕ} {Δq a o : Fin m → ℝ} (hΔq : ∀ k, 0 ≤ Δq k) (x : ℝ) :
    0 ≤ layerExcess Δq a o x :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hΔq k) (le_max_left ..)

/-- Continuity of `x ↦ layerExcess Δq a o x`. -/
theorem layerExcess_continuous {m : ℕ} (Δq a o : Fin m → ℝ) :
    Continuous (layerExcess Δq a o) := by
  unfold layerExcess
  refine continuous_finsetSum Finset.univ fun k _ => ?_
  exact continuous_const.mul (continuous_const.max (continuous_const.sub continuous_id))

/-- Antitonicity of `x ↦ layerExcess Δq a o x` (`x₁ ≤ x₂ → Z(x₂) ≤ Z(x₁)`). -/
theorem layerExcess_antitone {m : ℕ} {Δq a o : Fin m → ℝ} (hΔq : ∀ k, 0 ≤ Δq k)
    {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) :
    layerExcess Δq a o x₂ ≤ layerExcess Δq a o x₁ := by
  unfold layerExcess
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith)) (hΔq k)

/-- `layerExcess Δq a o x = 0` for every `x` at or above all tail deficits `D_k(a, o)`. -/
theorem layerExcess_eq_zero_of_ge {m : ℕ} {Δq a o : Fin m → ℝ} {x : ℝ}
    (hB : ∀ k, tailDeficit a o k ≤ x) :
    layerExcess Δq a o x = 0 := by
  unfold layerExcess
  refine Finset.sum_eq_zero fun k _ => ?_
  have hle : tailDeficit a o k - x ≤ 0 := sub_nonpos.mpr (hB k)
  rw [max_eq_left hle, mul_zero]

/-- **Base Layer-Cake Sandwiched Weight Bounds (`W_a - W_o ≤ Z(a, o, 0) ≤ W_a`):**
At depth `x = 0`, `layerExcess Δq a o 0` lies between `fracWeight Δq a - fracWeight Δq o` and
`fracWeight Δq a` (for nonnegative `Δq`, `a`, `o`). -/
theorem layerExcess_zero_bounds {m : ℕ} {Δq a o : Fin m → ℝ}
    (hΔq : ∀ k, 0 ≤ Δq k) (ha : ∀ i, 0 ≤ a i) (ho : ∀ i, 0 ≤ o i) :
    fracWeight Δq a - fracWeight Δq o ≤ layerExcess Δq a o 0 ∧
    layerExcess Δq a o 0 ≤ fracWeight Δq a := by
  unfold fracWeight layerExcess tailDeficit
  constructor
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : Δq k * tailWork a k - Δq k * tailWork o k =
        Δq k * (tailWork a k - tailWork o k) := by ring
    rw [h1, sub_zero]
    have h2 : tailWork a k - tailWork o k ≤ max 0 (max 0 (tailWork a k - tailWork o k)) :=
      le_trans (le_max_right ..) (le_max_right ..)
    exact mul_le_mul_of_nonneg_left h2 (hΔq k)
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [sub_zero]
    have ha_k : 0 ≤ tailWork a k := Finset.sum_nonneg fun i _ => ha i
    have ho_k : 0 ≤ tailWork o k := Finset.sum_nonneg fun i _ => ho i
    have hle : max 0 (max 0 (tailWork a k - tailWork o k)) ≤ tailWork a k :=
      max_le ha_k (max_le ha_k (by linarith))
    exact mul_le_mul_of_nonneg_left hle (hΔq k)

/-- Nonnegativity of `bcpPotential` whenever `0 ≤ B` and `Δq k ≥ 0`. -/
theorem bcpPotential_nonneg {m : ℕ} (cp : ConvexPower) {Δq a o : Fin m → ℝ} {B : ℝ}
    (hΔq : ∀ k, 0 ≤ Δq k) (hB : 0 ≤ B) :
    0 ≤ bcpPotential cp Δq a o B := by
  unfold bcpPotential
  have hint : 0 ≤ ∫ x in (0 : ℝ)..B, cp.P' (cp.Pinv (layerExcess Δq a o x)) :=
    intervalIntegral.integral_nonneg hB fun x _ =>
      cp.P'_nonneg _ (cp.Pinv_nonneg _ (layerExcess_nonneg hΔq x))
  linarith

/-- Potential vanishes identically when `a = o` and `0 ≤ B` (empty initial and terminal states). -/
theorem bcpPotential_eq_zero_of_eq {m : ℕ} (cp : ConvexPower) (Δq a : Fin m → ℝ) {B : ℝ}
    (hB : 0 ≤ B) :
    bcpPotential cp Δq a a B = 0 := by
  unfold bcpPotential
  have hcongr : ∀ x ∈ Set.uIcc (0 : ℝ) B,
      cp.P' (cp.Pinv (layerExcess Δq a a x)) = 0 := by
    intro x hx
    rw [Set.uIcc_of_le hB] at hx
    have hD0 : ∀ k, tailDeficit a a k ≤ x := by
      intro k; unfold tailDeficit; simp [hx.1]
    rw [layerExcess_eq_zero_of_ge hD0, cp.Pinv_zero, cp.P'_zero]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero, mul_zero]

/-- **Exact Arrival Invariance of `bcpPotential` (`ΔΦ = 0`):**
Adding any simultaneous arrival batch `δ : Fin m → ℝ` to both `HDF` and `OPT` leaves every
tail deficit, `layerExcess`, and `bcpPotential` unchanged. -/
theorem bcpPotential_arrival_invariant {m : ℕ} (cp : ConvexPower) (Δq a o δ : Fin m → ℝ) (B : ℝ) :
    bcpPotential cp Δq (fun i => a i + δ i) (fun i => o i + δ i) B =
      bcpPotential cp Δq a o B := by
  have hD : ∀ k, tailDeficit (fun i => a i + δ i) (fun i => o i + δ i) k = tailDeficit a o k := by
    intro k
    unfold tailDeficit tailWork
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1; ring
  have hZ : ∀ x, layerExcess Δq (fun i => a i + δ i) (fun i => o i + δ i) x =
      layerExcess Δq a o x := by
    intro x; unfold layerExcess; simp_rw [hD]
  unfold bcpPotential
  simp_rw [hZ]

/-- **Exact `HDF` Shift Identity on `layerExcess`:**
When `HDF` executes `δ ≥ 0` work on its highest active density class `jstar` (`∀ i > jstar, a i = 0`,
`δ ≤ a jstar`), `layerExcess Δq a' o x = layerExcess Δq a o (x + δ)` for every `x ≥ 0`. -/
theorem layerExcess_hdf_shift {m : ℕ} {Δq a o : Fin m → ℝ}
    (ho : ∀ i, 0 ≤ o i) {jstar : Fin m} {δ : ℝ} (hδ : 0 ≤ δ)
    (hhighest : ∀ i : Fin m, jstar.val < i.val → a i = 0)
    (a' : Fin m → ℝ) (ha' : ∀ i, a' i = if i = jstar then a jstar - δ else a i)
    {x : ℝ} (hx : 0 ≤ x) :
    layerExcess Δq a' o x = layerExcess Δq a o (x + δ) := by
  unfold layerExcess
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  by_cases hkj : k.val ≤ jstar.val
  · have htw : tailWork a' k = tailWork a k - δ := by
      unfold tailWork
      have hjmem : jstar ∈ Finset.univ.filter (fun i : Fin m => k.val ≤ i.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ jstar, hkj⟩
      have hterm : ∀ i : Fin m, a' i = a i + (if i = jstar then -δ else 0) := by
        intro i; rw [ha' i]; split_ifs with h <;> (try subst h) <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      have hdelta : (∑ i ∈ Finset.univ.filter (fun i : Fin m => k.val ≤ i.val),
          if i = jstar then -δ else 0) = -δ := by
        rw [Finset.sum_ite_eq']
        simp only [hjmem, ↓reduceIte]
      rw [hdelta]; ring
    unfold tailDeficit
    rw [htw]
    -- `max 0 (max 0 (u - δ) - x) = max 0 (max 0 u - (x + δ))` for `x ≥ 0, δ ≥ 0`.
    rcases le_total (tailWork a k - tailWork o k) 0 with h0 | h0
    · have h1 : tailWork a k - δ - tailWork o k ≤ 0 := by linarith
      rw [max_eq_left h1, max_eq_left h0, max_eq_left (by linarith), max_eq_left (by linarith)]
    · rw [max_eq_right h0]
      rcases le_total (tailWork a k - tailWork o k) δ with hδle | hδle
      · rw [max_eq_left (by linarith : tailWork a k - δ - tailWork o k ≤ 0),
          max_eq_left (by linarith), max_eq_left (by linarith)]
      · rw [max_eq_right (by linarith : 0 ≤ tailWork a k - δ - tailWork o k)]
        congr 1; ring
  · have hjk : jstar.val < k.val := Nat.lt_of_not_ge hkj
    have htw_a : tailWork a k = 0 := by
      unfold tailWork
      refine Finset.sum_eq_zero fun i hi => ?_
      have hki : k.val ≤ i.val := (Finset.mem_filter.mp hi).2
      exact hhighest i (lt_of_lt_of_le hjk hki)
    have htw_a' : tailWork a' k = 0 := by
      unfold tailWork
      refine Finset.sum_eq_zero fun i hi => ?_
      have hki : k.val ≤ i.val := (Finset.mem_filter.mp hi).2
      have hne : i ≠ jstar := fun he => by subst he; omega
      simp only [ha' i, hne, ↓reduceIte]
      exact hhighest i (lt_of_lt_of_le hjk hki)
    have htw_o : 0 ≤ tailWork o k := Finset.sum_nonneg fun i _ => ho i
    have hD_a : tailDeficit a o k = 0 := by
      unfold tailDeficit; rw [htw_a]; exact max_eq_left (by linarith)
    have hD_a' : tailDeficit a' o k = 0 := by
      unfold tailDeficit; rw [htw_a']; exact max_eq_left (by linarith)
    rw [hD_a, hD_a', max_eq_left (by linarith), max_eq_left (by linarith)]

/-- **Exact `HDF` Potential Derivative (`dΦ_A / dt = -2 * P'(Pinv(Z(0))) * s_a`):**
When `HDF` works at constant speed `s_a ≥ 0` on its highest active density class while `OPT` is
frozen, `Φ_B(a(t), o)` equals `2 ∫_{t s_a}^B P'(Pinv(Z(a, o, u))) du` for small `t ≥ 0`, with
exact derivative `-2 * P'(Pinv(Z(a, o, 0))) * s_a` at `t = 0`. -/
theorem bcpPotential_hdf_exact_deriv {m : ℕ} (cp : ConvexPower) {Δq a o : Fin m → ℝ}
    (hΔq : ∀ k, 0 ≤ Δq k) (B s_a : ℝ) :
    HasDerivAt
      (fun t => 2 * ∫ u in (t * s_a)..B, cp.P' (cp.Pinv (layerExcess Δq a o u)))
      (-2 * cp.P' (cp.Pinv (layerExcess Δq a o 0)) * s_a) 0 := by
  let g : ℝ → ℝ := fun u => cp.P' (cp.Pinv (layerExcess Δq a o u))
  have hg_cont : Continuous g :=
    cp.cont_P'_Pinv.comp_continuous (layerExcess_continuous Δq a o) (layerExcess_nonneg hΔq)
  have hderiv_left : HasDerivAt (fun y => ∫ u in y..B, g u) (-g 0) (0 * s_a) := by
    rw [zero_mul]
    exact intervalIntegral.integral_hasDerivAt_left
      (hg_cont.intervalIntegrable 0 B)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds 0))
      hg_cont.continuousAt
  have hlin : HasDerivAt (fun t => t * s_a) s_a 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const s_a
  have hcomp : HasDerivAt (fun t => ∫ u in (t * s_a)..B, g u) (-g 0 * s_a) 0 := by
    simpa [Function.comp_def] using hderiv_left.comp (0 : ℝ) hlin
  have hmul : HasDerivAt (fun t => 2 * ∫ u in (t * s_a)..B, g u) (2 * (-g 0 * s_a)) 0 :=
    hcomp.const_mul 2
  convert hmul using 1
  ring

/-- **Joint Simultaneous `(HDF, OPT)` Finite-Step Upper Bound on `ΔΦ`:**
Over any small step `h > 0` where `HDF` removes `h * s_a` work from its highest active density
`jstar` (`∀ i > jstar, a i = 0`) and `OPT` removes nonnegative work `v_i ≥ 0` (`∑ v_i = h * s_o`)
across arbitrary density classes, the potential change `Φ_B(a', o') - Φ_B(a, o)` satisfies:
- If `s_o ≤ s_a`: `Φ_B(a', o') - Φ_B(a, o) ≤ -2 * ∫ u in 0..(h * (s_a - s_o)), g(Z(a, o, u))`
- If `s_a ≤ s_o`: `Φ_B(a', o') - Φ_B(a, o) ≤ 2 * (h * (s_o - s_a)) * g(Z(a, o, 0) + (∑ Δq) * h * (s_o - s_a))`
(provided `h * |s_o - s_a| ≤ B` and `∀ k, D_k(a, o) ≤ B`). -/
theorem bcpPotential_joint_step_bound {m : ℕ} (cp : ConvexPower) {Δq a o a' o' : Fin m → ℝ}
    (hΔq : ∀ k, 0 ≤ Δq k) (ho' : ∀ i, 0 ≤ o' i)
    {jstar : Fin m} {h s_a s_o B : ℝ} (hh : 0 ≤ h)
    (hB_nonneg : 0 ≤ B) (hB : ∀ k, tailDeficit a o k ≤ B)
    (hhighest : ∀ i : Fin m, jstar.val < i.val → a i = 0)
    (ha' : ∀ i, a' i = if i = jstar then a jstar - h * s_a else a i)
    (ho'_le : ∀ i, o' i ≤ o i)
    (ho'_sum : ∑ i : Fin m, (o i - o' i) = h * s_o) :
    (s_o ≤ s_a →
      bcpPotential cp Δq a' o' B - bcpPotential cp Δq a o B ≤
        -(2 * ∫ u in (0 : ℝ)..(h * (s_a - s_o)),
            cp.P' (cp.Pinv (layerExcess Δq a o u)))) ∧
    (s_a ≤ s_o → h * (s_o - s_a) ≤ B →
      bcpPotential cp Δq a' o' B - bcpPotential cp Δq a o B ≤
        2 * (h * (s_o - s_a)) *
          cp.P' (cp.Pinv (layerExcess Δq a o 0 + (∑ k : Fin m, Δq k) * (h * (s_o - s_a))))) := by
  let g : ℝ → ℝ := fun w => cp.P' (cp.Pinv w)
  have hg_mono : ∀ w₁ w₂, 0 ≤ w₁ → w₁ ≤ w₂ → g w₁ ≤ g w₂ := fun w₁ w₂ hw₁ hle =>
    cp.P'_mono _ _ (cp.Pinv_nonneg w₁ hw₁) (cp.Pinv_mono w₁ w₂ hw₁ hle)
  have hg_cont : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 ≤ f x) → Continuous (fun x => g (f x)) :=
    fun f hf hfn => cp.cont_P'_Pinv.comp_continuous hf hfn
  -- For every `k`, `OPT` decreases `tailWork o k` by at most `h * s_o`.
  have ho_tail_diff : ∀ k : Fin m, tailWork o k - tailWork o' k ≤ h * s_o := by
    intro k
    unfold tailWork
    rw [← Finset.sum_sub_distrib, ← ho'_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun i _ _ => sub_nonneg.mpr (ho'_le i))
  -- For every `k ≤ jstar`, `HDF` decreases `tailWork a k` by exactly `h * s_a`.
  have ha_tail_le : ∀ k : Fin m, k.val ≤ jstar.val → tailWork a' k = tailWork a k - h * s_a := by
    intro k hkj
    unfold tailWork
    have hjmem : jstar ∈ Finset.univ.filter (fun i : Fin m => k.val ≤ i.val) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ jstar, hkj⟩
    have hterm : ∀ i : Fin m, a' i = a i + (if i = jstar then -(h * s_a) else 0) := by
      intro i; rw [ha' i]; split_ifs with h <;> (try subst h) <;> ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [hjmem, ↓reduceIte]; ring
  -- For every `k > jstar`, `tailWork a' k = 0` so `tailDeficit a' o' k = 0`.
  have hD_above : ∀ k : Fin m, jstar.val < k.val → tailDeficit a' o' k = 0 := by
    intro k hjk
    have htw_a' : tailWork a' k = 0 := by
      unfold tailWork
      refine Finset.sum_eq_zero fun i hi => ?_
      have hki : k.val ≤ i.val := (Finset.mem_filter.mp hi).2
      have hne : i ≠ jstar := fun he => by subst he; omega
      simp only [ha' i, hne, ↓reduceIte]
      exact hhighest i (lt_of_lt_of_le hjk hki)
    have htw_o' : 0 ≤ tailWork o' k := Finset.sum_nonneg fun i _ => ho' i
    unfold tailDeficit
    rw [htw_a', max_eq_left (by linarith)]
  constructor
  · -- Case 1: `s_o ≤ s_a`. Let `d = h * (s_a - s_o) ≥ 0`; then `Z(a', o', x) ≤ Z(a, o, x + d)`.
    intro hle
    let d : ℝ := h * (s_a - s_o)
    have hd : 0 ≤ d := mul_nonneg hh (by linarith)
    have hZ_shift : ∀ x : ℝ, 0 ≤ x → layerExcess Δq a' o' x ≤ layerExcess Δq a o (x + d) := by
      intro x hx
      unfold layerExcess
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hΔq k)
      by_cases hkj : k.val ≤ jstar.val
      · have hdiff : tailWork a' k - tailWork o' k ≤ (tailWork a k - tailWork o k) - d := by
          have ha_eq := ha_tail_le k hkj
          have ho_le := ho_tail_diff k
          have : d = h * s_a - h * s_o := by ring
          linarith
        have hD_le : tailDeficit a' o' k ≤ max 0 (tailDeficit a o k - d) := by
          unfold tailDeficit
          refine max_le (le_max_left ..) ?_
          exact le_trans (by linarith [le_max_right (0 : ℝ) (tailWork a k - tailWork o k)])
            (le_max_right ..)
        have hmax_le : max 0 (tailDeficit a' o' k - x) ≤
            max 0 (max 0 (tailDeficit a o k - d) - x) :=
          max_le_max_left 0 (by linarith)
        refine le_trans hmax_le (max_le (le_max_left ..) ?_)
        rcases le_total (tailDeficit a o k) d with hkd | hkd
        · have hm0 : max 0 (tailDeficit a o k - d) = 0 := max_eq_left (by linarith)
          rw [hm0]
          linarith [le_max_left (0 : ℝ) (tailDeficit a o k - (x + d))]
        · have hm1 : max 0 (tailDeficit a o k - d) = tailDeficit a o k - d :=
            max_eq_right (by linarith)
          rw [hm1]
          linarith [le_max_right (0 : ℝ) (tailDeficit a o k - (x + d))]
      · rw [hD_above k (Nat.lt_of_not_ge hkj), max_eq_left (by linarith)]
        exact le_max_left ..
    have hcont1 := hg_cont (layerExcess Δq a' o') (layerExcess_continuous ..) (layerExcess_nonneg hΔq)
    have hcont2 := hg_cont (layerExcess Δq a o) (layerExcess_continuous ..) (layerExcess_nonneg hΔq)
    have hcont2_sh : Continuous (fun x => g (layerExcess Δq a o (x + d))) :=
      hcont2.comp (continuous_id.add continuous_const)
    have hint_le : (∫ x in (0 : ℝ)..B, g (layerExcess Δq a' o' x)) ≤
        ∫ x in (0 : ℝ)..B, g (layerExcess Δq a o (x + d)) :=
      intervalIntegral.integral_mono_on hB_nonneg (hcont1.intervalIntegrable 0 B)
        (hcont2_sh.intervalIntegrable 0 B) fun x hx =>
        hg_mono _ _ (layerExcess_nonneg hΔq x) (hZ_shift x hx.1)
    have hcomp_shift : (∫ x in (0 : ℝ)..B, g (layerExcess Δq a o (x + d))) =
        ∫ u in d..(B + d), g (layerExcess Δq a o u) := by
      simpa [zero_add] using
        intervalIntegral.integral_comp_add_right (fun u => g (layerExcess Δq a o u)) d (a := 0) (b := B)
    have htail_zero : (∫ u in B..(B + d), g (layerExcess Δq a o u)) = 0 := by
      have hcongr : ∀ u ∈ Set.uIcc B (B + d), g (layerExcess Δq a o u) = 0 := by
        intro u hu
        rw [Set.uIcc_of_le (by linarith : B ≤ B + d)] at hu
        have hZ0 : layerExcess Δq a o u = 0 :=
          layerExcess_eq_zero_of_ge fun k => le_trans (hB k) hu.1
        simp [g, hZ0, cp.Pinv_zero, cp.P'_zero]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hsplit1 :
        (∫ u in (0 : ℝ)..d, g (layerExcess Δq a o u)) +
          (∫ u in d..(B + d), g (layerExcess Δq a o u)) =
          ∫ u in (0 : ℝ)..(B + d), g (layerExcess Δq a o u) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont2.intervalIntegrable 0 d) (hcont2.intervalIntegrable d (B + d))
    have hsplit2 :
        (∫ u in (0 : ℝ)..B, g (layerExcess Δq a o u)) +
          (∫ u in B..(B + d), g (layerExcess Δq a o u)) =
          ∫ u in (0 : ℝ)..(B + d), g (layerExcess Δq a o u) :=
      intervalIntegral.integral_add_adjacent_intervals
        (hcont2.intervalIntegrable 0 B) (hcont2.intervalIntegrable B (B + d))
    unfold bcpPotential
    change 2 * (∫ x in (0 : ℝ)..B, g (layerExcess Δq a' o' x)) -
      2 * (∫ x in (0 : ℝ)..B, g (layerExcess Δq a o x)) ≤
      -(2 * ∫ u in (0 : ℝ)..d, g (layerExcess Δq a o u))
    linarith
  · -- Case 2: `s_a ≤ s_o` and `d = h * (s_o - s_a) ≤ B`.
    intro hle hdB
    let d : ℝ := h * (s_o - s_a)
    have hd : 0 ≤ d := mul_nonneg hh (by linarith)
    have hD_step : ∀ k : Fin m, tailDeficit a' o' k ≤ tailDeficit a o k + d := by
      intro k
      by_cases hkj : k.val ≤ jstar.val
      · have ha_eq := ha_tail_le k hkj
        have ho_le := ho_tail_diff k
        have hd_eq : d = h * s_o - h * s_a := by ring
        unfold tailDeficit
        refine max_le (by linarith [le_max_left (0 : ℝ) (tailWork a k - tailWork o k)]) ?_
        linarith [le_max_right (0 : ℝ) (tailWork a k - tailWork o k)]
      · rw [hD_above k (Nat.lt_of_not_ge hkj)]
        unfold tailDeficit
        linarith [le_max_left (0 : ℝ) (tailWork a k - tailWork o k)]
    have hZ_right : ∀ x : ℝ, d ≤ x → layerExcess Δq a' o' x ≤ layerExcess Δq a o (x - d) := by
      intro x _
      unfold layerExcess
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hΔq k)
      exact max_le_max_left 0 (by linarith [hD_step k])
    have hZ_left : ∀ x : ℝ, 0 ≤ x →
        layerExcess Δq a' o' x ≤ layerExcess Δq a o 0 + (∑ k : Fin m, Δq k) * d := by
      intro x hx
      unfold layerExcess
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 : max 0 (tailDeficit a' o' k - x) ≤ max 0 (tailDeficit a o k - 0) + d := by
        have hDnn : 0 ≤ tailDeficit a o k := le_max_left ..
        rw [sub_zero, max_eq_right hDnn]
        exact max_le (by linarith) (by linarith [hD_step k])
      have := mul_le_mul_of_nonneg_left h1 (hΔq k)
      linarith
    have hcont1 := hg_cont (layerExcess Δq a' o') (layerExcess_continuous ..) (layerExcess_nonneg hΔq)
    have hcont2 := hg_cont (layerExcess Δq a o) (layerExcess_continuous ..) (layerExcess_nonneg hΔq)
    have hcont2_sh : Continuous (fun x => g (layerExcess Δq a o (x - d))) :=
      hcont2.comp (continuous_id.sub continuous_const)
    have hsplit_lhs :
        (∫ x in (0 : ℝ)..B, g (layerExcess Δq a' o' x)) =
          (∫ x in (0 : ℝ)..d, g (layerExcess Δq a' o' x)) +
            ∫ x in d..B, g (layerExcess Δq a' o' x) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont1.intervalIntegrable 0 d) (hcont1.intervalIntegrable d B)).symm
    have hint_left :
        (∫ x in (0 : ℝ)..d, g (layerExcess Δq a' o' x)) ≤
          d * g (layerExcess Δq a o 0 + (∑ k : Fin m, Δq k) * d) := by
      have hle_int := intervalIntegral.integral_mono_on hd (hcont1.intervalIntegrable 0 d)
        (intervalIntegrable_const (μ := MeasureTheory.volume)) fun x hx =>
        hg_mono _ _ (layerExcess_nonneg hΔq x) (hZ_left x hx.1)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle_int
      exact hle_int
    have hint_right :
        (∫ x in d..B, g (layerExcess Δq a' o' x)) ≤
          ∫ u in (0 : ℝ)..(B - d), g (layerExcess Δq a o u) := by
      have h1 : (∫ x in d..B, g (layerExcess Δq a' o' x)) ≤
          ∫ x in d..B, g (layerExcess Δq a o (x - d)) :=
        intervalIntegral.integral_mono_on hdB
          (hcont1.intervalIntegrable d B) (hcont2_sh.intervalIntegrable d B) fun x hx =>
          hg_mono _ _ (layerExcess_nonneg hΔq x) (hZ_right x hx.1)
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun u => g (layerExcess Δq a o u)) d (a := d) (b := B)
      rw [sub_self] at hsub
      rwa [hsub] at h1
    have hsplit_rhs :
        (∫ u in (0 : ℝ)..(B - d), g (layerExcess Δq a o u)) ≤
          ∫ u in (0 : ℝ)..B, g (layerExcess Δq a o u) := by
      have hadd :
          (∫ u in (0 : ℝ)..(B - d), g (layerExcess Δq a o u)) +
            (∫ u in (B - d)..B, g (layerExcess Δq a o u)) =
            ∫ u in (0 : ℝ)..B, g (layerExcess Δq a o u) :=
        intervalIntegral.integral_add_adjacent_intervals
          (hcont2.intervalIntegrable 0 (B - d)) (hcont2.intervalIntegrable (B - d) B)
      have htail_nn : 0 ≤ ∫ u in (B - d)..B, g (layerExcess Δq a o u) :=
        intervalIntegral.integral_nonneg (by linarith) fun u _ =>
          cp.P'_nonneg _ (cp.Pinv_nonneg _ (layerExcess_nonneg hΔq u))
      linarith
    unfold bcpPotential
    change 2 * (∫ x in (0 : ℝ)..B, g (layerExcess Δq a' o' x)) -
      2 * (∫ x in (0 : ℝ)..B, g (layerExcess Δq a o x)) ≤
      2 * d * g (layerExcess Δq a o 0 + (∑ k : Fin m, Δq k) * d)
    linarith

/-- **Universal `BCP '13` Pointwise Amortized Running Inequality (Arbitrary Convex `P`):**
For every `cp : ConvexPower`, active fractional weights `A ≥ 0`, `O ≥ 0`, layer-cake excess
`Z0 ∈ [max 0 (A - O), A]`, `HDF` speed `s_a = cp.Pinv A` (so `P(s_a) = A`), reference speed
`z = cp.Pinv Z0`, and arbitrary `OPT` speed `s_o ≥ 0`:
`cp.P s_a + A + 2 * cp.P' z * (s_o - s_a) ≤ 2 * (cp.P s_o + O)`. -/
theorem bcp13_pointwise_amortized_ineq (cp : ConvexPower) {A O Z0 s_o : ℝ}
    (hA : 0 ≤ A) (hZ0_nn : 0 ≤ Z0) (hZ0_lb : A - O ≤ Z0) (hZ0_ub : Z0 ≤ A) (hs_o : 0 ≤ s_o) :
    let s_a := cp.Pinv A
    let z := cp.Pinv Z0
    cp.P s_a + A + 2 * cp.P' z * (s_o - s_a) ≤ 2 * (cp.P s_o + O) := by
  intro s_a z
  have hz_nn : 0 ≤ z := cp.Pinv_nonneg Z0 hZ0_nn
  have hz_le_sa : z ≤ s_a := cp.Pinv_mono Z0 A hZ0_nn hZ0_ub
  have hPsa : cp.P s_a = A := cp.P_Pinv A hA
  have hPz : cp.P z = Z0 := cp.P_Pinv Z0 hZ0_nn
  have htan := cp.tangent s_o z hs_o hz_nn
  have hP'z_nn : 0 ≤ cp.P' z := cp.P'_nonneg z hz_nn
  have hslack : 0 ≤ 2 * cp.P' z * (s_a - z) := mul_nonneg (by linarith) (by linarith)
  have hident :
      2 * (cp.P s_o + O) - (cp.P s_a + A + 2 * cp.P' z * (s_o - s_a)) =
        2 * (cp.P s_o - cp.P z - cp.P' z * (s_o - z)) +
          2 * (cp.P z + O - A) + 2 * cp.P' z * (s_a - z) := by
    rw [hPsa]; ring
  rw [hPz] at hident htan
  linarith

/-- **Scaled `(2 + δ)` Pointwise Amortized Inequality for `P(s_a) = (1 + δ) A` (`δ ≥ 0`):**
Running `HDF` at speed `s_a = cp.Pinv ((1 + δ) * A)` with potential scaled by `(2 + δ)` satisfies
`cp.P s_a + A + (2 + δ) * cp.P' z * (s_o - s_a) ≤ (2 + δ) * (cp.P s_o + O)` for every
`cp : ConvexPower` and `δ ≥ 0`. -/
theorem bcp13_scaled_pointwise_amortized_ineq (cp : ConvexPower) {δ A O Z0 s_o : ℝ}
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hZ0_nn : 0 ≤ Z0) (hZ0_lb : A - O ≤ Z0) (hZ0_ub : Z0 ≤ A)
    (hs_o : 0 ≤ s_o) :
    let s_a := cp.Pinv ((1 + δ) * A)
    let z := cp.Pinv Z0
    cp.P s_a + A + (2 + δ) * cp.P' z * (s_o - s_a) ≤ (2 + δ) * (cp.P s_o + O) := by
  intro s_a z
  have h1δA : 0 ≤ (1 + δ) * A := mul_nonneg (by linarith) hA
  have hz_nn : 0 ≤ z := cp.Pinv_nonneg Z0 hZ0_nn
  have hz_le_sa : z ≤ s_a := cp.Pinv_mono Z0 ((1 + δ) * A) hZ0_nn (by nlinarith)
  have hPsa : cp.P s_a = (1 + δ) * A := cp.P_Pinv _ h1δA
  have hPz : cp.P z = Z0 := cp.P_Pinv Z0 hZ0_nn
  have htan := cp.tangent s_o z hs_o hz_nn
  have hP'z_nn : 0 ≤ cp.P' z := cp.P'_nonneg z hz_nn
  have hterm1 : 0 ≤ (2 + δ) * (cp.P s_o - cp.P z - cp.P' z * (s_o - z)) :=
    mul_nonneg (by linarith) (by linarith)
  have hterm2 : 0 ≤ (2 + δ) * (cp.P z + O - A) :=
    mul_nonneg (by linarith) (by rw [hPz]; linarith)
  have hterm3 : 0 ≤ (2 + δ) * cp.P' z * (s_a - z) :=
    mul_nonneg (mul_nonneg (by linarith) hP'z_nn) (by linarith)
  have hident :
      (2 + δ) * (cp.P s_o + O) - (cp.P s_a + A + (2 + δ) * cp.P' z * (s_o - s_a)) =
        (2 + δ) * (cp.P s_o - cp.P z - cp.P' z * (s_o - z)) +
          (2 + δ) * (cp.P z + O - A) + (2 + δ) * cp.P' z * (s_a - z) := by
    rw [hPsa]; ring
  linarith

/-- **Exact Quadratic Sum-of-Squares Witness (`P(s) = s ^ 2`):**
At the tight boundary `A = O + z^2`, `s_a = √A`, `P'(z) = 2 z`, the amortized running slack
reduces to the exact nonnegative square `2 * (z - s_o) ^ 2 ≥ 0`:
`2 * (s_o ^ 2 + O) - (2 * (O + z ^ 2) + 4 * z * (s_o - z)) = 2 * (z - s_o) ^ 2 ≥ 0`. -/
theorem bcp13_quadratic_sos_witness (s_o O z : ℝ) :
    2 * (s_o ^ 2 + O) - (2 * (O + z ^ 2) + 4 * z * (s_o - z)) = 2 * (z - s_o) ^ 2 ∧
    0 ≤ 2 * (z - s_o) ^ 2 := by
  exact ⟨by ring, by positivity⟩

/-- A continuous-time piecewise-differentiable trajectory of `HDF` vs. `OPT` across `N`
arrival-free intervals `[t k, t (k + 1)]` with continuous energy/flow rates, potential `Φ`,
arrival jumps preserving `Φ` (`ΔΦ = 0`), `Φ(start) = 0`, `Φ(end) ≥ 0`, and phasewise amortized
drift `rateA + Φ' ≤ c * rateO`. -/
structure AmortizedTrajectory (N : ℕ) (c : ℝ) where
  -- Endpoint times `t_0 ≤ t_1 ≤ ... ≤ t_N` bounding arrival-free phases.
  t : Fin (N + 1) → ℝ
  -- Monotonicity of phase timestamps.
  ht_mono : ∀ k : Fin N, t k.castSucc ≤ t k.succ
  -- Phasewise instantaneous cost rate `P(s_a(u)) + W_a(u)` of the online algorithm.
  rateA : Fin N → ℝ → ℝ
  -- Phasewise instantaneous cost rate `P(s_o(u)) + W_o(u)` of the offline adversary.
  rateO : Fin N → ℝ → ℝ
  -- Continuity of `rateA k` on phase `k`.
  hrateA_cont : ∀ k : Fin N, ContinuousOn (rateA k) (Set.Icc (t k.castSucc) (t k.succ))
  -- Continuity of `rateO k` on phase `k`.
  hrateO_cont : ∀ k : Fin N, ContinuousOn (rateO k) (Set.Icc (t k.castSucc) (t k.succ))
  -- Phasewise potential function `Φ_k(u)` and its derivative `Φ'_k(u)`.
  Φ : Fin N → ℝ → ℝ
  -- Derivative of `Φ_k` on phase `k`.
  Φ' : Fin N → ℝ → ℝ
  -- Differentiability of `Φ_k` on `[t_k, t_{k+1}]`.
  hΦ_deriv : ∀ k : Fin N, ∀ u ∈ Set.Icc (t k.castSucc) (t k.succ),
    HasDerivAt (Φ k) (Φ' k u) u
  -- Continuity of `Φ'_k` on `[t_k, t_{k+1}]`.
  hΦ'_cont : ∀ k : Fin N, ContinuousOn (Φ' k) (Set.Icc (t k.castSucc) (t k.succ))
  -- Pointwise amortized drift inequality on every phase `k`.
  hdrift : ∀ k : Fin N, ∀ u ∈ Set.Icc (t k.castSucc) (t k.succ),
    rateA k u + Φ' k u ≤ c * rateO k u
  -- Arrival-boundary potential non-increase across consecutive phases (`ΔΦ ≤ 0`).
  hjump : ∀ (k : ℕ) (hk : k + 1 < N),
    Φ ⟨k + 1, hk⟩ (t ⟨k + 1, Nat.lt_succ_of_lt hk⟩) ≤
      Φ ⟨k, Nat.lt_of_succ_lt hk⟩ (t ⟨k + 1, Nat.lt_succ_of_lt hk⟩)
  -- Initial potential is nonpositive (`0` on empty system).
  hinit : ∀ (hN : 0 < N), Φ ⟨0, hN⟩ (t 0) ≤ 0
  -- Terminal potential is nonnegative.
  hfinal : ∀ (hN : 0 < N), 0 ≤ Φ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ (t (Fin.last N))

/-- **FTC Integration Theorem for `AmortizedTrajectory` (`BCP '13` `2`-Competitive Fractional `HDF`):**
Integrating the phasewise amortized running inequality `rateA + Φ' ≤ c * rateO` across all `N`
phases via the Fundamental Theorem of Calculus and telescoping across arrival jumps yields
`∑_k ∫_{t_k}^{t_{k+1}} rateA ≤ c * ∑_k ∫_{t_k}^{t_{k+1}} rateO`. Setting `c = 2` gives exact
`2`-competitiveness for fractional weighted flow + energy under arbitrary convex `P`. -/
theorem bcp13_amortized_trajectory_competitive {N : ℕ} {c : ℝ} (tr : AmortizedTrajectory N c) :
    (∑ k : Fin N, ∫ u in (tr.t k.castSucc)..(tr.t k.succ), tr.rateA k u) ≤
      c * ∑ k : Fin N, ∫ u in (tr.t k.castSucc)..(tr.t k.succ), tr.rateO k u := by
  by_cases hN : N = 0
  · subst hN; simp
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    -- Phasewise FTC bound: `∫ rateA + (Φ(t_{k+1}) - Φ(t_k)) ≤ c * ∫ rateO`.
    have hphase : ∀ k : Fin N,
        (∫ u in (tr.t k.castSucc)..(tr.t k.succ), tr.rateA k u) +
          (tr.Φ k (tr.t k.succ) - tr.Φ k (tr.t k.castSucc)) ≤
          c * ∫ u in (tr.t k.castSucc)..(tr.t k.succ), tr.rateO k u := by
      intro k
      have hle := tr.ht_mono k
      have hIcc : Set.uIcc (tr.t k.castSucc) (tr.t k.succ) =
          Set.Icc (tr.t k.castSucc) (tr.t k.succ) := Set.uIcc_of_le hle
      have hintA : IntervalIntegrable (tr.rateA k) MeasureTheory.volume
          (tr.t k.castSucc) (tr.t k.succ) :=
        (hIcc ▸ tr.hrateA_cont k).intervalIntegrable
      have hintO : IntervalIntegrable (tr.rateO k) MeasureTheory.volume
          (tr.t k.castSucc) (tr.t k.succ) :=
        (hIcc ▸ tr.hrateO_cont k).intervalIntegrable
      have hintΦ' : IntervalIntegrable (tr.Φ' k) MeasureTheory.volume
          (tr.t k.castSucc) (tr.t k.succ) :=
        (hIcc ▸ tr.hΦ'_cont k).intervalIntegrable
      have hftc : (∫ u in (tr.t k.castSucc)..(tr.t k.succ), tr.Φ' k u) =
          tr.Φ k (tr.t k.succ) - tr.Φ k (tr.t k.castSucc) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun u hu => tr.hΦ_deriv k u (hIcc ▸ hu)) hintΦ'
      have hmono := intervalIntegral.integral_mono_on hle
        (hintA.add hintΦ') (hintO.const_mul c) (fun u hu => tr.hdrift k u hu)
      rw [intervalIntegral.integral_add hintA hintΦ', intervalIntegral.integral_const_mul, hftc]
        at hmono
      exact hmono
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hphase k
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    -- Telescope `∑_k (Φ_k(t_{k+1}) - Φ_k(t_k)) ≥ Φ_{N-1}(t_N) - Φ_0(t_0) ≥ 0`.
    have htele :
        tr.Φ ⟨N - 1, Nat.sub_lt hNpos Nat.one_pos⟩ (tr.t (Fin.last N)) -
          tr.Φ ⟨0, hNpos⟩ (tr.t 0) ≤
          ∑ k : Fin N, (tr.Φ k (tr.t k.succ) - tr.Φ k (tr.t k.castSucc)) := by
      -- Prove by induction on `m` (`1 ≤ m ≤ N`) over prefix `{0, ..., m - 1}`.
      suffices hpref : ∀ m : ℕ, (hm1 : 0 < m) → (hmN : m ≤ N) →
          tr.Φ ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hm1 Nat.one_pos) hmN⟩
              (tr.t ⟨m, Nat.lt_succ_of_le hmN⟩) -
            tr.Φ ⟨0, hNpos⟩ (tr.t 0) ≤
            ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val < m),
              (tr.Φ k (tr.t k.succ) - tr.Φ k (tr.t k.castSucc)) by
        have hfull := hpref N hNpos le_rfl
        have hflt : Finset.univ.filter (fun k : Fin N => k.val < N) = Finset.univ := by
          ext k; simp
        rw [hflt] at hfull
        exact hfull
      intro m
      induction m with
      | zero => intro hm1; exact absurd hm1 (Nat.lt_irrefl 0)
      | succ r ih =>
        intro _ hrN
        by_cases hr0 : r = 0
        · subst hr0
          have hflt : Finset.univ.filter (fun k : Fin N => k.val < 1) = {⟨0, hNpos⟩} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hk
              have hk0 : k.val = 0 := by omega
              exact Fin.ext hk0
            · rintro rfl; exact Nat.one_pos
          rw [hflt, Finset.sum_singleton]
          exact le_rfl
        · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
          have hih := ih hrpos (Nat.le_of_succ_le hrN)
          let kr : Fin N := ⟨r, hrN⟩
          have hdisj : Disjoint
              (Finset.univ.filter (fun k : Fin N => k.val < r)) ({kr} : Finset (Fin N)) := by
            rw [Finset.disjoint_singleton_right]
            simp [kr]
          have hunion :
              Finset.univ.filter (fun k : Fin N => k.val < r) ∪ {kr} =
                Finset.univ.filter (fun k : Fin N => k.val < r + 1) := by
            ext k
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_singleton, kr]
            constructor
            · rintro (h | rfl); omega; exact Nat.lt_succ_self r
            · intro hlt
              by_cases hkr : k.val = r
              · exact Or.inr (Fin.ext hkr)
              · exact Or.inl (by omega)
          rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
          have hrm1 : r - 1 + 1 = r := Nat.sub_add_cancel hrpos
          have hjump_r := tr.hjump (r - 1) (by omega : r - 1 + 1 < N)
          have hfeq1 : (⟨r - 1 + 1, by omega⟩ : Fin N) = kr := Fin.ext hrm1
          have hfeq2 : (⟨r - 1 + 1, Nat.lt_succ_of_lt (by omega : r - 1 + 1 < N)⟩ : Fin (N + 1)) =
              kr.castSucc := Fin.ext hrm1
          have hfeq3 : (⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hrN)⟩ : Fin (N + 1)) =
              kr.castSucc := Fin.ext rfl
          have hfeq4 : (⟨r + 1, Nat.lt_succ_of_le hrN⟩ : Fin (N + 1)) = kr.succ := Fin.ext rfl
          rw [hfeq1, hfeq2] at hjump_r
          rw [hfeq3] at hih
          have hfeq5 : (⟨r + 1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.succ_pos r) Nat.one_pos) hrN⟩ :
              Fin N) = kr := Fin.ext (by simp [kr])
          rw [hfeq5, hfeq4]
          linarith
    have hinit := tr.hinit hNpos
    have hfinal := tr.hfinal hNpos
    linarith

/-! ## Section 3: `OPT_solo` Lower Bound, `(3 + ε)` Integral `HDF` & `BPS '10` `(1 + δ)`-Speedup -/

/-- **Single-Slot Solo Energy + Weight Lower Bound for Arbitrary Convex `P`:**
For every `cp : ConvexPower`, weight `w > 0`, and speed `s ≥ 0`,
`s * (w / cp.Pinv w) ≤ cp.P s + w` (exact factor `1` for every convex `P` with `P(0) = 0`). -/
theorem ConvexPower.solo_slot_lower_bound (cp : ConvexPower) {w s : ℝ}
    (hw : 0 < w) (hs : 0 ≤ s) :
    s * (w / cp.Pinv w) ≤ cp.P s + w := by
  have hPinv_pos : 0 < cp.Pinv w := by
    have hnn := cp.Pinv_nonneg w hw.le
    by_contra hnp
    push Not at hnp
    have hz : cp.Pinv w = 0 := le_antisymm hnp hnn
    have hPw := cp.P_Pinv w hw.le
    rw [hz, cp.P_zero] at hPw
    linarith
  rcases le_total s (cp.Pinv w) with hle | hle
  · have hdiv : s / cp.Pinv w ≤ 1 := (div_le_one hPinv_pos).mpr hle
    have h1 : s * (w / cp.Pinv w) ≤ w := by
      have : s * (w / cp.Pinv w) = (s / cp.Pinv w) * w := by ring
      rw [this]
      nlinarith
    linarith [cp.P_nonneg s hs]
  · have hPinv_eq : cp.P (cp.Pinv w) = w := cp.P_Pinv w hw.le
    have heuler := cp.P_le_mul_P' hPinv_pos.le
    rw [hPinv_eq] at heuler
    have hslope : w / cp.Pinv w ≤ cp.P' (cp.Pinv w) := (div_le_iff₀ hPinv_pos).mpr (by linarith)
    have htan := cp.tangent s (cp.Pinv w) hs hPinv_pos.le
    rw [hPinv_eq] at htan
    have hmul := mul_le_mul_of_nonneg_right hslope (by linarith : 0 ≤ s - cp.Pinv w)
    have hident : w + (w / cp.Pinv w) * (s - cp.Pinv w) = s * (w / cp.Pinv w) := by
      field_simp [hPinv_pos.ne']; ring
    linarith

/-- **Unconditional `OPT_solo` Lower Bound for Integral Energy + Weighted Flow Time:**
For every `cp : ConvexPower`, `n` jobs with positive weights `w j > 0` and sizes `p j ≥ 0`,
and every feasible discrete schedule over `T` positive-duration slots `Δ t > 0` with per-job work
allocations `x j t ≥ 0` (`∑_t x j t = p j`), active indicators `alive j t` (`x j t > 0 → alive j t`),
and combined slot speeds `s t = (∑_j x j t) / Δ t`:
`∑ j, w j * p j / cp.Pinv (w j) ≤ E(OPT) + F^{int}(OPT)`. -/
theorem opt_solo_lower_bound_all_convex {T n : ℕ} (cp : ConvexPower)
    {Δ : Fin T → ℝ} (hΔ : ∀ t, 0 < Δ t)
    {w p : Fin n → ℝ} (hw : ∀ j, 0 < w j)
    {x : Fin n → Fin T → ℝ} (hx_nn : ∀ j t, 0 ≤ x j t)
    (hx_comp : ∀ j, ∑ t : Fin T, x j t = p j)
    (alive : Fin n → Fin T → Prop) [∀ j t, Decidable (alive j t)]
    (halive : ∀ j t, 0 < x j t → alive j t) :
    (∑ j : Fin n, w j * p j / cp.Pinv (w j)) ≤
      (∑ t : Fin T, Δ t * cp.P ((∑ j : Fin n, x j t) / Δ t)) +
        ∑ t : Fin T, Δ t * (∑ j : Fin n, if alive j t then w j else 0) := by
  -- Step 1: Superadditivity of `cp.P` splits slot power into per-job solo powers `P(x j t / Δ t)`.
  have hsuper : ∀ t : Fin T,
      (∑ j : Fin n, cp.P (x j t / Δ t)) ≤ cp.P ((∑ j : Fin n, x j t) / Δ t) := by
    intro t
    have hsum_div : (∑ j : Fin n, x j t / Δ t) = (∑ j : Fin n, x j t) / Δ t := by
      rw [← Finset.sum_div]
    rw [← hsum_div]
    exact cp.sum_P_le_P_sum Finset.univ (fun j => x j t / Δ t)
      (fun j _ => div_nonneg (hx_nn j t) (hΔ t).le)
  -- Step 2: Per-(j, t) solo lower bound `x j t * (w j / Pinv (w j)) ≤ Δ t * (P(x j t / Δ t) + alive * w j)`.
  have hcell : ∀ j : Fin n, ∀ t : Fin T,
      x j t * (w j / cp.Pinv (w j)) ≤
        Δ t * cp.P (x j t / Δ t) + Δ t * (if alive j t then w j else 0) := by
    intro j t
    by_cases hxz : x j t = 0
    · rw [hxz, zero_mul, zero_div, cp.P_zero, mul_zero, zero_add]
      split_ifs
      · exact mul_nonneg (hΔ t).le (hw j).le
      · rw [mul_zero]
    · have hxpos : 0 < x j t := lt_of_le_of_ne (hx_nn j t) (Ne.symm hxz)
      have ha : alive j t := halive j t hxpos
      simp only [ha, ↓reduceIte]
      have hsolo := cp.solo_slot_lower_bound (hw j) (div_nonneg (hx_nn j t) (hΔ t).le)
      have hmul := mul_le_mul_of_nonneg_left hsolo (hΔ t).le
      have hcancel : Δ t * (x j t / Δ t * (w j / cp.Pinv (w j))) =
          x j t * (w j / cp.Pinv (w j)) := by field_simp [(hΔ t).ne']
      linarith
  calc (∑ j : Fin n, w j * p j / cp.Pinv (w j))
      = ∑ j : Fin n, ∑ t : Fin T, x j t * (w j / cp.Pinv (w j)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul, hx_comp j]; ring
    _ ≤ ∑ j : Fin n, ∑ t : Fin T,
          (Δ t * cp.P (x j t / Δ t) + Δ t * (if alive j t then w j else 0)) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun t _ => hcell j t
    _ = ∑ t : Fin T, ∑ j : Fin n,
          (Δ t * cp.P (x j t / Δ t) + Δ t * (if alive j t then w j else 0)) := Finset.sum_comm
    _ = (∑ t : Fin T, Δ t * ∑ j : Fin n, cp.P (x j t / Δ t)) +
          ∑ t : Fin T, Δ t * (∑ j : Fin n, if alive j t then w j else 0) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (∑ t : Fin T, Δ t * cp.P ((∑ j : Fin n, x j t) / Δ t)) +
          ∑ t : Fin T, Δ t * (∑ j : Fin n, if alive j t then w j else 0) :=
          add_le_add
            (Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hsuper t) (hΔ t).le) le_rfl

/-- **Exact `(3 + ε)` Integral `HDF` Competitiveness (`BCP '13`):**
Combining `(2 + ε / 2)`-competitive fractional weighted flow + energy with `(1 + ε / 2)` times
the unconditional `OPT_solo` lower bound yields `E(A) + F^{int}(A) ≤ (3 + ε) * (E(O) + F^{int}(O))`
for every `ε > 0` and every convex power function `cp : ConvexPower`. -/
theorem bcp13_integral_hdf_three_plus_eps {ε E_A F_A_frac F_A_int E_O F_O_frac F_O_int soloSum : ℝ}
    (hε : 0 < ε)
    (hfrac_comp : E_A + F_A_frac ≤ (2 + ε / 2) * (E_O + F_O_frac))
    (hfrac_le_int : F_O_frac ≤ F_O_int)
    (hsolo_lb : soloSum ≤ E_O + F_O_int)
    (hint_excess : F_A_int - F_A_frac ≤ (1 + ε / 2) * soloSum) :
    E_A + F_A_int ≤ (3 + ε) * (E_O + F_O_int) := by
  have h1 : E_A + F_A_frac ≤ (2 + ε / 2) * (E_O + F_O_int) := by nlinarith
  have h2 : F_A_int - F_A_frac ≤ (1 + ε / 2) * (E_O + F_O_int) := by nlinarith
  linarith

/-- **`BPS '10` Preemptive `(1 + δ)`-Speedup Fractional-to-Integral Theorem:**
For any preemptive weighted job stream with density classes `k : Fin m` (`Δq k ≥ 0`), any speedup
`δ > 0`, and any time `t`: if `A` (running `HDF` at speed `(1 + δ) s_B`) had its last idle-above-`k`
time `t_0 ≤ t` so that all jobs of density `≥ k` unfinished in `A` at time `t` belong to the
arrival set `S_k` on `[t_0, t]` of total volume `pS k ≥ 0`, `A` executed volume `(1 + δ) * vB k ≤ pS k`
exclusively from `S_k`, and `B` executed at most `vB k` from `S_k` (so `remB k ≥ pS k - vB k`),
then `A`'s integral remaining weight is bounded pointwise by `(1 + 1 / δ)` times `B`'s fractional
remaining weight:
`∑_k Δq_k * intA k ≤ (1 + 1 / δ) * ∑_k Δq_k * remB k`. -/
theorem bps10_hdf_speedup_frac_to_int {m : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {Δq intA pS vB remB : Fin m → ℝ}
    (hΔq : ∀ k, 0 ≤ Δq k)
    (hU_sub_S : ∀ k, intA k ≤ pS k)
    (hA_vol : ∀ k, (1 + δ) * vB k ≤ pS k)
    (hB_rem : ∀ k, pS k - vB k ≤ remB k) :
    (∑ k : Fin m, Δq k * intA k) ≤ (1 + 1 / δ) * ∑ k : Fin m, Δq k * remB k := by
  have h1δ : 0 < 1 + δ := by linarith
  have hpt : ∀ k : Fin m, intA k ≤ (1 + 1 / δ) * remB k := by
    intro k
    have h1 : vB k ≤ pS k / (1 + δ) := (le_div_iff₀ h1δ).mpr (by linarith [hA_vol k])
    have h2 : (δ / (1 + δ)) * pS k ≤ remB k := by
      have hsub : pS k - pS k / (1 + δ) = (δ / (1 + δ)) * pS k := by
        field_simp [h1δ.ne']; ring
      linarith [hB_rem k]
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (1 + δ) / δ)
    have hcancel : ((1 + δ) / δ) * ((δ / (1 + δ)) * pS k) = pS k := by
      field_simp [hδ.ne', h1δ.ne']
    have hcoeff : (1 + δ) / δ = 1 + 1 / δ := by field_simp [hδ.ne']; ring
    rw [hcancel, hcoeff] at hmul
    exact le_trans (hU_sub_S k) hmul
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have := mul_le_mul_of_nonneg_left (hpt k) (hΔq k)
  linarith

/-! ## Section 4: Fixed-Speed `Ω(√w)` Competitive Blowup (`401 / 40 > 10×`) -/

/-- **General Fixed-Speed `Ω(√w)` Blowup under `P(s) = s ^ 2`:**
For any fixed speed `s₀ > 0`, job size `p > 0`, and weight `w > 0`, the ratio of fixed-speed cost
to optimal dynamic cost `soloCost quadPower p w (√w)` equals `(s₀^2 + w) / (2 s₀ √w) ≥ √w / (2 s₀)`.
Consequently, for every fixed speed `s₀ > 0` and every target ratio `M > 0`, there exists a weight
`w > 0` where fixed speed `s₀` exceeds `M` times the optimal cost. -/
theorem fixed_speed_sqrt_weight_blowup {s₀ p : ℝ} (hs₀ : 0 < s₀) (hp : 0 < p) :
    (∀ w : ℝ, 0 < w →
      Real.sqrt w / (2 * s₀) ≤
        soloCost quadPower p w s₀ / soloCost quadPower p w (Real.sqrt w)) ∧
    (∀ M : ℝ, 0 < M → ∃ w : ℝ, 0 < w ∧
      M * soloCost quadPower p w (Real.sqrt w) < soloCost quadPower p w s₀) := by
  have hratio : ∀ w : ℝ, 0 < w →
      Real.sqrt w / (2 * s₀) ≤
        soloCost quadPower p w s₀ / soloCost quadPower p w (Real.sqrt w) := by
    intro w hw
    have hsqrt_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
    have hopt_eq := (af07_quadratic_marginal_equilibrium hp.le hw hs₀).2.2.1
    rw [hopt_eq]
    unfold soloCost quadPower
    dsimp only
    have hden_pos : 0 < 2 * p * Real.sqrt w := by positivity
    rw [le_div_iff₀ hden_pos]
    have hsq : Real.sqrt w * Real.sqrt w = w := Real.mul_self_sqrt hw.le
    have hlhs : Real.sqrt w / (2 * s₀) * (2 * p * Real.sqrt w) = p * w / s₀ := by
      have : Real.sqrt w * Real.sqrt w = w := hsq
      field_simp [hs₀.ne']
      linarith
    rw [hlhs]
    have hpos : 0 ≤ p * s₀ ^ 2 / s₀ := by positivity
    have hsplit : p * (s₀ ^ 2 + w) / s₀ = p * s₀ ^ 2 / s₀ + p * w / s₀ := by ring
    linarith
  refine ⟨hratio, fun M hM => ?_⟩
  let w : ℝ := (2 * s₀ * M + 1) ^ 2
  have hw : 0 < w := by positivity
  have hsqrt_w : Real.sqrt w = 2 * s₀ * M + 1 :=
    Real.sqrt_sq (by positivity)
  have hopt_pos : 0 < soloCost quadPower p w (Real.sqrt w) := by
    rw [(af07_quadratic_marginal_equilibrium hp.le hw hs₀).2.2.1]
    have : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
    positivity
  have hgt : M < Real.sqrt w / (2 * s₀) := by
    rw [hsqrt_w, lt_div_iff₀ (by positivity : 0 < 2 * s₀)]
    linarith
  have hlt_ratio : M < soloCost quadPower p w s₀ / soloCost quadPower p w (Real.sqrt w) :=
    lt_of_lt_of_le hgt (hratio w hw)
  exact ⟨w, hw, (lt_div_iff₀ hopt_pos).mp hlt_ratio⟩

/-- **Concrete Fixed-Speed Blowup Witness (`401 / 40 > 10×`):**
At fixed speed `s₀ = 1`, weight `w = 400`, size `p = 1` under `P(s) = s^2`:
`soloCost quadPower 1 400 1 = 401`, `soloCost quadPower 1 400 20 = 40`, and `401 / 40 > 10`. -/
theorem fixed_speed_blowup_401_over_40 :
    soloCost quadPower 1 400 1 = 401 ∧
    soloCost quadPower 1 400 (Real.sqrt 400) = 40 ∧
    soloCost quadPower 1 400 1 / soloCost quadPower 1 400 (Real.sqrt 400) = 401 / 40 ∧
    (10 : ℝ) < soloCost quadPower 1 400 1 / soloCost quadPower 1 400 (Real.sqrt 400) := by
  have hsqrt400 : Real.sqrt 400 = 20 := by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : soloCost quadPower 1 400 1 = 401 := by
    unfold soloCost quadPower; norm_num
  have h2 : soloCost quadPower 1 400 (Real.sqrt 400) = 40 := by
    rw [hsqrt400]; unfold soloCost quadPower; norm_num
  rw [h1, h2]
  exact ⟨rfl, rfl, rfl, by norm_num⟩

/-! ## Section 5: `ALW '10` Optimality–Fairness–Robustness Trilemma (`SRPT` vs. `FIFO`) -/

/-- Total unweighted flow time `2 * k + L` of `SRPT` on the `ALW '10` `(L, k)` adversarial stream
(one large job of size `L` arriving at `t = 0` plus `k` unit jobs arriving at `t = 0, ..., k - 1`,
unit speed `s = 1`). -/
def srptStreamFlow (L k : ℕ) : ℝ := 2 * (k : ℝ) + (L : ℝ)

/-- Slowdown `(k + L) / L = 1 + k / L` suffered by the large job of size `L` under `SRPT`. -/
noncomputable def srptLargeJobSlowdown (L k : ℕ) : ℝ := ((k : ℝ) + (L : ℝ)) / (L : ℝ)

/-- Total unweighted flow time `L + k * (L + 1)` of `FIFO` on the `ALW '10` `(L, k)` stream. -/
def fifoStreamFlow (L k : ℕ) : ℝ := (L : ℝ) + (k : ℝ) * ((L : ℝ) + 1)

/-- Slowdown `L / L = 1` of the large job under `FIFO` (`L ≥ 1`). -/
noncomputable def fifoLargeJobSlowdown (L : ℕ) : ℝ := (L : ℝ) / (L : ℝ)

/-- A discrete unit-speed schedule on the `ALW '10` `(L, k)` stream over `k + L` unit slots:
job `0` has size `L` (release `0`), job `i + 1` (`i < k`) has size `1` (release `i`), each slot
executes total work `≤ 1`, and every job completes its full size with active indicator `unfinished`.
-/
structure ALWUnitSpeedSchedule (L k : ℕ) where
  -- Work executed on job `j : Fin (k + 1)` during unit slot `t : Fin (k + L)`.
  work : Fin (k + 1) → Fin (k + L) → ℝ
  -- Nonnegativity of work allocations.
  work_nonneg : ∀ j t, 0 ≤ work j t
  -- Release-time respect: unit job `i + 1` receives zero work before slot `i`.
  work_release : ∀ (i : Fin k) (t : Fin (k + L)), t.val < i.val → work i.succ t = 0
  -- Unit speed cap: total work executed in any slot `t` is at most `1`.
  speed_cap : ∀ t : Fin (k + L), (∑ j : Fin (k + 1), work j t) ≤ 1
  -- Job `0` has total required work `L`.
  job0_complete : (∑ t : Fin (k + L), work 0 t) = (L : ℝ)
  -- Each unit job `i + 1` has total required work `1`.
  unit_complete : ∀ i : Fin k, (∑ t : Fin (k + L), work i.succ t) = 1

/-- Whether job `j` has strictly positive remaining work entering slot `t` (and is already released). -/
def ALWUnitSpeedSchedule.isAlive {L k : ℕ} (S : ALWUnitSpeedSchedule L k)
    (j : Fin (k + 1)) (t : Fin (k + L)) : Prop :=
  (j = 0 ∨ j.val - 1 ≤ t.val) ∧
    0 < (if j = 0 then (L : ℝ) else 1) -
      ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u

/-- **`ALW '10` Global Flow Optimality of `SRPT` on the `(L, k)` Stream:**
For every `L ≥ 1`, `k ≥ 1`, and every feasible unit-speed schedule `S : ALWUnitSpeedSchedule L k`,
the total job-slot occupancy (total flow time) is at least `srptStreamFlow L k = 2 k + L`:
- On every slot `t < k`, remaining arrived work exceeds `L = max_j p_j`, forcing at least `2`
  alive jobs simultaneously.
- On every slot `k ≤ t < k + L`, total remaining work is strictly positive, forcing at least `1`
  alive job. -/
theorem alw10_srpt_flow_optimal {L k : ℕ} (hL : 1 ≤ L) (S : ALWUnitSpeedSchedule L k)
    [∀ j t, Decidable (S.isAlive j t)] :
    srptStreamFlow L k ≤
      ∑ t : Fin (k + L), ((Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t)).card : ℝ) := by
  -- Helper: total work completed before slot `t` is at most `t`.
  have hdone_le : ∀ t : Fin (k + L),
      (∑ j : Fin (k + 1), ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val),
        S.work j u) ≤ (t.val : ℝ) := by
    intro t
    rw [Finset.sum_comm]
    calc (∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val),
            ∑ j : Fin (k + 1), S.work j u)
        ≤ ∑ _u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), (1 : ℝ) :=
            Finset.sum_le_sum fun u _ => S.speed_cap u
      _ = ((Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val)).card : ℝ) := by simp
      _ = (t.val : ℝ) := by
            congr 1
            have hbij : Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val) =
                (Finset.range t.val).attach.image
                  (fun x => (⟨x.val, lt_trans (Finset.mem_range.mp x.property) t.isLt⟩ : Fin (k + L))) := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              constructor
              · intro hu; exact ⟨u.val, hu, rfl⟩
              · rintro ⟨x, hx, rfl⟩; exact hx
            rw [hbij, Finset.card_image_of_injective]
            · simp
            · intro x₁ x₂ heq; exact Subtype.ext (congrArg Fin.val heq)
  -- Helper: remaining work of every job `j` is bounded by `L` (`p_0 = L ≥ 1 = p_i`).
  have hrem_le_L : ∀ j : Fin (k + 1), ∀ t : Fin (k + L),
      (if j = 0 then (L : ℝ) else 1) -
        (∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u) ≤ (L : ℝ) := by
    intro j t
    have hnn : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u :=
      Finset.sum_nonneg fun u _ => S.work_nonneg j u
    split_ifs
    · linarith
    · have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
  -- Helper: every job's remaining work is nonnegative (`done_before_t ≤ total_work`).
  have hrem_nn : ∀ j : Fin (k + 1), ∀ t : Fin (k + L),
      0 ≤ (if j = 0 then (L : ℝ) else 1) -
        ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u := by
    intro j t
    have hsub :
        (∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u) ≤
          ∑ u : Fin (k + L), S.work j u :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun u _ _ => S.work_nonneg j u)
    by_cases hj0 : j = 0
    · subst hj0; simp only [↓reduceIte]; linarith [S.job0_complete]
    · simp only [hj0, ↓reduceIte]
      have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun hv => hj0 (Fin.ext hv))
      let i : Fin k := ⟨j.val - 1, by omega⟩
      have hji : j = i.succ := Fin.ext (by simp [i]; omega)
      rw [hji] at hsub ⊢
      linarith [S.unit_complete i]
  -- Bound alive count at each slot `t`: `≥ 2` for `t < k`, and `≥ 1` for `k ≤ t < k + L`.
  have hslot_lb : ∀ t : Fin (k + L),
      (if t.val < k then (2 : ℝ) else 1) ≤
        ((Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t)).card : ℝ) := by
    intro t
    by_cases htk : t.val < k
    · simp only [htk, ↓reduceIte]
      -- Released jobs by slot `t`: `{0} ∪ {i.succ | i ≤ t}`, total work = `L + (t + 1)`.
      let Rel : Finset (Fin (k + 1)) :=
        Finset.univ.filter (fun j : Fin (k + 1) => j = 0 ∨ j.val - 1 ≤ t.val)
      -- Total arrived work in `Rel` equals `L + (t + 1)`.
      have hrel_work : (∑ j ∈ Rel, (if j = 0 then (L : ℝ) else 1)) = (L : ℝ) + (t.val : ℝ) + 1 := by
        have h0mem : (0 : Fin (k + 1)) ∈ Rel :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ 0, Or.inl rfl⟩
        rw [← Finset.add_sum_erase _ _ h0mem]
        simp only [↓reduceIte]
        have hones : (∑ j ∈ Rel.erase 0, (if j = 0 then (L : ℝ) else 1)) =
            ((Rel.erase 0).card : ℝ) := by
          have : ∀ j ∈ Rel.erase 0, (if j = 0 then (L : ℝ) else 1) = (1 : ℝ) := by
            intro j hj
            have hne : j ≠ 0 := (Finset.mem_erase.mp hj).1
            simp [hne]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [hones]
        have hcard : (Rel.erase 0).card = t.val + 1 := by
          have hbij : Rel.erase 0 =
              (Finset.range (t.val + 1)).attach.image
                (fun x => (⟨x.val + 1, by
                  have := Finset.mem_range.mp x.property; omega⟩ : Fin (k + 1))) := by
            ext j
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image, Finset.mem_attach, Subtype.exists, Finset.mem_range, Rel]
            constructor
            · rintro ⟨hne, hrel⟩
              rcases hrel with rfl | hle
              · exact absurd rfl hne
              · have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun hv => hne (Fin.ext hv))
                refine ⟨j.val - 1, by omega, Fin.ext (by dsimp only; omega)⟩
            · rintro ⟨x, hx, rfl⟩
              refine ⟨Fin.succ_ne_zero ⟨x, by omega⟩, Or.inr (by dsimp only; omega)⟩
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro x₁ x₂ heq
            have hval : x₁.val + 1 = x₂.val + 1 := congrArg Fin.val heq
            exact Subtype.ext (by omega)
        rw [hcard]; push_cast; ring
      -- Work done before `t` on `Rel` is at most total work done before `t`, which is `≤ t`.
      have hrel_done :
          (∑ j ∈ Rel, ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u) ≤
            (t.val : ℝ) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
          (fun j _ _ => Finset.sum_nonneg fun u _ => S.work_nonneg j u)) (hdone_le t)
      -- Sum of remaining work over alive jobs equals sum of remaining work over `Rel`, which is `≥ L + 1`.
      have hrem_sum_gt : (L : ℝ) <
          ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t),
            ((if j = 0 then (L : ℝ) else 1) -
              ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u) := by
        have hrel_rem :
            (∑ j ∈ Rel, ((if j = 0 then (L : ℝ) else 1) -
              ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t),
              ((if j = 0 then (L : ℝ) else 1) -
                ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u) := by
          symm
          refine Finset.sum_subset ?_ ?_
          · intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
          · intro j hjRel hjNot
            have hrel_j := (Finset.mem_filter.mp hjRel).2
            have hnot_alive : ¬ S.isAlive j t := fun ha =>
              hjNot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ha⟩)
            unfold ALWUnitSpeedSchedule.isAlive at hnot_alive
            have hnp : ¬ (0 < (if j = 0 then (L : ℝ) else 1) -
                ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u) :=
              fun hpos => hnot_alive ⟨hrel_j, hpos⟩
            exact le_antisymm (not_lt.mp hnp) (hrem_nn j t)
        rw [← hrel_rem, Finset.sum_sub_distrib, hrel_work]
        linarith
      -- Each alive job has remaining work `≤ L`, so `card(alive) * L > L ⇒ card(alive) ≥ 2`!
      have hsum_ub :
          (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t),
            ((if j = 0 then (L : ℝ) else 1) -
              ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u)) ≤
          ((Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t)).card : ℝ) * (L : ℝ) := by
        calc (∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t), _)
            ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t), (L : ℝ) :=
              Finset.sum_le_sum fun j _ => hrem_le_L j t
          _ = ((Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t)).card : ℝ) * (L : ℝ) := by
              simp
      have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hcard_gt1 : (1 : ℝ) <
          ((Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t)).card : ℝ) := by
        nlinarith
      have hcard_nat : 2 ≤ (Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t)).card := by
        have h1 : 1 < (Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t)).card := by
          exact_mod_cast hcard_gt1
        omega
      exact_mod_cast hcard_nat
    · simp only [htk, ↓reduceIte]
      -- `k ≤ t < k + L`: all `k + 1` jobs are already released; total work is `L + k > t`.
      have hall_work : (∑ j : Fin (k + 1), (if j = 0 then (L : ℝ) else 1)) = (L : ℝ) + (k : ℝ) := by
        rw [Fin.sum_univ_succ]
        simp [Fin.succ_ne_zero]
      have hrem_pos : 0 < ∑ j : Fin (k + 1),
          ((if j = 0 then (L : ℝ) else 1) -
            ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u) := by
        rw [Finset.sum_sub_distrib, hall_work]
        have ht_lt : (t.val : ℝ) < (k : ℝ) + (L : ℝ) := by exact_mod_cast t.isLt
        linarith [hdone_le t]
      have hex : ∃ j : Fin (k + 1), S.isAlive j t := by
        by_contra hno
        push Not at hno
        have hzero : (∑ j : Fin (k + 1),
            ((if j = 0 then (L : ℝ) else 1) -
              ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u)) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hrel : j = 0 ∨ j.val - 1 ≤ t.val := by
            by_cases hj0 : j = 0
            · exact Or.inl hj0
            · exact Or.inr (by omega)
          have hnp : ¬ (0 < (if j = 0 then (L : ℝ) else 1) -
              ∑ u ∈ Finset.univ.filter (fun u : Fin (k + L) => u.val < t.val), S.work j u) :=
            fun hp => hno j ⟨hrel, hp⟩
          exact le_antisymm (not_lt.mp hnp) (hrem_nn j t)
        linarith
      rcases hex with ⟨j, hj⟩
      have hpos : 0 < (Finset.univ.filter (fun j : Fin (k + 1) => S.isAlive j t)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      exact_mod_cast hpos
  -- Sum the slotwise lower bounds over all `t : Fin (k + L)`.
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) => hslot_lb t
  have hlhs_eq : (∑ t : Fin (k + L), if t.val < k then (2 : ℝ) else 1) = srptStreamFlow L k := by
    have hsplit : ∀ t : Fin (k + L),
        (if t.val < k then (2 : ℝ) else 1) = (1 : ℝ) + (if t.val < k then 1 else 0) := by
      intro t; split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Finset.sum_boole]
    have hcard : (Finset.univ.filter (fun t : Fin (k + L) => t.val < k)).card = k := by
      have hbij : Finset.univ.filter (fun t : Fin (k + L) => t.val < k) =
          (Finset.range k).attach.image
            (fun x => (⟨x.val, by have := Finset.mem_range.mp x.property; omega⟩ : Fin (k + L))) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro ht; exact ⟨t.val, ht, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact hx
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro x₁ x₂ heq; exact Subtype.ext (congrArg Fin.val heq)
    rw [hcard]
    unfold srptStreamFlow
    push_cast
    ring
  rwa [hlhs_eq] at hsum

/-- **General `ALW '10` Optimality–Fairness–Robustness Trilemma:**
1. *Unbounded `SRPT` starvation*: For any `L ≥ 1` and any slowdown threshold `M`, there exists `k`
   where flow-optimal `SRPT` inflicts slowdown `> M` on the large job.
2. *Unbounded `FIFO` flow blowup*: For any flow-ratio threshold `M`, there exist `(L, k)` where
   perfectly fair `FIFO` (large-job slowdown `= 1`) incurs total flow `> M * srptStreamFlow L k`. -/
theorem alw10_optimality_fairness_trilemma :
    (∀ (L : ℕ), 1 ≤ L → ∀ M : ℝ, ∃ k : ℕ, M < srptLargeJobSlowdown L k) ∧
    (∀ M : ℝ, ∃ L k : ℕ, 1 ≤ L ∧ 1 ≤ k ∧
      fifoLargeJobSlowdown L = 1 ∧ M * srptStreamFlow L k < fifoStreamFlow L k) := by
  constructor
  · intro L hL M
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    obtain ⟨k, hk⟩ := exists_nat_gt (M * (L : ℝ))
    refine ⟨k, ?_⟩
    unfold srptLargeJobSlowdown
    rw [lt_div_iff₀ hLpos]
    linarith
  · intro M
    obtain ⟨m, hm⟩ := exists_nat_gt (max M 1)
    let L : ℕ := 4 * m + 4
    let k : ℕ := 4 * m + 4
    have hL1 : 1 ≤ L := by omega
    have hk1 : 1 ≤ k := by omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hfifo_sd : fifoLargeJobSlowdown L = 1 := div_self hLpos.ne'
    have hm_gt : M < (m : ℝ) := lt_of_le_of_lt (le_max_left M 1) hm
    refine ⟨L, k, hL1, hk1, hfifo_sd, ?_⟩
    unfold srptStreamFlow fifoStreamFlow
    have hLk : (L : ℝ) = 4 * (m : ℝ) + 4 := by exact_mod_cast (rfl : L = 4 * m + 4)
    rw [hLk]
    nlinarith

/-- **Concrete `ALW '10` Trilemma Witness (`L = 10, k = 100`):**
- `SRPT` total flow `= 210` (globally optimal), large-job slowdown `= 11`.
- `FIFO` large-job slowdown `= 1`, total flow `= 1,110`.
- Exact flow ratio `1,110 / 210 > 5` (`5 * 210 < 1,110`). -/
theorem alw10_trilemma_concrete_witness :
    srptStreamFlow 10 100 = 210 ∧
    srptLargeJobSlowdown 10 100 = 11 ∧
    fifoStreamFlow 10 100 = 1110 ∧
    fifoLargeJobSlowdown 10 = 1 ∧
    (5 : ℝ) * srptStreamFlow 10 100 < fifoStreamFlow 10 100 := by
  unfold srptStreamFlow srptLargeJobSlowdown fifoStreamFlow fifoLargeJobSlowdown
  norm_num

/-! ## Section 6: Master Bundled Summary Theorem -/

/-- **Master Energy + Weighted Flow Time Amortized Core Theorem:**
Bundles all five core pillars of this module:
1. `AF '07` quadratic marginal equilibrium `P(s^*) = w` (`soloCost = 2 p √w`).
2. `BPS '10` / `BCP '13` universal pointwise amortized inequality and FTC trajectory integration
   achieving `2`-competitiveness for fractional weighted flow + energy under arbitrary convex `P`,
   together with the exact quadratic sum-of-squares identity `2(z - s_o)^2 ≥ 0`.
3. Unconditional `OPT_solo` lower bound, `(3 + ε)` integral `HDF` competitiveness, and preemptive
   `BPS '10` `(1 + δ)`-speedup fractional-to-integral theorem `W_A^{int} ≤ (1 + 1/δ) W_B^{frac}`.
4. Fixed-speed `Ω(√w)` blowup with concrete witness `401 / 40 > 10×`.
5. `ALW '10` Optimality–Fairness–Robustness trilemma with global `SRPT` flow optimality and
   concrete witness `SRPT` slowdown `11` vs `FIFO` flow `1,110 / 210 > 5×`. -/
theorem energy_flow_amortized_core_master :
    (∀ {p w s : ℝ}, 0 ≤ p → 0 < w → 0 < s →
      quadPower.P (Real.sqrt w) = w ∧ 2 * p * Real.sqrt w ≤ soloCost quadPower p w s) ∧
    (∀ (cp : ConvexPower) {A O Z0 s_o : ℝ},
      0 ≤ A → 0 ≤ Z0 → A - O ≤ Z0 → Z0 ≤ A → 0 ≤ s_o →
      cp.P (cp.Pinv A) + A + 2 * cp.P' (cp.Pinv Z0) * (s_o - cp.Pinv A) ≤ 2 * (cp.P s_o + O)) ∧
    (∀ s_o O z : ℝ,
      2 * (s_o ^ 2 + O) - (2 * (O + z ^ 2) + 4 * z * (s_o - z)) = 2 * (z - s_o) ^ 2) ∧
    (∀ {N : ℕ} (tr : AmortizedTrajectory N 2),
      (∑ k : Fin N, ∫ u in (tr.t k.castSucc)..(tr.t k.succ), tr.rateA k u) ≤
        2 * ∑ k : Fin N, ∫ u in (tr.t k.castSucc)..(tr.t k.succ), tr.rateO k u) ∧
    (∀ {ε E_A F_A_frac F_A_int E_O F_O_frac F_O_int soloSum : ℝ},
      0 < ε → E_A + F_A_frac ≤ (2 + ε / 2) * (E_O + F_O_frac) → F_O_frac ≤ F_O_int →
      soloSum ≤ E_O + F_O_int → F_A_int - F_A_frac ≤ (1 + ε / 2) * soloSum →
      E_A + F_A_int ≤ (3 + ε) * (E_O + F_O_int)) ∧
    (soloCost quadPower 1 400 1 / soloCost quadPower 1 400 (Real.sqrt 400) = 401 / 40 ∧
      (10 : ℝ) < soloCost quadPower 1 400 1 / soloCost quadPower 1 400 (Real.sqrt 400)) ∧
    (srptStreamFlow 10 100 = 210 ∧ srptLargeJobSlowdown 10 100 = 11 ∧
      fifoStreamFlow 10 100 = 1110 ∧ (5 : ℝ) * srptStreamFlow 10 100 < fifoStreamFlow 10 100) := by
  refine ⟨fun {_ _ _} hp hw hs => ⟨(af07_quadratic_marginal_equilibrium hp hw hs).1,
      (af07_quadratic_marginal_equilibrium hp hw hs).2.1⟩,
    fun cp {_ _ _ _} hA hZ0 hlb hub hso => bcp13_pointwise_amortized_ineq cp hA hZ0 hlb hub hso,
    fun s_o O z => (bcp13_quadratic_sos_witness s_o O z).1,
    fun {_} tr => bcp13_amortized_trajectory_competitive tr,
    fun {_ _ _ _ _ _ _ _} hε h1 h2 h3 h4 => bcp13_integral_hdf_three_plus_eps hε h1 h2 h3 h4,
    ⟨fixed_speed_blowup_401_over_40.2.2.1, fixed_speed_blowup_401_over_40.2.2.2⟩,
    ⟨alw10_trilemma_concrete_witness.1, alw10_trilemma_concrete_witness.2.1,
      alw10_trilemma_concrete_witness.2.2.1, alw10_trilemma_concrete_witness.2.2.2.2⟩⟩

end PNP.EnergyPlusFlowTimeAmortizedCore
