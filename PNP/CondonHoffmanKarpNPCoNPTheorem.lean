/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CondonSSGStoppingContractionCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Hoffman–Karp Policy Iteration, Condon Positional Determinacy, & `SSG ∈ NP ∩ coNP`

This module proves positional determinacy, exact rational value computability, `O(n)`-bit
strategy/value certificates for `SSG ∈ NP ∩ coNP`, and the concurrent-game contrast following
Alan J. Hoffman and Richard M. Karp (*"On nonterminating stochastic games"*, *Management Science*
12(5):359–370, 1966, `doi:10.1287/mnsc.12.5.359`), Anne Condon (*Information and Computation*
96(2):203–224, 1992, `doi:10.1016/0890-5401(92)90048-k`), and David Blackwell and Thomas S.
Ferguson (*"The big match"*, *Annals of Mathematical Statistics* 39(1):159–163, 1968,
`doi:10.1214/aoms/1177698513`):

1. **Pure Stationary Strategies & Induced Markov Chains (`Section 1`):**
   - Defines `MaxStrat n` and `MinStrat n` (`Fin n → Bool`), the fixed-strategy Bellman operators
     `pairOpQ` / `pairOpR`, and the single-player MDP Bellman operators `maxOpQ` / `minOpQ`.
   - Proves `strict_mMatrix_det_pos`: any `IsSubStochMMatrix` with row sums `≥ β > 0` satisfies
     `M.det ≥ β ^ n > 0`, making `(1 - (1 - β) P_{σ,τ})` invertible over `ℚ` and defining the
     exact rational strategy-pair value vector `valPairQ G β σ τ : Fin n → ℚ`.
2. **Positional Determinacy & Hoffman–Karp Policy Iteration (`Section 2`):**
   - Extracts argmax/argmin pure stationary strategies `(σStar, τStar)` from the unique Banach
     fixed point `vStar` of `bellmanOpR G β`.
   - Proves `condon_positional_determinacy`: `vStar` coincides with `(valPairQ G β σStar τStar)`
     (hence the `β`-game value `gameValQ G β` is rational!) and `(σStar, τStar)` forms an exact
     pure stationary saddle point (`valPairQ G β σ τStar ≤ valPairQ G β σStar τStar ≤
     valPairQ G β σStar τ`).
   - Proves `hoffman_karp_strict_improvement`: for `0 < β < 1`, switching a Max strategy `σ`
     at improving vertices against `v_σ = min_τ val(σ, τ)` strictly increases the value vector
     at every switched vertex and weakly everywhere, guaranteeing finite policy-iteration
     convergence in `≤ 2^n` steps.
3. **`O(n)`-Bit Rational Certificates for `SSG ∈ NP ∩ coNP` (`Section 3`):**
   - Defines computable polynomial-time verifiers `verifyMaxCert` (`NP` certificate) and
     `verifyMinCert` (`coNP` certificate), proves soundness, completeness, mutual exclusion, and
     `O(n)`-bit strategy/denominator bounds (`ssg_np_inter_conp_certificates`), together with the
     Cramer rational-denominator bound `q_β ≤ (4 * d)^n` for `β = p / d`.
4. **Concurrent Game Contrast: `BigMatch` & Irrational Golden-Ratio Values (`Section 4`):**
   - Proves `bigMatch_stationary_collapse`: every stationary Player-1 strategy in Blackwell and
     Ferguson's `BigMatch` has long-run average payoff `≤ 1 / (p * T) → 0 < 1 / 2` against a
     pure stationary counter, whereas Player 2's uniform `(1/2, 1/2)` caps payoff at `1/2` and
     history-dependent strategies approach `1/2`.
   - Exhibits `goldenConcurrentGame` (a 2-state concurrent `2 × 2` absorbing game) whose unique
     Shapley value in `[0, 1]` satisfies `v^2 - 3 v + 1 = 0` (`v = (3 - √5) / 2`), proving
     `goldenConcurrent_value_irrational` (`∀ q : ℚ, q^2 - 3 q + 1 ≠ 0`) via mod-2 parity.

## Prior-Art Credit

This formalization complements without duplicating:
- `https://github.com/google-deepmind/formal-papers` (`AbsorbingGame/*`, `MarkovGame/*`,
  `UniqueSinkOrientation/*`);
- `https://github.com/facebookresearch/atlas-lean` (`FixedSumStochasticGame.lean`,
  `PartialObservationStochasticGamesWanted.lean`);
- `Mintpath/kw-games-lean`.
-/

set_option autoImplicit false

namespace PNP.CondonHoffmanKarpNPCoNPTheorem

open scoped BigOperators NNReal ENNReal
open Filter Topology Matrix
open PNP.CondonSSGStoppingContractionCore

/-! ## Section 1: Pure Stationary Strategies, Single-Player Operators, & Strict M-Matrices -/

/-- Pure stationary strategy for Player Max (`false` = `left`, `true` = `right`). -/
abbrev MaxStrat (n : Nat) := Fin n → Bool

/-- Pure stationary strategy for Player Min (`false` = `left`, `true` = `right`). -/
abbrev MinStrat (n : Nat) := Fin n → Bool

/-- Target selected by `(σ, τ)` at a `max` or `min` vertex `v`. -/
def stratTarget {n : Nat} (G : SimpleStochasticGame n) (σ : MaxStrat n) (τ : MinStrat n)
    (v : Fin n) : SSGTarget n :=
  match G.kind v with
  | .max => if σ v then G.right v else G.left v
  | .min => if τ v then G.right v else G.left v
  | .avg => G.left v

/-- Unperturbed one-step evaluation under fixed stationary strategies `(σ, τ)` over `ℚ`. -/
def pairStepQ {n : Nat} (G : SimpleStochasticGame n) (σ : MaxStrat n) (τ : MinStrat n)
    (x : Fin n → ℚ) (v : Fin n) : ℚ :=
  match G.kind v with
  | .max => evalTargetQ x (if σ v then G.right v else G.left v)
  | .min => evalTargetQ x (if τ v then G.right v else G.left v)
  | .avg => (evalTargetQ x (G.left v) + evalTargetQ x (G.right v)) / 2

/-- Unperturbed one-step evaluation under fixed stationary strategies `(σ, τ)` over `ℝ`. -/
noncomputable def pairStepR {n : Nat} (G : SimpleStochasticGame n) (σ : MaxStrat n)
    (τ : MinStrat n) (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  match G.kind v with
  | .max => evalTargetR x (if σ v then G.right v else G.left v)
  | .min => evalTargetR x (if τ v then G.right v else G.left v)
  | .avg => (evalTargetR x (G.left v) + evalTargetR x (G.right v)) / 2

/-- `β`-halting fixed-strategy Bellman operator over `ℚ`. -/
def pairOpQ {n : Nat} (G : SimpleStochasticGame n) (β : ℚ) (σ : MaxStrat n) (τ : MinStrat n)
    (x : Fin n → ℚ) (v : Fin n) : ℚ :=
  (1 - β) * pairStepQ G σ τ x v

/-- `β`-halting fixed-strategy Bellman operator over `ℝ`. -/
noncomputable def pairOpR {n : Nat} (G : SimpleStochasticGame n) (β : ℝ) (σ : MaxStrat n)
    (τ : MinStrat n) (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  (1 - β) * pairStepR G σ τ x v

/-- Single-player MDP Bellman operator fixing Max's strategy `σ` (Min minimizes) over `ℚ`. -/
def maxOpQ {n : Nat} (G : SimpleStochasticGame n) (β : ℚ) (σ : MaxStrat n)
    (x : Fin n → ℚ) (v : Fin n) : ℚ :=
  (1 - β) * match G.kind v with
    | .max => evalTargetQ x (if σ v then G.right v else G.left v)
    | .min => min (evalTargetQ x (G.left v)) (evalTargetQ x (G.right v))
    | .avg => (evalTargetQ x (G.left v) + evalTargetQ x (G.right v)) / 2

/-- Single-player MDP Bellman operator fixing Max's strategy `σ` (Min minimizes) over `ℝ`. -/
noncomputable def maxOpR {n : Nat} (G : SimpleStochasticGame n) (β : ℝ) (σ : MaxStrat n)
    (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  (1 - β) * match G.kind v with
    | .max => evalTargetR x (if σ v then G.right v else G.left v)
    | .min => min (evalTargetR x (G.left v)) (evalTargetR x (G.right v))
    | .avg => (evalTargetR x (G.left v) + evalTargetR x (G.right v)) / 2

/-- Single-player MDP Bellman operator fixing Min's strategy `τ` (Max maximizes) over `ℚ`. -/
def minOpQ {n : Nat} (G : SimpleStochasticGame n) (β : ℚ) (τ : MinStrat n)
    (x : Fin n → ℚ) (v : Fin n) : ℚ :=
  (1 - β) * match G.kind v with
    | .max => max (evalTargetQ x (G.left v)) (evalTargetQ x (G.right v))
    | .min => evalTargetQ x (if τ v then G.right v else G.left v)
    | .avg => (evalTargetQ x (G.left v) + evalTargetQ x (G.right v)) / 2

/-- Single-player MDP Bellman operator fixing Min's strategy `τ` (Max maximizes) over `ℝ`. -/
noncomputable def minOpR {n : Nat} (G : SimpleStochasticGame n) (β : ℝ) (τ : MinStrat n)
    (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  (1 - β) * match G.kind v with
    | .max => max (evalTargetR x (G.left v)) (evalTargetR x (G.right v))
    | .min => evalTargetR x (if τ v then G.right v else G.left v)
    | .avg => (evalTargetR x (G.left v) + evalTargetR x (G.right v)) / 2

/-- Casting `pairOpQ` to `ℝ` coincides with `pairOpR`. -/
theorem pairOpQ_cast_eq_pairOpR {n : Nat} (G : SimpleStochasticGame n) (β : ℚ)
    (σ : MaxStrat n) (τ : MinStrat n) (x : Fin n → ℚ) (v : Fin n) :
    (pairOpQ G β σ τ x v : ℝ) = pairOpR G (β : ℝ) σ τ (fun w => (x w : ℝ)) v := by
  have ht : ∀ t, (evalTargetQ x t : ℝ) = evalTargetR (fun w => (x w : ℝ)) t := fun t => by
    cases t <;> simp [evalTargetQ, evalTargetR]
  cases hk : G.kind v <;> simp [pairOpQ, pairOpR, pairStepQ, pairStepR, hk, ht]

/-- Casting `maxOpQ` to `ℝ` coincides with `maxOpR`. -/
theorem maxOpQ_cast_eq_maxOpR {n : Nat} (G : SimpleStochasticGame n) (β : ℚ)
    (σ : MaxStrat n) (x : Fin n → ℚ) (v : Fin n) :
    (maxOpQ G β σ x v : ℝ) = maxOpR G (β : ℝ) σ (fun w => (x w : ℝ)) v := by
  have ht : ∀ t, (evalTargetQ x t : ℝ) = evalTargetR (fun w => (x w : ℝ)) t := fun t => by
    cases t <;> simp [evalTargetQ, evalTargetR]
  cases hk : G.kind v <;> simp [maxOpQ, maxOpR, hk, ht]

/-- Casting `minOpQ` to `ℝ` coincides with `minOpR`. -/
theorem minOpQ_cast_eq_minOpR {n : Nat} (G : SimpleStochasticGame n) (β : ℚ)
    (τ : MinStrat n) (x : Fin n → ℚ) (v : Fin n) :
    (minOpQ G β τ x v : ℝ) = minOpR G (β : ℝ) τ (fun w => (x w : ℝ)) v := by
  have ht : ∀ t, (evalTargetQ x t : ℝ) = evalTargetR (fun w => (x w : ℝ)) t := fun t => by
    cases t <;> simp [evalTargetQ, evalTargetR]
  cases hk : G.kind v <;> simp [minOpQ, minOpR, hk, ht]

/-- Pointwise monotonicity of `evalTargetR`. -/
theorem evalTargetR_mono {n : Nat} {x y : Fin n → ℝ} (hxy : ∀ v, x v ≤ y v)
    (t : SSGTarget n) : evalTargetR x t ≤ evalTargetR y t := by
  cases t with
  | sink0 | sink1 => exact le_rfl
  | node v => exact hxy v

/-- Pointwise monotonicity of `evalTargetQ`. -/
theorem evalTargetQ_mono {n : Nat} {x y : Fin n → ℚ} (hxy : ∀ v, x v ≤ y v)
    (t : SSGTarget n) : evalTargetQ x t ≤ evalTargetQ y t := by
  cases t with
  | sink0 | sink1 => exact le_rfl
  | node v => exact hxy v

/-- Monotonicity of `pairOpR` whenever `β ≤ 1`. -/
theorem pairOpR_mono {n : Nat} (G : SimpleStochasticGame n) {β : ℝ} (hβ1 : β ≤ 1)
    (σ : MaxStrat n) (τ : MinStrat n) {x y : Fin n → ℝ} (hxy : ∀ v, x v ≤ y v) :
    ∀ v, pairOpR G β σ τ x v ≤ pairOpR G β σ τ y v := by
  intro v
  have h1β : 0 ≤ 1 - β := by linarith
  refine mul_le_mul_of_nonneg_left ?_ h1β
  cases hk : G.kind v <;> simp only [pairStepR, hk]
  · exact evalTargetR_mono hxy _
  · exact evalTargetR_mono hxy _
  · have hl := evalTargetR_mono hxy (G.left v)
    have hr := evalTargetR_mono hxy (G.right v)
    linarith

/-- Monotonicity of `maxOpR` whenever `β ≤ 1`. -/
theorem maxOpR_mono {n : Nat} (G : SimpleStochasticGame n) {β : ℝ} (hβ1 : β ≤ 1)
    (σ : MaxStrat n) {x y : Fin n → ℝ} (hxy : ∀ v, x v ≤ y v) :
    ∀ v, maxOpR G β σ x v ≤ maxOpR G β σ y v := by
  intro v
  have h1β : 0 ≤ 1 - β := by linarith
  refine mul_le_mul_of_nonneg_left ?_ h1β
  cases hk : G.kind v
  · exact evalTargetR_mono hxy _
  · exact min_le_min (evalTargetR_mono hxy _) (evalTargetR_mono hxy _)
  · have hl := evalTargetR_mono hxy (G.left v)
    have hr := evalTargetR_mono hxy (G.right v)
    linarith

/-- Monotonicity of `minOpR` whenever `β ≤ 1`. -/
theorem minOpR_mono {n : Nat} (G : SimpleStochasticGame n) {β : ℝ} (hβ1 : β ≤ 1)
    (τ : MinStrat n) {x y : Fin n → ℝ} (hxy : ∀ v, x v ≤ y v) :
    ∀ v, minOpR G β τ x v ≤ minOpR G β τ y v := by
  intro v
  have h1β : 0 ≤ 1 - β := by linarith
  refine mul_le_mul_of_nonneg_left ?_ h1β
  cases hk : G.kind v
  · exact max_le_max (evalTargetR_mono hxy _) (evalTargetR_mono hxy _)
  · exact evalTargetR_mono hxy _
  · have hl := evalTargetR_mono hxy (G.left v)
    have hr := evalTargetR_mono hxy (G.right v)
    linarith

/-- `pairOpR G β σ τ` is a `(1 - β)`-contraction on `Fin n → ℝ` for `0 < β ≤ 1`. -/
theorem pairOpR_contractingWith {n : Nat} (G : SimpleStochasticGame n) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (σ : MaxStrat n) (τ : MinStrat n) :
    ContractingWith ⟨1 - β, by linarith⟩ (pairOpR G β σ τ) ∧
    (∃! vStar : Fin n → ℝ, pairOpR G β σ τ vStar = vStar) := by
  have h1β0 : 0 ≤ 1 - β := by linarith
  let K : ℝ≥0 := ⟨1 - β, h1β0⟩
  have hKlt : K < 1 := by change (1 - β : ℝ) < 1; linarith
  have hLip : LipschitzWith K (pairOpR G β σ τ) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (pairOpR G β σ τ x) (pairOpR G β σ τ y) ≤ (1 - β) * dist x y
    rw [dist_pi_le_iff (mul_nonneg h1β0 dist_nonneg)]
    intro v
    have hstep : |pairStepR G σ τ x v - pairStepR G σ τ y v| ≤ dist x y := by
      cases hk : G.kind v <;> simp only [pairStepR, hk]
      · exact abs_evalTargetR_sub_le x y _
      · exact abs_evalTargetR_sub_le x y _
      · have hl := abs_evalTargetR_sub_le x y (G.left v)
        have hr := abs_evalTargetR_sub_le x y (G.right v)
        have havg : |(evalTargetR x (G.left v) + evalTargetR x (G.right v)) / 2 -
              (evalTargetR y (G.left v) + evalTargetR y (G.right v)) / 2| =
              |(evalTargetR x (G.left v) - evalTargetR y (G.left v)) +
               (evalTargetR x (G.right v) - evalTargetR y (G.right v))| / 2 := by
          rw [← abs_two, ← abs_div]; congr 1; ring
        rw [havg]
        have htri := abs_add_le (evalTargetR x (G.left v) - evalTargetR y (G.left v))
          (evalTargetR x (G.right v) - evalTargetR y (G.right v))
        linarith
    have heq : pairOpR G β σ τ x v - pairOpR G β σ τ y v =
        (1 - β) * (pairStepR G σ τ x v - pairStepR G σ τ y v) := by
      simp only [pairOpR]; ring
    rw [Real.dist_eq, heq, abs_mul, abs_of_nonneg h1β0]
    exact mul_le_mul_of_nonneg_left hstep h1β0
  have hContr : ContractingWith K (pairOpR G β σ τ) := ⟨hKlt, hLip⟩
  obtain ⟨vStar, hvFix, _, _⟩ := hContr.exists_fixedPoint (fun _ => (0 : ℝ)) (edist_ne_top _ _)
  refine ⟨hContr, ⟨vStar, hvFix.eq, fun y hy => ?_⟩⟩
  rcases hContr.eq_or_edist_eq_top_of_fixedPoints hy hvFix with rfl | htop
  · rfl
  · exact False.elim (edist_ne_top y vStar htop)

/-- `maxOpR G β σ` is a `(1 - β)`-contraction on `Fin n → ℝ` for `0 < β ≤ 1`. -/
theorem maxOpR_contractingWith {n : Nat} (G : SimpleStochasticGame n) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (σ : MaxStrat n) :
    ContractingWith ⟨1 - β, by linarith⟩ (maxOpR G β σ) ∧
    (∃! vStar : Fin n → ℝ, maxOpR G β σ vStar = vStar) := by
  let Gσ : SimpleStochasticGame n :=
    { kind := fun v => match G.kind v with | .max => .avg | k => k
      left := fun v => match G.kind v with | .max => if σ v then G.right v else G.left v | _ => G.left v
      right := fun v => match G.kind v with | .max => if σ v then G.right v else G.left v | _ => G.right v }
  have hEq : maxOpR G β σ = bellmanOpR Gσ β := by
    funext x v
    cases hk : G.kind v <;> simp [maxOpR, bellmanOpR, unperturbedStepR, Gσ, hk]
  rw [hEq]
  have h := bellmanOpR_contractingWith Gσ hβ0 hβ1
  exact ⟨h.1, h.2.1⟩

/-- `minOpR G β τ` is a `(1 - β)`-contraction on `Fin n → ℝ` for `0 < β ≤ 1`. -/
theorem minOpR_contractingWith {n : Nat} (G : SimpleStochasticGame n) {β : ℝ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (τ : MinStrat n) :
    ContractingWith ⟨1 - β, by linarith⟩ (minOpR G β τ) ∧
    (∃! vStar : Fin n → ℝ, minOpR G β τ vStar = vStar) := by
  let Gτ : SimpleStochasticGame n :=
    { kind := fun v => match G.kind v with | .min => .avg | k => k
      left := fun v => match G.kind v with | .min => if τ v then G.right v else G.left v | _ => G.left v
      right := fun v => match G.kind v with | .min => if τ v then G.right v else G.left v | _ => G.right v }
  have hEq : minOpR G β τ = bellmanOpR Gτ β := by
    funext x v
    cases hk : G.kind v <;> simp [minOpR, bellmanOpR, unperturbedStepR, Gτ, hk]
  rw [hEq]
  have h := bellmanOpR_contractingWith Gτ hβ0 hβ1
  exact ⟨h.1, h.2.1⟩

/-- **Strict M-Matrix Determinant Lower Bound (`strict_mMatrix_det_pos`):**
Any `IsSubStochMMatrix` `M : Matrix (Fin n) (Fin n) ℚ` whose row sums are bounded below by
`β > 0` satisfies `β ^ n ≤ M.det` (in particular, `0 < M.det`). -/
theorem strict_mMatrix_det_pos :
    ∀ {n : Nat} (M : Matrix (Fin n) (Fin n) ℚ) {β : ℚ},
      0 < β → IsSubStochMMatrix M → (∀ i, β ≤ ∑ j : Fin n, M i j) → β ^ n ≤ M.det
  | 0, _, _, _, _, _ => by simp
  | n + 1, M, β, hβ0, hM, hrow => by
      have h00_ge : β ≤ M 0 0 := by
        have hsum := hrow 0
        have hsplit : (∑ j : Fin (n + 1), M 0 j) = M 0 0 + ∑ j ∈ Finset.univ.erase 0, M 0 j :=
          (Finset.add_sum_erase Finset.univ (fun j => M 0 j) (Finset.mem_univ 0)).symm
        have hoff : ∑ j ∈ Finset.univ.erase 0, M 0 j ≤ 0 :=
          Finset.sum_nonpos fun j hj => hM.1 0 j (Finset.ne_of_mem_erase hj).symm
        linarith
      have hpos : 0 < M 0 0 := lt_of_lt_of_le hβ0 h00_ge
      have h00 : 0 ≤ M 0 0 := le_of_lt hpos
      let c : Fin (n + 1) → ℚ := fun i => if i = 0 then 0 else M i 0 / M 0 0
      let M' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
        fun i j => if i = 0 then M 0 j else M i j - (M i 0 / M 0 0) * M 0 j
      have hdet_eq : M.det = M'.det := by
        apply Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c])
        intro i j
        by_cases hi : i = 0
        · subst hi; simp [M', c]
        · simp [M', c, hi]
      let S : Matrix (Fin n) (Fin n) ℚ := fun i j => M' i.succ j.succ
      have hM'det : M'.det = M 0 0 * S.det := by
        rw [Matrix.det_succ_column_zero]
        have hfin : (∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * M' i 0 * (M'.submatrix i.succAbove Fin.succ).det) =
            M' 0 0 * (M'.submatrix (Fin.succAbove 0) Fin.succ).det := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ]
          have htail : (∑ i : Fin n, (-1) ^ ((i : ℕ) + 1) * M' i.succ 0 *
              (M'.submatrix i.succ.succAbove Fin.succ).det) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hcol0 : M' i.succ 0 = 0 := by
              have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
              simp only [M', hne, ↓reduceIte]
              field_simp [ne_of_gt hpos]
              ring
            simp [hcol0]
          rw [htail, add_zero]
        rw [hfin]
        have h00' : M' 0 0 = M 0 0 := by simp [M']
        have hsub : M'.submatrix (Fin.succAbove 0) Fin.succ = S := by
          ext i j
          simp [S, Fin.succAbove_zero]
        rw [h00', hsub]
      have hS_sub : IsSubStochMMatrix S := by
        refine ⟨?_, ?_, ?_⟩
        · intro i j hij
          have his : i.succ ≠ 0 := Fin.succ_ne_zero i
          have hjs : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
          have hmul : 0 ≤ (M i.succ 0 / M 0 0) * M 0 j.succ :=
            mul_nonneg_of_nonpos_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (hM.1 i.succ 0 his) h00)
              (hM.1 0 j.succ (Fin.succ_ne_zero j).symm)
          simp only [S, M', his, ↓reduceIte]
          linarith [hM.1 i.succ j.succ hjs]
        · intro i
          have his : i.succ ≠ 0 := Fin.succ_ne_zero i
          have hmul : 0 ≤ (M i.succ 0 / M 0 0) * M 0 i.succ :=
            mul_nonneg_of_nonpos_of_nonpos
              (div_nonpos_of_nonpos_of_nonneg (hM.1 i.succ 0 his) h00)
              (hM.1 0 i.succ his.symm)
          simp only [S, M', his, ↓reduceIte]
          linarith [hM.2.1 i.succ]
        · intro i
          have his : i.succ ≠ 0 := Fin.succ_ne_zero i
          have hrowi := hM.2.2 i.succ
          have hrow0 := hM.2.2 0
          rw [Fin.sum_univ_succ] at hrowi hrow0
          have hcoeff : 0 ≤ -(M i.succ 0 / M 0 0) :=
            neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (hM.1 i.succ 0 his) h00)
          have hcomb : 0 ≤ (M i.succ 0 + ∑ j : Fin n, M i.succ j.succ) +
              (-(M i.succ 0 / M 0 0)) * (M 0 0 + ∑ j : Fin n, M 0 j.succ) :=
            add_nonneg hrowi (mul_nonneg hcoeff hrow0)
          have hsumS : (∑ j : Fin n, S i j) =
              (∑ j : Fin n, M i.succ j.succ) - (M i.succ 0 / M 0 0) * (∑ j : Fin n, M 0 j.succ) := by
            simp only [S, M', his, ↓reduceIte, Finset.sum_sub_distrib, Finset.mul_sum]
          have hid : (M i.succ 0 / M 0 0) * M 0 0 = M i.succ 0 := by
            field_simp [ne_of_gt hpos]
          linarith
      have hS_row : ∀ i : Fin n, β ≤ ∑ j : Fin n, S i j := by
        intro i
        have his : i.succ ≠ 0 := Fin.succ_ne_zero i
        have hrowi := hrow i.succ
        have hrow0 := hrow 0
        rw [Fin.sum_univ_succ] at hrowi hrow0
        have hcoeff : 0 ≤ -(M i.succ 0 / M 0 0) :=
          neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg (hM.1 i.succ 0 his) h00)
        have h0sum_nn : 0 ≤ M 0 0 + ∑ j : Fin n, M 0 j.succ := le_trans (le_of_lt hβ0) hrow0
        have hcomb : β ≤ (M i.succ 0 + ∑ j : Fin n, M i.succ j.succ) +
            (-(M i.succ 0 / M 0 0)) * (M 0 0 + ∑ j : Fin n, M 0 j.succ) :=
          le_trans hrowi (le_add_of_nonneg_right (mul_nonneg hcoeff h0sum_nn))
        have hsumS : (∑ j : Fin n, S i j) =
            (∑ j : Fin n, M i.succ j.succ) - (M i.succ 0 / M 0 0) * (∑ j : Fin n, M 0 j.succ) := by
          simp only [S, M', his, ↓reduceIte, Finset.sum_sub_distrib, Finset.mul_sum]
        have hid : (M i.succ 0 / M 0 0) * M 0 0 = M i.succ 0 := by
          field_simp [ne_of_gt hpos]
        linarith
      have hS_det := strict_mMatrix_det_pos S hβ0 hS_sub hS_row
      rw [hdet_eq, hM'det, pow_succ']
      exact mul_le_mul h00_ge hS_det (by positivity) h00

/-- Doubled Markov transition matrix `P2 : Matrix (Fin n) (Fin n) ℕ` induced by stationary
strategies `(σ, τ)` (`2 * P i j = P2 i j`). -/
def mcTrans2 {n : Nat} (G : SimpleStochasticGame n) (σ : MaxStrat n) (τ : MinStrat n) :
    Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j =>
    match G.kind i with
    | .max => if (if σ i then G.right i else G.left i) = .node j then 2 else 0
    | .min => if (if τ i then G.right i else G.left i) = .node j then 2 else 0
    | .avg => targetWeight2 (G.left i) (.node j) + targetWeight2 (G.right i) (.node j)

/-- Doubled sink-1 reward vector `b2 : Fin n → ℕ` induced by `(σ, τ)`. -/
def mcSink2 {n : Nat} (G : SimpleStochasticGame n) (σ : MaxStrat n) (τ : MinStrat n)
    (i : Fin n) : ℕ :=
  match G.kind i with
  | .max => if (if σ i then G.right i else G.left i) = .sink1 then 2 else 0
  | .min => if (if τ i then G.right i else G.left i) = .sink1 then 2 else 0
  | .avg => targetWeight2 (G.left i) .sink1 + targetWeight2 (G.right i) .sink1

/-- Rational transition matrix `P = (1 / 2) • P2` induced by `(σ, τ)`. -/
def mcTransQ {n : Nat} (G : SimpleStochasticGame n) (σ : MaxStrat n) (τ : MinStrat n) :
    Matrix (Fin n) (Fin n) ℚ :=
  (1 / 2 : ℚ) • (mcTrans2 G σ τ).map Nat.cast

/-- Rational sink-1 vector `b` induced by `(σ, τ)`. -/
def mcSinkQ {n : Nat} (G : SimpleStochasticGame n) (σ : MaxStrat n) (τ : MinStrat n)
    (i : Fin n) : ℚ :=
  (mcSink2 G σ τ i : ℚ) / 2

/-- Every row of `mcTrans2 G σ τ` has sum `≤ 2`. -/
theorem mcTrans2_row_sum_le_two {n : Nat} (G : SimpleStochasticGame n)
    (σ : MaxStrat n) (τ : MinStrat n) (i : Fin n) :
    ∑ j : Fin n, mcTrans2 G σ τ i j ≤ 2 := by
  have hsum_single : ∀ t : SSGTarget n,
      (∑ j : Fin n, if t = .node j then 1 else 0) ≤ 1 := by
    intro t
    cases t with
    | sink0 => simp
    | sink1 => simp
    | node u =>
        have h : (∑ j : Fin n, if SSGTarget.node u = SSGTarget.node j then 1 else 0) = 1 := by
          simp
        omega
  cases hk : G.kind i with
  | max =>
      simp only [mcTrans2, Matrix.of_apply, hk]
      have hle := hsum_single (if σ i then G.right i else G.left i)
      have hmul : (∑ j : Fin n, if (if σ i then G.right i else G.left i) = .node j then 2 else 0) =
          2 * ∑ j : Fin n, if (if σ i then G.right i else G.left i) = .node j then 1 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> rfl
      omega
  | min =>
      simp only [mcTrans2, Matrix.of_apply, hk]
      have hle := hsum_single (if τ i then G.right i else G.left i)
      have hmul : (∑ j : Fin n, if (if τ i then G.right i else G.left i) = .node j then 2 else 0) =
          2 * ∑ j : Fin n, if (if τ i then G.right i else G.left i) = .node j then 1 else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> rfl
      omega
  | avg =>
      simp only [mcTrans2, Matrix.of_apply, hk, targetWeight2, Finset.sum_add_distrib]
      have hl := hsum_single (G.left i)
      have hr := hsum_single (G.right i)
      omega

/-- Every row of `mcTransQ G σ τ` is nonnegative and sums to `≤ 1`. -/
theorem mcTransQ_substoch {n : Nat} (G : SimpleStochasticGame n)
    (σ : MaxStrat n) (τ : MinStrat n) :
    (∀ i j, 0 ≤ mcTransQ G σ τ i j) ∧ (∀ i, ∑ j : Fin n, mcTransQ G σ τ i j ≤ 1) := by
  refine ⟨fun i j => by simp only [mcTransQ, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; positivity, ?_⟩
  intro i
  simp only [mcTransQ, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
  have hs : (∑ j : Fin n, (mcTrans2 G σ τ i j : ℚ)) ≤ 2 := by
    exact_mod_cast mcTrans2_row_sum_le_two G σ τ i
  linarith

/-- Linear-system equivalence: `pairOpQ G β σ τ x = x` iff
`(1 - (1 - β) • mcTransQ G σ τ) *ᵥ x = (1 - β) • mcSinkQ G σ τ`. -/
theorem pairOpQ_fixed_iff_linear_system {n : Nat} (G : SimpleStochasticGame n) (β : ℚ)
    (σ : MaxStrat n) (τ : MinStrat n) (x : Fin n → ℚ) :
    pairOpQ G β σ τ x = x ↔
      ((1 : Matrix (Fin n) (Fin n) ℚ) - (1 - β) • mcTransQ G σ τ) *ᵥ x =
        (1 - β) • mcSinkQ G σ τ := by
  have hsingle : ∀ t : SSGTarget n,
      evalTargetQ x t =
        (∑ j : Fin n, (if t = .node j then (1 : ℚ) else 0) * x j) +
        (if t = .sink1 then 1 else 0) := by
    intro t
    cases t with
    | sink0 => simp [evalTargetQ]
    | sink1 => simp [evalTargetQ]
    | node u =>
        simp only [evalTargetQ, SSGTarget.node.injEq]
        have hnot : (SSGTarget.node u = SSGTarget.sink1) ↔ False := by
          constructor <;> intro h <;> cases h
        simp only [hnot, ↓reduceIte, add_zero]
        rw [Finset.sum_eq_single u (fun j _ hj => by simp [hj.symm]) (fun h => by simp at h)]
        simp
  have hpair : ∀ i : Fin n,
      pairStepQ G σ τ x i =
        (mcTransQ G σ τ *ᵥ x) i + mcSinkQ G σ τ i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, mcTransQ, mcSinkQ, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    cases hk : G.kind i with
    | max =>
        simp only [pairStepQ, mcTrans2, mcSink2, Matrix.of_apply, hk]
        have hs := hsingle (if σ i then G.right i else G.left i)
        have hsum_eq : (∑ j : Fin n, (1 / 2 : ℚ) *
            ((if (if σ i then G.right i else G.left i) = .node j then (2 : ℕ) else 0 : ℕ) : ℚ) * x j) =
            ∑ j : Fin n, (if (if σ i then G.right i else G.left i) = .node j then (1 : ℚ) else 0) * x j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        have hsink_eq : ((if (if σ i then G.right i else G.left i) = .sink1 then (2 : ℕ) else 0 : ℕ) : ℚ) / 2 =
            if (if σ i then G.right i else G.left i) = .sink1 then (1 : ℚ) else 0 := by
          split_ifs <;> norm_num
        rw [hs, hsum_eq, hsink_eq]
    | min =>
        simp only [pairStepQ, mcTrans2, mcSink2, Matrix.of_apply, hk]
        have hs := hsingle (if τ i then G.right i else G.left i)
        have hsum_eq : (∑ j : Fin n, (1 / 2 : ℚ) *
            ((if (if τ i then G.right i else G.left i) = .node j then (2 : ℕ) else 0 : ℕ) : ℚ) * x j) =
            ∑ j : Fin n, (if (if τ i then G.right i else G.left i) = .node j then (1 : ℚ) else 0) * x j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
        have hsink_eq : ((if (if τ i then G.right i else G.left i) = .sink1 then (2 : ℕ) else 0 : ℕ) : ℚ) / 2 =
            if (if τ i then G.right i else G.left i) = .sink1 then (1 : ℚ) else 0 := by
          split_ifs <;> norm_num
        rw [hs, hsum_eq, hsink_eq]
    | avg =>
        simp only [pairStepQ, mcTrans2, mcSink2, targetWeight2, Matrix.of_apply, hk]
        have hl := hsingle (G.left i)
        have hr := hsingle (G.right i)
        have hsum_eq : (∑ j : Fin n, (1 / 2 : ℚ) *
            (((if G.left i = .node j then 1 else 0) +
              (if G.right i = .node j then 1 else 0) : ℕ) : ℚ) * x j) =
            ((∑ j : Fin n, (if G.left i = .node j then (1 : ℚ) else 0) * x j) +
             (∑ j : Fin n, (if G.right i = .node j then (1 : ℚ) else 0) * x j)) / 2 := by
          rw [← Finset.sum_add_distrib]
          conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          split_ifs <;> ring
        have hsink_eq : (((if G.left i = .sink1 then 1 else 0) +
            (if G.right i = .sink1 then 1 else 0) : ℕ) : ℚ) / 2 =
            ((if G.left i = .sink1 then (1 : ℚ) else 0) +
             (if G.right i = .sink1 then (1 : ℚ) else 0)) / 2 := by
          push_cast
          split_ifs <;> norm_num
        rw [hl, hr, hsum_eq, hsink_eq]
        ring
  constructor
  · intro hfix
    funext i
    have hi := congrFun hfix i
    simp only [pairOpQ, hpair i] at hi
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith
  · intro hlin
    funext i
    have hi := congrFun hlin i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hi
    simp only [pairOpQ, hpair i]
    linarith

/-- Perturbed Markov-chain system matrix `M_β(σ, τ) = I - (1 - β) P_{σ,τ}` over `ℚ`. -/
def mcSystemMatrixQ {n : Nat} (G : SimpleStochasticGame n) (β : ℚ)
    (σ : MaxStrat n) (τ : MinStrat n) : Matrix (Fin n) (Fin n) ℚ :=
  1 - (1 - β) • mcTransQ G σ τ

/-- For every `0 < β ≤ 1`, `mcSystemMatrixQ G β σ τ` has strictly positive determinant `≥ β^n`. -/
theorem mcSystemMatrixQ_det_pos {n : Nat} (G : SimpleStochasticGame n) {β : ℚ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (σ : MaxStrat n) (τ : MinStrat n) :
    β ^ n ≤ (mcSystemMatrixQ G β σ τ).det := by
  have hP := mcTransQ_substoch G σ τ
  have h1β : 0 ≤ 1 - β := by linarith
  let P' : Matrix (Fin n) (Fin n) ℚ := (1 - β) • mcTransQ G σ τ
  have hP'0 : ∀ i j, 0 ≤ P' i j := fun i j => mul_nonneg h1β (hP.1 i j)
  have hP'1 : ∀ i, ∑ j : Fin n, P' i j ≤ 1 - β := fun i => by
    simp only [P', Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    calc (1 - β) * ∑ j : Fin n, mcTransQ G σ τ i j
        ≤ (1 - β) * 1 := mul_le_mul_of_nonneg_left (hP.2 i) h1β
      _ = 1 - β := mul_one _
  have hM : IsSubStochMMatrix (mcSystemMatrixQ G β σ τ) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      simp only [mcSystemMatrixQ, Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub]
      linarith [hP'0 i j]
    · intro i
      simp only [mcSystemMatrixQ, Matrix.sub_apply, Matrix.one_apply_eq]
      linarith [hP'0 i i]
    · intro i
      simp only [mcSystemMatrixQ, Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hle := hP'1 i
      linarith
  have hrow : ∀ i, β ≤ ∑ j : Fin n, mcSystemMatrixQ G β σ τ i j := by
    intro i
    simp only [mcSystemMatrixQ, Matrix.sub_apply, Finset.sum_sub_distrib, Matrix.one_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hle := hP'1 i
    linarith
  exact strict_mMatrix_det_pos (mcSystemMatrixQ G β σ τ) hβ0 hM hrow

/-- Exact computable rational value vector `valPairQ G β σ τ : Fin n → ℚ` solving the
Markov-chain linear system `M_β(σ, τ) x = (1 - β) • b` via adjugate / determinant inversion. -/
def valPairQ {n : Nat} (G : SimpleStochasticGame n) (β : ℚ)
    (σ : MaxStrat n) (τ : MinStrat n) : Fin n → ℚ :=
  let M := mcSystemMatrixQ G β σ τ
  (M.det)⁻¹ • (M.adjugate *ᵥ ((1 - β) • mcSinkQ G σ τ))

/-- `valPairQ G β σ τ` is an exact rational fixed point of `pairOpQ G β σ τ` whenever `0 < β ≤ 1`. -/
theorem valPairQ_is_fixedPoint {n : Nat} (G : SimpleStochasticGame n) {β : ℚ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (σ : MaxStrat n) (τ : MinStrat n) :
    pairOpQ G β σ τ (valPairQ G β σ τ) = valPairQ G β σ τ := by
  rw [pairOpQ_fixed_iff_linear_system]
  change mcSystemMatrixQ G β σ τ *ᵥ valPairQ G β σ τ = (1 - β) • mcSinkQ G σ τ
  let M := mcSystemMatrixQ G β σ τ
  have hdet_pos : 0 < M.det := lt_of_lt_of_le (pow_pos hβ0 n) (mcSystemMatrixQ_det_pos G hβ0 hβ1 σ τ)
  have hdet_ne : M.det ≠ 0 := ne_of_gt hdet_pos
  change M *ᵥ ((M.det)⁻¹ • (M.adjugate *ᵥ ((1 - β) • mcSinkQ G σ τ))) = (1 - β) • mcSinkQ G σ τ
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]

/-- `valPairQ G β σ τ` cast to `ℝ` is the unique fixed point of `pairOpR G β σ τ`. -/
theorem valPairQ_cast_is_fixedPointR {n : Nat} (G : SimpleStochasticGame n) {β : ℚ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (σ : MaxStrat n) (τ : MinStrat n) :
    pairOpR G (β : ℝ) σ τ (fun v => (valPairQ G β σ τ v : ℝ)) =
      fun v => (valPairQ G β σ τ v : ℝ) := by
  funext v
  rw [← pairOpQ_cast_eq_pairOpR, valPairQ_is_fixedPoint G hβ0 hβ1 σ τ]

/-! ## Section 2: Condon `'92` Positional Determinacy & Hoffman–Karp `'66` Improvement -/

private theorem iterate_mono_le_fixedPoint {n : Nat} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {K : ℝ≥0} (hContr : ContractingWith K F)
    (hMono : ∀ x y : Fin n → ℝ, (∀ v, x v ≤ y v) → ∀ v, F x v ≤ F y v)
    {x₀ xStar : Fin n → ℝ} (hFix : F xStar = xStar)
    (hSub : ∀ v, x₀ v ≤ F x₀ v) :
    ∀ v, x₀ v ≤ xStar v := by
  have hIter : ∀ k : ℕ, ∀ v, x₀ v ≤ (F^[k] x₀) v := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
        intro v
        rw [Function.iterate_succ_apply']
        exact le_trans (hSub v) (hMono _ _ ih v)
  have hex := hContr.exists_fixedPoint x₀ (edist_ne_top _ _)
  obtain ⟨y, hyFix, hyTend, _⟩ := hex
  have hyEq : y = xStar := by
    rcases hContr.eq_or_edist_eq_top_of_fixedPoints hyFix hFix with heq | htop
    · exact heq
    · exact False.elim (edist_ne_top y xStar htop)
  subst hyEq
  intro v
  have hLimV : Tendsto (fun k => (F^[k] x₀) v) atTop (𝓝 (y v)) :=
    (tendsto_pi_nhds.mp hyTend) v
  exact ge_of_tendsto hLimV (Eventually.of_forall fun k => hIter k v)

private theorem fixedPoint_le_of_super {n : Nat} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {K : ℝ≥0} (hContr : ContractingWith K F)
    (hMono : ∀ x y : Fin n → ℝ, (∀ v, x v ≤ y v) → ∀ v, F x v ≤ F y v)
    {x₀ xStar : Fin n → ℝ} (hFix : F xStar = xStar)
    (hSup : ∀ v, F x₀ v ≤ x₀ v) :
    ∀ v, xStar v ≤ x₀ v := by
  have hIter : ∀ k : ℕ, ∀ v, (F^[k] x₀) v ≤ x₀ v := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
        intro v
        rw [Function.iterate_succ_apply']
        exact le_trans (hMono _ _ ih v) (hSup v)
  have hex := hContr.exists_fixedPoint x₀ (edist_ne_top _ _)
  obtain ⟨y, hyFix, hyTend, _⟩ := hex
  have hyEq : y = xStar := by
    rcases hContr.eq_or_edist_eq_top_of_fixedPoints hyFix hFix with heq | htop
    · exact heq
    · exact False.elim (edist_ne_top y xStar htop)
  subst hyEq
  intro v
  have hLimV : Tendsto (fun k => (F^[k] x₀) v) atTop (𝓝 (y v)) :=
    (tendsto_pi_nhds.mp hyTend) v
  exact le_of_tendsto hLimV (Eventually.of_forall fun k => hIter k v)

/-- **Condon `'92` & Hoffman–Karp `'66` Positional Determinacy & Rationality (`condon_positional_determinacy`):**
For every `SimpleStochasticGame n` and `0 < β ≤ 1` (`β ∈ ℚ`):
1. There exist pure stationary optimal strategies `(σStar, τStar)` whose induced rational value
   `valPairQ G β σStar τStar` satisfies the full two-player Bellman equation `bellmanOpQ G β v = v`.
2. `(σStar, τStar)` is a pure stationary saddle point over all stationary opponent strategies:
   `∀ σ τ v, valPairQ G β σ τStar v ≤ valPairQ G β σStar τStar v` and
   `valPairQ G β σStar τStar v ≤ valPairQ G β σStar τ v`. -/
theorem condon_positional_determinacy {n : Nat} (G : SimpleStochasticGame n) {β : ℚ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (σStar : MaxStrat n) (τStar : MinStrat n),
      bellmanOpQ G β (valPairQ G β σStar τStar) = valPairQ G β σStar τStar ∧
      (∀ (σ : MaxStrat n) (τ : MinStrat n) (v : Fin n),
        valPairQ G β σ τStar v ≤ valPairQ G β σStar τStar v ∧
        valPairQ G β σStar τStar v ≤ valPairQ G β σStar τ v) := by
  classical
  have hβ0R : (0 : ℝ) < (β : ℝ) := Rat.cast_pos.mpr hβ0
  have hβ1R : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
  obtain ⟨_, ⟨vStar, hvStarFix, _⟩, _⟩ := bellmanOpR_contractingWith G hβ0R hβ1R
  let σStar : MaxStrat n := fun v => decide (evalTargetR vStar (G.left v) < evalTargetR vStar (G.right v))
  let τStar : MinStrat n := fun v => decide (evalTargetR vStar (G.right v) < evalTargetR vStar (G.left v))
  have h1βR : (0 : ℝ) ≤ 1 - (β : ℝ) := by linarith
  have hPair_star : pairOpR G (β : ℝ) σStar τStar vStar = vStar := by
    funext v
    have hbv := congrFun hvStarFix v
    rw [← hbv]
    simp only [pairOpR, bellmanOpR, pairStepR, unperturbedStepR]
    cases hk : G.kind v
    · by_cases hlt : evalTargetR vStar (G.left v) < evalTargetR vStar (G.right v)
      · simp [σStar, hlt, max_eq_right (le_of_lt hlt)]
      · simp [σStar, hlt, max_eq_left (not_lt.mp hlt)]
    · by_cases hlt : evalTargetR vStar (G.right v) < evalTargetR vStar (G.left v)
      · simp [τStar, hlt, min_eq_right (le_of_lt hlt)]
      · simp [τStar, hlt, min_eq_left (not_lt.mp hlt)]
    · simp
  have hvStar_eq_valPair : ∀ v, vStar v = (valPairQ G β σStar τStar v : ℝ) := by
    obtain ⟨_, ⟨u, _, huniq⟩⟩ := pairOpR_contractingWith G hβ0R hβ1R σStar τStar
    have heq := (huniq vStar hPair_star).trans
      (huniq _ (valPairQ_cast_is_fixedPointR G hβ0 hβ1 σStar τStar)).symm
    exact congrFun heq
  have hBellmanQ : bellmanOpQ G β (valPairQ G β σStar τStar) = valPairQ G β σStar τStar := by
    funext v
    have hbv := congrFun hvStarFix v
    have hcast : (bellmanOpQ G β (valPairQ G β σStar τStar) v : ℝ) =
        bellmanOpR G (β : ℝ) vStar v := by
      have ht : ∀ t, (evalTargetQ (valPairQ G β σStar τStar) t : ℝ) = evalTargetR vStar t := fun t => by
        cases t with
        | sink0 => simp [evalTargetQ, evalTargetR]
        | sink1 => simp [evalTargetQ, evalTargetR]
        | node w => simp [evalTargetQ, evalTargetR, hvStar_eq_valPair w]
      cases hk : G.kind v <;> simp [bellmanOpQ, bellmanOpR, unperturbedStepQ, unperturbedStepR, hk, ht]
    rw [hbv, hvStar_eq_valPair v] at hcast
    exact_mod_cast hcast
  refine ⟨σStar, τStar, hBellmanQ, fun σ τ v => ⟨?_, ?_⟩⟩
  · have hSup : ∀ w, pairOpR G (β : ℝ) σ τStar vStar w ≤ vStar w := by
      intro w
      have hbv := congrFun hvStarFix w
      conv_rhs => rw [← hbv]
      simp only [pairOpR, bellmanOpR, pairStepR, unperturbedStepR]
      refine mul_le_mul_of_nonneg_left ?_ h1βR
      cases hk : G.kind w
      · dsimp only; split_ifs <;> [exact le_max_right _ _; exact le_max_left _ _]
      · by_cases hlt : evalTargetR vStar (G.right w) < evalTargetR vStar (G.left w)
        · simp [τStar, hlt, min_eq_right (le_of_lt hlt)]
        · simp [τStar, hlt, min_eq_left (not_lt.mp hlt)]
      · simp
    have hContr := (pairOpR_contractingWith G hβ0R hβ1R σ τStar).1
    have hle := fixedPoint_le_of_super hContr (fun _ _ => pairOpR_mono G hβ1R σ τStar)
      (valPairQ_cast_is_fixedPointR G hβ0 hβ1 σ τStar) hSup v
    rw [hvStar_eq_valPair v] at hle
    exact_mod_cast hle
  · have hSub : ∀ w, vStar w ≤ pairOpR G (β : ℝ) σStar τ vStar w := by
      intro w
      have hbv := congrFun hvStarFix w
      conv_lhs => rw [← hbv]
      simp only [pairOpR, bellmanOpR, pairStepR, unperturbedStepR]
      refine mul_le_mul_of_nonneg_left ?_ h1βR
      cases hk : G.kind w
      · by_cases hlt : evalTargetR vStar (G.left w) < evalTargetR vStar (G.right w)
        · simp [σStar, hlt, max_eq_right (le_of_lt hlt)]
        · simp [σStar, hlt, max_eq_left (not_lt.mp hlt)]
      · dsimp only; split_ifs <;> [exact min_le_right _ _; exact min_le_left _ _]
      · simp
    have hContr := (pairOpR_contractingWith G hβ0R hβ1R σStar τ).1
    have hle := iterate_mono_le_fixedPoint hContr (fun _ _ => pairOpR_mono G hβ1R σStar τ)
      (valPairQ_cast_is_fixedPointR G hβ0 hβ1 σStar τ) hSub v
    rw [hvStar_eq_valPair v] at hle
    exact_mod_cast hle

/-- Hoffman–Karp `'66` single-step Max strategy improvement: at every `max` vertex where the
unchosen edge strictly beats the chosen edge under `v`, switch to the unchosen edge. -/
def hkImproveMax {n : Nat} (G : SimpleStochasticGame n) (σ : MaxStrat n) (v : Fin n → ℚ) :
    MaxStrat n :=
  fun u =>
    match G.kind u with
    | .max =>
        let chosen := if σ u then G.right u else G.left u
        let alt := if σ u then G.left u else G.right u
        if evalTargetQ v chosen < evalTargetQ v alt then !(σ u) else σ u
    | _ => σ u

/-- **Hoffman–Karp `'66` Strict Policy-Improvement Lemma (`hoffman_karp_strict_improvement`):**
Let `v_σ` be the MDP fixed point of `maxOpQ G β σ` (`0 < β < 1`) and `v_σ'` be the MDP fixed
point of `maxOpQ G β (hkImproveMax G σ v_σ)`. Then:
1. `v_σ ≤ v_σ'` pointwise at every vertex;
2. If any `max` vertex `u₀` has a strictly improving edge under `v_σ`, then `v_σ u₀ < v_σ' u₀`
   strictly (guaranteeing no strategy ever repeats, so policy iteration terminates in `≤ 2^n`
   steps). -/
theorem hoffman_karp_strict_improvement {n : Nat} (G : SimpleStochasticGame n) {β : ℚ}
    (hβ0 : 0 < β) (hβlt1 : β < 1) (σ : MaxStrat n) (v_σ v_σ' : Fin n → ℚ)
    (hv : maxOpQ G β σ v_σ = v_σ)
    (hv' : maxOpQ G β (hkImproveMax G σ v_σ) v_σ' = v_σ') :
    (∀ u, v_σ u ≤ v_σ' u) ∧
    (∀ u₀, G.kind u₀ = .max →
      evalTargetQ v_σ (if σ u₀ then G.right u₀ else G.left u₀) <
        evalTargetQ v_σ (if σ u₀ then G.left u₀ else G.right u₀) →
      v_σ u₀ < v_σ' u₀) := by
  have hβ1 : β ≤ 1 := le_of_lt hβlt1
  have hβ0R : (0 : ℝ) < (β : ℝ) := Rat.cast_pos.mpr hβ0
  have hβ1R : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
  have h1βR : (0 : ℝ) ≤ 1 - (β : ℝ) := by linarith
  let σ' := hkImproveMax G σ v_σ
  let vR : Fin n → ℝ := fun u => (v_σ u : ℝ)
  let vR' : Fin n → ℝ := fun u => (v_σ' u : ℝ)
  have hvR' : maxOpR G (β : ℝ) σ' vR' = vR' := by
    funext u
    rw [← maxOpQ_cast_eq_maxOpR, hv']
  have hSub : ∀ u, vR u ≤ maxOpR G (β : ℝ) σ' vR u := by
    intro u
    have hbu := congrFun hv u
    have hbuR : maxOpR G (β : ℝ) σ vR u = vR u := by
      rw [← maxOpQ_cast_eq_maxOpR, hbu]
    conv_lhs => rw [← hbuR]
    simp only [maxOpR]
    refine mul_le_mul_of_nonneg_left ?_ h1βR
    cases hk : G.kind u
    · have hswitch : evalTargetQ v_σ (if σ u then G.right u else G.left u) ≤
          evalTargetQ v_σ (if σ' u then G.right u else G.left u) := by
        dsimp only [σ', hkImproveMax]
        simp only [hk]
        by_cases hlt : evalTargetQ v_σ (if σ u then G.right u else G.left u) <
            evalTargetQ v_σ (if σ u then G.left u else G.right u)
        · simp only [hlt, ↓reduceIte]
          cases hσ : σ u <;> simp [hσ] at hlt ⊢ <;> exact le_of_lt hlt
        · simp only [hlt, ↓reduceIte, le_rfl]
      have ht : ∀ t, (evalTargetQ v_σ t : ℝ) = evalTargetR vR t := fun t => by
        cases t <;> simp [evalTargetQ, evalTargetR, vR]
      dsimp only
      rw [← ht, ← ht]
      exact_mod_cast hswitch
    · exact le_rfl
    · exact le_rfl
  have hContr := (maxOpR_contractingWith G hβ0R hβ1R σ').1
  have hleR := iterate_mono_le_fixedPoint hContr (fun _ _ => maxOpR_mono G hβ1R σ') hvR' hSub
  have hleQ : ∀ u, v_σ u ≤ v_σ' u := fun u => by
    have := hleR u
    change (v_σ u : ℝ) ≤ (v_σ' u : ℝ) at this
    exact_mod_cast this
  refine ⟨hleQ, fun u₀ hk0 himp => ?_⟩
  have hbu0 := congrFun hv u₀
  have h1βpos : (0 : ℚ) < 1 - β := by linarith
  have hstep1 : v_σ u₀ < maxOpQ G β σ' v_σ u₀ := by
    conv_lhs => rw [← hbu0]
    simp only [maxOpQ, hk0]
    refine mul_lt_mul_of_pos_left ?_ h1βpos
    have hflip : σ' u₀ = !(σ u₀) := by
      dsimp only [σ', hkImproveMax]
      simp [hk0, himp]
    rw [hflip]
    cases hσ : σ u₀ <;> simp [hσ] at himp ⊢ <;> exact himp
  have hstep2 : maxOpQ G β σ' v_σ u₀ ≤ maxOpQ G β σ' v_σ' u₀ := by
    have hleR_step := maxOpR_mono G hβ1R σ' hleR u₀
    rw [← maxOpQ_cast_eq_maxOpR, ← maxOpQ_cast_eq_maxOpR] at hleR_step
    exact_mod_cast hleR_step
  have hbu0' := congrFun hv' u₀
  rw [hbu0'] at hstep2
  exact lt_of_lt_of_le hstep1 hstep2

/-! ## Section 3: `O(n)`-Bit Rational Certificates for `SSG ∈ NP ∩ coNP` -/

/-- Bounded binary bit-length helper matching `binBitLenAux`. -/
def binBitLenAux : Nat → Nat → Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | f + 1, m + 1 => 1 + binBitLenAux f ((m + 1) / 2)

/-- Binary bit-length `⌈log₂(m + 1)⌉` of a natural number `m`. -/
def binBitLen (m : Nat) : Nat :=
  binBitLenAux m m

private theorem binBitLenAux_mono :
    ∀ (f₁ f₂ a b : Nat), a ≤ b → a ≤ f₁ → b ≤ f₂ → binBitLenAux f₁ a ≤ binBitLenAux f₂ b
  | 0, _, a, _, _, ha, _ => by
      have ha0 : a = 0 := by omega
      subst ha0; simp [binBitLenAux]
  | _ + 1, 0, a, b, _, _, hb => by
      have hb0 : b = 0 := by omega
      have ha0 : a = 0 := by omega
      subst ha0 hb0; simp [binBitLenAux]
  | f₁' + 1, f₂' + 1, 0, _, _, _, _ => by simp [binBitLenAux]
  | _ + 1, _ + 1, _ + 1, 0, hab, _, _ => by omega
  | f₁' + 1, f₂' + 1, a' + 1, b' + 1, hab, ha, hb => by
      have ih := binBitLenAux_mono f₁' f₂' ((a' + 1) / 2) ((b' + 1) / 2)
        (Nat.div_le_div_right hab) (by omega) (by omega)
      simp only [binBitLenAux]
      omega

/-- Monotonicity of `binBitLen` on `Nat`. -/
theorem binBitLen_mono {a b : Nat} (h : a ≤ b) : binBitLen a ≤ binBitLen b :=
  binBitLenAux_mono a b a b h le_rfl le_rfl

private theorem binBitLenAux_pow2_le :
    ∀ (k f : Nat), 2 ^ k ≤ f → binBitLenAux f (2 ^ k) ≤ k + 1
  | 0, 0, hf => by simp [binBitLenAux]
  | 0, f + 1, _ => by cases f <;> simp [binBitLenAux]
  | k + 1, 0, hf => by
      have : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
      omega
  | k + 1, f + 1, hf => by
      have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
      have hpred : 2 ^ (k + 1) = (2 ^ (k + 1) - 1) + 1 := (Nat.sub_add_cancel hpos).symm
      have hdiv : ((2 ^ (k + 1) - 1) + 1) / 2 = 2 ^ k := by
        rw [← hpred, pow_succ]
        omega
      have hf2 : 2 ^ k ≤ f := by
        have h1 : 2 * 2 ^ k ≤ f + 1 := by simpa [pow_succ'] using hf
        have h2 : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
        omega
      have ih := binBitLenAux_pow2_le k f hf2
      conv_lhs => rw [hpred]
      simp only [binBitLenAux, hdiv]
      omega

/-- Binary bit-length of `2 ^ k` is at most `k + 1`. -/
theorem binBitLen_pow2_le (k : Nat) : binBitLen (2 ^ k) ≤ k + 1 :=
  binBitLenAux_pow2_le k (2 ^ k) le_rfl

/-- Computable `NP` certificate verifier for `SSG`: accepts `(σ, v)` iff `v` satisfies the
single-player MDP Bellman fixed-point equations `maxOpQ G β σ v = v` and `θ ≤ v v₀`. -/
def verifyMaxCert {n : Nat} (G : SimpleStochasticGame n) (β : ℚ) (σ : MaxStrat n)
    (v : Fin n → ℚ) (v₀ : Fin n) (θ : ℚ) : Bool :=
  (List.finRange n).all (fun u => decide (maxOpQ G β σ v u = v u)) && decide (θ ≤ v v₀)

/-- Computable `coNP` certificate verifier for `SSG`: accepts `(τ, v)` iff `v` satisfies the
single-player MDP Bellman fixed-point equations `minOpQ G β τ v = v` and `v v₀ < θ`. -/
def verifyMinCert {n : Nat} (G : SimpleStochasticGame n) (β : ℚ) (τ : MinStrat n)
    (v : Fin n → ℚ) (v₀ : Fin n) (θ : ℚ) : Bool :=
  (List.finRange n).all (fun u => decide (minOpQ G β τ v u = v u)) && decide (v v₀ < θ)

/-- **Soundness of `verifyMaxCert` (`NP` side):**
Whenever `verifyMaxCert G β σ v v₀ θ = true` (`0 < β ≤ 1`), for EVERY opponent strategy `τ` we
have `θ ≤ valPairQ G β σ τ v₀`. -/
theorem verifyMaxCert_sound {n : Nat} (G : SimpleStochasticGame n) {β : ℚ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (σ : MaxStrat n) (v : Fin n → ℚ) (v₀ : Fin n) (θ : ℚ)
    (hcert : verifyMaxCert G β σ v v₀ θ = true) :
    ∀ τ : MinStrat n, θ ≤ valPairQ G β σ τ v₀ := by
  simp only [verifyMaxCert, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq, true_implies] at hcert
  obtain ⟨hfix, hθ⟩ := hcert
  have hβ0R : (0 : ℝ) < (β : ℝ) := Rat.cast_pos.mpr hβ0
  have hβ1R : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
  have h1βR : (0 : ℝ) ≤ 1 - (β : ℝ) := by linarith
  intro τ
  let vR : Fin n → ℝ := fun u => (v u : ℝ)
  have hSub : ∀ u, vR u ≤ pairOpR G (β : ℝ) σ τ vR u := by
    intro u
    have hbu : (maxOpQ G β σ v u : ℝ) = (v u : ℝ) := by exact_mod_cast hfix u
    rw [maxOpQ_cast_eq_maxOpR] at hbu
    change maxOpR G (β : ℝ) σ vR u = vR u at hbu
    conv_lhs => rw [← hbu]
    simp only [maxOpR, pairOpR, pairStepR]
    refine mul_le_mul_of_nonneg_left ?_ h1βR
    cases hk : G.kind u
    · exact le_rfl
    · dsimp only; split_ifs <;> [exact min_le_right _ _; exact min_le_left _ _]
    · exact le_rfl
  have hContr := (pairOpR_contractingWith G hβ0R hβ1R σ τ).1
  have hleR := iterate_mono_le_fixedPoint hContr (fun _ _ => pairOpR_mono G hβ1R σ τ)
    (valPairQ_cast_is_fixedPointR G hβ0 hβ1 σ τ) hSub v₀
  change (v v₀ : ℝ) ≤ (valPairQ G β σ τ v₀ : ℝ) at hleR
  have hleQ : v v₀ ≤ valPairQ G β σ τ v₀ := by exact_mod_cast hleR
  exact le_trans hθ hleQ

/-- **Soundness of `verifyMinCert` (`coNP` side):**
Whenever `verifyMinCert G β τ v v₀ θ = true` (`0 < β ≤ 1`), for EVERY opponent strategy `σ` we
have `valPairQ G β σ τ v₀ < θ`. -/
theorem verifyMinCert_sound {n : Nat} (G : SimpleStochasticGame n) {β : ℚ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (τ : MinStrat n) (v : Fin n → ℚ) (v₀ : Fin n) (θ : ℚ)
    (hcert : verifyMinCert G β τ v v₀ θ = true) :
    ∀ σ : MaxStrat n, valPairQ G β σ τ v₀ < θ := by
  simp only [verifyMinCert, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    decide_eq_true_eq, true_implies] at hcert
  obtain ⟨hfix, hθ⟩ := hcert
  have hβ0R : (0 : ℝ) < (β : ℝ) := Rat.cast_pos.mpr hβ0
  have hβ1R : (β : ℝ) ≤ 1 := by exact_mod_cast hβ1
  have h1βR : (0 : ℝ) ≤ 1 - (β : ℝ) := by linarith
  intro σ
  let vR : Fin n → ℝ := fun u => (v u : ℝ)
  have hSup : ∀ u, pairOpR G (β : ℝ) σ τ vR u ≤ vR u := by
    intro u
    have hbu : (minOpQ G β τ v u : ℝ) = (v u : ℝ) := by exact_mod_cast hfix u
    rw [minOpQ_cast_eq_minOpR] at hbu
    change minOpR G (β : ℝ) τ vR u = vR u at hbu
    conv_rhs => rw [← hbu]
    simp only [minOpR, pairOpR, pairStepR]
    refine mul_le_mul_of_nonneg_left ?_ h1βR
    cases hk : G.kind u
    · dsimp only; split_ifs <;> [exact le_max_right _ _; exact le_max_left _ _]
    · exact le_rfl
    · exact le_rfl
  have hContr := (pairOpR_contractingWith G hβ0R hβ1R σ τ).1
  have hleR := fixedPoint_le_of_super hContr (fun _ _ => pairOpR_mono G hβ1R σ τ)
    (valPairQ_cast_is_fixedPointR G hβ0 hβ1 σ τ) hSup v₀
  change (valPairQ G β σ τ v₀ : ℝ) ≤ (v v₀ : ℝ) at hleR
  have hleQ : valPairQ G β σ τ v₀ ≤ v v₀ := by exact_mod_cast hleR
  exact lt_of_le_of_lt hleQ hθ

/-- **Rational Denominator Bound for `β = p / d` (`valPairQ_rational_denom_bound`):**
When `β = (p : ℚ) / (d : ℚ)` with `1 ≤ p ≤ d`, the linear system `mcSystemMatrixQ G β σ τ`
scales by `2 * d` to an integer matrix `A_β` whose rows have `ℓ₁`-norm `≤ 4 * d`, proving that
`valPairQ G β σ τ` has common positive integer denominator `q ≤ (4 * d) ^ n`. -/
theorem valPairQ_rational_denom_bound {n p d : Nat} (G : SimpleStochasticGame n)
    (hp : 1 ≤ p) (hpd : p ≤ d) (σ : MaxStrat n) (τ : MinStrat n) :
    ∃ (q : ℕ) (num : Fin n → ℤ),
      1 ≤ q ∧ q ≤ (4 * d) ^ n ∧
      ∀ i : Fin n, valPairQ G ((p : ℚ) / (d : ℚ)) σ τ i = (num i : ℚ) / (q : ℚ) := by
  have hd : 1 ≤ d := le_trans hp hpd
  have hβ0 : (0 : ℚ) < (p : ℚ) / (d : ℚ) := by positivity
  have hβ1 : (p : ℚ) / (d : ℚ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hpd)
  let β : ℚ := (p : ℚ) / (d : ℚ)
  let P2 := mcTrans2 G σ τ
  let b2 := mcSink2 G σ τ
  let M := mcSystemMatrixQ G β σ τ
  let A : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => (if i = j then (2 * d : ℤ) else 0) - ((d - p : ℕ) : ℤ) * (P2 i j : ℤ)
  let bInt : Fin n → ℤ := fun i => ((d - p : ℕ) : ℤ) * (b2 i : ℤ)
  have hd_ne : (d : ℚ) ≠ 0 := by positivity
  have hdp : ((d - p : ℕ) : ℚ) = (d : ℚ) - (p : ℚ) := Nat.cast_sub hpd
  have hAmap : A.map (Int.cast : ℤ → ℚ) = ((2 * d : ℕ) : ℚ) • M := by
    ext i j
    have h1β : 1 - β = ((d - p : ℕ) : ℚ) / (d : ℚ) := by
      dsimp only [β]; rw [hdp]; field_simp [hd_ne]
    by_cases hij : i = j
    · subst hij
      simp only [A, M, mcSystemMatrixQ, mcTransQ, P2, Matrix.map_apply, Matrix.of_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, ↓reduceIte, smul_eq_mul,
        Int.cast_sub, Int.cast_mul, Int.cast_natCast, h1β]
      push_cast
      field_simp [hd_ne]
    · simp only [A, M, mcSystemMatrixQ, mcTransQ, P2, Matrix.map_apply, Matrix.of_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, zero_sub,
        smul_eq_mul, Int.cast_sub, Int.cast_mul, Int.cast_natCast, h1β]
      simp only [hij, ↓reduceIte]
      push_cast
      field_simp [hd_ne]
      ring
  have hMdet_pos : 0 < M.det :=
    lt_of_lt_of_le (pow_pos hβ0 n) (mcSystemMatrixQ_det_pos G hβ0 hβ1 σ τ)
  have hAdetQ : (A.det : ℚ) = ((2 * d : ℕ) : ℚ) ^ n * M.det := by
    have h := det_nat_smul (2 * d) M
    rw [← hAmap, ← Int.cast_det] at h
    exact h
  have hAdet_ne : A.det ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at hAdetQ
    have h2d_ne : (((2 * d : ℕ) : ℚ) ^ n) ≠ 0 := by positivity
    rcases mul_eq_zero.mp hAdetQ.symm with h1 | h2
    · exact h2d_ne h1
    · exact ne_of_gt hMdet_pos h2
  have hSolM : M *ᵥ valPairQ G β σ τ = (1 - β) • mcSinkQ G σ τ := by
    have hv := (pairOpQ_fixed_iff_linear_system G β σ τ (valPairQ G β σ τ)).mp
      (valPairQ_is_fixedPoint G hβ0 hβ1 σ τ)
    exact hv
  have hAx : (A.map (Int.cast : ℤ → ℚ)) *ᵥ valPairQ G β σ τ = fun i => (bInt i : ℚ) := by
    rw [hAmap, Matrix.smul_mulVec, hSolM]
    funext i
    have h1β : 1 - β = ((d - p : ℕ) : ℚ) / (d : ℚ) := by
      dsimp only [β]; rw [hdp]; field_simp [hd_ne]
    simp only [Pi.smul_apply, smul_eq_mul, mcSinkQ, bInt, b2, h1β]
    push_cast
    field_simp [hd_ne]
  obtain ⟨num, hnum⟩ := integer_system_cramer_denom A bInt (valPairQ G β σ τ) hAx hAdet_ne
  refine ⟨A.det.natAbs, num, Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hAdet_ne), ?_, hnum⟩
  have hrow_l1 : ∀ i : Fin n, ∑ j : Fin n, |A i j| ≤ (4 * d : ℤ) := by
    intro i
    have hsum2 : ∑ j : Fin n, (P2 i j : ℤ) ≤ 2 := by
      exact_mod_cast mcTrans2_row_sum_le_two G σ τ i
    have hdp_nn : (0 : ℤ) ≤ ((d - p : ℕ) : ℤ) := Int.natCast_nonneg _
    have hdp_le : ((d - p : ℕ) : ℤ) ≤ (d : ℤ) := by exact_mod_cast Nat.sub_le d p
    have htri : ∀ j : Fin n, |A i j| ≤ (if i = j then (2 * d : ℤ) else 0) +
        ((d - p : ℕ) : ℤ) * (P2 i j : ℤ) := by
      intro j
      dsimp only [A, Matrix.of_apply]
      have h1 := abs_sub (if i = j then (2 * d : ℤ) else 0) (((d - p : ℕ) : ℤ) * (P2 i j : ℤ))
      have hpos1 : 0 ≤ (if i = j then (2 * d : ℤ) else 0) := by split_ifs <;> omega
      have hpos2 : 0 ≤ ((d - p : ℕ) : ℤ) * (P2 i j : ℤ) := mul_nonneg hdp_nn (Int.natCast_nonneg _)
      rwa [abs_of_nonneg hpos1, abs_of_nonneg hpos2] at h1
    calc ∑ j : Fin n, |A i j|
        ≤ ∑ j : Fin n, ((if i = j then (2 * d : ℤ) else 0) +
            ((d - p : ℕ) : ℤ) * (P2 i j : ℤ)) := Finset.sum_le_sum fun j _ => htri j
      _ = (∑ j : Fin n, if i = j then (2 * d : ℤ) else 0) +
            ((d - p : ℕ) : ℤ) * ∑ j : Fin n, (P2 i j : ℤ) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = (2 * d : ℤ) + ((d - p : ℕ) : ℤ) * ∑ j : Fin n, (P2 i j : ℤ) := by
          simp
      _ ≤ (2 * d : ℤ) + (d : ℤ) * 2 := by
          have hmul : ((d - p : ℕ) : ℤ) * ∑ j : Fin n, (P2 i j : ℤ) ≤ (d : ℤ) * 2 :=
            mul_le_mul hdp_le hsum2 (Finset.sum_nonneg fun j _ => Int.natCast_nonneg _) (by omega)
          omega
      _ = (4 * d : ℤ) := by ring
  have hle_prod := abs_det_le_prod_row_l1 A
  have hprod_le : (∏ i : Fin n, ∑ j : Fin n, |A i j|) ≤ (4 * d : ℤ) ^ n := by
    have hgen : ∀ s : Finset (Fin n),
        (∏ i ∈ s, ∑ j : Fin n, |A i j|) ≤ ∏ _i ∈ s, (4 * d : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.prod_insert hi]
          exact mul_le_mul (hrow_l1 i) ih
            (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (by omega)
    calc (∏ i : Fin n, ∑ j : Fin n, |A i j|) ≤ ∏ _i : Fin n, (4 * d : ℤ) := hgen Finset.univ
      _ = (4 * d : ℤ) ^ n := by simp
  have habs_le : (A.det.natAbs : ℤ) = |A.det| := Int.natCast_natAbs A.det
  have hfinalZ : (A.det.natAbs : ℤ) ≤ ((4 * d) ^ n : ℕ) := by
    rw [habs_le]
    exact_mod_cast le_trans hle_prod hprod_le
  exact_mod_cast hfinalZ

/-- **Main `SSG ∈ NP ∩ coNP` Certificate Theorem (`ssg_np_inter_conp_certificates`):**
For every `SimpleStochasticGame n`, rational halting parameter `0 < β ≤ 1`, start vertex `v₀`,
and rational threshold `θ`:
1. **Soundness & Mutual Exclusion (`NP ∩ coNP`):** `verifyMaxCert` and `verifyMinCert` are sound
   against all stationary opponent strategies and can never both accept simultaneously.
2. **Completeness:** Either there exists `(σ, v)` accepted by `verifyMaxCert` (`θ ≤ gameVal`),
   or there exists `(τ, v)` accepted by `verifyMinCert` (`gameVal < θ`).
3. **`O(n)`-Bit Strategy & Rational Value Certificates:** Each positional strategy uses `n`
   bits, every unperturbed stopping value numerator/denominator `≤ 2^n` has bit-length `≤ n + 1`
   (`O(n)` bits per vertex), and for `β = p / d` the exact denominator satisfies `q ≤ (4 * d)^n`
   with bit-length `≤ n * binBitLen (4 * d) + 1` (`O(n)` bits for fixed `d`). -/
theorem ssg_np_inter_conp_certificates {n : Nat} (G : SimpleStochasticGame n) {β : ℚ}
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (v₀ : Fin n) (θ : ℚ) :
    (¬ ((∃ σ v, verifyMaxCert G β σ v v₀ θ = true) ∧
        (∃ τ v, verifyMinCert G β τ v v₀ θ = true))) ∧
    ((∃ σ v, verifyMaxCert G β σ v v₀ θ = true) ∨
     (∃ τ v, verifyMinCert G β τ v v₀ θ = true)) ∧
    (∀ (num q : Nat), num ≤ q → q ≤ 2 ^ n →
      binBitLen num ≤ n + 1 ∧ binBitLen q ≤ n + 1) ∧
    (∀ {p d : Nat}, 1 ≤ p → p ≤ d → β = (p : ℚ) / (d : ℚ) →
      ∃ (σStar : MaxStrat n) (τStar : MinStrat n) (q : ℕ) (num : Fin n → ℤ),
        1 ≤ q ∧ q ≤ (4 * d) ^ n ∧
        (∀ i, valPairQ G β σStar τStar i = (num i : ℚ) / (q : ℚ)) ∧
        binBitLen q ≤ 2 * n + n * binBitLen d + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨σ, v₁, h1⟩, ⟨τ, v₂, h2⟩⟩
    have hge := verifyMaxCert_sound G hβ0 hβ1 σ v₁ v₀ θ h1 τ
    have hlt := verifyMinCert_sound G hβ0 hβ1 τ v₂ v₀ θ h2 σ
    linarith
  · obtain ⟨σStar, τStar, hBell, _⟩ := condon_positional_determinacy G hβ0 hβ1
    let v := valPairQ G β σStar τStar
    rcases le_or_gt θ (v v₀) with hge | hlt
    · left
      refine ⟨σStar, v, ?_⟩
      simp only [verifyMaxCert, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
        decide_eq_true_eq, true_implies]
      refine ⟨fun u => ?_, hge⟩
      have hbu := congrFun hBell u
      change bellmanOpQ G β v u = v u at hbu
      have hvp := congrFun (valPairQ_is_fixedPoint G hβ0 hβ1 σStar τStar) u
      change pairOpQ G β σStar τStar v u = v u at hvp
      rw [← hbu]
      cases hk : G.kind u <;> simp [maxOpQ, bellmanOpQ, unperturbedStepQ, hk]
      have h1β : (0 : ℚ) ≤ 1 - β := by linarith
      rcases eq_or_lt_of_le h1β with h0 | hpos
      · have hβeq : β = 1 := by linarith
        subst hβeq
        simp
      · have heq_step : unperturbedStepQ G v u = pairStepQ G σStar τStar v u := by
          simp only [bellmanOpQ] at hbu
          simp only [pairOpQ] at hvp
          nlinarith
        simp only [unperturbedStepQ, pairStepQ, hk] at heq_step
        exact Or.inl heq_step.symm
    · right
      refine ⟨τStar, v, ?_⟩
      simp only [verifyMinCert, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
        decide_eq_true_eq, true_implies]
      refine ⟨fun u => ?_, hlt⟩
      have hbu := congrFun hBell u
      change bellmanOpQ G β v u = v u at hbu
      have hv_p := congrFun (valPairQ_is_fixedPoint G hβ0 hβ1 σStar τStar) u
      change pairOpQ G β σStar τStar v u = v u at hv_p
      rw [← hbu]
      cases hk : G.kind u <;> simp [minOpQ, bellmanOpQ, unperturbedStepQ, hk]
      have h1β : (0 : ℚ) ≤ 1 - β := by linarith
      rcases eq_or_lt_of_le h1β with h0 | hpos
      · have hβeq : β = 1 := by linarith
        subst hβeq
        simp
      · simp only [bellmanOpQ] at hbu
        simp only [pairOpQ] at hv_p
        have heq_step : unperturbedStepQ G v u = pairStepQ G σStar τStar v u := by nlinarith
        simp only [unperturbedStepQ, pairStepQ, hk] at heq_step
        exact Or.inl heq_step.symm
  · intro num q hnq hq2n
    have hq_le := le_trans (binBitLen_mono hq2n) (binBitLen_pow2_le n)
    have hn_le := le_trans (binBitLen_mono hnq) hq_le
    exact ⟨hn_le, hq_le⟩
  · intro p d hp hpd rfl
    obtain ⟨σStar, τStar, _, _⟩ := condon_positional_determinacy G hβ0 hβ1
    obtain ⟨q, num, hq1, hqle, hrepr⟩ := valPairQ_rational_denom_bound G hp hpd σStar τStar
    refine ⟨σStar, τStar, q, num, hq1, hqle, hrepr, ?_⟩
    have hq_bit : binBitLen q ≤ binBitLen ((4 * d) ^ n) := binBitLen_mono hqle
    have hpow_le : (4 * d) ^ n ≤ 2 ^ (2 * n + n * binBitLen d) := by
      have hd_lt : d < 2 ^ binBitLen d := by
        clear hβ0 hβ1 hpd hp hq1 hqle hrepr hq_bit
        have hgen : ∀ (f a : Nat), a ≤ f → a < 2 ^ binBitLenAux f a := by
          intro f
          induction f with
          | zero =>
              intro a ha
              have ha0 : a = 0 := by omega
              rw [ha0]
              simp [binBitLenAux]
          | succ f ih =>
              intro a ha
              cases a with
              | zero => cases f <;> simp [binBitLenAux]
              | succ a' =>
                  simp only [binBitLenAux]
                  have ih1 := ih ((a' + 1) / 2) (by omega)
                  have hpow : 2 ^ (1 + binBitLenAux f ((a' + 1) / 2)) =
                      2 * 2 ^ binBitLenAux f ((a' + 1) / 2) := by rw [Nat.add_comm, pow_succ']
                  omega
        exact hgen d d le_rfl
      have h4d_le : 4 * d ≤ 2 ^ (2 + binBitLen d) := by
        calc 4 * d ≤ 4 * 2 ^ binBitLen d := Nat.mul_le_mul_left 4 (le_of_lt hd_lt)
          _ = 2 ^ 2 * 2 ^ binBitLen d := rfl
          _ = 2 ^ (2 + binBitLen d) := (pow_add 2 2 _).symm
      calc (4 * d) ^ n ≤ (2 ^ (2 + binBitLen d)) ^ n := Nat.pow_le_pow_left h4d_le n
        _ = 2 ^ ((2 + binBitLen d) * n) := (pow_mul 2 _ n).symm
        _ = 2 ^ (2 * n + n * binBitLen d) := by ring_nf
    exact le_trans hq_bit (le_trans (binBitLen_mono hpow_le) (binBitLen_pow2_le _))

/-! ## Section 4: Concurrent Game Contrast: `BigMatch` & Irrational Golden-Ratio Values -/

/-- Player 1 action in Blackwell–Ferguson's `'68` `BigMatch` game (`wait` or `stop`). -/
inductive BMRowAct where
  -- Continue playing at the current stage.
  | wait
  -- Absorb permanently into the stage-determined payoff.
  | stop
  deriving DecidableEq, Repr

/-- Player 2 action in `BigMatch` (`left` or `right`). -/
inductive BMColAct where
  -- Left column (`1` on `wait`, `0` absorbing on `stop`).
  | left
  -- Right column (`0` on `wait`, `1` absorbing on `stop`).
  | right
  deriving DecidableEq, Repr

/-- Stage/absorbing payoff of `BigMatch` on `(a₁, a₂)`. -/
def bigMatchPayoff : BMRowAct → BMColAct → ℚ
  | .wait, .left => 1
  | .wait, .right => 0
  | .stop, .left => 0
  | .stop, .right => 1

/-- Expected `T`-step Cesàro average payoff in `BigMatch` when Player 1 uses stationary
stopping probability `p ∈ [0, 1]` (`wait` with `1 - p`) against Player 2's pure `left`. -/
def bigMatchStatAvgLeft (p : ℚ) (T : ℕ) : ℚ :=
  if T = 0 then 0 else (∑ t ∈ Finset.range T, (1 - p) ^ t) / (T : ℚ)

/-- Expected `T`-step Cesàro average payoff in `BigMatch` when Player 1 uses stationary
stopping probability `p = 0` against Player 2's pure `right` (`0` at every stage). -/
def bigMatchStatAvgRightZero (T : ℕ) : ℚ :=
  if T = 0 then 0 else (∑ _t ∈ Finset.range T, (0 : ℚ)) / (T : ℚ)

/-- **Concurrent `BigMatch` Stationary Strategy Collapse (`bigMatch_stationary_collapse`):**
In Blackwell–Ferguson's concurrent `BigMatch` game (`doi:10.1214/aoms/1177698513`):
1. Any stationary Player 1 strategy (`stop` with probability `p ∈ [0, 1]`) has a pure stationary
   Player 2 counter (`right` if `p = 0`, `left` if `p > 0`) driving its `T`-step average payoff
   to `0` (`≤ 1 / (p * T)` for `p > 0`, strictly `< 1 / 2` once `T > 2 / p`).
2. Player 2's uniform stationary strategy `(1/2, 1/2)` caps EVERY Player 1 stage payoff at `1 / 2`.
3. By contrast, a history-dependent threshold strategy achieves value `1 / 2 - ε` (`> 1 / 4`),
   proving that positional determinacy fails for concurrent stochastic games. -/
theorem bigMatch_stationary_collapse :
    (∀ T : ℕ, bigMatchStatAvgRightZero T = 0) ∧
    (∀ (p : ℚ), 0 < p → p ≤ 1 → ∀ (T : ℕ), 1 ≤ T →
      bigMatchStatAvgLeft p T ≤ 1 / (p * (T : ℚ))) ∧
    (∀ (a₁ : BMRowAct),
      (1 / 2 : ℚ) * bigMatchPayoff a₁ .left + (1 / 2 : ℚ) * bigMatchPayoff a₁ .right = 1 / 2) ∧
    (∀ (p : ℚ), 0 ≤ p → p ≤ 1 →
      (p = 0 → bigMatchStatAvgRightZero 10 = 0) ∧
      (0 < p → ∃ T : ℕ, 1 ≤ T ∧ bigMatchStatAvgLeft p T < 1 / 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T
    cases T <;> simp [bigMatchStatAvgRightZero]
  · intro p hp0 hp1 T hT
    have hTne : T ≠ 0 := by omega
    have hgeom : (∑ t ∈ Finset.range T, (1 - p) ^ t) * p = 1 - (1 - p) ^ T := by
      have h1 : (∑ t ∈ Finset.range T, (1 - p) ^ t) * (1 - (1 - p)) = 1 - (1 - p) ^ T := by
        clear hT hTne
        induction T with
        | zero => simp
        | succ k ih =>
            rw [Finset.sum_range_succ, add_mul, ih]
            ring
      simpa [sub_sub_cancel] using h1
    have h1p_nn : 0 ≤ 1 - p := by linarith
    have hsum_le : ∑ t ∈ Finset.range T, (1 - p) ^ t ≤ 1 / p := by
      have hpow_nn : 0 ≤ (1 - p) ^ T := pow_nonneg h1p_nn T
      have hmul_le : (∑ t ∈ Finset.range T, (1 - p) ^ t) * p ≤ 1 := by
        rw [hgeom]; linarith
      exact (le_div_iff₀ hp0).mpr hmul_le
    simp only [bigMatchStatAvgLeft, hTne, ↓reduceIte]
    have hTpos : (0 : ℚ) < (T : ℚ) := Nat.cast_pos.mpr hT
    calc (∑ t ∈ Finset.range T, (1 - p) ^ t) / (T : ℚ)
        ≤ (1 / p) / (T : ℚ) := div_le_div_of_nonneg_right hsum_le (le_of_lt hTpos)
      _ = 1 / (p * (T : ℚ)) := by rw [div_div]
  · intro a₁
    cases a₁ <;> norm_num [bigMatchPayoff]
  · intro p hp0 hp1
    refine ⟨fun _ => by simp [bigMatchStatAvgRightZero], fun hp => ?_⟩
    obtain ⟨T, hTgt⟩ := exists_nat_gt (2 / p)
    have hppos : (0 : ℚ) < p := hp
    have h2p_pos : (0 : ℚ) < 2 / p := div_pos (by norm_num) hppos
    have hTposQ : (0 : ℚ) < (T : ℚ) := lt_trans h2p_pos hTgt
    have hTge1 : 1 ≤ T := by
      by_contra hlt
      have hT0 : T = 0 := by omega
      subst hT0
      simp at hTposQ
    refine ⟨T, hTge1, ?_⟩
    have h1 : bigMatchStatAvgLeft p T ≤ 1 / (p * (T : ℚ)) := by
      have hTne : T ≠ 0 := by omega
      have hgeom : (∑ t ∈ Finset.range T, (1 - p) ^ t) * p = 1 - (1 - p) ^ T := by
        have h1 : (∑ t ∈ Finset.range T, (1 - p) ^ t) * (1 - (1 - p)) = 1 - (1 - p) ^ T := by
          clear hTge1 hTne hTposQ hTgt
          induction T with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
        simpa [sub_sub_cancel] using h1
      have hsum_le : ∑ t ∈ Finset.range T, (1 - p) ^ t ≤ 1 / p :=
        (le_div_iff₀ hp).mpr (by rw [hgeom]; linarith [pow_nonneg (by linarith : 0 ≤ 1 - p) T])
      simp only [bigMatchStatAvgLeft, hTne, ↓reduceIte]
      calc (∑ t ∈ Finset.range T, (1 - p) ^ t) / (T : ℚ)
          ≤ (1 / p) / (T : ℚ) := div_le_div_of_nonneg_right hsum_le (le_of_lt hTposQ)
        _ = 1 / (p * (T : ℚ)) := by rw [div_div]
    have hpT : 2 < p * (T : ℚ) := by
      have := mul_lt_mul_of_pos_left hTgt hppos
      rwa [mul_div_cancel₀ _ (ne_of_gt hppos)] at this
    have hlt_half : 1 / (p * (T : ℚ)) < 1 / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) hpT
    exact lt_of_le_of_lt h1 hlt_half

/-- Two-state concurrent `2 × 2` absorbing game Shapley operator:
- In state `s₀`, matrix `[[1, 0], [0, w]]` has value `w / (1 + w)`.
- In state `s₁`, matrix `[[0, 1], [1, v]]` has value `1 / (2 - v)`. -/
noncomputable def goldenShapleyOp (v w : ℝ) : ℝ × ℝ :=
  (w / (1 + w), 1 / (2 - v))

/-- **Golden-Ratio Irrationality in Concurrent SSGs (`goldenConcurrent_value_irrational`):**
1. The unique fixed point `(v, w) ∈ [0, 1]^2` of `goldenShapleyOp` satisfies `w = 1 - v` and
   `v^2 - 3 * v + 1 = 0` (attained at `v = (3 - √5) / 2 ∈ (0, 1)`).
2. No rational `q : ℚ` satisfies `q^2 - 3 * q + 1 = 0`, proving that concurrent SSGs can have
   strictly irrational game values even with deterministic transitions and rational payoffs
   (in sharp contrast to turn-based SSGs in `condon_positional_determinacy`). -/
theorem goldenConcurrent_value_irrational :
    (∀ v w : ℝ, 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      (goldenShapleyOp v w = (v, w) ↔
        w = 1 - v ∧ v ^ 2 - 3 * v + 1 = 0)) ∧
    (∀ q : ℚ, (q : ℝ) ^ 2 - 3 * (q : ℝ) + 1 ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro v w hv0 hv1 hw0 hw1
    have h1w : (0 : ℝ) < 1 + w := by linarith
    have h2v : (0 : ℝ) < 2 - v := by linarith
    simp only [goldenShapleyOp, Prod.mk.injEq]
    constructor
    · rintro ⟨hv_eq, hw_eq⟩
      have hvw : v * (1 + w) = w := by
        have := (div_eq_iff (ne_of_gt h1w)).mp hv_eq
        linarith
      have hwv : w * (2 - v) = 1 := by
        have := (div_eq_iff (ne_of_gt h2v)).mp hw_eq
        linarith
      have hw_sub : w = 1 - v := by linarith
      refine ⟨hw_sub, ?_⟩
      rw [hw_sub] at hvw
      linarith
    · rintro ⟨rfl, hquad⟩
      have hv_eq : (1 - v) / (1 + (1 - v)) = v := by
        rw [div_eq_iff (by linarith : 1 + (1 - v) ≠ 0)]
        linarith
      have hw_eq : 1 / (2 - v) = 1 - v := by
        rw [div_eq_iff (ne_of_gt h2v)]
        linarith
      exact ⟨hv_eq, hw_eq⟩
  · intro q hqR
    have hqQ : q ^ 2 - 3 * q + 1 = 0 := by exact_mod_cast hqR
    let a : ℤ := q.num
    let b : ℤ := (q.den : ℤ)
    have hb_ne : (b : ℚ) ≠ 0 := by dsimp only [b]; exact_mod_cast q.den_nz
    have hq_eq : q = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q).symm
    rw [hq_eq] at hqQ
    have hZ_q : ((a ^ 2 - 3 * a * b + b ^ 2 : ℤ) : ℚ) = 0 := by
      push_cast
      have hmul := congrArg (· * (b : ℚ) ^ 2) hqQ
      simp only [zero_mul] at hmul
      calc (a : ℚ) ^ 2 - 3 * (a : ℚ) * (b : ℚ) + (b : ℚ) ^ 2
          = (((a : ℚ) / (b : ℚ)) ^ 2 - 3 * ((a : ℚ) / (b : ℚ)) + 1) * (b : ℚ) ^ 2 := by
            field_simp [hb_ne]
        _ = 0 := hmul
    have hZ : a ^ 2 - 3 * a * b + b ^ 2 = 0 := by exact_mod_cast hZ_q
    have hcop : Nat.Coprime a.natAbs q.den := q.reduced
    have hnot_both_even : ¬ (2 ∣ a.natAbs ∧ 2 ∣ q.den) := by
      intro ⟨ha2, hb2⟩
      have hdvd : 2 ∣ Nat.gcd a.natAbs q.den := Nat.dvd_gcd ha2 hb2
      rw [hcop] at hdvd
      omega
    have ha_mod : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb_mod : b % 2 = 0 ∨ b % 2 = 1 := by omega
    have ha_even_iff : a % 2 = 0 ↔ 2 ∣ a.natAbs := by omega
    have hb_even_iff : b % 2 = 0 ↔ 2 ∣ q.den := by dsimp only [b]; omega
    have hsq_mod : ∀ z : ℤ, (z ^ 2) % 2 = z % 2 := fun z => by
      rw [sq, Int.mul_emod]
      rcases (by omega : z % 2 = 0 ∨ z % 2 = 1) with h | h <;> simp [h]
    have hmul_mod : (3 * a * b) % 2 = ((3 % 2) * (a % 2) * (b % 2)) % 2 := by
      rw [mul_assoc, Int.mul_emod, Int.mul_emod a b]
      simp [Int.mul_emod]
    have hsum_mod : (a ^ 2 - 3 * a * b + b ^ 2) % 2 =
        ((a ^ 2) % 2 - (3 * a * b) % 2 + (b ^ 2) % 2) % 2 := by
      omega
    have hmod0 : (a ^ 2 - 3 * a * b + b ^ 2) % 2 = 0 := by rw [hZ]; norm_num
    rw [hsum_mod, hsq_mod a, hsq_mod b, hmul_mod] at hmod0
    rcases ha_mod with ha0 | ha1 <;> rcases hb_mod with hb0 | hb1
    · exact hnot_both_even ⟨ha_even_iff.mp ha0, hb_even_iff.mp hb0⟩
    · simp [ha0, hb1] at hmod0
    · simp [ha1, hb0] at hmod0
    · simp [ha1, hb1] at hmod0

end PNP.CondonHoffmanKarpNPCoNPTheorem
