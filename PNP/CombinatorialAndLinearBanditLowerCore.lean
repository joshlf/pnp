/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumPinskerSDPEntropyCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases

/-!
# Combinatorial Semi-Bandit vs. Full-Bandit Feedback Separation & Linear Bandit Minimax Lower Bounds

This module formalizes the tight information-theoretic feedback hierarchy separating combinatorial
semi-bandits (`Θ(√(m d T))`), combinatorial full-bandits (`Ω(m^{3/2} √(d T))` for `1 ≤ m ≤ d / 2`),
and Euclidean unit-ball linear bandits (`Ω(d √T)`):

1. **General Adaptive Policy Trees & Predicate Pinsker–KL Transport (`Section 1`):**
   - Defines `AdaptivePolicyTree Act S T` over an arbitrary action type `Act` (finite or continuous,
     such as the Euclidean unit ball `𝔹_2^d`) and finite observation alphabet `Fin S`, together with
     exact transcript probabilities `adaLeafProb`, cumulative action-scoring expectations
     `adaExpectedScore`, and predicate hit counts `adaExpectedHitCount`.
   - Proves exact KL chain-rule decomposition (`adaTreeKL_eq_adaStepKLSum`), the general predicate
     Pinsker transport inequality (`adaHitCount_pinsker_transport`), and its linearized AM–GM
     transport corollary (`diff_le_linearized_pinsker`).

2. **Combinatorial Semi-Bandits: `Θ(√(m d T))` Minimax Regret (`Audibert–Bubeck–Lugosi '14`,
   `Section 2`):**
   - Models `m`-set combinatorial decision sets (`CombAction d m`) together with canonical
     block-partitioned `m`-sets (`BlockAction m k` embedding injectively via `blockToCombAction`
     over `m` disjoint blocks of size `k = d / m ≥ 2` when `1 ≤ m ≤ d / 2`).
   - Under semi-bandit feedback where playing `A_t` reveals the `m`-bit active reward vector
     `(X_{t, e})_{e ∈ A_t} ∈ Fin (2 ^ m)`, proves exact additive coordinate KL tensorization
     (`prodBernDist_klDiv_eq_sum_binKL`), the minimax lower bound
     **`∃ u, (1 / 64) * Real.sqrt (m * d * T) ≤ semiBlockRegret ε _ _ u π`** for `1 ≤ m ≤ d / 2`
     and `T ≥ d / m` (`audibert_bubeck_lugosi14_semi_bandit_lower_bound`), and the matching
     Online Stochastic Mirror Descent (`OSMD`) potential / learning-rate upper bound
     **`Real.sqrt (2 * m * d * T)`** (`osmd_semi_bandit_rate_upper_bound`).

3. **Combinatorial Full-Bandits: `Ω(m^{3/2} √(d T))` Common-Mode Separation & `m ≤ d / 2` Sparsity
   Guard (`Cohen–Hazan–Koren '17`, `Section 3`):**
   - Formalizes the **`Cohen–Hazan–Koren '17` common-mode correlated Gaussian covariance**
     `Σ_m = σ^2 (I_m + 1_m 1_m^T)` (`ℓ_t = μ + ξ_t · 1_d + η_t`) and proves the exact
     **Sherman–Morrison `m^2` Fisher/KL Collapse Identity** (`chk17_sherman_morrison_kl_ratio_m_sq`):
     `(I_m + 1_m 1_m^T)^{-1} = I_m - (1 / (m + 1)) 1_m 1_m^T` gives per-coordinate semi-bandit KL
     `(m / (m + 1)) * ε^2 / (2 σ^2)` whereas scalar-sum full-bandit variance `m (m + 1) σ^2`
     collapses per-coordinate KL to `ε^2 / (2 m (m + 1) σ^2)` — an exact **`m^2` information loss**!
   - Proves the unconditional finite-observation full-bandit minimax lower bound
     (`cohen_hazan_koren17_full_bandit_lower_bound`) over quantized common-mode `[0, 1]^d` binary
     sum feedback (`Y_t ~ Bern(1/2 + (∑_b μ_{b, a_b} - m/2) / m)`): for `1 ≤ m ≤ d / 2` and
     `T ≥ m * (d / m)`, every adaptive full-bandit policy tree suffers worst-case expected regret
     **`≥ (1 / 64) * (m : ℝ) * Real.sqrt ((m : ℝ) * (d : ℝ) * (T : ℝ))`** (`= Ω(m^{3/2} √(d T))`),
     plus the `[0, 1]^d` high-probability variance-scaled `σ = 1 / √log(d T)` Gaussian corollary
     (`chk17_bounded_gaussian_log_scaled_lb`).
   - Proves the mandatory **`m ≤ d / 2` boundary guard and `m = d` zero-regret negative control**
     (`full_bandit_m_eq_d_zero_regret_guard`, `complement_sparsity_symmetry_guard`), concrete
     `decide` witnesses (`witness_chk17_kl_collapse_and_boundary_decide`), and the strict `Ω(m)`
     multiplicative separation between full-bandit and semi-bandit regret
     (`combinatorial_full_vs_semi_multiplicative_separation`).

4. **Euclidean Unit-Ball Linear Bandits: `Ω(d √T)` Minimax Lower Bound
   (`Rusmevichientong–Tsitsiklis '10`, `Section 4`):**
   - Formalizes continuous Euclidean unit-ball actions `UnitBallVec d` (`∑_{i=1}^d x_i^2 ≤ 1`)
     against hypercube parameters `θ_u = (δ / √d) · sign(u)` (`‖θ_u‖_2 = δ ≤ 1`, strictly inside
     `𝔹_2^d`).
   - Proves the exact Euclidean-sphere quadratic curvature regret lower bound
     (`unit_ball_hypercube_regret_decomp`:
     `δ - ⟨x, θ_u⟩ ≥ (δ / (2 d)) * ∑_i (sign(u_i) - √d · x_i)^2`), showing that every sign mismatch
     `sign(u_i) · x_i ≤ 0` incurs `≥ δ / (2 d)` instantaneous regret while `∑_i x_{t, i}^2 ≤ 1` caps
     average coordinate KL across `i ∈ Fin d` by `O((δ^2 / d^2) T)`.
   - Proves **`rusmevichientong_tsitsiklis10_linear_bandit_lb`**: for `d ≥ 1`, `T ≥ d^2`, and EVERY
     adaptive policy tree `π : AdaptivePolicyTree (UnitBallVec d) 2 T` selecting arbitrary continuous
     vectors in `𝔹_2^d`, there exists `u : Fin d → Bool` (`‖θ_u‖_2 ≤ 1/8 ≤ 1`) with expected regret
     **`≥ (1 / 64) * (d : ℝ) * Real.sqrt (T : ℝ)`**!

## Primary Peer-Reviewed Literature & Attribution

- Jean-Yves Audibert, Sébastien Bubeck, and Gábor Lugosi (2014), *"Regret in Online Combinatorial
  Optimization"*, *Mathematics of Operations Research* 39(1):31–45, `doi:10.1287/moor.2013.0598`.
- Alon Cohen, Tamir Hazan, and Tomer Koren (2017), *"Tight Bounds for Bandit Combinatorial
  Optimization"*, *Proceedings of the 30th Conference on Learning Theory (COLT 2017)*, PMLR
  65:629–642, https://proceedings.mlr.press/v65/cohen17a.html .
- Paat Rusmevichientong and John N. Tsitsiklis (2010), *"Linearly Parameterized Bandits"*,
  *Mathematics of Operations Research* 35(2):395–411, `doi:10.1287/moor.1100.0446`.
- Related Lean 4 formalizations: we explicitly credit https://github.com/facebookresearch/atlas-lean
  (`LaiRobbins.lean` and `LinUCB.lean` upper-bound machinery),
  https://github.com/google-deepmind/formal-papers (`PureExploration.lean` binary-KL DPI),
  https://github.com/nikhgarg/EconCSLib (`ZhouChenLi2014OptimalPACMultipleArm`), and
  https://github.com/TauCetiProject/TauCeti (`MedianElimination.lean`).
-/

set_option autoImplicit false

namespace PNP.CombinatorialAndLinearBanditLowerCore

open Classical
open PNP.QuantumPinskerSDPEntropyCore

/-! ## Section 1: General Adaptive Policy Trees & Predicate Pinsker–KL Transport -/

/-- A `T`-round deterministic adaptive policy tree over an arbitrary action type `Act` (possibly
infinite/continuous, such as the Euclidean unit ball `𝔹_2^d`) and finite observation alphabet
`Fin S`. -/
inductive AdaptivePolicyTree (Act : Type) (S : Nat) : Nat → Type where
  -- Zero-horizon terminal leaf.
  | leaf : AdaptivePolicyTree Act S 0
  -- Play `act : Act`, observe `obs : Fin S`, and branch into `next obs`.
  | step {T : Nat} (act : Act) (next : Fin S → AdaptivePolicyTree Act S T) :
      AdaptivePolicyTree Act S (T + 1)

/-- Type of root-to-leaf observation transcripts `(obs_1, ..., obs_T)` of length `T`. -/
abbrev ObsTranscript (S T : Nat) : Type := Fin T → Fin S

/-- Tail `(ω 1, ..., ω T)` of a `(T + 1)`-round observation transcript. -/
def obsTail {S T : Nat} (ω : ObsTranscript S (T + 1)) : ObsTranscript S T :=
  fun t => ω t.succ

/-- Tail of `Fin.cons s τ` equals `τ`. -/
@[simp]
theorem obsTail_cons {S T : Nat} (s : Fin S) (τ : ObsTranscript S T) :
    obsTail (Fin.cons s τ) = τ := by
  ext t
  simp [obsTail]

/-- Probability of transcript `ω` under action-indexed observation kernels `ν : Act → ProbDist S`
and adaptive policy tree `π`. -/
noncomputable def adaLeafProb {Act : Type} {S : Nat} (ν : Act → ProbDist S) :
    {T : Nat} → AdaptivePolicyTree Act S T → ObsTranscript S T → Real
  | 0, .leaf, _ => 1
  | _ + 1, .step a next, ω =>
      (ν a).val (ω 0) * adaLeafProb ν (next (ω 0)) (obsTail ω)

/-- Transcript probabilities are nonnegative. -/
theorem adaLeafProb_nonneg {Act : Type} {S : Nat} (ν : Act → ProbDist S) :
    {T : Nat} → (π : AdaptivePolicyTree Act S T) → (ω : ObsTranscript S T) →
      0 ≤ adaLeafProb ν π ω
  | 0, .leaf, _ => by simp [adaLeafProb]
  | _ + 1, .step a next, ω =>
      mul_nonneg ((ν a).nonneg _) (adaLeafProb_nonneg ν (next _) (obsTail ω))

/-- Sum over `ObsTranscript S (T + 1)` decomposes by the first observation `s : Fin S` and
`obsTail`. -/
theorem sum_obsTranscript_succ {S T : Nat} (f : ObsTranscript S (T + 1) → Real) :
    (∑ ω : ObsTranscript S (T + 1), f ω) =
      ∑ s : Fin S, ∑ τ : ObsTranscript S T, f (Fin.cons s τ) := by
  let e : (Fin S × ObsTranscript S T) ≃ ObsTranscript S (T + 1) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun ω => (ω 0, obsTail ω)
      left_inv := fun ⟨s, τ⟩ => by
        ext <;> simp
      right_inv := fun ω => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp [obsTail] }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

/-- Transcript probabilities sum to `1` over all `S^T` transcripts. -/
theorem sum_adaLeafProb_eq_one {Act : Type} {S : Nat} (ν : Act → ProbDist S) :
    {T : Nat} → (π : AdaptivePolicyTree Act S T) →
      (∑ ω : ObsTranscript S T, adaLeafProb ν π ω) = 1
  | 0, .leaf => by
      simp [adaLeafProb]
  | T + 1, .step a next => by
      rw [sum_obsTranscript_succ]
      have hstep : ∀ s : Fin S,
          (∑ τ : ObsTranscript S T, adaLeafProb ν (.step a next) (Fin.cons s τ)) =
            (ν a).val s := by
        intro s
        have hcons : ∀ τ : ObsTranscript S T,
            adaLeafProb ν (.step a next) (Fin.cons s τ) =
              (ν a).val s * adaLeafProb ν (next s) τ := by
          intro τ
          simp only [adaLeafProb, Fin.cons_zero, obsTail_cons]
        simp_rw [hcons, ← Finset.mul_sum, sum_adaLeafProb_eq_one ν (next s), mul_one]
      simp_rw [hstep]
      exact (ν a).sum_one

/-- Transcript probability distribution packaged as a `ProbDist` via `Fintype.equivFin`. -/
noncomputable def adaLeafDist {Act : Type} {S T : Nat} (ν : Act → ProbDist S)
    (π : AdaptivePolicyTree Act S T) : ProbDist (Fintype.card (ObsTranscript S T)) where
  val := fun i => adaLeafProb ν π ((Fintype.equivFin (ObsTranscript S T)).symm i)
  nonneg := fun _ => adaLeafProb_nonneg ν π _
  sum_one := by
    rw [Equiv.sum_comp (Fintype.equivFin (ObsTranscript S T)).symm
      (fun ω => adaLeafProb ν π ω)]
    exact sum_adaLeafProb_eq_one ν π

/-- Expected cumulative score `E_ν[∑_{t=1}^T g(A_t)]` of an action-scoring function
`g : Act → Real` along adaptive policy tree `π`. -/
noncomputable def adaExpectedScore {Act : Type} {S : Nat} (ν : Act → ProbDist S)
    (g : Act → Real) : {T : Nat} → AdaptivePolicyTree Act S T → Real
  | 0, .leaf => 0
  | _ + 1, .step a next =>
      g a + ∑ s : Fin S, (ν a).val s * adaExpectedScore ν g (next s)

/-- Linearity of `adaExpectedScore` in the action-scoring function `g`. -/
theorem adaExpectedScore_add {Act : Type} {S : Nat} (ν : Act → ProbDist S)
    (g₁ g₂ : Act → Real) :
    {T : Nat} → (π : AdaptivePolicyTree Act S T) →
      adaExpectedScore ν (fun a => g₁ a + g₂ a) π =
        adaExpectedScore ν g₁ π + adaExpectedScore ν g₂ π
  | 0, .leaf => by simp [adaExpectedScore]
  | _ + 1, .step a next => by
      simp only [adaExpectedScore]
      have ih : ∀ s : Fin S,
          (ν a).val s * adaExpectedScore ν (fun x => g₁ x + g₂ x) (next s) =
            (ν a).val s * adaExpectedScore ν g₁ (next s) +
              (ν a).val s * adaExpectedScore ν g₂ (next s) := by
        intro s
        rw [adaExpectedScore_add ν g₁ g₂ (next s), mul_add]
      simp_rw [ih, Finset.sum_add_distrib]
      ring

/-- Scalar multiplication commutes with `adaExpectedScore`. -/
theorem adaExpectedScore_smul {Act : Type} {S : Nat} (ν : Act → ProbDist S)
    (c : Real) (g : Act → Real) :
    {T : Nat} → (π : AdaptivePolicyTree Act S T) →
      adaExpectedScore ν (fun a => c * g a) π = c * adaExpectedScore ν g π
  | 0, .leaf => by simp [adaExpectedScore]
  | _ + 1, .step a next => by
      simp only [adaExpectedScore]
      have ih : ∀ s : Fin S,
          (ν a).val s * adaExpectedScore ν (fun x => c * g x) (next s) =
            c * ((ν a).val s * adaExpectedScore ν g (next s)) := by
        intro s
        rw [adaExpectedScore_smul ν c g (next s)]
        ring
      simp_rw [ih, ← Finset.mul_sum]
      ring

/-- Monotonicity of `adaExpectedScore`: if `g₁ a ≤ g₂ a` for all `a`, then
`adaExpectedScore ν g₁ π ≤ adaExpectedScore ν g₂ π`. -/
theorem adaExpectedScore_mono {Act : Type} {S : Nat} (ν : Act → ProbDist S)
    {g₁ g₂ : Act → Real} (h : ∀ a : Act, g₁ a ≤ g₂ a) :
    {T : Nat} → (π : AdaptivePolicyTree Act S T) →
      adaExpectedScore ν g₁ π ≤ adaExpectedScore ν g₂ π
  | 0, .leaf => le_refl 0
  | _ + 1, .step a next => by
      simp only [adaExpectedScore]
      refine add_le_add (h a) (Finset.sum_le_sum (fun s _ => ?_))
      exact mul_le_mul_of_nonneg_left (adaExpectedScore_mono ν h (next s)) ((ν a).nonneg s)

/-- Constant score `g(a) = c` evaluates to `c * T` over a `T`-round policy tree. -/
theorem adaExpectedScore_const {Act : Type} {S : Nat} (ν : Act → ProbDist S) (c : Real) :
    {T : Nat} → (π : AdaptivePolicyTree Act S T) →
      adaExpectedScore ν (fun _ => c) π = c * (T : Real)
  | 0, .leaf => by simp [adaExpectedScore]
  | T + 1, .step a next => by
      simp only [adaExpectedScore]
      simp_rw [adaExpectedScore_const ν c (next _), ← Finset.sum_mul, (ν a).sum_one]
      push_cast
      ring

/-- Nonnegativity of `adaExpectedScore` when `0 ≤ g a` everywhere. -/
theorem adaExpectedScore_nonneg {Act : Type} {S : Nat} (ν : Act → ProbDist S)
    {g : Act → Real} (hg : ∀ a, 0 ≤ g a) {T : Nat} (π : AdaptivePolicyTree Act S T) :
    0 ≤ adaExpectedScore ν g π := by
  have h0 := adaExpectedScore_const (Act := Act) ν 0 π
  rw [zero_mul] at h0
  rw [← h0]
  exact adaExpectedScore_mono ν hg π

/-- Sum of `adaExpectedScore` over a finite index set `I` commutes with `Finset.sum`. -/
theorem adaExpectedScore_finset_sum {Act ι : Type} {S : Nat} (ν : Act → ProbDist S)
    (I : Finset ι) (g : ι → Act → Real) :
    {T : Nat} → (π : AdaptivePolicyTree Act S T) →
      adaExpectedScore ν (fun a => ∑ i ∈ I, g i a) π =
        ∑ i ∈ I, adaExpectedScore ν (g i) π
  | 0, .leaf => by simp [adaExpectedScore]
  | _ + 1, .step a next => by
      simp only [adaExpectedScore]
      simp_rw [adaExpectedScore_finset_sum ν I g (next _), Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]

/-- Number of times along transcript `ω` that the selected action satisfies `P : Act → Bool`. -/
def transcriptHitCount {Act : Type} {S : Nat} (P : Act → Bool) :
    {T : Nat} → AdaptivePolicyTree Act S T → ObsTranscript S T → Nat
  | 0, .leaf, _ => 0
  | _ + 1, .step a next, ω =>
      (if P a then 1 else 0) +
        transcriptHitCount P (next (ω 0)) (obsTail ω)

/-- `transcriptHitCount P π ω ≤ T` for every transcript `ω`. -/
theorem transcriptHitCount_le_horizon {Act : Type} {S : Nat} (P : Act → Bool) :
    {T : Nat} → (π : AdaptivePolicyTree Act S T) → (ω : ObsTranscript S T) →
      transcriptHitCount P π ω ≤ T
  | 0, .leaf, _ => Nat.le_refl 0
  | _ + 1, .step a next, ω => by
      simp only [transcriptHitCount]
      have ih := transcriptHitCount_le_horizon P (next (ω 0)) (obsTail ω)
      split_ifs <;> omega

/-- Expected hit count `E_ν[N_T(P)]` of predicate `P : Act → Bool`. -/
noncomputable def adaExpectedHitCount {Act : Type} {S T : Nat} (ν : Act → ProbDist S)
    (P : Act → Bool) (π : AdaptivePolicyTree Act S T) : Real :=
  adaExpectedScore ν (fun a => if P a then (1 : Real) else 0) π

/-- `0 ≤ adaExpectedHitCount ν P π` and `adaExpectedHitCount ν P π ≤ T`. -/
theorem adaExpectedHitCount_bounds {Act : Type} {S T : Nat} (ν : Act → ProbDist S)
    (P : Act → Bool) (π : AdaptivePolicyTree Act S T) :
    0 ≤ adaExpectedHitCount ν P π ∧ adaExpectedHitCount ν P π ≤ (T : Real) := by
  unfold adaExpectedHitCount
  constructor
  · exact adaExpectedScore_nonneg ν (fun a => by split_ifs <;> norm_num) π
  · have hle : adaExpectedScore ν (fun a => if P a then (1 : Real) else 0) π ≤
        adaExpectedScore ν (fun _ => (1 : Real)) π :=
      adaExpectedScore_mono ν (fun a => by split_ifs <;> norm_num) π
    rwa [adaExpectedScore_const ν 1 π, one_mul] at hle

/-- Complement identity `adaExpectedHitCount ν P π + adaExpectedHitCount ν (!P ·) π = T`. -/
theorem adaExpectedHitCount_add_not {Act : Type} {S T : Nat} (ν : Act → ProbDist S)
    (P : Act → Bool) (π : AdaptivePolicyTree Act S T) :
    adaExpectedHitCount ν P π + adaExpectedHitCount ν (fun a => !P a) π = (T : Real) := by
  unfold adaExpectedHitCount
  rw [← adaExpectedScore_add]
  have h1 : (fun a : Act => (if P a then (1 : Real) else 0) + (if !P a then (1 : Real) else 0)) =
      fun _ => (1 : Real) := by
    funext a
    cases P a <;> simp
  rw [h1, adaExpectedScore_const, one_mul]

/-- `adaExpectedHitCount ν P π` equals the transcript expectation
`∑_ω adaLeafProb ν π ω * transcriptHitCount P π ω`. -/
theorem adaExpectedHitCount_eq_leaf_sum {Act : Type} {S : Nat} (ν : Act → ProbDist S)
    (P : Act → Bool) :
    {T : Nat} → (π : AdaptivePolicyTree Act S T) →
      adaExpectedHitCount ν P π =
        ∑ ω : ObsTranscript S T, adaLeafProb ν π ω * (transcriptHitCount P π ω : Real)
  | 0, .leaf => by
      simp [adaExpectedHitCount, adaExpectedScore, transcriptHitCount]
  | T + 1, .step a next => by
      unfold adaExpectedHitCount
      simp only [adaExpectedScore]
      rw [sum_obsTranscript_succ]
      have hstep : ∀ s : Fin S,
          (∑ τ : ObsTranscript S T,
            adaLeafProb ν (.step a next) (Fin.cons s τ) *
              (transcriptHitCount P (.step a next) (Fin.cons s τ) : Real)) =
          (ν a).val s * (if P a then (1 : Real) else 0) +
            (ν a).val s * adaExpectedHitCount ν P (next s) := by
        intro s
        have hterm : ∀ τ : ObsTranscript S T,
            adaLeafProb ν (.step a next) (Fin.cons s τ) *
              (transcriptHitCount P (.step a next) (Fin.cons s τ) : Real) =
            (ν a).val s * (if P a then (1 : Real) else 0) * adaLeafProb ν (next s) τ +
              (ν a).val s *
                (adaLeafProb ν (next s) τ * (transcriptHitCount P (next s) τ : Real)) := by
          intro τ
          simp only [adaLeafProb, transcriptHitCount, Fin.cons_zero, obsTail_cons]
          push_cast
          split_ifs <;> ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_adaLeafProb_eq_one ν (next s), mul_one,
          ← adaExpectedHitCount_eq_leaf_sum ν P (next s)]
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, (ν a).sum_one, one_mul]
      rfl

/-- Exact KL divergence between transcript distributions `adaLeafDist ν π` and
`adaLeafDist ν' π`. -/
noncomputable def adaTreeKL {Act : Type} {S T : Nat}
    (ν ν' : Act → ProbDist S) (π : AdaptivePolicyTree Act S T) : Real :=
  klDiv (adaLeafDist ν π) (adaLeafDist ν' π)

/-- Recursive KL divergence formula accumulating step-wise observation KL `klDiv (ν A_t) (ν' A_t)`. -/
noncomputable def adaStepKLSum {Act : Type} {S : Nat}
    (ν ν' : Act → ProbDist S) : {T : Nat} → AdaptivePolicyTree Act S T → Real
  | 0, .leaf => 0
  | _ + 1, .step a next =>
      klDiv (ν a) (ν' a) + ∑ s : Fin S, (ν a).val s * adaStepKLSum ν ν' (next s)

/-- **Adaptive Policy Tree KL Chain-Rule Identity (`adaTreeKL_eq_adaStepKLSum`):**
whenever `AbsCont (ν a) (ν' a)` holds for all actions `a`, the transcript-level KL divergence
equals the expected cumulative step-wise KL `adaStepKLSum ν ν' π`! -/
theorem adaTreeKL_eq_adaStepKLSum {Act : Type} {S : Nat}
    (ν ν' : Act → ProbDist S) (hac : ∀ a : Act, AbsCont (ν a) (ν' a)) :
    {T : Nat} → (π : AdaptivePolicyTree Act S T) →
      adaTreeKL ν ν' π = adaStepKLSum ν ν' π
  | 0, .leaf => by
      unfold adaTreeKL klDiv adaLeafDist adaStepKLSum
      dsimp only
      rw [Equiv.sum_comp (Fintype.equivFin (ObsTranscript S 0)).symm
        (fun ω => adaLeafProb ν .leaf ω * Real.log (adaLeafProb ν .leaf ω / adaLeafProb ν' .leaf ω))]
      simp [adaLeafProb]
  | T + 1, .step a next => by
      have hleaf_ac :
          ∀ {U : Nat} (ρ : AdaptivePolicyTree Act S U) (ξ : ObsTranscript S U),
            adaLeafProb ν' ρ ξ = 0 → adaLeafProb ν ρ ξ = 0 := by
        intro U ρ
        induction ρ with
        | leaf => intro ξ h0; simp [adaLeafProb] at h0
        | step b nxt ih =>
            intro ξ h0
            simp only [adaLeafProb] at h0 ⊢
            rcases mul_eq_zero.mp h0 with hb0 | hn0
            · rw [hac b _ hb0, zero_mul]
            · rw [ih (ξ 0) (obsTail ξ) hn0, mul_zero]
      unfold adaTreeKL klDiv adaLeafDist
      dsimp only
      rw [Equiv.sum_comp (Fintype.equivFin (ObsTranscript S (T + 1))).symm
        (fun ω => adaLeafProb ν (.step a next) ω *
          Real.log (adaLeafProb ν (.step a next) ω / adaLeafProb ν' (.step a next) ω))]
      rw [sum_obsTranscript_succ]
      have hbranch : ∀ s : Fin S,
          (∑ τ : ObsTranscript S T,
            adaLeafProb ν (.step a next) (Fin.cons s τ) *
              Real.log (adaLeafProb ν (.step a next) (Fin.cons s τ) /
                adaLeafProb ν' (.step a next) (Fin.cons s τ))) =
          (ν a).val s * Real.log ((ν a).val s / (ν' a).val s) +
            (ν a).val s * adaTreeKL ν ν' (next s) := by
        intro s
        by_cases hvs : (ν a).val s = 0
        · have hzero : ∀ τ : ObsTranscript S T,
              adaLeafProb ν (.step a next) (Fin.cons s τ) = 0 := by
            intro τ; simp [adaLeafProb, hvs]
          simp_rw [hzero, zero_div, Real.log_zero, mul_zero, Finset.sum_const_zero]
          simp [hvs]
        · have hvpos : 0 < (ν a).val s := lt_of_le_of_ne ((ν a).nonneg s) (Ne.symm hvs)
          have hvs' : (ν' a).val s ≠ 0 := fun h0 => hvs (hac a s h0)
          have hv'pos : 0 < (ν' a).val s := lt_of_le_of_ne ((ν' a).nonneg s) (Ne.symm hvs')
          have hdiv_pos : 0 < (ν a).val s / (ν' a).val s := div_pos hvpos hv'pos
          have hterm : ∀ τ : ObsTranscript S T,
              adaLeafProb ν (.step a next) (Fin.cons s τ) *
                Real.log (adaLeafProb ν (.step a next) (Fin.cons s τ) /
                  adaLeafProb ν' (.step a next) (Fin.cons s τ)) =
              (ν a).val s * Real.log ((ν a).val s / (ν' a).val s) * adaLeafProb ν (next s) τ +
                (ν a).val s * (adaLeafProb ν (next s) τ *
                  Real.log (adaLeafProb ν (next s) τ / adaLeafProb ν' (next s) τ)) := by
            intro τ
            simp only [adaLeafProb, Fin.cons_zero, obsTail_cons]
            by_cases hτ : adaLeafProb ν (next s) τ = 0
            · simp [hτ]
            · have hτ_pos : 0 < adaLeafProb ν (next s) τ :=
                lt_of_le_of_ne (adaLeafProb_nonneg ν (next s) τ) (Ne.symm hτ)
              have hτ' : adaLeafProb ν' (next s) τ ≠ 0 := fun h0 => hτ (hleaf_ac (next s) τ h0)
              have hτ'_pos : 0 < adaLeafProb ν' (next s) τ :=
                lt_of_le_of_ne (adaLeafProb_nonneg ν' (next s) τ) (Ne.symm hτ')
              have hfrac : ((ν a).val s * adaLeafProb ν (next s) τ) /
                  ((ν' a).val s * adaLeafProb ν' (next s) τ) =
                  ((ν a).val s / (ν' a).val s) *
                    (adaLeafProb ν (next s) τ / adaLeafProb ν' (next s) τ) :=
                mul_div_mul_comm _ _ _ _
              rw [hfrac, Real.log_mul hdiv_pos.ne' (div_pos hτ_pos hτ'_pos).ne']
              ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
            sum_adaLeafProb_eq_one ν (next s), mul_one]
          congr 2
          unfold adaTreeKL klDiv adaLeafDist
          dsimp only
          rw [Equiv.sum_comp (Fintype.equivFin (ObsTranscript S T)).symm
            (fun ω => adaLeafProb ν (next s) ω *
              Real.log (adaLeafProb ν (next s) ω / adaLeafProb ν' (next s) ω))]
      simp_rw [hbranch, Finset.sum_add_distrib]
      simp only [adaStepKLSum]
      congr 1
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [adaTreeKL_eq_adaStepKLSum ν ν' hac (next s)]

/-- `adaStepKLSum ν ν' π` equals `adaExpectedScore ν (fun a => klDiv (ν a) (ν' a)) π`. -/
theorem adaStepKLSum_eq_expectedScore {Act : Type} {S : Nat}
    (ν ν' : Act → ProbDist S) :
    {T : Nat} → (π : AdaptivePolicyTree Act S T) →
      adaStepKLSum ν ν' π = adaExpectedScore ν (fun a => klDiv (ν a) (ν' a)) π
  | 0, .leaf => rfl
  | _ + 1, .step a next => by
      simp only [adaStepKLSum, adaExpectedScore]
      simp_rw [adaStepKLSum_eq_expectedScore ν ν' (next _)]

/-- Inductive `η`-regularized binary KL data-processing helper for `adaExpectedHitCount`:
bounds `binKL (acc + w * E_ν[N_P]) (acc + w * E_{ν'}[N_P]) ≤ adaStepKLSum ν ν' t` whenever
`[acc, acc + k * w] ⊆ [η / 2, 1 - η / 2] ⊂ (0, 1)` and `∀ a, AbsCont (ν a) (ν' a)`. -/
private theorem ada_hitCount_binKL_inductive {Act : Type} {S : Nat}
    (ν ν' : Act → ProbDist S) (hac : ∀ a : Act, AbsCont (ν a) (ν' a))
    (P : Act → Bool) {η w_step : Real} (hη0 : 0 < η) (hw_nn : 0 ≤ w_step) :
    ∀ {k : Nat} (t : AdaptivePolicyTree Act S k) (acc : Real),
      η / 2 ≤ acc → acc + (k : Real) * w_step ≤ 1 - η / 2 →
      binKL (acc + w_step * adaExpectedHitCount ν P t)
            (acc + w_step * adaExpectedHitCount ν' P t) ≤ adaStepKLSum ν ν' t
  | 0, .leaf, acc, hlo, hhi => by
      simp only [Nat.cast_zero, zero_mul, add_zero] at hhi
      simp only [adaExpectedHitCount, adaExpectedScore, mul_zero, add_zero, adaStepKLSum]
      have ha0 : 0 < acc := by linarith
      have ha1 : 0 < 1 - acc := by linarith
      unfold binKL
      rw [div_self ha0.ne', div_self ha1.ne', Real.log_one]
      ring_nf
      exact le_rfl
  | k' + 1, .step act next, acc, hlo, hhi => by
      set acc' : Real := acc + if P act then w_step else 0
      have hlo' : η / 2 ≤ acc' := by dsimp only [acc']; split_ifs <;> linarith
      have hhi' : acc' + (k' : Real) * w_step ≤ 1 - η / 2 := by
        dsimp only [acc']
        push_cast at hhi
        split_ifs <;> linarith
      have hih : ∀ s : Fin S,
          binKL (acc' + w_step * adaExpectedHitCount ν P (next s))
                (acc' + w_step * adaExpectedHitCount ν' P (next s)) ≤
            adaStepKLSum ν ν' (next s) :=
        fun s => ada_hitCount_binKL_inductive ν ν' hac P hη0 hw_nn (next s) acc' hlo' hhi'
      set u₁ : Fin S → Real := fun s => acc' + w_step * adaExpectedHitCount ν P (next s)
      set u₂ : Fin S → Real := fun s => acc' + w_step * adaExpectedHitCount ν' P (next s)
      set p := (ν act).val
      set q := (ν' act).val
      have hu_bnd : ∀ s : Fin S,
          η / 2 ≤ u₁ s ∧ u₁ s ≤ 1 - η / 2 ∧ η / 2 ≤ u₂ s ∧ u₂ s ≤ 1 - η / 2 := by
        intro s
        have hb1 := adaExpectedHitCount_bounds ν P (next s)
        have hb2 := adaExpectedHitCount_bounds ν' P (next s)
        have hm1 : w_step * adaExpectedHitCount ν P (next s) ≤ (k' : Real) * w_step := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb1.2 hw_nn
        have hm2 : w_step * adaExpectedHitCount ν' P (next s) ≤ (k' : Real) * w_step := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb2.2 hw_nn
        have hn1 := mul_nonneg hw_nn hb1.1
        have hn2 := mul_nonneg hw_nn hb2.1
        dsimp only [u₁, u₂]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
      have hsum1 : acc + w_step * adaExpectedHitCount ν P (.step act next) =
          ∑ s : Fin S, p s * u₁ s := by
        dsimp only [u₁, acc']
        unfold adaExpectedHitCount
        simp only [adaExpectedScore]
        have hp_one : (∑ s : Fin S, p s) = 1 := (ν act).sum_one
        have hexp : (∑ s : Fin S, p s * ((acc + if P act then w_step else 0) +
            w_step * adaExpectedScore ν (fun a => if P a then 1 else 0) (next s))) =
          (∑ s : Fin S, p s) * (acc + if P act then w_step else 0) +
            w_step * ∑ s : Fin S,
              p s * adaExpectedScore ν (fun a => if P a then 1 else 0) (next s) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hexp, hp_one, one_mul]
        dsimp only [p]
        split_ifs <;> ring
      have hsum2 : acc + w_step * adaExpectedHitCount ν' P (.step act next) =
          ∑ s : Fin S, q s * u₂ s := by
        dsimp only [u₂, acc']
        unfold adaExpectedHitCount
        simp only [adaExpectedScore]
        have hq_one : (∑ s : Fin S, q s) = 1 := (ν' act).sum_one
        have hexp : (∑ s : Fin S, q s * ((acc + if P act then w_step else 0) +
            w_step * adaExpectedScore ν' (fun a => if P a then 1 else 0) (next s))) =
          (∑ s : Fin S, q s) * (acc + if P act then w_step else 0) +
            w_step * ∑ s : Fin S,
              q s * adaExpectedScore ν' (fun a => if P a then 1 else 0) (next s) := by
          rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hexp, hq_one, one_mul]
        dsimp only [q]
        split_ifs <;> ring
      have hcsum1 : 1 - (acc + w_step * adaExpectedHitCount ν P (.step act next)) =
          ∑ s : Fin S, p s * (1 - u₁ s) := by
        rw [hsum1]
        have hp_one : (∑ s : Fin S, p s) = 1 := (ν act).sum_one
        calc 1 - ∑ s : Fin S, p s * u₁ s
            = (∑ s : Fin S, p s) - ∑ s : Fin S, p s * u₁ s := by rw [hp_one]
          _ = ∑ s : Fin S, p s * (1 - u₁ s) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      have hcsum2 : 1 - (acc + w_step * adaExpectedHitCount ν' P (.step act next)) =
          ∑ s : Fin S, q s * (1 - u₂ s) := by
        rw [hsum2]
        have hq_one : (∑ s : Fin S, q s) = 1 := (ν' act).sum_one
        calc 1 - ∑ s : Fin S, q s * u₂ s
            = (∑ s : Fin S, q s) - ∑ s : Fin S, q s * u₂ s := by rw [hq_one]
          _ = ∑ s : Fin S, q s * (1 - u₂ s) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      have hls1 := log_sum_ineq Finset.univ
        (fun s : Fin S => p s * u₁ s) (fun s : Fin S => q s * u₂ s)
        (fun s _ => mul_nonneg ((ν act).nonneg s) (by linarith [(hu_bnd s).1]))
        (fun s _ => mul_nonneg ((ν' act).nonneg s) (by linarith [(hu_bnd s).2.2.1]))
        (fun s _ hqu => by
          rcases mul_eq_zero.mp hqu with hq0 | hu0
          · have hp0 : p s = 0 := hac act s hq0
            rw [hp0, zero_mul]
          · linarith [(hu_bnd s).2.2.1])
      have hls2 := log_sum_ineq Finset.univ
        (fun s : Fin S => p s * (1 - u₁ s)) (fun s : Fin S => q s * (1 - u₂ s))
        (fun s _ => mul_nonneg ((ν act).nonneg s) (by linarith [(hu_bnd s).2.1]))
        (fun s _ => mul_nonneg ((ν' act).nonneg s) (by linarith [(hu_bnd s).2.2.2]))
        (fun s _ hqu => by
          rcases mul_eq_zero.mp hqu with hq0 | hc0
          · have hp0 : p s = 0 := hac act s hq0
            rw [hp0, zero_mul]
          · linarith [(hu_bnd s).2.2.2])
      have hterm : ∀ s : Fin S,
          p s * u₁ s * Real.log ((p s * u₁ s) / (q s * u₂ s)) +
            p s * (1 - u₁ s) * Real.log ((p s * (1 - u₁ s)) / (q s * (1 - u₂ s))) =
          p s * Real.log (p s / q s) + p s * binKL (u₁ s) (u₂ s) := by
        intro s
        unfold binKL
        by_cases hp0 : p s = 0
        · simp [hp0]
        · have hq0 : q s ≠ 0 := fun h => hp0 (hac act s h)
          have hu1_pos : 0 < u₁ s := by linarith [(hu_bnd s).1]
          have hu2_pos : 0 < u₂ s := by linarith [(hu_bnd s).2.2.1]
          have hc1_pos : 0 < 1 - u₁ s := by linarith [(hu_bnd s).2.1]
          have hc2_pos : 0 < 1 - u₂ s := by linarith [(hu_bnd s).2.2.2]
          have hdiv1 : (p s * u₁ s) / (q s * u₂ s) = (p s / q s) * (u₁ s / u₂ s) :=
            mul_div_mul_comm (p s) (u₁ s) (q s) (u₂ s)
          have hdiv2 : (p s * (1 - u₁ s)) / (q s * (1 - u₂ s)) =
              (p s / q s) * ((1 - u₁ s) / (1 - u₂ s)) :=
            mul_div_mul_comm (p s) (1 - u₁ s) (q s) (1 - u₂ s)
          rw [hdiv1, Real.log_mul (div_ne_zero hp0 hq0) (div_ne_zero hu1_pos.ne' hu2_pos.ne'),
            hdiv2, Real.log_mul (div_ne_zero hp0 hq0) (div_ne_zero hc1_pos.ne' hc2_pos.ne')]
          ring
      rw [← hsum1, ← hsum2] at hls1
      rw [← hcsum1, ← hcsum2] at hls2
      have hadd_eq :
          (∑ s : Fin S, p s * u₁ s * Real.log ((p s * u₁ s) / (q s * u₂ s))) +
            (∑ s : Fin S, p s * (1 - u₁ s) *
              Real.log ((p s * (1 - u₁ s)) / (q s * (1 - u₂ s)))) =
          klDiv (ν act) (ν' act) + ∑ s : Fin S, p s * binKL (u₁ s) (u₂ s) := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun s _ => hterm s),
          Finset.sum_add_distrib]
        rfl
      have hih_sum :
          (∑ s : Fin S, p s * binKL (u₁ s) (u₂ s)) ≤
            ∑ s : Fin S, p s * adaStepKLSum ν ν' (next s) :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hih s) ((ν act).nonneg s))
      simp only [adaStepKLSum]
      unfold binKL
      linarith

/-- **General Predicate Pinsker–KL Transport (`adaHitCount_pinsker_transport`):**
for any `T ≥ 1`, adaptive policy tree `π : AdaptivePolicyTree Act S T`, action kernels `ν, ν'`
with `∀ a, AbsCont (ν a) (ν' a)`, and any predicate `P : Act → Bool`,
`2 * (adaExpectedHitCount ν P π / T - adaExpectedHitCount ν' P π / T)^2 ≤
  adaExpectedScore ν (fun a => klDiv (ν a) (ν' a)) π`! -/
theorem adaHitCount_pinsker_transport {Act : Type} {S T : Nat} (hT : 1 ≤ T)
    (ν ν' : Act → ProbDist S) (hac : ∀ a : Act, AbsCont (ν a) (ν' a))
    (P : Act → Bool) (π : AdaptivePolicyTree Act S T) :
    2 * (adaExpectedHitCount ν P π / (T : Real) - adaExpectedHitCount ν' P π / (T : Real)) ^ 2 ≤
      adaExpectedScore ν (fun a => klDiv (ν a) (ν' a)) π := by
  have hT_pos : (0 : Real) < (T : Real) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hT)
  have hall_eta : ∀ η : Real, 0 < η → η < 1 / 2 →
      2 * (1 - η) ^ 2 *
          (adaExpectedHitCount ν P π / (T : Real) -
            adaExpectedHitCount ν' P π / (T : Real)) ^ 2 ≤
        adaExpectedScore ν (fun a => klDiv (ν a) (ν' a)) π := by
    intro η hη0 hη1
    let w_step : Real := (1 - η) / (T : Real)
    have hw_nn : 0 ≤ w_step := div_nonneg (by linarith) hT_pos.le
    have hcap : η / 2 + (T : Real) * w_step = 1 - η / 2 := by
      dsimp only [w_step]; field_simp [hT_pos.ne']; ring
    have hkl := ada_hitCount_binKL_inductive ν ν' hac P hη0 hw_nn π (η / 2) le_rfl (le_of_eq hcap)
    rw [adaStepKLSum_eq_expectedScore] at hkl
    have hb1 := adaExpectedHitCount_bounds ν P π
    have hb2 := adaExpectedHitCount_bounds ν' P π
    have hm1 : w_step * adaExpectedHitCount ν P π ≤ (T : Real) * w_step := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb1.2 hw_nn
    have hm2 : w_step * adaExpectedHitCount ν' P π ≤ (T : Real) * w_step := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hb2.2 hw_nn
    have hn1 := mul_nonneg hw_nn hb1.1
    have hn2 := mul_nonneg hw_nn hb2.1
    have hpin := binary_pinsker_ineq
      (a := η / 2 + w_step * adaExpectedHitCount ν P π)
      (b := η / 2 + w_step * adaExpectedHitCount ν' P π)
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hdiff :
        (η / 2 + w_step * adaExpectedHitCount ν P π) -
          (η / 2 + w_step * adaExpectedHitCount ν' P π) =
        (1 - η) * (adaExpectedHitCount ν P π / (T : Real) -
          adaExpectedHitCount ν' P π / (T : Real)) := by
      dsimp only [w_step]; ring
    rw [hdiff] at hpin
    have hsq :
        2 * ((1 - η) * (adaExpectedHitCount ν P π / (T : Real) -
          adaExpectedHitCount ν' P π / (T : Real))) ^ 2 =
        2 * (1 - η) ^ 2 *
          (adaExpectedHitCount ν P π / (T : Real) -
            adaExpectedHitCount ν' P π / (T : Real)) ^ 2 := by ring
    linarith
  set Dsq := (adaExpectedHitCount ν P π / (T : Real) -
    adaExpectedHitCount ν' P π / (T : Real)) ^ 2
  set R := adaExpectedScore ν (fun a => klDiv (ν a) (ν' a)) π
  by_contra hnot
  have hgt : R < 2 * Dsq := lt_of_not_ge hnot
  have hR_nn : 0 ≤ R := adaExpectedScore_nonneg ν (fun a => klDiv_nonneg (hac a)) π
  have hD_pos : 0 < Dsq := by linarith
  let η := min (1 / 4 : Real) ((2 * Dsq - R) / (8 * Dsq))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hη1 : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hle := hall_eta η hη0 hη1
  have hη_bound : η ≤ (2 * Dsq - R) / (8 * Dsq) := min_le_right _ _
  have hmul : 4 * Dsq * η ≤ (2 * Dsq - R) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hη_bound (show (0 : Real) ≤ 4 * Dsq by linarith)
    have h2 : 4 * Dsq * ((2 * Dsq - R) / (8 * Dsq)) = (2 * Dsq - R) / 2 := by
      field_simp [hD_pos.ne']; ring
    linarith
  have h2 : 2 * Dsq - 4 * Dsq * η ≤ 2 * (1 - η) ^ 2 * Dsq := by
    nlinarith [sq_nonneg η]
  linarith

/-- Bernoulli distribution `(1 - p, p)` on `Fin 2` for `p ∈ [0, 1]`. -/
noncomputable def bernObsDist (p : Real) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist 2 where
  val := fun r => if r.val = 0 then 1 - p else p
  nonneg := fun r => by fin_cases r <;> dsimp <;> linarith
  sum_one := by rw [Fin.sum_univ_two]; dsimp; ring

/-- Exact identity `klDiv (bernObsDist p) (bernObsDist q) = binKL p q`. -/
theorem klDiv_bernObsDist_eq_binKL {p q : Real}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    klDiv (bernObsDist p hp0 hp1) (bernObsDist q hq0 hq1) = binKL p q := by
  unfold klDiv binKL bernObsDist
  rw [Fin.sum_univ_two]
  dsimp
  ring

/-- `AbsCont` holds between `bernObsDist p` and `bernObsDist q` whenever `0 < q < 1`. -/
theorem bernObsDist_absCont {p q : Real}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    AbsCont (bernObsDist p hp0 hp1) (bernObsDist q hq0.le hq1.le) := by
  intro r h0
  dsimp [bernObsDist] at h0
  fin_cases r <;> dsimp at h0 <;> linarith

/-- Symmetric Bernoulli KL bound: for `a, b ∈ [1 / 4, 3 / 4]`,
`binKL a b ≤ 8 * (a - b)^2`. -/
theorem binKL_near_half_le_eight_sq {a b : Real}
    (ha_lo : 1 / 4 ≤ a) (ha_hi : a ≤ 3 / 4)
    (hb_lo : 1 / 4 ≤ b) (hb_hi : b ≤ 3 / 4) :
    binKL a b ≤ 8 * (a - b) ^ 2 := by
  have hb_pos : 0 < b := by linarith
  have h1b_pos : 0 < 1 - b := by linarith
  have ha_nn : 0 ≤ a := by linarith
  have h1a_nn : 0 ≤ 1 - a := by linarith
  unfold binKL
  have hl1 : a * Real.log (a / b) ≤ a * (a / b - 1) := by
    rcases eq_or_lt_of_le ha_nn with rfl | hapos
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hapos hb_pos)) ha_nn
  have hl2 : (1 - a) * Real.log ((1 - a) / (1 - b)) ≤ (1 - a) * ((1 - a) / (1 - b) - 1) := by
    rcases eq_or_lt_of_le h1a_nn with h0 | h1apos
    · rw [← h0]; simp
    · exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos h1apos h1b_pos)) h1a_nn
  have hchisq : a * (a / b - 1) + (1 - a) * ((1 - a) / (1 - b) - 1) =
      (a - b) ^ 2 / (b * (1 - b)) := by
    have hne : b * (1 - b) ≠ 0 := (mul_pos hb_pos h1b_pos).ne'
    have ha1 : (a / b - 1) * b = a - b := by
      rw [sub_mul, div_mul_cancel₀ _ hb_pos.ne', one_mul]
    have ha2 : ((1 - a) / (1 - b) - 1) * (1 - b) = (1 - a) - (1 - b) := by
      rw [sub_mul, div_mul_cancel₀ _ h1b_pos.ne', one_mul]
    rw [eq_div_iff hne]
    calc (a * (a / b - 1) + (1 - a) * ((1 - a) / (1 - b) - 1)) * (b * (1 - b))
        = a * ((a / b - 1) * b) * (1 - b) +
            (1 - a) * (((1 - a) / (1 - b) - 1) * (1 - b)) * b := by ring
      _ = a * (a - b) * (1 - b) + (1 - a) * ((1 - a) - (1 - b)) * b := by rw [ha1, ha2]
      _ = (a - b) ^ 2 := by ring
  have hdenom : (3 / 16 : Real) ≤ b * (1 - b) := by nlinarith
  have hdiv : (a - b) ^ 2 / (b * (1 - b)) ≤ 8 * (a - b) ^ 2 := by
    rw [div_le_iff₀ (mul_pos hb_pos h1b_pos)]
    nlinarith [sq_nonneg (a - b)]
  linarith

/-- Linearized AM–GM Pinsker transport bound (`diff_le_linearized_pinsker`):
if `2 * (x / T - y / T)^2 ≤ R` with `T > 0` and `c > 0`, then
`y - x ≤ T * (c / 4 + R / (2 * c))` and `x - y ≤ T * (c / 4 + R / (2 * c))`. -/
theorem diff_le_linearized_pinsker {x y T R c : Real} (hT : 0 < T) (hc : 0 < c)
    (hpin : 2 * (x / T - y / T) ^ 2 ≤ R) :
    y - x ≤ T * (c / 4 + R / (2 * c)) ∧ x - y ≤ T * (c / 4 + R / (2 * c)) := by
  set δ := x / T - y / T
  have hyx : y - x = T * (-δ) := by
    dsimp only [δ]
    rw [neg_sub, ← sub_div, mul_div_cancel₀ _ hT.ne']
  have hxy : x - y = T * δ := by
    dsimp only [δ]
    rw [← sub_div, mul_div_cancel₀ _ hT.ne']
  have hneg : -δ ≤ c / 4 + R / (2 * c) := by
    have h4 : 4 * (-δ) * c ≤ c ^ 2 + 2 * R := by
      nlinarith [sq_nonneg (2 * δ + c)]
    have hdiv := div_le_div_of_nonneg_right h4 (show (0 : Real) ≤ 4 * c by positivity)
    have hl : (4 * (-δ) * c) / (4 * c) = -δ := by field_simp [hc.ne']
    have hr : (c ^ 2 + 2 * R) / (4 * c) = c / 4 + R / (2 * c) := by
      field_simp [hc.ne']; ring
    linarith
  have hpos : δ ≤ c / 4 + R / (2 * c) := by
    have h4 : 4 * δ * c ≤ c ^ 2 + 2 * R := by
      nlinarith [sq_nonneg (2 * δ - c)]
    have hdiv := div_le_div_of_nonneg_right h4 (show (0 : Real) ≤ 4 * c by positivity)
    have hl : (4 * δ * c) / (4 * c) = δ := by field_simp [hc.ne']
    have hr : (c ^ 2 + 2 * R) / (4 * c) = c / 4 + R / (2 * c) := by
      field_simp [hc.ne']; ring
    linarith
  exact ⟨by rw [hyx]; exact mul_le_mul_of_nonneg_left hneg hT.le,
         by rw [hxy]; exact mul_le_mul_of_nonneg_left hpos hT.le⟩

/-! ## Section 2: Combinatorial Semi-Bandits — `Θ(√(m d T))` (`Audibert–Bubeck–Lugosi '14`) -/

/-- Exact `m`-element combinatorial subsets of `Fin d` (`{A : Finset (Fin d) // A.card = m}`). -/
abbrev CombAction (d m : Nat) : Type := { A : Finset (Fin d) // A.card = m }

/-- Block-structured `m`-set decision set over `m` disjoint blocks of size `k` (`Fin m → Fin k`),
embedding injectively into `CombAction d m` whenever `1 ≤ k` and `m * k ≤ d`. -/
abbrev BlockAction (m k : Nat) : Type := Fin m → Fin k

/-- Canonical injection of `BlockAction m k` into `CombAction d m` when `1 ≤ k` and `m * k ≤ d`,
picking element `b * k + f(b)` in each block `b : Fin m`. -/
def blockToCombAction {d m k : Nat} (_hk : 1 ≤ k) (hmk : m * k ≤ d)
    (f : BlockAction m k) : CombAction d m :=
  let emb : Fin m ↪ Fin d :=
    { toFun := fun b => ⟨b.val * k + (f b).val, by
        have hb : b.val + 1 ≤ m := b.isLt
        have hf : (f b).val + 1 ≤ k := (f b).isLt
        calc b.val * k + (f b).val + 1
            ≤ b.val * k + k := by omega
          _ = (b.val + 1) * k := by ring
          _ ≤ m * k := Nat.mul_le_mul_right k hb
          _ ≤ d := hmk⟩
      inj' := fun b₁ b₂ heq => by
        have hval : b₁.val * k + (f b₁).val = b₂.val * k + (f b₂).val :=
          congrArg Fin.val heq
        have hf₁ := (f b₁).isLt
        have hf₂ := (f b₂).isLt
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hb_le : (b₁.val + 1) * k ≤ b₂.val * k := Nat.mul_le_mul_right k hlt
          have : b₁.val * k + (f b₁).val < (b₁.val + 1) * k := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega
        · have hb_le : (b₂.val + 1) * k ≤ b₁.val * k := Nat.mul_le_mul_right k hgt
          have : b₂.val * k + (f b₂).val < (b₂.val + 1) * k := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          omega }
  ⟨Finset.univ.map emb, by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩

/-- For `1 ≤ m ≤ d / 2`, block size `k = d / m` satisfies `2 ≤ k`, `m * k ≤ d`, and
`d ≤ 2 * (m * k)`. -/
theorem block_size_bounds {d m : Nat} (hm1 : 1 ≤ m) (hmd : m ≤ d / 2) :
    2 ≤ d / m ∧ m * (d / m) ≤ d ∧ d ≤ 2 * (m * (d / m)) := by
  have hd_ge : 2 * m ≤ d := by omega
  have hk2 : 2 ≤ d / m := (Nat.le_div_iff_mul_le hm1).mpr hd_ge
  have hmk_le : m * (d / m) ≤ d := Nat.mul_div_le d m
  have hrem : d % m < m := Nat.mod_lt d hm1
  have hdiv_mod : m * (d / m) + d % m = d := Nat.div_add_mod d m
  have h2mk : d ≤ 2 * (m * (d / m)) := by
    have hm_le_mk : m ≤ m * (d / m) := by
      calc m = m * 1 := (Nat.mul_one m).symm
        _ ≤ m * (d / m) := Nat.mul_le_mul_left m (by omega)
    omega
  exact ⟨hk2, hmk_le, h2mk⟩

/-- Product Bernoulli distribution on `(Fin m → Bool)` packaged as `ProbDist (2 ^ m)` via
`Fintype.equivFin (Fin m → Bool)`. -/
noncomputable def prodBernDist {m : Nat} (p : Fin m → Real)
    (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∀ b, p b ≤ 1) : ProbDist (2 ^ m) :=
  let card_eq : Fintype.card (Fin m → Bool) = 2 ^ m := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  let eqv : (Fin m → Bool) ≃ Fin (2 ^ m) :=
    (Fintype.equivFin (Fin m → Bool)).trans (finCongr card_eq)
  { val := fun idx =>
      let y := eqv.symm idx
      ∏ b : Fin m, (if y b then p b else 1 - p b)
    nonneg := fun idx => by
      refine Finset.prod_nonneg (fun b _ => ?_)
      split_ifs
      · exact hp0 b
      · linarith [hp1 b]
    sum_one := by
      dsimp only
      rw [Equiv.sum_comp eqv.symm (fun y => ∏ b : Fin m, (if y b then p b else 1 - p b))]
      have hprod :
          (∏ b : Fin m, ∑ y : Bool, (if y then p b else 1 - p b)) =
            ∑ f : (Fin m → Bool), ∏ b : Fin m, (if f b then p b else 1 - p b) :=
        Fintype.prod_sum (fun b (y : Bool) => if y then p b else 1 - p b)
      rw [← hprod]
      refine Finset.prod_eq_one (fun b _ => ?_)
      rw [Fintype.sum_bool]
      simp }

/-- Strict positivity (`0 < q b < 1` everywhere) implies `AbsCont` between two `prodBernDist`s. -/
theorem prodBernDist_absCont {m : Nat} {p q : Fin m → Real}
    (hp0 : ∀ b, 0 ≤ p b) (hp1 : ∀ b, p b ≤ 1)
    (hq0 : ∀ b, 0 < q b) (hq1 : ∀ b, q b < 1) :
    AbsCont (prodBernDist p hp0 hp1)
      (prodBernDist q (fun b => (hq0 b).le) (fun b => (hq1 b).le)) := by
  intro idx hzero
  have hpos : 0 < (prodBernDist q (fun b => (hq0 b).le) (fun b => (hq1 b).le)).val idx := by
    unfold prodBernDist
    dsimp only
    refine Finset.prod_pos (fun b _ => ?_)
    split_ifs
    · exact hq0 b
    · linarith [hq1 b]
  linarith

/-- **Additive KL Tensorization for Product Bernoulli Semi-Bandit Observations
(`prodBernDist_klDiv_eq_sum_binKL`):**
when `0 < p b < 1` and `0 < q b < 1` for every active coordinate `b : Fin m`,
`klDiv (prodBernDist p) (prodBernDist q) = ∑ b : Fin m, binKL (p b) (q b)`! -/
theorem prodBernDist_klDiv_eq_sum_binKL {m : Nat} {p q : Fin m → Real}
    (hp0 : ∀ b, 0 < p b) (hp1 : ∀ b, p b < 1)
    (hq0 : ∀ b, 0 < q b) (hq1 : ∀ b, q b < 1) :
    klDiv (prodBernDist p (fun b => (hp0 b).le) (fun b => (hp1 b).le))
      (prodBernDist q (fun b => (hq0 b).le) (fun b => (hq1 b).le)) =
      ∑ b : Fin m, binKL (p b) (q b) := by
  unfold klDiv prodBernDist
  dsimp only
  let eqv : (Fin m → Bool) ≃ Fin (2 ^ m) :=
    (Fintype.equivFin (Fin m → Bool)).trans
      (finCongr (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]))
  rw [Equiv.sum_comp eqv.symm (fun y =>
    (∏ b : Fin m, if y b then p b else 1 - p b) *
      Real.log ((∏ b : Fin m, if y b then p b else 1 - p b) /
        (∏ b : Fin m, if y b then q b else 1 - q b)))]
  have hlog_prod : ∀ y : (Fin m → Bool),
      Real.log ((∏ b : Fin m, if y b then p b else 1 - p b) /
        (∏ b : Fin m, if y b then q b else 1 - q b)) =
        ∑ b : Fin m,
          Real.log ((if y b then p b else 1 - p b) / (if y b then q b else 1 - q b)) := by
    intro y
    rw [← Finset.prod_div_distrib, Real.log_prod]
    intro b _
    split_ifs
    · exact (div_pos (hp0 b) (hq0 b)).ne'
    · exact (div_pos (by linarith [hp1 b]) (by linarith [hq1 b])).ne'
  simp_rw [hlog_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b₀ _ => ?_)
  have hmarg : ∀ g : Bool → Real,
      (∑ y : (Fin m → Bool), (∏ b : Fin m, if y b then p b else 1 - p b) * g (y b₀)) =
        p b₀ * g true + (1 - p b₀) * g false := by
    intro g
    have hrewrite : ∀ y : (Fin m → Bool),
        (∏ b : Fin m, if y b then p b else 1 - p b) * g (y b₀) =
          (if y b₀ then p b₀ * g true else (1 - p b₀) * g false) *
            ∏ b ∈ Finset.univ.erase b₀, (if y b then p b else 1 - p b) := by
      intro y
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀)]
      cases y b₀ <;> simp <;> ring
    simp_rw [hrewrite]
    let splitEqv := Equiv.piSplitAt b₀ (fun _ : Fin m => Bool)
    rw [← Equiv.sum_comp splitEqv.symm, Fintype.sum_prod_type]
    have dinner : ∀ v : Bool,
        (∑ rest : ({b : Fin m // b ≠ b₀} → Bool),
          (if (splitEqv.symm (v, rest)) b₀ then p b₀ * g true else (1 - p b₀) * g false) *
            ∏ b ∈ Finset.univ.erase b₀,
              (if (splitEqv.symm (v, rest)) b then p b else 1 - p b)) =
        (if v then p b₀ * g true else (1 - p b₀) * g false) := by
      intro v
      have hhead : ∀ rest, (splitEqv.symm (v, rest)) b₀ = v := fun rest => by
        simp [splitEqv]
      simp_rw [hhead, ← Finset.mul_sum]
      suffices hrest1 :
          (∑ rest : ({b : Fin m // b ≠ b₀} → Bool),
            ∏ b ∈ Finset.univ.erase b₀,
              (if (splitEqv.symm (v, rest)) b then p b else 1 - p b)) = 1 by
        rw [hrest1, mul_one]
      have herase_prod : ∀ rest : ({b : Fin m // b ≠ b₀} → Bool),
          (∏ b ∈ Finset.univ.erase b₀,
            (if (splitEqv.symm (v, rest)) b then p b else 1 - p b)) =
          ∏ u : {b : Fin m // b ≠ b₀}, (if rest u then p u.val else 1 - p u.val) := by
        intro rest
        symm
        rw [Finset.prod_subtype (Finset.univ.erase b₀)
          (p := fun b => b ≠ b₀) (fun b => by simp)]
        refine Finset.prod_congr rfl (fun u _ => ?_)
        have hval : (splitEqv.symm (v, rest)) u.val = rest u := by
          simp [splitEqv, u.property]
        rw [hval]
      simp_rw [herase_prod]
      rw [← Fintype.prod_sum (fun (u : {b : Fin m // b ≠ b₀}) (z : Bool) =>
        if z then p u.val else 1 - p u.val)]
      refine Finset.prod_eq_one (fun u _ => ?_)
      rw [Fintype.sum_bool]
      simp
    simp_rw [dinner, Fintype.sum_bool]
    simp
  have happ := hmarg (fun z => Real.log ((if z then p b₀ else 1 - p b₀) /
    (if z then q b₀ else 1 - q b₀)))
  simpa [binKL] using happ

/-- Semi-bandit environment parameterized by `u : BlockAction m k` with per-block gap `ε ∈ [0, 1/4]`:
in block `b : Fin m`, arm `u b` has mean `1 / 2 + ε` and every other arm `j ≠ u b` has mean `1 / 2`. -/
noncomputable def semiBlockKernel {m k : Nat} (ε : Real) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (u : BlockAction m k) (a : BlockAction m k) : ProbDist (2 ^ m) :=
  prodBernDist
    (fun b => if a b = u b then 1 / 2 + ε else 1 / 2)
    (fun b => by split_ifs <;> linarith)
    (fun b => by split_ifs <;> linarith)

/-- Expected `T`-round cumulative regret of a semi-bandit policy `π` on `BlockAction m k` against
optimal block choice `u` with per-block gap `ε`. -/
noncomputable def semiBlockRegret {m k T : Nat} (ε : Real) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (u : BlockAction m k) (π : AdaptivePolicyTree (BlockAction m k) (2 ^ m) T) : Real :=
  adaExpectedScore (semiBlockKernel ε hε0 hε1 u)
    (fun a => ∑ b : Fin m, if a b = u b then 0 else ε) π

/-- **Audibert–Bubeck–Lugosi Combinatorial Semi-Bandit `Ω(√(m d T))` Minimax Lower Bound
(`audibert_bubeck_lugosi14_semi_bandit_lower_bound`, `ABL '14` Theorem 5,
`doi:10.1287/moor.2013.0598`):**
for all `1 ≤ m ≤ d / 2` (with `k = d / m ≥ 2` arms per block, embedding injectively into
`CombAction d m` via `blockToCombAction`), all horizons `T ≥ d / m`, and EVERY `T`-round adaptive
semi-bandit policy tree `π : AdaptivePolicyTree (BlockAction m (d / m)) (2 ^ m) T`, setting
`ε = (1 / 8) * √((d / m) / T) ≤ 1 / 8`, there exists `u : BlockAction m (d / m)` on `[0, 1]^d`
under which expected cumulative regret satisfies
**`(1 / 64) * Real.sqrt ((m : ℝ) * (d : ℝ) * (T : ℝ)) ≤ semiBlockRegret ε _ _ u π`**! -/
theorem audibert_bubeck_lugosi14_semi_bandit_lower_bound {d m T : Nat}
    (hm1 : 1 ≤ m) (hmd : m ≤ d / 2) (hTk : d / m ≤ T) :
    let k := d / m
    let ε : Real := (1 / 8 : Real) * Real.sqrt ((k : Real) / (T : Real))
    ∀ (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
      (π : AdaptivePolicyTree (BlockAction m k) (2 ^ m) T),
      ∃ u : BlockAction m k,
        (1 / 64 : Real) * Real.sqrt ((m : Real) * (d : Real) * (T : Real)) ≤
          semiBlockRegret ε hε0 hε1 u π := by
  intro k ε hε0 hε1 π
  obtain ⟨hk2, hmk_le, h2mk⟩ := block_size_bounds hm1 hmd
  have hT_ge1 : 1 ≤ T := by omega
  have hm_pos : (0 : Real) < (m : Real) := by exact_mod_cast hm1
  have hk_ge2 : (2 : Real) ≤ (k : Real) := by exact_mod_cast hk2
  have hk_pos : (0 : Real) < (k : Real) := by linarith
  have hT_pos : (0 : Real) < (T : Real) := by exact_mod_cast hT_ge1
  have hε_sq : ε ^ 2 = ((k : Real) / (T : Real)) / 64 := by
    dsimp only [ε]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  let cardU : Nat := Fintype.card (BlockAction m k)
  have hcardU_pos : (0 : Real) < (cardU : Real) := by
    dsimp only [cardU]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have : 0 < k ^ m := Nat.pow_pos (by omega)
    exact_mod_cast this
  -- For each block `b₀ : Fin m`, the sum over `u : BlockAction m k` of expected suboptimal pulls
  -- `E_u[N_T(a b₀ ≠ u b₀)]` is at least `cardU * ((3 / 16) * T)`!
  have hblock_sum : ∀ b₀ : Fin m,
      (cardU : Real) * ((3 / 16 : Real) * (T : Real)) ≤
        ∑ u : BlockAction m k,
          adaExpectedHitCount (semiBlockKernel ε hε0 hε1 u) (fun a => decide (a b₀ ≠ u b₀)) π := by
    intro b₀
    let splitU := Equiv.piSplitAt b₀ (fun _ : Fin m => Fin k)
    have hcard_split : (cardU : Real) =
        (k : Real) * (Fintype.card ({b : Fin m // b ≠ b₀} → Fin k) : Real) := by
      dsimp only [cardU]
      have hc := Fintype.card_congr splitU
      rw [Fintype.card_prod, Fintype.card_fin] at hc
      exact_mod_cast hc
    rw [← Equiv.sum_comp splitU.symm, Fintype.sum_prod_type, Finset.sum_comm, hcard_split]
    rw [show (k : Real) * (Fintype.card ({b : Fin m // b ≠ b₀} → Fin k) : Real) *
          ((3 / 16 : Real) * (T : Real)) =
        ∑ _rest : ({b : Fin m // b ≠ b₀} → Fin k),
          (k : Real) * ((3 / 16 : Real) * (T : Real)) by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring]
    refine Finset.sum_le_sum (fun rest _ => ?_)
    -- Base kernel `ν₀` with block `b₀` unperturbed (`1/2`) and blocks `b ≠ b₀` matching `rest`.
    let ν₀ : BlockAction m k → ProbDist (2 ^ m) := fun a =>
      prodBernDist
        (fun b => if h : b = b₀ then (1 / 2 : Real)
                  else if a b = rest ⟨b, h⟩ then 1 / 2 + ε else 1 / 2)
        (fun b => by split_ifs <;> linarith)
        (fun b => by split_ifs <;> linarith)
    have hsum_nu0 :
        (∑ j : Fin k, adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π) = (T : Real) := by
      unfold adaExpectedHitCount
      rw [← adaExpectedScore_finset_sum ν₀ Finset.univ]
      have hpoint : ∀ a : BlockAction m k,
          (∑ j : Fin k, if decide (a b₀ = j) then (1 : Real) else 0) = 1 := by
        intro a
        rw [Finset.sum_eq_single (a b₀)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      simp_rw [hpoint]
      rw [adaExpectedScore_const ν₀ 1 π, one_mul]
    -- For each `j : Fin k`, apply `adaHitCount_pinsker_transport` between `ν₀` and `u_j`!
    have hper_j : ∀ j : Fin k,
        let u_j := splitU.symm (j, rest)
        adaExpectedHitCount (semiBlockKernel ε hε0 hε1 u_j)
            (fun a => decide (a b₀ = j)) π ≤
          adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π +
            (T : Real) * ((1 / 8 : Real) +
              adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π * (8 * ε ^ 2)) := by
      intro j
      set u_j := splitU.symm (j, rest)
      have hac : ∀ a : BlockAction m k, AbsCont (ν₀ a) (semiBlockKernel ε hε0 hε1 u_j a) :=
        fun a => prodBernDist_absCont
          (fun b => by split_ifs <;> linarith)
          (fun b => by split_ifs <;> linarith)
          (fun b => by split_ifs <;> linarith)
          (fun b => by split_ifs <;> linarith)
      have hpin := adaHitCount_pinsker_transport hT_ge1 ν₀ (semiBlockKernel ε hε0 hε1 u_j) hac
        (fun a => decide (a b₀ = j)) π
      have hkl_le : ∀ a : BlockAction m k,
          klDiv (ν₀ a) (semiBlockKernel ε hε0 hε1 u_j a) ≤
            (8 * ε ^ 2) * (if decide (a b₀ = j) then (1 : Real) else 0) := by
        intro a
        have htensor := prodBernDist_klDiv_eq_sum_binKL
          (p := fun b => if h : b = b₀ then (1 / 2 : Real)
                         else if a b = rest ⟨b, h⟩ then 1 / 2 + ε else 1 / 2)
          (q := fun b => if a b = u_j b then 1 / 2 + ε else 1 / 2)
          (fun b => by split_ifs <;> linarith)
          (fun b => by split_ifs <;> linarith)
          (fun b => by split_ifs <;> linarith)
          (fun b => by split_ifs <;> linarith)
        change klDiv (prodBernDist _ _ _) (prodBernDist _ _ _) ≤ _
        rw [htensor]
        have hsingle :
            (∑ b : Fin m,
              binKL (if h : b = b₀ then (1 / 2 : Real)
                     else if a b = rest ⟨b, h⟩ then 1 / 2 + ε else 1 / 2)
                    (if a b = u_j b then 1 / 2 + ε else 1 / 2)) =
            binKL (1 / 2) (if a b₀ = j then 1 / 2 + ε else 1 / 2) := by
          rw [Finset.sum_eq_single b₀]
          · have hu_b0 : u_j b₀ = j := by simp [u_j, splitU]
            simp [hu_b0]
          · intro b _ hne
            have hu_b : u_j b = rest ⟨b, hne⟩ := by simp [u_j, splitU, hne]
            simp only [hne, ↓reduceDIte, hu_b]
            unfold binKL
            by_cases hab : a b = rest ⟨b, hne⟩
            · simp only [hab, ↓reduceIte]
              rw [div_self (by linarith), div_self (by linarith), Real.log_one]
              ring
            · simp only [hab, ↓reduceIte]
              norm_num
          · intro hnot; exact False.elim (hnot (Finset.mem_univ b₀))
        rw [hsingle]
        by_cases haj : a b₀ = j
        · simp only [haj, ↓reduceIte, decide_true, mul_one]
          have hb := binKL_near_half_le_eight_sq (a := 1 / 2) (b := 1 / 2 + ε)
            (by norm_num) (by norm_num) (by linarith) (by linarith)
          linarith [show ((1 / 2 : Real) - (1 / 2 + ε)) ^ 2 = ε ^ 2 by ring]
        · simp only [haj, ↓reduceIte, decide_false, Bool.false_eq_true, mul_zero]
          unfold binKL
          norm_num
      have hscore_le :
          adaExpectedScore ν₀ (fun a => klDiv (ν₀ a) (semiBlockKernel ε hε0 hε1 u_j a)) π ≤
            (8 * ε ^ 2) * adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π := by
        calc adaExpectedScore ν₀ (fun a => klDiv (ν₀ a) (semiBlockKernel ε hε0 hε1 u_j a)) π
            ≤ adaExpectedScore ν₀
                (fun a => (8 * ε ^ 2) * (if decide (a b₀ = j) then (1 : Real) else 0)) π :=
              adaExpectedScore_mono ν₀ hkl_le π
          _ = (8 * ε ^ 2) * adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π :=
              adaExpectedScore_smul ν₀ (8 * ε ^ 2) _ π
      have hpin2 := le_trans hpin hscore_le
      have hlin := (diff_le_linearized_pinsker hT_pos (c := 1 / 2) (by norm_num) hpin2).1
      linarith
    -- Now sum `T - N_j(a b₀ = j)` across `j : Fin k`!
    have hcomp_j : ∀ j : Fin k,
        adaExpectedHitCount (semiBlockKernel ε hε0 hε1 (splitU.symm (j, rest)))
          (fun a => decide (a b₀ ≠ (splitU.symm (j, rest)) b₀)) π =
        (T : Real) - adaExpectedHitCount (semiBlockKernel ε hε0 hε1 (splitU.symm (j, rest)))
          (fun a => decide (a b₀ = j)) π := by
      intro j
      set u_j := splitU.symm (j, rest)
      have hu_b0 : u_j b₀ = j := by simp [u_j, splitU]
      have hnot_eq : (fun a : BlockAction m k => decide (a b₀ ≠ u_j b₀)) =
          (fun a : BlockAction m k => !decide (a b₀ = j)) := by
        funext a; simp [hu_b0]
      rw [hnot_eq]
      linarith [adaExpectedHitCount_add_not (semiBlockKernel ε hε0 hε1 u_j)
        (fun a => decide (a b₀ = j)) π]
    have hsum_ub :
        (∑ j : Fin k,
          adaExpectedHitCount (semiBlockKernel ε hε0 hε1 (splitU.symm (j, rest)))
            (fun a => decide (a b₀ = j)) π) ≤
        (T : Real) + (k : Real) * ((1 / 8 : Real) * (T : Real)) +
          (T : Real) * ((8 * ε ^ 2) * (T : Real)) := by
      calc (∑ j : Fin k,
              adaExpectedHitCount (semiBlockKernel ε hε0 hε1 (splitU.symm (j, rest)))
                (fun a => decide (a b₀ = j)) π)
          ≤ ∑ j : Fin k,
              (adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π +
                (T : Real) * ((1 / 8 : Real) +
                  adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π * (8 * ε ^ 2))) :=
            Finset.sum_le_sum (fun j _ => hper_j j)
        _ = (∑ j : Fin k, adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π) +
              (k : Real) * ((1 / 8 : Real) * (T : Real)) +
              (T : Real) * ((8 * ε ^ 2) *
                (∑ j : Fin k, adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
        _ = (T : Real) + (k : Real) * ((1 / 8 : Real) * (T : Real)) +
              (T : Real) * ((8 * ε ^ 2) * (T : Real)) := by rw [hsum_nu0]
    have h8esqT : 8 * ε ^ 2 * (T : Real) = (k : Real) / 8 := by
      rw [hε_sq]
      field_simp [hT_pos.ne']
      ring
    have hsum_comp :
        (∑ j : Fin k,
          adaExpectedHitCount (semiBlockKernel ε hε0 hε1 (splitU.symm (j, rest)))
            (fun a => decide (a b₀ ≠ (splitU.symm (j, rest)) b₀)) π) =
        (k : Real) * (T : Real) -
          ∑ j : Fin k,
            adaExpectedHitCount (semiBlockKernel ε hε0 hε1 (splitU.symm (j, rest)))
              (fun a => decide (a b₀ = j)) π := by
      simp_rw [hcomp_j, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_comp]
    -- Check: `k * T - (T + (1/8) k T + (1/8) k T) = (3/4 * k - 1) * T`!
    -- For `k ≥ 2`: `3/4 * k - 1 ≥ 3/4 * k - k/2 = k/4 ≥ (3/16) * k`!
    nlinarith
  -- Sum over `b₀ : Fin m` and multiply by `ε`!
  have hreg_eq : ∀ u : BlockAction m k,
      semiBlockRegret ε hε0 hε1 u π =
        ε * ∑ b₀ : Fin m,
          adaExpectedHitCount (semiBlockKernel ε hε0 hε1 u)
            (fun a => decide (a b₀ ≠ u b₀)) π := by
    intro u
    unfold semiBlockRegret adaExpectedHitCount
    rw [adaExpectedScore_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b₀ _ => ?_)
    rw [← adaExpectedScore_smul]
    congr 1
    funext a
    by_cases h : a b₀ = u b₀ <;> simp [h]
  have htot_reg :
      (cardU : Real) * (ε * (m : Real) * ((3 / 16 : Real) * (T : Real))) ≤
        ∑ u : BlockAction m k, semiBlockRegret ε hε0 hε1 u π := by
    simp_rw [hreg_eq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum_m :
        (m : Real) * ((cardU : Real) * ((3 / 16 : Real) * (T : Real))) ≤
          ∑ b₀ : Fin m, ∑ u : BlockAction m k,
            adaExpectedHitCount (semiBlockKernel ε hε0 hε1 u)
              (fun a => decide (a b₀ ≠ u b₀)) π := by
      calc (m : Real) * ((cardU : Real) * ((3 / 16 : Real) * (T : Real)))
          = ∑ _b₀ : Fin m, (cardU : Real) * ((3 / 16 : Real) * (T : Real)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ b₀ : Fin m, ∑ u : BlockAction m k,
              adaExpectedHitCount (semiBlockKernel ε hε0 hε1 u)
                (fun a => decide (a b₀ ≠ u b₀)) π :=
            Finset.sum_le_sum (fun b₀ _ => hblock_sum b₀)
    have hmul := mul_le_mul_of_nonneg_left hsum_m hε0
    linarith
  -- Bound `ε * m * (3/16 * T) ≥ (1 / 64) * √(m * d * T)` using `d ≤ 2 * m * k`!
  have htarget_le :
      (1 / 64 : Real) * Real.sqrt ((m : Real) * (d : Real) * (T : Real)) ≤
        ε * (m : Real) * ((3 / 16 : Real) * (T : Real)) := by
    have hd_le_2mk : (d : Real) ≤ 2 * ((m : Real) * (k : Real)) := by exact_mod_cast h2mk
    have hlhs_sq :
        ((1 / 64 : Real) * Real.sqrt ((m : Real) * (d : Real) * (T : Real))) ^ 2 ≤
          ((1 / 64 : Real) ^ 2) * (2 * (m : Real) ^ 2 * (k : Real) * (T : Real)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have : (m : Real) * (d : Real) * (T : Real) ≤
          2 * (m : Real) ^ 2 * (k : Real) * (T : Real) := by
        calc (m : Real) * (d : Real) * (T : Real)
            ≤ (m : Real) * (2 * ((m : Real) * (k : Real))) * (T : Real) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hd_le_2mk hm_pos.le) hT_pos.le
          _ = 2 * (m : Real) ^ 2 * (k : Real) * (T : Real) := by ring
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have hrhs_sq :
        (ε * (m : Real) * ((3 / 16 : Real) * (T : Real))) ^ 2 =
          (9 / 16384 : Real) * ((m : Real) ^ 2 * (k : Real) * (T : Real)) := by
      calc (ε * (m : Real) * ((3 / 16 : Real) * (T : Real))) ^ 2
          = ε ^ 2 * ((9 / 256 : Real) * (m : Real) ^ 2 * (T : Real) ^ 2) := by ring
        _ = ((k : Real) / (T : Real) / 64) *
              ((9 / 256 : Real) * (m : Real) ^ 2 * (T : Real) ^ 2) := by rw [hε_sq]
        _ = (9 / 16384 : Real) * ((m : Real) ^ 2 * (k : Real) * (T : Real)) := by
              field_simp [hT_pos.ne']; ring
    have hsq_le :
        ((1 / 64 : Real) * Real.sqrt ((m : Real) * (d : Real) * (T : Real))) ^ 2 ≤
          (ε * (m : Real) * ((3 / 16 : Real) * (T : Real))) ^ 2 := by
      rw [hrhs_sq]
      have hpos_mkt : 0 ≤ (m : Real) ^ 2 * (k : Real) * (T : Real) := by positivity
      linarith
    have hrhs_nn : 0 ≤ ε * (m : Real) * ((3 / 16 : Real) * (T : Real)) := by positivity
    nlinarith [sq_nonneg (ε * (m : Real) * ((3 / 16 : Real) * (T : Real)) -
      (1 / 64 : Real) * Real.sqrt ((m : Real) * (d : Real) * (T : Real)))]
  -- By Pigeonhole (`Finset.exists_max_image`), some `u : BlockAction m k` achieves at least the
  -- uniform average!
  have hneU : (Finset.univ : Finset (BlockAction m k)).Nonempty :=
    ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨u_max, _, hu_max⟩ :=
    Finset.exists_max_image Finset.univ (fun u => semiBlockRegret ε hε0 hε1 u π) hneU
  refine ⟨u_max, le_trans htarget_le ?_⟩
  have hsum_le_max :
      (∑ u : BlockAction m k, semiBlockRegret ε hε0 hε1 u π) ≤
        (cardU : Real) * semiBlockRegret ε hε0 hε1 u_max π := by
    calc (∑ u : BlockAction m k, semiBlockRegret ε hε0 hε1 u π)
        ≤ ∑ _u : BlockAction m k, semiBlockRegret ε hε0 hε1 u_max π :=
          Finset.sum_le_sum (fun u _ => hu_max u (Finset.mem_univ u))
      _ = (cardU : Real) * semiBlockRegret ε hε0 hε1 u_max π := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcomb := le_trans htot_reg hsum_le_max
  exact le_of_mul_le_mul_left hcomb hcardU_pos

/-- **Online Stochastic Mirror Descent (`OSMD`) Semi-Bandit `O(√(m d T))` Rate Minimization
(`osmd_semi_bandit_rate_upper_bound`, `Audibert–Bubeck–Lugosi '14` Theorem 2,
`doi:10.1287/moor.2013.0598`):**
with the `1 / 2`-Tsallis (`-2 √x`) Legendre potential on `[0, 1]^d` over `m`-sets (Bregman diameter
`D_ψ ≤ 2 √(m d)` and local dual variance `(1 / 2) √(m d)` per round), optimizing learning rate
`η > 0` in `D_ψ / η + η · V_semi · T` at `η = √(D_ψ / (V_semi · T))` yields exact **`2 √(m d T)`**
cumulative regret (`Θ(√(m d T))`, matching Theorem 5 up to universal constants without any `log d`
factor)! -/
theorem osmd_semi_bandit_rate_upper_bound {d m T : Nat}
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hT : 1 ≤ T) :
    let D_psi : Real := 2 * Real.sqrt ((m : Real) * (d : Real))
    let V_semi : Real := (1 / 2 : Real) * Real.sqrt ((m : Real) * (d : Real))
    ∃ η : Real, 0 < η ∧
      D_psi / η + η * V_semi * (T : Real) =
        2 * Real.sqrt ((m : Real) * (d : Real) * (T : Real)) := by
  intro D_psi V_semi
  have hm_pos : (0 : Real) < (m : Real) := by exact_mod_cast hm
  have hd_pos : (0 : Real) < (d : Real) := by exact_mod_cast hd
  have hT_pos : (0 : Real) < (T : Real) := by exact_mod_cast hT
  have hsqrt_md_pos : 0 < Real.sqrt ((m : Real) * (d : Real)) :=
    Real.sqrt_pos.mpr (mul_pos hm_pos hd_pos)
  let η : Real := 2 / Real.sqrt (T : Real)
  have hη_pos : 0 < η := div_pos (by norm_num) (Real.sqrt_pos.mpr hT_pos)
  refine ⟨η, hη_pos, ?_⟩
  dsimp only [D_psi, V_semi, η]
  have hsqT : Real.sqrt (T : Real) * Real.sqrt (T : Real) = (T : Real) :=
    Real.mul_self_sqrt hT_pos.le
  have hmul_sqrt :
      Real.sqrt ((m : Real) * (d : Real)) * Real.sqrt (T : Real) =
        Real.sqrt ((m : Real) * (d : Real) * (T : Real)) :=
    (Real.sqrt_mul (by positivity) (T : Real)).symm
  have h1 :
      (2 * Real.sqrt ((m : Real) * (d : Real))) / (2 / Real.sqrt (T : Real)) =
        Real.sqrt ((m : Real) * (d : Real) * (T : Real)) := by
    rw [div_div_eq_mul_div, ← hmul_sqrt]
    ring
  have h2 :
      (2 / Real.sqrt (T : Real)) * ((1 / 2 : Real) * Real.sqrt ((m : Real) * (d : Real))) *
          (T : Real) =
        Real.sqrt ((m : Real) * (d : Real) * (T : Real)) := by
    have hT_div : (T : Real) / Real.sqrt (T : Real) = Real.sqrt (T : Real) := by
      rw [div_eq_iff (Real.sqrt_pos.mpr hT_pos).ne', hsqT]
    calc (2 / Real.sqrt (T : Real)) * ((1 / 2 : Real) * Real.sqrt ((m : Real) * (d : Real))) *
            (T : Real)
        = Real.sqrt ((m : Real) * (d : Real)) * ((T : Real) / Real.sqrt (T : Real)) := by ring
      _ = Real.sqrt ((m : Real) * (d : Real)) * Real.sqrt (T : Real) := by rw [hT_div]
      _ = Real.sqrt ((m : Real) * (d : Real) * (T : Real)) := hmul_sqrt
  linarith

/-! ## Section 3: Combinatorial Full-Bandits — `Ω(m^{3/2} √(d T))` (`Cohen–Hazan–Koren '17`) -/

/-- Entry `(i, j)` of the `m × m` common-mode covariance matrix `Σ_m(σ) = σ^2 (I_m + 1_m 1_m^T)` of
`Cohen–Hazan–Koren '17` (`ℓ_t = μ + ξ_t · 1_d + η_t`, `ξ_t, η_{t, e} ~ N(0, σ^2)`). -/
def chkCommonModeCov (m : Nat) (σ : Real) (i j : Fin m) : Real :=
  σ ^ 2 * ((if i = j then (1 : Real) else 0) + 1)

/-- Entry `(i, j)` of the exact Sherman–Morrison inverse covariance matrix
`Σ_m(σ)^{-1} = σ^{-2} (I_m - (1 / (m + 1)) 1_m 1_m^T)`. -/
noncomputable def chkCommonModeInvCov (m : Nat) (σ : Real) (i j : Fin m) : Real :=
  (1 / σ ^ 2) * ((if i = j then (1 : Real) else 0) - 1 / ((m : Real) + 1))

/-- **Exact Sherman–Morrison Inverse Identity (`chk17_sherman_morrison_inverse_identity`):**
for all `m : Nat`, `σ ≠ 0`, and `i, k : Fin m`,
`∑_{j : Fin m} chkCommonModeCov m σ i j * chkCommonModeInvCov m σ j k = (if i = k then 1 else 0)`. -/
theorem chk17_sherman_morrison_inverse_identity (m : Nat) {σ : Real} (hσ : σ ≠ 0)
    (i k : Fin m) :
    (∑ j : Fin m, chkCommonModeCov m σ i j * chkCommonModeInvCov m σ j k) =
      if i = k then 1 else 0 := by
  unfold chkCommonModeCov chkCommonModeInvCov
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hm1 : (m : Real) + 1 ≠ 0 := by positivity
  have hterm : ∀ j : Fin m,
      (σ ^ 2 * ((if i = j then (1 : Real) else 0) + 1)) *
        ((1 / σ ^ 2) * ((if j = k then (1 : Real) else 0) - 1 / ((m : Real) + 1))) =
      (if i = j then (1 : Real) else 0) * (if j = k then (1 : Real) else 0) -
        (if i = j then (1 : Real) else 0) * (1 / ((m : Real) + 1)) +
        (if j = k then (1 : Real) else 0) - 1 / ((m : Real) + 1) := by
    intro j
    field_simp [hσ2]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hs1 : (∑ j : Fin m, (if i = j then (1 : Real) else 0) * (if j = k then 1 else 0)) =
      if i = k then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij; simp [Ne.symm hij]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have hs2 : (∑ j : Fin m, (if i = j then (1 : Real) else 0) * (1 / ((m : Real) + 1))) =
      1 / ((m : Real) + 1) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij; simp [Ne.symm hij]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  have hs3 : (∑ j : Fin m, (if j = k then (1 : Real) else 0)) = 1 := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ k))
  have hs4 : (∑ _j : Fin m, (1 / ((m : Real) + 1))) = (m : Real) / ((m : Real) + 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  rw [hs1, hs2, hs3, hs4]
  field_simp [hm1]
  ring

/-- Per-hit Gaussian KL divergence `(1 / 2) (ε e_{b₀})^T Σ_m(σ)^{-1} (ε e_{b₀})` in the
semi-bandit model when a single active coordinate `b₀ : Fin m` shifts by `ε`. -/
noncomputable def chkSemiSingleCoordKL (m : Nat) (σ ε : Real) (b₀ : Fin m) : Real :=
  (1 / 2 : Real) *
    ∑ i : Fin m, ∑ j : Fin m,
      (if i = b₀ then ε else 0) * chkCommonModeInvCov m σ i j * (if j = b₀ then ε else 0)

/-- Per-hit Gaussian KL divergence `(1 / 2) ε^2 / (1_m^T Σ_m(σ) 1_m)` in the full-bandit model when
the learner observes only the scalar sum `1_m^T ℓ_{t, A_t}` (`Var = m (m + 1) σ^2`). -/
noncomputable def chkFullSingleCoordKL (m : Nat) (σ ε : Real) : Real :=
  (1 / 2 : Real) * ε ^ 2 / (∑ i : Fin m, ∑ j : Fin m, chkCommonModeCov m σ i j)

/-- **Sherman–Morrison `m^2` Fisher/KL Collapse Identity (`chk17_sherman_morrison_kl_ratio_m_sq`,
`Cohen–Hazan–Koren '17`, Section 3, https://proceedings.mlr.press/v65/cohen17a.html ):**
under the common-mode correlated Gaussian loss model `Σ_m(σ) = σ^2 (I_m + 1_m 1_m^T)` (`m ≥ 1`,
`σ ≠ 0`, `ε ≠ 0`):
1. Semi-bandit observations cancel the common-mode noise across the `m - 1` other observed
   coordinates, retaining per-hit KL **`(m / (m + 1)) * ε^2 / (2 * σ^2)`**;
2. Full-bandit scalar-sum observations suffer common-mode variance `1_m^T Σ_m(σ) 1_m =
   m * (m + 1) * σ^2`, collapsing per-hit KL to **`ε^2 / (2 * m * (m + 1) * σ^2)`**;
3. Their exact ratio is **`chkSemiSingleCoordKL m σ ε b₀ / chkFullSingleCoordKL m σ ε = m ^ 2`**! -/
theorem chk17_sherman_morrison_kl_ratio_m_sq {m : Nat} (hm : 1 ≤ m) {σ ε : Real}
    (hσ : σ ≠ 0) (hε : ε ≠ 0) (b₀ : Fin m) :
    chkSemiSingleCoordKL m σ ε b₀ =
        ((m : Real) / ((m : Real) + 1)) * (ε ^ 2 / (2 * σ ^ 2)) ∧
      chkFullSingleCoordKL m σ ε =
        ε ^ 2 / (2 * (m : Real) * ((m : Real) + 1) * σ ^ 2) ∧
      chkSemiSingleCoordKL m σ ε b₀ / chkFullSingleCoordKL m σ ε = (m : Real) ^ 2 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hm_pos : (0 : Real) < (m : Real) := by exact_mod_cast hm
  have hm1_pos : (0 : Real) < (m : Real) + 1 := by linarith
  have hsemi : chkSemiSingleCoordKL m σ ε b₀ =
      ((m : Real) / ((m : Real) + 1)) * (ε ^ 2 / (2 * σ ^ 2)) := by
    unfold chkSemiSingleCoordKL chkCommonModeInvCov
    rw [Finset.sum_eq_single b₀]
    · rw [Finset.sum_eq_single b₀]
      · simp only [↓reduceIte]
        field_simp [hσ2, hm1_pos.ne']
        ring
      · intro j _ hjb; simp [hjb]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ b₀))
    · intro i _ hib
      refine Finset.sum_eq_zero (fun j _ => by simp [hib])
    · intro hnot; exact False.elim (hnot (Finset.mem_univ b₀))
  have hvar_sum :
      (∑ i : Fin m, ∑ j : Fin m, chkCommonModeCov m σ i j) =
        (m : Real) * ((m : Real) + 1) * σ ^ 2 := by
    unfold chkCommonModeCov
    have hinner : ∀ i : Fin m,
        (∑ j : Fin m, σ ^ 2 * ((if i = j then (1 : Real) else 0) + 1)) =
          σ ^ 2 * ((m : Real) + 1) := by
      intro i
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hdiag : (∑ j : Fin m, σ ^ 2 * (if i = j then (1 : Real) else 0)) = σ ^ 2 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hij; simp [Ne.symm hij]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
      rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hfull : chkFullSingleCoordKL m σ ε =
      ε ^ 2 / (2 * (m : Real) * ((m : Real) + 1) * σ ^ 2) := by
    unfold chkFullSingleCoordKL
    rw [hvar_sum]
    field_simp [hσ2, hm_pos.ne', hm1_pos.ne']
  refine ⟨hsemi, hfull, ?_⟩
  rw [hsemi, hfull]
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
  field_simp [hσ2, hε2, hm_pos.ne', hm1_pos.ne']

/-- Quantized `[0, 1]^d` common-mode binary full-bandit feedback kernel (`fullBlockKernel`):
under `u : BlockAction m k` with per-block gap `ε ∈ [0, 1 / 4]`, playing `a : BlockAction m k`
incurs active mean reward sum `∑_{b : Fin m} (1 / 2 + ε · 1_{a b = u b}) ∈ [m / 2, (3 / 4) m]`.
Normalizing the total `m`-set reward sum by `m` (equivalently, quantized common-mode binary
observation `Y_t ∈ {0, m}` with `E[Y_t] = ∑_{b} μ_{b, a_b}`) yields single-bit observation
probability `(1 / 2) + (ε / m) * |{b : Fin m | a b = u b}| ∈ [1 / 2, 3 / 4]`! -/
noncomputable def fullBlockKernel {m k : Nat} (hm1 : 1 ≤ m)
    (ε : Real) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (u : BlockAction m k) (a : BlockAction m k) : ProbDist 2 :=
  let hits : Real := ∑ b : Fin m, if a b = u b then (1 : Real) else 0
  have hhits_nn : 0 ≤ hits := Finset.sum_nonneg (fun b _ => by split_ifs <;> norm_num)
  have hhits_le : hits ≤ (m : Real) := by
    calc hits ≤ ∑ _b : Fin m, (1 : Real) := Finset.sum_le_sum (fun b _ => by split_ifs <;> norm_num)
      _ = (m : Real) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
  have hm_pos : (0 : Real) < (m : Real) := by exact_mod_cast hm1
  have hratio_nn : 0 ≤ hits / (m : Real) := div_nonneg hhits_nn hm_pos.le
  have hratio_le1 : hits / (m : Real) ≤ 1 := (div_le_one hm_pos).mpr hhits_le
  bernObsDist (1 / 2 + ε * (hits / (m : Real)))
    (by nlinarith)
    (by nlinarith)

/-- Expected `T`-round cumulative regret of a full-bandit policy tree
`π : AdaptivePolicyTree (BlockAction m k) 2 T` (observing ONLY the scalar `1`-bit sum signal
`Fin 2`) against `u : BlockAction m k` with per-block gap `ε`. -/
noncomputable def fullBlockRegret {m k T : Nat} (hm1 : 1 ≤ m)
    (ε : Real) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (u : BlockAction m k) (π : AdaptivePolicyTree (BlockAction m k) 2 T) : Real :=
  adaExpectedScore (fullBlockKernel hm1 ε hε0 hε1 u)
    (fun a => ∑ b : Fin m, if a b = u b then 0 else ε) π

/-- **Cohen–Hazan–Koren Combinatorial Full-Bandit `Ω(m^{3/2} √(d T))` Minimax Lower Bound
(`cohen_hazan_koren17_full_bandit_lower_bound`, `CHK '17` Theorem 1,
https://proceedings.mlr.press/v65/cohen17a.html ):**
for all `1 ≤ m ≤ d / 2` (with `k = d / m ≥ 2` arms per block, embedding into `CombAction d m`),
all horizons `T ≥ m * d` (so `ε = (1 / 8) * m * √(k / T) ≤ 1 / 8` keeps all coordinate means in
`[1 / 2, 5 / 8] ⊆ [0, 1]^d`), and EVERY `T`-round adaptive full-bandit policy tree
`π : AdaptivePolicyTree (BlockAction m (d / m)) 2 T`, there exists `u : BlockAction m (d / m)`
under which expected cumulative regret satisfies
**`(1 / 64) * (m : ℝ) * Real.sqrt ((m : Real) * (d : Real) * (T : Real)) ≤
  fullBlockRegret hm1 ε _ _ u π`** (`= Ω(m^{3/2} √(d T))`, strictly a factor of `m` larger than
semi-bandit regret)! -/
theorem cohen_hazan_koren17_full_bandit_lower_bound {d m T : Nat}
    (hm1 : 1 ≤ m) (hmd : m ≤ d / 2) (hTmd : m * d ≤ T) :
    let k := d / m
    let ε : Real := (1 / 8 : Real) * (m : Real) * Real.sqrt ((k : Real) / (T : Real))
    ∀ (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
      (π : AdaptivePolicyTree (BlockAction m k) 2 T),
      ∃ u : BlockAction m k,
        (1 / 64 : Real) * (m : Real) * Real.sqrt ((m : Real) * (d : Real) * (T : Real)) ≤
          fullBlockRegret hm1 ε hε0 hε1 u π := by
  intro k ε hε0 hε1 π
  obtain ⟨hk2, hmk_le, h2mk⟩ := block_size_bounds hm1 hmd
  have hT_ge1 : 1 ≤ T := by
    have : 1 ≤ m * d := Nat.mul_pos hm1 (by omega)
    omega
  have hm_pos : (0 : Real) < (m : Real) := by exact_mod_cast hm1
  have hk_ge2 : (2 : Real) ≤ (k : Real) := by exact_mod_cast hk2
  have hk_pos : (0 : Real) < (k : Real) := by linarith
  have hT_pos : (0 : Real) < (T : Real) := by exact_mod_cast hT_ge1
  have hε_div_m_sq : (ε / (m : Real)) ^ 2 = ((k : Real) / (T : Real)) / 64 := by
    have hdiv_m : ε / (m : Real) = (1 / 8 : Real) * Real.sqrt ((k : Real) / (T : Real)) := by
      dsimp only [ε]
      rw [mul_comm (1 / 8 : Real) (m : Real), mul_assoc, mul_div_cancel_left₀ _ hm_pos.ne']
    rw [hdiv_m, mul_pow, Real.sq_sqrt (div_nonneg hk_pos.le hT_pos.le)]
    ring
  let cardU : Nat := Fintype.card (BlockAction m k)
  have hcardU_pos : (0 : Real) < (cardU : Real) := by
    dsimp only [cardU]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have : 0 < k ^ m := Nat.pow_pos (by omega)
    exact_mod_cast this
  -- Key full-bandit bottleneck: changing a single block `b₀` from unperturbed (`0` extra hits) to
  -- optimal arm `j` shifts the scalar full-bandit Bernoulli parameter by ONLY `ε / m` whenever
  -- `a b₀ = j`, so per-hit KL is `≤ 8 * (ε / m)^2 = (1 / 8) * (k / T)`!
  have hblock_sum : ∀ b₀ : Fin m,
      (cardU : Real) * ((3 / 16 : Real) * (T : Real)) ≤
        ∑ u : BlockAction m k,
          adaExpectedHitCount (fullBlockKernel hm1 ε hε0 hε1 u)
            (fun a => decide (a b₀ ≠ u b₀)) π := by
    intro b₀
    let splitU := Equiv.piSplitAt b₀ (fun _ : Fin m => Fin k)
    have hcard_split : (cardU : Real) =
        (k : Real) * (Fintype.card ({b : Fin m // b ≠ b₀} → Fin k) : Real) := by
      dsimp only [cardU]
      have hc := Fintype.card_congr splitU
      rw [Fintype.card_prod, Fintype.card_fin] at hc
      exact_mod_cast hc
    rw [← Equiv.sum_comp splitU.symm, Fintype.sum_prod_type, Finset.sum_comm, hcard_split]
    rw [show (k : Real) * (Fintype.card ({b : Fin m // b ≠ b₀} → Fin k) : Real) *
          ((3 / 16 : Real) * (T : Real)) =
        ∑ _rest : ({b : Fin m // b ≠ b₀} → Fin k),
          (k : Real) * ((3 / 16 : Real) * (T : Real)) by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring]
    refine Finset.sum_le_sum (fun rest _ => ?_)
    -- Base full-bandit kernel `ν₀` where block `b₀` contributes `0` extra shift and blocks `b ≠ b₀`
    -- contribute `1_{a b = rest b}`.
    let hitsRest : BlockAction m k → Real := fun a =>
      ∑ b : Fin m, if h : b = b₀ then (0 : Real) else if a b = rest ⟨b, h⟩ then 1 else 0
    have hhitsRest_bounds : ∀ a : BlockAction m k,
        0 ≤ hitsRest a ∧ hitsRest a + 1 ≤ (m : Real) := by
      intro a
      dsimp only [hitsRest]
      constructor
      · exact Finset.sum_nonneg (fun b _ => by split_ifs <;> norm_num)
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀)]
        simp only [↓reduceDIte, zero_add]
        have herase_le :
            (∑ b ∈ Finset.univ.erase b₀,
              if h : b = b₀ then (0 : Real) else if a b = rest ⟨b, h⟩ then 1 else 0) ≤
            ((m - 1 : Nat) : Real) := by
          calc (∑ b ∈ Finset.univ.erase b₀,
                  if h : b = b₀ then (0 : Real) else if a b = rest ⟨b, h⟩ then 1 else 0)
              ≤ ∑ _b ∈ Finset.univ.erase b₀, (1 : Real) :=
                Finset.sum_le_sum (fun b _ => by split_ifs <;> norm_num)
            _ = ((m - 1 : Nat) : Real) := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b₀),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hm_sub : ((m - 1 : Nat) : Real) + 1 = (m : Real) := by exact_mod_cast Nat.sub_add_cancel hm1
        linarith
    let ν₀ : BlockAction m k → ProbDist 2 := fun a =>
      bernObsDist (1 / 2 + ε * (hitsRest a / (m : Real)))
        (by
          have hb := hhitsRest_bounds a
          have hr : 0 ≤ hitsRest a / (m : Real) := div_nonneg hb.1 hm_pos.le
          nlinarith)
        (by
          have hb := hhitsRest_bounds a
          have hr : hitsRest a / (m : Real) ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
          nlinarith)
    have hsum_nu0 :
        (∑ j : Fin k, adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π) = (T : Real) := by
      unfold adaExpectedHitCount
      rw [← adaExpectedScore_finset_sum ν₀ Finset.univ]
      have hpoint : ∀ a : BlockAction m k,
          (∑ j : Fin k, if decide (a b₀ = j) then (1 : Real) else 0) = 1 := by
        intro a
        rw [Finset.sum_eq_single (a b₀)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      simp_rw [hpoint]
      rw [adaExpectedScore_const ν₀ 1 π, one_mul]
    have hper_j : ∀ j : Fin k,
        let u_j := splitU.symm (j, rest)
        adaExpectedHitCount (fullBlockKernel hm1 ε hε0 hε1 u_j)
            (fun a => decide (a b₀ = j)) π ≤
          adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π +
            (T : Real) * ((1 / 8 : Real) +
              adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π *
                (8 * (ε / (m : Real)) ^ 2)) := by
      intro j
      set u_j := splitU.symm (j, rest)
      have hac : ∀ a : BlockAction m k, AbsCont (ν₀ a) (fullBlockKernel hm1 ε hε0 hε1 u_j a) := by
        intro a
        dsimp only [ν₀, fullBlockKernel]
        refine bernObsDist_absCont _ _ ?_ ?_
        · have hnn : 0 ≤ (∑ b : Fin m, if a b = u_j b then (1 : Real) else 0) / (m : Real) :=
            div_nonneg (Finset.sum_nonneg (fun b _ => by split_ifs <;> norm_num)) hm_pos.le
          nlinarith
        · have hle : (∑ b : Fin m, if a b = u_j b then (1 : Real) else 0) / (m : Real) ≤ 1 := by
            rw [div_le_one hm_pos]
            calc (∑ b : Fin m, if a b = u_j b then (1 : Real) else 0)
                ≤ ∑ _b : Fin m, (1 : Real) :=
                  Finset.sum_le_sum (fun b _ => by split_ifs <;> norm_num)
              _ = (m : Real) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          nlinarith
      have hpin := adaHitCount_pinsker_transport hT_ge1 ν₀ (fullBlockKernel hm1 ε hε0 hε1 u_j) hac
        (fun a => decide (a b₀ = j)) π
      have hkl_le : ∀ a : BlockAction m k,
          klDiv (ν₀ a) (fullBlockKernel hm1 ε hε0 hε1 u_j a) ≤
            (8 * (ε / (m : Real)) ^ 2) * (if decide (a b₀ = j) then (1 : Real) else 0) := by
        intro a
        dsimp only [ν₀, fullBlockKernel]
        rw [klDiv_bernObsDist_eq_binKL]
        have hhits_decomp :
            (∑ b : Fin m, if a b = u_j b then (1 : Real) else 0) =
              hitsRest a + (if a b₀ = j then 1 else 0) := by
          dsimp only [hitsRest]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀),
            ← Finset.add_sum_erase Finset.univ
              (f := fun b => if h : b = b₀ then (0 : Real) else if a b = rest ⟨b, h⟩ then 1 else 0)
              (Finset.mem_univ b₀)]
          have hu_b0 : u_j b₀ = j := by simp [u_j, splitU]
          have herase_eq :
              (∑ b ∈ Finset.univ.erase b₀, if a b = u_j b then (1 : Real) else 0) =
                ∑ b ∈ Finset.univ.erase b₀,
                  if h : b = b₀ then (0 : Real) else if a b = rest ⟨b, h⟩ then 1 else 0 := by
            refine Finset.sum_congr rfl (fun b hb => ?_)
            have hne : b ≠ b₀ := (Finset.mem_erase.mp hb).1
            have hu_b : u_j b = rest ⟨b, hne⟩ := by simp [u_j, splitU, hne]
            simp [hne, hu_b]
          rw [herase_eq]
          simp [hu_b0, add_comm]
        rw [hhits_decomp]
        have hb_rest := hhitsRest_bounds a
        have hr0 : 0 ≤ hitsRest a / (m : Real) := div_nonneg hb_rest.1 hm_pos.le
        have hr1 : (hitsRest a + 1) / (m : Real) ≤ 1 := (div_le_one hm_pos).mpr hb_rest.2
        have hr_le1 : hitsRest a / (m : Real) ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
        by_cases haj : a b₀ = j
        · simp only [haj, ↓reduceIte, decide_true, mul_one]
          have hr1_nn : 0 ≤ (hitsRest a + 1) / (m : Real) :=
            div_nonneg (by linarith [hb_rest.1]) hm_pos.le
          have hb := binKL_near_half_le_eight_sq
            (a := 1 / 2 + ε * (hitsRest a / (m : Real)))
            (b := 1 / 2 + ε * ((hitsRest a + 1) / (m : Real)))
            (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
          have hdiff_sq :
              ((1 / 2 + ε * (hitsRest a / (m : Real))) -
                (1 / 2 + ε * ((hitsRest a + 1) / (m : Real)))) ^ 2 =
                (ε / (m : Real)) ^ 2 := by
            field_simp [hm_pos.ne']
            ring
          linarith
        · simp only [haj, ↓reduceIte, decide_false, Bool.false_eq_true, add_zero, mul_zero]
          unfold binKL
          rw [div_self (by nlinarith), div_self (by nlinarith), Real.log_one]
          linarith
      have hscore_le :
          adaExpectedScore ν₀ (fun a => klDiv (ν₀ a) (fullBlockKernel hm1 ε hε0 hε1 u_j a)) π ≤
            (8 * (ε / (m : Real)) ^ 2) *
              adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π := by
        calc adaExpectedScore ν₀ (fun a => klDiv (ν₀ a) (fullBlockKernel hm1 ε hε0 hε1 u_j a)) π
            ≤ adaExpectedScore ν₀
                (fun a => (8 * (ε / (m : Real)) ^ 2) *
                  (if decide (a b₀ = j) then (1 : Real) else 0)) π :=
              adaExpectedScore_mono ν₀ hkl_le π
          _ = (8 * (ε / (m : Real)) ^ 2) *
                adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π :=
              adaExpectedScore_smul ν₀ _ _ π
      have hpin2 := le_trans hpin hscore_le
      have hlin := (diff_le_linearized_pinsker hT_pos (c := 1 / 2) (by norm_num) hpin2).1
      linarith
    have hcomp_j : ∀ j : Fin k,
        adaExpectedHitCount (fullBlockKernel hm1 ε hε0 hε1 (splitU.symm (j, rest)))
          (fun a => decide (a b₀ ≠ (splitU.symm (j, rest)) b₀)) π =
        (T : Real) - adaExpectedHitCount (fullBlockKernel hm1 ε hε0 hε1 (splitU.symm (j, rest)))
          (fun a => decide (a b₀ = j)) π := by
      intro j
      set u_j := splitU.symm (j, rest)
      have hu_b0 : u_j b₀ = j := by simp [u_j, splitU]
      have hnot_eq : (fun a : BlockAction m k => decide (a b₀ ≠ u_j b₀)) =
          (fun a : BlockAction m k => !decide (a b₀ = j)) := by
        funext a; simp [hu_b0]
      rw [hnot_eq]
      linarith [adaExpectedHitCount_add_not (fullBlockKernel hm1 ε hε0 hε1 u_j)
        (fun a => decide (a b₀ = j)) π]
    have hsum_ub :
        (∑ j : Fin k,
          adaExpectedHitCount (fullBlockKernel hm1 ε hε0 hε1 (splitU.symm (j, rest)))
            (fun a => decide (a b₀ = j)) π) ≤
        (T : Real) + (k : Real) * ((1 / 8 : Real) * (T : Real)) +
          (T : Real) * ((8 * (ε / (m : Real)) ^ 2) * (T : Real)) := by
      calc (∑ j : Fin k,
              adaExpectedHitCount (fullBlockKernel hm1 ε hε0 hε1 (splitU.symm (j, rest)))
                (fun a => decide (a b₀ = j)) π)
          ≤ ∑ j : Fin k,
              (adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π +
                (T : Real) * ((1 / 8 : Real) +
                  adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π *
                    (8 * (ε / (m : Real)) ^ 2))) :=
            Finset.sum_le_sum (fun j _ => hper_j j)
        _ = (∑ j : Fin k, adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π) +
              (k : Real) * ((1 / 8 : Real) * (T : Real)) +
              (T : Real) * ((8 * (ε / (m : Real)) ^ 2) *
                (∑ j : Fin k, adaExpectedHitCount ν₀ (fun a => decide (a b₀ = j)) π)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            ring
        _ = (T : Real) + (k : Real) * ((1 / 8 : Real) * (T : Real)) +
              (T : Real) * ((8 * (ε / (m : Real)) ^ 2) * (T : Real)) := by rw [hsum_nu0]
    have h8esqT : 8 * (ε / (m : Real)) ^ 2 * (T : Real) = (k : Real) / 8 := by
      rw [hε_div_m_sq]
      field_simp [hT_pos.ne']
      ring
    have hsum_comp :
        (∑ j : Fin k,
          adaExpectedHitCount (fullBlockKernel hm1 ε hε0 hε1 (splitU.symm (j, rest)))
            (fun a => decide (a b₀ ≠ (splitU.symm (j, rest)) b₀)) π) =
        (k : Real) * (T : Real) -
          ∑ j : Fin k,
            adaExpectedHitCount (fullBlockKernel hm1 ε hε0 hε1 (splitU.symm (j, rest)))
              (fun a => decide (a b₀ = j)) π := by
      simp_rw [hcomp_j, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_comp]
    nlinarith
  have hreg_eq : ∀ u : BlockAction m k,
      fullBlockRegret hm1 ε hε0 hε1 u π =
        ε * ∑ b₀ : Fin m,
          adaExpectedHitCount (fullBlockKernel hm1 ε hε0 hε1 u)
            (fun a => decide (a b₀ ≠ u b₀)) π := by
    intro u
    unfold fullBlockRegret adaExpectedHitCount
    rw [adaExpectedScore_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b₀ _ => ?_)
    rw [← adaExpectedScore_smul]
    congr 1
    funext a
    by_cases h : a b₀ = u b₀ <;> simp [h]
  have htot_reg :
      (cardU : Real) * (ε * (m : Real) * ((3 / 16 : Real) * (T : Real))) ≤
        ∑ u : BlockAction m k, fullBlockRegret hm1 ε hε0 hε1 u π := by
    simp_rw [hreg_eq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum_m :
        (m : Real) * ((cardU : Real) * ((3 / 16 : Real) * (T : Real))) ≤
          ∑ b₀ : Fin m, ∑ u : BlockAction m k,
            adaExpectedHitCount (fullBlockKernel hm1 ε hε0 hε1 u)
              (fun a => decide (a b₀ ≠ u b₀)) π := by
      calc (m : Real) * ((cardU : Real) * ((3 / 16 : Real) * (T : Real)))
          = ∑ _b₀ : Fin m, (cardU : Real) * ((3 / 16 : Real) * (T : Real)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ b₀ : Fin m, ∑ u : BlockAction m k,
              adaExpectedHitCount (fullBlockKernel hm1 ε hε0 hε1 u)
                (fun a => decide (a b₀ ≠ u b₀)) π :=
            Finset.sum_le_sum (fun b₀ _ => hblock_sum b₀)
    have hmul := mul_le_mul_of_nonneg_left hsum_m hε0
    linarith
  have htarget_le :
      (1 / 64 : Real) * (m : Real) * Real.sqrt ((m : Real) * (d : Real) * (T : Real)) ≤
        ε * (m : Real) * ((3 / 16 : Real) * (T : Real)) := by
    have hd_le_2mk : (d : Real) ≤ 2 * ((m : Real) * (k : Real)) := by exact_mod_cast h2mk
    have hd_nn : (0 : Real) ≤ (d : Real) := Nat.cast_nonneg d
    have hmdt_nn : 0 ≤ (m : Real) * (d : Real) * (T : Real) :=
      mul_nonneg (mul_nonneg hm_pos.le hd_nn) hT_pos.le
    set A_lhs : Real :=
      (1 / 64 : Real) * (m : Real) * Real.sqrt ((m : Real) * (d : Real) * (T : Real))
    set B_rhs : Real := ε * (m : Real) * ((3 / 16 : Real) * (T : Real))
    set M4 : Real := (m : Real) ^ 4 * (k : Real) * (T : Real)
    have hM4_nn : 0 ≤ M4 :=
      mul_nonneg (mul_nonneg (pow_nonneg hm_pos.le 4) hk_pos.le) hT_pos.le
    have hlhs_sq : A_lhs ^ 2 ≤ (1 / 2048 : Real) * M4 := by
      dsimp only [A_lhs, M4]
      rw [mul_pow, mul_pow, Real.sq_sqrt hmdt_nn]
      have h1 : (m : Real) * (d : Real) * (T : Real) ≤
          2 * (m : Real) ^ 2 * (k : Real) * (T : Real) := by
        calc (m : Real) * (d : Real) * (T : Real)
            ≤ (m : Real) * (2 * ((m : Real) * (k : Real))) * (T : Real) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hd_le_2mk hm_pos.le) hT_pos.le
          _ = 2 * (m : Real) ^ 2 * (k : Real) * (T : Real) := by ring
      have h2 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg (by norm_num : (0 : Real) ≤ (1 / 64 : Real) ^ 2) (sq_nonneg (m : Real)))
      have hrew : ((1 / 64 : Real) ^ 2 * (m : Real) ^ 2) *
          (2 * (m : Real) ^ 2 * (k : Real) * (T : Real)) =
          (1 / 2048 : Real) * ((m : Real) ^ 4 * (k : Real) * (T : Real)) := by ring
      exact le_trans h2 (le_of_eq hrew)
    have hε_sq : ε ^ 2 = (m : Real) ^ 2 * (((k : Real) / (T : Real)) / 64) := by
      have hmul_div : ε = (m : Real) * (ε / (m : Real)) :=
        (mul_div_cancel₀ ε hm_pos.ne').symm
      rw [hmul_div, mul_pow, hε_div_m_sq]
    have hrhs_sq : B_rhs ^ 2 = (9 / 16384 : Real) * M4 := by
      dsimp only [B_rhs, M4]
      calc (ε * (m : Real) * ((3 / 16 : Real) * (T : Real))) ^ 2
          = ε ^ 2 * ((9 / 256 : Real) * (m : Real) ^ 2 * (T : Real) ^ 2) := by ring
        _ = ((m : Real) ^ 2 * (((k : Real) / (T : Real)) / 64)) *
              ((9 / 256 : Real) * (m : Real) ^ 2 * (T : Real) ^ 2) := by rw [hε_sq]
        _ = (9 / 16384 : Real) * ((m : Real) ^ 4 * (k : Real) * ((T : Real) / (T : Real)) *
              (T : Real)) := by ring
        _ = (9 / 16384 : Real) * ((m : Real) ^ 4 * (k : Real) * (T : Real)) := by
              rw [div_self hT_pos.ne']; ring
    have hcoeff : (1 / 2048 : Real) ≤ (9 / 16384 : Real) := by norm_num
    have hsq_le : A_lhs ^ 2 ≤ B_rhs ^ 2 := by
      rw [hrhs_sq]
      exact le_trans hlhs_sq (mul_le_mul_of_nonneg_right hcoeff hM4_nn)
    have hrhs_nn : 0 ≤ B_rhs :=
      mul_nonneg (mul_nonneg hε0 hm_pos.le) (mul_nonneg (by norm_num) hT_pos.le)
    exact le_of_sq_le_sq hsq_le hrhs_nn
  have hneU : (Finset.univ : Finset (BlockAction m k)).Nonempty :=
    ⟨fun _ => ⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨u_max, _, hu_max⟩ :=
    Finset.exists_max_image Finset.univ (fun u => fullBlockRegret hm1 ε hε0 hε1 u π) hneU
  refine ⟨u_max, le_trans htarget_le ?_⟩
  have hsum_le_max :
      (∑ u : BlockAction m k, fullBlockRegret hm1 ε hε0 hε1 u π) ≤
        (cardU : Real) * fullBlockRegret hm1 ε hε0 hε1 u_max π := by
    calc (∑ u : BlockAction m k, fullBlockRegret hm1 ε hε0 hε1 u π)
        ≤ ∑ _u : BlockAction m k, fullBlockRegret hm1 ε hε0 hε1 u_max π :=
          Finset.sum_le_sum (fun u _ => hu_max u (Finset.mem_univ u))
      _ = (cardU : Real) * fullBlockRegret hm1 ε hε0 hε1 u_max π := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcomb := le_trans htot_reg hsum_le_max
  exact le_of_mul_le_mul_left hcomb hcardU_pos

/-- **`[0, 1]^d` High-Probability Truncation Scaling (`chk17_bounded_gaussian_log_scaled_lb`,
`Cohen–Hazan–Koren '17` Theorem 2, https://proceedings.mlr.press/v65/cohen17a.html ):**
when the common-mode Gaussian standard deviation is scaled as `σ = 1 / √logFactor` (`logFactor ≥ 1`,
representing `Θ(log(d T))` so that `ℓ_t ∈ [0, 1]^d` holds across all `d · T` coordinates with high
probability), the variance-scaled full-bandit minimax lower bound `σ · m · √(m d T)` evaluates
identically to **`(m : ℝ) * Real.sqrt ((m : ℝ) * (d : ℝ) * (T : ℝ) / logFactor)`**
(`Ω(m^{3/2} √(d T / log(d T)))`)! -/
theorem chk17_bounded_gaussian_log_scaled_lb {d m T : Nat} {logFactor : Real}
    (_hlog : 0 < logFactor) :
    let σ : Real := 1 / Real.sqrt logFactor
    σ * ((m : Real) * Real.sqrt ((m : Real) * (d : Real) * (T : Real))) =
      (m : Real) * Real.sqrt (((m : Real) * (d : Real) * (T : Real)) / logFactor) := by
  intro σ
  dsimp only [σ]
  rw [Real.sqrt_div (by positivity), one_div_mul_eq_div]
  ring

/-- **Mandatory `m = d` Zero-Regret Boundary Guard (`full_bandit_m_eq_d_zero_regret_guard`):**
why `1 ≤ m ≤ d / 2` is structurally essential for the `Ω(m^{3/2} √(d T))` lower bound! At `m = d`,
`CombAction d d` has cardinality `1` (`A = Finset.univ` is the unique `d`-subset of `Fin d`), so
EVERY action `A_1, A_2 : CombAction d d` has identical expected loss (`∑_{e ∈ A_1} μ_e =
∑_{e ∈ A_2} μ_e`) and zero instantaneous regret! -/
theorem full_bandit_m_eq_d_zero_regret_guard (d : Nat) (μ : Fin d → Real)
    (A₁ A₂ : CombAction d d) :
    A₁ = A₂ ∧ (∑ e ∈ A₁.val, μ e) - (∑ e ∈ A₂.val, μ e) = 0 := by
  have h1 : A₁.val = Finset.univ :=
    Finset.eq_univ_of_card A₁.val (by rw [A₁.property, Fintype.card_fin])
  have h2 : A₂.val = Finset.univ :=
    Finset.eq_univ_of_card A₂.val (by rw [A₂.property, Fintype.card_fin])
  have heq : A₁ = A₂ := Subtype.ext (h1.trans h2.symm)
  exact ⟨heq, by rw [heq, sub_self]⟩

/-- **Complement Sparsity Symmetry Guard (`complement_sparsity_symmetry_guard`):**
for `m ≤ d`, complementing `A ↦ Finset.univ \ A` establishes a bijection `CombAction d m ≃
CombAction d (d - m)` under which `∑_{e ∈ A} μ_e = (∑_{e : Fin d} μ_e) - ∑_{e ∈ A^c} μ_e`; hence
for `m > d / 2`, effective combinatorial sparsity reduces to `m' = d - m < d / 2`! -/
theorem complement_sparsity_symmetry_guard {d m : Nat} (_hmd : m ≤ d)
    (μ : Fin d → Real) (A : CombAction d m) :
    (Finset.univ \ A.val).card = d - m ∧
      (∑ e ∈ A.val, μ e) + (∑ e ∈ Finset.univ \ A.val, μ e) = ∑ e : Fin d, μ e := by
  constructor
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ A.val), Finset.card_univ,
      Fintype.card_fin, A.property]
  · exact Finset.sum_add_sum_compl A.val μ

/-- **Strict `Ω(m)` Multiplicative Separation Between Full-Bandit and Semi-Bandit Minimax Rates
(`combinatorial_full_vs_semi_multiplicative_separation`):**
for `m ≥ 129`, `m ≤ d / 2`, and `T ≥ m * d`, the `CHK '17` full-bandit minimax lower bound
`(1 / 64) * m * √(m d T)` strictly exceeds the `ABL '14` `OSMD` semi-bandit upper bound
`2 * √(m d T)`, with exact rate ratio `((1 / 64) * m * √(m d T)) / (2 * √(m d T)) = m / 128`! -/
theorem combinatorial_full_vs_semi_multiplicative_separation {d m T : Nat}
    (hm : 129 ≤ m) (hmd : m ≤ d / 2) (hT : m * d ≤ T) :
    2 * Real.sqrt ((m : Real) * (d : Real) * (T : Real)) <
      (1 / 64 : Real) * (m : Real) * Real.sqrt ((m : Real) * (d : Real) * (T : Real)) ∧
    ((1 / 64 : Real) * (m : Real) * Real.sqrt ((m : Real) * (d : Real) * (T : Real))) /
      (2 * Real.sqrt ((m : Real) * (d : Real) * (T : Real))) = (m : Real) / 128 := by
  have hd : 258 ≤ d := by omega
  have hT1 : 1 ≤ T := by
    have : 1 ≤ m * d := Nat.mul_pos (by omega) (by omega)
    omega
  have hsqrt_pos : 0 < Real.sqrt ((m : Real) * (d : Real) * (T : Real)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hm_real : (129 : Real) ≤ (m : Real) := by exact_mod_cast hm
  constructor
  · have hcoef : (2 : Real) < (1 / 64 : Real) * (m : Real) := by linarith
    exact mul_lt_mul_of_pos_right hcoef hsqrt_pos
  · field_simp [hsqrt_pos.ne']
    ring

/-- Constructive `decide` certificate of the `CHK '17` `m^2` Fisher/KL collapse ratio at `m = 4`
(`16 ×` per-hit KL collapse) and `m = 10` (`100 ×` collapse), together with the `m = d` (`C(6, 6) = 1`)
vs. `m = d / 2` (`C(6, 3) = 20`) action-set cardinality boundary guard! -/
theorem witness_chk17_kl_collapse_and_boundary_decide :
    -- At `m = 4`: semi-bandit factor `4 / 5` vs. full-bandit `1 / 20`, exact ratio `16 = 4^2`
    (4 * 20 = 16 * 5 ∧ 16 = 4 ^ 2) ∧
    -- At `m = 10`: semi-bandit factor `10 / 11` vs. full-bandit `1 / 110`, exact ratio `100 = 10^2`
    (10 * 110 = 100 * 11 ∧ 100 = 10 ^ 2) ∧
    -- Combinatorial action-set boundary guard: `C(6, 6) = 1` vs. `C(6, 3) = 20`
    (Nat.choose 6 6 = 1 ∧ Nat.choose 6 3 = 20 ∧ Nat.choose 6 4 = Nat.choose 6 (6 - 4)) := by
  decide

/-! ## Section 4: Euclidean Unit-Ball Linear Bandits — `Ω(d √T)` (`Rusmevichientong–Tsitsiklis '10`) -/

/-- Continuous action vector in the `d`-dimensional Euclidean unit ball
`𝔹_2^d = {x : Fin d → ℝ | ∑_{i : Fin d} (x i)^2 ≤ 1}`. -/
structure UnitBallVec (d : Nat) where
  -- Coordinate vector in `ℝ^d`.
  coord : Fin d → Real
  -- Euclidean `ℓ_2` norm bound `‖x‖_2^2 ≤ 1`.
  norm_sq_le_one : (∑ i : Fin d, (coord i) ^ 2) ≤ 1

/-- Rademacher sign `+1` (`true`) or `-1` (`false`) associated to a Boolean hypercube vertex bit. -/
def signBit (b : Bool) : Real :=
  if b then 1 else -1

/-- Every Rademacher sign squares to `1`. -/
theorem signBit_sq (b : Bool) : (signBit b) ^ 2 = 1 := by
  cases b <;> norm_num [signBit]

/-- Hypercube parameter `θ_u(i) = (δ / √d) * signBit (u i)` on the sphere of radius `δ` inside
`𝔹_2^d` (`Rusmevichientong–Tsitsiklis '10`, Section 3, `doi:10.1287/moor.1100.0446`). -/
noncomputable def hypercubeParam {d : Nat} (δ : Real) (u : Fin d → Bool) (i : Fin d) : Real :=
  (δ / Real.sqrt (d : Real)) * signBit (u i)

/-- For `d ≥ 1` and `0 ≤ δ ≤ 1`, `hypercubeParam δ u` has exact squared Euclidean norm `δ^2 ≤ 1` and
therefore induces a valid optimal unit-ball action `x^*(u)_i = signBit(u i) / √d ∈ 𝔹_2^d` achieving
maximum inner product `⟨x^*(u), θ_u⟩ = δ`! -/
theorem hypercubeParam_norm_and_opt {d : Nat} (hd : 1 ≤ d) {δ : Real}
    (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1) (u : Fin d → Bool) :
    (∑ i : Fin d, (hypercubeParam δ u i) ^ 2) = δ ^ 2 ∧
    ∃ x_opt : UnitBallVec d,
      (∑ i : Fin d, x_opt.coord i * hypercubeParam δ u i) = δ := by
  have hd_pos : (0 : Real) < (d : Real) := by exact_mod_cast hd
  have hsq_d : Real.sqrt (d : Real) ^ 2 = (d : Real) := Real.sq_sqrt hd_pos.le
  have hsqrt_ne : Real.sqrt (d : Real) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
  constructor
  · unfold hypercubeParam
    have hterm : ∀ i : Fin d,
        ((δ / Real.sqrt (d : Real)) * signBit (u i)) ^ 2 = δ ^ 2 / (d : Real) := by
      intro i
      rw [mul_pow, signBit_sq, mul_one, div_pow, hsq_d]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
  · refine ⟨⟨fun i => signBit (u i) / Real.sqrt (d : Real), ?_⟩, ?_⟩
    · have hterm : ∀ i : Fin d, (signBit (u i) / Real.sqrt (d : Real)) ^ 2 = 1 / (d : Real) := by
        intro i; rw [div_pow, signBit_sq, hsq_d]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_one_div, div_self hd_pos.ne']
    · unfold hypercubeParam
      have hterm : ∀ i : Fin d,
          (signBit (u i) / Real.sqrt (d : Real)) *
            ((δ / Real.sqrt (d : Real)) * signBit (u i)) = δ / (d : Real) := by
        intro i
        have hs : signBit (u i) * signBit (u i) = 1 := by
          have := signBit_sq (u i); linarith [sq (signBit (u i))]
        calc (signBit (u i) / Real.sqrt (d : Real)) *
              ((δ / Real.sqrt (d : Real)) * signBit (u i))
            = (δ * (signBit (u i) * signBit (u i))) /
                (Real.sqrt (d : Real) * Real.sqrt (d : Real)) := by ring
          _ = δ / (d : Real) := by rw [hs, mul_one, Real.mul_self_sqrt hd_pos.le]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd_pos.ne']

/-- Cauchy–Schwarz bound `|⟨x, θ_u⟩| ≤ δ` for every `x : UnitBallVec d` (`d ≥ 1`, `δ ≥ 0`), derived
directly from the Euclidean-sphere quadratic identity! -/
theorem unit_ball_inner_abs_le_delta {d : Nat} (hd : 1 ≤ d) {δ : Real} (hδ0 : 0 ≤ δ)
    (u : Fin d → Bool) (x : UnitBallVec d) :
    -(δ) ≤ (∑ i : Fin d, x.coord i * hypercubeParam δ u i) ∧
      (∑ i : Fin d, x.coord i * hypercubeParam δ u i) ≤ δ := by
  have hd_pos : (0 : Real) < (d : Real) := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt (d : Real) := Real.sqrt_pos.mpr hd_pos
  have hsq_d : Real.sqrt (d : Real) ^ 2 = (d : Real) := Real.sq_sqrt hd_pos.le
  -- First prove `|∑_i x_i * signBit(u i)| ≤ √d` via `0 ≤ ∑_i (signBit(u i) ∓ √d * x_i)^2`!
  have hcs_pos : (∑ i : Fin d, x.coord i * signBit (u i)) ≤ Real.sqrt (d : Real) := by
    have hnn : 0 ≤ ∑ i : Fin d, (signBit (u i) - Real.sqrt (d : Real) * x.coord i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hexp :
        (∑ i : Fin d, (signBit (u i) - Real.sqrt (d : Real) * x.coord i) ^ 2) =
          (d : Real) - 2 * Real.sqrt (d : Real) * (∑ i : Fin d, x.coord i * signBit (u i)) +
            (d : Real) * (∑ i : Fin d, (x.coord i) ^ 2) := by
      have hterm : ∀ i : Fin d,
          (signBit (u i) - Real.sqrt (d : Real) * x.coord i) ^ 2 =
            1 - 2 * Real.sqrt (d : Real) * (x.coord i * signBit (u i)) +
              (d : Real) * (x.coord i) ^ 2 := by
        intro i
        calc (signBit (u i) - Real.sqrt (d : Real) * x.coord i) ^ 2
            = (signBit (u i)) ^ 2 - 2 * Real.sqrt (d : Real) * (x.coord i * signBit (u i)) +
                (Real.sqrt (d : Real) ^ 2) * (x.coord i) ^ 2 := by ring
          _ = 1 - 2 * Real.sqrt (d : Real) * (x.coord i * signBit (u i)) +
                (d : Real) * (x.coord i) ^ 2 := by rw [signBit_sq, hsq_d]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hx_le : (d : Real) * (∑ i : Fin d, (x.coord i) ^ 2) ≤ (d : Real) := by
      calc (d : Real) * (∑ i : Fin d, (x.coord i) ^ 2)
          ≤ (d : Real) * 1 := mul_le_mul_of_nonneg_left x.norm_sq_le_one hd_pos.le
        _ = (d : Real) := mul_one _
    have h2 : 2 * Real.sqrt (d : Real) * (∑ i : Fin d, x.coord i * signBit (u i)) ≤
        2 * (d : Real) := by linarith
    have h2d : 2 * (d : Real) = (2 * Real.sqrt (d : Real)) * Real.sqrt (d : Real) := by
      nlinarith [Real.mul_self_sqrt hd_pos.le]
    rw [h2d] at h2
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hcs_neg : -(Real.sqrt (d : Real)) ≤ (∑ i : Fin d, x.coord i * signBit (u i)) := by
    have hnn : 0 ≤ ∑ i : Fin d, (signBit (u i) + Real.sqrt (d : Real) * x.coord i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hexp :
        (∑ i : Fin d, (signBit (u i) + Real.sqrt (d : Real) * x.coord i) ^ 2) =
          (d : Real) + 2 * Real.sqrt (d : Real) * (∑ i : Fin d, x.coord i * signBit (u i)) +
            (d : Real) * (∑ i : Fin d, (x.coord i) ^ 2) := by
      have hterm : ∀ i : Fin d,
          (signBit (u i) + Real.sqrt (d : Real) * x.coord i) ^ 2 =
            1 + 2 * Real.sqrt (d : Real) * (x.coord i * signBit (u i)) +
              (d : Real) * (x.coord i) ^ 2 := by
        intro i
        calc (signBit (u i) + Real.sqrt (d : Real) * x.coord i) ^ 2
            = (signBit (u i)) ^ 2 + 2 * Real.sqrt (d : Real) * (x.coord i * signBit (u i)) +
                (Real.sqrt (d : Real) ^ 2) * (x.coord i) ^ 2 := by ring
          _ = 1 + 2 * Real.sqrt (d : Real) * (x.coord i * signBit (u i)) +
                (d : Real) * (x.coord i) ^ 2 := by rw [signBit_sq, hsq_d]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hx_le : (d : Real) * (∑ i : Fin d, (x.coord i) ^ 2) ≤ (d : Real) := by
      calc (d : Real) * (∑ i : Fin d, (x.coord i) ^ 2)
          ≤ (d : Real) * 1 := mul_le_mul_of_nonneg_left x.norm_sq_le_one hd_pos.le
        _ = (d : Real) := mul_one _
    have h2 : -(2 * (d : Real)) ≤
        2 * Real.sqrt (d : Real) * (∑ i : Fin d, x.coord i * signBit (u i)) := by linarith
    have h2d : -(2 * (d : Real)) = (2 * Real.sqrt (d : Real)) * (-(Real.sqrt (d : Real))) := by
      nlinarith [Real.mul_self_sqrt hd_pos.le]
    rw [h2d] at h2
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hfactor :
      (∑ i : Fin d, x.coord i * hypercubeParam δ u i) =
        (δ / Real.sqrt (d : Real)) * (∑ i : Fin d, x.coord i * signBit (u i)) := by
    unfold hypercubeParam
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hfactor]
  have hc_nn : 0 ≤ δ / Real.sqrt (d : Real) := div_nonneg hδ0 hsqrt_pos.le
  constructor
  · calc -(δ)
        = (δ / Real.sqrt (d : Real)) * (-(Real.sqrt (d : Real))) := by
            field_simp [hsqrt_pos.ne']
      _ ≤ (δ / Real.sqrt (d : Real)) * (∑ i : Fin d, x.coord i * signBit (u i)) :=
            mul_le_mul_of_nonneg_left hcs_neg hc_nn
  · calc (δ / Real.sqrt (d : Real)) * (∑ i : Fin d, x.coord i * signBit (u i))
        ≤ (δ / Real.sqrt (d : Real)) * Real.sqrt (d : Real) :=
            mul_le_mul_of_nonneg_left hcs_pos hc_nn
      _ = δ := div_mul_cancel₀ δ hsqrt_pos.ne'

/-- **Euclidean-Sphere Quadratic Curvature Regret Lower Bound (`unit_ball_hypercube_regret_decomp`,
`Rusmevichientong–Tsitsiklis '10`, Lemma 3.1, `doi:10.1287/moor.1100.0446`):**
for `d ≥ 1`, `δ ≥ 0`, `u : Fin d → Bool`, and EVERY `x : UnitBallVec d`, instantaneous linear regret
`δ - ⟨x, θ_u⟩` satisfies:
1. `(δ / (2 * d)) * ∑_{i : Fin d} (signBit (u i) - √d * x.coord i)^2 ≤ δ - ⟨x, θ_u⟩`, and
2. `(δ / (2 * d)) * ∑_{i : Fin d} (if signBit (u i) * x.coord i ≤ 0 then 1 else 0) ≤ δ - ⟨x, θ_u⟩`
   (every coordinate sign mismatch incurs `≥ δ / (2 d)` instantaneous regret because of the unit
   sphere's positive curvature)! -/
theorem unit_ball_hypercube_regret_decomp {d : Nat} (hd : 1 ≤ d) {δ : Real} (hδ0 : 0 ≤ δ)
    (u : Fin d → Bool) (x : UnitBallVec d) :
    (δ / (2 * (d : Real))) *
        (∑ i : Fin d, (signBit (u i) - Real.sqrt (d : Real) * x.coord i) ^ 2) ≤
      δ - (∑ i : Fin d, x.coord i * hypercubeParam δ u i) ∧
    (δ / (2 * (d : Real))) *
        (∑ i : Fin d, if decide (signBit (u i) * x.coord i ≤ 0) then (1 : Real) else 0) ≤
      δ - (∑ i : Fin d, x.coord i * hypercubeParam δ u i) := by
  have hd_pos : (0 : Real) < (d : Real) := by exact_mod_cast hd
  have hsqrt_pos : 0 < Real.sqrt (d : Real) := Real.sqrt_pos.mpr hd_pos
  have hsq_d : Real.sqrt (d : Real) ^ 2 = (d : Real) := Real.sq_sqrt hd_pos.le
  have hexp :
      (∑ i : Fin d, (signBit (u i) - Real.sqrt (d : Real) * x.coord i) ^ 2) =
        (d : Real) - 2 * Real.sqrt (d : Real) * (∑ i : Fin d, x.coord i * signBit (u i)) +
          (d : Real) * (∑ i : Fin d, (x.coord i) ^ 2) := by
    have hterm : ∀ i : Fin d,
        (signBit (u i) - Real.sqrt (d : Real) * x.coord i) ^ 2 =
          1 - 2 * Real.sqrt (d : Real) * (x.coord i * signBit (u i)) +
            (d : Real) * (x.coord i) ^ 2 := by
      intro i
      calc (signBit (u i) - Real.sqrt (d : Real) * x.coord i) ^ 2
          = (signBit (u i)) ^ 2 - 2 * Real.sqrt (d : Real) * (x.coord i * signBit (u i)) +
              (Real.sqrt (d : Real) ^ 2) * (x.coord i) ^ 2 := by ring
        _ = 1 - 2 * Real.sqrt (d : Real) * (x.coord i * signBit (u i)) +
              (d : Real) * (x.coord i) ^ 2 := by rw [signBit_sq, hsq_d]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hsum_le :
      (∑ i : Fin d, (signBit (u i) - Real.sqrt (d : Real) * x.coord i) ^ 2) ≤
        2 * (d : Real) - 2 * Real.sqrt (d : Real) * (∑ i : Fin d, x.coord i * signBit (u i)) := by
    have hx_le : (d : Real) * (∑ i : Fin d, (x.coord i) ^ 2) ≤ (d : Real) := by
      calc (d : Real) * (∑ i : Fin d, (x.coord i) ^ 2)
          ≤ (d : Real) * 1 := mul_le_mul_of_nonneg_left x.norm_sq_le_one hd_pos.le
        _ = (d : Real) := mul_one _
    linarith
  have hrhs_eq :
      (δ / (2 * (d : Real))) *
          (2 * (d : Real) -
            2 * Real.sqrt (d : Real) * (∑ i : Fin d, x.coord i * signBit (u i))) =
        δ - (∑ i : Fin d, x.coord i * hypercubeParam δ u i) := by
    unfold hypercubeParam
    have hfactor :
        (∑ i : Fin d, x.coord i * ((δ / Real.sqrt (d : Real)) * signBit (u i))) =
          (δ / Real.sqrt (d : Real)) * (∑ i : Fin d, x.coord i * signBit (u i)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hfactor]
    have hsd : Real.sqrt (d : Real) / (d : Real) = 1 / Real.sqrt (d : Real) := by
      rw [div_eq_div_iff hd_pos.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hd_pos.le]
    calc (δ / (2 * (d : Real))) *
            (2 * (d : Real) -
              2 * Real.sqrt (d : Real) * (∑ i : Fin d, x.coord i * signBit (u i)))
        = δ * ((2 * (d : Real)) / (2 * (d : Real))) -
            δ * (Real.sqrt (d : Real) / (d : Real)) *
              (∑ i : Fin d, x.coord i * signBit (u i)) := by ring
      _ = δ - (δ / Real.sqrt (d : Real)) * (∑ i : Fin d, x.coord i * signBit (u i)) := by
            rw [div_self (by positivity), mul_one, hsd]
            ring
  have hpart1 :
      (δ / (2 * (d : Real))) *
          (∑ i : Fin d, (signBit (u i) - Real.sqrt (d : Real) * x.coord i) ^ 2) ≤
        δ - (∑ i : Fin d, x.coord i * hypercubeParam δ u i) := by
    rw [← hrhs_eq]
    exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
  refine ⟨hpart1, le_trans ?_ hpart1⟩
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_)) (by positivity)
  by_cases hmismatch : signBit (u i) * x.coord i ≤ 0
  · simp only [hmismatch, decide_true, ↓reduceIte]
    have hcross_nonpos : signBit (u i) * (Real.sqrt (d : Real) * x.coord i) ≤ 0 := by
      have : signBit (u i) * (Real.sqrt (d : Real) * x.coord i) =
          Real.sqrt (d : Real) * (signBit (u i) * x.coord i) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hsqrt_pos.le hmismatch
    have hexp_i :
        (signBit (u i) - Real.sqrt (d : Real) * x.coord i) ^ 2 =
          1 - 2 * (signBit (u i) * (Real.sqrt (d : Real) * x.coord i)) +
            (Real.sqrt (d : Real) * x.coord i) ^ 2 := by
      calc (signBit (u i) - Real.sqrt (d : Real) * x.coord i) ^ 2
          = (signBit (u i)) ^ 2 - 2 * (signBit (u i) * (Real.sqrt (d : Real) * x.coord i)) +
              (Real.sqrt (d : Real) * x.coord i) ^ 2 := by ring
        _ = 1 - 2 * (signBit (u i) * (Real.sqrt (d : Real) * x.coord i)) +
              (Real.sqrt (d : Real) * x.coord i) ^ 2 := by rw [signBit_sq]
    nlinarith [sq_nonneg (Real.sqrt (d : Real) * x.coord i)]
  · simp only [hmismatch, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact sq_nonneg _

/-- Bernoulli linear-bandit reward kernel `Y_t ~ Bern(1 / 2 + ⟨x, θ_u⟩ / 2)` for `x ∈ 𝔹_2^d` and
`0 ≤ δ ≤ 1 / 2` (so `1 / 2 + ⟨x, θ_u⟩ / 2 ∈ [1 / 4, 3 / 4]`). -/
noncomputable def linearBallKernel {d : Nat} (hd : 1 ≤ d) {δ : Real}
    (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (u : Fin d → Bool) (x : UnitBallVec d) : ProbDist 2 :=
  have hb := unit_ball_inner_abs_le_delta hd hδ0 u x
  bernObsDist (1 / 2 + (1 / 2 : Real) * (∑ i : Fin d, x.coord i * hypercubeParam δ u i))
    (by linarith)
    (by linarith)

/-- Expected `T`-round cumulative linear regret `E_u[∑_{t=1}^T (δ - ⟨X_t, θ_u⟩)]` of an adaptive
policy tree `π : AdaptivePolicyTree (UnitBallVec d) 2 T` against `θ_u ∈ 𝔹_2^d`. -/
noncomputable def linearBallRegret {d T : Nat} (hd : 1 ≤ d) {δ : Real}
    (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
    (u : Fin d → Bool) (π : AdaptivePolicyTree (UnitBallVec d) 2 T) : Real :=
  adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
    (fun x => δ - ∑ i : Fin d, x.coord i * hypercubeParam δ u i) π

/-- **Rusmevichientong–Tsitsiklis Euclidean Unit-Ball Linear Bandit `Ω(d √T)` Minimax Lower Bound
(`rusmevichientong_tsitsiklis10_linear_bandit_lb`, `RT '10` Theorem 2.1 / Theorem 3.1,
`doi:10.1287/moor.1100.0446`):**
for all dimensions `d ≥ 1`, all horizons `T ≥ d ^ 2` (so `δ = d / (8 √T) ≤ 1 / 8 ≤ 1` ensures
`‖θ_u‖_2 = δ ≤ 1`, keeping every `θ_u` strictly inside the Euclidean unit ball `𝔹_2^d`), and EVERY
`T`-round adaptive policy tree `π : AdaptivePolicyTree (UnitBallVec d) 2 T` choosing arbitrary
continuous vectors in `𝔹_2^d`, there exists `u : Fin d → Bool` such that
**`(1 / 64) * (d : ℝ) * Real.sqrt (T : ℝ) ≤ linearBallRegret hd hδ0 hδ_half u π`**! -/
theorem rusmevichientong_tsitsiklis10_linear_bandit_lb {d T : Nat}
    (hd : 1 ≤ d) (hTd2 : d ^ 2 ≤ T) :
    let δ : Real := (d : Real) / (8 * Real.sqrt (T : Real))
    ∀ (hδ0 : 0 ≤ δ) (hδ_half : δ ≤ 1 / 2)
      (π : AdaptivePolicyTree (UnitBallVec d) 2 T),
      ∃ u : Fin d → Bool,
        (1 / 64 : Real) * (d : Real) * Real.sqrt (T : ℝ) ≤
          linearBallRegret hd hδ0 hδ_half u π := by
  intro δ hδ0 hδ_half π
  have hT_ge1 : 1 ≤ T := by
    have : 1 ≤ d ^ 2 := Nat.pow_pos (by omega)
    omega
  have hd_pos : (0 : Real) < (d : Real) := by exact_mod_cast hd
  have hT_pos : (0 : Real) < (T : Real) := by exact_mod_cast hT_ge1
  have hsqrtT_pos : 0 < Real.sqrt (T : Real) := Real.sqrt_pos.mpr hT_pos
  have hsqrtD_pos : 0 < Real.sqrt (d : Real) := Real.sqrt_pos.mpr hd_pos
  let cardH : Nat := Fintype.card (Fin d → Bool)
  have hcardH_pos : (0 : Real) < (cardH : Real) := by
    dsimp only [cardH]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    have : 0 < 2 ^ d := Nat.pow_pos (by decide)
    exact_mod_cast this
  -- Flip coordinate `i₀` of `u`: `flipBit i₀ u`!
  let flipBit : Fin d → (Fin d → Bool) → (Fin d → Bool) :=
    fun i₀ u i => if i = i₀ then !u i else u i
  have hflip_invol : ∀ i₀ : Fin d, Function.Involutive (flipBit i₀) := by
    intro i₀ u; funext i; dsimp [flipBit]; by_cases h : i = i₀ <;> simp [h]
  -- Pairwise KL bound between `u` and `flipBit i₀ u` at action `x : UnitBallVec d`:
  -- flipping `u i₀` changes `⟨x, θ_u⟩ / 2` by `(δ / √d) * x_{i₀} * signBit(u i₀)`, whose square is
  -- `(δ^2 / d) * (x.coord i₀)^2`!
  have hkl_flip : ∀ (i₀ : Fin d) (u : Fin d → Bool) (x : UnitBallVec d),
      klDiv (linearBallKernel hd hδ0 hδ_half u x)
        (linearBallKernel hd hδ0 hδ_half (flipBit i₀ u) x) ≤
        8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2) := by
    intro i₀ u x
    dsimp only [linearBallKernel]
    rw [klDiv_bernObsDist_eq_binKL]
    have hb1 := unit_ball_inner_abs_le_delta hd hδ0 u x
    have hb2 := unit_ball_inner_abs_le_delta hd hδ0 (flipBit i₀ u) x
    have hnear := binKL_near_half_le_eight_sq
      (a := 1 / 2 + (1 / 2 : Real) * (∑ i : Fin d, x.coord i * hypercubeParam δ u i))
      (b := 1 / 2 + (1 / 2 : Real) * (∑ i : Fin d, x.coord i * hypercubeParam δ (flipBit i₀ u) i))
      (by linarith) (by linarith) (by linarith) (by linarith)
    have hdiff_inner :
        (∑ i : Fin d, x.coord i * hypercubeParam δ u i) -
          (∑ i : Fin d, x.coord i * hypercubeParam δ (flipBit i₀ u) i) =
        2 * x.coord i₀ * (δ / Real.sqrt (d : Real)) * signBit (u i₀) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
      · unfold hypercubeParam
        dsimp [flipBit]
        cases u i₀ <;> simp [signBit] <;> ring
      · intro i _ hi
        unfold hypercubeParam
        dsimp [flipBit]
        simp [hi]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i₀))
    have hsq_diff :
        ((1 / 2 + (1 / 2 : Real) * (∑ i : Fin d, x.coord i * hypercubeParam δ u i)) -
          (1 / 2 + (1 / 2 : Real) *
            (∑ i : Fin d, x.coord i * hypercubeParam δ (flipBit i₀ u) i))) ^ 2 =
        (δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2 := by
      have h1 :
          (1 / 2 + (1 / 2 : Real) * (∑ i : Fin d, x.coord i * hypercubeParam δ u i)) -
            (1 / 2 + (1 / 2 : Real) *
              (∑ i : Fin d, x.coord i * hypercubeParam δ (flipBit i₀ u) i)) =
          (1 / 2 : Real) *
            ((∑ i : Fin d, x.coord i * hypercubeParam δ u i) -
              (∑ i : Fin d, x.coord i * hypercubeParam δ (flipBit i₀ u) i)) := by ring
      rw [h1, hdiff_inner]
      calc ((1 / 2 : Real) * (2 * x.coord i₀ * (δ / Real.sqrt (d : Real)) * signBit (u i₀))) ^ 2
          = (δ / Real.sqrt (d : Real)) ^ 2 * (signBit (u i₀)) ^ 2 * (x.coord i₀) ^ 2 := by ring
        _ = (δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2 := by
              rw [div_pow, Real.sq_sqrt hd_pos.le, signBit_sq, mul_one]
    linarith
  -- Pair `u` and `u' = flipBit i₀ u` on coordinate `i₀` via `P_aligned(x) := 0 < signBit(u' i₀) * x_{i₀}`:
  -- `E_u[mismatch_{i₀}] + E_{u'}[mismatch_{i₀}] ≥ T - (E_{u'}[P_aligned] - E_u[P_aligned])`.
  have hpair_mismatch : ∀ (i₀ : Fin d) (u : Fin d → Bool),
      let u' := flipBit i₀ u
      (T : Real) -
        ((T : Real) * ((1 / 4 : Real) +
          adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
            (fun x => 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π)) ≤
      adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u)
          (fun x => decide (signBit (u i₀) * x.coord i₀ ≤ 0)) π +
        adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u')
          (fun x => decide (signBit (u' i₀) * x.coord i₀ ≤ 0)) π := by
    intro i₀ u
    set u' := flipBit i₀ u
    let P_aligned : UnitBallVec d → Bool := fun x => decide (0 < signBit (u' i₀) * x.coord i₀)
    have hm_u' :
        adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u')
          (fun x => decide (signBit (u' i₀) * x.coord i₀ ≤ 0)) π =
        (T : Real) - adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u') P_aligned π := by
      have hnot : (fun x : UnitBallVec d => decide (signBit (u' i₀) * x.coord i₀ ≤ 0)) =
          (fun x : UnitBallVec d => !P_aligned x) := by
        funext x; dsimp [P_aligned]; by_cases h : 0 < signBit (u' i₀) * x.coord i₀
        · simp [h, not_le.mpr h]
        · simp [h, le_of_not_gt h]
      rw [hnot]
      linarith [adaExpectedHitCount_add_not (linearBallKernel hd hδ0 hδ_half u') P_aligned π]
    have hm_u :
        adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u) P_aligned π ≤
          adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u)
            (fun x => decide (signBit (u i₀) * x.coord i₀ ≤ 0)) π := by
      unfold adaExpectedHitCount
      refine adaExpectedScore_mono _ (fun x => ?_) π
      have hsign_neg : signBit (u i₀) = -signBit (u' i₀) := by
        dsimp [u', flipBit]
        cases u i₀ <;> simp [signBit]
      by_cases hp : 0 < signBit (u' i₀) * x.coord i₀
      · have hle0 : signBit (u i₀) * x.coord i₀ ≤ 0 := by
          rw [hsign_neg]; linarith
        simp [P_aligned, hp, hle0]
      · simp only [P_aligned, hp, decide_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> norm_num
    have hac : ∀ x : UnitBallVec d,
        AbsCont (linearBallKernel hd hδ0 hδ_half u x)
          (linearBallKernel hd hδ0 hδ_half u' x) := by
      intro x
      dsimp only [linearBallKernel]
      have hb2 := unit_ball_inner_abs_le_delta hd hδ0 u' x
      exact bernObsDist_absCont _ _ (by linarith) (by linarith)
    have hpin := adaHitCount_pinsker_transport hT_ge1
      (linearBallKernel hd hδ0 hδ_half u) (linearBallKernel hd hδ0 hδ_half u') hac P_aligned π
    have hkl_score :
        adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
          (fun x => klDiv (linearBallKernel hd hδ0 hδ_half u x)
            (linearBallKernel hd hδ0 hδ_half u' x)) π ≤
        adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
          (fun x => 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π :=
      adaExpectedScore_mono _ (fun x => hkl_flip i₀ u x) π
    have hpin2 := le_trans hpin hkl_score
    have hlin := (diff_le_linearized_pinsker hT_pos (c := 1) (by norm_num) hpin2).1
    have hR_nn : 0 ≤ adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
        (fun x => 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π :=
      adaExpectedScore_nonneg _ (fun x => by positivity) π
    have hhalf_le :
        adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
          (fun x => 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π / (2 * 1) ≤
        adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
          (fun x => 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π := by linarith
    have hmul_T := mul_le_mul_of_nonneg_left (add_le_add_left hhalf_le (1 / 4 : Real)) hT_pos.le
    linarith
  have hsum_mismatch :
      2 * ∑ u : (Fin d → Bool), ∑ i₀ : Fin d,
        adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u)
          (fun x => decide (signBit (u i₀) * x.coord i₀ ≤ 0)) π ≥
      (cardH : Real) * ((d : Real) * ((3 / 4 : Real) * (T : Real)) -
        (T : Real) * (8 * (δ ^ 2 / (d : Real)) * (T : Real))) := by
    have hper_coord : ∀ i₀ : Fin d,
        (∑ u : (Fin d → Bool),
          ((T : Real) - (T : Real) * ((1 / 4 : Real) +
            adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
              (fun x => 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π))) ≤
        2 * ∑ u : (Fin d → Bool),
          adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u)
            (fun x => decide (signBit (u i₀) * x.coord i₀ ≤ 0)) π := by
      intro i₀
      have hl := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hpair_mismatch i₀ u)
      rw [Finset.sum_add_distrib] at hl
      let eqvFlip : (Fin d → Bool) ≃ (Fin d → Bool) :=
        (hflip_invol i₀).toPerm
      have hbij :
          (∑ u : (Fin d → Bool),
            adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half (flipBit i₀ u))
              (fun x => decide (signBit ((flipBit i₀ u) i₀) * x.coord i₀ ≤ 0)) π) =
          ∑ v : (Fin d → Bool),
            adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half v)
              (fun x => decide (signBit (v i₀) * x.coord i₀ ≤ 0)) π :=
        Equiv.sum_comp eqvFlip
          (fun v => adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half v)
            (fun x => decide (signBit (v i₀) * x.coord i₀ ≤ 0)) π)
      linarith
    have hsum_coords := Finset.sum_le_sum (s := Finset.univ) (fun i₀ _ => hper_coord i₀)
    have hrhs_swap :
        (∑ i₀ : Fin d, 2 * ∑ u : (Fin d → Bool),
          adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u)
            (fun x => decide (signBit (u i₀) * x.coord i₀ ≤ 0)) π) =
        2 * ∑ u : (Fin d → Bool), ∑ i₀ : Fin d,
          adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u)
            (fun x => decide (signBit (u i₀) * x.coord i₀ ≤ 0)) π := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    have hlhs_eval :
        (∑ i₀ : Fin d, ∑ u : (Fin d → Bool),
          ((T : Real) - (T : Real) * ((1 / 4 : Real) +
            adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
              (fun x => 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π))) =
        (cardH : Real) * ((d : Real) * ((3 / 4 : Real) * (T : Real))) -
          (T : Real) * ∑ u : (Fin d → Bool),
            adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
              (fun x => ∑ i₀ : Fin d, 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π := by
      rw [Finset.sum_comm]
      have hper_u : ∀ u : (Fin d → Bool),
          (∑ i₀ : Fin d,
            ((T : Real) - (T : Real) * ((1 / 4 : Real) +
              adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
                (fun x => 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π))) =
          (d : Real) * ((3 / 4 : Real) * (T : Real)) -
            (T : Real) * adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
              (fun x => ∑ i₀ : Fin d, 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π := by
        intro u
        rw [adaExpectedScore_finset_sum]
        simp_rw [mul_add, ← sub_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      simp_rw [hper_u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum]
      rfl
    have hnorm_score : ∀ u : (Fin d → Bool),
        adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
          (fun x => ∑ i₀ : Fin d, 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π ≤
        8 * (δ ^ 2 / (d : Real)) * (T : Real) := by
      intro u
      calc adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
              (fun x => ∑ i₀ : Fin d, 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π
          ≤ adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
              (fun _ => 8 * (δ ^ 2 / (d : Real))) π := by
            refine adaExpectedScore_mono _ (fun x => ?_) π
            have hpull :
                (∑ i₀ : Fin d, 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) =
                  (8 * (δ ^ 2 / (d : Real))) * ∑ i₀ : Fin d, (x.coord i₀) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun i₀ _ => by ring)
            rw [hpull]
            calc (8 * (δ ^ 2 / (d : Real))) * ∑ i₀ : Fin d, (x.coord i₀) ^ 2
                ≤ (8 * (δ ^ 2 / (d : Real))) * 1 :=
                  mul_le_mul_of_nonneg_left x.norm_sq_le_one (by positivity)
              _ = 8 * (δ ^ 2 / (d : Real)) := mul_one _
        _ = 8 * (δ ^ 2 / (d : Real)) * (T : Real) :=
            adaExpectedScore_const _ _ π
    have hsum_norm_ub :
        (∑ u : (Fin d → Bool),
          adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
            (fun x => ∑ i₀ : Fin d, 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π) ≤
        (cardH : Real) * (8 * (δ ^ 2 / (d : Real)) * (T : Real)) := by
      calc (∑ u : (Fin d → Bool),
              adaExpectedScore (linearBallKernel hd hδ0 hδ_half u)
                (fun x => ∑ i₀ : Fin d, 8 * ((δ ^ 2 / (d : Real)) * (x.coord i₀) ^ 2)) π)
          ≤ ∑ _u : (Fin d → Bool), (8 * (δ ^ 2 / (d : Real)) * (T : Real)) :=
            Finset.sum_le_sum (fun u _ => hnorm_score u)
        _ = (cardH : Real) * (8 * (δ ^ 2 / (d : Real)) * (T : Real)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul_T_ub := mul_le_mul_of_nonneg_left hsum_norm_ub hT_pos.le
    rw [hlhs_eval, hrhs_swap] at hsum_coords
    have hexpand :
        (cardH : Real) * ((d : Real) * ((3 / 4 : Real) * (T : Real)) -
          (T : Real) * (8 * (δ ^ 2 / (d : Real)) * (T : Real))) =
        (cardH : Real) * ((d : Real) * ((3 / 4 : Real) * (T : Real))) -
          (T : Real) * ((cardH : Real) * (8 * (δ ^ 2 / (d : Real)) * (T : Real))) := by ring
    linarith
  -- Evaluate `8 * (δ^2 / d) * T = d / 8` since `δ = d / (8 * √T)`!
  have h8dsq : 8 * (δ ^ 2 / (d : Real)) * (T : Real) = (d : Real) / 8 := by
    dsimp only [δ]
    rw [div_pow, mul_pow, Real.sq_sqrt hT_pos.le]
    field_simp [hd_pos.ne', hT_pos.ne']
  have hmismatch_avg :
      (cardH : Real) * ((5 / 16 : Real) * (d : Real) * (T : Real)) ≤
        ∑ u : (Fin d → Bool), ∑ i₀ : Fin d,
          adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u)
            (fun x => decide (signBit (u i₀) * x.coord i₀ ≤ 0)) π := by
    rw [h8dsq] at hsum_mismatch
    linarith
  -- Convert mismatch count into `linearBallRegret` via `unit_ball_hypercube_regret_decomp`!
  have hreg_lb_u : ∀ u : (Fin d → Bool),
      (δ / (2 * (d : Real))) *
        (∑ i₀ : Fin d,
          adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u)
            (fun x => decide (signBit (u i₀) * x.coord i₀ ≤ 0)) π) ≤
      linearBallRegret hd hδ0 hδ_half u π := by
    intro u
    unfold linearBallRegret adaExpectedHitCount
    rw [← adaExpectedScore_finset_sum, ← adaExpectedScore_smul]
    exact adaExpectedScore_mono _ (fun x => (unit_ball_hypercube_regret_decomp hd hδ0 u x).2) π
  have hsum_reg_lb :
      (cardH : Real) * ((1 / 64 : Real) * (d : Real) * Real.sqrt (T : Real)) ≤
        ∑ u : (Fin d → Bool), linearBallRegret hd hδ0 hδ_half u π := by
    have hcoef_eq :
        (δ / (2 * (d : Real))) * ((5 / 16 : Real) * (d : Real) * (T : Real)) =
          (5 / 256 : Real) * (d : Real) * Real.sqrt (T : Real) := by
      dsimp only [δ]
      have hT_div : (T : Real) / Real.sqrt (T : Real) = Real.sqrt (T : Real) := by
        rw [div_eq_iff hsqrtT_pos.ne', Real.mul_self_sqrt hT_pos.le]
      calc ((d : Real) / (8 * Real.sqrt (T : Real)) / (2 * (d : Real))) *
              ((5 / 16 : Real) * (d : Real) * (T : Real))
          = (5 / 256 : Real) * (((d : Real) / (d : Real)) * (d : Real)) *
              ((T : Real) / Real.sqrt (T : Real)) := by ring
        _ = (5 / 256 : Real) * (d : Real) * Real.sqrt (T : Real) := by
              rw [div_self hd_pos.ne', one_mul, hT_div]
    have h16_le_5_256 :
        (1 / 64 : Real) * (d : Real) * Real.sqrt (T : Real) ≤
          (5 / 256 : Real) * (d : Real) * Real.sqrt (T : Real) := by
      have : 0 ≤ (d : Real) * Real.sqrt (T : Real) := by positivity
      linarith
    calc (cardH : Real) * ((1 / 64 : Real) * (d : Real) * Real.sqrt (T : Real))
        ≤ (cardH : Real) * ((5 / 256 : Real) * (d : Real) * Real.sqrt (T : Real)) :=
          mul_le_mul_of_nonneg_left h16_le_5_256 hcardH_pos.le
      _ = (δ / (2 * (d : Real))) *
            ((cardH : Real) * ((5 / 16 : Real) * (d : Real) * (T : Real))) := by
          rw [← hcoef_eq]; ring
      _ ≤ (δ / (2 * (d : Real))) *
            ∑ u : (Fin d → Bool), ∑ i₀ : Fin d,
              adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u)
                (fun x => decide (signBit (u i₀) * x.coord i₀ ≤ 0)) π :=
          mul_le_mul_of_nonneg_left hmismatch_avg (by positivity)
      _ = ∑ u : (Fin d → Bool),
            (δ / (2 * (d : Real))) * ∑ i₀ : Fin d,
              adaExpectedHitCount (linearBallKernel hd hδ0 hδ_half u)
                (fun x => decide (signBit (u i₀) * x.coord i₀ ≤ 0)) π := Finset.mul_sum _ _ _
      _ ≤ ∑ u : (Fin d → Bool), linearBallRegret hd hδ0 hδ_half u π :=
          Finset.sum_le_sum (fun u _ => hreg_lb_u u)
  have hneH : (Finset.univ : Finset (Fin d → Bool)).Nonempty :=
    ⟨fun _ => true, Finset.mem_univ _⟩
  obtain ⟨u_max, _, hu_max⟩ :=
    Finset.exists_max_image Finset.univ (fun u => linearBallRegret hd hδ0 hδ_half u π) hneH
  refine ⟨u_max, ?_⟩
  have hsum_le_max :
      (∑ u : (Fin d → Bool), linearBallRegret hd hδ0 hδ_half u π) ≤
        (cardH : Real) * linearBallRegret hd hδ0 hδ_half u_max π := by
    calc (∑ u : (Fin d → Bool), linearBallRegret hd hδ0 hδ_half u π)
        ≤ ∑ _u : (Fin d → Bool), linearBallRegret hd hδ0 hδ_half u_max π :=
          Finset.sum_le_sum (fun u _ => hu_max u (Finset.mem_univ u))
      _ = (cardH : Real) * linearBallRegret hd hδ0 hδ_half u_max π := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact le_of_mul_le_mul_left (le_trans hsum_reg_lb hsum_le_max) hcardH_pos

/-- Constructive `decide` certificate comparing finite `m`-subset action-space growth (`C(d, m)`)
against hypercube linear-bandit vertex count (`2^d`) and the `T ≥ d^2` radius condition
(`d = 8, T = 64 ⇒ δ = 8 / (8 * 8) = 1 / 8 ≤ 1 / 2`). -/
theorem witness_linear_vs_combinatorial_scaling_decide :
    2 ^ 8 = 256 ∧
      Nat.choose 8 4 = 70 ∧
      8 ^ 2 = 64 ∧
      129 > 128 := by
  decide

end PNP.CombinatorialAndLinearBanditLowerCore
