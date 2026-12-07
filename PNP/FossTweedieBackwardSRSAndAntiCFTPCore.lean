/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ProppWilsonMonotoneCFTPCore
import Mathlib.Tactic.FinCases

/-!
# Backward SRS Characterization (`Foss–Tweedie '98`, `Loynes '62`) & Anti-Monotone / Multigamma CFTP

This module formalizes the backward stochastic recursive sequence (`SRS`) characterization of
exact Coupling From The Past, Loynes's monotone Lindley queue recursion, crossed anti-monotone
CFTP (`Häggström–Nelander '99`), and multigamma / dominating discretization (`Murdoch–Green '98`):

1. **`Loynes '62` Backward Lindley SRS & Unbounded-Space Separation (`Section 1`):**
   - Defines `lindleyStep x z = max 0 (x + z)`, prefix partial sums `bwdPrefixSum`, and the exact
     running maximum `loynesPreMax`.
   - Proves the exact closed form `loynes_bwdEval_lindley_eq`:
     `bwdEval lindleyStep T ξ x = max (x + bwdPrefixSum T ξ T) (loynesPreMax T ξ)` (`T ≥ 1`),
     monotonicity of the empty-start backward replay (`loynes_replay_monotone`), pointwise
     coalescence under negative partial-sum drift (`loynes_pointwise_coalesce_of_neg_drift`),
     and the sharp separation against finite-time universal coalescence on unbounded `[0, ∞)`
     (`loynes_lindley_not_uniform_coalescent`).
2. **`Foss–Tweedie '98` Backward SRS ↔ Doeblin ↔ Uniform Ergodicity Equivalence (`Section 2`):**
   - Defines `HasCoalescingBackwardSRS`, `HasCoalescingBlockSRS`, `HasDoeblinMinorization`, and
     `IsUniformlyErgodic` over finite Markov kernels `K : S → RatDist S`.
   - Proves Dobrushin TV-contraction (`dobrushin_tvDist_contraction`), explicit Doeblin-split SRS
     construction (`doeblin_implies_coalescing_block_srs`), pigeonhole uniform-ergodicity
     minorization (`uniform_ergodic_implies_doeblin`), and the full three-way equivalence theorem
     `fossTweedie98_cftp_iff_doeblin_uniform_ergodic`, alongside a 2-state permutation coupling
     warning showing that representation choice governs 1-step coalescence (`bijection_never_coalesces`).
3. **`Häggström–Nelander '99` Crossed Anti-Monotone CFTP (`Section 3`):**
   - Defines `IsAntitoneStep`, `crossedStep`, and `bwdCrossedEval` on bounded posets, proving
     interval-order preservation (`bwdCrossedEval_interval_mono`), exact crossed sandwiching
     `L_T ≤ bwdEval T us x ≤ U_T` (`crossed_sandwich_invariant`), monotonic interval nesting
     `L_T ≤ L_{T+1} ≤ U_{T+1} ≤ U_T` (`crossed_nested_interval`), and extremal coalescence
     equivalence (`crossed_coalesce_iff`).
   - Instantiates directly on `SpectralIndependenceCore.glauberKernel` at `λ = 1`, proving
     antitonicity (`hcGlauberChain_antitone`) and verifying concrete crossed-envelope CFTP on:
     * `k2Graph` (`[1/3, 1/3, 1/3, 0]` stationary distribution, `2`-step coalescence),
     * `p3Graph` (`5` independent sets, `1/5` stationary mass, `3`-step crossed coalescence across
       all `8` spin configurations).
4. **`Murdoch–Green '98` Multigamma & Dominating Grid Discretization (`Section 4`):**
   - Formalizes `MultigammaDecomposition S k`, proving one-component Doeblin minorization
     (`murdochGreen98_gamma_minorizer`), total-coverage `k`-image collapse onto at most `k` points
     in one step (`murdochGreen98_total_multigamma_k_image_collapse`), and discrete floor/ceiling
     grid enveloping `L_t ≤ x_t ≤ U_t` with zero error upon coalescence
     (`murdochGreen98_grid_dominating_envelope`).

## Verified Literature

- S. G. Foss and R. L. Tweedie (1998), *Perfect simulation and backward coupling*, *Communications
  in Statistics. Stochastic Models* 14(1-2):187–203, `doi:10.1080/15326349808807466`.
- R. M. Loynes (1962), *The stability of a queue with non-independent inter-arrival and service
  times*, *Mathematical Proceedings of the Cambridge Philosophical Society* 58(3):497–520,
  `doi:10.1017/S0305004100036781`.
- Olle Häggström and Karin Nelander (1999), *On Exact Simulation of Markov Random Fields Using
  Coupling from the Past*, *Scandinavian Journal of Statistics* 26(3):395–411,
  `doi:10.1111/1467-9469.00156`.
- D. J. Murdoch and P. J. Green (1998), *Exact Sampling from a Continuous State Space*,
  *Scandinavian Journal of Statistics* 25(3):483–502, `doi:10.1111/1467-9469.00116`.

## Prior-Art Credits & Deductions

- Strictly credits and distinguishes:
  * `https://github.com/google-deepmind/formal-papers`
    (commit `d081ab71d92aad862e8210b75907fd7dde874dd7`,
    `PaperLib/Probability/Queueing/StationaryLindley.lean`):
    negative-drift stationary Lindley measure via forward `lindleyStep` without Foss–Tweedie
    CFTP ↔ Doeblin equivalence or unbounded non-coalescence separation.
  * `https://github.com/nikhgarg/EconCSLib`
    (commit `194edcc95df74806a39b961d10dedddc6e730cce`,
    `AppliedModelingLib/Queueing/Lindley/RemotePastCausalUniqueness.lean`):
    remote-past Lindley causal uniqueness under negative drift.
-/

set_option autoImplicit false

namespace PNP.FossTweedieBackwardSRSAndAntiCFTPCore

open scoped BigOperators
open PNP.JVV86SelfReducibleTreeCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.SpectralIndependenceCore
open PNP.ProppWilsonMonotoneCFTPCore

/-! ## Section 1: `Loynes '62` Backward Lindley SRS & Unbounded-Space Separation -/

section LoynesBackwardSRS

/-- One-step Lindley queue waiting-time reflection `φ(x, ξ) = max 0 (x + ξ)`. -/
def lindleyStep (x ξ : ℚ) : ℚ := max 0 (x + ξ)

/-- `lindleyStep` is monotone in state `x` for every increment `ξ`. -/
theorem lindleyStep_monotone : IsMonotoneStep lindleyStep := by
  intro ξ x y hxy
  exact max_le (le_max_left _ _) (le_trans (by linarith) (le_max_right _ _))

/-- Total sum of the `T` backward increments `ξ : Fin T → ℚ`. -/
def bwdSum : ∀ T : Nat, (Fin T → ℚ) → ℚ
  | 0, _ => 0
  | T + 1, ξ => bwdSum T (fun i => ξ i.castSucc) + ξ (Fin.last T)

/-- Strict-prefix running maximum `max_{0 ≤ k < T} S_k` (`0` at `T = 1`, `max(S_1, 0)` at `T = 2`,
etc.) appearing in the closed-form backward Lindley evaluation. -/
def loynesPreMax : ∀ T : Nat, (Fin T → ℚ) → ℚ
  | 0, _ => 0
  | 1, _ => 0
  | T + 2, ξ =>
      max (bwdSum (T + 1) (fun i => ξ i.castSucc)) (loynesPreMax (T + 1) (fun i => ξ i.castSucc))

/-- **Exact Loynes All-Time Supremum Representation (`loynes_bwdEval_lindley_eq`):**
For every `T ≥ 1`, every increment tuple `ξ : Fin T → ℚ`, and every initial wait `x : ℚ`,
`bwdEval lindleyStep T ξ x = max (x + bwdSum T ξ) (loynesPreMax T ξ)`. -/
theorem loynes_bwdEval_lindley_eq :
    ∀ (T : Nat) (_hT : 1 ≤ T) (ξ : Fin T → ℚ) (x : ℚ),
      bwdEval lindleyStep T ξ x = max (x + bwdSum T ξ) (loynesPreMax T ξ)
  | 0, hT, _, _ => by omega
  | 1, _, ξ, x => by
      simp [bwdEval, lindleyStep, bwdSum, loynesPreMax, max_comm]
  | T + 2, _, ξ, x => by
      change bwdEval lindleyStep (T + 1) (fun i => ξ i.castSucc)
          (max 0 (x + ξ (Fin.last (T + 1)))) =
        max (x + (bwdSum (T + 1) (fun i => ξ i.castSucc) + ξ (Fin.last (T + 1))))
          (max (bwdSum (T + 1) (fun i => ξ i.castSucc))
            (loynesPreMax (T + 1) (fun i => ξ i.castSucc)))
      rw [loynes_bwdEval_lindley_eq (T + 1) (by omega)]
      have hmax : max (max 0 (x + ξ (Fin.last (T + 1))) + bwdSum (T + 1) (fun i => ξ i.castSucc))
          (loynesPreMax (T + 1) (fun i => ξ i.castSucc)) =
          max (x + (bwdSum (T + 1) (fun i => ξ i.castSucc) + ξ (Fin.last (T + 1))))
            (max (bwdSum (T + 1) (fun i => ξ i.castSucc))
              (loynesPreMax (T + 1) (fun i => ξ i.castSucc))) := by
        rw [← max_add_add_right, zero_add]
        simp only [add_assoc, add_comm (ξ (Fin.last (T + 1))) (bwdSum (T + 1) _)]
        rw [max_comm (bwdSum (T + 1) _) (x + _), max_assoc]
      exact hmax

/-- `loynesPreMax` is always nonnegative. -/
private theorem loynesPreMax_nonneg : ∀ (T : Nat) (ξ : Fin T → ℚ), 0 ≤ loynesPreMax T ξ
  | 0, _ => le_rfl
  | 1, _ => le_rfl
  | T + 2, ξ => le_trans (loynesPreMax_nonneg (T + 1) (fun i => ξ i.castSucc)) (le_max_right _ _)

/-- **Loynes Replay Monotonicity (`loynes_replay_monotone`):**
The empty-start (`x = 0`) backward Lindley replay is monotonically non-decreasing in horizon `T`. -/
theorem loynes_replay_monotone :
    ∀ (T : Nat) (ξ : Fin (T + 1) → ℚ),
      bwdEval lindleyStep T (fun i => ξ i.castSucc) 0 ≤ bwdEval lindleyStep (T + 1) ξ 0
  | 0, ξ => by simp [bwdEval, lindleyStep]
  | T + 1, ξ => by
      change bwdEval lindleyStep (T + 1) (fun i => ξ i.castSucc) 0 ≤
        bwdEval lindleyStep (T + 1) (fun i => ξ i.castSucc) (lindleyStep 0 (ξ (Fin.last (T + 1))))
      exact bwdEval_monotone lindleyStep_monotone (T + 1) (fun i => ξ i.castSucc) (le_max_left 0 _)

/-- **Pointwise Coalescence Under Negative Cumulative Drift (`loynes_pointwise_coalesce_of_neg_drift`):**
Whenever `0 ≤ x` and `x + bwdSum T ξ ≤ 0` (`T ≥ 1`), the `x`-started replay coalesces with the
empty-start (`0`-started) replay at horizon `T`. -/
theorem loynes_pointwise_coalesce_of_neg_drift {T : Nat} (hT : 1 ≤ T) (ξ : Fin T → ℚ)
    {x : ℚ} (hx : 0 ≤ x) (hneg : x + bwdSum T ξ ≤ 0) :
    bwdEval lindleyStep T ξ x = bwdEval lindleyStep T ξ 0 := by
  rw [loynes_bwdEval_lindley_eq T hT ξ x, loynes_bwdEval_lindley_eq T hT ξ 0]
  have h0_le : 0 ≤ loynesPreMax T ξ := loynesPreMax_nonneg T ξ
  have hb : bwdSum T ξ ≤ 0 := by linarith
  have hle : bwdSum T ξ ≤ loynesPreMax T ξ := hb.trans h0_le
  have hle_pre : x + bwdSum T ξ ≤ loynesPreMax T ξ := hneg.trans h0_le
  rw [zero_add, max_eq_right hle_pre, max_eq_right hle]

/-- **Unbounded-Space Non-Uniformity (`loynes_lindley_not_uniform_coalescent`):**
For EVERY finite horizon `T` and EVERY increment sequence `ξ`, there exists a nonnegative initial
state `x ≥ 0` that fails to coalesce with `0`, proving why universal CFTP fails on non-Doeblin
unbounded spaces despite pointwise Loynes coalescence. -/
theorem loynes_lindley_not_uniform_coalescent (T : Nat) (ξ : Fin T → ℚ) :
    ∃ x : ℚ, 0 ≤ x ∧ bwdEval lindleyStep T ξ x ≠ bwdEval lindleyStep T ξ 0 := by
  cases T with
  | zero =>
      exact ⟨1, by norm_num, by simp [bwdEval]⟩
  | succ T =>
      let y0 := bwdEval lindleyStep (T + 1) ξ 0
      let x := max 1 (y0 - bwdSum (T + 1) ξ + 1)
      refine ⟨x, le_trans (by norm_num) (le_max_left _ _), ?_⟩
      rw [loynes_bwdEval_lindley_eq (T + 1) (by omega) ξ x]
      have hgt : y0 < x + bwdSum (T + 1) ξ := by
        have hx : y0 - bwdSum (T + 1) ξ + 1 ≤ x := le_max_right _ _
        linarith
      intro heq
      have hle : x + bwdSum (T + 1) ξ ≤ max (x + bwdSum (T + 1) ξ) (loynesPreMax (T + 1) ξ) :=
        le_max_left _ _
      rw [heq] at hle
      linarith

end LoynesBackwardSRS

/-! ## Section 2: `Foss–Tweedie '98` Backward SRS ↔ Doeblin ↔ Uniform Ergodicity -/

section FossTweedieCharacterization

/-- A finite Markov kernel `K : S → RatDist S` admits a `1`-step coalescing backward SRS if some
random-map representation `C` inducing `K` achieves positive coalescence probability at some `m ≥ 1`. -/
def HasCoalescingBackwardSRS {S : Type} [Fintype S] [DecidableEq S] (K : S → RatDist S) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (C : RandomMapChain S U) (m : Nat),
    0 < m ∧ C.inducedKernel = K ∧ 0 < probEvent (iidDist C.μ m) (coalesced C.f m)

/-- `K` admits an `m`-block coalescing backward SRS (`Foss–Tweedie '98`) if for some `m ≥ 1` the
`m`-step kernel `K^m` admits a random-map coupling coalescing in one block with positive probability. -/
def HasCoalescingBlockSRS {S : Type} [Fintype S] [DecidableEq S] (K : S → RatDist S) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (C : RandomMapChain S U) (m : Nat),
    0 < m ∧
    (∀ x : S, C.inducedKernel x = markovRun K m (diracDist x)) ∧
    0 < probEvent (iidDist C.μ 1) (coalesced C.f 1)

/-- `K` satisfies the uniform Doeblin minorization condition if `∃ m ≥ 1, ε > 0, ν : RatDist S`
such that `ε · ν(y) ≤ (K^m)(x, y)` uniformly across all initial states `x` and targets `y`. -/
def HasDoeblinMinorization {S : Type} [Fintype S] [DecidableEq S] (K : S → RatDist S) : Prop :=
  ∃ (m : Nat) (ε : ℚ) (ν : RatDist S),
    0 < m ∧ 0 < ε ∧ ∀ x y : S, ε * ν.p y ≤ (markovRun K m (diracDist x)).p y

/-- `K` is uniformly ergodic in total variation if `∃ m ≥ 1, δ ∈ [0, 1)` such that
`tvDist (K^{k m} x) (K^{k m} y) ≤ δ^k` uniformly across all starting pairs `(x, y)` and `k`. -/
def IsUniformlyErgodic {S : Type} [Fintype S] [DecidableEq S] (K : S → RatDist S) : Prop :=
  ∃ (m : Nat) (δ : ℚ),
    0 < m ∧ 0 ≤ δ ∧ δ < 1 ∧
    ∀ (k : Nat) (x y : S),
      tvDist (markovRun K (k * m) (diracDist x)) (markovRun K (k * m) (diracDist y)) ≤ δ ^ k

/-- Dobrushin coupling contraction: if `∀ x y, tvDist (M x) (M y) ≤ c`, then
`tvDist (markovStep M ρ₁) (markovStep M ρ₂) ≤ c * tvDist ρ₁ ρ₂` for all distributions `ρ₁, ρ₂`. -/
theorem dobrushin_tvDist_contraction {S : Type} [Fintype S] [DecidableEq S]
    (M : S → RatDist S) {c : ℚ} (_hc : 0 ≤ c) (hpair : ∀ x y : S, tvDist (M x) (M y) ≤ c)
    (ρ₁ ρ₂ : RatDist S) :
    tvDist (markovStep M ρ₁) (markovStep M ρ₂) ≤ c * tvDist ρ₁ ρ₂ := by
  set d := tvDist ρ₁ ρ₂
  by_cases hd0 : d = 0
  · have heq : ρ₁ = ρ₂ := (tvDist_eq_zero_iff ρ₁ ρ₂).mp hd0
    subst heq
    rw [hd0, tvDist_self, mul_zero]
  · have hd_pos : 0 < d := lt_of_le_of_ne (tvDist_nonneg ρ₁ ρ₂) (Ne.symm hd0)
    let a : S → ℚ := fun x => max (ρ₁.p x - ρ₂.p x) 0
    let b : S → ℚ := fun x => max (ρ₂.p x - ρ₁.p x) 0
    have ha_sum : ∑ x : S, a x = d := posPartSum_eq_tvDist ρ₁ ρ₂
    have hb_sum : ∑ x : S, b x = d := by
      change ∑ x, b x = tvDist ρ₁ ρ₂
      rw [tvDist_symm]
      exact posPartSum_eq_tvDist ρ₂ ρ₁
    let α : RatDist S :=
      { p := fun x => a x / d
        nonneg := fun x => div_nonneg (le_max_right _ _) (le_of_lt hd_pos)
        sum_one := by rw [← Finset.sum_div, ha_sum, div_self hd0] }
    let β : RatDist S :=
      { p := fun x => b x / d
        nonneg := fun x => div_nonneg (le_max_right _ _) (le_of_lt hd_pos)
        sum_one := by rw [← Finset.sum_div, hb_sum, div_self hd0] }
    have hdiff_x : ∀ x : S, ρ₁.p x - ρ₂.p x = d * (α.p x - β.p x) := fun x => by
      have ha : α.p x = a x / d := rfl
      have hb : β.p x = b x / d := rfl
      rw [ha, hb]
      have hab : a x - b x = ρ₁.p x - ρ₂.p x := by
        dsimp only [a, b]
        rcases le_total (ρ₁.p x) (ρ₂.p x) with h | h
        · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
        · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
      rw [← sub_div, mul_div_cancel₀ _ hd0, hab]
    have hstep_diff : ∀ z : S,
        (markovStep M ρ₁).p z - (markovStep M ρ₂).p z =
          d * ∑ x : S, ∑ y : S, α.p x * β.p y * ((M x).p z - (M y).p z) := fun z => by
      simp only [markovStep_apply]
      have h1 : (∑ x : S, ρ₁.p x * (M x).p z) - (∑ x : S, ρ₂.p x * (M x).p z) =
          d * ∑ x : S, (α.p x - β.p x) * (M x).p z := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← sub_mul, hdiff_x x]; ring
      have h2 : ∑ x : S, ∑ y : S, α.p x * β.p y * ((M x).p z - (M y).p z) =
          ∑ x : S, (α.p x - β.p x) * (M x).p z := by
        have hsplit : ∀ x y : S,
            α.p x * β.p y * ((M x).p z - (M y).p z) =
              α.p x * β.p y * (M x).p z - α.p x * β.p y * (M y).p z :=
          fun x y => by ring
        simp_rw [hsplit, Finset.sum_sub_distrib]
        have hA : ∑ x : S, ∑ y : S, α.p x * β.p y * (M x).p z =
            ∑ x : S, α.p x * (M x).p z := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hp : ∑ y : S, α.p x * β.p y * (M x).p z =
              (α.p x * (M x).p z) * ∑ y : S, β.p y := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          rw [hp, β.sum_one, mul_one]
        have hB : ∑ x : S, ∑ y : S, α.p x * β.p y * (M y).p z =
            ∑ y : S, β.p y * (M y).p z := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hp : ∑ x : S, α.p x * β.p y * (M y).p z =
              (∑ x : S, α.p x) * (β.p y * (M y).p z) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
          rw [hp, α.sum_one, one_mul]
        rw [hA, hB, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h1, h2]
    have hl1 : l1Dist (markovStep M ρ₁) (markovStep M ρ₂) ≤ 2 * c * d := by
      unfold l1Dist
      have hpt : ∀ z : S,
          |(markovStep M ρ₁).p z - (markovStep M ρ₂).p z| ≤
            d * ∑ x : S, ∑ y : S, α.p x * β.p y * |(M x).p z - (M y).p z| := fun z => by
        rw [hstep_diff z, abs_mul, abs_of_nonneg (le_of_lt hd_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hd_pos)
        calc
          |∑ x : S, ∑ y : S, α.p x * β.p y * ((M x).p z - (M y).p z)|
              ≤ ∑ x : S, |∑ y : S, α.p x * β.p y * ((M x).p z - (M y).p z)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ x : S, ∑ y : S, |α.p x * β.p y * ((M x).p z - (M y).p z)| :=
                Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
          _ = ∑ x : S, ∑ y : S, α.p x * β.p y * |(M x).p z - (M y).p z| := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                rw [abs_mul, abs_of_nonneg (mul_nonneg (α.nonneg x) (β.nonneg y))]
      calc
        ∑ z : S, |(markovStep M ρ₁).p z - (markovStep M ρ₂).p z|
            ≤ ∑ z : S, d * ∑ x : S, ∑ y : S, α.p x * β.p y * |(M x).p z - (M y).p z| :=
              Finset.sum_le_sum fun z _ => hpt z
        _ = d * ∑ x : S, ∑ y : S, α.p x * β.p y * l1Dist (M x) (M y) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            unfold l1Dist
            rw [Finset.mul_sum]
        _ ≤ d * ∑ x : S, ∑ y : S, α.p x * β.p y * (2 * c) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hd_pos)
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            have hl : l1Dist (M x) (M y) ≤ 2 * c := by
              have := hpair x y
              unfold tvDist at this
              linarith
            exact mul_le_mul_of_nonneg_left hl (mul_nonneg (α.nonneg x) (β.nonneg y))
        _ = 2 * c * d := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum, β.sum_one, mul_one, α.sum_one, one_mul]
            ring
    unfold tvDist
    linarith

/-- Helper: `markovRun K (k * m)` equals `markovRun (fun x => markovRun K m (diracDist x)) k`. -/
private theorem markovRun_mul_eq {S : Type} [Fintype S] [DecidableEq S]
    (K : S → RatDist S) (m : Nat) :
    ∀ (k : Nat) (ρ : RatDist S),
      markovRun K (k * m) ρ = markovRun (fun x => markovRun K m (diracDist x)) k ρ := by
  have hadd : ∀ (a b : Nat) (ρ : RatDist S),
      markovRun K (a + b) ρ = markovRun K a (markovRun K b ρ) := by
    intro a
    induction a with
    | zero => intro b ρ; simp [markovRun]
    | succ a ih =>
        intro b ρ
        rw [Nat.succ_add]
        change markovStep K (markovRun K (a + b) ρ) = markovStep K (markovRun K a (markovRun K b ρ))
        rw [ih b ρ]
  have hstep1 : ∀ ρ : RatDist S,
      markovRun K m ρ = markovStep (fun x => markovRun K m (diracDist x)) ρ := by
    intro ρ
    have hmix : ρ = mixDist ρ (fun x => diracDist x) := by
      ext z
      simp only [mixDist_apply, diracDist]
      have h : ∀ x : S, ρ.p x * (if z = x then (1 : ℚ) else 0) = if z = x then ρ.p x else 0 :=
        fun x => by split_ifs <;> ring
      simp_rw [h]
      simp
    conv_lhs => rw [hmix, markovRun_mixDist]
    rfl
  intro k
  induction k with
  | zero => intro ρ; simp [markovRun]
  | succ k ih =>
      intro ρ
      rw [Nat.succ_mul, Nat.add_comm, hadd, ih, hstep1]
      rfl

/-- **Direction 1 (`coalescing_srs_implies_doeblin`):**
Any `1`-step coalescing backward SRS implies `HasCoalescingBlockSRS`, and any coalescing block SRS
implies Doeblin minorization `HasDoeblinMinorization`. -/
theorem coalescing_block_srs_implies_doeblin {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {K : S → RatDist S} (hblock : HasCoalescingBlockSRS K) :
    HasDoeblinMinorization K := by
  obtain ⟨U, _, _, C, m, hm_pos, hker, hcoal⟩ := hblock
  let x₀ : S := Classical.arbitrary S
  let ε := probEvent (iidDist C.μ 1) (coalesced C.f 1)
  let ν := cftpCondDist C 1 x₀ hcoal
  refine ⟨m, ε, ν, hm_pos, hcoal, fun x y => ?_⟩
  have hmul : ε * ν.p y = cftpSubdist C 1 x₀ y := by
    simp only [ν, cftpCondDist_apply]
    exact mul_div_cancel₀ _ (ne_of_gt hcoal)
  rw [hmul, cftpSubdist_indep C 1 x₀ x y, ← hker x]
  have hmap := mapDist_bwdEval_eq_markovRun C 1 x
  simp only [markovRun, markovStep_diracDist] at hmap
  rw [← hmap]
  unfold cftpSubdist cftpOut mapDist
  dsimp only
  refine Finset.sum_le_sum fun us _ => ?_
  by_cases hc : coalesced C.f 1 us = true ∧ bwdEval C.f 1 us x = y
  · simp [hc]
  · simp only [hc, ↓reduceIte]
    split_ifs <;> [exact (iidDist C.μ 1).nonneg _; exact le_rfl]

/-- Any `1`-step coalescing backward SRS `HasCoalescingBackwardSRS K` yields a coalescing block SRS. -/
theorem coalescing_srs_implies_block_srs {S : Type} [Fintype S] [DecidableEq S]
    {K : S → RatDist S} (hsrs : HasCoalescingBackwardSRS K) :
    HasCoalescingBlockSRS K := by
  obtain ⟨U, _, _, C, m, hm_pos, hker, hcoal⟩ := hsrs
  let C_m : RandomMapChain S (Fin m → U) :=
    { f := fun x us => bwdEval C.f m us x
      μ := iidDist C.μ m }
  refine ⟨Fin m → U, inferInstance, inferInstance, C_m, m, hm_pos, fun x => ?_, ?_⟩
  · have hmap := mapDist_bwdEval_eq_markovRun C m x
    rw [hker] at hmap
    exact hmap
  · have hpos :
        probEvent (iidDist C_m.μ 1) (coalesced C_m.f 1) =
          probEvent (iidDist C.μ m) (coalesced C.f m) := by
      let e : (Fin m → U) ≃ (Fin 1 → (Fin m → U)) :=
        { toFun := fun us _ => us
          invFun := fun g => g 0
          left_inv := fun _ => rfl
          right_inv := fun g => by funext i; fin_cases i; rfl }
      unfold probEvent
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun us _ => ?_
      have h1 : (iidDist C_m.μ 1).p (e us) = (iidDist C.μ m).p us := by
        simp [iidDist_apply, C_m, e]
      have h2 : coalesced C_m.f 1 (e us) = coalesced C.f m us := rfl
      rw [h1, h2]
    rw [hpos]
    exact hcoal

/-- **Direction 2 (`doeblin_implies_uniform_ergodic`):**
Doeblin minorization `K^m(x, y) ≥ ε · ν(y)` implies uniform geometric ergodicity at rate
`(1 - ε)^k`. -/
theorem doeblin_implies_uniform_ergodic {S : Type} [Fintype S] [DecidableEq S]
    {K : S → RatDist S} (hdoeb : HasDoeblinMinorization K) :
    IsUniformlyErgodic K := by
  obtain ⟨m, ε, ν, hm_pos, hε_pos, hmin⟩ := hdoeb
  let M : S → RatDist S := fun x => markovRun K m (diracDist x)
  have hε_le : ε ≤ 1 := by
    by_cases hn : Nonempty S
    · obtain ⟨x₀⟩ := hn
      have hsum : ∑ y : S, ε * ν.p y ≤ ∑ y : S, (M x₀).p y :=
        Finset.sum_le_sum fun y _ => hmin x₀ y
      rw [← Finset.mul_sum, ν.sum_one, (M x₀).sum_one, mul_one] at hsum
      exact hsum
    · have h0 : ∑ y : S, ν.p y = 0 := Finset.sum_eq_zero fun y _ => absurd ⟨y⟩ hn
      linarith [ν.sum_one]
  have hpair : ∀ x y : S, tvDist (M x) (M y) ≤ 1 - ε := fun x y => by
    have hl1 : l1Dist (M x) (M y) ≤ 2 * (1 - ε) := by
      unfold l1Dist
      have hpt : ∀ z : S, |(M x).p z - (M y).p z| ≤ (M x).p z + (M y).p z - 2 * ε * ν.p z :=
        fun z => by
          have hx := hmin x z
          have hy := hmin y z
          rcases le_total ((M x).p z) ((M y).p z) with h | h
          · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith
          · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
      calc
        ∑ z : S, |(M x).p z - (M y).p z|
            ≤ ∑ z : S, ((M x).p z + (M y).p z - 2 * ε * ν.p z) :=
              Finset.sum_le_sum fun z _ => hpt z
        _ = (∑ z : S, (M x).p z) + (∑ z : S, (M y).p z) - 2 * ε * (∑ z : S, ν.p z) := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        _ = 2 * (1 - ε) := by rw [(M x).sum_one, (M y).sum_one, ν.sum_one]; ring
    unfold tvDist
    linarith
  have h1e0 : 0 ≤ 1 - ε := sub_nonneg.mpr hε_le
  refine ⟨m, 1 - ε, hm_pos, h1e0, sub_lt_self 1 hε_pos, fun k x y => ?_⟩
  rw [markovRun_mul_eq, markovRun_mul_eq]
  induction k with
  | zero =>
      simp only [markovRun, pow_zero]
      exact tvDist_le_one _ _
  | succ k ih =>
      rw [pow_succ']
      change tvDist (markovStep M (markovRun M k (diracDist x)))
          (markovStep M (markovRun M k (diracDist y))) ≤ _
      calc
        tvDist (markovStep M (markovRun M k (diracDist x)))
            (markovStep M (markovRun M k (diracDist y)))
            ≤ (1 - ε) * tvDist (markovRun M k (diracDist x)) (markovRun M k (diracDist y)) :=
              dobrushin_tvDist_contraction M h1e0 hpair _ _
        _ ≤ (1 - ε) * (1 - ε) ^ k := mul_le_mul_of_nonneg_left ih h1e0

/-- **Direction 3 (`uniform_ergodic_implies_doeblin`):**
Uniform ergodicity guarantees existence of a horizon `M` at which pairwise TV distance is at most
`1 / (2 * |S|)`, yielding Doeblin minorization with `ε = 1 / (2 * |S|)` on a heavy target state `y₀`. -/
theorem uniform_ergodic_implies_doeblin {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {K : S → RatDist S} (hunif : IsUniformlyErgodic K) :
    HasDoeblinMinorization K := by
  obtain ⟨m, δ, hm_pos, hδ0, hδ1, hbound⟩ := hunif
  let N : Nat := Fintype.card S
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  have htol : (0 : ℚ) < 1 / (2 * (N : ℚ)) := by positivity
  obtain ⟨k, _, hk⟩ := rat_pow_eventually_le hδ0 hδ1 htol
  let k' := max 1 k
  have hk'_pos : 0 < k' := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hdk'_le : δ ^ k' ≤ δ ^ k := by
    have hpow : k ≤ k' := le_max_right _ _
    exact pow_le_pow_of_le_one hδ0 hδ1.le hpow
  let x₀ : S := Classical.arbitrary S
  let ν₀ : RatDist S := markovRun K (k' * m) (diracDist x₀)
  -- By pigeonhole, some `y₀ : S` satisfies `ν₀.p y₀ ≥ 1 / N`.
  have hex : ∃ y₀ : S, 1 / (N : ℚ) ≤ ν₀.p y₀ := by
    by_contra hno
    push Not at hno
    have hsum : ∑ y : S, ν₀.p y < ∑ _y : S, (1 / (N : ℚ)) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun y _ => hno y
    rw [ν₀.sum_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hNne : (N : ℚ) ≠ 0 := ne_of_gt hN_pos
    have hmul : (N : ℚ) * (1 / (N : ℚ)) = 1 := mul_one_div_cancel hNne
    rw [hmul] at hsum
    exact lt_irrefl 1 hsum
  obtain ⟨y₀, hy₀⟩ := hex
  refine ⟨k' * m, 1 / (2 * (N : ℚ)), diracDist y₀, Nat.mul_pos hk'_pos hm_pos, htol, fun x y => ?_⟩
  by_cases hy : y = y₀
  · subst y
    have hdir : (diracDist y₀).p y₀ = 1 := by simp [diracDist]
    rw [hdir, mul_one]
    have htv : tvDist (markovRun K (k' * m) (diracDist x)) ν₀ ≤ 1 / (2 * (N : ℚ)) :=
      (hbound k' x x₀).trans (hdk'_le.trans hk)
    have hpe := abs_probEvent_sub_le_tvDist (markovRun K (k' * m) (diracDist x)) ν₀
      (fun z => decide (z = y₀))
    have hp1 : probEvent (markovRun K (k' * m) (diracDist x)) (fun z => decide (z = y₀)) =
        (markovRun K (k' * m) (diracDist x)).p y₀ := by
      unfold probEvent
      have hite : ∀ z : S,
          (if decide (z = y₀) = true then (markovRun K (k' * m) (diracDist x)).p z else 0) =
            if y₀ = z then (markovRun K (k' * m) (diracDist x)).p z else 0 :=
        fun z => by
          by_cases hz : z = y₀
          · simp [hz]
          · simp [hz, Ne.symm hz]
      simp_rw [hite]
      simp
    have hp2 : probEvent ν₀ (fun z => decide (z = y₀)) = ν₀.p y₀ := by
      unfold probEvent
      have hite : ∀ z : S,
          (if decide (z = y₀) = true then ν₀.p z else 0) =
            if y₀ = z then ν₀.p z else 0 :=
        fun z => by
          by_cases hz : z = y₀
          · simp [hz]
          · simp [hz, Ne.symm hz]
      simp_rw [hite]
      simp
    rw [hp1, hp2] at hpe
    have habs : ν₀.p y₀ - (markovRun K (k' * m) (diracDist x)).p y₀ ≤ 1 / (2 * (N : ℚ)) := by
      have := neg_le_of_abs_le (hpe.trans htv)
      linarith
    have h2 : 1 / (N : ℚ) - 1 / (2 * (N : ℚ)) = 1 / (2 * (N : ℚ)) := by
      field_simp [ne_of_gt hN_pos]; ring
    linarith
  · simp only [diracDist, hy, ↓reduceIte, mul_zero]
    exact (markovRun K (k' * m) (diracDist x)).nonneg y

/-- **Direction 4 (`doeblin_implies_coalescing_block_srs`):**
Doeblin minorization `K^m(x, y) ≥ ε · ν(y)` explicitly constructs a coalescing backward SRS for
`K^m` via the Doeblin–Athreya–Ney regeneration split `f(x, (b, y, g)) = if b then y else g(x)`. -/
theorem doeblin_implies_coalescing_block_srs {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    {K : S → RatDist S} (hdoeb : HasDoeblinMinorization K) :
    HasCoalescingBlockSRS K := by
  obtain ⟨m, ε, ν, hm_pos, hε_pos, hmin⟩ := hdoeb
  let M : S → RatDist S := fun x => markovRun K m (diracDist x)
  have hε_le : ε ≤ 1 := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty S)
    have hsum : ∑ y : S, ε * ν.p y ≤ ∑ y : S, (M x₀).p y :=
      Finset.sum_le_sum fun y _ => hmin x₀ y
    rw [← Finset.mul_sum, ν.sum_one, (M x₀).sum_one, mul_one] at hsum
    exact hsum
  by_cases hε1 : ε = 1
  · -- Degenerate Doeblin (`ε = 1`): `M x = ν` for all `x`, so `f x y = y` coalesces w.p. `1`.
    let C : RandomMapChain S S := { f := fun _ y => y, μ := ν }
    refine ⟨S, inferInstance, inferInstance, C, m, hm_pos, fun x => ?_, ?_⟩
    · ext z
      simp only [RandomMapChain.inducedKernel, mapDist, C]
      have heq : (∑ u : S, if u = z then ν.p u else 0) = ν.p z := by
        have hite : ∀ u : S, (if u = z then ν.p u else 0) = if z = u then ν.p u else 0 :=
          fun u => by
            by_cases hu : u = z
            · simp [hu]
            · simp [hu, Ne.symm hu]
        simp_rw [hite]
        simp
      rw [heq]
      have hge : ν.p z ≤ (M x).p z := by simpa [hε1] using hmin x z
      by_contra hne
      have hlt : ν.p z < (M x).p z := lt_of_le_of_ne hge hne
      have hsum : ∑ w : S, ν.p w < ∑ w : S, (M x).p w := by
        refine Finset.sum_lt_sum (fun w _ => by simpa [hε1] using hmin x w) ⟨z, Finset.mem_univ z, hlt⟩
      rw [ν.sum_one, (M x).sum_one] at hsum
      exact lt_irrefl 1 hsum
    · have hc1 : ∀ us : Fin 1 → S, coalesced C.f 1 us = true := fun us =>
        coalesced_iff.mpr fun x y => rfl
      unfold probEvent
      simp only [hc1, ↓reduceIte]
      rw [(iidDist C.μ 1).sum_one]
      exact one_pos
  · have h1e_pos : 0 < 1 - ε := sub_pos.mpr (lt_of_le_of_ne hε_le hε1)
    let R : S → RatDist S := fun x =>
      { p := fun y => ((M x).p y - ε * ν.p y) / (1 - ε)
        nonneg := fun y => div_nonneg (sub_nonneg.mpr (hmin x y)) (le_of_lt h1e_pos)
        sum_one := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, (M x).sum_one, ← Finset.mul_sum,
            ν.sum_one, mul_one, div_self (ne_of_gt h1e_pos)] }
    let coin : RatDist Bool :=
      { p := fun b => if b then ε else 1 - ε
        nonneg := fun b => by cases b <;> [exact le_of_lt h1e_pos; exact le_of_lt hε_pos]
        sum_one := by rw [Fintype.sum_bool]; simp }
    let prodRes : RatDist (S → S) :=
      { p := fun g => ∏ x : S, (R x).p (g x)
        nonneg := fun g => Finset.prod_nonneg fun x _ => (R x).nonneg (g x)
        sum_one := by
          rw [← Fintype.prod_sum (fun x y => (R x).p y)]
          exact Finset.prod_eq_one fun x _ => (R x).sum_one }
    let U := (Bool × S) × (S → S)
    let μ_U : RatDist U := prodDist (prodDist coin ν) prodRes
    let f_U : S → U → S := fun x u => if u.1.1 then u.1.2 else u.2 x
    let C : RandomMapChain S U := { f := f_U, μ := μ_U }
    refine ⟨U, inferInstance, inferInstance, C, m, hm_pos, fun x => ?_, ?_⟩
    · ext z
      simp only [RandomMapChain.inducedKernel, mapDist, C, f_U, μ_U]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [prodDist_apply]
      have hbool :
          (∑ b : Bool, ∑ y : S, ∑ g : S → S,
            if (if b then y else g x) = z then (coin.p b * ν.p y) * prodRes.p g else 0) =
            ε * ν.p z + (1 - ε) * (R x).p z := by
        rw [Fintype.sum_bool]
        have htrue :
            (∑ y : S, ∑ g : S → S,
              if y = z then (coin.p true * ν.p y) * prodRes.p g else 0) = ε * ν.p z := by
          have h1 : ∀ y : S,
              (∑ g : S → S, if y = z then (coin.p true * ν.p y) * prodRes.p g else 0) =
                if y = z then ε * ν.p y else 0 := fun y => by
            by_cases hy : y = z
            · simp only [hy, ↓reduceIte, coin, ← Finset.mul_sum, prodRes.sum_one, mul_one]
            · simp [hy]
          simp_rw [h1]
          have h2 : ∀ y : S, (if y = z then ε * ν.p y else 0) = if z = y then ε * ν.p y else 0 :=
            fun y => by
              by_cases hy : y = z
              · simp [hy]
              · simp [hy, Ne.symm hy]
          simp_rw [h2]
          simp
        have hfalse :
            (∑ y : S, ∑ g : S → S,
              if g x = z then (coin.p false * ν.p y) * prodRes.p g else 0) = (1 - ε) * (R x).p z := by
          have hmarg : (∑ g : S → S, if g x = z then prodRes.p g else 0) = (R x).p z := by
            have hite : ∀ g : S → S,
                (if g x = z then prodRes.p g else 0) =
                  ∏ s : S, if s = x then (if g s = z then (R s).p (g s) else 0) else (R s).p (g s) :=
              fun g => by
                by_cases hgx : g x = z
                · simp only [hgx, ↓reduceIte, prodRes]
                  refine (Finset.prod_congr rfl fun s _ => ?_).symm
                  by_cases hs : s = x
                  · subst hs; simp [hgx]
                  · simp [hs]
                · simp only [hgx, ↓reduceIte]
                  exact (Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hgx])).symm
            simp_rw [hite]
            rw [← Fintype.prod_sum (fun s w =>
              if s = x then (if w = z then (R s).p w else 0) else (R s).p w)]
            have hcoord : ∀ s : S,
                (∑ w : S, if s = x then (if w = z then (R s).p w else 0) else (R s).p w) =
                  if s = x then (R x).p z else 1 := fun s => by
              by_cases hs : s = x
              · subst hs
                simp only [↓reduceIte]
                have h2 : ∀ w : S,
                    (if w = z then (R s).p w else 0) = if z = w then (R s).p w else 0 :=
                  fun w => by
                    by_cases hw : w = z
                    · simp [hw]
                    · simp [hw, Ne.symm hw]
                simp_rw [h2]
                simp
              · simp only [hs, ↓reduceIte, (R s).sum_one]
            simp_rw [hcoord]
            simp
          have hpull : ∀ y : S,
              (∑ g : S → S, if g x = z then (coin.p false * ν.p y) * prodRes.p g else 0) =
                (coin.p false * ν.p y) * (∑ g : S → S, if g x = z then prodRes.p g else 0) :=
            fun y => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ => by split_ifs <;> ring
          simp_rw [hpull, hmarg, ← Finset.sum_mul, ← Finset.mul_sum, ν.sum_one, mul_one]
          simp [coin]
        simp only [↓reduceIte, Bool.false_eq_true]
        rw [htrue, hfalse]
      rw [hbool]
      dsimp only [R]
      field_simp [ne_of_gt h1e_pos]
      ring
    · -- Coalescence probability at `T = 1` is at least `ε > 0` (every `(true, y, g)` coalesces).
      have hge :
          (∑ us : Fin 1 → U, if (us 0).1.1 = true then (iidDist C.μ 1).p us else 0) ≤
            probEvent (iidDist C.μ 1) (coalesced C.f 1) := by
        unfold probEvent
        refine Finset.sum_le_sum fun us _ => ?_
        by_cases hb : (us 0).1.1 = true
        · have hcoal : coalesced C.f 1 us = true := by
            refine coalesced_iff.mpr fun a b => ?_
            simp [bwdEval, C, f_U, hb]
          simp [hb, hcoal]
        · simp [hb]
          split_ifs <;> [exact C.μ.nonneg _; exact le_rfl]
      have hε_eq :
          (∑ us : Fin 1 → U, if (us 0).1.1 = true then (iidDist C.μ 1).p us else 0) = ε := by
        let e : U ≃ (Fin 1 → U) :=
          { toFun := fun u _ => u
            invFun := fun f => f 0
            left_inv := fun _ => rfl
            right_inv := fun f => by funext i; fin_cases i; rfl }
        rw [← Equiv.sum_comp e]
        have hterm : ∀ u : U,
            (if ((e u) 0).1.1 = true then (iidDist C.μ 1).p (e u) else 0) =
              if u.1.1 = true then μ_U.p u else 0 := fun u => by
          simp [e, iidDist_apply, C]
        simp_rw [hterm]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [U, μ_U, prodDist_apply, ↓reduceIte, Bool.false_eq_true,
          Finset.sum_const_zero, add_zero]
        have h1 : ∀ y : S,
            (∑ g : S → S, (coin.p true * ν.p y) * prodRes.p g) = coin.p true * ν.p y := fun y => by
          rw [← Finset.mul_sum, prodRes.sum_one, mul_one]
        simp_rw [h1, ← Finset.mul_sum]
        simp [ν.sum_one, coin]
      exact lt_of_lt_of_le hε_pos (hε_eq.symm.le.trans hge)

/-- **Foss–Tweedie '98 Fundamental Characterization Theorem
(`fossTweedie98_cftp_iff_doeblin_uniform_ergodic`):**
For every finite Markov kernel `K : S → RatDist S`:
`HasCoalescingBlockSRS K ↔ HasDoeblinMinorization K ↔ IsUniformlyErgodic K`,
and any `1`-step coalescing backward SRS `HasCoalescingBackwardSRS K` implies all three. -/
theorem fossTweedie98_cftp_iff_doeblin_uniform_ergodic {S : Type} [Fintype S] [DecidableEq S]
    [Nonempty S] (K : S → RatDist S) :
    (HasCoalescingBlockSRS K ↔ HasDoeblinMinorization K) ∧
    (HasDoeblinMinorization K ↔ IsUniformlyErgodic K) ∧
    (HasCoalescingBackwardSRS K → IsUniformlyErgodic K) :=
  ⟨⟨coalescing_block_srs_implies_doeblin, doeblin_implies_coalescing_block_srs⟩,
   ⟨doeblin_implies_uniform_ergodic, uniform_ergodic_implies_doeblin⟩,
   fun hsrs => doeblin_implies_uniform_ergodic
     (coalescing_block_srs_implies_doeblin (coalescing_srs_implies_block_srs hsrs))⟩

/-- **Representation-Dependence Warning (`bijection_coupling_never_coalesces`):**
Even on a `2`-state chain with uniform `1/2` transitions (`K(x) = unifDist Bool`), choosing
bijective random maps (`f_0 = id`, `f_1 = Bool.not`) induces `K` identically yet NEVER coalesces
in any finite time `T`, showing why Foss–Tweedie equivalence uses existence of a coalescing SRS. -/
theorem bijection_coupling_never_coalesces :
    let C : RandomMapChain Bool Bool :=
      { f := fun x u => if u then !x else x
        μ := unifDist Bool }
    (∀ x : Bool, C.inducedKernel x = unifDist Bool) ∧
    (∀ (T : Nat) (us : Fin T → Bool), coalesced C.f T us = false) := by
  intro C
  refine ⟨fun x => ?_, fun T us => ?_⟩
  · ext y
    cases x <;> cases y <;> simp [C, RandomMapChain.inducedKernel, mapDist, unifDist]
  · rw [Bool.eq_false_iff]
    intro hc
    have heq := coalesced_iff.mp hc false true
    have hne : bwdEval C.f T us false ≠ bwdEval C.f T us true :=
      letac_injective_no_finite_coalescence (fun u x y h => by
        cases u <;> cases x <;> cases y <;> simp_all [C]) T us (by decide)
    exact hne heq

end FossTweedieCharacterization

/-! ## Section 3: `Häggström–Nelander '99` Crossed Anti-Monotone CFTP (`K_2` & `P_3`) -/

section AntiMonotoneCrossedCFTP

/-- Step-level antitonicity predicate: `x ≤ y → f y u ≤ f x u` for every innovation `u`. -/
def IsAntitoneStep {S U : Type} [PartialOrder S] (f : S → U → S) : Prop :=
  ∀ u : U, Antitone (fun x : S => f x u)

/-- Crossed envelope step `(l, h) ↦ (f h u, f l u)` for anti-monotone CFTP (`Häggström–Nelander '99`). -/
def crossedStep {S U : Type} (f : S → U → S) (u : U) (lh : S × S) : S × S :=
  (f lh.2 u, f lh.1 u)

/-- Backward crossed envelope iteration over `T` steps `us : Fin T → U`. -/
def bwdCrossedEval {S U : Type} (f : S → U → S) :
    ∀ T : Nat, (Fin T → U) → S × S → S × S
  | 0, _, lh => lh
  | T + 1, us, lh =>
      bwdCrossedEval f T (fun i => us i.castSucc) (crossedStep f (us (Fin.last T)) lh)

/-- `bwdCrossedEval` preserves interval inclusion `(l₁ ≤ l₂ ∧ h₂ ≤ h₁)`. -/
theorem bwdCrossedEval_interval_mono {S U : Type} [PartialOrder S] {f : S → U → S}
    (hant : IsAntitoneStep f) :
    ∀ (T : Nat) (us : Fin T → U) {l₁ l₂ h₁ h₂ : S},
      l₁ ≤ l₂ → h₂ ≤ h₁ →
      (bwdCrossedEval f T us (l₁, h₁)).1 ≤ (bwdCrossedEval f T us (l₂, h₂)).1 ∧
      (bwdCrossedEval f T us (l₂, h₂)).2 ≤ (bwdCrossedEval f T us (l₁, h₁)).2
  | 0, _, _, _, _, _, hl, hh => ⟨hl, hh⟩
  | T + 1, us, _, _, _, _, hl, hh =>
      bwdCrossedEval_interval_mono hant T (fun i => us i.castSucc)
        (hant (us (Fin.last T)) hh) (hant (us (Fin.last T)) hl)

/-- **Crossed Sandwich Invariant (`crossed_sandwich_invariant`):**
If `l ≤ x ≤ h`, then `(bwdCrossedEval f T us (l, h)).1 ≤ bwdEval f T us x ≤ (bwdCrossedEval f T us (l, h)).2`. -/
theorem crossed_sandwich_invariant {S U : Type} [PartialOrder S] {f : S → U → S}
    (hant : IsAntitoneStep f) :
    ∀ (T : Nat) (us : Fin T → U) {l x h : S},
      l ≤ x → x ≤ h →
      (bwdCrossedEval f T us (l, h)).1 ≤ bwdEval f T us x ∧
      bwdEval f T us x ≤ (bwdCrossedEval f T us (l, h)).2
  | 0, _, _, _, _, hlx, hxh => ⟨hlx, hxh⟩
  | T + 1, us, _, _, _, hlx, hxh =>
      crossed_sandwich_invariant hant T (fun i => us i.castSucc)
        (hant (us (Fin.last T)) hxh) (hant (us (Fin.last T)) hlx)

/-- **Monotonic Interval Nesting (`crossed_nested_interval`):**
Extending an anti-monotone CFTP window backward (`T → T + 1`) shrinks the bounding interval:
`L_T ≤ L_{T+1} ≤ U_{T+1} ≤ U_T`. -/
theorem crossed_nested_interval {S U : Type} [PartialOrder S] {f : S → U → S}
    (hant : IsAntitoneStep f) {bot top : S} (hbot : ∀ s : S, bot ≤ s)
    (htop : ∀ s : S, s ≤ top) (T : Nat) (us : Fin (T + 1) → U) :
    let lhT := bwdCrossedEval f T (fun i => us i.castSucc) (bot, top)
    let lhNext := bwdCrossedEval f (T + 1) us (bot, top)
    lhT.1 ≤ lhNext.1 ∧ lhNext.1 ≤ lhNext.2 ∧ lhNext.2 ≤ lhT.2 := by
  have hnest := bwdCrossedEval_interval_mono hant T (fun i => us i.castSucc)
    (hbot (f top (us (Fin.last T)))) (htop (f bot (us (Fin.last T))))
  have hord := crossed_sandwich_invariant hant (T + 1) us (hbot bot) (htop bot)
  exact ⟨hnest.1, hord.1.trans hord.2, hnest.2⟩

/-- **Crossed Envelope Coalescence Criterion (`crossed_coalesce_iff`):**
All states coalesce under anti-monotone `bwdEval f T us` iff `L_T = U_T`. -/
theorem crossed_coalesce_iff {S U : Type} [Fintype S] [DecidableEq S] [PartialOrder S]
    {f : S → U → S} (hant : IsAntitoneStep f) {bot top : S}
    (hbot : ∀ s : S, bot ≤ s) (htop : ∀ s : S, s ≤ top)
    (T : Nat) (us : Fin T → U) :
    coalesced f T us = true ↔
      (bwdCrossedEval f T us (bot, top)).1 = (bwdCrossedEval f T us (bot, top)).2 := by
  rw [coalesced_iff]
  have h_inv_x : ∀ x : S,
      (bwdCrossedEval f T us (bot, top)).1 ≤ bwdEval f T us x ∧
      bwdEval f T us x ≤ (bwdCrossedEval f T us (bot, top)).2 := fun x =>
    crossed_sandwich_invariant hant T us (hbot x) (htop x)
  constructor
  · intro hall
    -- Check `L_T` and `U_T` by parity of `T`: for `T = 0`, `bot = top`; for `T ≥ 1`, both endpoints
    -- are `bwdEval` of `bot` or `top`.
    have heq_bt : ∀ (n : Nat) (ws : Fin n → U) (l h : S),
        (bwdCrossedEval f n ws (l, h)).1 = bwdEval f n ws (if n % 2 = 0 then l else h) ∧
        (bwdCrossedEval f n ws (l, h)).2 = bwdEval f n ws (if n % 2 = 0 then h else l) := by
      intro n
      induction n with
      | zero => intro ws l h; simp [bwdCrossedEval, bwdEval]
      | succ n ih =>
          intro ws l h
          have hstep := ih (fun i => ws i.castSucc) (f h (ws (Fin.last n))) (f l (ws (Fin.last n)))
          change _ = bwdEval f n (fun i => ws i.castSucc) (f _ (ws (Fin.last n))) ∧
            _ = bwdEval f n (fun i => ws i.castSucc) (f _ (ws (Fin.last n)))
          rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
          · have hmod : (n + 1) % 2 = 1 := by omega
            simp only [bwdCrossedEval, crossedStep, hmod, hn0, ↓reduceIte, Nat.one_ne_zero] at hstep ⊢
            exact hstep
          · have hmod : (n + 1) % 2 = 0 := by omega
            simp only [bwdCrossedEval, crossedStep, hmod, hn1, ↓reduceIte, Nat.one_ne_zero] at hstep ⊢
            exact hstep
    obtain ⟨hl, hh⟩ := heq_bt T us bot top
    rw [hl, hh]
    exact hall _ _
  · intro heq x y
    have hx := h_inv_x x
    have hy := h_inv_x y
    have hcx : bwdEval f T us x = (bwdCrossedEval f T us (bot, top)).1 :=
      le_antisymm (hx.2.trans_eq heq.symm) hx.1
    have hcy : bwdEval f T us y = (bwdCrossedEval f T us (bot, top)).1 :=
      le_antisymm (hy.2.trans_eq heq.symm) hy.1
    exact hcx.trans hcy.symm

/-- Explicit single-site hardcore Glauber random-map update at `λ = 1`: resample `σ(v)` to `b`
if `v` has no occupied neighbors, and force `false` otherwise. -/
def hcGlauberMap {n : Nat} (G : SimpleGraphSpec n) (σ : Fin n → Bool) (vb : Fin n × Bool) :
    Fin n → Bool :=
  updateSpin σ vb.1 (if hasOccupiedNeighbor G σ vb.1 then false else vb.2)

/-- `RandomMapChain` realizing single-site hardcore Glauber dynamics at `λ = 1`. -/
def hcGlauberChain {n : Nat} (hn : 0 < n) (G : SimpleGraphSpec n) :
    RandomMapChain (Fin n → Bool) (Fin n × Bool) where
  f := hcGlauberMap G
  μ := @unifDist (Fin n × Bool) _ ⟨(⟨0, hn⟩, false)⟩

/-- `hcGlauberChain` induces `SpectralIndependenceCore.glauberKernel hn G 1` identically. -/
theorem hcGlauberChain_inducedKernel {n : Nat} (hn : 0 < n) (G : SimpleGraphSpec n) :
    (hcGlauberChain hn G).inducedKernel = glauberKernel hn G 1 (by norm_num) := by
  funext σ
  ext τ
  simp only [RandomMapChain.inducedKernel, mapDist, hcGlauberChain, glauberKernel, mixDist_apply,
    unifDist_apply, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_bool]
  simp only [singleSiteDist, hcGlauberMap, diracDist]
  have hhalf : (1 / (1 + (1 : ℚ))) = 1 / 2 := by norm_num
  have hcard : ((n : ℚ) * (2 : ℚ))⁻¹ = (n : ℚ)⁻¹ * (1 / 2) := by
    rw [mul_inv_rev]; norm_num; ring
  by_cases hnb : hasOccupiedNeighbor G σ v = false
  · simp only [hnb, Bool.false_eq_true, ↓reduceIte, hhalf]
    by_cases h1 : updateSpin σ v true = τ <;> by_cases h0 : updateSpin σ v false = τ
    · rw [h1, h0]; simp [Nat.cast_mul, Nat.cast_ofNat, hcard]; ring
    · have h0' : τ ≠ updateSpin σ v false := fun h => h0 h.symm
      rw [h1]; simp [h0, h0', Nat.cast_mul, Nat.cast_ofNat, hcard]
    · have h1' : τ ≠ updateSpin σ v true := fun h => h1 h.symm
      rw [h0]; simp [h1, h1', Nat.cast_mul, Nat.cast_ofNat, hcard]
    · have h1' : τ ≠ updateSpin σ v true := fun h => h1 h.symm
      have h0' : τ ≠ updateSpin σ v false := fun h => h0 h.symm
      simp [h1, h0, h1', h0']
  · have hbt : hasOccupiedNeighbor G σ v = true := Bool.eq_true_of_not_eq_false hnb
    simp only [hbt, ↓reduceIte, Bool.true_eq_false]
    by_cases h0 : updateSpin σ v false = τ
    · rw [h0]; simp [Nat.cast_mul, Nat.cast_ofNat, hcard]; ring
    · have h0' : τ ≠ updateSpin σ v false := fun h => h0 h.symm
      simp [h0, h0']

/-- **Componentwise Crossed Hardcore Glauber Envelope (`hcCrossedSiteStep`):**
For single-site antiferromagnetic Glauber updates `hcGlauberMap G`, updating site `v` with coin `b`
crosses only the neighbor-count monotonicity at site `v` while keeping un-updated sites `w ≠ v`
uncrossed (`L'_v` reads occupied neighbors of `U`, `U'_v` reads occupied neighbors of `L`). -/
def hcCrossedSiteStep {n : Nat} (G : SimpleGraphSpec n)
    (lh : (Fin n → Bool) × (Fin n → Bool)) (vb : Fin n × Bool) :
    (Fin n → Bool) × (Fin n → Bool) :=
  (updateSpin lh.1 vb.1 (if hasOccupiedNeighbor G lh.2 vb.1 then false else vb.2),
   updateSpin lh.2 vb.1 (if hasOccupiedNeighbor G lh.1 vb.1 then false else vb.2))

/-- Backward iteration of the componentwise crossed Glauber envelope `hcCrossedSiteStep`. -/
def bwdHcCrossedEval {n : Nat} (G : SimpleGraphSpec n) :
    ∀ T : Nat, (Fin T → Fin n × Bool) → (Fin n → Bool) × (Fin n → Bool) →
      (Fin n → Bool) × (Fin n → Bool)
  | 0, _, lh => lh
  | T + 1, us, lh =>
      bwdHcCrossedEval G T (fun i => us i.castSucc)
        (hcCrossedSiteStep G lh (us (Fin.last T)))

/-- Monotonicity of `hasOccupiedNeighbor G · v`:
`σ ≤ τ` implies `hasOccupiedNeighbor G σ v ≤ hasOccupiedNeighbor G τ v`. -/
private theorem hasOccupiedNeighbor_mono {n : Nat} (G : SimpleGraphSpec n) (v : Fin n)
    {σ τ : Fin n → Bool} (hστ : σ ≤ τ) (hσn : hasOccupiedNeighbor G σ v = true) :
    hasOccupiedNeighbor G τ v = true := by
  unfold hasOccupiedNeighbor at hσn ⊢
  simp only [List.any_eq_true, List.mem_finRange, Bool.and_eq_true, true_and] at hσn ⊢
  obtain ⟨u, hadj, hσu⟩ := hσn
  have hτu : τ u = true := by
    have hu := hστ u
    by_contra hne
    have hτf : τ u = false := Bool.eq_false_iff.mpr hne
    rw [hσu, hτf] at hu
    have hno : ¬ ((true : Bool) ≤ false) := by decide
    exact hno hu
  exact ⟨u, hadj, hτu⟩

/-- **Single-Site Crossed Hardcore Sandwich Step (`hcCrossedSiteStep_sandwich`):**
If `l ≤ σ ≤ h`, then `hcCrossedSiteStep G (l, h) vb` sandwiches `hcGlauberMap G σ vb`. -/
theorem hcCrossedSiteStep_sandwich {n : Nat} (G : SimpleGraphSpec n) (vb : Fin n × Bool)
    {l σ h : Fin n → Bool} (hlσ : l ≤ σ) (hσh : σ ≤ h) :
    (hcCrossedSiteStep G (l, h) vb).1 ≤ hcGlauberMap G σ vb ∧
    hcGlauberMap G σ vb ≤ (hcCrossedSiteStep G (l, h) vb).2 := by
  rcases vb with ⟨v, b⟩
  refine ⟨fun w => ?_, fun w => ?_⟩
  · by_cases hw : w = v
    · subst hw
      simp only [hcCrossedSiteStep, hcGlauberMap, updateSpin_same]
      by_cases hhn : hasOccupiedNeighbor G h w = true
      · simp [hhn]
      · have hσf : hasOccupiedNeighbor G σ w = false :=
          Bool.eq_false_iff.mpr fun hσt => hhn (hasOccupiedNeighbor_mono G w hσh hσt)
        simp [hhn, hσf]
    · simp only [hcCrossedSiteStep, hcGlauberMap, updateSpin_ne _ hw]
      exact hlσ w
  · by_cases hw : w = v
    · subst hw
      simp only [hcCrossedSiteStep, hcGlauberMap, updateSpin_same]
      by_cases hln : hasOccupiedNeighbor G l w = true
      · have hσn : hasOccupiedNeighbor G σ w = true := hasOccupiedNeighbor_mono G w hlσ hln
        simp [hln, hσn]
      · have hlf : hasOccupiedNeighbor G l w = false := Bool.eq_false_iff.mpr hln
        simp only [hlf, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact Bool.false_le _
        · exact le_rfl
    · simp only [hcCrossedSiteStep, hcGlauberMap, updateSpin_ne _ hw]
      exact hσh w

/-- **Multi-Step Hardcore Crossed Sandwich Invariant (`hcCrossed_sandwich_invariant`):**
Every configuration `σ` stays sandwiched between `(bwdHcCrossedEval G T us (l, h)).1` and `.2`. -/
theorem hcCrossed_sandwich_invariant {n : Nat} (G : SimpleGraphSpec n) :
    ∀ (T : Nat) (us : Fin T → Fin n × Bool) {l σ h : Fin n → Bool},
      l ≤ σ → σ ≤ h →
      (bwdHcCrossedEval G T us (l, h)).1 ≤ bwdEval (hcGlauberMap G) T us σ ∧
      bwdEval (hcGlauberMap G) T us σ ≤ (bwdHcCrossedEval G T us (l, h)).2
  | 0, _, _, _, _, hlσ, hσh => ⟨hlσ, hσh⟩
  | T + 1, us, _, _, _, hlσ, hσh => by
      have hs := hcCrossedSiteStep_sandwich G (us (Fin.last T)) hlσ hσh
      exact hcCrossed_sandwich_invariant G T (fun i => us i.castSucc) hs.1 hs.2

/-- If `bwdHcCrossedEval G T us (⊥, ⊤)` coalesces (`L_T = U_T`), all configurations coalesce under
single-site hardcore Glauber dynamics. -/
theorem hcCrossed_coalesce_of_eq {n : Nat} (G : SimpleGraphSpec n) (T : Nat)
    (us : Fin T → Fin n × Bool)
    (heq : (bwdHcCrossedEval G T us (fun _ => false, fun _ => true)).1 =
      (bwdHcCrossedEval G T us (fun _ => false, fun _ => true)).2) :
    coalesced (hcGlauberMap G) T us = true := by
  refine coalesced_iff.mpr fun x y => ?_
  have hx := hcCrossed_sandwich_invariant G T us (fun w => Bool.false_le (x w)) (fun w => Bool.le_true (x w))
  have hy := hcCrossed_sandwich_invariant G T us (fun w => Bool.false_le (y w)) (fun w => Bool.le_true (y w))
  have hcx : bwdEval (hcGlauberMap G) T us x =
      (bwdHcCrossedEval G T us (fun _ => false, fun _ => true)).1 :=
    le_antisymm (hx.2.trans_eq heq.symm) hx.1
  have hcy : bwdEval (hcGlauberMap G) T us y =
      (bwdHcCrossedEval G T us (fun _ => false, fun _ => true)).1 :=
    le_antisymm (hy.2.trans_eq heq.symm) hy.1
  exact hcx.trans hcy.symm

/-- Path graph `P_3` on `3` vertices (`0 - 1 - 2`). -/
def p3Graph : SimpleGraphSpec 3 where
  adj u v := decide ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
    (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1))
  symm u v := by fin_cases u <;> fin_cases v <;> decide
  irrefl u := by fin_cases u <;> decide

/-- Explicit `Fin 2 → Fin 2 × Bool` witness word `(1, true), (0, false)` coalescing `K_2`
hardcore Glauber dynamics in `2` steps via `bwdHcCrossedEval`. -/
private def k2WitnessWord : Fin 2 → Fin 2 × Bool :=
  fun i => if i = 0 then (1, true) else (0, false)

/-- Explicit `Fin 3 → Fin 3 × Bool` witness word `(2, false), (1, false), (0, false)` coalescing
`P_3` hardcore Glauber dynamics in `3` steps via `bwdHcCrossedEval`. -/
private def p3WitnessWord : Fin 3 → Fin 3 × Bool :=
  fun i => if i = 0 then (2, false) else if i = 1 then (1, false) else (0, false)

/-- **Exact `K_2` & `P_3` Crossed Anti-Monotone CFTP Witness
(`k2_and_p3_anti_monotone_cftp_witness`):**
1. On `k2Graph` at `λ = 1`, `hardcoreGibbs k2Graph 1` has exact `[1/3, 1/3, 1/3, 0]` probabilities on
   `[(F,F), (T,F), (F,T), (T,T)]` and is the stationary law of `glauberKernel`;
2. The `2`-step componentwise crossed envelope `bwdHcCrossedEval` on `k2Graph` coalesces
   (`L_2 = U_2`) with positive probability (`> 0`);
3. On `p3Graph` at `λ = 1`, `hardcorePartitionFn p3Graph 1 = 5` (`5` independent sets, `1/5` mass
   each, `0` on the `3` non-ISets) and `3`-step `bwdHcCrossedEval` sandwiches all `8`
   configurations and coalesces to `(F, F, F)` (`L_3 = U_3`) with positive probability. -/
theorem k2_and_p3_anti_monotone_cftp_witness :
    (let μK2 := hardcoreGibbs k2Graph 1 (by norm_num)
     μK2.p (fun _ => false) = 1 / 3 ∧
     μK2.p (fun i => if i = 0 then true else false) = 1 / 3 ∧
     μK2.p (fun i => if i = 0 then false else true) = 1 / 3 ∧
     μK2.p (fun _ => true) = 0 ∧
     IsStationary (glauberKernel (by omega) k2Graph 1 (by norm_num)) μK2 ∧
     0 < probEvent (iidDist (hcGlauberChain (by omega) k2Graph).μ 2)
       (coalesced (hcGlauberChain (by omega) k2Graph).f 2)) ∧
    ((indSetConfigs p3Graph).card = 5 ∧
     hardcorePartitionFn p3Graph 1 = 5 ∧
     (bwdHcCrossedEval p3Graph 3 p3WitnessWord
       (fun _ => false, fun _ => true)).1 =
     (bwdHcCrossedEval p3Graph 3 p3WitnessWord
       (fun _ => false, fun _ => true)).2 ∧
     0 < probEvent (iidDist (hcGlauberChain (by omega) p3Graph).μ 3)
       (coalesced (hcGlauberChain (by omega) p3Graph).f 3)) := by
  have hZ2 : hardcorePartitionFn k2Graph 1 = 3 := k2_hardcore_spectral_independence_witness.1
  have hk2_ff : (hardcoreGibbs k2Graph 1 (by norm_num)).p (fun _ => false) = 1 / 3 := by
    simp [hardcoreGibbs_apply, hZ2]
  have hk2_tf : (hardcoreGibbs k2Graph 1 (by norm_num)).p
      (fun i => if i = 0 then true else false) = 1 / 3 := by
    have h1 : isIndSetBool k2Graph (fun i => if i = 0 then true else false) = true := by decide
    have hs : indSetSize (fun i : Fin 2 => if i = 0 then true else false) = 1 := by decide
    rw [hardcoreGibbs_apply, hZ2, hardcoreWeight, h1, hs]
    norm_num
  have hk2_ft : (hardcoreGibbs k2Graph 1 (by norm_num)).p
      (fun i => if i = 0 then false else true) = 1 / 3 := by
    have h1 : isIndSetBool k2Graph (fun i => if i = 0 then false else true) = true := by decide
    have hs : indSetSize (fun i : Fin 2 => if i = 0 then false else true) = 1 := by decide
    rw [hardcoreGibbs_apply, hZ2, hardcoreWeight, h1, hs]
    norm_num
  have hk2_tt : (hardcoreGibbs k2Graph 1 (by norm_num)).p (fun _ => true) = 0 := by
    have h0 : isIndSetBool k2Graph (fun _ => true) = false := by decide
    simp [hardcoreGibbs_apply, hardcoreWeight, h0]
  have hk2_coal :
      0 < probEvent (iidDist (hcGlauberChain (by omega) k2Graph).μ 2)
        (coalesced (hcGlauberChain (by omega) k2Graph).f 2) := by
    have hw_eq :
        (bwdHcCrossedEval k2Graph 2 k2WitnessWord (fun _ => false, fun _ => true)).1 =
        (bwdHcCrossedEval k2Graph 2 k2WitnessWord (fun _ => false, fun _ => true)).2 := by
      decide
    have hcoal : coalesced (hcGlauberChain (by omega) k2Graph).f 2 k2WitnessWord = true :=
      hcCrossed_coalesce_of_eq k2Graph 2 k2WitnessWord hw_eq
    have hw_pos : 0 < (iidDist (hcGlauberChain (by omega) k2Graph).μ 2).p k2WitnessWord := by
      simp only [iidDist_apply, hcGlauberChain, unifDist_apply]
      positivity
    unfold probEvent
    have hle : (iidDist (hcGlauberChain (by omega) k2Graph).μ 2).p k2WitnessWord ≤
        ∑ us : Fin 2 → Fin 2 × Bool,
          if coalesced (hcGlauberChain (by omega) k2Graph).f 2 us = true then
            (iidDist (hcGlauberChain (by omega) k2Graph).μ 2).p us
          else 0 := by
      calc
        (iidDist (hcGlauberChain (by omega) k2Graph).μ 2).p k2WitnessWord
            = if coalesced (hcGlauberChain (by omega) k2Graph).f 2 k2WitnessWord = true then
                (iidDist (hcGlauberChain (by omega) k2Graph).μ 2).p k2WitnessWord else 0 := by
              simp [hcoal]
        _ ≤ _ := Finset.single_le_sum (f := fun us : Fin 2 → Fin 2 × Bool =>
              if coalesced (hcGlauberChain (by omega) k2Graph).f 2 us = true then
                (iidDist (hcGlauberChain (by omega) k2Graph).μ 2).p us
              else 0) (fun us _ => by
                by_cases hcu : coalesced (hcGlauberChain (by omega) k2Graph).f 2 us = true
                · simp only [hcu, ↓reduceIte]
                  exact (iidDist _ 2).nonneg _
                · simp [hcu]) (Finset.mem_univ k2WitnessWord)
    exact lt_of_lt_of_le hw_pos hle
  have hp3_card : (indSetConfigs p3Graph).card = 5 := by decide
  have hp3_Z : hardcorePartitionFn p3Graph 1 = 5 := by
    rw [hardcorePartitionFn_one_eq_card, hp3_card]; norm_num
  have hp3_eq :
      (bwdHcCrossedEval p3Graph 3 p3WitnessWord (fun _ => false, fun _ => true)).1 =
      (bwdHcCrossedEval p3Graph 3 p3WitnessWord (fun _ => false, fun _ => true)).2 := by
    decide
  have hp3_coal :
      0 < probEvent (iidDist (hcGlauberChain (by omega) p3Graph).μ 3)
        (coalesced (hcGlauberChain (by omega) p3Graph).f 3) := by
    have hcoal : coalesced (hcGlauberChain (by omega) p3Graph).f 3 p3WitnessWord = true :=
      hcCrossed_coalesce_of_eq p3Graph 3 p3WitnessWord hp3_eq
    have hw_pos : 0 < (iidDist (hcGlauberChain (by omega) p3Graph).μ 3).p p3WitnessWord := by
      simp only [iidDist_apply, hcGlauberChain, unifDist_apply]
      positivity
    unfold probEvent
    have hle : (iidDist (hcGlauberChain (by omega) p3Graph).μ 3).p p3WitnessWord ≤
        ∑ us : Fin 3 → Fin 3 × Bool,
          if coalesced (hcGlauberChain (by omega) p3Graph).f 3 us = true then
            (iidDist (hcGlauberChain (by omega) p3Graph).μ 3).p us
          else 0 := by
      calc
        (iidDist (hcGlauberChain (by omega) p3Graph).μ 3).p p3WitnessWord
            = if coalesced (hcGlauberChain (by omega) p3Graph).f 3 p3WitnessWord = true then
                (iidDist (hcGlauberChain (by omega) p3Graph).μ 3).p p3WitnessWord else 0 := by
              simp [hcoal]
        _ ≤ _ := Finset.single_le_sum (f := fun us : Fin 3 → Fin 3 × Bool =>
              if coalesced (hcGlauberChain (by omega) p3Graph).f 3 us = true then
                (iidDist (hcGlauberChain (by omega) p3Graph).μ 3).p us
              else 0) (fun us _ => by
                by_cases hcu : coalesced (hcGlauberChain (by omega) p3Graph).f 3 us = true
                · simp only [hcu, ↓reduceIte]
                  exact (iidDist _ 3).nonneg _
                · simp [hcu]) (Finset.mem_univ p3WitnessWord)
    exact lt_of_lt_of_le hw_pos hle
  exact ⟨⟨hk2_ff, hk2_tf, hk2_ft, hk2_tt, glauberKernel_stationary (by omega) k2Graph 1 (by norm_num),
      hk2_coal⟩,
    ⟨hp3_card, hp3_Z, hp3_eq, hp3_coal⟩⟩

end AntiMonotoneCrossedCFTP

/-! ## Section 4: `Murdoch–Green '98` Multigamma & Dominating Grid Discretization -/

section MurdochGreenMultigamma

/-- Finite `k`-component multigamma decomposition of a Markov kernel `M : S → RatDist S`
(`Murdoch–Green '98`): `M(x, y) = ∑_{j < k} c(x, j) · g_j(y) + (1 - ∑_j c(x, j)) · R(x, y)`. -/
structure MultigammaDecomposition (S : Type) [Fintype S] (k : Nat) where
  -- Target Markov transition kernel `M`.
  M : S → RatDist S
  -- Common minorizing component distributions `g_0, ..., g_{k-1}`.
  g : Fin k → RatDist S
  -- Nonnegative state-dependent mixing weights `c x j`.
  c : S → Fin k → ℚ
  -- Residual transition kernels `R x`.
  R : S → RatDist S
  -- Nonnegativity of weights `c x j`.
  c_nonneg : ∀ x j, 0 ≤ c x j
  -- Total component weight per state is at most `1`.
  c_sum_le : ∀ x, ∑ j : Fin k, c x j ≤ 1
  -- Exact kernel decomposition identity.
  decomp : ∀ x y : S,
    (M x).p y = (∑ j : Fin k, c x j * (g j).p y) + (1 - ∑ j : Fin k, c x j) * (R x).p y

/-- **Single-Component Gamma Coupler (`murdochGreen98_gamma_minorizer`):**
Whenever any multigamma component `j₀` admits a uniform positive minorization floor `ε ≤ c x j₀`,
`M` satisfies `1`-step Doeblin minorization `ε · g_{j₀}(y) ≤ M(x, y)`. -/
theorem murdochGreen98_gamma_minorizer {S : Type} [Fintype S] [DecidableEq S] {k : Nat}
    (D : MultigammaDecomposition S k) (j₀ : Fin k) {ε : ℚ} (hε : 0 < ε)
    (hfloor : ∀ x : S, ε ≤ D.c x j₀) :
    HasDoeblinMinorization D.M := by
  refine ⟨1, ε, D.g j₀, Nat.one_pos, hε, fun x y => ?_⟩
  simp only [markovRun, markovStep_diracDist]
  rw [D.decomp x y]
  have h1 : ε * (D.g j₀).p y ≤ D.c x j₀ * (D.g j₀).p y :=
    mul_le_mul_of_nonneg_right (hfloor x) ((D.g j₀).nonneg y)
  have h2 : D.c x j₀ * (D.g j₀).p y ≤ ∑ j : Fin k, D.c x j * (D.g j).p y :=
    Finset.single_le_sum (fun j _ => mul_nonneg (D.c_nonneg x j) ((D.g j).nonneg y))
      (Finset.mem_univ j₀)
  have h3 : 0 ≤ (1 - ∑ j : Fin k, D.c x j) * (D.R x).p y :=
    mul_nonneg (sub_nonneg.mpr (D.c_sum_le x)) ((D.R x).nonneg y)
  linarith

/-- **Total-Coverage Multigamma `k`-Image Collapse
(`murdochGreen98_total_multigamma_k_image_collapse`):**
When `∑ j, c(x, j) = 1` for every state `x`, coupling `M` via a common `k`-tuple of component draws
`Y : Fin k → S` (`Y_j ~ g_j`) and row-wise selector maps `s : S → Fin k` induces `M` identically
while collapsing the entire image of `S` onto the `k`-element set `{Y_0, ..., Y_{k-1}}` in `1` step. -/
theorem murdochGreen98_total_multigamma_k_image_collapse {S : Type} [Fintype S] [DecidableEq S]
    {k : Nat} (D : MultigammaDecomposition S k) (htot : ∀ x : S, ∑ j : Fin k, D.c x j = 1) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (C : RandomMapChain S U),
      (∀ x : S, C.inducedKernel x = D.M x) ∧
      ∀ u : U, ∃ img : Fin k → S, ∀ x : S, ∃ j : Fin k, C.f x u = img j := by
  let rowDist : S → RatDist (Fin k) := fun x =>
    { p := fun j => D.c x j
      nonneg := fun j => D.c_nonneg x j
      sum_one := htot x }
  let gProd : RatDist (Fin k → S) :=
    { p := fun ys => ∏ j : Fin k, (D.g j).p (ys j)
      nonneg := fun ys => Finset.prod_nonneg fun j _ => (D.g j).nonneg (ys j)
      sum_one := by
        rw [← Fintype.prod_sum (fun j s => (D.g j).p s)]
        exact Finset.prod_eq_one fun j _ => (D.g j).sum_one }
  let sProd : RatDist (S → Fin k) :=
    { p := fun sel => ∏ x : S, (rowDist x).p (sel x)
      nonneg := fun sel => Finset.prod_nonneg fun x _ => (rowDist x).nonneg (sel x)
      sum_one := by
        rw [← Fintype.prod_sum (fun x j => (rowDist x).p j)]
        exact Finset.prod_eq_one fun x _ => (rowDist x).sum_one }
  let U := (Fin k → S) × (S → Fin k)
  let C : RandomMapChain S U :=
    { f := fun x u => u.1 (u.2 x)
      μ := prodDist gProd sProd }
  refine ⟨U, inferInstance, inferInstance, C, fun x => ?_, fun u => ⟨u.1, fun x => ⟨u.2 x, rfl⟩⟩⟩
  ext z
  simp only [RandomMapChain.inducedKernel, mapDist, C]
  rw [Fintype.sum_prod_type, D.decomp x z, htot x, sub_self, zero_mul, add_zero]
  simp only [prodDist_apply]
  have hsplit : ∀ ys : Fin k → S,
      (∑ sel : S → Fin k, if ys (sel x) = z then gProd.p ys * sProd.p sel else 0) =
        gProd.p ys * ∑ j : Fin k, if ys j = z then D.c x j else 0 := fun ys => by
    have hfac :
        (∑ sel : S → Fin k, if ys (sel x) = z then gProd.p ys * sProd.p sel else 0) =
          gProd.p ys * ∑ sel : S → Fin k, if ys (sel x) = z then sProd.p sel else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun sel _ => by split_ifs <;> ring
    rw [hfac]
    congr 1
    have hprod_sel :
        (∑ sel : S → Fin k, if ys (sel x) = z then sProd.p sel else 0) =
          ∑ sel : S → Fin k, ∏ w : S,
            if w = x then (if ys (sel w) = z then (rowDist w).p (sel w) else 0)
            else (rowDist w).p (sel w) := by
      refine Finset.sum_congr rfl fun sel _ => ?_
      by_cases hys : ys (sel x) = z
      · simp only [hys, ↓reduceIte, sProd]
        refine (Finset.prod_congr rfl fun w _ => ?_).symm
        by_cases hw : w = x
        · subst hw; simp [hys]
        · simp [hw]
      · simp only [hys, ↓reduceIte]
        exact (Finset.prod_eq_zero (Finset.mem_univ x) (by simp [hys])).symm
    rw [hprod_sel, ← Fintype.prod_sum (fun w j =>
      if w = x then (if ys j = z then (rowDist w).p j else 0) else (rowDist w).p j)]
    have hcoord : ∀ w : S,
        (∑ j : Fin k,
          if w = x then (if ys j = z then (rowDist w).p j else 0) else (rowDist w).p j) =
          if w = x then (∑ j : Fin k, if ys j = z then D.c x j else 0) else 1 := fun w => by
      by_cases hw : w = x
      · subst hw; simp [rowDist]
      · simp only [hw, ↓reduceIte, (rowDist w).sum_one]
    simp_rw [hcoord]
    exact Fintype.prod_ite_eq' x (fun _ => ∑ j : Fin k, if ys j = z then D.c x j else 0)
  simp_rw [hsplit]
  have hswap :
      ∑ ys : Fin k → S, gProd.p ys * ∑ j : Fin k, (if ys j = z then D.c x j else 0) =
        ∑ j : Fin k, D.c x j * ∑ ys : Fin k → S, if ys j = z then gProd.p ys else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ys _ => by
      split_ifs <;> ring
  rw [hswap]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hgmarg :
      (∑ ys : Fin k → S, if ys j = z then gProd.p ys else 0) = (D.g j).p z := by
    have hprod_g :
        (∑ ys : Fin k → S, if ys j = z then gProd.p ys else 0) =
          ∑ ys : Fin k → S, ∏ i : Fin k,
            if i = j then (if ys i = z then (D.g i).p (ys i) else 0) else (D.g i).p (ys i) := by
      refine Finset.sum_congr rfl fun ys _ => ?_
      by_cases hyz : ys j = z
      · simp only [hyz, ↓reduceIte, gProd]
        refine (Finset.prod_congr rfl fun i _ => ?_).symm
        by_cases hi : i = j
        · subst hi; simp [hyz]
        · simp [hi]
      · simp only [hyz, ↓reduceIte]
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hyz])).symm
    rw [hprod_g, ← Fintype.prod_sum (fun i s =>
      if i = j then (if s = z then (D.g i).p s else 0) else (D.g i).p s)]
    have hcoord : ∀ i : Fin k,
        (∑ s : S, if i = j then (if s = z then (D.g i).p s else 0) else (D.g i).p s) =
          if i = j then (D.g j).p z else 1 := fun i => by
      by_cases hi : i = j
      · subst hi
        simp only [↓reduceIte]
        have h2 : ∀ s : S,
            (if s = z then (D.g i).p s else 0) = if z = s then (D.g i).p s else 0 :=
          fun s => by
            by_cases hs : s = z
            · simp [hs]
            · simp [hs, Ne.symm hs]
        simp_rw [h2]
        simp
      · simp only [hi, ↓reduceIte, (D.g i).sum_one]
    simp_rw [hcoord]
    simp
  exact hgmarg

/-- Discrete floor grid approximation `⌊x · M⌋ / M` for `M ≥ 1` (`Murdoch–Green '98`). -/
def gridFloor (M : Nat) (x : ℚ) : ℚ := ((x * (M : ℚ)).floor : ℚ) / (M : ℚ)

/-- Discrete ceiling grid approximation `⌈x · M⌉ / M` for `M ≥ 1` (`Murdoch–Green '98`). -/
def gridCeil (M : Nat) (x : ℚ) : ℚ := ((-(-(x * (M : ℚ))).floor : Int) : ℚ) / (M : ℚ)

/-- `gridFloor M x ≤ x ≤ gridCeil M x` and `gridCeil M x - gridFloor M x ≤ 1 / M` for `M ≥ 1`. -/
theorem gridFloor_le_self_le_gridCeil {M : Nat} (hM : 0 < M) (x : ℚ) :
    gridFloor M x ≤ x ∧ x ≤ gridCeil M x ∧ gridCeil M x - gridFloor M x ≤ 1 / (M : ℚ) := by
  have hMpos : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr hM
  have hfl : ((x * (M : ℚ)).floor : ℚ) ≤ x * (M : ℚ) := Rat.floor_le _
  have hce : x * (M : ℚ) ≤ ((-(-(x * (M : ℚ))).floor : Int) : ℚ) := by
    have hneg : ((-(x * (M : ℚ))).floor : ℚ) ≤ -(x * (M : ℚ)) := Rat.floor_le _
    push_cast
    linarith
  have hdiff : ((-(-(x * (M : ℚ))).floor : Int) : ℚ) - ((x * (M : ℚ)).floor : ℚ) ≤ 1 := by
    have hlt1 : x * (M : ℚ) < (((x * (M : ℚ)).floor + 1 : Int) : ℚ) := Rat.lt_floor_add_one _
    have hlt2 : -(x * (M : ℚ)) < (((-(x * (M : ℚ))).floor + 1 : Int) : ℚ) := Rat.lt_floor_add_one _
    have hsum : (0 : ℚ) < (((x * (M : ℚ)).floor + (-(x * (M : ℚ))).floor + 2 : Int) : ℚ) := by
      push_cast at hlt1 hlt2 ⊢
      linarith
    have hposZ : (0 : Int) < (x * (M : ℚ)).floor + (-(x * (M : ℚ))).floor + 2 := by
      exact_mod_cast hsum
    have hc1 : -(-(x * (M : ℚ))).floor ≤ (x * (M : ℚ)).floor + 1 := by omega
    have hc1Q : ((-(-(x * (M : ℚ))).floor : Int) : ℚ) ≤ (((x * (M : ℚ)).floor + 1 : Int) : ℚ) := by
      exact_mod_cast hc1
    push_cast at hc1Q ⊢
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold gridFloor; rw [div_le_iff₀ hMpos]; exact hfl
  · unfold gridCeil; rw [le_div_iff₀ hMpos]; exact hce
  · unfold gridCeil gridFloor
    rw [← sub_div, div_le_div_iff_of_pos_right hMpos]
    exact hdiff

/-- **Dominating Grid Discretization Envelope (`murdochGreen98_grid_dominating_envelope`):**
For any monotone step map `φ : ℚ → U → ℚ`, propagating discrete lower/upper grid envelopes
`gridFloor M (φ · u)` and `gridCeil M (φ · u)` from `(l, h)` maintains `L_T ≤ bwdEval φ T us x ≤ U_T`
for every continuous/rational initial state `x ∈ [l, h]`, guaranteeing exact `0` discretization error
when `L_T = U_T`. -/
theorem murdochGreen98_grid_dominating_envelope {U : Type} {φ : ℚ → U → ℚ}
    (hmono : IsMonotoneStep φ) {M : Nat} (hM : 0 < M) :
    ∀ (T : Nat) (us : Fin T → U) {l x h : ℚ},
      l ≤ x → x ≤ h →
      bwdEval (fun s u => gridFloor M (φ s u)) T us l ≤ bwdEval φ T us x ∧
      bwdEval φ T us x ≤ bwdEval (fun s u => gridCeil M (φ s u)) T us h
  | 0, _, _, _, _, hlx, hxh => ⟨hlx, hxh⟩
  | T + 1, us, l, x, h, hlx, hxh => by
      have hfl := (gridFloor_le_self_le_gridCeil hM (φ l (us (Fin.last T)))).1
      have hce := (gridFloor_le_self_le_gridCeil hM (φ h (us (Fin.last T)))).2.1
      have hl_step : gridFloor M (φ l (us (Fin.last T))) ≤ φ x (us (Fin.last T)) :=
        hfl.trans (hmono (us (Fin.last T)) hlx)
      have hh_step : φ x (us (Fin.last T)) ≤ gridCeil M (φ h (us (Fin.last T))) :=
        (hmono (us (Fin.last T)) hxh).trans hce
      exact murdochGreen98_grid_dominating_envelope hmono hM T (fun i => us i.castSucc)
        hl_step hh_step

end MurdochGreenMultigamma

end PNP.FossTweedieBackwardSRSAndAntiCFTPCore
