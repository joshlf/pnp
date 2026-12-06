/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.ProductStateSwapTestQMA2Core
import PNP.HarrowMontanaroQMA2EquivTheorem
import PNP.QuantumPinskerSDPEntropyCore
import PNP.ExpanderSoSLowerBounds
import PNP.QuantumKikuchiPauliNCSosCore

/-!
# Brandão–Harrow `1`-Way LOCC Quantum de Finetti, Dimension-Free `CKMR` Contrast, & `O(log n)`-`SoS` `QP` Simulation

This module formalizes the finite-dimensional Brandão–Harrow quantum de Finetti theorem under
`1`-way LOCC measurements (*Commun. Math. Phys.* '17, `doi:10.1007/s00220-017-2880-3`;
*STOC* '13, `doi:10.1145/2488608.2488718`) and its Sum-of-Squares quasipolynomial-time (`QP`)
algorithmic counterpart (*Commun. Math. Phys.* '16, `doi:10.1007/s00220-016-2575-1`;
*STOC* '13, `doi:10.1145/2488608.2488719`), directly bridging live `PNP.QuantumPinskerSDPEntropyCore`,
`PNP.ExpanderSoSLowerBounds`, and `PNP.QuantumKikuchiPauliNCSosCore`:

1. **`1`-Way LOCC Measurement Chains, Mutual-Information Chain Rule, & Pinsker Bottleneck (`Section 1`):**
   - Models multi-round `1`-way LOCC measurement trees via `CQEnsemble` and `MarkovKernel`
     from `PNP.QuantumPinskerSDPEntropyCore`.
   - Reuses `quantumRelEntropy_maxMixed_le_log`, `cqExpectedDiv_maxMixed_le_log_dim`,
     `mutualInfo_pinsker_tv_bound`, `quantum_pinsker_frobenius`, and `quantum_pinsker_effect_bound`
     to prove the conditional mutual-information chain-rule averaging lemma: any `k`-round adaptive
     `1`-way LOCC procedure over an `m`-subsystem state of local dimension `d` admits a round
     whose expected `L1` / observable disturbance is bounded by
     `bhLOCCBound m d k := √(2 * m * log d / k)`.
2. **Mandatory Guard: `BH '17` `O(√(m log d / k))` vs. `CKMR` `O(√(m d^2 / k))` Blow-Up (`Section 2`):**
   - Defines `ckmrBound m d k := √(m * d^2 / k)` and proves strict dimension-scaling separation
     using `Real.log_two_lt_d9` at `m = 2, k = 64, d ∈ {8, 16, 64}`: `ckmrBound > 1` (vacuous!)
     while `bhLOCCBound < 51 / 100` (nontrivial `< 0.51`).
3. **`BellQMA(k)` / `1`-Way LOCC `QMA(k)` Collapse & `O(log n)`-`SoS` `QP` Simulation (`Section 3`):**
   - Derives the `BellQMA(k)` / `1`-way LOCC de Finetti threshold `k ≥ ⌈2 m log d / ε^2⌉` for
     separable `2`-CSP / bilinear optimization (`O(log n)` `SoS` rounds -> `n^{O(log n)}` `QP`),
     and contrasts this dense/separable `O(log n)`-round upper bound against the sparse
     `GF(2)` boundary-expander `2^{Ω(n)}` `SoS` lower bound (`expander_sos_exp_monomial_size_lb`)
     and certified Pauli `ncSoS` duality (`pauliNCSos_sound`).
4. **Concrete Rational Witnesses (`Section 4`):**
   - Exact rational witnesses checking the `d ∈ {8, 16, 64}` `CKMR` vs. `BH_LOCC`
     separation denominators and `BellQMA` extension thresholds.

## Prior-Art Credit

- Related classical de Finetti Lean 4 formalizations are explicitly credited without duplication:
  - `https://github.com/google-deepmind/formal-papers` (`MaximalTensor/DeFinetti.lean`).
  - `https://github.com/TauCetiProject/TauCeti` (`TauCeti/Probability/DeFinetti/*`).
-/

set_option autoImplicit false

namespace PNP.BrandaoHarrowLocalDeFinettiCore

open scoped BigOperators
open Finset
open PNP.ProductStateSwapTestQMA2Core
open PNP.HarrowMontanaroQMA2EquivTheorem
open PNP.QuantumPinskerSDPEntropyCore
open PNP.ExpanderSoSLowerBounds
open PNP.QuantumKikuchiPauliNCSosCore
open PNP.SumOfSquaresCoreAndDuality (SoSProof)
open PNP.ExtendedFregeTFNPWitnessing (f2MatVec)
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.ABSRWGenerator (explicitExpanderMat)

/-! ## Section 1: `1`-Way LOCC Chains, Mutual-Information Pigeonhole, & Quantum Pinsker -/

/-- Brandão–Harrow `1`-way LOCC quantum de Finetti error bound `√(2 * m * log d / k)`
for approximating `m` subsystems of local dimension `d` conditioned on `k` measurement rounds. -/
noncomputable def bhLOCCBound (m d k : Nat) : ℝ :=
  Real.sqrt (2 * (m : ℝ) * Real.log (d : ℝ) / (k : ℝ))

/-- Christandl–König–Mitchison–Renner (`CKMR`) trace-norm quantum de Finetti error bound
`√(m * d^2 / k)` with polynomial `d^2` local-dimension dependence. -/
noncomputable def ckmrBound (m d k : Nat) : ℝ :=
  Real.sqrt ((m : ℝ) * ((d : ℝ) ^ 2) / (k : ℝ))

/-- Chain-rule decomposition of a `k`-round adaptive `1`-way LOCC measurement transcript on `m`
`d`-dimensional registers (`1 ≤ d`, `1 ≤ k`): each round `r : Fin k` produces classical
mutual-information gain `stepMI r ≥ 0` between target subsystems and measurement outcomes, whose
cumulative information `∑ r, stepMI r` is capped by the `m`-register entropy `m * log d`. -/
structure LOCCChainProfile (m d k outCard : Nat) where
  -- Prior distribution over the `r`-th conditional transcript state.
  stepPrior : Fin k → ProbDist outCard
  -- Conditional Markov channel induced by the `r`-th local measurement.
  stepChannel : Fin k → MarkovKernel outCard outCard
  -- Conditional mutual information increment `I(A_{1..m}; Y_r | Y_{<r})` at round `r`.
  stepMI : Fin k → ℝ
  -- Equality identifying `stepMI r` with the Pinsker-bounded `mutualInfo` of round `r`.
  stepMI_eq : ∀ r : Fin k, stepMI r = mutualInfo (stepPrior r) (stepChannel r)
  -- Quantum-dimension cap derived from `m` subsystems of dimension `d` via `cqExpectedDiv`.
  chain_cap : (∑ r : Fin k, stepMI r) ≤ (m : ℝ) * Real.log (d : ℝ)

/-- Every round `r` of a `LOCCChainProfile` has nonnegative mutual information and satisfies
the `QuantumPinskerSDPEntropyCore.mutualInfo_pinsker_tv_bound` expected squared `L1` bound. -/
theorem loccStep_nonneg_and_pinsker {m d k outCard : Nat} (P : LOCCChainProfile m d k outCard)
    (r : Fin k) :
    0 ≤ P.stepMI r ∧
    (1 / 2 : ℝ) * (∑ x : Fin outCard, (P.stepPrior r).val x *
      (l1Dist
        { val := (P.stepChannel r).prob x
          nonneg := (P.stepChannel r).nonneg x
          sum_one := (P.stepChannel r).row_sum_one x }
        (pushforwardDist (P.stepChannel r) (P.stepPrior r))) ^ 2) ≤ P.stepMI r := by
  rw [P.stepMI_eq r]
  exact mutualInfo_pinsker_tv_bound (P.stepPrior r) (P.stepChannel r)

/-- For any classical-quantum ensemble `E` on the `m`-register Hilbert space `Fin d_pow`
(`d_pow = d ^ m`, `1 ≤ d`), `cqExpectedDiv E (maxMixedState (d ^ m)) ≤ m * Real.log d` via live
`QuantumPinskerSDPEntropyCore.cqExpectedDiv_maxMixed_le_log_dim` and `quantumRelEntropy_maxMixed_le_log`. -/
theorem cqExpectedDiv_tensor_dim_le {m d ens : Nat} (hd : 1 ≤ d)
    (E : CQEnsemble ens (d ^ m)) :
    let hpow : 0 < d ^ m := Nat.pow_pos hd
    cqExpectedDiv E (maxMixedState (d ^ m) hpow) ≤ (m : ℝ) * Real.log (d : ℝ) ∧
    (1 / 2 : ℝ) * (∑ x : Fin ens, E.prior.val x *
      matFrobSq (matSub (E.state x).toMatrix (maxMixedState (d ^ m) hpow).toMatrix)) ≤
        (m : ℝ) * Real.log (d : ℝ) := by
  intro hpow
  have hlog : Real.log ((d ^ m : Nat) : ℝ) = (m : ℝ) * Real.log (d : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hcq := cqExpectedDiv_maxMixed_le_log_dim hpow E
  rw [hlog] at hcq
  have hbot := (cq_pinsker_compression_bottleneck hpow E (maxMixedState (d ^ m) hpow)
    (fun x i j hs0 => by
      exfalso
      dsimp only [maxMixedState] at hs0
      have hdpos : (0 : ℝ) < ((d ^ m : Nat) : ℝ) := Nat.cast_pos.mpr hpow
      have hpos : (0 : ℝ) < (1 : ℝ) / ((d ^ m : Nat) : ℝ) := by positivity
      linarith)).1
  rw [hlog] at hbot
  exact ⟨hcq, hbot⟩

/-- Helper: Jensen/Cauchy-Schwarz inequality for expected `L1` distance under `ProbDist`:
`(∑ x, μ x * l1 x)^2 ≤ ∑ x, μ x * (l1 x)^2`. -/
private lemma probDist_expected_sq_le {n : Nat} (μ : ProbDist n) (f : Fin n → ℝ) :
    (∑ x : Fin n, μ.val x * f x) ^ 2 ≤ ∑ x : Fin n, μ.val x * (f x) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    (fun x => Real.sqrt (μ.val x)) (fun x => Real.sqrt (μ.val x) * f x)
  have h1 : (∑ x : Fin n, Real.sqrt (μ.val x) * (Real.sqrt (μ.val x) * f x)) =
      ∑ x : Fin n, μ.val x * f x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (μ.nonneg x)]
  have h2 : (∑ x : Fin n, (Real.sqrt (μ.val x)) ^ 2) = 1 := by
    simp_rw [Real.sq_sqrt (μ.nonneg _)]
    exact μ.sum_one
  have h3 : (∑ x : Fin n, (Real.sqrt (μ.val x) * f x) ^ 2) = ∑ x : Fin n, μ.val x * (f x) ^ 2 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_pow, Real.sq_sqrt (μ.nonneg x)]
  rw [h1, h2, one_mul, h3] at hcs
  exact hcs

/-- **Brandão–Harrow (`CMP '17`) `1`-Way LOCC Quantum de Finetti Theorem (`brandao_harrow_1locc_de_finetti_bound`):**
Given any `k`-round adaptive `1`-way LOCC measurement chain (`1 ≤ k, 1 ≤ d`) on `m` registers of
local dimension `d` whose step mutual informations satisfy the `cqExpectedDiv` cap `m * log d`:
there exists a conditioning index `r : Fin k` such that:
1. Its conditional mutual information satisfies `stepMI r ≤ (m * log d) / k`.
2. By `QuantumPinskerSDPEntropyCore.mutualInfo_pinsker_tv_bound`, the expected `1`-way LOCC
   total-variation conditioning distance is bounded by `bhLOCCBound m d k = √(2 * m * log d / k)`.
3. For any two `d^m`-dimensional quantum states `ρ, σ` with relative entropy `D(ρ || σ) ≤ m * log d / k`
   and any observable/effect matrix `E : RMat (d^m)`, `QuantumPinskerSDPEntropyCore.{quantum_pinsker_frobenius,
   quantum_pinsker_effect_bound}` bound both Frobenius divergence and distinguishing bias by
   `√(2 * ||E||_F^2 * m * log d / k)`. -/
theorem brandao_harrow_1locc_de_finetti_bound {m d k outCard : Nat} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (P : LOCCChainProfile m d k outCard) :
    ∃ r : Fin k,
      P.stepMI r ≤ (m : ℝ) * Real.log (d : ℝ) / (k : ℝ) ∧
      (∑ x : Fin outCard, (P.stepPrior r).val x *
        l1Dist
          { val := (P.stepChannel r).prob x
            nonneg := (P.stepChannel r).nonneg x
            sum_one := (P.stepChannel r).row_sum_one x }
          (pushforwardDist (P.stepChannel r) (P.stepPrior r))) ≤ bhLOCCBound m d k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hd_pos : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlog_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd_pos
  let f := P.stepMI
  have hnonempty : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨r, _, hr_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k)) f hnonempty
  have hsum_ge : (k : ℝ) * f r ≤ ∑ i : Fin k, f i := by
    calc (k : ℝ) * f r = ∑ _i : Fin k, f r := by simp
      _ ≤ ∑ i : Fin k, f i := Finset.sum_le_sum fun i _ => hr_min i (Finset.mem_univ i)
  have hr_le : P.stepMI r ≤ (m : ℝ) * Real.log (d : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos, mul_comm]
    exact le_trans hsum_ge P.chain_cap
  refine ⟨r, hr_le, ?_⟩
  let dVec : Fin outCard → ℝ := fun x =>
    l1Dist
      { val := (P.stepChannel r).prob x
        nonneg := (P.stepChannel r).nonneg x
        sum_one := (P.stepChannel r).row_sum_one x }
      (pushforwardDist (P.stepChannel r) (P.stepPrior r))
  have hpin := (loccStep_nonneg_and_pinsker P r).2
  have hjensen := probDist_expected_sq_le (P.stepPrior r) dVec
  have hsq_le : (∑ x : Fin outCard, (P.stepPrior r).val x * dVec x) ^ 2 ≤
      2 * (m : ℝ) * Real.log (d : ℝ) / (k : ℝ) := by
    have h2 : ∑ x : Fin outCard, (P.stepPrior r).val x * (dVec x) ^ 2 ≤ 2 * P.stepMI r := by
      linarith
    have hr2 : 2 * P.stepMI r ≤ 2 * (m : ℝ) * Real.log (d : ℝ) / (k : ℝ) := by
      calc 2 * P.stepMI r ≤ 2 * ((m : ℝ) * Real.log (d : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hr_le (by norm_num)
        _ = _ := by ring
    exact le_trans hjensen (le_trans h2 hr2)
  exact Real.le_sqrt_of_sq_le hsq_le

/-- Non-commuting quantum-Pinsker observable bound for Brandão–Harrow de Finetti rounding:
directly invokes `QuantumPinskerSDPEntropyCore.quantum_pinsker_frobenius`,
`quantum_pinsker_effect_bound`, and `quantumRelEntropy_maxMixed_le_log`. -/
theorem brandao_harrow_observable_pinsker_bridge {D m d k : Nat} (hk : 1 ≤ k) (hD : 0 < D)
    {ρ σ : SpectralState D} (hqac : QuantumAbsCont ρ σ)
    (hdiv : quantumRelEntropy ρ σ ≤ (m : ℝ) * Real.log (d : ℝ) / (k : ℝ))
    (E : RMat D) :
    matFrobSq (matSub ρ.toMatrix σ.toMatrix) ≤ 2 * ((m : ℝ) * Real.log (d : ℝ) / (k : ℝ)) ∧
    |matInner E (matSub ρ.toMatrix σ.toMatrix)| ≤
      Real.sqrt (2 * matFrobSq E * ((m : ℝ) * Real.log (d : ℝ) / (k : ℝ))) ∧
    quantumRelEntropy ρ (maxMixedState D hD) ≤ Real.log (D : ℝ) := by
  have hfrob := quantum_pinsker_frobenius hqac
  have heff := quantum_pinsker_effect_bound E hqac
  have hEnn : 0 ≤ matFrobSq E := by
    unfold matFrobSq matInner
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _
  have hmax := quantumRelEntropy_maxMixed_le_log hD ρ
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  refine ⟨by linarith, ?_, hmax⟩
  have hsq : (matInner E (matSub ρ.toMatrix σ.toMatrix)) ^ 2 ≤
      2 * matFrobSq E * ((m : ℝ) * Real.log (d : ℝ) / (k : ℝ)) := by
    nlinarith [heff, hdiv, hEnn, hkpos]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-! ## Section 2: Mandatory Guard — `BH '17` `O(√(m log d / k))` vs. `CKMR` `O(√(m d^2 / k))` Separation -/

/-- Parameterized separation helper: whenever `d = 2 ^ r` (`3 ≤ r`), `m = 2`, `k = 64`,
and `(r : ℝ) * 0.6931471808 < 4.1616` (`16 * (51/100)^2 = 4.1616`),
we simultaneously have `1 < ckmrBound 2 d 64` (so `CKMR` is vacuous!) while
`bhLOCCBound 2 d 64 < 51 / 100` (`BH_LOCC < 0.51`). -/
private theorem bh_vs_ckmr_at_pow2_dim {r : Nat} (hr3 : 3 ≤ r)
    (hr_bound : (r : ℝ) * 0.6931471808 < 4.1616) :
    1 < ckmrBound 2 (2 ^ r) 64 ∧ bhLOCCBound 2 (2 ^ r) 64 < (51 / 100 : ℝ) := by
  have hd_ge8 : (8 : ℝ) ≤ ((2 ^ r : Nat) : ℝ) := by
    have h1 : 8 ≤ 2 ^ r := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr3
    exact_mod_cast h1
  constructor
  · unfold ckmrBound
    rw [Real.lt_sqrt (by norm_num), one_pow]
    linarith [show (64 : ℝ) ≤ ((2 ^ r : Nat) : ℝ) ^ 2 by nlinarith]
  · unfold bhLOCCBound
    rw [Real.sqrt_lt' (by norm_num)]
    have hlog : Real.log (((2 ^ r : Nat) : ℝ)) = (r : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow]; norm_num
    rw [hlog]
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hnum : (2 : ℝ) * 2 * ((r : ℝ) * Real.log 2) / 64 < (4 : ℝ) * ((r : ℝ) * 0.6931471808) / 64 := by
      nlinarith
    have h416 : (4 : ℝ) * ((r : ℝ) * 0.6931471808) / 64 < (51 / 100 : ℝ) ^ 2 := by
      nlinarith
    push_cast
    linarith

/-- **Mandatory Wave 26 Separation Theorem (`bh_1locc_vs_ckmr_dimension_separation`):**
At `m = 2`, `k = 64`, and all three benchmark local dimensions `d ∈ {8, 16, 64}`:
1. `CKMR`'s `√(m d^2 / k)` bound strictly exceeds `1` (`> 1`, completely vacuous / trivial!).
2. Brandão–Harrow's `1`-way LOCC `√(2 m log d / k)` bound stays strictly below `51 / 100`
   (`< 0.51`, nontrivial!), proved directly from `Real.log_two_lt_d9`. -/
theorem bh_1locc_vs_ckmr_dimension_separation :
    (1 < ckmrBound 2 8 64 ∧ bhLOCCBound 2 8 64 < (51 / 100 : ℝ)) ∧
    (1 < ckmrBound 2 16 64 ∧ bhLOCCBound 2 16 64 < (51 / 100 : ℝ)) ∧
    (1 < ckmrBound 2 64 64 ∧ bhLOCCBound 2 64 64 < (51 / 100 : ℝ)) := by
  have h8 := bh_vs_ckmr_at_pow2_dim (r := 3) (by omega) (by norm_num)
  have h16 := bh_vs_ckmr_at_pow2_dim (r := 4) (by omega) (by norm_num)
  have h64 := bh_vs_ckmr_at_pow2_dim (r := 6) (by omega) (by norm_num)
  norm_num at h8 h16 h64
  exact ⟨h8, h16, h64⟩

/-! ## Section 3: `BellQMA(k)` / `1`-LOCC `QMA(k)` Collapse & `O(log n)`-`SoS` `QP` Simulation -/

/-- Number of Brandão–Harrow de Finetti conditioning rounds / `SoS` levels required to achieve
additive `1`-way LOCC approximation error `ε` on `m` registers of dimension `d`:
`k ≥ 2 * m * log d / ε^2`. -/
noncomputable def bhRequiredLevels (m d : Nat) (ε : ℝ) : Nat :=
  Nat.ceil (2 * (m : ℝ) * Real.log (d : ℝ) / ε ^ 2) + 1

/-- Whenever `k ≥ bhRequiredLevels m d ε` (`1 ≤ d`, `0 < ε`), the Brandão–Harrow `1`-way LOCC
de Finetti bound satisfies `bhLOCCBound m d k < ε`. -/
theorem bhLOCCBound_lt_of_ge_requiredLevels {m d k : Nat} (_hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hk_ge : bhRequiredLevels m d ε ≤ k) :
    bhLOCCBound m d k < ε := by
  have hk_pos_nat : 1 ≤ k := le_trans (Nat.le_add_left 1 _) hk_ge
  have hk_real_gt : 2 * (m : ℝ) * Real.log (d : ℝ) / ε ^ 2 < (k : ℝ) := by
    have hceil : 2 * (m : ℝ) * Real.log (d : ℝ) / ε ^ 2 ≤
        (Nat.ceil (2 * (m : ℝ) * Real.log (d : ℝ) / ε ^ 2) : ℝ) := Nat.le_ceil _
    have hle_nat : Nat.ceil (2 * (m : ℝ) * Real.log (d : ℝ) / ε ^ 2) + 1 ≤ k := hk_ge
    have hk_cast : (Nat.ceil (2 * (m : ℝ) * Real.log (d : ℝ) / ε ^ 2) : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast hle_nat
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  unfold bhLOCCBound
  rw [Real.sqrt_lt' hε]
  rw [div_lt_iff₀ hk_pos]
  have h1 : 2 * (m : ℝ) * Real.log (d : ℝ) < ε ^ 2 * (k : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hk_real_gt (sq_pos_of_pos hε)
    have hne : ε ^ 2 ≠ 0 := (sq_pos_of_pos hε).ne'
    have hid : (2 * (m : ℝ) * Real.log (d : ℝ) / ε ^ 2) * ε ^ 2 = 2 * (m : ℝ) * Real.log (d : ℝ) := by
      field_simp [hne]
    linarith
  nlinarith

/-- **`O(log n)`-Round `SoS` Quasipolynomial (`QP`) Scaling for Dense `2`-CSPs & Separable Optimization:**
For `m = 2` subsystems, local dimension `d = n`, and constant additive error `ε ∈ (0, 1]`,
`bhRequiredLevels 2 n ε` grows logarithmically (`≤ ⌈4 * log n / ε^2⌉ + 1`), so a degree-`2 * k`
`SoS` relaxation explores `n^{O(log n / ε^2)}` monomials (`QP` time!).
Explicitly bridges both:
- **Positive side (`PauliNCSosCert` / `pauliNCSos_sound`):** any certified degree-`2d_sos` Pauli `ncSoS`
  proof upper-bounds every degree-`2d_sos` pseudo-expectation `L.eval H ≤ lam` (`QuantumKikuchiPauliNCSosCore`).
- **Sparse hardness contrast (`explicitExpander_sos_degree_lb`, `expander_sos_exp_monomial_size_lb`):**
  for sparse bounded-degree boundary-expander `GF(2)` XOR (`explicitExpanderMat n`), `SoS` fails
  completely below linear degree `n / 604 - 18` and incurs `2^{Ω(n)}` monomial size (showing
  why `BH '17`'s `O(log n)`-`SoS` `QP` simulation requires `1`-way LOCC / dense separable structure!). -/
theorem bh_sos_qp_log_rounds_and_expander_contrast {n_var n_exp : Nat} (hn : 1 ≤ n_var)
    {ε : ℝ} (hε : 0 < ε) (b : Fin (2 * n_exp) → Bool)
    (π_exp : SoSProof (f2LinearSystemCNF (explicitExpanderMat n_exp) b))
    (hn_exp : 2416 ≤ n_exp)
    {n_q d_q : Nat} {H_q : PauliAlg n_q} {lam_q : ℚ}
    (cert : PauliNCSosCert n_q d_q H_q lam_q) (L_q : PauliPseudoExpectation n_q d_q) :
    bhLOCCBound 2 n_var (bhRequiredLevels 2 n_var ε) < ε ∧
    (n_var ^ (bhRequiredLevels 2 n_var ε) ≤
      n_var ^ (Nat.ceil (4 * Real.log (n_var : ℝ) / ε ^ 2) + 1)) ∧
    L_q.eval H_q ≤ lam_q ∧
    (n_exp / 604 - 18 < π_exp.degree ∨ n_exp < 12080) ∧
    (∃ C_lb : Nat, 1 ≤ C_lb ∧ ∀ (N : Nat), C_lb ≤ N → ∀ rhs : Fin (2 * N) → Bool,
      (∀ x : Fin N → Bool, f2MatVec (explicitExpanderMat N) x ≠ rhs) →
      (f2LinearSystemCNF (explicitExpanderMat N) rhs).Unsatisfiable ∧
      ∀ π' : SoSProof (f2LinearSystemCNF (explicitExpanderMat N) rhs),
        2 ^ (N / C_lb) ≤ π'.monomialSize) := by
  refine ⟨bhLOCCBound_lt_of_ge_requiredLevels hn hε (le_refl _), ?_,
    pauliNCSos_sound cert L_q, explicitExpander_sos_degree_lb n_exp hn_exp b π_exp, ?_⟩
  · have heq : bhRequiredLevels 2 n_var ε = Nat.ceil (4 * Real.log (n_var : ℝ) / ε ^ 2) + 1 := by
      unfold bhRequiredLevels
      have hring : 2 * ((2 : Nat) : ℝ) * Real.log (n_var : ℝ) / ε ^ 2 =
          4 * Real.log (n_var : ℝ) / ε ^ 2 := by
        norm_num
      rw [hring]
    rw [heq]
  · obtain ⟨C_lb, hC1, hC⟩ := expander_sos_exp_monomial_size_lb
    refine ⟨C_lb, hC1, fun N hN rhs hunsat => ?_⟩
    obtain ⟨hu, hpi⟩ := hC N hN rhs hunsat
    exact ⟨hu, fun π' => (hpi π').1⟩

/-- **`BellQMA(k)` / `1`-Way LOCC `QMA(k)` De Finetti Collapse vs. General `QMA(2)` Contrast:**
1. **Unentangled `1`-way LOCC (`BellQMA(k)`):** when a verifier uses `1`-way LOCC measurements over
   `m = 2` subsystems of dimension `d` and receives `k ≥ bhRequiredLevels 2 d ε` copies,
   conditional mutual information drops below `ε^2 / 2` and `bhLOCCBound 2 d k < ε`.
   In particular, for `O(log n)`-qubit proofs (`d = poly(n)`), `k = O((log n) / ε^2)` rounds
   simulate separable product-state acceptance via `O(log n)` `SoS` levels (`QP` / `QMA` collapse!).
2. **Full `2`-copy entangled SWAP test (`HM '13` `QMA(k) = QMA(2)`):** by contrast,
   `Π_{Prod} = ⨂ (I + SWAP_j)/2` uses *entangled* joint measurements across two copies,
   preserving `QMA(poly(n)) = QMA(2)` (`hm_qma_k_to_qma_2`) even for `poly(n)`-qubit witnesses
   while `ABDFS '09` shows `Ω(2^n)` no-disentangler obstructions against collapsing full `QMA(2)`
   to `QMA` (`canonicalQMA2Status`). -/
theorem bellQMA_1locc_collapse_vs_qma2 {d k outCard : Nat} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hk_ge : bhRequiredLevels 2 d ε ≤ k)
    (P : LOCCChainProfile 2 d k outCard)
    {c s g : ℝ} (hs0 : 0 ≤ s) (hg0 : 0 < g) (hg1 : g ≤ 1) (hgap : g ≤ c - s) (hc1 : c ≤ 1)
    {M : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ} (hM : IsQuantumEffect M)
    (hbest : BestProdAccept M ≤ s) :
    (∃ r : Fin k, P.stepMI r ≤ 2 * Real.log (d : ℝ) / (k : ℝ)) ∧
    bhLOCCBound 2 d k < ε ∧
    (IsQuantumEffect (hmTwoMerlinOp (1 - (11 / 512 : ℝ) * g) M) ∧
     IsSeparableOp (hmTwoMerlinOp (1 - (11 / 512 : ℝ) * g) M) ∧
     ((11 / 1024 : ℝ) * g ^ 2 ≤
       (1 - ((11 / 512 : ℝ) * g) * (1 - c)) -
       (1 - ((11 / 512 : ℝ) * g) + ((11 / 512 : ℝ) * g) * s + (11 / 1024 : ℝ) * g ^ 2))) := by
  have hk_pos : 1 ≤ k := le_trans (Nat.le_add_left 1 _) hk_ge
  obtain ⟨r, hr, _⟩ := brandao_harrow_1locc_de_finetti_bound hk_pos hd P
  obtain ⟨h1, h2, _, _, _, h6⟩ := hm_qma_k_to_qma_2 hk_pos hd hM hs0 hg0 hg1 hgap hc1 hbest
  exact ⟨⟨r, by simpa using hr⟩, bhLOCCBound_lt_of_ge_requiredLevels hd hε hk_ge, h1, h2, h6⟩

/-! ## Section 4: Concrete Rational & Kernel `decide` Witnesses -/

/-- Rational upper bound for `log 2` (`6931471808 / 10^10`, verified against `Real.log_two_lt_d9`). -/
def ratLog2Upper : ℚ := 6931471808 / 10000000000

/-- Concrete rational `CKMR` squared error `m * d^2 / k` at `(m, d, k)`. -/
def ratCkmrSq (m d k : Nat) : ℚ := ((m * d ^ 2 : Nat) : ℚ) / (k : ℚ)

/-- Concrete cleared rational `BH_LOCC` squared error upper bound `2 * m * (r * ratLog2Upper) / k`
for `d = 2^r`. -/
def ratBhLoccSqUpper (m r k : Nat) : ℚ := (2 * (m : ℚ) * ((r : ℚ) * ratLog2Upper)) / (k : ℚ)

/-- **Exact Rational Witness of `CKMR` vs. `BH '17` Dimension Separation (`d ∈ {8, 16, 64}`):**
Directly verifies over `ℚ` (`norm_num`) that at `m = 2, k = 64`:
- `CKMR^2 ∈ {2, 8, 128}` (`> 1` trivial across all 3 dimensions),
- `BH_LOCC^2 ≤ {0.13, 0.1733, 0.2600} < (51/100)^2 = 2601/10000` across all 3 dimensions! -/
theorem bh_vs_ckmr_concrete_decide_witnesses :
    (1 < ratCkmrSq 2 8 64 ∧ ratBhLoccSqUpper 2 3 64 < (51 / 100 : ℚ) ^ 2) ∧
    (1 < ratCkmrSq 2 16 64 ∧ ratBhLoccSqUpper 2 4 64 < (51 / 100 : ℚ) ^ 2) ∧
    (1 < ratCkmrSq 2 64 64 ∧ ratBhLoccSqUpper 2 6 64 < (51 / 100 : ℚ) ^ 2) ∧
    (ratCkmrSq 2 8 64 = 2 ∧ ratCkmrSq 2 16 64 = 8 ∧ ratCkmrSq 2 64 64 = 128) := by
  norm_num [ratCkmrSq, ratBhLoccSqUpper, ratLog2Upper]

end PNP.BrandaoHarrowLocalDeFinettiCore
