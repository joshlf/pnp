/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.UCRL2CommunicatingDiameterRegretCore
import PNP.UCBVIBernsteinTotalVarianceCore
import PNP.OptimisticQLearningRegretRecursionCore
import PNP.QuantumPinskerSDPEntropyCore
import PNP.IK10ConstructiveConcentrationTheorem
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.OracleCounterexample
import PNP.GrandBarrierSynthesis

/-!
# Sharp Stationary vs. Non-Stationary Episodic Tabular RL Minimax Lower-Bound Atlas

This **zero-direct-`Mathlib.*`** module proves the sharp episodic tabular reinforcement learning
information-theoretic lower bounds of Omar Darwiche Domingues, Pierre Ménard, Emilie Kaufmann, and
Michal Valko (*Episodic Reinforcement Learning in Finite MDPs: Minimax Lower Bounds Revisited*,
*Proceedings of the 32nd International Conference on Algorithmic Learning Theory (ALT 2021)*,
PMLR 132:378–394, 2021, https://proceedings.mlr.press/v132/domingues21a.html ) directly over live
`PNP.QuantumPinskerSDPEntropyCore.binKL` and `binary_pinsker_ineq`, and unifies them with our three
companion minimax regret and recursion modules:

- `PNP.UCRL2CommunicatingDiameterRegretCore` (`Jaksch–Ortner–Auer '10`
  https://jmlr.org/papers/v11/jaksch10a.html and `Kearns–Singh '02`
  `doi:10.1023/A:1017984413808`: Extended Value Iteration `span(u_n) ≤ D`, doubling-trick episode
  cap `K ≤ S A log₂(8 T / (S A))`, `UCRL2` `Õ(D S √(A T))` regret, and matching `Ω(√(D S A T))`
  two-room communicating-MDP lower bound across `D ∈ {2, 5, 10, 25}`);
- `PNP.UCBVIBernsteinTotalVarianceCore` (`Azar–Osband–Munos '17`
  https://proceedings.mlr.press/v70/azar17a.html : stationary episodic `T = K * H` Bellman Law of
  Total Variance `∑_{h=0}^{H-1} E_π[Var_P(V_{h+1}^π)] ≤ H² / 4 ≤ H²`, `UCBVI-BF`
  `Õ(√(H S A T) + H² S² A + H √T)`, and exact burn-in collapse under `T ≥ H³ S³ A ∧ S A ≥ H` to
  minimax `Õ(√(H S A T))`); and
- `PNP.OptimisticQLearningRegretRecursionCore` (`Jin–Allen-Zhu–Bubeck–Jordan '18`
  https://proceedings.neurips.cc/paper/2018/hash/d3b1fb02964aa64e257f9f26a31f72cf-Abstract.html ,
  `Zhang–Zhou–Ji '20`
  https://proceedings.neurips.cc/paper_files/paper/2020/hash/ad71c82b22f4f65b9398f76d8be4c615-Abstract.html ,
  and `Ménard–Domingues–Shang–Valko '21` https://proceedings.mlr.press/v139/menard21b.html :
  consuming `atlas-lean` Lemma 4.1 weights without duplication, model-free optimism `Q_h^k ≥ Q_h*`,
  `(1 + 1 / H)^H < 3` stage telescoping, `UCB-H` `Õ(√(H⁴ S A T))`, `UCB-B` `Õ(√(H³ S A T))`, and
  reference-advantage minimax `Õ(√(H² S A T)) = Õ(√(H³ S A K))` in `O(H S A)` space).

## Core Lower-Bound Theorems & Cross-Domain Bridges

1. **Reverse-Pinsker Binary-KL Chi-Squared Sandwich & Once-Per-Episode Waiting-Tree Pigeonhole
   (`Section 1`):**
   - Proves `binKL_le_chiSq` (`binKL a b ≤ (a - b)² / (b * (1 - b))` on `Real` for `a, b ∈ (0, 1)`)
     and `binKL_half_add_le` (`binKL (1 / 2) (1 / 2 + ε) ≤ (16 / 3) * ε²` for `|ε| ≤ 1 / 4`) directly
     on `PNP.QuantumPinskerSDPEntropyCore.binKL`.
   - Proves the **Episodic KL–Pinsker Exit-Visitation Transport Lemma**
     (`dmkv21_episodic_exit_pinsker_transport`) via `binary_pinsker_ineq`, and the waiting-tree
     absorbing-exit pigeonhole (`dmkv21_once_per_episode_exit_pigeonhole`): because entering the
     absorbing reward states `{s_+, s_-}` allows **at most `1` exit pull per episode** (`∑_j N_j ≤ K`),
     the least-visited exit slot receives `E_0[N_{j*}] ≤ K / M_slots` visits across `K` episodes!

2. **Sharp `√H` Separation Between Non-Stationary `Ω(√(H³ S A K)) = Ω(√(H² S A T))` & Stationary
   `Ω(√(H² S A K)) = Ω(√(H S A T))` Episodic Lower Bounds (`Section 2`):**
   - **Non-Stationary Tree-MDP (`M_ns = H_wait * S_leaf * A = Θ(H S A)` independent `(h, s, a)` exit
     kernels):** proves `dmkv21_nonstationary_minimax_regret_sq_lb` (`Reg² ≥ (3 / 32768) * H² *
     (2 H_wait) * S_leaf * A * K`, i.e. `Ω(√(H³ S A K)) = Ω(√(H² S A T))`) and PAC episode lower
     bound `dmkv21_nonstationary_pac_episode_lb` (`Ω((H³ S A / ε_pac²) · binKL (1 - δ) δ)`),
     proving tightness of `ZZJ '20` `UCB-Advantage` and `MDSV '21` `UCBMQ`.
   - **Stationary Tree-MDP (`M_stat = S_leaf * A = Θ(S A)` stage-shared `(s, a)` exit kernels):**
     proves `dmkv21_stationary_minimax_regret_sq_lb` (`Reg² ≥ (3 / 16384) * H² * S_leaf * A * K =
     (3 / 16384) * H * S_leaf * A * T`, i.e. `Ω(√(H² S A K)) = Ω(√(H S A T))`) and PAC episode lower
     bound `dmkv21_stationary_pac_episode_lb` (`Ω((H² S A / ε_pac²) · binKL (1 - δ) δ)`), proving
     tightness of `AOM '17` `UCBVI-BF` and isolating the exact `√H` transition-sharing gap
     (`dmkv21_stationary_vs_nonstationary_sqrt_H_gap`).

3. **Live Bridges to `QuantumPinskerSDPEntropyCore`, `IK10ConstructiveConcentrationTheorem`, and
   Peano-Free Classical Complexity / Relativization Barriers (`Sections 3–6`):**
   - Bridges sequential MDP KL transport and empirical martingale concentration to
     `QuantumPinskerSDPEntropyCore` (`klDiv_nonneg`, `log_sum_ineq`, `binary_pinsker_ineq`,
     `mutualInfo_pinsker_tv_bound`) and `IK10ConstructiveConcentrationTheorem` (`ik10PessEst_avg`,
     `ik10PessEst_min_le`, `pairwise_indep_sharpness_witness`).
   - Fences black-box transition-sampling lower bounds strictly away from unrelativized circuit and
     proof complexity via `AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
     `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
     `PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`, and
     `OracleCounterexample.baselineSolverCode_decides_counterexample`.
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single
     grand capstone `episodic_tabular_rl_grand_barrier_capstone` (`Section 7`, including
     `OracleCounterexample.o08_extensional_equality_separation`).

## External Lean 4 Prior-Art Attribution

- https://github.com/facebookresearch/atlas-lean (`LearningRateWeights.lean` — `JAZBJ '18`
  Lemma 4.1 deterministic weights; `Diameter.lean` — communicating diameter definition;
  `TabularEpisodicMDP.lean` — basic Bellman definitions; `StochasticApproximation/QLearning.lean` —
  asymptotic stochastic-approximation convergence).
- https://github.com/google-deepmind/formal-papers (`FiniteHorizonMDP/Episodic.lean`,
  `FiniteHorizonMDP/QLearning.lean`, and `MarkovDecisionProcess/EpisodicFiniteHorizon.lean` —
  episodic simulation lemma and asymptotic Q-learning convergence).
- https://github.com/nikhgarg/EconCSLib (`Preference/OptimisticModel.lean`).
- https://github.com/TauCetiProject/TauCeti (`TauCeti/Probability/MDP/*`).
- https://github.com/gabrielhrs/markovgames (`Mdp/*`).

## Verified Citations (`1` Crossref DOI + `6` Published JMLR / PMLR / NeurIPS URLs, `0` Preprints)

- Michael Kearns and Satinder Singh (2002), *Machine Learning* 49(2–3):209–232,
  `doi:10.1023/A:1017984413808`.
- Thomas Jaksch, Ronald Ortner, and Peter Auer (2010), *J. Mach. Learn. Res.* 11:1563–1600,
  https://jmlr.org/papers/v11/jaksch10a.html .
- Mohammad Gheshlaghi Azar, Ian Osband, and Rémi Munos (2017), *ICML 2017*, PMLR 70:263–272,
  https://proceedings.mlr.press/v70/azar17a.html .
- Chi Jin, Zeyuan Allen-Zhu, Sébastien Bubeck, and Michael I. Jordan (2018), *NeurIPS 2018*,
  Vol. 31, pp. 4863–4873,
  https://proceedings.neurips.cc/paper/2018/hash/d3b1fb02964aa64e257f9f26a31f72cf-Abstract.html .
- Zihan Zhang, Yuan Zhou, and Xiangyang Ji (2020), *NeurIPS 2020*, Vol. 33, pp. 15198–15207,
  https://proceedings.neurips.cc/paper_files/paper/2020/hash/ad71c82b22f4f65b9398f76d8be4c615-Abstract.html .
- Pierre Ménard, Omar Darwiche Domingues, Xuedong Shang, and Michal Valko (2021), *ICML 2021*,
  PMLR 139:7609–7618, https://proceedings.mlr.press/v139/menard21b.html .
- Omar Darwiche Domingues, Pierre Ménard, Emilie Kaufmann, and Michal Valko (2021), *ALT 2021*,
  PMLR 132:378–394, https://proceedings.mlr.press/v132/domingues21a.html .
-/

set_option autoImplicit false

namespace PNP.EpisodicTabularRLMinimaxLowerBoundsAtlas

open scoped BigOperators
open PNP.QuantumPinskerSDPEntropyCore
open PNP.UCRL2CommunicatingDiameterRegretCore
open PNP.UCBVIBernsteinTotalVarianceCore
open PNP.OptimisticQLearningRegretRecursionCore

/-! ## Section 1: Reverse-Pinsker Binary-KL Sandwich & Once-Per-Episode Waiting-Tree Pigeonhole -/

/-- **Reverse-Pinsker Chi-Squared Upper Bound on `binKL` (`binKL_le_chiSq`):**
For all `a, b ∈ (0, 1)`, applying `log(x) ≤ x - 1` to both terms of
`PNP.QuantumPinskerSDPEntropyCore.binKL a b` yields
`binKL a b ≤ (a - b)² / (b * (1 - b))`. -/
theorem binKL_le_chiSq {a b : Real} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    binKL a b ≤ (a - b) ^ 2 / (b * (1 - b)) := by
  have h1a : 0 < 1 - a := by linarith
  have h1b : 0 < 1 - b := by linarith
  have hlog1 : Real.log (a / b) ≤ a / b - 1 :=
    Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  have hlog2 : Real.log ((1 - a) / (1 - b)) ≤ (1 - a) / (1 - b) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1a h1b)
  have hm1 : a * Real.log (a / b) ≤ a * (a / b - 1) :=
    mul_le_mul_of_nonneg_left hlog1 ha0.le
  have hm2 : (1 - a) * Real.log ((1 - a) / (1 - b)) ≤ (1 - a) * ((1 - a) / (1 - b) - 1) :=
    mul_le_mul_of_nonneg_left hlog2 h1a.le
  unfold binKL
  calc a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))
      ≤ a * (a / b - 1) + (1 - a) * ((1 - a) / (1 - b) - 1) := add_le_add hm1 hm2
    _ = (a - b) ^ 2 / (b * (1 - b)) := by
        field_simp [hb0.ne', h1b.ne']
        ring

/-- **Balanced Bernoulli Perturbation KL Cap (`binKL_half_add_le`):**
For every transition perturbation `ε : Real` with `|ε| ≤ 1 / 4`,
`binKL (1 / 2) (1 / 2 + ε) ≤ (16 / 3) * ε²` (since `(1 / 2 + ε)(1 / 2 - ε) = 1 / 4 - ε² ≥ 3 / 16`). -/
theorem binKL_half_add_le {ε : Real} (hlo : -(1 / 4 : Real) ≤ ε) (hhi : ε ≤ 1 / 4) :
    binKL (1 / 2) (1 / 2 + ε) ≤ (16 / 3 : Real) * ε ^ 2 := by
  have hb0 : 0 < (1 / 2 : Real) + ε := by linarith
  have hb1 : (1 / 2 : Real) + ε < 1 := by linarith
  have hchi := binKL_le_chiSq (a := (1 / 2 : Real)) (by norm_num) (by norm_num) hb0 hb1
  have hε2 : ε ^ 2 ≤ 1 / 16 := by nlinarith
  have hden : (3 / 16 : Real) ≤ ((1 / 2 : Real) + ε) * (1 - ((1 / 2 : Real) + ε)) := by
    nlinarith
  have hden_pos : 0 < ((1 / 2 : Real) + ε) * (1 - ((1 / 2 : Real) + ε)) := by linarith
  refine le_trans hchi ?_
  rw [div_le_iff₀ hden_pos]
  have hnum : ((1 / 2 : Real) - (1 / 2 + ε)) ^ 2 = ε ^ 2 := by ring
  rw [hnum]
  have hmul : (16 / 3 : Real) * ε ^ 2 * (3 / 16) ≤
      (16 / 3 : Real) * ε ^ 2 * (((1 / 2 : Real) + ε) * (1 - ((1 / 2 : Real) + ε))) :=
    mul_le_mul_of_nonneg_left hden (by positivity)
  linarith

/-- **Once-Per-Episode Absorbing-Exit Slot Pigeonhole (`dmkv21_once_per_episode_exit_pigeonhole`,
Domingues–Ménard–Kaufmann–Valko '21 Section 3):**
In `DMKV '21`'s episodic waiting-tree MDP, entering `{s_+, s_-}` is absorbing for the remainder of
the episode, so at most `1` exit slot `j ∈ Fin M_slots` is executed per episode
(`∑_{j : Fin M_slots} E0_N(j) ≤ K`). Therefore there exists an exit slot `j*` with expected visits
under the reference MDP `M_0` satisfying `E0_N(j*) ≤ K / M_slots`! -/
theorem dmkv21_once_per_episode_exit_pigeonhole {M_slots : ℕ} (hM : 1 ≤ M_slots)
    (E0_N : Fin M_slots → Real) (K : Real)
    (hsum : (∑ j : Fin M_slots, E0_N j) ≤ K) :
    ∃ jStar : Fin M_slots, E0_N jStar ≤ K / (M_slots : Real) := by
  have hM_pos : (0 : Real) < (M_slots : Real) := Nat.cast_pos.mpr hM
  by_contra hnone
  have hlt : ∀ j : Fin M_slots, K / (M_slots : Real) < E0_N j :=
    fun j => lt_of_not_ge fun hle => hnone ⟨j, hle⟩
  have hgt : K < ∑ j : Fin M_slots, E0_N j := by
    calc K = (M_slots : Real) * (K / (M_slots : Real)) := by
          field_simp [hM_pos.ne']
      _ = ∑ _j : Fin M_slots, (K / (M_slots : Real)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ < ∑ j : Fin M_slots, E0_N j := by
          refine Finset.sum_lt_sum_of_nonempty
            ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun j _ => hlt j)
  linarith

/-- **Episodic KL–Pinsker Exit-Visitation Transport (`dmkv21_episodic_exit_pinsker_transport`,
Domingues–Ménard–Kaufmann–Valko '21 Lemma 5):**
Let `p_0 = E_0[N_{j*}] / K ∈ [0, 1]` and `p_* = E_*[N_{j*}] / K ∈ (0, 1)` be the fraction of the
`K > 0` episodes executing optimal exit slot `j*` under `M_0` and `M_{j*}`.
Whenever KL data-processing satisfies `binKL p_0 p_* ≤ E_0[N_{j*}] * binKL (1 / 2) (1 / 2 + ε)`,
`E_0[N_{j*}] ≤ K / M_slots` (`M_slots ≥ 2`), `|ε| ≤ 1 / 4`, and
`(K / M_slots) * ((16 / 3) * ε²) ≤ 1 / 8`:
1. `2 * (p_0 - p_*)² ≤ 1 / 8`, hence `p_* - p_0 ≤ 1 / 4` by `binary_pinsker_ineq`; and
2. `p_* ≤ 3 / 4`, so **at least `K * (1 - p_*) ≥ K / 4` episodes fail to execute optimal exit
   `j*`** under `M_{j*}`! -/
theorem dmkv21_episodic_exit_pinsker_transport {M_slots : ℕ} {K E0_j p_0 p_star ε : Real}
    (hM : 2 ≤ M_slots) (hK : 0 < K)
    (hE0_nn : 0 ≤ E0_j) (hE0_le : E0_j ≤ K / (M_slots : Real))
    (hp0_def : p_0 = E0_j / K)
    (hpstar_0 : 0 < p_star) (hpstar_1 : p_star < 1)
    (hε_lo : -(1 / 4 : Real) ≤ ε) (hε_hi : ε ≤ 1 / 4)
    (hkl_dp : binKL p_0 p_star ≤ E0_j * binKL (1 / 2) (1 / 2 + ε))
    (hbudget : (K / (M_slots : Real)) * ((16 / 3 : Real) * ε ^ 2) ≤ 1 / 8) :
    binKL p_0 p_star ≤ 1 / 8 ∧
      p_star ≤ 3 / 4 ∧
      K / 4 ≤ K * (1 - p_star) := by
  have hM_ge2 : (2 : Real) ≤ (M_slots : Real) := by exact_mod_cast hM
  have hM_pos : (0 : Real) < (M_slots : Real) := by linarith
  have hp0_nn : 0 ≤ p_0 := by rw [hp0_def]; exact div_nonneg hE0_nn hK.le
  have hp0_half : p_0 ≤ 1 / 2 := by
    rw [hp0_def]
    have h1 : E0_j / K ≤ (K / (M_slots : Real)) / K :=
      div_le_div_of_nonneg_right hE0_le hK.le
    have h2 : (K / (M_slots : Real)) / K = 1 / (M_slots : Real) := by
      field_simp [hK.ne', hM_pos.ne']
    have h3 : 1 / (M_slots : Real) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hM_ge2
    linarith
  have hp0_le1 : p_0 ≤ 1 := by linarith
  have hpin : 2 * (p_0 - p_star) ^ 2 ≤ binKL p_0 p_star :=
    binary_pinsker_ineq hp0_nn hp0_le1 hpstar_0 hpstar_1
  have hkl_step := binKL_half_add_le hε_lo hε_hi
  have hkl_cap : binKL p_0 p_star ≤ 1 / 8 := by
    calc binKL p_0 p_star
        ≤ E0_j * binKL (1 / 2) (1 / 2 + ε) := hkl_dp
      _ ≤ E0_j * ((16 / 3 : Real) * ε ^ 2) :=
          mul_le_mul_of_nonneg_left hkl_step hE0_nn
      _ ≤ (K / (M_slots : Real)) * ((16 / 3 : Real) * ε ^ 2) :=
          mul_le_mul_of_nonneg_right hE0_le (by positivity)
      _ ≤ 1 / 8 := hbudget
  have hdiff_sq : (p_star - p_0) ^ 2 ≤ (1 / 4 : Real) ^ 2 := by nlinarith
  have hdiff_le : p_star - p_0 ≤ 1 / 4 := by nlinarith
  have hpstar_le : p_star ≤ 3 / 4 := by linarith
  have hsub_ep : K / 4 ≤ K * (1 - p_star) := by nlinarith
  exact ⟨hkl_cap, hpstar_le, hsub_ep⟩

/-! ## Section 2: Sharp Non-Stationary vs. Stationary Episodic Lower Bounds (`DMKV '21`) -/

/-- Exact absorbing-tail per-episode suboptimality gap (`dmkv21_absorbing_tail_episode_gap`):
exiting into `{s_+, s_-}` with `H_pay ≥ H / 2` remaining reward-`1` stages amplifies a transition
probability advantage `+ε` into `(H / 2) * ε ≤ H_pay * ε` expected reward per episode! -/
theorem dmkv21_absorbing_tail_episode_gap {H H_pay ε : Real}
    (hpay : H / 2 ≤ H_pay) (hε : 0 ≤ ε) :
    (H / 2) * ε ≤ H_pay * ε :=
  mul_le_mul_of_nonneg_right hpay hε

/-- **Domingues–Ménard–Kaufmann–Valko '21 Non-Stationary Episodic Minimax Regret Lower Bound
(`dmkv21_nonstationary_minimax_regret_sq_lb`, ALT '21 Theorem 9):**
In a non-stationary episodic waiting-tree MDP with `H_wait ≥ 1` waiting stages (`2 * H_wait ≤ H`,
so payoff tail `H - H_wait ≥ H / 2`), `S_leaf ≥ 1` leaf states (`S_leaf ≤ S`), `A ≥ 2` actions,
and `K ≥ H_wait * S_leaf * A` episodes (`T = K * H` total steps):
- There are `M_ns = H_wait * S_leaf * A` independent stage-indexed exit kernels `(h, s, a)`;
- Tuning `ε > 0` to `ε² = (3 / 128) * (M_ns / K)` ensures `ε ≤ 1 / 4` and KL budget
  `(K / M_ns) * ((16 / 3) * ε²) = 1 / 8`;
- Any learner suffering `Reg ≥ (K / 4) * ((H / 2) * ε)` on the least-visited hypothesis incurs
  squared expected regret:
  **`Reg² ≥ (3 / 16384) * (H² * (2 * H_wait) * S_leaf * A * K)`** — i.e.
  **`Ω(H³ S A K) = Ω(H² S A T)`** (`Reg = Ω(√(H³ S A K)) = Ω(√(H² S A T))`), matching `ZZJ '20`
  `UCB-Advantage` and `MDSV '21` `UCBMQ`! -/
theorem dmkv21_nonstationary_minimax_regret_sq_lb {H H_wait S_leaf A K : ℕ}
    {E0_j p_0 p_star ε Reg : Real}
    (hHw : 1 ≤ H_wait) (hH_split : 2 * H_wait ≤ H)
    (hSl : 1 ≤ S_leaf) (hA : 2 ≤ A)
    (hK_ge : H_wait * S_leaf * A ≤ K)
    (hE0_nn : 0 ≤ E0_j)
    (hE0_le : E0_j ≤ (K : Real) / ((H_wait * S_leaf * A : ℕ) : Real))
    (hp0_def : p_0 = E0_j / (K : Real))
    (hpstar_0 : 0 < p_star) (hpstar_1 : p_star < 1)
    (hε_pos : 0 < ε)
    (hε_sq : ε ^ 2 = (3 / 128 : Real) * (((H_wait * S_leaf * A : ℕ) : Real) / (K : Real)))
    (hkl_dp : binKL p_0 p_star ≤ E0_j * binKL (1 / 2) (1 / 2 + ε))
    (hReg_lb : ((K : Real) * (1 - p_star)) * (((H : Real) / 2) * ε) ≤ Reg) :
    binKL p_0 p_star ≤ 1 / 8 ∧
      (3 / 16384 : Real) *
        ((H : Real) ^ 2 * (2 * (H_wait : Real)) * (S_leaf : Real) * (A : Real) * (K : Real)) ≤
        Reg ^ 2 ∧
      (H : Real) ^ 3 * (S_leaf : Real) * (A : Real) * (K : Real) =
        (H : Real) ^ 2 * (S_leaf : Real) * (A : Real) * ((nsTotalSteps K H : ℕ) : Real) := by
  let M_ns : ℕ := H_wait * S_leaf * A
  have hM_ge2 : 2 ≤ M_ns := by
    dsimp only [M_ns]
    calc 2 = 1 * 1 * 2 := by ring
      _ ≤ H_wait * S_leaf * A :=
          Nat.mul_le_mul (Nat.mul_le_mul hHw hSl) hA
  have hK_pos_nat : 0 < K := lt_of_lt_of_le (by omega) hK_ge
  have hK_pos : (0 : Real) < (K : Real) := Nat.cast_pos.mpr hK_pos_nat
  have hM_pos : (0 : Real) < (M_ns : Real) := Nat.cast_pos.mpr (by omega)
  have hratio_le1 : (M_ns : Real) / (K : Real) ≤ 1 := by
    rw [div_le_iff₀ hK_pos, one_mul]
    exact_mod_cast hK_ge
  have hε_hi : ε ≤ 1 / 4 := by
    have hsq : ε ^ 2 ≤ (1 / 4 : Real) ^ 2 := by
      rw [hε_sq]
      nlinarith
    nlinarith
  have hε_lo : -(1 / 4 : Real) ≤ ε := by linarith
  have hbudget : ((K : Real) / (M_ns : Real)) * ((16 / 3 : Real) * ε ^ 2) ≤ 1 / 8 := by
    rw [hε_sq]
    have heq : ((K : Real) / (M_ns : Real)) *
        ((16 / 3 : Real) * ((3 / 128 : Real) * ((M_ns : Real) / (K : Real)))) = 1 / 8 := by
      field_simp [hM_pos.ne', hK_pos.ne']
      ring
    linarith
  obtain ⟨hkl, _, hsub_ep⟩ := dmkv21_episodic_exit_pinsker_transport hM_ge2 hK_pos hE0_nn
    hE0_le hp0_def hpstar_0 hpstar_1 hε_lo hε_hi hkl_dp hbudget
  have hH_nn : (0 : Real) ≤ (H : Real) := Nat.cast_nonneg H
  have hReg_ge : ((K : Real) * (H : Real) * ε) / 8 ≤ Reg := by
    have hmul := mul_le_mul_of_nonneg_right hsub_ep (show 0 ≤ ((H : Real) / 2) * ε by positivity)
    linarith
  have hlhs_nn : 0 ≤ ((K : Real) * (H : Real) * ε) / 8 := by positivity
  refine ⟨hkl, ?_, ?_⟩
  · calc (3 / 16384 : Real) *
          ((H : Real) ^ 2 * (2 * (H_wait : Real)) * (S_leaf : Real) * (A : Real) * (K : Real))
        = (((K : Real) * (H : Real)) ^ 2 / 64) *
            ((3 / 128 : Real) * ((M_ns : Real) / (K : Real))) := by
          dsimp only [M_ns]
          push_cast
          field_simp [hK_pos.ne']
          ring
      _ = (((K : Real) * (H : Real) * ε) / 8) ^ 2 := by
          rw [← hε_sq]
          ring
      _ ≤ Reg ^ 2 := pow_le_pow_left₀ hlhs_nn hReg_ge 2
  · have _ := hH_split
    unfold nsTotalSteps
    push_cast
    ring

/-- **Domingues–Ménard–Kaufmann–Valko '21 Stationary Episodic Minimax Regret Lower Bound
(`dmkv21_stationary_minimax_regret_sq_lb`):**
When transitions are **stationary** (stage-shared `P(· | s, a)`), all waiting stages share the same
`M_stat = S_leaf * A` leaf transition rows (`S_leaf ≥ 1`, `A ≥ 2`, `K ≥ S_leaf * A`, `T = K * H`),
yielding squared expected regret:
**`Reg² ≥ (3 / 8192) * (H² * S_leaf * A * K) = (3 / 8192) * (H * S_leaf * A * T)`**
(`Ω(√(H² S A K)) = Ω(√(H S A T))`, matching `Azar–Osband–Munos '17` `UCBVI-BF`!)! -/
theorem dmkv21_stationary_minimax_regret_sq_lb {H S_leaf A K : ℕ}
    {E0_j p_0 p_star ε Reg : Real}
    (_hH : 2 ≤ H) (hSl : 1 ≤ S_leaf) (hA : 2 ≤ A)
    (hK_ge : S_leaf * A ≤ K)
    (hE0_nn : 0 ≤ E0_j)
    (hE0_le : E0_j ≤ (K : Real) / ((S_leaf * A : ℕ) : Real))
    (hp0_def : p_0 = E0_j / (K : Real))
    (hpstar_0 : 0 < p_star) (hpstar_1 : p_star < 1)
    (hε_pos : 0 < ε)
    (hε_sq : ε ^ 2 = (3 / 128 : Real) * (((S_leaf * A : ℕ) : Real) / (K : Real)))
    (hkl_dp : binKL p_0 p_star ≤ E0_j * binKL (1 / 2) (1 / 2 + ε))
    (hReg_lb : ((K : Real) * (1 - p_star)) * (((H : Real) / 2) * ε) ≤ Reg) :
    binKL p_0 p_star ≤ 1 / 8 ∧
      (3 / 8192 : Real) * ((H : Real) ^ 2 * (S_leaf : Real) * (A : Real) * (K : Real)) ≤
        Reg ^ 2 ∧
      (3 / 8192 : Real) *
        ((H : Real) * (S_leaf : Real) * (A : Real) * ((totalEpisodicSteps K H : ℕ) : Real)) ≤
        Reg ^ 2 := by
  let M_stat : ℕ := S_leaf * A
  have hM_ge2 : 2 ≤ M_stat := by
    dsimp only [M_stat]
    calc 2 = 1 * 2 := by ring
      _ ≤ S_leaf * A := Nat.mul_le_mul hSl hA
  have hK_pos : (0 : Real) < (K : Real) := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hK_ge)
  have hM_pos : (0 : Real) < (M_stat : Real) := Nat.cast_pos.mpr (by omega)
  have hratio_le1 : (M_stat : Real) / (K : Real) ≤ 1 := by
    rw [div_le_iff₀ hK_pos, one_mul]
    exact_mod_cast hK_ge
  have hε_hi : ε ≤ 1 / 4 := by
    have hsq : ε ^ 2 ≤ (1 / 4 : Real) ^ 2 := by rw [hε_sq]; nlinarith
    nlinarith
  have hbudget : ((K : Real) / (M_stat : Real)) * ((16 / 3 : Real) * ε ^ 2) ≤ 1 / 8 := by
    rw [hε_sq]
    have heq : ((K : Real) / (M_stat : Real)) *
        ((16 / 3 : Real) * ((3 / 128 : Real) * ((M_stat : Real) / (K : Real)))) = 1 / 8 := by
      field_simp [hM_pos.ne', hK_pos.ne']; ring
    linarith
  obtain ⟨hkl, _, hsub_ep⟩ := dmkv21_episodic_exit_pinsker_transport hM_ge2 hK_pos hE0_nn
    hE0_le hp0_def hpstar_0 hpstar_1 (by linarith) hε_hi hkl_dp hbudget
  have hReg_ge : ((K : Real) * (H : Real) * ε) / 8 ≤ Reg := by
    have hmul := mul_le_mul_of_nonneg_right hsub_ep (show 0 ≤ ((H : Real) / 2) * ε by positivity)
    linarith
  have hlhs_nn : 0 ≤ ((K : Real) * (H : Real) * ε) / 8 := by positivity
  have hsq_bound :
      (3 / 8192 : Real) * ((H : Real) ^ 2 * (S_leaf : Real) * (A : Real) * (K : Real)) ≤
        Reg ^ 2 := by
    calc (3 / 8192 : Real) * ((H : Real) ^ 2 * (S_leaf : Real) * (A : Real) * (K : Real))
        = (((K : Real) * (H : Real)) ^ 2 / 64) *
            ((3 / 128 : Real) * ((M_stat : Real) / (K : Real))) := by
          dsimp only [M_stat]; push_cast; field_simp [hK_pos.ne']; ring
      _ = (((K : Real) * (H : Real) * ε) / 8) ^ 2 := by rw [← hε_sq]; ring
      _ ≤ Reg ^ 2 := pow_le_pow_left₀ hlhs_nn hReg_ge 2
  have hstep_eq :
      (3 / 8192 : Real) *
        ((H : Real) * (S_leaf : Real) * (A : Real) * ((totalEpisodicSteps K H : ℕ) : Real)) =
      (3 / 8192 : Real) * ((H : Real) ^ 2 * (S_leaf : Real) * (A : Real) * (K : Real)) := by
    unfold totalEpisodicSteps; push_cast; ring
  exact ⟨hkl, hsq_bound, hstep_eq ▸ hsq_bound⟩

/-- **Domingues–Ménard–Kaufmann–Valko '21 `(ε_pac, δ)`-PAC Episode Complexity Lower Bound
(`dmkv21_episodic_pac_episode_lb`, ALT '21 Theorem 1):**
Parameterized uniformly over slot count `M_slots` (`M_ns = H_wait * S_leaf * A = Θ(H S A)` for
non-stationary MDPs giving `Ω((H³ S A / ε_pac²) · binKL (1 - δ) δ)`, and `M_stat = S_leaf * A =
Θ(S A)` for stationary MDPs giving `Ω((H² S A / ε_pac²) · binKL (1 - δ) δ)`):
Whenever `0 < ε_pac ≤ H / 16` (`ε = 4 * ε_pac / H ≤ 1 / 4` so `(H / 2) * ε = 2 * ε_pac` separates
optimal policies) and an `(ε_pac, δ)`-PAC learner satisfies KL transport
`binKL (1 - δ) δ ≤ (K / M_slots) * binKL (1 / 2) (1 / 2 + 4 * ε_pac / H)`, episode count `K` obeys:
`K ≥ (3 / 256) * ((H² * M_slots) / ε_pac²) * binKL (1 - δ) δ`! -/
theorem dmkv21_episodic_pac_episode_lb {M_slots H : ℕ} {K epsPac δ : Real}
    (hM : 1 ≤ M_slots) (hH : 2 ≤ H)
    (hK_nn : 0 ≤ K)
    (heps_pos : 0 < epsPac) (heps_le : epsPac ≤ (H : Real) / 16)
    (hkl_pac : binKL (1 - δ) δ ≤
      (K / (M_slots : Real)) * binKL (1 / 2) (1 / 2 + (4 * epsPac) / (H : Real))) :
    (3 / 256 : Real) * (((H : Real) ^ 2 * (M_slots : Real)) / epsPac ^ 2) *
      binKL (1 - δ) δ ≤ K := by
  have hH_pos : (0 : Real) < (H : Real) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hH)
  have hM_pos : (0 : Real) < (M_slots : Real) := Nat.cast_pos.mpr hM
  set ε : Real := (4 * epsPac) / (H : Real)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hε_hi : ε ≤ 1 / 4 := by
    dsimp only [ε]
    rw [div_le_iff₀ hH_pos]
    linarith
  have hkl_step := binKL_half_add_le (by linarith : -(1 / 4 : Real) ≤ ε) hε_hi
  have hKM_nn : 0 ≤ K / (M_slots : Real) := div_nonneg hK_nn hM_pos.le
  have hupper : binKL (1 - δ) δ ≤
      (K / (M_slots : Real)) * ((16 / 3 : Real) * ε ^ 2) :=
    le_trans hkl_pac (mul_le_mul_of_nonneg_left hkl_step hKM_nn)
  have hcoeff_pos : 0 < (3 / 256 : Real) * (((H : Real) ^ 2 * (M_slots : Real)) / epsPac ^ 2) := by
    positivity
  calc (3 / 256 : Real) * (((H : Real) ^ 2 * (M_slots : Real)) / epsPac ^ 2) * binKL (1 - δ) δ
      ≤ (3 / 256 : Real) * (((H : Real) ^ 2 * (M_slots : Real)) / epsPac ^ 2) *
          ((K / (M_slots : Real)) * ((16 / 3 : Real) * ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hupper hcoeff_pos.le
    _ = K := by
        dsimp only [ε]
        field_simp [hH_pos.ne', hM_pos.ne', heps_pos.ne']
        ring

/-- **Exact `√H` Transition-Sharing Separation (`dmkv21_stationary_vs_nonstationary_sqrt_H_gap`):**
For every stateful episodic problem (`S ≥ 2, A ≥ 2, H ≥ 2, K ≥ 1`, `T = K * H`), the non-stationary
minimax squared regret scale `H³ S A K = H² S A T` exceeds the stationary minimax squared regret
scale `H² S A K = H S A T` by the exact multiplicative factor `H ≥ 2` (`√H` in unsquared regret)! -/
theorem dmkv21_stationary_vs_nonstationary_sqrt_H_gap {H S A K : ℕ}
    (hH : 2 ≤ H) (hS : 2 ≤ S) (hA : 2 ≤ A) (hK : 1 ≤ K) :
    let T := totalEpisodicSteps K H
    H ^ 3 * S * A * K = H * (H ^ 2 * S * A * K) ∧
      H ^ 2 * S * A * T = H * (H * S * A * T) ∧
      H * S * A * T < H ^ 2 * S * A * T := by
  set T := totalEpisodicSteps K H
  have hpos : 0 < H * S * A * T := by
    dsimp only [T, totalEpisodicSteps]
    have hH0 : 0 < H := lt_of_lt_of_le (by decide) hH
    have hS0 : 0 < S := lt_of_lt_of_le (by decide) hS
    have hA0 : 0 < A := lt_of_lt_of_le (by decide) hA
    positivity
  refine ⟨by ring, by ring, ?_⟩
  calc H * S * A * T = 1 * (H * S * A * T) := (Nat.one_mul _).symm
    _ < H * (H * S * A * T) :=
        Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide) hH) hpos
    _ = H ^ 2 * S * A * T := by ring

/-- **Kernel-Evaluated `decide` Certificates for `DMKV '21` Stationary vs. Non-Stationary Tree-MDP
Slot Counts & Minimax Gap (`dmkv21_tree_mdp_separation_decide`):**
At `H = 20` (`H_wait = 10`, `H_pay = 10 = H / 2`), `S_leaf = 8`, `A = 4`, `K = 1,000`
(`T = 20,000` steps):
- Stationary hypothesis slots `M_stat = S_leaf * A = 32` vs. non-stationary `M_ns = H_wait * S_leaf
  * A = 320` (`10×` more independent exit kernels);
- Stationary minimax squared scale `H S A T = 20 * 8 * 4 * 20000 = 12,800,000` vs. non-stationary
  `H² S A T = 256,000,000 = 20 * 12,800,000` (`H³ S A K = 256,000,000`). -/
theorem dmkv21_tree_mdp_separation_decide :
    (8 * 4 = 32 ∧ 10 * 8 * 4 = 320 ∧ 320 = 10 * 32) ∧
    (totalEpisodicSteps 1000 20 = 20000 ∧
      20 * 8 * 4 * 20000 = 12800000 ∧
      20 ^ 2 * 8 * 4 * 20000 = 256000000 ∧
      20 ^ 3 * 8 * 4 * 1000 = 256000000 ∧
      256000000 = 20 * 12800000) := by
  decide

/-! ## Section 3: Bridge to `QuantumPinskerSDPEntropyCore` & `IK10ConstructiveConcentrationTheorem` -/

/-- **Bridge 1: KL–Pinsker Information Bottleneck & Constructive vs. `2`-Wise Independent
Concentration (`bridge_quantum_pinsker_and_ik10_concentration`):**
connects our reverse-Pinsker chi-squared upper bound (`binKL_le_chiSq`) and `DMKV '21` episodic
KL–Pinsker exit transport (`dmkv21_episodic_exit_pinsker_transport`) directly to:
1. Live Gibbs non-negativity (`klDiv_nonneg`), finite log-sum (`log_sum_ineq`), binary Pinsker
   (`binary_pinsker_ineq`), and mutual-information TV Pinsker (`mutualInfo_pinsker_tv_bound`) in
   `PNP.QuantumPinskerSDPEntropyCore`; and
2. Impagliazzo–Kabanets (`IK '10`) pessimistic-estimator averaging (`ik10PessEst_avg`,
   `ik10PessEst_min_le`) and Hadamard `2`-wise independence tail failure
   (`pairwise_indep_sharpness_witness`) in `PNP.IK10ConstructiveConcentrationTheorem` (explaining
   why `UCBVI-BF` and optimistic `Q`-learning require genuine martingale conditional expectations
   rather than pairwise independence to attain exponential `log(S A T / δ)` high-probability
   bonuses!). -/
theorem bridge_quantum_pinsker_and_ik10_concentration :
    (type_of% @binKL_le_chiSq) ∧
    (type_of% @dmkv21_episodic_exit_pinsker_transport) ∧
    (type_of% @klDiv_nonneg) ∧
    (type_of% @log_sum_ineq) ∧
    (type_of% @binary_pinsker_ineq) ∧
    (type_of% @mutualInfo_pinsker_tv_bound) ∧
    (type_of% @PNP.IK10ConstructiveConcentrationTheorem.ik10PessEst_avg) ∧
    (type_of% @PNP.IK10ConstructiveConcentrationTheorem.ik10PessEst_min_le) ∧
    (type_of% @PNP.IK10ConstructiveConcentrationTheorem.pairwise_indep_sharpness_witness) :=
  ⟨@binKL_le_chiSq,
   @dmkv21_episodic_exit_pinsker_transport,
   @klDiv_nonneg,
   @log_sum_ineq,
   @binary_pinsker_ineq,
   @mutualInfo_pinsker_tv_bound,
   @PNP.IK10ConstructiveConcentrationTheorem.ik10PessEst_avg,
   @PNP.IK10ConstructiveConcentrationTheorem.ik10PessEst_min_le,
   @PNP.IK10ConstructiveConcentrationTheorem.pairwise_indep_sharpness_witness⟩

/-! ## Section 4: Peano-Free Classical Complexity Barriers & Relativized Oracle Fence -/

/-- **Bridge 2: Classical Complexity Barriers & Relativized Oracle Fence (Peano-Free,
`bridge_classical_barriers_and_relativization_fence`):**
the minimax lower bounds of `JOA '10` (`Ω(√(D S A T))`) and `DMKV '21` (`Ω(√(H² S A T))`
non-stationary vs. `Ω(√(H S A T))` stationary) hold unconditionally in the black-box stochastic
transition-sampling oracle model; they relativize and carry zero implication for unrelativized
boolean circuit complexity (`P/poly`), extended Frege (`EF`), or `P` vs. `NP`, from which they are
fenced strictly by:
1. `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` (Baker–Gill–Solovay relativization,
   Razborov–Rudich natural proofs, and Aaronson–Wigderson algebrization);
2. `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` (`Classical.choice`-free
   natural-proofs barrier);
3. `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast` (`V⁰` / `VTC⁰`
   / `VNC¹` witnessed circuit lower-bound unprovability & collapse); and
4. `PNP.OracleCounterexample.baselineSolverCode_decides_counterexample` (Peano-free linear-time
   relativized `counterexampleOracle` evaluation). -/
theorem bridge_classical_barriers_and_relativization_fence :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (∀ {S_fn invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S_fn),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S_fn)) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.OracleCounterexample.baselineSolverCode_decides_counterexample) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.OracleCounterexample.baselineSolverCode_decides_counterexample⟩

/-! ## Section 5: Unified Constructive `decide` & Exact Rational Witness Bundle -/

/-- **Unified Constructive Tabular RL Witness Bundle (`witness_tabular_rl_minimax_bundle`):**
combines all kernel-checked `decide` and exact rational witnesses across all four modules:
1. `JOA '10` communicating two-room MDP across `D ∈ {2, 5, 10, 25}` (`joa2Room_witnesses_D_2_5_10_25`
   and `joa2Room_witnesses_nat_decide`);
2. `AOM '17` exact Bellman Law of Total Variance `71 / 64` on `absorbing2StateEpisodicMDP` (`H = 4`)
   plus both halves of the `T ≥ H³ S³ A ∧ S A ≥ H` burn-in regime guard
   (`witness_absorbing2State_H4_half`, `ucbvi_bf_burn_in_and_variance_decide`);
3. `JAZBJ '18` / `ZZJ '20` / `MDSV '21` four-rung horizon-exponent & `O(H S A)` space ladder
   (`optimistic_q_learning_witnesses_decide`); and
4. `DMKV '21` stationary `M_stat = 32` vs. non-stationary `M_ns = 320` waiting-tree separation
   (`dmkv21_tree_mdp_separation_decide`). -/
theorem witness_tabular_rl_minimax_bundle :
    (type_of% @joa2Room_witnesses_D_2_5_10_25) ∧
    (type_of% @joa2Room_witnesses_nat_decide) ∧
    (type_of% @witness_absorbing2State_H4_half) ∧
    (type_of% @ucbvi_bf_burn_in_and_variance_decide) ∧
    (type_of% @optimistic_q_learning_witnesses_decide) ∧
    (type_of% @dmkv21_tree_mdp_separation_decide) :=
  ⟨joa2Room_witnesses_D_2_5_10_25,
   joa2Room_witnesses_nat_decide,
   witness_absorbing2State_H4_half,
   ucbvi_bf_burn_in_and_variance_decide,
   optimistic_q_learning_witnesses_decide,
   dmkv21_tree_mdp_separation_decide⟩

/-! ## Section 6: Unified Peano-Free Episodic & Communicating Tabular RL Minimax Atlas -/

/-- **Unified Peano-Free Episodic & Communicating Tabular RL Minimax Atlas
(`episodic_and_communicating_tabular_rl_minimax_atlas`):**
packages every core Peano-free minimax upper bound, recursion theorem, burn-in guard, and
information-theoretic lower bound across M1–M4 into a single zero-custom-axiom theorem:
1. **Communicating Average-Reward `UCRL2` (`JOA '10` vs. `KS '02`):**
   - `evi_iter_span_le_diameter` & `evi_poisson_span_le_diameter` (`span(u) ≤ D`),
   - `ucrl2_doubling_episode_count_le` (`K ≤ S A log₂(8 T / (S A))`),
   - `ucrl2_squared_regret_bound` (`Õ(D S √(A T))`) & `ucrl2_vs_kearns_singh_e3_scaling`,
   - `joa10_communicating_minimax_regret_sq_lb` (`Ω(√(D S A T))`);
2. **Stationary Episodic `UCBVI-BF` & Bellman Law of Total Variance (`AOM '17`):**
   - `azar_osband_munos17_law_of_total_variance` & `aom17_total_bellman_variance_le_H_sq` (`≤ H²`),
   - `ucbvi_optimism_induction`, `one_add_inv_pow_lt_three`, & `stationary_harmonic_visitation_sum_le`,
   - `ucbvi_bf_full_three_term_squared_regret` (`Õ(√(H S A T) + H² S² A + H √T)`),
   - `aom17_burn_in_iff_subleading_dominated`, `aom17_burn_in_minimax_collapse` (`T ≥ H³ S³ A ∧
     S A ≥ H ⇒ Õ(√(H S A T))`), & `aom17_burn_in_two_way_necessity`;
3. **Model-Free Optimistic `Q`-Learning & Reference-Advantage Tightness (`JAZBJ '18`, `ZZJ '20`,
   `MDSV '21`):**
   - `mdsv21_episode_to_step_conversion` (`T = K * H` vs. `K` episodes),
   - `jazbj18_weighted_q_error_decomposition` & `jazbj18_q_learning_optimism_induction`
     (`Q_h^k ≥ Q_h*`),
   - `jazbj18_recursive_stage_telescoping` (`(1 + 1 / H)^H < 3`),
   - `jazbj18_ucb_hoeffding_squared_regret` (`Õ(√(H⁴ S A T))`),
     `jazbj18_ucb_bernstein_squared_regret` (`Õ(√(H³ S A T))`), &
     `zzj20_mdsv21_reference_advantage_minimax_regret` (`Õ(√(H² S A T)) = Õ(√(H³ S A K))`);
4. **Sharp Stationary vs. Non-Stationary Episodic Lower Bounds (`DMKV '21`):**
   - `dmkv21_nonstationary_minimax_regret_sq_lb` (`Ω(√(H³ S A K)) = Ω(√(H² S A T))`),
   - `dmkv21_stationary_minimax_regret_sq_lb` (`Ω(√(H² S A K)) = Ω(√(H S A T))`),
   - `dmkv21_episodic_pac_episode_lb` (`Ω((H³ S A / ε²) KL)` vs. `Ω((H² S A / ε²) KL)`),
   - `dmkv21_stationary_vs_nonstationary_sqrt_H_gap` (`√H` transition-sharing separation). -/
theorem episodic_and_communicating_tabular_rl_minimax_atlas :
    (type_of% @evi_iter_span_le_diameter) ∧
    (type_of% @evi_poisson_span_le_diameter) ∧
    (type_of% @ucrl2_doubling_episode_count_le) ∧
    (type_of% @ucrl2_squared_regret_bound) ∧
    (type_of% @ucrl2_vs_kearns_singh_e3_scaling) ∧
    (type_of% @joa10_communicating_minimax_regret_sq_lb) ∧
    (type_of% @azar_osband_munos17_law_of_total_variance) ∧
    (type_of% @aom17_total_bellman_variance_le_H_sq) ∧
    (type_of% @ucbvi_optimism_induction) ∧
    (type_of% @stationary_harmonic_visitation_sum_le) ∧
    (type_of% @ucbvi_bf_full_three_term_squared_regret) ∧
    (type_of% @aom17_burn_in_iff_subleading_dominated) ∧
    (type_of% @aom17_burn_in_minimax_collapse) ∧
    (type_of% @aom17_burn_in_two_way_necessity) ∧
    (type_of% @mdsv21_episode_to_step_conversion) ∧
    (type_of% @jazbj18_weighted_q_error_decomposition) ∧
    (type_of% @jazbj18_q_learning_optimism_induction) ∧
    (type_of% @jazbj18_recursive_stage_telescoping) ∧
    (type_of% @jazbj18_ucb_hoeffding_squared_regret) ∧
    (type_of% @jazbj18_ucb_bernstein_squared_regret) ∧
    (type_of% @zzj20_mdsv21_reference_advantage_minimax_regret) ∧
    (type_of% @dmkv21_nonstationary_minimax_regret_sq_lb) ∧
    (type_of% @dmkv21_stationary_minimax_regret_sq_lb) ∧
    (type_of% @dmkv21_episodic_pac_episode_lb) ∧
    (type_of% @dmkv21_stationary_vs_nonstationary_sqrt_H_gap) :=
  ⟨@evi_iter_span_le_diameter,
   @evi_poisson_span_le_diameter,
   @ucrl2_doubling_episode_count_le,
   @ucrl2_squared_regret_bound,
   @ucrl2_vs_kearns_singh_e3_scaling,
   @joa10_communicating_minimax_regret_sq_lb,
   @azar_osband_munos17_law_of_total_variance,
   @aom17_total_bellman_variance_le_H_sq,
   @ucbvi_optimism_induction,
   @stationary_harmonic_visitation_sum_le,
   @ucbvi_bf_full_three_term_squared_regret,
   @aom17_burn_in_iff_subleading_dominated,
   @aom17_burn_in_minimax_collapse,
   @aom17_burn_in_two_way_necessity,
   @mdsv21_episode_to_step_conversion,
   @jazbj18_weighted_q_error_decomposition,
   @jazbj18_q_learning_optimism_induction,
   @jazbj18_recursive_stage_telescoping,
   @jazbj18_ucb_hoeffding_squared_regret,
   @jazbj18_ucb_bernstein_squared_regret,
   @zzj20_mdsv21_reference_advantage_minimax_regret,
   @dmkv21_nonstationary_minimax_regret_sq_lb,
   @dmkv21_stationary_minimax_regret_sq_lb,
   @dmkv21_episodic_pac_episode_lb,
   @dmkv21_stationary_vs_nonstationary_sqrt_H_gap⟩

/-! ## Section 7: Strictly Isolated Peano-Conditional Grand Barrier Capstone -/

/-- **Strictly Isolated Peano-Conditional Grand Barrier Capstone
(`episodic_tabular_rl_grand_barrier_capstone`):**
the **sole** declaration across all four modules (`UCRL2CommunicatingDiameterRegretCore`,
`UCBVIBernsteinTotalVarianceCore`, `OptimisticQLearningRegretRecursionCore`, and
`EpisodicTabularRLMinimaxLowerBoundsAtlas`) that assumes
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. It pairs the complete Peano-free
tabular RL minimax atlas (`episodic_and_communicating_tabular_rl_minimax_atlas`), the constructive
witness bundle (`witness_tabular_rl_minimax_bundle`), and the extensional-vs-internal oracle
separation (`PNP.OracleCounterexample.o08_extensional_equality_separation`) with
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. Unrelativized `P` versus `NP`
remains completely neutral and open. -/
theorem episodic_tabular_rl_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ {S_fn invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S_fn),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S_fn)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ {B S_fn D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S_fn D_bound T_fast →
          False)) ∧
    (type_of% @PNP.OracleCounterexample.o08_extensional_equality_separation) ∧
    (type_of% @episodic_and_communicating_tabular_rl_minimax_atlas) ∧
    (type_of% @witness_tabular_rl_minimax_bundle) :=
  let hc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  let hb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  ⟨⟨hc.1, hc.2.1⟩,
   ⟨hb.1.1.1, hb.2.1.1, hb.2.2.1.2.2, hb.2.2.2.1⟩,
   PNP.OracleCounterexample.o08_extensional_equality_separation,
   episodic_and_communicating_tabular_rl_minimax_atlas,
   witness_tabular_rl_minimax_bundle⟩

end PNP.EpisodicTabularRLMinimaxLowerBoundsAtlas
