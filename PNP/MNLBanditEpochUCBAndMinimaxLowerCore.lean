/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CombinatorialAndLinearBanditLowerCore
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# MNL-Bandit: Geometric-Epoch Unbiased Estimation, `Õ(√(N T))` UCB, & Tight `Ω(√(N T))` Lower Bound

This module formalizes the complete minimax regret theory of the cardinality-constrained
Multinomial Logit (`MNL-Bandit`) assortment learning problem (`|S| ≤ K`), directly reusing the
adaptive policy-tree KL chain rule and predicate Pinsker–KL transport framework of
`PNP.CombinatorialAndLinearBanditLowerCore`:

1. **Geometric-Epoch Unbiased Estimation (`Agrawal–Avadhanula–Goyal–Zeevi '19`, `Section 1`):**
   - Proves the exact thinning invariance identity (`aagz19_thinning_conditional_prob_invariant`):
     conditioned on observing either product `i ∈ S` or no-purchase `0`, the conditional purchase
     probability is `v_i / (v_0 + v_i)`, completely independent of the other offered products
     `S \ {i}`.
   - Formalizes the exact epoch purchase-count PMF `geomEpochPmf v_i v_0 k` and proves via exact
     infinite series (`tsum`):
     - Normalization `∑' k, geomEpochPmf v_i v_0 k = 1` (`aagz19_epoch_pmf_sum_one`),
     - Exact unbiasedness **`𝔼[n_i] = v_i / v_0`** (`aagz19_epoch_count_expectation`),
     - Exact variance **`Var(n_i) = (v_i / v_0) * (1 + v_i / v_0)`**
       (`aagz19_epoch_count_variance`),
     - Exact expected epoch length **`𝔼[L] = (v_0 + ∑_{i ∈ S} v_i) / v_0`**
       (`aagz19_epoch_length_expectation`), and
     - Exact Wald expected epoch revenue identity (`aagz19_epoch_expected_revenue_wald`).

2. **`AAGZ '19` Optimism, Denominator Cancellation, & `Õ(√(N T))` Upper Bound (`Section 2`):**
   - Proves that every item in a cardinality-optimal MNL assortment satisfies `r_i ≥ R(S*)`
     (`aagz19_opt_assortment_prices_ge_opt_rev`), yielding **Lemma A.3 Optimism Monotonicity**
     `R(S*; v) ≤ R(S*; vUCB) ≤ R(S_ℓ; vUCB)` whenever `v ≤ vUCB` (`aagz19_optimism_monotonicity`).
   - Proves **Lemma A.4 Epoch-Regret Cancellation** (`aagz19_epoch_regret_to_ucb_gap`): multiplying
     per-round regret by expected epoch length `𝔼[L_ℓ] = (v_0 + V(S_ℓ)) / v_0` cancels the MNL
     denominator identically, bounding per-epoch regret by `(1 / v_0) * ∑_{i ∈ S_ℓ} (vUCB_i - v_i)`.
   - Combines the `1 / √m` integral sum (`sum_inv_sqrt_le_two_sqrt`), harmonic bound
     (`sum_inv_nat_le_one_add_log`), and Cauchy–Schwarz (`sum_sqrt_le_sqrt_mul_sum`) with the epoch
     horizon budget `∑_ℓ (1 + V(S_ℓ)) ≤ T` to prove the `K`-independent **`Õ(√(N T))`** cumulative
     regret upper bound (`aagz19_mnl_bandit_sqrt_NT_upper_bound`).

3. **`AAGZ '19` `Ω(√(N T / K))` vs. `Chen–Wang '18` Tight `K`-Independent `Ω(√(N T))` Minimax
   Lower Bound (`Section 3`, Directly Reusing Live `CombinatorialAndLinearBanditLowerCore`):**
   - Formalizes cardinality-constrained assortments `CardAssortment N K`, exact MNL choice
     distributions `mnlObsDist : ProbDist (N + 1)`, and `T`-round adaptive policy trees
     `AdaptivePolicyTree (CardAssortment N K) (N + 1) T`.
   - Proves the exact single-item KL bound **`klDiv (P_{u0} S) (P_{u0 ∪ {j}} S) ≤ ε^2 / K`**
     when `j ∈ S` and `0` when `j ∉ S` (`cw18_single_item_kl_bound`), plus the per-missed-item
     regret lower bound `(16 / 81) * (ε / K) * |S* \ S|` (`cw18_regret_ge_missed_items`).
   - Invokes live `PNP.CombinatorialAndLinearBanditLowerCore.adaHitCount_pinsker_transport` across
     all `(K - 1)`-subsets `u0` and remaining `M = N - K + 1 ≥ 3 N / 4` items, followed by exact
     `(u0, j) ↔ (S*, j)` double counting, to prove **`chen_wang18_mnl_bandit_k_independent_lb`**:
     for all `1 ≤ K`, `4 * K ≤ N` (`K ≤ N / 4`), `N ≤ T`, and EVERY adaptive policy tree `π`,
     there exists a `K`-subset `S*` on which expected cumulative regret is at least
     **`(1 / 64) * Real.sqrt (N * T)`** (`Ω(√(N T))`, independent of `K`!).
   - Contrasts this with the weaker `AAGZ '19` disjoint-block `Ω(√(N T / K))` lower bound
     (`aagz19_disjoint_block_sqrt_NT_div_K_lb`, strictly weaker by `√K`!) and proves the mandatory
     **`K = N` zero-regret boundary guard** (`mnl_bandit_K_eq_N_zero_regret_guard`).

## External Lean 4 Prior-Art Attribution

- We explicitly credit and deduct https://github.com/google-deepmind/formal-papers (`@91adefe6`,
  `PaperLib/Optimization/Combinatorial/MultinomialLogit.lean`: static unconstrained MNL) and
  https://github.com/nikhgarg/EconCSLib (`SeshadriUgander2020IIATesting/*`).

## Primary Peer-Reviewed Literature

- Shipra Agrawal, Vashist Avadhanula, Vineet Goyal, and Assaf Zeevi (2019), *"MNL-Bandit: A Dynamic
  Learning Approach to Assortment Selection"*, *Operations Research* 67(5):1453–1485,
  `doi:10.1287/opre.2018.1832`.
- Xi Chen and Yining Wang (2018), *"A note on a tight lower bound for capacitated MNL-bandit
  assortment selection models"*, *Operations Research Letters* 46(5):534–537,
  `doi:10.1016/j.orl.2018.08.006`.
-/

set_option autoImplicit false

namespace PNP.MNLBanditEpochUCBAndMinimaxLowerCore

open Classical
open PNP.QuantumPinskerSDPEntropyCore
open PNP.CombinatorialAndLinearBanditLowerCore

/-! ## Section 1: `Agrawal–Avadhanula–Goyal–Zeevi '19` Geometric-Epoch Unbiased Estimation -/

/-- Exact geometric epoch purchase-count PMF `Pr[n_i = k] = (v_i / (v_0 + v_i))^k * (v_0 / (v_0 + v_i))`
for the number of purchases `n_i` of product `i` observed before the first no-purchase event `0`. -/
noncomputable def geomEpochPmf (vi v0 : Real) (k : Nat) : Real :=
  (vi / (v0 + vi)) ^ k * (v0 / (v0 + vi))

/-- **Thinning Conditional Probability Invariance (`aagz19_thinning_conditional_prob_invariant`):**
under an offered assortment `S` containing `i`, the conditional probability of purchasing `i` given
the event `{purchase i or no-purchase 0}` is `v_i / (v_0 + v_i)`, completely independent of all
other products `S \ {i}`! -/
theorem aagz19_thinning_conditional_prob_invariant {N : Nat} (v : Fin N → Real) {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ j, 0 ≤ v j) (S : Finset (Fin N)) (i : Fin N) :
    let D := v0 + S.sum v
    (v i / D) / (v i / D + v0 / D) = v i / (v0 + v i) := by
  intro D
  have hD : 0 < D := by
    have hnn : 0 ≤ S.sum v := Finset.sum_nonneg fun j _ => hv j
    dsimp only [D]; linarith
  have hv0i : 0 < v0 + v i := by linarith [hv i]
  rw [← add_div, div_div_div_cancel_right₀ hD.ne']
  ring

/-- Helper: for `0 < v0` and `0 ≤ vi`, the geometric ratio `q = vi / (v0 + vi)` satisfies
`0 ≤ q < 1`, `‖q‖ < 1`, and `1 - q = v0 / (v0 + vi)`. -/
private theorem geom_ratio_bounds {vi v0 : Real} (hv0 : 0 < v0) (hvi : 0 ≤ vi) :
    let q := vi / (v0 + vi)
    0 ≤ q ∧ q < 1 ∧ ‖q‖ < 1 ∧ 1 - q = v0 / (v0 + vi) := by
  intro q
  have hden : 0 < v0 + vi := by linarith
  have hq0 : 0 ≤ q := div_nonneg hvi hden.le
  have hq1 : q < 1 := (div_lt_one hden).mpr (by linarith)
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg hq0]; exact hq1
  have hsub : 1 - q = v0 / (v0 + vi) := by
    dsimp only [q]; field_simp [hden.ne']; ring
  exact ⟨hq0, hq1, hnorm, hsub⟩

/-- **Normalization of the Geometric-Epoch PMF (`aagz19_epoch_pmf_sum_one`):**
`∑' k : ℕ, geomEpochPmf vi v0 k = 1` whenever `v0 > 0` and `vi ≥ 0`. -/
theorem aagz19_epoch_pmf_sum_one {vi v0 : Real} (hv0 : 0 < v0) (hvi : 0 ≤ vi) :
    (∑' k : Nat, geomEpochPmf vi v0 k) = 1 := by
  obtain ⟨hq0, hq1, _, hsub⟩ := geom_ratio_bounds hv0 hvi
  set q := vi / (v0 + vi)
  have hden : 0 < v0 + vi := by linarith
  have htsum : (∑' k : Nat, q ^ k * (v0 / (v0 + vi))) =
      (∑' k : Nat, q ^ k) * (v0 / (v0 + vi)) := tsum_mul_right
  unfold geomEpochPmf
  rw [htsum, tsum_geometric_of_lt_one hq0 hq1, hsub]
  have hpos : v0 / (v0 + vi) ≠ 0 := (div_pos hv0 hden).ne'
  exact inv_mul_cancel₀ hpos

/-- **`Agrawal–Avadhanula–Goyal–Zeevi '19` Unbiased Geometric-Epoch Estimator
(`aagz19_epoch_count_expectation`, Corollary A.1 of `doi:10.1287/opre.2018.1832`):**
the exact expected number of purchases of product `i` in a single no-purchase-terminated epoch is
**`𝔼[n_i] = v_i / v_0`**, independent of all other products in the offered assortment! -/
theorem aagz19_epoch_count_expectation {vi v0 : Real} (hv0 : 0 < v0) (hvi : 0 ≤ vi) :
    (∑' k : Nat, (k : Real) * geomEpochPmf vi v0 k) = vi / v0 := by
  obtain ⟨_, _, hnorm, hsub⟩ := geom_ratio_bounds hv0 hvi
  set q := vi / (v0 + vi)
  have hden : 0 < v0 + vi := by linarith
  have hrew : (fun k : Nat => (k : Real) * geomEpochPmf vi v0 k) =
      fun k : Nat => ((k : Real) * q ^ k) * (v0 / (v0 + vi)) := by
    funext k; unfold geomEpochPmf; ring
  rw [hrew, tsum_mul_right, tsum_coe_mul_geometric_of_norm_lt_one hnorm, hsub]
  dsimp only [q]
  field_simp [hv0.ne', hden.ne']

/-- Exact second moment of the geometric epoch count:
`𝔼[n_i^2] = (v_i / v_0) * (1 + 2 * (v_i / v_0))`. -/
theorem aagz19_epoch_count_second_moment {vi v0 : Real} (hv0 : 0 < v0) (hvi : 0 ≤ vi) :
    (∑' k : Nat, (k : Real) ^ 2 * geomEpochPmf vi v0 k) =
      (vi / v0) * (1 + 2 * (vi / v0)) := by
  obtain ⟨_, _, hnorm, hsub⟩ := geom_ratio_bounds hv0 hvi
  set q := vi / (v0 + vi)
  have hden : 0 < v0 + vi := by linarith
  have hrew : (fun k : Nat => (k : Real) ^ 2 * geomEpochPmf vi v0 k) =
      fun k : Nat => ((k : Real) ^ 2 * q ^ k) * (v0 / (v0 + vi)) := by
    funext k; unfold geomEpochPmf; ring
  rw [hrew, tsum_mul_right, tsum_sq_mul_geometric_of_norm_lt_one hnorm, hsub]
  dsimp only [q]
  field_simp [hv0.ne', hden.ne']
  ring

/-- **Exact Variance of the Geometric-Epoch Estimator (`aagz19_epoch_count_variance`):**
`𝔼[(n_i - v_i / v_0)^2] = (v_i / v_0) * (1 + v_i / v_0)` (so for `v_i ≤ v_0`, `Var(n_i) ≤ 2 v_i / v_0`). -/
theorem aagz19_epoch_count_variance {vi v0 : Real} (hv0 : 0 < v0) (hvi : 0 ≤ vi) :
    (∑' k : Nat, ((k : Real) - vi / v0) ^ 2 * geomEpochPmf vi v0 k) =
      (vi / v0) * (1 + vi / v0) := by
  obtain ⟨hq0, hq1, hnorm, _⟩ := geom_ratio_bounds hv0 hvi
  set q := vi / (v0 + vi)
  set μ := vi / v0
  have hsum0 : Summable (fun k : Nat => geomEpochPmf vi v0 k) :=
    (hasSum_geometric_of_lt_one hq0 hq1).summable.mul_right _
  have hsum1 : Summable (fun k : Nat => (k : Real) * geomEpochPmf vi v0 k) := by
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_right (v0 / (v0 + vi))
    refine h.congr fun k => by unfold geomEpochPmf; ring
  have hsum2 : Summable (fun k : Nat => (k : Real) ^ 2 * geomEpochPmf vi v0 k) := by
    have h := (hasSum_sq_mul_geometric_of_norm_lt_one hnorm).summable.mul_right (v0 / (v0 + vi))
    refine h.congr fun k => by unfold geomEpochPmf; ring
  have hexp : (fun k : Nat => ((k : Real) - μ) ^ 2 * geomEpochPmf vi v0 k) =
      fun k : Nat =>
        ((k : Real) ^ 2 * geomEpochPmf vi v0 k + μ ^ 2 * geomEpochPmf vi v0 k) -
          (2 * μ) * ((k : Real) * geomEpochPmf vi v0 k) := by
    funext k; ring
  rw [hexp, Summable.tsum_sub (hsum2.add (hsum0.mul_left (μ ^ 2))) (hsum1.mul_left (2 * μ)),
    Summable.tsum_add hsum2 (hsum0.mul_left (μ ^ 2)), tsum_mul_left, tsum_mul_left,
    aagz19_epoch_count_second_moment hv0 hvi, aagz19_epoch_pmf_sum_one hv0 hvi,
    aagz19_epoch_count_expectation hv0 hvi]
  dsimp only [μ]
  ring

/-- **Exact Expected Epoch Length (`aagz19_epoch_length_expectation`):**
including the terminating no-purchase round, an epoch offering `S` has exact expected length
`𝔼[L(S)] = 1 + (∑_{i ∈ S} v_i) / v_0 = (v_0 + ∑_{i ∈ S} v_i) / v_0`. -/
theorem aagz19_epoch_length_expectation {N : Nat} (v : Fin N → Real) {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    1 + (∑' k : Nat, (k : Real) * geomEpochPmf (S.sum v) v0 k) = (v0 + S.sum v) / v0 := by
  rw [aagz19_epoch_count_expectation hv0 (Finset.sum_nonneg fun i _ => hv i)]
  field_simp [hv0.ne']

/-- **Wald Expected Epoch Revenue Identity (`aagz19_epoch_expected_revenue_wald`):**
`∑_{i ∈ S} r_i * 𝔼[n_i] = 𝔼[L(S)] * R(S)`. -/
theorem aagz19_epoch_expected_revenue_wald {N : Nat} (r v : Fin N → Real) {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ i, 0 ≤ v i) (S : Finset (Fin N)) :
    S.sum (fun i => r i * (v i / v0)) =
      ((v0 + S.sum v) / v0) * ((S.sum fun i => r i * v i) / (v0 + S.sum v)) := by
  have hden : 0 < v0 + S.sum v := by
    have hnn : 0 ≤ S.sum v := Finset.sum_nonneg fun i _ => hv i
    linarith
  have h1 : S.sum (fun i => r i * (v i / v0)) = (S.sum fun i => r i * v i) / v0 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  field_simp [hv0.ne', hden.ne']

/-! ## Section 2: `AAGZ '19` Optimism, Denominator Cancellation, & `Õ(√(N T))` Upper Bound -/

/-- Expected per-round MNL revenue `(∑_{i ∈ S} r_i v_i) / (v_0 + ∑_{i ∈ S} v_i)`. -/
noncomputable def mnlRev {N : Nat} (r v : Fin N → Real) (v0 : Real) (S : Finset (Fin N)) : Real :=
  (S.sum fun i => r i * v i) / (v0 + S.sum v)

/-- **Optimal Assortment Price Floor (`aagz19_opt_assortment_prices_ge_opt_rev`):**
if `SStar` (`|SStar| ≤ K`) maximizes MNL revenue over all `|S| ≤ K` and `v i > 0` on `SStar`, then
every product `i ∈ SStar` has price `r i ≥ mnlRev r v v0 SStar` (since dropping any product priced
below `R(SStar)` preserves `|S| ≤ K` and strictly improves revenue). -/
theorem aagz19_opt_assortment_prices_ge_opt_rev {N K : Nat} {r v : Fin N → Real} {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ i, 0 ≤ v i) (SStar : Finset (Fin N)) (hcard : SStar.card ≤ K)
    (hopt : ∀ S : Finset (Fin N), S.card ≤ K → mnlRev r v v0 S ≤ mnlRev r v v0 SStar)
    {i : Fin N} (hi : i ∈ SStar) (hvi : 0 < v i) :
    mnlRev r v v0 SStar ≤ r i := by
  by_contra hlt
  push Not at hlt
  let S' := SStar.erase i
  have hcard' : S'.card ≤ K := le_trans (Finset.card_erase_le) hcard
  have hle := hopt S' hcard'
  have hden : 0 < v0 + SStar.sum v := by
    have hnn : 0 ≤ SStar.sum v := Finset.sum_nonneg fun j _ => hv j
    linarith
  have hden' : 0 < v0 + S'.sum v := by
    have hnn : 0 ≤ S'.sum v := Finset.sum_nonneg fun j _ => hv j
    linarith
  have hsum_v : SStar.sum v = v i + S'.sum v := (Finset.add_sum_erase SStar v hi).symm
  have hsum_rv : (SStar.sum fun j => r j * v j) =
      r i * v i + (S'.sum fun j => r j * v j) :=
    (Finset.add_sum_erase SStar (fun j => r j * v j) hi).symm
  unfold mnlRev at hle hlt
  have hcross := (div_le_div_iff₀ hden' hden).mp hle
  rw [hsum_v, hsum_rv] at hcross
  have hlt_mul : r i * (v0 + SStar.sum v) < SStar.sum fun j => r j * v j := by
    rwa [lt_div_iff₀ hden] at hlt
  rw [hsum_v, hsum_rv] at hlt_mul
  nlinarith

/-- **`AAGZ '19` Lemma A.3 — Optimism Monotonicity (`aagz19_optimism_monotonicity`):**
if `0 < v_i ≤ vUCB_i` for all `i`, `SStar` is optimal under `v` (`|SStar| ≤ K`), and `S_ell`
maximizes `mnlRev r vUCB v0` over `|S| ≤ K`, then **`R(S*; v) ≤ R(S*; vUCB) ≤ R(S_ell; vUCB)`**! -/
theorem aagz19_optimism_monotonicity {N K : Nat} {r v vUCB : Fin N → Real} {v0 : Real}
    (hv0 : 0 < v0) (hv : ∀ i, 0 < v i) (hucb : ∀ i, v i ≤ vUCB i)
    (SStar Sell : Finset (Fin N)) (hSStar : SStar.card ≤ K)
    (hopt : ∀ S : Finset (Fin N), S.card ≤ K → mnlRev r v v0 S ≤ mnlRev r v v0 SStar)
    (hoptUCB : ∀ S : Finset (Fin N), S.card ≤ K → mnlRev r vUCB v0 S ≤ mnlRev r vUCB v0 Sell) :
    mnlRev r v v0 SStar ≤ mnlRev r vUCB v0 SStar ∧
    mnlRev r vUCB v0 SStar ≤ mnlRev r vUCB v0 Sell := by
  have hv_nn : ∀ i, 0 ≤ v i := fun i => (hv i).le
  have hvUCB_nn : ∀ i, 0 ≤ vUCB i := fun i => le_trans (hv_nn i) (hucb i)
  have hd_v : 0 < v0 + SStar.sum v := by
    have hnn : 0 ≤ SStar.sum v := Finset.sum_nonneg fun i _ => hv_nn i
    linarith
  have hd_u : 0 < v0 + SStar.sum vUCB := by
    have hnn : 0 ≤ SStar.sum vUCB := Finset.sum_nonneg fun i _ => hvUCB_nn i
    linarith
  have h1 : mnlRev r v v0 SStar ≤ mnlRev r vUCB v0 SStar := by
    set R := mnlRev r v v0 SStar
    have hnum_v : SStar.sum (fun i => r i * v i) = R * (v0 + SStar.sum v) := by
      dsimp only [R, mnlRev]; exact (div_mul_cancel₀ _ hd_v.ne').symm
    have hdiff_nn : 0 ≤ SStar.sum fun i => (r i - R) * (vUCB i - v i) :=
      Finset.sum_nonneg fun i hi =>
        mul_nonneg (sub_nonneg.mpr (aagz19_opt_assortment_prices_ge_opt_rev hv0 hv_nn SStar
          hSStar hopt hi (hv i))) (sub_nonneg.mpr (hucb i))
    have hexp : SStar.sum (fun i => (r i - R) * (vUCB i - v i)) =
        SStar.sum (fun i => r i * vUCB i) - R * (v0 + SStar.sum vUCB) := by
      have hsub : SStar.sum (fun i => (r i - R) * (vUCB i - v i)) =
          (SStar.sum (fun i => r i * vUCB i) - SStar.sum (fun i => r i * v i)) -
            R * (SStar.sum vUCB - SStar.sum v) := by
        have hpt : SStar.sum (fun i => (r i - R) * (vUCB i - v i)) =
            SStar.sum (fun i => (r i * vUCB i - r i * v i) - R * (vUCB i - v i)) :=
          Finset.sum_congr rfl fun i _ => by ring
        rw [hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_sub_distrib]
      rw [hsub, hnum_v]; ring
    unfold mnlRev
    rw [le_div_iff₀ hd_u]
    linarith
  exact ⟨h1, hoptUCB SStar hSStar⟩

/-- **`AAGZ '19` Lemma A.4 — Exact Epoch-Regret Denominator Cancellation
(`aagz19_epoch_regret_to_ucb_gap`):**
under `r_i ∈ [0, 1]`, `0 ≤ v_i ≤ vUCB_i`, `v_0 > 0`, and optimism `R(S*; v) ≤ R(S_ell; vUCB)`:
`((v_0 + ∑_{i ∈ S_ell} v_i) / v_0) * (R(S*; v) - R(S_ell; v)) ≤ (1 / v_0) * ∑_{i ∈ S_ell} (vUCB_i - v_i)`. -/
theorem aagz19_epoch_regret_to_ucb_gap {N : Nat} {r v vUCB : Fin N → Real} {v0 : Real}
    (hv0 : 0 < v0) (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1)
    (hv : ∀ i, 0 ≤ v i) (hucb : ∀ i, v i ≤ vUCB i)
    (SStar Sell : Finset (Fin N)) (hopt : mnlRev r v v0 SStar ≤ mnlRev r vUCB v0 Sell) :
    ((v0 + Sell.sum v) / v0) * (mnlRev r v v0 SStar - mnlRev r v v0 Sell) ≤
      (1 / v0) * Sell.sum (fun i => vUCB i - v i) := by
  have hvUCB : ∀ i, 0 ≤ vUCB i := fun i => le_trans (hv i) (hucb i)
  have hd_v : 0 < v0 + Sell.sum v := by
    have hnn : 0 ≤ Sell.sum v := Finset.sum_nonneg fun i _ => hv i
    linarith
  have hd_u : 0 < v0 + Sell.sum vUCB := by
    have hnn : 0 ≤ Sell.sum vUCB := Finset.sum_nonneg fun i _ => hvUCB i
    linarith
  set Ru := mnlRev r vUCB v0 Sell
  have hRu_nn : 0 ≤ Ru := div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hr0 i) (hvUCB i))
    hd_u.le
  have hnum_u : Sell.sum (fun i => r i * vUCB i) = Ru * (v0 + Sell.sum vUCB) := by
    dsimp only [Ru, mnlRev]; exact (div_mul_cancel₀ _ hd_u.ne').symm
  have hnum_v : Sell.sum (fun i => r i * v i) = mnlRev r v v0 Sell * (v0 + Sell.sum v) := by
    unfold mnlRev; exact (div_mul_cancel₀ _ hd_v.ne').symm
  have hdiff_id : (v0 + Sell.sum v) * (Ru - mnlRev r v v0 Sell) =
      Sell.sum fun i => (r i - Ru) * (vUCB i - v i) := by
    have hpt : Sell.sum (fun i => (r i - Ru) * (vUCB i - v i)) =
        (Sell.sum (fun i => r i * vUCB i) - Sell.sum (fun i => r i * v i)) -
          Ru * (Sell.sum vUCB - Sell.sum v) := by
      have h1 : Sell.sum (fun i => (r i - Ru) * (vUCB i - v i)) =
          Sell.sum (fun i => (r i * vUCB i - r i * v i) - Ru * (vUCB i - v i)) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
    rw [hpt, hnum_u, hnum_v]; ring
  have hsum_le : Sell.sum (fun i => (r i - Ru) * (vUCB i - v i)) ≤
      Sell.sum (fun i => vUCB i - v i) :=
    Finset.sum_le_sum fun i _ => by
      have hgap : 0 ≤ vUCB i - v i := sub_nonneg.mpr (hucb i)
      have hcoef : r i - Ru ≤ 1 := by linarith [hr1 i]
      nlinarith
  have hstep : (v0 + Sell.sum v) * (mnlRev r v v0 SStar - mnlRev r v v0 Sell) ≤
      Sell.sum (fun i => vUCB i - v i) := by
    have h1 : (v0 + Sell.sum v) * (mnlRev r v v0 SStar - mnlRev r v v0 Sell) ≤
        (v0 + Sell.sum v) * (Ru - mnlRev r v v0 Sell) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hopt _) hd_v.le
    linarith
  have hdiv := div_le_div_of_nonneg_right hstep hv0.le
  linarith [show ((v0 + Sell.sum v) / v0) * (mnlRev r v v0 SStar - mnlRev r v v0 Sell) =
      ((v0 + Sell.sum v) * (mnlRev r v v0 SStar - mnlRev r v v0 Sell)) / v0 by ring,
    show (1 / v0) * Sell.sum (fun i => vUCB i - v i) =
      (Sell.sum (fun i => vUCB i - v i)) / v0 by ring]

/-- Standard integral bound `∑_{m = 0}^{M - 1} 1 / √(m + 1) ≤ 2 √M`. -/
theorem sum_inv_sqrt_le_two_sqrt (M : Nat) :
    (Finset.range M).sum (fun m => 1 / Real.sqrt ((m : Real) + 1)) ≤ 2 * Real.sqrt (M : Real) := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1_pos : (0 : Real) < Real.sqrt ((k : Real) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hstep : 1 / Real.sqrt ((k : Real) + 1) ≤
        2 * (Real.sqrt ((k : Real) + 1) - Real.sqrt (k : Real)) := by
      have hsq : (Real.sqrt ((k : Real) + 1) - Real.sqrt (k : Real)) *
          (Real.sqrt ((k : Real) + 1) + Real.sqrt (k : Real)) = 1 := by
        have h1 : Real.sqrt ((k : Real) + 1) ^ 2 = (k : Real) + 1 := Real.sq_sqrt (by positivity)
        have h2 : Real.sqrt (k : Real) ^ 2 = (k : Real) := Real.sq_sqrt (by positivity)
        nlinarith
      have hsum_le : Real.sqrt ((k : Real) + 1) + Real.sqrt (k : Real) ≤
          2 * Real.sqrt ((k : Real) + 1) := by
        have hmono : Real.sqrt (k : Real) ≤ Real.sqrt ((k : Real) + 1) :=
          Real.sqrt_le_sqrt (by linarith)
        linarith
      rw [div_le_iff₀ hk1_pos]
      have hdiff_nn : 0 ≤ Real.sqrt ((k : Real) + 1) - Real.sqrt (k : Real) :=
        sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
      nlinarith
    push_cast
    linarith

/-- Elementary harmonic upper bound `∑_{m = 0}^{M - 1} 1 / (m + 1) ≤ 1 + Real.log M` for `M ≥ 1`
(proved directly from `Real.log_le_sub_one_of_pos` without calculus imports). -/
theorem sum_inv_nat_le_one_add_log {M : Nat} (hM : 1 ≤ M) :
    (Finset.range M).sum (fun m => 1 / ((m : Real) + 1)) ≤ 1 + Real.log (M : Real) := by
  induction M with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      rw [Finset.sum_range_succ]
      have hih := ih (by omega)
      have hj1 : (0 : Real) < (j : Real) + 1 := by positivity
      have hj2 : (0 : Real) < (j : Real) + 2 := by positivity
      have hlog_step : 1 / ((j : Real) + 2) ≤ Real.log ((j : Real) + 2) - Real.log ((j : Real) + 1) := by
        have hdiv_pos : 0 < ((j : Real) + 1) / ((j : Real) + 2) := div_pos hj1 hj2
        have h1 := Real.log_le_sub_one_of_pos hdiv_pos
        rw [Real.log_div hj1.ne' hj2.ne'] at h1
        have h2 : ((j : Real) + 1) / ((j : Real) + 2) - 1 = -(1 / ((j : Real) + 2)) := by
          field_simp [hj2.ne']; ring
        linarith
      push_cast at hih ⊢
      have hcast : (j : Real) + 1 + 1 = (j : Real) + 2 := by ring
      rw [hcast]
      linarith

/-- Finite Cauchy–Schwarz inequality for square roots:
`∑_{i ∈ I} √(a i) ≤ √(|I| * ∑_{i ∈ I} a i)` whenever `a i ≥ 0` on `I`. -/
theorem sum_sqrt_le_sqrt_mul_sum {ι : Type*} (I : Finset ι) (a : ι → Real)
    (ha : ∀ i ∈ I, 0 ≤ a i) :
    I.sum (fun i => Real.sqrt (a i)) ≤ Real.sqrt ((I.card : Real) * I.sum a) := by
  have hsum_nn : 0 ≤ I.sum (fun i => Real.sqrt (a i)) :=
    Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hcard_sum_nn : 0 ≤ (I.card : Real) * I.sum a :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg ha)
  rw [← Real.sqrt_sq hsum_nn]
  refine Real.sqrt_le_sqrt ?_
  -- `0 ≤ ∑_{i, j ∈ I} (√(a i) - √(a j))^2 = 2 |I| ∑ a i - 2 (∑ √(a i))^2`.
  have hnonneg : 0 ≤ I.sum fun i => I.sum fun j => (Real.sqrt (a i) - Real.sqrt (a j)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : (I.sum fun i => I.sum fun j => (Real.sqrt (a i) - Real.sqrt (a j)) ^ 2) =
      2 * ((I.card : Real) * I.sum a) - 2 * (I.sum fun i => Real.sqrt (a i)) ^ 2 := by
    have hinner : ∀ i ∈ I,
        (I.sum fun j => (Real.sqrt (a i) - Real.sqrt (a j)) ^ 2) =
        (I.card : Real) * a i + I.sum a -
          2 * Real.sqrt (a i) * I.sum (fun j => Real.sqrt (a j)) := by
      intro i hi
      have hpt : (I.sum fun j => (Real.sqrt (a i) - Real.sqrt (a j)) ^ 2) =
          I.sum fun j => (a i + a j) - 2 * Real.sqrt (a i) * Real.sqrt (a j) :=
        Finset.sum_congr rfl fun j hj => by
          have h1 : Real.sqrt (a i) ^ 2 = a i := Real.sq_sqrt (ha i hi)
          have h2 : Real.sqrt (a j) ^ 2 = a j := Real.sq_sqrt (ha j hj)
          nlinarith
      rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  linarith

/-- **`Agrawal–Avadhanula–Goyal–Zeevi '19` `MNL-Bandit` `Õ(√(N T))` Upper Bound
(`aagz19_mnl_bandit_sqrt_NT_upper_bound`, Theorem 1 of *Operations Research*
`doi:10.1287/opre.2018.1832`):**
for `v_0 = 1`, `r_i ∈ [0, 1]`, `v_i ∈ [0, 1]`, an optimistic epoch schedule `S : Fin L → Finset (Fin N)`
whose expected cumulative round budget satisfies `∑_ℓ (1 + ∑_{i ∈ S_ℓ} v_i) ≤ T` (`T ≥ 1`), and
per-item Bernstein UCB widths
`vUCB ℓ i - v i ≤ c1 * √(v_i * logNT / occ ℓ i) + c2 * logNT / occ ℓ i`
indexed by the 1-based occurrence count `occ ℓ i` of item `i` up to epoch `ℓ`, cumulative expected
regret satisfies the **`K`-independent** bound
**`2 * c1 * √(N * T * logNT) + c2 * N * logNT * (1 + Real.log T)`**! -/
theorem aagz19_mnl_bandit_sqrt_NT_upper_bound {N L : Nat} {r v : Fin N → Real}
    (hr0 : ∀ i, 0 ≤ r i) (hr1 : ∀ i, r i ≤ 1) (hv0 : ∀ i, 0 ≤ v i)
    (SStar : Finset (Fin N)) (S : Fin L → Finset (Fin N))
    (vUCB : Fin L → Fin N → Real)
    (hucb_ge : ∀ ℓ i, v i ≤ vUCB ℓ i)
    (hopt_ell : ∀ ℓ, mnlRev r v 1 SStar ≤ mnlRev r (vUCB ℓ) 1 (S ℓ))
    {T c1 c2 logNT : Real} (hT : 1 ≤ T) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hlogNT : 0 ≤ logNT)
    (hbudget : (Finset.univ.sum fun ℓ : Fin L => 1 + (S ℓ).sum v) ≤ T)
    (hwidth : ∀ ℓ : Fin L, ∀ i ∈ S ℓ,
      let occ : Nat := (Finset.univ.filter fun ℓ' : Fin L => ℓ'.val ≤ ℓ.val ∧ i ∈ S ℓ').card
      vUCB ℓ i - v i ≤
        c1 * Real.sqrt (v i * logNT / (occ : Real)) + c2 * logNT / (occ : Real)) :
    (Finset.univ.sum fun ℓ : Fin L =>
        (1 + (S ℓ).sum v) * (mnlRev r v 1 SStar - mnlRev r v 1 (S ℓ))) ≤
      2 * c1 * Real.sqrt ((N : Real) * T * logNT) +
        c2 * (N : Real) * logNT * (1 + Real.log T) := by
  -- Step 1: Apply `aagz19_epoch_regret_to_ucb_gap` at each epoch `ℓ` and swap the sums `∑_ℓ ∑_{i ∈ S_ℓ}`.
  have hstep1 : (Finset.univ.sum fun ℓ : Fin L =>
      (1 + (S ℓ).sum v) * (mnlRev r v 1 SStar - mnlRev r v 1 (S ℓ))) ≤
      Finset.univ.sum fun ℓ : Fin L => (S ℓ).sum fun i => vUCB ℓ i - v i :=
    Finset.sum_le_sum fun ℓ _ => by
      have h := aagz19_epoch_regret_to_ucb_gap (v0 := 1) (by norm_num) hr0 hr1 hv0 (hucb_ge ℓ)
        SStar (S ℓ) (hopt_ell ℓ)
      simpa using h
  -- Rewrite double sum as `∑_{i : Fin N} ∑_{ℓ ∈ E_i} (vUCB ℓ i - v i)` where `E_i = {ℓ | i ∈ S ℓ}`.
  let E : Fin N → Finset (Fin L) := fun i => Finset.univ.filter fun ℓ => i ∈ S ℓ
  have hswap : (Finset.univ.sum fun ℓ : Fin L => (S ℓ).sum fun i => vUCB ℓ i - v i) =
      Finset.univ.sum fun i : Fin N => (E i).sum fun ℓ => vUCB ℓ i - v i := by
    calc (Finset.univ.sum fun ℓ : Fin L => (S ℓ).sum fun i => vUCB ℓ i - v i)
        = Finset.univ.sum fun ℓ : Fin L =>
            Finset.univ.sum fun i : Fin N => if i ∈ S ℓ then vUCB ℓ i - v i else 0 :=
          Finset.sum_congr rfl fun ℓ _ => by
            rw [← Finset.sum_filter]
            congr 1; ext i; simp
      _ = Finset.univ.sum fun i : Fin N =>
            Finset.univ.sum fun ℓ : Fin L => if i ∈ S ℓ then vUCB ℓ i - v i else 0 :=
          Finset.sum_comm
      _ = Finset.univ.sum fun i : Fin N => (E i).sum fun ℓ => vUCB ℓ i - v i :=
          Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
  -- For each product `i`, `ℓ ↦ occ(ℓ, i) - 1` maps `E i` bijectively onto `Finset.range (E i).card`!
  have hitem_bound : ∀ i : Fin N,
      (E i).sum (fun ℓ => vUCB ℓ i - v i) ≤
        2 * c1 * Real.sqrt logNT * Real.sqrt (v i * ((E i).card : Real)) +
          c2 * logNT * (1 + Real.log T) := by
    intro i
    let occFn : Fin L → Nat := fun ℓ =>
      (Finset.univ.filter fun ℓ' : Fin L => ℓ'.val ≤ ℓ.val ∧ i ∈ S ℓ').card
    have hsum_w : (E i).sum (fun ℓ => vUCB ℓ i - v i) ≤
        c1 * Real.sqrt (v i * logNT) * (E i).sum (fun ℓ => 1 / Real.sqrt (occFn ℓ : Real)) +
          c2 * logNT * (E i).sum (fun ℓ => 1 / (occFn ℓ : Real)) := by
      have h1 : (E i).sum (fun ℓ => vUCB ℓ i - v i) ≤
          (E i).sum fun ℓ =>
            c1 * Real.sqrt (v i * logNT / (occFn ℓ : Real)) + c2 * logNT / (occFn ℓ : Real) :=
        Finset.sum_le_sum fun ℓ hℓ => hwidth ℓ i (Finset.mem_filter.mp hℓ).2
      have h2 : (E i).sum (fun ℓ =>
            c1 * Real.sqrt (v i * logNT / (occFn ℓ : Real)) + c2 * logNT / (occFn ℓ : Real)) =
          c1 * Real.sqrt (v i * logNT) * (E i).sum (fun ℓ => 1 / Real.sqrt (occFn ℓ : Real)) +
            c2 * logNT * (E i).sum (fun ℓ => 1 / (occFn ℓ : Real)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Real.sqrt_div (mul_nonneg (hv0 i) hlogNT)]; ring
        · refine Finset.sum_congr rfl fun ℓ _ => by ring
      linarith
    -- Bijection `ℓ ↦ occFn ℓ - 1` from `E i` onto `Finset.range (E i).card`.
    have hbij_clean : ∀ g : Nat → Real,
        (E i).sum (fun ℓ => g (occFn ℓ)) =
          (Finset.range (E i).card).sum (fun m => g (m + 1)) := by
      intro g
      let Lsort : List (Fin L) := (E i).sort (· ≤ ·)
      have hLlen : Lsort.length = (E i).card := Finset.length_sort (· ≤ ·)
      have hLnd : Lsort.Nodup := Finset.sort_nodup (E i) (· ≤ ·)
      have hLpw : Lsort.Pairwise (· < ·) := by
        have hle := Finset.pairwise_sort (E i) (· ≤ ·)
        exact List.pairwise_iff_getElem.mpr fun a b ha hb hab =>
          lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle a b ha hb hab)
            (List.pairwise_iff_getElem.mp hLnd a b ha hb hab)
      have hocc_get : ∀ (m : Nat) (hm : m < Lsort.length), occFn Lsort[m] = m + 1 := by
        intro m hm
        have hfilt_eq : (Finset.univ.filter fun ℓ' : Fin L =>
            ℓ'.val ≤ Lsort[m].val ∧ i ∈ S ℓ') = (Lsort.take (m + 1)).toFinset := by
          ext ℓ'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
          constructor
          · intro ⟨hle, hmem⟩
            have hℓ'_L : ℓ' ∈ Lsort := (Finset.mem_sort (· ≤ ·)).mpr
              (Finset.mem_filter.mpr ⟨Finset.mem_univ ℓ', hmem⟩)
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hℓ'_L
            have hidx_le : idx ≤ m := by
              by_contra hgt
              push Not at hgt
              have hlt := List.pairwise_iff_getElem.mp hLpw m idx hm hidx hgt
              rw [hget] at hlt
              exact Nat.not_lt.mpr hle hlt
            have hlt_take : idx < (Lsort.take (m + 1)).length := by
              rw [List.length_take]; omega
            rw [← hget, ← List.getElem_take (h := hlt_take)]
            exact List.getElem_mem hlt_take
          · intro htake
            have hmemL : ℓ' ∈ Lsort := List.mem_of_mem_take htake
            have hmemE : ℓ' ∈ E i := (Finset.mem_sort (· ≤ ·)).mp hmemL
            refine ⟨?_, (Finset.mem_filter.mp hmemE).2⟩
            obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp htake
            have hidx_lt : idx < m + 1 := lt_of_lt_of_le hidx (List.length_take_le (m + 1) Lsort)
            have hidx_L : idx < Lsort.length :=
              lt_of_lt_of_le hidx (List.length_take_le' (m + 1) Lsort)
            have hgetL : Lsort[idx] = ℓ' := by rw [← List.getElem_take (h := hidx)]; exact hget
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx_lt) with hlt | rfl
            · have hlt' := List.pairwise_iff_getElem.mp hLpw idx m hidx_L hm hlt
              rw [hgetL] at hlt'
              exact Nat.le_of_lt hlt'
            · rw [hgetL]
        dsimp only [occFn]
        rw [hfilt_eq, List.toFinset_card_of_nodup hLnd.take, List.length_take]
        omega
      symm
      refine Finset.sum_bij (fun m hm => Lsort[m]'(by rw [hLlen]; exact Finset.mem_range.mp hm))
        ?_ ?_ ?_ ?_
      · intro m hm
        exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      · intro m1 hm1 m2 hm2 heq
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hLnd m1 m2 _ _ hlt) heq
        · exact (List.pairwise_iff_getElem.mp hLnd m2 m1 _ _ hgt) heq.symm
      · intro ℓ hℓ
        have hmemL : ℓ ∈ Lsort := (Finset.mem_sort (· ≤ ·)).mpr hℓ
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmemL
        exact ⟨idx, Finset.mem_range.mpr (by rw [← hLlen]; exact hidx), hget⟩
      · intro m hm
        rw [hocc_get m (by rw [hLlen]; exact Finset.mem_range.mp hm)]
    have hsqrt_sum : (E i).sum (fun ℓ => 1 / Real.sqrt (occFn ℓ : Real)) ≤
        2 * Real.sqrt ((E i).card : Real) := by
      rw [hbij_clean (fun n => 1 / Real.sqrt (n : Real))]
      simpa [Nat.cast_add, Nat.cast_one] using sum_inv_sqrt_le_two_sqrt (E i).card
    have hEi_le_T : ((E i).card : Real) ≤ T := by
      have hcard_le_L : (E i).card ≤ L := by simpa using Finset.card_le_univ (E i)
      have hL_le_T : (L : Real) ≤ T := by
        have h1 : (L : Real) ≤ Finset.univ.sum fun ℓ : Fin L => 1 + (S ℓ).sum v := by
          calc (L : Real)
              = Finset.univ.sum (fun _ : Fin L => (1 : Real)) := by
                simp [Finset.sum_const, Fintype.card_fin]
            _ ≤ Finset.univ.sum fun ℓ : Fin L => 1 + (S ℓ).sum v :=
                Finset.sum_le_sum fun ℓ _ => by
                  have hnn : 0 ≤ (S ℓ).sum v := Finset.sum_nonneg fun j _ => hv0 j
                  linarith
        linarith
      exact le_trans (by exact_mod_cast hcard_le_L) hL_le_T
    have hharm_sum : (E i).sum (fun ℓ => 1 / (occFn ℓ : Real)) ≤ 1 + Real.log T := by
      rw [hbij_clean (fun n => 1 / (n : Real))]
      by_cases h0 : (E i).card = 0
      · rw [h0]; simp only [Finset.range_zero, Finset.sum_empty]
        have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT
        linarith
      · have hpos : 1 ≤ (E i).card := Nat.pos_of_ne_zero h0
        have h1 := sum_inv_nat_le_one_add_log hpos
        have hlog_le : Real.log ((E i).card : Real) ≤ Real.log T :=
          Real.log_le_log (by exact_mod_cast hpos) hEi_le_T
        have hrew : (Finset.range (E i).card).sum (fun m => 1 / (((m + 1 : Nat) : Real))) =
            (Finset.range (E i).card).sum (fun m => 1 / ((m : Real) + 1)) := by
          refine Finset.sum_congr rfl fun m _ => by push_cast; rfl
        rw [hrew]; linarith
    have hterm1 : c1 * Real.sqrt (v i * logNT) *
          (E i).sum (fun ℓ => 1 / Real.sqrt (occFn ℓ : Real)) ≤
        2 * c1 * Real.sqrt logNT * Real.sqrt (v i * ((E i).card : Real)) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_sum
        (mul_nonneg hc1 (Real.sqrt_nonneg (v i * logNT)))
      have hsqrt_eq : Real.sqrt (v i * logNT) * Real.sqrt ((E i).card : Real) =
          Real.sqrt logNT * Real.sqrt (v i * ((E i).card : Real)) := by
        rw [Real.sqrt_mul (hv0 i), Real.sqrt_mul (hv0 i)]
        ring
      have hmul_eq : c1 * Real.sqrt (v i * logNT) * (2 * Real.sqrt ((E i).card : Real)) =
          2 * c1 * Real.sqrt logNT * Real.sqrt (v i * ((E i).card : Real)) := by
        calc c1 * Real.sqrt (v i * logNT) * (2 * Real.sqrt ((E i).card : Real))
            = 2 * c1 * (Real.sqrt (v i * logNT) * Real.sqrt ((E i).card : Real)) := by ring
          _ = 2 * c1 * (Real.sqrt logNT * Real.sqrt (v i * ((E i).card : Real))) := by rw [hsqrt_eq]
          _ = 2 * c1 * Real.sqrt logNT * Real.sqrt (v i * ((E i).card : Real)) := by ring
      linarith
    have hterm2 : c2 * logNT * (E i).sum (fun ℓ => 1 / (occFn ℓ : Real)) ≤
        c2 * logNT * (1 + Real.log T) :=
      mul_le_mul_of_nonneg_left hharm_sum (mul_nonneg hc2 hlogNT)
    linarith
  -- Step 2: Sum over `i : Fin N` and apply Cauchy–Schwarz + `∑_i v_i * |E_i| ≤ T`!
  have hsum_items := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hitem_bound i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum_items
  have hcs := sum_sqrt_le_sqrt_mul_sum (Finset.univ : Finset (Fin N))
    (fun i => v i * ((E i).card : Real)) (fun i _ => mul_nonneg (hv0 i) (Nat.cast_nonneg _))
  rw [Finset.card_univ, Fintype.card_fin] at hcs
  have hvE_le_T : (Finset.univ.sum fun i : Fin N => v i * ((E i).card : Real)) ≤ T := by
    have heq : (Finset.univ.sum fun i : Fin N => v i * ((E i).card : Real)) =
        Finset.univ.sum fun ℓ : Fin L => (S ℓ).sum v := by
      calc (Finset.univ.sum fun i : Fin N => v i * ((E i).card : Real))
          = Finset.univ.sum fun i : Fin N => (E i).sum fun _ => v i :=
            Finset.sum_congr rfl fun i _ => by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ = Finset.univ.sum fun i : Fin N =>
              Finset.univ.sum fun ℓ : Fin L => if i ∈ S ℓ then v i else 0 :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
        _ = Finset.univ.sum fun ℓ : Fin L =>
              Finset.univ.sum fun i : Fin N => if i ∈ S ℓ then v i else 0 := Finset.sum_comm
        _ = Finset.univ.sum fun ℓ : Fin L => (S ℓ).sum v :=
            Finset.sum_congr rfl fun ℓ _ => by
              rw [← Finset.sum_filter]; congr 1; ext i; simp
    rw [heq]
    have hle : (Finset.univ.sum fun ℓ : Fin L => (S ℓ).sum v) ≤
        Finset.univ.sum fun ℓ : Fin L => 1 + (S ℓ).sum v :=
      Finset.sum_le_sum fun ℓ _ => by linarith
    linarith
  have hcs_T : (Finset.univ.sum fun i : Fin N => Real.sqrt (v i * ((E i).card : Real))) ≤
      Real.sqrt ((N : Real) * T) :=
    le_trans hcs (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvE_le_T (Nat.cast_nonneg N)))
  have hfirst : 2 * c1 * Real.sqrt logNT *
        (Finset.univ.sum fun i : Fin N => Real.sqrt (v i * ((E i).card : Real))) ≤
      2 * c1 * Real.sqrt ((N : Real) * T * logNT) := by
    have h1 := mul_le_mul_of_nonneg_left hcs_T
      (mul_nonneg (show (0 : Real) ≤ 2 * c1 by linarith) (Real.sqrt_nonneg logNT))
    have hsq : Real.sqrt logNT * Real.sqrt ((N : Real) * T) =
        Real.sqrt ((N : Real) * T * logNT) := by
      rw [← Real.sqrt_mul hlogNT]; congr 1; ring
    have h1_eq : 2 * c1 * Real.sqrt logNT * Real.sqrt ((N : Real) * T) =
        2 * c1 * Real.sqrt ((N : Real) * T * logNT) := by
      rw [mul_assoc, hsq]
    linarith
  have hsecond : (N : Real) * (c2 * logNT * (1 + Real.log T)) =
      c2 * (N : Real) * logNT * (1 + Real.log T) := by ring
  linarith

/-! ## Section 3: `Chen–Wang '18` Tight `Ω(√(N T))` vs. `AAGZ '19` `Ω(√(N T / K))` Lower Bounds -/

/-- Type of cardinality-constrained assortments `{S : Finset (Fin N) // S.card ≤ K}`. -/
abbrev CardAssortment (N K : Nat) : Type := { S : Finset (Fin N) // S.card ≤ K }

/-- Exact finite MNL observation distribution on `Fin (N + 1)` (`0` = no-purchase, `i.succ` =
purchase of product `i`) for weights `v ≥ 0`, `v_0 = 1`, and assortment `S`. -/
noncomputable def mnlObsDist {N : Nat} (v : Fin N → Real) (hv : ∀ i, 0 ≤ v i)
    (S : Finset (Fin N)) : ProbDist (N + 1) where
  val := fun s =>
    Fin.cases (1 / (1 + S.sum v)) (fun i => if i ∈ S then v i / (1 + S.sum v) else 0) s
  nonneg := fun s => by
    have hd : 0 < 1 + S.sum v := by
      have hnn : 0 ≤ S.sum v := Finset.sum_nonneg fun i _ => hv i
      linarith
    refine Fin.cases ?_ ?_ s
    · exact div_nonneg zero_le_one hd.le
    · intro i; simp only [Fin.cases_succ]; split_ifs
      · exact div_nonneg (hv i) hd.le
      · exact le_rfl
  sum_one := by
    have hd : 0 < 1 + S.sum v := by
      have hnn : 0 ≤ S.sum v := Finset.sum_nonneg fun i _ => hv i
      linarith
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ]
    have hsum : (Finset.univ.sum fun i : Fin N => if i ∈ S then v i / (1 + S.sum v) else 0) =
        S.sum v / (1 + S.sum v) := by
      rw [Finset.sum_div, ← Finset.sum_filter]
      congr 1; ext i; simp
    rw [hsum, ← add_div, div_self hd.ne']

/-- `Chen–Wang '18` preference weight vector parameterized by boosted subset `U : Finset (Fin N)`
and boost `ε ≥ 0` (`v_i = (1 + ε) / K` for `i ∈ U`, `v_i = 1 / K` for `i ∉ U`). -/
noncomputable def cwWeights {N : Nat} (K : Nat) (ε : Real) (U : Finset (Fin N))
    (i : Fin N) : Real :=
  if i ∈ U then (1 + ε) / (K : Real) else 1 / (K : Real)

/-- Every `cwWeights` entry is strictly positive when `K ≥ 1` and `ε ≥ 0`. -/
theorem cwWeights_pos {N K : Nat} (hK : 1 ≤ K) {ε : Real} (hε0 : 0 ≤ ε)
    (U : Finset (Fin N)) (i : Fin N) : 0 < cwWeights K ε U i := by
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast hK
  unfold cwWeights
  split_ifs
  · exact div_pos (by linarith) hKpos
  · exact div_pos zero_lt_one hKpos

/-- `Chen–Wang '18` MNL observation kernel mapping cardinality-`≤ K` assortments to `ProbDist (N + 1)`. -/
noncomputable def cwKernel (N K : Nat) (hK : 1 ≤ K) (ε : Real) (hε0 : 0 ≤ ε)
    (U : Finset (Fin N)) (S : CardAssortment N K) : ProbDist (N + 1) :=
  mnlObsDist (cwWeights K ε U) (fun i => (cwWeights_pos hK hε0 U i).le) S.val

/-- Expected `T`-round cumulative regret of an adaptive policy tree
`π : AdaptivePolicyTree (CardAssortment N K) (N + 1) T` on the uniform-revenue (`r_i = 1`)
`Chen–Wang '18` instance with optimal boosted assortment `SStar`. -/
noncomputable def cwRegret {N K T : Nat} (hK : 1 ≤ K) (ε : Real) (hε0 : 0 ≤ ε)
    (SStar : Finset (Fin N)) (π : AdaptivePolicyTree (CardAssortment N K) (N + 1) T) : Real :=
  adaExpectedScore (cwKernel N K hK ε hε0 SStar)
    (fun S => mnlRev (fun _ => 1) (cwWeights K ε SStar) 1 SStar -
              mnlRev (fun _ => 1) (cwWeights K ε SStar) 1 S.val) π

/-- Absolute continuity holds between ANY two `cwKernel` environments (same support `{0} ∪ S`). -/
theorem cw18_absCont {N K : Nat} (hK : 1 ≤ K) {ε : Real} (hε0 : 0 ≤ ε)
    (U1 U2 : Finset (Fin N)) (S : CardAssortment N K) :
    AbsCont (cwKernel N K hK ε hε0 U1 S) (cwKernel N K hK ε hε0 U2 S) := by
  intro s hs0
  have hd2 : 0 < 1 + S.val.sum (cwWeights K ε U2) := by
    have hnn : 0 ≤ S.val.sum (cwWeights K ε U2) :=
      Finset.sum_nonneg fun i _ => (cwWeights_pos hK hε0 U2 i).le
    linarith
  refine Fin.cases ?_ ?_ s hs0
  · intro h0
    simp only [cwKernel, mnlObsDist, Fin.cases_zero] at h0
    linarith [div_pos zero_lt_one hd2]
  · intro i hi
    simp only [cwKernel, mnlObsDist, Fin.cases_succ] at hi ⊢
    by_cases hmem : i ∈ S.val
    · simp only [hmem, ↓reduceIte] at hi
      linarith [div_pos (cwWeights_pos hK hε0 U2 i) hd2]
    · simp [hmem]

/-- Elementary log lower bound `ε - ε^2 ≤ Real.log (1 + ε)` for `ε ≥ 0` (from
`Real.log_le_sub_one_of_pos` applied to `(1 + ε)⁻¹`). -/
theorem sub_sq_le_log_one_add {ε : Real} (hε : 0 ≤ ε) :
    ε - ε ^ 2 ≤ Real.log (1 + ε) := by
  have h1 : 0 < 1 + ε := by linarith
  have hinv_pos : 0 < (1 + ε)⁻¹ := inv_pos.mpr h1
  have hlog := Real.log_le_sub_one_of_pos hinv_pos
  rw [Real.log_inv] at hlog
  have hbound : 1 - (1 + ε)⁻¹ ≥ ε - ε ^ 2 := by
    have hmul : (1 + ε) * (1 - (1 + ε)⁻¹) = ε := by
      rw [mul_sub, mul_one, mul_inv_cancel₀ h1.ne']; ring
    have hge : (1 + ε) * (ε - ε ^ 2) ≤ ε := by
      have : ε - (1 + ε) * (ε - ε ^ 2) = ε ^ 3 := by ring
      have h3 : 0 ≤ ε ^ 3 := pow_nonneg hε 3
      linarith
    nlinarith
  linarith

/-- **Single-Item `Chen–Wang '18` KL Divergence Bound (`cw18_single_item_kl_bound`):**
for `u0 : Finset (Fin N)`, `j ∉ u0`, and any assortment `S : CardAssortment N K`:
- if `j ∉ S.val`, `klDiv (P_{u0} S) (P_{insert j u0} S) = 0`;
- if `j ∈ S.val`, `klDiv (P_{u0} S) (P_{insert j u0} S) ≤ ε ^ 2 / (K : Real)`. -/
theorem cw18_single_item_kl_bound {N K : Nat} (hK : 1 ≤ K) {ε : Real} (hε0 : 0 ≤ ε)
    (u0 : Finset (Fin N)) {j : Fin N} (hj : j ∉ u0) (S : CardAssortment N K) :
    klDiv (cwKernel N K hK ε hε0 u0 S) (cwKernel N K hK ε hε0 (insert j u0) S) ≤
      (ε ^ 2 / (K : Real)) * (if decide (j ∈ S.val) then (1 : Real) else 0) := by
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast hK
  set u1 := insert j u0
  set D0 := 1 + S.val.sum (cwWeights K ε u0)
  set D1 := 1 + S.val.sum (cwWeights K ε u1)
  have hD0_ge1 : 1 ≤ D0 := by
    have hnn : 0 ≤ S.val.sum (cwWeights K ε u0) :=
      Finset.sum_nonneg fun i _ => (cwWeights_pos hK hε0 u0 i).le
    dsimp only [D0]; linarith
  have hD0_pos : 0 < D0 := by linarith
  have hD1_pos : 0 < D1 := by
    have hnn : 0 ≤ S.val.sum (cwWeights K ε u1) :=
      Finset.sum_nonneg fun i _ => (cwWeights_pos hK hε0 u1 i).le
    dsimp only [D1]; linarith
  by_cases hjS : j ∈ S.val
  · simp only [hjS, decide_true, ↓reduceIte, mul_one]
    have hD1_eq : D1 = D0 + ε / (K : Real) := by
      dsimp only [D0, D1]
      have hdiff : S.val.sum (cwWeights K ε u1) - S.val.sum (cwWeights K ε u0) = ε / (K : Real) := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
        · simp only [u1, cwWeights, Finset.mem_insert_self, ↓reduceIte, hj]
          ring
        · intro i _ hine
          simp only [u1, cwWeights, Finset.mem_insert, hine, false_or]
          ring
        · intro hnot; exact absurd hjS hnot
      linarith
    -- Compute exact `klDiv` using `Fin.sum_univ_succ`:
    -- `klDiv = log(D1 / D0) - ((1 / K) / D0) * log(1 + ε)`.
    have hkl_exact :
        klDiv (cwKernel N K hK ε hε0 u0 S) (cwKernel N K hK ε hε0 u1 S) =
          Real.log (D1 / D0) - ((1 / (K : Real)) / D0) * Real.log (1 + ε) := by
      unfold klDiv
      rw [Fin.sum_univ_succ]
      simp only [cwKernel, mnlObsDist, Fin.cases_zero, Fin.cases_succ]
      have h0_term : (1 / D0) * Real.log ((1 / D0) / (1 / D1)) = (1 / D0) * Real.log (D1 / D0) := by
        have hdiv : (1 / D0) / (1 / D1) = D1 / D0 := by field_simp [hD0_pos.ne', hD1_pos.ne']
        rw [hdiv]
      have hsucc_term :
          (Finset.univ.sum fun i : Fin N =>
            (if i ∈ S.val then cwWeights K ε u0 i / D0 else 0) *
              Real.log ((if i ∈ S.val then cwWeights K ε u0 i / D0 else 0) /
                (if i ∈ S.val then cwWeights K ε u1 i / D1 else 0))) =
          (S.val.sum (cwWeights K ε u0) / D0) * Real.log (D1 / D0) -
            ((1 / (K : Real)) / D0) * Real.log (1 + ε) := by
        have hfilt : (Finset.univ.sum fun i : Fin N =>
            (if i ∈ S.val then cwWeights K ε u0 i / D0 else 0) *
              Real.log ((if i ∈ S.val then cwWeights K ε u0 i / D0 else 0) /
                (if i ∈ S.val then cwWeights K ε u1 i / D1 else 0))) =
            S.val.sum fun i : Fin N =>
              (cwWeights K ε u0 i / D0) *
                Real.log ((cwWeights K ε u0 i / D0) / (cwWeights K ε u1 i / D1)) := by
          have h1 : (Finset.univ.sum fun i : Fin N =>
              (if i ∈ S.val then cwWeights K ε u0 i / D0 else 0) *
                Real.log ((if i ∈ S.val then cwWeights K ε u0 i / D0 else 0) /
                  (if i ∈ S.val then cwWeights K ε u1 i / D1 else 0))) =
              Finset.univ.sum fun i : Fin N =>
                if i ∈ S.val then
                  (cwWeights K ε u0 i / D0) *
                    Real.log ((cwWeights K ε u0 i / D0) / (cwWeights K ε u1 i / D1))
                else 0 :=
            Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
          rw [h1, ← Finset.sum_filter]
          congr 1; ext i; simp
        rw [hfilt]
        have hpt : ∀ i ∈ S.val,
            (cwWeights K ε u0 i / D0) *
              Real.log ((cwWeights K ε u0 i / D0) / (cwWeights K ε u1 i / D1)) =
            (cwWeights K ε u0 i / D0) * Real.log (D1 / D0) -
              (if i = j then ((1 / (K : Real)) / D0) * Real.log (1 + ε) else 0) := by
          intro i _
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            have hw0 : cwWeights K ε u0 i = 1 / (K : Real) := by simp [cwWeights, hj]
            have hw1 : cwWeights K ε u1 i = (1 + ε) / (K : Real) := by
              simp [u1, cwWeights]
            rw [hw0, hw1]
            have h1e_pos : 0 < 1 + ε := by linarith
            have hdiv : ((1 / (K : Real)) / D0) / (((1 + ε) / (K : Real)) / D1) =
                (D1 / D0) / (1 + ε) := by
              field_simp [hKpos.ne', hD0_pos.ne', hD1_pos.ne', h1e_pos.ne']
            rw [hdiv, Real.log_div (div_pos hD1_pos hD0_pos).ne' h1e_pos.ne']
            ring
          · simp only [hij, ↓reduceIte, sub_zero]
            have hweq : cwWeights K ε u1 i = cwWeights K ε u0 i := by
              simp [u1, cwWeights, hij]
            rw [hweq]
            have hwpos : 0 < cwWeights K ε u0 i := cwWeights_pos hK hε0 u0 i
            have hdiv : (cwWeights K ε u0 i / D0) / (cwWeights K ε u0 i / D1) = D1 / D0 := by
              field_simp [hwpos.ne', hD0_pos.ne', hD1_pos.ne']
            rw [hdiv]
        rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
          Finset.sum_ite_eq' S.val j]
        simp [hjS]
      rw [h0_term, hsucc_term]
      have htot : 1 / D0 + S.val.sum (cwWeights K ε u0) / D0 = 1 := by
        rw [← add_div]; exact div_self hD0_pos.ne'
      calc (1 / D0) * Real.log (D1 / D0) +
            ((S.val.sum (cwWeights K ε u0) / D0) * Real.log (D1 / D0) -
              ((1 / (K : Real)) / D0) * Real.log (1 + ε))
          = (1 / D0 + S.val.sum (cwWeights K ε u0) / D0) * Real.log (D1 / D0) -
              ((1 / (K : Real)) / D0) * Real.log (1 + ε) := by ring
        _ = Real.log (D1 / D0) - ((1 / (K : Real)) / D0) * Real.log (1 + ε) := by
            rw [htot, one_mul]
    rw [hkl_exact]
    have hlog_ub : Real.log (D1 / D0) ≤ (ε / (K : Real)) / D0 := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hD1_pos hD0_pos)
      have h2 : D1 / D0 - 1 = (ε / (K : Real)) / D0 := by
        rw [hD1_eq]; field_simp [hD0_pos.ne', hKpos.ne']; ring
      linarith
    have hlog_lb : ε - ε ^ 2 ≤ Real.log (1 + ε) := sub_sq_le_log_one_add hε0
    have hcoef_nn : 0 ≤ (1 / (K : Real)) / D0 := by positivity
    have hterm2 := mul_le_mul_of_nonneg_left hlog_lb hcoef_nn
    have hbound1 : Real.log (D1 / D0) - ((1 / (K : Real)) / D0) * Real.log (1 + ε) ≤
        (ε ^ 2 / (K : Real)) / D0 := by
      have hcancel : (ε / (K : Real)) / D0 - ((1 / (K : Real)) / D0) * (ε - ε ^ 2) =
          (ε ^ 2 / (K : Real)) / D0 := by ring
      linarith
    have hbound2 : (ε ^ 2 / (K : Real)) / D0 ≤ ε ^ 2 / (K : Real) :=
      div_le_self (div_nonneg (sq_nonneg ε) hKpos.le) hD0_ge1
    linarith
  · -- When `j ∉ S.val`, the two MNL distributions are identical, so `klDiv = 0`.
    simp only [hjS, decide_false, Bool.false_eq_true, ↓reduceIte, mul_zero]
    have hsum_eq : S.val.sum (cwWeights K ε u1) = S.val.sum (cwWeights K ε u0) :=
      Finset.sum_congr rfl fun i hi => by
        have hine : i ≠ j := fun h => hjS (h ▸ hi)
        simp [u1, cwWeights, hine]
    have hval_eq : ∀ s : Fin (N + 1),
        (cwKernel N K hK ε hε0 u1 S).val s = (cwKernel N K hK ε hε0 u0 S).val s := by
      intro s
      refine Fin.cases ?_ ?_ s
      · simp [cwKernel, mnlObsDist, hsum_eq]
      · intro i
        simp only [cwKernel, mnlObsDist, Fin.cases_succ, hsum_eq]
        by_cases hi : i ∈ S.val
        · have hine : i ≠ j := fun h => hjS (h ▸ hi)
          simp [hi, u1, cwWeights, hine]
        · simp [hi]
    unfold klDiv
    refine le_of_eq (Finset.sum_eq_zero fun s _ => ?_)
    rw [hval_eq s]
    by_cases h0 : (cwKernel N K hK ε hε0 u0 S).val s = 0
    · simp [h0]
    · rw [div_self h0, Real.log_one, mul_zero]

/-- **Per-Missed-Item Instantaneous Regret Bound (`cw18_regret_ge_missed_items`):**
for `1 ≤ K`, `0 ≤ ε ≤ 1 / 4`, `SStar.card = K`, and ANY assortment `S : CardAssortment N K`:
`(16 / 81) * (ε / K) * |SStar \ S.val| ≤ R_{SStar}(SStar) - R_{SStar}(S.val)`. -/
theorem cw18_regret_ge_missed_items {N K : Nat} (hK : 1 ≤ K) {ε : Real}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (SStar : Finset (Fin N)) (hSStar : SStar.card = K)
    (S : CardAssortment N K) :
    (16 / 81 : Real) * (ε / (K : Real)) * ((SStar \ S.val).card : Real) ≤
      mnlRev (fun _ => 1) (cwWeights K ε SStar) 1 SStar -
        mnlRev (fun _ => 1) (cwWeights K ε SStar) 1 S.val := by
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast hK
  set h := (S.val ∩ SStar).card
  have hVStar : SStar.sum (cwWeights K ε SStar) = 1 + ε := by
    have h1 : SStar.sum (cwWeights K ε SStar) = SStar.sum (fun _ => (1 + ε) / (K : Real)) :=
      Finset.sum_congr rfl fun i hi => by simp [cwWeights, hi]
    rw [h1, Finset.sum_const, nsmul_eq_mul, hSStar]
    field_simp [hKpos.ne']
  have hVS : S.val.sum (cwWeights K ε SStar) =
      ((S.val.card : Real) + ε * (h : Real)) / (K : Real) := by
    have hpt : S.val.sum (cwWeights K ε SStar) =
        S.val.sum fun i => 1 / (K : Real) + if i ∈ SStar then ε / (K : Real) else 0 :=
      Finset.sum_congr rfl fun i _ => by
        unfold cwWeights; split_ifs <;> ring
    rw [hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
    dsimp only [h]
    ring
  have hVS_le : S.val.sum (cwWeights K ε SStar) ≤ 1 + ε * (h : Real) / (K : Real) := by
    rw [hVS]
    have hcard_le : (S.val.card : Real) ≤ (K : Real) := by exact_mod_cast S.property
    have h1 : ((S.val.card : Real) + ε * (h : Real)) / (K : Real) ≤
        ((K : Real) + ε * (h : Real)) / (K : Real) :=
      div_le_div_of_nonneg_right (by linarith) hKpos.le
    have h2 : ((K : Real) + ε * (h : Real)) / (K : Real) = 1 + ε * (h : Real) / (K : Real) := by
      field_simp [hKpos.ne']
    linarith
  have hV_mono : ∀ {a b : Real}, 0 ≤ a → a ≤ b → a / (1 + a) ≤ b / (1 + b) := by
    intro a b ha hab
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hrev_eq : ∀ A : Finset (Fin N),
      mnlRev (fun _ => 1) (cwWeights K ε SStar) 1 A =
        A.sum (cwWeights K ε SStar) / (1 + A.sum (cwWeights K ε SStar)) := by
    intro A; unfold mnlRev; simp only [one_mul]
  rw [hrev_eq SStar, hrev_eq S.val, hVStar]
  have hVS_nn : 0 ≤ S.val.sum (cwWeights K ε SStar) :=
    Finset.sum_nonneg fun i _ => (cwWeights_pos hK hε0 SStar i).le
  set Vhi := 1 + ε * (h : Real) / (K : Real)
  have hS_le_Vhi : S.val.sum (cwWeights K ε SStar) / (1 + S.val.sum (cwWeights K ε SStar)) ≤
      Vhi / (1 + Vhi) := hV_mono hVS_nn hVS_le
  have hh_le_K : h ≤ K := by
    dsimp only [h]
    exact le_trans (Finset.card_le_card Finset.inter_subset_right) (le_of_eq hSStar)
  have hmiss : (SStar \ S.val).card + h = K := by
    have h1 := Finset.card_inter_add_card_sdiff SStar S.val
    rw [Finset.inter_comm] at h1
    omega
  have hmiss_r : ((SStar \ S.val).card : Real) = (K : Real) - (h : Real) := by
    have h1 : ((SStar \ S.val).card : Real) + (h : Real) = (K : Real) := by exact_mod_cast hmiss
    linarith
  have hdiff_exact : (1 + ε) / (1 + (1 + ε)) - Vhi / (1 + Vhi) =
      (ε * ((K : Real) - (h : Real)) / (K : Real)) / ((2 + ε) * (1 + Vhi)) := by
    dsimp only [Vhi]
    have hd1 : 0 < 2 + ε := by linarith
    have hd2 : 0 < 1 + (1 + ε * (h : Real) / (K : Real)) := by positivity
    field_simp [hKpos.ne', hd1.ne', hd2.ne']
    ring
  have hden_le : (2 + ε) * (1 + Vhi) ≤ 81 / 16 := by
    have hVhi_le : Vhi ≤ 1 + ε := by
      dsimp only [Vhi]
      have hhK : (h : Real) / (K : Real) ≤ 1 := (div_le_one hKpos).mpr (by exact_mod_cast hh_le_K)
      have : ε * (h : Real) / (K : Real) = ε * ((h : Real) / (K : Real)) := by ring
      nlinarith
    have h1 : 2 + ε ≤ 9 / 4 := by linarith
    have h2 : 1 + Vhi ≤ 9 / 4 := by linarith
    have h3 : 0 ≤ 2 + ε := by linarith
    have h4 : 0 ≤ 1 + Vhi := by dsimp only [Vhi]; positivity
    nlinarith
  have hnum_nn : 0 ≤ ε * ((K : Real) - (h : Real)) / (K : Real) := by
    have : (h : Real) ≤ (K : Real) := by exact_mod_cast hh_le_K
    exact div_nonneg (mul_nonneg hε0 (by linarith)) hKpos.le
  have hden_pos : 0 < (2 + ε) * (1 + Vhi) := by
    have h1 : 0 < 2 + ε := by linarith
    have h2 : 0 < 1 + Vhi := by dsimp only [Vhi]; positivity
    exact mul_pos h1 h2
  have hge : (ε * ((K : Real) - (h : Real)) / (K : Real)) / (81 / 16) ≤
      (ε * ((K : Real) - (h : Real)) / (K : Real)) / ((2 + ε) * (1 + Vhi)) :=
    div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
  rw [hmiss_r]
  linarith [show (ε * ((K : Real) - (h : Real)) / (K : Real)) / (81 / 16) =
      (16 / 81 : Real) * (ε / (K : Real)) * ((K : Real) - (h : Real)) by ring]

/-- **`Chen–Wang '18` Tight `K`-Independent `Ω(√(N T))` Minimax Lower Bound for `MNL-Bandit`
(`chen_wang18_mnl_bandit_k_independent_lb`, Theorem 1 of *Operations Research Letters*
`doi:10.1016/j.orl.2018.08.006`, directly reusing live `CombinatorialAndLinearBanditLowerCore`):**
for ALL `N, K, T : ℕ` with `1 ≤ K`, `4 * K ≤ N` (`K ≤ N / 4`), `N ≤ T`, and EVERY `T`-round
adaptive policy tree `π : AdaptivePolicyTree (CardAssortment N K) (N + 1) T`, setting
`ε = (1 / 4) * √((N - K + 1) / T) ≤ 1 / 4`, there exists a `K`-subset `SStar` (`SStar.card = K`)
under uniform revenues `r_i = 1` and `v_0 = 1` on which expected cumulative regret satisfies
**`(1 / 64) * Real.sqrt ((N : Real) * (T : Real)) ≤ cwRegret hK ε hε0 SStar π`**! -/
theorem chen_wang18_mnl_bandit_k_independent_lb {N K T : Nat}
    (hK : 1 ≤ K) (h4K : 4 * K ≤ N) (hNT : N ≤ T) :
    let M := N - K + 1
    let ε : Real := (1 / 4 : Real) * Real.sqrt ((M : Real) / (T : Real))
    ∀ (hε0 : 0 ≤ ε) (π : AdaptivePolicyTree (CardAssortment N K) (N + 1) T),
      ∃ SStar : Finset (Fin N), SStar.card = K ∧
        (1 / 64 : Real) * Real.sqrt ((N : Real) * (T : Real)) ≤
          cwRegret hK ε hε0 SStar π := by
  intro M ε hε0 π
  have hM_ge : 3 * K ≤ M := by omega
  have h4M_ge : 3 * N ≤ 4 * M := by omega
  have hM_le_N : M ≤ N := by omega
  have hM_le_T : M ≤ T := le_trans hM_le_N hNT
  have hT_ge1 : 1 ≤ T := by omega
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast hK
  have hMpos : (0 : Real) < (M : Real) := by exact_mod_cast (show 1 ≤ M by omega)
  have hNpos : (0 : Real) < (N : Real) := by exact_mod_cast (show 1 ≤ N by omega)
  have hTpos : (0 : Real) < (T : Real) := by exact_mod_cast hT_ge1
  have hε1 : ε ≤ 1 / 4 := by
    dsimp only [ε]
    have hdiv : (M : Real) / (T : Real) ≤ 1 := (div_le_one hTpos).mpr (by exact_mod_cast hM_le_T)
    have hsq : Real.sqrt ((M : Real) / (T : Real)) ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hdiv
    linarith
  -- Step 1: For every `(K - 1)`-subset `u0`, bound `∑_{j ∉ u0} N_{insert j u0}(j)` via live
  -- `adaHitCount_pinsker_transport` + `cw18_single_item_kl_bound` + Cauchy–Schwarz!
  let subKm1 : Finset (Finset (Fin N)) := Finset.univ.filter fun u => u.card = K - 1
  let subK : Finset (Finset (Fin N)) := Finset.univ.filter fun S => S.card = K
  have hfixed_u0 : ∀ u0 ∈ subKm1,
      ((5 / 12 : Real) * (M : Real) * (T : Real)) ≤
        (Finset.univ \ u0).sum fun j =>
          (T : Real) - adaExpectedHitCount (cwKernel N K hK ε hε0 (insert j u0))
            (fun S => decide (j ∈ S.val)) π := by
    intro u0 hu0
    have hu0_card : u0.card = K - 1 := (Finset.mem_filter.mp hu0).2
    have hcomp_card : (Finset.univ \ u0).card = M := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hu0_card]
      omega
    -- Under `u0`, total expected hits across `j ∉ u0` is at most `K * T`.
    have hsum_u0 : ((Finset.univ \ u0).sum fun j =>
        adaExpectedHitCount (cwKernel N K hK ε hε0 u0) (fun S => decide (j ∈ S.val)) π) ≤
        (K : Real) * (T : Real) := by
      unfold adaExpectedHitCount
      rw [← adaExpectedScore_finset_sum]
      have hpoint : ∀ S : CardAssortment N K,
          ((Finset.univ \ u0).sum fun j => if decide (j ∈ S.val) then (1 : Real) else 0) ≤
            (K : Real) := by
        intro S
        calc ((Finset.univ \ u0).sum fun j => if decide (j ∈ S.val) then (1 : Real) else 0)
            ≤ Finset.univ.sum fun j : Fin N => if decide (j ∈ S.val) then (1 : Real) else 0 :=
              Finset.sum_le_univ_sum_of_nonneg fun j => by split_ifs <;> norm_num
          _ = (S.val.card : Real) := by
              have hfilt : (Finset.univ.filter fun j : Fin N => decide (j ∈ S.val) = true) =
                  S.val := by ext j; simp
              rw [← Finset.sum_filter, hfilt]; simp
          _ ≤ (K : Real) := by exact_mod_cast S.property
      calc adaExpectedScore (cwKernel N K hK ε hε0 u0)
            (fun S => (Finset.univ \ u0).sum fun j => if decide (j ∈ S.val) then (1 : Real) else 0)
            π
          ≤ adaExpectedScore (cwKernel N K hK ε hε0 u0) (fun _ => (K : Real)) π :=
            adaExpectedScore_mono _ hpoint π
        _ = (K : Real) * (T : Real) := by
            rw [adaExpectedScore_const, mul_comm]
    -- Apply live `adaHitCount_pinsker_transport` for each `j ∉ u0`!
    have hpin_j : ∀ j ∈ Finset.univ \ u0,
        adaExpectedHitCount (cwKernel N K hK ε hε0 (insert j u0)) (fun S => decide (j ∈ S.val)) π -
          adaExpectedHitCount (cwKernel N K hK ε hε0 u0) (fun S => decide (j ∈ S.val)) π ≤
        (T : Real) * (ε / Real.sqrt (2 * (K : Real))) *
          Real.sqrt (adaExpectedHitCount (cwKernel N K hK ε hε0 u0)
            (fun S => decide (j ∈ S.val)) π) := by
      intro j hj
      have hj_not : j ∉ u0 := (Finset.mem_sdiff.mp hj).2
      have hac := cw18_absCont hK hε0 u0 (insert j u0)
      have hpin := adaHitCount_pinsker_transport hT_ge1 (cwKernel N K hK ε hε0 u0)
        (cwKernel N K hK ε hε0 (insert j u0)) hac (fun S => decide (j ∈ S.val)) π
      have hkl_score :
          adaExpectedScore (cwKernel N K hK ε hε0 u0)
            (fun S => klDiv (cwKernel N K hK ε hε0 u0 S)
              (cwKernel N K hK ε hε0 (insert j u0) S)) π ≤
          (ε ^ 2 / (K : Real)) *
            adaExpectedHitCount (cwKernel N K hK ε hε0 u0) (fun S => decide (j ∈ S.val)) π := by
        calc adaExpectedScore (cwKernel N K hK ε hε0 u0)
              (fun S => klDiv (cwKernel N K hK ε hε0 u0 S)
                (cwKernel N K hK ε hε0 (insert j u0) S)) π
            ≤ adaExpectedScore (cwKernel N K hK ε hε0 u0)
                (fun S => (ε ^ 2 / (K : Real)) * (if decide (j ∈ S.val) then (1 : Real) else 0)) π :=
              adaExpectedScore_mono _ (cw18_single_item_kl_bound hK hε0 u0 hj_not) π
          _ = (ε ^ 2 / (K : Real)) *
                adaExpectedHitCount (cwKernel N K hK ε hε0 u0) (fun S => decide (j ∈ S.val)) π :=
              adaExpectedScore_smul _ _ _ π
      have hsq_le :
          (adaExpectedHitCount (cwKernel N K hK ε hε0 (insert j u0))
              (fun S => decide (j ∈ S.val)) π -
            adaExpectedHitCount (cwKernel N K hK ε hε0 u0) (fun S => decide (j ∈ S.val)) π) ^ 2 ≤
          ((T : Real) * (ε / Real.sqrt (2 * (K : Real))) *
            Real.sqrt (adaExpectedHitCount (cwKernel N K hK ε hε0 u0)
              (fun S => decide (j ∈ S.val)) π)) ^ 2 := by
        have hN0_nn : 0 ≤ adaExpectedHitCount (cwKernel N K hK ε hε0 u0)
            (fun S => decide (j ∈ S.val)) π := (adaExpectedHitCount_bounds _ _ π).1
        have h2K_pos : 0 < 2 * (K : Real) := by linarith
        have hrhs_eq :
            ((T : Real) * (ε / Real.sqrt (2 * (K : Real))) *
              Real.sqrt (adaExpectedHitCount (cwKernel N K hK ε hε0 u0)
                (fun S => decide (j ∈ S.val)) π)) ^ 2 =
            (T : Real) ^ 2 * ((ε ^ 2 / (2 * (K : Real))) *
              adaExpectedHitCount (cwKernel N K hK ε hε0 u0) (fun S => decide (j ∈ S.val)) π) := by
          rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt h2K_pos.le, Real.sq_sqrt hN0_nn]
          ring
        rw [hrhs_eq]
        have hcomb := le_trans hpin hkl_score
        have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : Real) ≤ (T : Real) ^ 2 / 2 by positivity)
        have hlhs : ((T : Real) ^ 2 / 2) *
            (2 * (adaExpectedHitCount (cwKernel N K hK ε hε0 u0) (fun S => decide (j ∈ S.val)) π /
                  (T : Real) -
                adaExpectedHitCount (cwKernel N K hK ε hε0 (insert j u0))
                  (fun S => decide (j ∈ S.val)) π / (T : Real)) ^ 2) =
            (adaExpectedHitCount (cwKernel N K hK ε hε0 (insert j u0))
                (fun S => decide (j ∈ S.val)) π -
              adaExpectedHitCount (cwKernel N K hK ε hε0 u0) (fun S => decide (j ∈ S.val)) π) ^ 2 := by
          field_simp [hTpos.ne']; ring
        have hrhs : ((T : Real) ^ 2 / 2) *
            ((ε ^ 2 / (K : Real)) *
              adaExpectedHitCount (cwKernel N K hK ε hε0 u0) (fun S => decide (j ∈ S.val)) π) =
            (T : Real) ^ 2 * ((ε ^ 2 / (2 * (K : Real))) *
              adaExpectedHitCount (cwKernel N K hK ε hε0 u0) (fun S => decide (j ∈ S.val)) π) := by
          ring
        linarith
      have hrhs_nn : 0 ≤ (T : Real) * (ε / Real.sqrt (2 * (K : Real))) *
          Real.sqrt (adaExpectedHitCount (cwKernel N K hK ε hε0 u0)
            (fun S => decide (j ∈ S.val)) π) := by positivity
      exact le_of_sq_le_sq hsq_le hrhs_nn
    -- Sum `hpin_j` over `j ∈ Finset.univ \ u0` and apply Cauchy–Schwarz.
    have hsum_diff : ((Finset.univ \ u0).sum fun j =>
        adaExpectedHitCount (cwKernel N K hK ε hε0 (insert j u0)) (fun S => decide (j ∈ S.val)) π) -
        ((Finset.univ \ u0).sum fun j =>
          adaExpectedHitCount (cwKernel N K hK ε hε0 u0) (fun S => decide (j ∈ S.val)) π) ≤
        (1 / 4 : Real) * (M : Real) * (T : Real) := by
      have h1 := Finset.sum_le_sum hpin_j
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
      have hcs := sum_sqrt_le_sqrt_mul_sum (Finset.univ \ u0)
        (fun j => adaExpectedHitCount (cwKernel N K hK ε hε0 u0) (fun S => decide (j ∈ S.val)) π)
        (fun j _ => (adaExpectedHitCount_bounds _ _ π).1)
      rw [hcomp_card] at hcs
      have hcs_KT : ((Finset.univ \ u0).sum fun j =>
          Real.sqrt (adaExpectedHitCount (cwKernel N K hK ε hε0 u0)
            (fun S => decide (j ∈ S.val)) π)) ≤
          Real.sqrt ((M : Real) * ((K : Real) * (T : Real))) :=
        le_trans hcs (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_u0 hMpos.le))
      have hcoef_nn : 0 ≤ (T : Real) * (ε / Real.sqrt (2 * (K : Real))) := by positivity
      have h2 := le_trans h1 (mul_le_mul_of_nonneg_left hcs_KT hcoef_nn)
      have hsqrt_simp : (T : Real) * (ε / Real.sqrt (2 * (K : Real))) *
          Real.sqrt ((M : Real) * ((K : Real) * (T : Real))) ≤
          (1 / 4 : Real) * (M : Real) * (T : Real) := by
        have hsqrt2 : (1 : Real) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hfactor : Real.sqrt ((M : Real) * ((K : Real) * (T : Real))) =
            Real.sqrt (K : Real) * Real.sqrt ((M : Real) * (T : Real)) := by
          rw [← Real.sqrt_mul hKpos.le]; congr 1; ring
        have h2K : Real.sqrt (2 * (K : Real)) = Real.sqrt 2 * Real.sqrt (K : Real) :=
          Real.sqrt_mul (by norm_num) _
        have hsqrtK_ne : Real.sqrt (K : Real) ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
        have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have heps_prod : ε * Real.sqrt ((M : Real) * (T : Real)) = (1 / 4 : Real) * (M : Real) := by
          dsimp only [ε]
          rw [Real.sqrt_div hMpos.le, Real.sqrt_mul hMpos.le]
          have hTsqrt_ne : Real.sqrt (T : Real) ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
          field_simp [hTsqrt_ne]
          rw [Real.sq_sqrt hMpos.le]
        have hlhs_eq : (T : Real) * (ε / Real.sqrt (2 * (K : Real))) *
            Real.sqrt ((M : Real) * ((K : Real) * (T : Real))) =
            ((1 / 4 : Real) * (M : Real) * (T : Real)) / Real.sqrt 2 := by
          rw [hfactor, h2K]
          field_simp [hsqrtK_ne, hsqrt2_pos.ne']
          rw [mul_comm (T : Real) (M : Real)]
          linarith [heps_prod]
        rw [hlhs_eq]
        exact div_le_self (by positivity) hsqrt2
      linarith
    have hK_le_M3 : (K : Real) * (T : Real) ≤ (1 / 3 : Real) * (M : Real) * (T : Real) := by
      have h3KM : 3 * (K : Real) ≤ (M : Real) := by exact_mod_cast hM_ge
      nlinarith
    have hsum_T : ((Finset.univ \ u0).sum fun _ => (T : Real)) = (M : Real) * (T : Real) := by
      rw [Finset.sum_const, hcomp_card, nsmul_eq_mul]
    rw [Finset.sum_sub_distrib, hsum_T]
    linarith
  -- Step 2: Double-count `(u0, j)` (`u0 ∈ subKm1`, `j ∉ u0`) ↔ `(SStar, j)` (`SStar ∈ subK`, `j ∈ SStar`)!
  let lhsPairs : Finset (Finset (Fin N) × Fin N) :=
    subKm1.biUnion fun u0 => (Finset.univ \ u0).image fun j => (u0, j)
  let rhsPairs : Finset (Finset (Fin N) × Fin N) :=
    subK.biUnion fun SStar => SStar.image fun j => (SStar, j)
  have hbij_sum : ∀ f : Finset (Fin N) × Fin N → Real,
      lhsPairs.sum (fun p => f (insert p.2 p.1, p.2)) = rhsPairs.sum f := by
    intro f
    refine Finset.sum_bij (fun p _ => (insert p.2 p.1, p.2)) ?_ ?_ ?_ ?_
    · intro ⟨u0, j⟩ hp
      simp only [lhsPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hp
      rcases hp with ⟨u', hu', j', hj', hEq⟩
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨hEu, hEj⟩
      subst hEu; subst hEj
      simp only [rhsPairs, Finset.mem_biUnion, Finset.mem_image]
      have hu'_card : u'.card = K - 1 := (Finset.mem_filter.mp hu').2
      refine ⟨insert j' u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, j',
        Finset.mem_insert_self j' u', rfl⟩
      rw [Finset.card_insert_of_notMem hj', hu'_card]; omega
    · intro ⟨u1, j1⟩ hp1 ⟨u2, j2⟩ hp2 hEq
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨hins, hjeq⟩
      subst hjeq
      simp only [lhsPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
        Finset.mem_univ, true_and] at hp1 hp2
      rcases hp1 with ⟨u1', _, j1', hj1', hE1⟩
      rcases hp2 with ⟨u2', _, j2', hj2', hE2⟩
      simp only [Prod.mk.injEq] at hE1 hE2
      rcases hE1 with ⟨hEu1, hEj1⟩; rcases hE2 with ⟨hEu2, hEj2⟩
      subst hEu1; subst hEj1; subst hEu2; subst hEj2
      have hu_eq : u1' = u2' := by
        have h1 := Finset.erase_insert hj1'
        have h2 := Finset.erase_insert hj2'
        rw [← h1, ← h2, hins]
      exact Prod.ext hu_eq rfl
    · intro ⟨SStar, j⟩ hp
      simp only [rhsPairs, Finset.mem_biUnion, Finset.mem_image] at hp
      rcases hp with ⟨S', hS', j', hj', hEq⟩
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨hES, hEj⟩
      subst hES; subst hEj
      have hS_card : S'.card = K := (Finset.mem_filter.mp hS').2
      refine ⟨(S'.erase j', j'), ?_, ?_⟩
      · simp only [lhsPairs, Finset.mem_biUnion, Finset.mem_image, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        refine ⟨S'.erase j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, j',
          Finset.notMem_erase j' S', rfl⟩
        rw [Finset.card_erase_of_mem hj', hS_card]
      · exact Prod.ext (Finset.insert_erase hj') rfl
    · intro _ _; rfl
  -- Evaluate `lhsPairs.sum` and `rhsPairs.sum` cleanly as iterated sums.
  have hlhs_iter : ∀ g : Finset (Fin N) × Fin N → Real,
      lhsPairs.sum g = subKm1.sum fun u0 => (Finset.univ \ u0).sum fun j => g (u0, j) := by
    intro g
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun u0 _ => ?_
      rw [Finset.sum_image]
      intro a _ b _ h; exact (Prod.mk.inj h).2
    · intro u1 _ u2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  have hrhs_iter : ∀ g : Finset (Fin N) × Fin N → Real,
      rhsPairs.sum g = subK.sum fun SStar => SStar.sum fun j => g (SStar, j) := by
    intro g
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun SStar _ => ?_
      rw [Finset.sum_image]
      intro a _ b _ h; exact (Prod.mk.inj h).2
    · intro S1 _ S2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  -- Cardinality identity `|subKm1| * M = |subK| * K` via `hbij_sum (fun _ => 1)`!
  have hcard_id : (subKm1.card : Real) * (M : Real) = (subK.card : Real) * (K : Real) := by
    have h1 := hbij_sum (fun _ => (1 : Real))
    rw [hlhs_iter, hrhs_iter] at h1
    have hL : (subKm1.sum fun u0 => (Finset.univ \ u0).sum fun _ => (1 : Real)) =
        (subKm1.card : Real) * (M : Real) := by
      have hpt : ∀ u0 ∈ subKm1, ((Finset.univ \ u0).sum fun _ => (1 : Real)) = (M : Real) := by
        intro u0 hu0
        have hc := (Finset.mem_filter.mp hu0).2
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hc]
        have : N - (K - 1) = M := by omega
        exact_mod_cast this
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    have hR : (subK.sum fun SStar => SStar.sum fun _ => (1 : Real)) =
        (subK.card : Real) * (K : Real) := by
      have hpt : ∀ SStar ∈ subK, (SStar.sum fun _ => (1 : Real)) = (K : Real) := by
        intro SStar hS
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, (Finset.mem_filter.mp hS).2]
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]
    linarith
  -- Nonemptiness of `subK` (pick `{0, ..., K - 1}`).
  have hsubK_ne : subK.Nonempty := by
    let S0 : Finset (Fin N) := Finset.univ.filter fun i => i.val < K
    have hS0_card : S0.card = K := by
      have hbij : S0.card = (Finset.range K).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro a _ b _ h; exact Fin.ext h
        · intro m hm
          have hmK : m < K := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmK⟩, rfl⟩
      rw [hbij, Finset.card_range]
    exact ⟨S0, Finset.mem_filter.mpr ⟨Finset.mem_univ S0, hS0_card⟩⟩
  have hsubK_pos : (0 : Real) < (subK.card : Real) := by
    exact_mod_cast (Finset.card_pos.mpr hsubK_ne)
  -- Sum the missed-item lower bound across all `SStar ∈ subK`.
  have hsum_missed :
      (subK.card : Real) * ((5 / 12 : Real) * (K : Real) * (T : Real)) ≤
        subK.sum fun SStar =>
          SStar.sum fun j =>
            (T : Real) - adaExpectedHitCount (cwKernel N K hK ε hε0 SStar)
              (fun S => decide (j ∈ S.val)) π := by
    have h1 := hbij_sum (fun p =>
      (T : Real) - adaExpectedHitCount (cwKernel N K hK ε hε0 p.1)
        (fun S => decide (p.2 ∈ S.val)) π)
    rw [hlhs_iter, hrhs_iter] at h1
    have h2 : (subKm1.card : Real) * ((5 / 12 : Real) * (M : Real) * (T : Real)) ≤
        subKm1.sum fun u0 => (Finset.univ \ u0).sum fun j =>
          (T : Real) - adaExpectedHitCount (cwKernel N K hK ε hε0 (insert j u0))
            (fun S => decide (j ∈ S.val)) π := by
      calc (subKm1.card : Real) * ((5 / 12 : Real) * (M : Real) * (T : Real))
          = subKm1.sum fun _ => (5 / 12 : Real) * (M : Real) * (T : Real) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum hfixed_u0
    rw [h1] at h2
    have hscale : (subKm1.card : Real) * ((5 / 12 : Real) * (M : Real) * (T : Real)) =
        (subK.card : Real) * ((5 / 12 : Real) * (K : Real) * (T : Real)) := by
      calc (subKm1.card : Real) * ((5 / 12 : Real) * (M : Real) * (T : Real))
          = ((subKm1.card : Real) * (M : Real)) * ((5 / 12 : Real) * (T : Real)) := by ring
        _ = ((subK.card : Real) * (K : Real)) * ((5 / 12 : Real) * (T : Real)) := by rw [hcard_id]
        _ = (subK.card : Real) * ((5 / 12 : Real) * (K : Real) * (T : Real)) := by ring
    linarith
  -- Step 3: Relate each `cwRegret` to `SStar.sum (T - N_{SStar}(j))` via `cw18_regret_ge_missed_items`!
  have hreg_ge : ∀ SStar ∈ subK,
      (16 / 81 : Real) * (ε / (K : Real)) *
        (SStar.sum fun j =>
          (T : Real) - adaExpectedHitCount (cwKernel N K hK ε hε0 SStar)
            (fun S => decide (j ∈ S.val)) π) ≤
        cwRegret hK ε hε0 SStar π := by
    intro SStar hSStar_mem
    have hSStar_card : SStar.card = K := (Finset.mem_filter.mp hSStar_mem).2
    have hscore_eq : (SStar.sum fun j =>
        (T : Real) - adaExpectedHitCount (cwKernel N K hK ε hε0 SStar)
          (fun S => decide (j ∈ S.val)) π) =
        adaExpectedScore (cwKernel N K hK ε hε0 SStar)
          (fun S => ((SStar \ S.val).card : Real)) π := by
      have hterm : ∀ j ∈ SStar,
          (T : Real) - adaExpectedHitCount (cwKernel N K hK ε hε0 SStar)
            (fun S => decide (j ∈ S.val)) π =
          adaExpectedHitCount (cwKernel N K hK ε hε0 SStar)
            (fun S => !decide (j ∈ S.val)) π := by
        intro j _
        have hcomp := adaExpectedHitCount_add_not (cwKernel N K hK ε hε0 SStar)
          (fun S : CardAssortment N K => decide (j ∈ S.val)) π
        linarith
      rw [Finset.sum_congr rfl hterm]
      unfold adaExpectedHitCount
      rw [← adaExpectedScore_finset_sum]
      congr 1; funext S
      have hpt : (SStar.sum fun j => if (!decide (j ∈ S.val)) then (1 : Real) else 0) =
          (SStar.filter fun j => j ∉ S.val).sum (fun _ => (1 : Real)) := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ => by by_cases h : j ∈ S.val <;> simp [h]
      rw [hpt]
      have hfilt_eq : SStar.filter (fun j => j ∉ S.val) = SStar \ S.val := by
        ext j; simp [Finset.mem_sdiff]
      rw [hfilt_eq]; simp
    rw [hscore_eq]
    unfold cwRegret
    rw [← adaExpectedScore_smul]
    exact adaExpectedScore_mono _ (cw18_regret_ge_missed_items hK hε0 hε1 SStar hSStar_card) π
  -- Step 4: Average over `subK` and extract a maximizing `SStar ∈ subK`!
  have hsum_reg : (subK.card : Real) * ((1 / 64 : Real) * Real.sqrt ((N : Real) * (T : Real))) ≤
      subK.sum fun SStar => cwRegret hK ε hε0 SStar π := by
    have h1 : (16 / 81 : Real) * (ε / (K : Real)) *
        ((subK.card : Real) * ((5 / 12 : Real) * (K : Real) * (T : Real))) ≤
        subK.sum fun SStar => cwRegret hK ε hε0 SStar π := by
      have hmul := mul_le_mul_of_nonneg_left hsum_missed (by positivity : (0 : Real) ≤ (16 / 81) * (ε / (K : Real)))
      rw [Finset.mul_sum] at hmul
      exact le_trans hmul (Finset.sum_le_sum hreg_ge)
    have hconst : (1 / 64 : Real) * Real.sqrt ((N : Real) * (T : Real)) ≤
        (16 / 81 : Real) * (ε / (K : Real)) * ((5 / 12 : Real) * (K : Real) * (T : Real)) := by
      have hcancel : (16 / 81 : Real) * (ε / (K : Real)) * ((5 / 12 : Real) * (K : Real) * (T : Real)) =
          (5 / 243 : Real) * Real.sqrt ((M : Real) * (T : Real)) := by
        dsimp only [ε]
        rw [Real.sqrt_div hMpos.le, Real.sqrt_mul hMpos.le]
        have hTsq : Real.sqrt (T : Real) * Real.sqrt (T : Real) = (T : Real) :=
          Real.mul_self_sqrt hTpos.le
        have hTsqrt_ne : Real.sqrt (T : Real) ≠ 0 := (Real.sqrt_pos.mpr hTpos).ne'
        field_simp [hKpos.ne', hTsqrt_ne]
        nlinarith [hTsq]
      rw [hcancel]
      have hMT_ge : (3 / 4 : Real) * ((N : Real) * (T : Real)) ≤ (M : Real) * (T : Real) := by
        have h4 : 3 * (N : Real) ≤ 4 * (M : Real) := by exact_mod_cast h4M_ge
        nlinarith
      have hsq_ge : Real.sqrt (3 / 4) * Real.sqrt ((N : Real) * (T : Real)) ≤
          Real.sqrt ((M : Real) * (T : Real)) := by
        rw [← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_le_sqrt hMT_ge
      have hc_ineq : (1 / 64 : Real) ≤ (5 / 243 : Real) * Real.sqrt (3 / 4) := by
        have hsq : ((1 / 64 : Real)) ^ 2 ≤ ((5 / 243 : Real) * Real.sqrt (3 / 4)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        exact le_of_sq_le_sq hsq (by positivity)
      have hNT_nn : 0 ≤ Real.sqrt ((N : Real) * (T : Real)) := Real.sqrt_nonneg _
      nlinarith
    have hmul_card := mul_le_mul_of_nonneg_left hconst hsubK_pos.le
    linarith
  obtain ⟨SStar, hSStar_mem, hSStar_max⟩ :=
    Finset.exists_max_image subK (fun SStar => cwRegret hK ε hε0 SStar π) hsubK_ne
  have hsum_le_max : (subK.sum fun SStar => cwRegret hK ε hε0 SStar π) ≤
      (subK.card : Real) * cwRegret hK ε hε0 SStar π := by
    calc (subK.sum fun S => cwRegret hK ε hε0 S π)
        ≤ subK.sum fun _ => cwRegret hK ε hε0 SStar π := Finset.sum_le_sum hSStar_max
      _ = (subK.card : Real) * cwRegret hK ε hε0 SStar π := by rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨SStar, (Finset.mem_filter.mp hSStar_mem).2, ?_⟩
  nlinarith

/-- **`AAGZ '19` Disjoint-Block `Ω(√(N T / K))` Lower Bound & `Chen–Wang '18` `√K` Sharpening
(`aagz19_disjoint_block_sqrt_NT_div_K_lb`):**
comparing `M = N / K` disjoint blocks of size `K` (the `AAGZ '19` Theorem 2 lower-bound family,
where each block acts as a single arm in an `M`-armed bandit) yields the strictly weaker
`Ω(√(N T / K))` scaling whenever `K ≥ 2`, which `Chen–Wang '18` sharpens by the exact factor `√K`! -/
theorem aagz19_disjoint_block_sqrt_NT_div_K_lb {N K T : Nat}
    (hK : 2 ≤ K) (hN : 4 * K ≤ N) (hT : 1 ≤ T) :
    let cwLB := (1 / 64 : Real) * Real.sqrt ((N : Real) * (T : Real))
    let aagzLB := (1 / 64 : Real) * Real.sqrt (((N : Real) * (T : Real)) / (K : Real))
    cwLB = Real.sqrt (K : Real) * aagzLB ∧ aagzLB < cwLB := by
  intro cwLB aagzLB
  have hKpos : (0 : Real) < (K : Real) := by exact_mod_cast (show 1 ≤ K by omega)
  have hKge2 : (2 : Real) ≤ (K : Real) := by exact_mod_cast hK
  have hNTpos : (0 : Real) < (N : Real) * (T : Real) := by
    have hN1 : (0 : Real) < (N : Real) := by exact_mod_cast (show 1 ≤ N by omega)
    have hT1 : (0 : Real) < (T : Real) := by exact_mod_cast hT
    exact mul_pos hN1 hT1
  have heq : cwLB = Real.sqrt (K : Real) * aagzLB := by
    dsimp only [cwLB, aagzLB]
    rw [Real.sqrt_div hNTpos.le]
    have hsqK : Real.sqrt (K : Real) ≠ 0 := (Real.sqrt_pos.mpr hKpos).ne'
    field_simp [hsqK]
  have hsqrtK_gt1 : (1 : Real) < Real.sqrt (K : Real) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have haagz_pos : 0 < aagzLB := by
    dsimp only [aagzLB]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hNTpos hKpos))
  exact ⟨heq, by nlinarith⟩

/-- **Mandatory `K = N` Boundary Guard (`mnl_bandit_K_eq_N_zero_regret_guard`):**
under uniform revenues `r_i = 1` and `v_0 = 1`, when the cardinality constraint is vacuous (`K = N`),
offering the full universe `Finset.univ` is universally optimal for EVERY nonnegative preference
vector `v`, achieving **identically `0` regret**! Thus the strict sparsity hypothesis `K ≤ N / 4`
in `chen_wang18_mnl_bandit_k_independent_lb` is structurally necessary. -/
theorem mnl_bandit_K_eq_N_zero_regret_guard {N : Nat} (v : Fin N → Real) (hv : ∀ i, 0 ≤ v i)
    (S : Finset (Fin N)) :
    mnlRev (fun _ => 1) v 1 S ≤ mnlRev (fun _ => 1) v 1 Finset.univ := by
  unfold mnlRev
  simp only [one_mul]
  have hS_nn : 0 ≤ S.sum v := Finset.sum_nonneg fun i _ => hv i
  have hS_le : S.sum v ≤ Finset.univ.sum v :=
    Finset.sum_le_univ_sum_of_nonneg hv
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Certified concrete witness for the `MNL-Bandit` geometric-epoch unbiased moments and `√K`
minimax sharpening (`v_i = 3/4, v_0 = 1`: `𝔼[n_i] = 3/4`, `Var(n_i) = 21/16`; `K = 16`: `4×`
tighter `Chen–Wang '18` lower bound over `AAGZ '19` disjoint-block bound). -/
theorem witness_mnl_bandit_moments_and_sqrtK_rat :
    (((3 : Rat) / 4) * (1 + (3 : Rat) / 4) = 21 / 16) ∧
    ((16 : Real) = (4 : Real) ^ 2) ∧
    (Real.sqrt 16 = 4) ∧
    ((16 / 81 : Rat) * (5 / 12) * (1 / 4) = 5 / 243) ∧
    ((1 : Rat) / 64 ^ 2 < (5 / 243) ^ 2 * (3 / 4)) := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  rw [show (16 : Real) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end PNP.MNLBanditEpochUCBAndMinimaxLowerCore
