/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PRW24ExactMaxCutTreeDimCore
import PNP.PRW24SubHalfMaxCutBoundsCore
import PNP.PRW24HypercubeNetDualCutCore
import PNP.LLSZ21LaminarUncrossingCutDimCore
import PNP.LLSZ21ApproxCutDimLinearQueryTheorem
import PNP.Dinur23HellingerAndMissingElementCore
import PNP.RandomizedQueryAndCommCore
import PNP.IK10MomentMethodChernoffCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# PRW '24 Module 3: `(1/2 + ε)` Phase Transition (`Sec 3`, `App B`) & `LLSZ21` Query Bridge

This module formalizes the `(1/2 + ε)` phase transition of Orestis Plevrakis, Seyoon Ragavan,
and S. Matthew Weinberg, *On the Cut-Query Complexity of Approximating Max-Cut*, *51st ICALP
(2024)*, LIPIcs Vol. 297, Art. 115, pp. 115:1–115:20
(`https://doi.org/10.4230/LIPIcs.ICALP.2024.115`; full version `arXiv:2211.04506v3`):

1. **Deterministic `Ω(n)` Lower Bound Above `1/2` (`Section 3`, `App F.1–F.2, F.7`):**
   - `cor39_nearMaxCut_not_covered`: `Corollary 3.9` (`NearMaxCut` `C` with `u_C ∉ V + B_{εn}`).
   - `lem34_lp1_refutes_c_approx`: `Lemma 3.4` (`LP1 ≥ ε^2 n^2 / 4` implies `1 + z` defeats
     any `c`-approximation when `c > 1 / (1 + ε^2)` for `n ≥ N₀`).
   - `thm31_det_above_half_query_lb`: `Theorem 3.1` / `ICALP Theorem 6`.
   - `cor32_det_above_half_explicit_coeff`: `Corollary 3.2` explicit constant
     `(√c - √(1 - c))^4 / (108 c (2c - 1))`.
2. **Randomized `Ω(n / log n)` Cut-Finding Lower Bound Above `1/2` (`Appendix B`):**
   - `bipartiteCutGraph`: bipartite instance `E(A)` for `A ⊆ Fin n`.
   - `lemB2_random_bipartite_cut_overlap`: `Lemma B.2` via uniform subset Hoeffding (`IK10`).
   - `corB3_good_sets_card_bound`: `Corollary B.3` (`≤ 2^n * 4 exp(-ε^2 n)`).
   - `thmB1_rand_above_half_cut_find_lb`: `Theorem B.1` via Yao minimax (`RandomizedQueryAndCommCore`)
     and information-theoretic Fano split (`Dinur23` `entropy2`, `condEntropy2`, `mutualInfo2`).
3. **`Type 0` Linear-Query Bridge (`LLSZ21`):**
   - `CutQueryTree.toClockedLinQueryTree` and `thm31_clockedLinQuery_bridge` embedding cut
     queries cleanly into `LLSZ21ApproxCutDimLinearQueryTheorem.ClockedLinQueryTree`.

## References

- Orestis Plevrakis, Seyoon Ragavan, and S. Matthew Weinberg (2024), *On the Cut-Query Complexity
  of Approximating Max-Cut*, *51st ICALP*, LIPIcs Vol. 297, Art. 115, pp. 115:1–115:20,
  `https://doi.org/10.4230/LIPIcs.ICALP.2024.115`; full version `arXiv:2211.04506v3`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PRW24MaxCutPhaseTransitionTheorem

open scoped BigOperators
open PNP.LLSZ21LaminarUncrossingCutDimCore
open PNP.LLSZ21ApproxCutDimLinearQueryTheorem
open PNP.RandomizedQueryAndCommCore
open PNP.IK10MomentMethodChernoffCore
open PNP.Dinur23HellingerAndMissingElementCore
open PNP.PRW24ExactMaxCutTreeDimCore
open PNP.PRW24SubHalfMaxCutBoundsCore
open PNP.PRW24HypercubeNetDualCutCore

/-! ## Section 1: Deterministic `Ω(n)` Lower Bound Above `1/2` (`Section 3`, `App F`) -/

section DeterministicAboveHalf

/-- **Corollary 3.9 (`cor39_nearMaxCut_not_covered`, `App F.7`):** for `ε ∈ (0, 1)` and
`α' < (1 - ε)^3 / (108 * (1 + ε))`, there exists `N₀ ≥ 2` such that for all `n ≥ N₀` and any
`q` cuts `Q : Fin q → Finset (Fin n)` with `(q : ℝ) + 1 ≤ α' * n`, there exists a `NearMaxCut C`
with `∀ v ∈ span(u_{Q_0}, ..., u_{Q_{q-1}}, 1), ε * n < l1Norm (pm1Vec C - v)`. -/
theorem cor39_nearMaxCut_not_covered {ε α' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα' : α' < (1 - ε) ^ 3 / (108 * (1 + ε))) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n q : ℕ), N₀ ≤ n → (q : ℝ) + 1 ≤ α' * (n : ℝ) →
      ∀ (Q : Fin q → Finset (Fin n)),
        ∃ C : Finset (Fin n), NearMaxCut C ∧
          ∀ v ∈ Submodule.span ℝ
              {u | u ∈ (List.ofFn fun j => pm1Vec (Q j)) ++ [fun _ : Fin n => (1 : ℝ)]},
            ε * (n : ℝ) < l1Norm (pm1Vec C - v) := by
  obtain ⟨N₀, hN2, h38⟩ := lem38_hypercube_not_covered hε0 hε1 hα'
  refine ⟨N₀, hN2, fun n q hn hq Q => ?_⟩
  let W : List (Fin n → ℝ) := (List.ofFn fun j => pm1Vec (Q j)) ++ [fun _ : Fin n => (1 : ℝ)]
  let D : Submodule ℝ (Fin n → ℝ) := Submodule.span ℝ {u | u ∈ W}
  have hdim_le : (Module.finrank ℝ D : ℝ) ≤ α' * (n : ℝ) := by
    have hfin_set : (Module.finrank ℝ D : ℝ) ≤ (W.toFinset.card : ℝ) := by
      have h : Submodule.span ℝ (W.toFinset : Set (Fin n → ℝ)) = D := by
        dsimp only [D]
        congr 1
        ext u
        simp
      rw [← h]
      exact_mod_cast (le_trans (finrank_span_le_card (R := ℝ) (W.toFinset : Set (Fin n → ℝ)))
        (by simp))
    have hcard_len : (W.toFinset.card : ℝ) ≤ (W.length : ℝ) := by
      exact_mod_cast List.toFinset_card_le W
    have hlen : (W.length : ℝ) = (q : ℝ) + 1 := by
      simp [W]
    linarith
  obtain ⟨p, hp_out, hp_bal⟩ := h38 n hn D hdim_le
  let C : Finset (Fin n) := cutOfBoolVec p
  refine ⟨C, ?_, fun v hv => ?_⟩
  · rw [nearMaxCut_iff_sum_pm1Vec, show C = cutOfBoolVec p from rfl, pm1Vec_cutOfBoolVec]
    exact hp_bal
  · rw [show C = cutOfBoolVec p from rfl, pm1Vec_cutOfBoolVec]
    exact hp_out v hv

/-- On unweighted `K_n`, `cutWeight (completeGraph n ℝ) S = |S| * (n - |S|)` and
`maxCutValue (completeGraph n ℝ) ≤ n^2 / 4`. -/
theorem maxCutValue_completeGraph_le_quarter_sq (n : ℕ) :
    maxCutValue (completeGraph n ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
  obtain ⟨S, hS⟩ := exists_maxCut (completeGraph n ℝ)
  rw [← hS, cutWeight_completeGraph]
  have hcard_le : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  rw [Nat.cast_mul, Nat.cast_sub hcard_le]
  nlinarith [sq_nonneg ((S.card : ℝ) - (n : ℝ) / 2)]

/-- `Nat.log` upper bound helper: for any `δ > 0` and `n ≥ 1`, `Real.log n ≤ δ * n - Real.log δ - 1`. -/
private theorem real_log_le_linear_add {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ δ * (n : ℝ) - Real.log δ - 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 := Real.log_le_sub_one_of_pos (mul_pos hδ hn_pos)
  rw [Real.log_mul hδ.ne' hn_pos.ne'] at h1
  linarith

/-- **Lemma 3.4 (`lem34_lp1_refutes_c_approx`, `App F.2`):** if `c > 1 / (1 + ε^2)` (`c < 1`),
there exists `N₁ ≥ 2` such that for any `n ≥ N₁`, `NearMaxCut C`, and `z` feasible for `LP1` along
`Q = T.traceQueries (completeGraph n ℝ)` with `edgeDot z (cutSlotVec C) ≥ ε^2 * n^2 / 4`,
the tree `T` fails to be a `c`-approximation on `{completeGraph n ℝ, G_{1+z}}`. -/
theorem lem34_lp1_refutes_c_approx {c ε : ℝ} (hε0 : 0 < ε) (hc_gt : 1 / (1 + ε ^ 2) < c)
    (hc1 : c < 1) :
    ∃ N₁ : ℕ, 2 ≤ N₁ ∧ ∀ (n q : ℕ), N₁ ≤ n →
      ∀ (T : CutQueryTree n ℝ ℝ q) (C : Finset (Fin n)) (z : EdgeSlot n → ℝ),
        let G0 := completeGraph n ℝ
        let Qlist := T.traceQueries G0
        (∀ S ∈ Qlist, edgeDot z (cutSlotVec S) = 0) →
        (∀ e : EdgeSlot n, -1 ≤ z e) →
        NearMaxCut C →
        ε ^ 2 * (n : ℝ) ^ 2 / 4 ≤ edgeDot z (cutSlotVec C) →
        ¬ SolvesApproxMaxCutValue n ℝ c T := by
  have h1e2_pos : 0 < 1 + ε ^ 2 := by positivity
  have hgap_pos : 0 < c * (1 + ε ^ 2) - 1 := by
    have hmul := (div_lt_iff₀ h1e2_pos).mp hc_gt
    linarith
  have hc_pos : 0 < c := lt_trans (div_pos zero_lt_one h1e2_pos) hc_gt
  let gap := c * (1 + ε ^ 2) - 1
  let δ := gap / (8 * c)
  have hδ_pos : 0 < δ := by positivity
  let constTerm : ℝ := c * (-1 - Real.log δ)
  let thresh : ℝ := max 1 (constTerm * 8 / gap + 1)
  let N₁ : ℕ := max 2 (Nat.ceil thresh + 1)
  refine ⟨N₁, by omega, fun n q hn T C z horth hbox hnear hobj hsol => ?_⟩
  let G0 := completeGraph n ℝ
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let G1 : WeightedGraph n ℝ :=
    { w := fun e => 1 + z e
      w_nonneg := fun e => by linarith [hbox e] }
  have hagree : T.eval G1 = T.eval G0 := by
    refine T.eval_eq_of_traceQueries_agree ?_
    intro S hS
    rw [cutWeight_eq_slotDot_cutSlotVec, cutWeight_eq_slotDot_cutSlotVec]
    calc slotDot (cutSlotVec S) G1.w
        = ∑ e : EdgeSlot n, cutSlotVec S e * (1 + z e) := rfl
      _ = (∑ e : EdgeSlot n, cutSlotVec S e * (1 : ℝ)) +
            ∑ e : EdgeSlot n, z e * cutSlotVec S e := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun e _ => by ring
      _ = slotDot (cutSlotVec S) G0.w + edgeDot z (cutSlotVec S) := rfl
      _ = slotDot (cutSlotVec S) G0.w := by rw [horth S hS, add_zero]
  have hlog_bd : c * Real.log (n : ℝ) < (gap / 4) * (n : ℝ) := by
    have h1 := real_log_le_linear_add hδ_pos hn1
    have hmul : c * Real.log (n : ℝ) ≤ (gap / 8) * (n : ℝ) + constTerm := by
      have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
      have hcδ : c * δ = gap / 8 := by dsimp only [δ]; field_simp [hc_pos.ne']
      rw [show c * (δ * (n : ℝ) - Real.log δ - 1) = (c * δ) * (n : ℝ) + constTerm by
        dsimp only [constTerm]; ring, hcδ] at h2
      exact h2
    have hthresh : constTerm * 8 / gap < (n : ℝ) := by
      have hceil : thresh ≤ (Nat.ceil thresh : ℝ) := Nat.le_ceil _
      have hn_gt : thresh < (n : ℝ) := lt_of_le_of_lt hceil (by exact_mod_cast (by omega : Nat.ceil thresh < n))
      exact lt_of_le_of_lt (le_trans (by linarith) (le_max_right 1 _)) hn_gt
    have hconst_lt : constTerm < (gap / 8) * (n : ℝ) := by
      have h := (div_lt_iff₀ hgap_pos).mp hthresh
      linarith
    linarith
  have hnear_sq : ((C.card : ℝ) - (n : ℝ) / 2) ^ 2 ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hnn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) :=
      mul_nonneg hn_pos.le (Real.log_nonneg (by exact_mod_cast hn1))
    calc ((C.card : ℝ) - (n : ℝ) / 2) ^ 2
        = |(C.card : ℝ) - (n : ℝ) / 2| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hnear 2
      _ = (n : ℝ) * Real.log (n : ℝ) := Real.sq_sqrt hnn
  have hcutG1_lb : ((1 + ε ^ 2) / 4) * (n : ℝ) ^ 2 - (n : ℝ) * Real.log (n : ℝ) ≤
      cutWeight G1 C := by
    have hcut_split : cutWeight G1 C = cutWeight G0 C + edgeDot z (cutSlotVec C) := by
      rw [cutWeight_eq_slotDot_cutSlotVec, cutWeight_eq_slotDot_cutSlotVec]
      calc slotDot (cutSlotVec C) G1.w
          = ∑ e : EdgeSlot n, cutSlotVec C e * (1 + z e) := rfl
        _ = (∑ e : EdgeSlot n, cutSlotVec C e * (1 : ℝ)) +
              ∑ e : EdgeSlot n, z e * cutSlotVec C e := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => by ring
        _ = slotDot (cutSlotVec C) G0.w + edgeDot z (cutSlotVec C) := rfl
    have hcutG0_eq : cutWeight G0 C = (n : ℝ) ^ 2 / 4 - ((C.card : ℝ) - (n : ℝ) / 2) ^ 2 := by
      rw [show G0 = completeGraph n ℝ from rfl, cutWeight_completeGraph]
      have hcard_C : C.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ C
      rw [Nat.cast_mul, Nat.cast_sub hcard_C]
      ring
    rw [hcut_split, hcutG0_eq]
    linarith
  have hc_maxG1 : (n : ℝ) ^ 2 / 4 < c * maxCutValue G1 := by
    have hcut_le : cutWeight G1 C ≤ maxCutValue G1 := cutWeight_le_maxCutValue G1 C
    have hmul_log : c * ((n : ℝ) * Real.log (n : ℝ)) < (gap / 4) * (n : ℝ) ^ 2 := by
      have h := mul_lt_mul_of_pos_right hlog_bd hn_pos
      linarith [show (c * Real.log (n : ℝ)) * (n : ℝ) = c * ((n : ℝ) * Real.log (n : ℝ)) by ring,
        show (gap / 4 * (n : ℝ)) * (n : ℝ) = gap / 4 * (n : ℝ) ^ 2 by ring]
    calc (n : ℝ) ^ 2 / 4
        = (c * (1 + ε ^ 2) - gap) / 4 * (n : ℝ) ^ 2 := by dsimp only [gap]; ring
      _ = c * (((1 + ε ^ 2) / 4) * (n : ℝ) ^ 2) - (gap / 4) * (n : ℝ) ^ 2 := by ring
      _ < c * (((1 + ε ^ 2) / 4) * (n : ℝ) ^ 2) - c * ((n : ℝ) * Real.log (n : ℝ)) := by linarith
      _ = c * (((1 + ε ^ 2) / 4) * (n : ℝ) ^ 2 - (n : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ c * cutWeight G1 C := mul_le_mul_of_nonneg_left hcutG1_lb hc_pos.le
      _ ≤ c * maxCutValue G1 := mul_le_mul_of_nonneg_left hcut_le hc_pos.le
  have hsol0 := hsol G0
  have hsol1 := hsol G1
  have hG0_le : T.eval G0 ≤ (n : ℝ) ^ 2 / 4 :=
    le_trans hsol0.2 (maxCutValue_completeGraph_le_quarter_sq n)
  have hG1_ge : c * maxCutValue G1 ≤ T.eval G0 := by
    rw [← hagree]
    exact hsol1.1
  linarith

/-- **Theorem 3.1 (`thm31_det_above_half_query_lb`, `ICALP Theorem 6`):**
for `c ∈ (1/2, 1)`, `ε ∈ (0, 1)` with `c > 1 / (1 + ε^2)`, and `α < (1 - ε)^3 / (108 * (1 + ε))`,
there exists `N₀ ≥ 2` such that for all `n ≥ N₀` and `q ≤ α * n`, no deterministic `CutQueryTree`
of depth `q` can `c`-approximate `maxCutValue`. -/
theorem thm31_det_above_half_query_lb {c ε α : ℝ} (hc_gt : 1 / (1 + ε ^ 2) < c) (hc1 : c < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hα : α < (1 - ε) ^ 3 / (108 * (1 + ε))) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n q : ℕ), N₀ ≤ n → (q : ℝ) ≤ α * (n : ℝ) →
      ∀ T : CutQueryTree n ℝ ℝ q, ¬ SolvesApproxMaxCutValue n ℝ c T := by
  let α' : ℝ := (α + (1 - ε) ^ 3 / (108 * (1 + ε))) / 2
  have hα_lt : α < α' := by dsimp only [α']; linarith
  have hα'_lt : α' < (1 - ε) ^ 3 / (108 * (1 + ε)) := by dsimp only [α']; linarith
  have hgap : 0 < α' - α := by linarith
  obtain ⟨N39, hN39, h39⟩ := cor39_nearMaxCut_not_covered hε0 hε1 hα'_lt
  obtain ⟨N34, hN34, h34⟩ := lem34_lp1_refutes_c_approx hε0 hc_gt hc1
  let N_lin : ℕ := Nat.ceil (1 / (α' - α)) + 1
  let N₀ : ℕ := max N39 (max N34 N_lin)
  refine ⟨N₀, le_trans hN39 (le_max_left _ _), fun n q hn hq T hsol => ?_⟩
  have hq_le' : (q : ℝ) + 1 ≤ α' * (n : ℝ) := by
    have h1 : (Nat.ceil (1 / (α' - α)) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (by dsimp only [N_lin] at *; omega : Nat.ceil (1 / (α' - α)) + 1 ≤ n)
    have h2 : 1 / (α' - α) ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by linarith)
    have h3 : 1 ≤ (n : ℝ) * (α' - α) := (div_le_iff₀ hgap).mp h2
    linarith
  let G0 := completeGraph n ℝ
  let Qlist := T.traceQueries G0
  have hlen : Qlist.length = q := T.traceQueriesOracle_length _
  let Q : Fin q → Finset (Fin n) := fun j => Qlist[j.1]'(by rw [hlen]; exact j.2)
  obtain ⟨C, hC_near, hC_out⟩ := h39 n q (by omega) hq_le' Q
  let W : List (Fin n → ℝ) := (List.ofFn fun j => pm1Vec (Q j)) ++ [fun _ : Fin n => (1 : ℝ)]
  have hstrict : ∀ v ∈ Submodule.span ℝ {u | u ∈ W}, ε * (n : ℝ) < l1Norm (v - pm1Vec C) := by
    intro v hv
    rw [show v - pm1Vec C = -(pm1Vec C - v) by abel, l1Norm_neg]
    exact hC_out v hv
  obtain ⟨y, hy_orth, hy_box, hy_obj⟩ := lem37_lp_strong_duality_strict W (pm1Vec C) hstrict
  have hy_Q : ∀ j : Fin q, (∑ i : Fin n, y i * pm1Vec (Q j) i) = 0 := fun j =>
    hy_orth (pm1Vec (Q j)) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
  have hy_1 : (∑ i : Fin n, y i) = 0 := by
    have h := hy_orth (fun _ => 1) (List.mem_append_right _ (List.mem_singleton_self _))
    simpa using h
  have hy_feas : LP2Feasible Q y := ⟨hy_Q, hy_1, hy_box⟩
  have hεn_nn : 0 ≤ ε * (n : ℝ) := mul_nonneg hε0.le (Nat.cast_nonneg n)
  obtain ⟨hZ_feas, hZ_obj⟩ := lem36_lp2_implies_matrixLP Q C hy_feas hεn_nn hy_obj.le
  let Z : Fin n → Fin n → ℝ := fun i j => -(y i * y j)
  have hZ_twice : 2 * (ε ^ 2 * (n : ℝ) ^ 2 / 4) ≤ matDot Z (matM C) := by
    change (ε * (n : ℝ)) ^ 2 / 2 ≤ matDot Z (matM C) at hZ_obj
    linarith [show (ε * (n : ℝ)) ^ 2 / 2 = 2 * (ε ^ 2 * (n : ℝ) ^ 2 / 4) by ring]
  obtain ⟨z, hz_feas, hz_obj⟩ := (lem35_lp1_iff_matrixLP Q C (ε ^ 2 * (n : ℝ) ^ 2 / 4)).mpr
    ⟨Z, hZ_feas, hZ_twice⟩
  have horth_list : ∀ S ∈ Qlist, edgeDot z (cutSlotVec S) = 0 := by
    intro S hS
    obtain ⟨k, hk, hSk⟩ := List.mem_iff_getElem.mp hS
    have hk_q : k < q := by rw [← hlen]; exact hk
    have hq_k := hz_feas.1 ⟨k, hk_q⟩
    have hS_eq : Q ⟨k, hk_q⟩ = S := by simpa [Q] using hSk
    rwa [← hS_eq]
  exact h34 n q (by omega) T C z horth_list hz_feas.2 hC_near hz_obj hsol

/-- **Corollary 3.2 (`cor32_det_above_half_explicit_coeff`, `App F.1`):**
for any `c ∈ (1 / 2, 1)` and `0 < α < (√c - √(1 - c))^4 / (108 c (2c - 1))`, there exists
`N₀ ≥ 2` such that for all `n ≥ N₀` and `q ≤ α * n`, no deterministic `CutQueryTree` of depth `q`
can `c`-approximate `maxCutValue`. -/
theorem cor32_det_above_half_explicit_coeff {c α : ℝ} (hc_half : 1 / 2 < c) (hc1 : c < 1)
    (hα : α < (Real.sqrt c - Real.sqrt (1 - c)) ^ 4 / (108 * c * (2 * c - 1))) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n q : ℕ), N₀ ≤ n → (q : ℝ) ≤ α * (n : ℝ) →
      ∀ T : CutQueryTree n ℝ ℝ q, ¬ SolvesApproxMaxCutValue n ℝ c T := by
  have hc_pos : 0 < c := by linarith
  have h1c_pos : 0 < 1 - c := by linarith
  have h2c1_pos : 0 < 2 * c - 1 := by linarith
  let μ : ℝ := Real.sqrt ((1 - c) / c)
  have hμ_pos : 0 < μ := Real.sqrt_pos.mpr (div_pos h1c_pos hc_pos)
  have hμ_sq : μ ^ 2 = (1 - c) / c := Real.sq_sqrt (div_nonneg h1c_pos.le hc_pos.le)
  have hμ_lt1 : μ < 1 := by
    have hlt : (1 - c) / c < 1 := (div_lt_one hc_pos).mpr (by linarith)
    calc μ = Real.sqrt ((1 - c) / c) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (div_nonneg h1c_pos.le hc_pos.le) hlt
      _ = 1 := Real.sqrt_one
  have hc_eq_μ : c = 1 / (1 + μ ^ 2) := by
    rw [hμ_sq]
    field_simp [hc_pos.ne']
    ring
  let g : ℝ → ℝ := fun t => (1 - t) ^ 3 / (108 * (1 + t))
  have hg_at_μ : g μ = (Real.sqrt c - Real.sqrt (1 - c)) ^ 4 / (108 * c * (2 * c - 1)) := by
    have hμ_eq : μ = Real.sqrt (1 - c) / Real.sqrt c := Real.sqrt_div h1c_pos.le c
    have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc_pos
    have hs1c_pos : 0 < Real.sqrt (1 - c) := Real.sqrt_pos.mpr h1c_pos
    have hdiff_pos : 0 < Real.sqrt c - Real.sqrt (1 - c) := by
      have : Real.sqrt (1 - c) < Real.sqrt c := Real.sqrt_lt_sqrt h1c_pos.le (by linarith)
      linarith
    have hsum_pos : 0 < Real.sqrt c + Real.sqrt (1 - c) := by positivity
    have hsq_diff : (Real.sqrt c) ^ 2 - (Real.sqrt (1 - c)) ^ 2 = 2 * c - 1 := by
      rw [Real.sq_sqrt hc_pos.le, Real.sq_sqrt h1c_pos.le]
      ring
    have h1 : 1 - μ = (Real.sqrt c - Real.sqrt (1 - c)) / Real.sqrt c := by
      rw [hμ_eq]; field_simp [hsc_pos.ne']
    have h2 : 1 + μ = (Real.sqrt c + Real.sqrt (1 - c)) / Real.sqrt c := by
      rw [hμ_eq]; field_simp [hsc_pos.ne']
    have h3 : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hc_pos.le
    dsimp only [g]
    rw [h1, h2]
    calc ((Real.sqrt c - Real.sqrt (1 - c)) / Real.sqrt c) ^ 3 /
          (108 * ((Real.sqrt c + Real.sqrt (1 - c)) / Real.sqrt c))
        = (Real.sqrt c - Real.sqrt (1 - c)) ^ 3 /
            (108 * (Real.sqrt c) ^ 2 * (Real.sqrt c + Real.sqrt (1 - c))) := by
          field_simp [hsc_pos.ne', hsum_pos.ne']
      _ = (Real.sqrt c - Real.sqrt (1 - c)) ^ 4 /
            (108 * c * ((Real.sqrt c + Real.sqrt (1 - c)) * (Real.sqrt c - Real.sqrt (1 - c)))) := by
          rw [h3]
          field_simp [hsc_pos.ne', hsum_pos.ne', hdiff_pos.ne']
      _ = (Real.sqrt c - Real.sqrt (1 - c)) ^ 4 / (108 * c * (2 * c - 1)) := by
          congr 2
          linarith [hsq_diff]
  have hg_cont : ContinuousAt g μ := by
    have hnum : ContinuousAt (fun t : ℝ => (1 - t) ^ 3) μ :=
      ((continuous_const.sub continuous_id).pow 3).continuousAt
    have hden : ContinuousAt (fun t : ℝ => 108 * (1 + t)) μ :=
      (continuous_const.mul (continuous_const.add continuous_id)).continuousAt
    exact hnum.div hden (by linarith)
  have hnbhd : ∀ᶠ t in nhds μ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ α < g t := by
    have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhds μ := isOpen_Ioo.mem_nhds ⟨hμ_pos, hμ_lt1⟩
    have hgt : {t : ℝ | α < g t} ∈ nhds μ :=
      hg_cont.eventually (lt_mem_nhds (by rwa [hg_at_μ]))
    exact Filter.inter_mem hIoo hgt
  rw [Metric.eventually_nhds_iff] at hnbhd
  obtain ⟨r, hr_pos, hr_sub⟩ := hnbhd
  let ε : ℝ := min ((μ + 1) / 2) (μ + r / 2)
  have hε_gt_μ : μ < ε := by
    dsimp only [ε]
    exact lt_min (by linarith) (by linarith)
  have hε_in : dist ε μ < r := by
    rw [Real.dist_eq, abs_of_pos (by linarith)]
    have hle : ε ≤ μ + r / 2 := min_le_right _ _
    linarith
  obtain ⟨⟨hε0, hε1⟩, hα_lt_gε⟩ := hr_sub hε_in
  have hc_gt_ε : 1 / (1 + ε ^ 2) < c := by
    rw [hc_eq_μ]
    have hsq : μ ^ 2 < ε ^ 2 := by nlinarith
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact thm31_det_above_half_query_lb hc_gt_ε hc1 hε0 hε1 hα_lt_gε

end DeterministicAboveHalf

/-! ## Section 2: Randomized `Ω(n / log n)` Cut-Finding Lower Bound (`Appendix B`) -/

section RandomizedAboveHalf

/-- Complete bipartite graph `E(A)` between `A` and `Fin n \ A` with weight `1` per crossing
edge (`0` otherwise). -/
def bipartiteCutGraph {n : ℕ} (A : Finset (Fin n)) : WeightedGraph n ℝ where
  w e := if edgeCrosses A e then 1 else 0
  w_nonneg _ := by split_ifs <;> norm_num

/-- Cardinality of edges crossing between two disjoint vertex sets `X, Y` equals `X.card * Y.card`. -/
theorem card_edgeBetween_disjoint {n : ℕ} {X Y : Finset (Fin n)} (hdisj : Disjoint X Y) :
    (Finset.univ.filter fun e : EdgeSlot n => edgeBetween X Y e).card = X.card * Y.card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun e _ => if e.1.1 ∈ X then (e.1.1, e.1.2) else (e.1.2, e.1.1))
    ?_ ?_ ?_
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    unfold edgeBetween at he'
    rw [Finset.mem_product]
    rcases he' with ⟨h1X, h2Y⟩ | ⟨h1Y, h2X⟩
    · simp [h1X, h2Y]
    · have h1notX : e.1.1 ∉ X := Finset.disjoint_right.mp hdisj h1Y
      simp [h1notX, h1Y, h2X]
  · intro e1 he1 e2 he2 heq
    have h1 := (Finset.mem_filter.mp he1).2
    have h2 := (Finset.mem_filter.mp he2).2
    by_cases hx1 : e1.1.1 ∈ X <;> by_cases hx2 : e2.1.1 ∈ X
    · simp only [hx1, hx2, ↓reduceIte, Prod.mk.injEq] at heq
      exact Subtype.ext (Prod.ext heq.1 heq.2)
    · simp only [hx1, hx2, ↓reduceIte, Prod.mk.injEq] at heq
      have h12 : e1.1.1 = e2.1.2 ∧ e1.1.2 = e2.1.1 := heq
      have hlt : e1.1.1 < e1.1.2 := e1.2
      have hlt2 : e2.1.1 < e2.1.2 := e2.2
      omega
    · simp only [hx1, hx2, ↓reduceIte, Prod.mk.injEq] at heq
      have hlt : e1.1.1 < e1.1.2 := e1.2
      have hlt2 : e2.1.1 < e2.1.2 := e2.2
      omega
    · simp only [hx1, hx2, ↓reduceIte, Prod.mk.injEq] at heq
      exact Subtype.ext (Prod.ext heq.2 heq.1)
  · intro p hp
    rw [Finset.mem_product] at hp
    have hne : p.1 ≠ p.2 := Finset.disjoint_iff_ne.mp hdisj p.1 hp.1 p.2 hp.2
    refine ⟨mkEdge p.1 p.2 hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · unfold edgeBetween
      by_cases hlt : p.1 < p.2
      · simp [mkEdge, hlt, hp.1, hp.2]
      · simp [mkEdge, hlt, hp.1, hp.2]
    · by_cases hlt : p.1 < p.2
      · simp [mkEdge, hlt, hp.1]
      · have hp2_notX : p.2 ∉ X := Finset.disjoint_right.mp hdisj hp.2
        simp [mkEdge, hlt, hp2_notX]

/-- `cutWeight (bipartiteCutGraph A) B` equals `# {e | edgeCrosses A e ∧ edgeCrosses B e}`. -/
theorem cutWeight_bipartiteCutGraph {n : ℕ} (A B : Finset (Fin n)) :
    cutWeight (bipartiteCutGraph A) B =
      ((Finset.univ.filter fun e : EdgeSlot n => edgeCrosses A e ∧ edgeCrosses B e).card : ℝ) := by
  unfold cutWeight bipartiteCutGraph
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hA : edgeCrosses A e <;> by_cases hB : edgeCrosses B e <;> simp [hA, hB]

/-- `maxCutValue (bipartiteCutGraph A) = |A| * (n - |A|)`. -/
theorem maxCutValue_bipartiteCutGraph {n : ℕ} (A : Finset (Fin n)) :
    maxCutValue (bipartiteCutGraph A) = (A.card : ℝ) * ((n - A.card : ℕ) : ℝ) := by
  have hcutA : cutWeight (bipartiteCutGraph A) A = (A.card : ℝ) * ((n - A.card : ℕ) : ℝ) := by
    rw [cutWeight_bipartiteCutGraph]
    have hfilt : (Finset.univ.filter fun e : EdgeSlot n => edgeCrosses A e ∧ edgeCrosses A e) =
        Finset.univ.filter fun e : EdgeSlot n => edgeBetween A (Finset.univ \ A) e := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self,
        edgeCrosses, edgeBetween, Finset.mem_sdiff]
      by_cases h1 : e.1.1 ∈ A <;> by_cases h2 : e.1.2 ∈ A <;> simp [h1, h2]
    rw [hfilt, card_edgeBetween_disjoint disjoint_sdiff_self_right, Finset.card_sdiff,
      Finset.card_univ, Fintype.card_fin]
    have hsub : A ∩ Finset.univ = A := Finset.inter_univ A
    rw [hsub]
    push_cast; rfl
  apply le_antisymm
  · obtain ⟨S, hS⟩ := exists_maxCut (bipartiteCutGraph A)
    rw [← hS, cutWeight_bipartiteCutGraph, ← hcutA, cutWeight_bipartiteCutGraph]
    exact_mod_cast Finset.card_le_card fun e he => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨he.1, he.1⟩
  · rw [← hcutA]
    exact cutWeight_le_maxCutValue _ A

/-- Exact formula `|E(A) ∩ E(B)| = (a - t) * (b - t) + t * (n - a - b + t)`. -/
theorem bipartite_overlap_card_eq {n : ℕ} (A B : Finset (Fin n)) :
    let a := (A.card : ℝ)
    let b := (B.card : ℝ)
    let t := ((A ∩ B).card : ℝ)
    ((Finset.univ.filter fun e : EdgeSlot n => edgeCrosses A e ∧ edgeCrosses B e).card : ℝ) =
      (a - t) * (b - t) + t * ((n : ℝ) - a - b + t) := by
  intro a b t
  let S1 := A ∩ B
  let S2 := (Finset.univ \ A) ∩ (Finset.univ \ B)
  let S3 := A ∩ (Finset.univ \ B)
  let S4 := (Finset.univ \ A) ∩ B
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [S1, S2, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv1 hv2
    exact hv2.1 hv1.1
  have hdisj34 : Disjoint S3 S4 := by
    rw [Finset.disjoint_left]; intro v hv3 hv4
    simp only [S3, S4, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hv3 hv4
    exact hv4.1 hv3.1
  have hdisjE : Disjoint (Finset.univ.filter fun e : EdgeSlot n => edgeBetween S1 S2 e)
      (Finset.univ.filter fun e : EdgeSlot n => edgeBetween S3 S4 e) := by
    rw [Finset.disjoint_filter]
    intro e _ h12 h34
    simp only [edgeBetween, S1, S2, S3, S4, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
      true_and] at h12 h34
    by_cases h1A : e.1.1 ∈ A <;> by_cases h2A : e.1.2 ∈ A <;>
      by_cases h1B : e.1.1 ∈ B <;> by_cases h2B : e.1.2 ∈ B <;>
      simp [h1A, h2A, h1B, h2B] at h12 h34
  have hunion : (Finset.univ.filter fun e : EdgeSlot n => edgeCrosses A e ∧ edgeCrosses B e) =
      (Finset.univ.filter fun e : EdgeSlot n => edgeBetween S1 S2 e) ∪
      (Finset.univ.filter fun e : EdgeSlot n => edgeBetween S3 S4 e) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      edgeCrosses, edgeBetween, S1, S2, S3, S4, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h1A : e.1.1 ∈ A <;> by_cases h2A : e.1.2 ∈ A <;>
      by_cases h1B : e.1.1 ∈ B <;> by_cases h2B : e.1.2 ∈ B <;>
      simp [h1A, h2A, h1B, h2B]
  rw [hunion, Finset.card_union_of_disjoint hdisjE, Nat.cast_add,
    card_edgeBetween_disjoint hdisj12, card_edgeBetween_disjoint hdisj34]
  have hS3 : (S3.card : ℝ) = a - t := by
    have hpart : S1.card + S3.card = A.card := by
      have hu : S1 ∪ S3 = A := by
        ext v; simp only [S1, S3, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      have hd : Disjoint S1 S3 := by
        rw [Finset.disjoint_left]; intro v h1 h3
        simp only [S1, S3, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h3
        exact h3.2 h1.2
      rw [← Finset.card_union_of_disjoint hd, hu]
    have h1 : t + (S3.card : ℝ) = a := by dsimp only [a, t]; exact_mod_cast hpart
    linarith
  have hS4 : (S4.card : ℝ) = b - t := by
    have hpart : S1.card + S4.card = B.card := by
      have hu : S1 ∪ S4 = B := by
        ext v; simp only [S1, S4, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      have hd : Disjoint S1 S4 := by
        rw [Finset.disjoint_left]; intro v h1 h4
        simp only [S1, S4, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h4
        exact h4.1 h1.1
      rw [← Finset.card_union_of_disjoint hd, hu]
    have h1 : t + (S4.card : ℝ) = b := by dsimp only [b, t]; exact_mod_cast hpart
    linarith
  have hS2 : (S2.card : ℝ) = (n : ℝ) - a - b + t := by
    have hpart : (S1.card + S3.card) + (S4.card + S2.card) = n := by
      have h13 : S1 ∪ S3 = A := by
        ext v; simp only [S1, S3, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      have hd13 : Disjoint S1 S3 := by
        rw [Finset.disjoint_left]; intro v h1 h3
        simp only [S1, S3, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h3
        exact h3.2 h1.2
      have h42 : S4 ∪ S2 = Finset.univ \ A := by
        ext v; simp only [S4, S2, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff,
          Finset.mem_univ, true_and]; tauto
      have hd42 : Disjoint S4 S2 := by
        rw [Finset.disjoint_left]; intro v h4 h2
        simp only [S4, S2, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and] at h4 h2
        exact h2.2 h4.2
      rw [← Finset.card_union_of_disjoint hd13, ← Finset.card_union_of_disjoint hd42, h13, h42]
      have hU : A ∪ (Finset.univ \ A) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, hU, Finset.card_univ,
        Fintype.card_fin]
    have h1 : t + (S3.card : ℝ) + ((S4.card : ℝ) + (S2.card : ℝ)) = (n : ℝ) := by
      dsimp only [t]; exact_mod_cast hpart
    linarith
  push_cast
  rw [hS3, hS4, hS2]
  dsimp only [S1]
  ring

/-- Uniform two-sided Hoeffding bound for coordinate projections indexed by an injective map
`ι : Fin m → Fin n` on `unifProbDist (Fin n → Bool)`. -/
theorem unif_inj_hoeffding_two_sided {n m : ℕ} (ι : Fin m → Fin n) (hι : Function.Injective ι)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 2) :
    let D := unifProbDist (Fin n → Bool)
    let X : Fin m → (Fin n → Bool) → Bool := fun j p => p (ι j)
    probEvent D (fun p => η * (m : ℝ) ≤ |(hitCount X p : ℝ) - (1 / 2 : ℝ) * (m : ℝ)|) ≤
      2 * Real.exp (-2 * η ^ 2 * (m : ℝ)) := by
  intro D X
  have hsubset_half : ∀ (b : Bool) (S : Finset (Fin m)),
      expect D (subsetProd (fun j p => if b then X j p else !X j p) S) = (1 / 2 : ℝ) ^ S.card := by
    intro b S
    induction S using Finset.induction_on with
    | empty =>
        simp only [subsetProd, Finset.prod_empty, Finset.card_empty, pow_zero]
        exact expect_const D 1
    | @insert j₀ S' hj₀ ih =>
        rw [Finset.card_insert_of_notMem hj₀, pow_succ]
        let flip : (Fin n → Bool) → (Fin n → Bool) := fun p v => if v = ι j₀ then !p v else p v
        have hflip_inv : Function.Involutive flip := by
          intro p; ext v; dsimp only [flip]; split_ifs <;> simp
        have hflip_rest : ∀ p (j : Fin m), j ∈ S' →
            (if b then X j (flip p) else !X j (flip p)) = if b then X j p else !X j p := by
          intro p j hj
          have hjne : ι j ≠ ι j₀ := fun h => hj₀ ((hι h) ▸ hj)
          simp [X, flip, hjne]
        have hflip_j0 : ∀ p,
            (if b then X j₀ (flip p) else !X j₀ (flip p)) =
              !(if b then X j₀ p else !X j₀ p) := by
          intro p; cases b <;> cases p (ι j₀) <;> simp [X, flip]
        have hsum_flip : ∀ (f : (Fin n → Bool) → ℝ), ∑ p, f (flip p) = ∑ p, f p := fun f =>
          Fintype.sum_bijective flip hflip_inv.bijective (fun p => f (flip p)) f (fun _ => rfl)
        have hsum_split :
            2 * expect D (subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S')) =
              expect D (subsetProd (fun j p => if b then X j p else !X j p) S') := by
          unfold expect D unifProbDist
          have h1 :
              ∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') p =
              ∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') (flip p) :=
            (hsum_flip _).symm
          have hadd : ∀ p,
              subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') p +
              subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') (flip p) =
              subsetProd (fun j p => if b then X j p else !X j p) S' p := by
            intro p
            have hpf :
                subsetProd (fun j p => if b then X j p else !X j p) S' (flip p) =
                  subsetProd (fun j p => if b then X j p else !X j p) S' p := by
              unfold subsetProd
              refine Finset.prod_congr rfl fun j hj => ?_
              dsimp only
              rw [hflip_rest p j hj]
            unfold subsetProd at hpf ⊢
            rw [Finset.prod_insert hj₀, Finset.prod_insert hj₀]
            dsimp only at hpf ⊢
            rw [hpf, hflip_j0 p]
            cases (if b then X j₀ p else !X j₀ p) <;>
              simp [IK10MomentMethodChernoffCore.boolInd]
          calc 2 * ∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') p
              = (∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                  subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') p) +
                (∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                  subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') (flip p)) := by
                  conv_rhs => rw [← h1]
                  ring
            _ = ∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                  (subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') p +
                   subsetProd (fun j p => if b then X j p else !X j p) (insert j₀ S') (flip p)) := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun p _ => by ring
            _ = ∑ p, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
                  subsetProd (fun j p => if b then X j p else !X j p) S' p := by
                  refine Finset.sum_congr rfl fun p _ => by rw [hadd p]
        linarith
  exact ik10_hoeffding_two_sided D X (δ := 1 / 2) (η := η) hη0 hη (by linarith)
    (fun S => by
      rw [expect_subsetProd_eq_prob, ← expect_subsetProd_eq_prob]
      exact le_of_eq (by simpa using hsubset_half true S))
    (fun S => by
      rw [expect_subsetProd_eq_prob, ← expect_subsetProd_eq_prob]
      have h1 := hsubset_half false S
      have hfun : (fun j p => if false = true then X j p else !X j p) =
          (fun j p => !X j p) := by funext j p; rfl
      rw [hfun] at h1
      have hhalf : (1 - (1 / 2 : ℝ)) ^ S.card = (1 / 2 : ℝ) ^ S.card := by norm_num
      rw [hhalf]
      exact le_of_eq h1)

/-- **Lemma B.2 (`lemB2_random_bipartite_cut_overlap`, `App B`):**
for any fixed `B : Finset (Fin n)`, `c > 1 / 2`, and `0 < ε` with `ε^2 < (2c - 1) / (8c + 36)`,
`Pr_{A ~ Unif}[cutWeight (bipartiteCutGraph A) B ≥ c * maxCutValue (bipartiteCutGraph A)] ≤ 4 exp(-ε^2 n)`. -/
theorem lemB2_random_bipartite_cut_overlap {n : ℕ} (B : Finset (Fin n)) {c ε : ℝ}
    (hc : 1 / 2 < c) (hε0 : 0 < ε) (hε_sq : ε ^ 2 < (2 * c - 1) / (8 * c + 36)) :
    probEvent (unifProbDist (Fin n → Bool))
        (fun p => c * maxCutValue (bipartiteCutGraph (cutOfBoolVec p)) ≤
          cutWeight (bipartiteCutGraph (cutOfBoolVec p)) B) ≤
      4 * Real.exp (-ε ^ 2 * (n : ℝ)) := by
  have h8c_pos : 0 < 8 * c + 36 := by linarith
  have hε_bound : (1 + 36 * ε ^ 2) / (2 - 8 * ε ^ 2) < c ∧ 8 * ε ^ 2 < 2 := by
    have hmul := (lt_div_iff₀ h8c_pos).mp hε_sq
    have h2 : 8 * ε ^ 2 < 2 := by nlinarith
    refine ⟨?_, h2⟩
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hε_half : ε ≤ 1 / 2 := by
    have : ε ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith [hε_bound.2]
    nlinarith
  by_cases hn0 : n = 0
  · subst hn0
    have hexp : 4 * Real.exp (-ε ^ 2 * ((0 : ℕ) : ℝ)) = 4 := by simp
    rw [hexp]
    exact (probEvent_le_one _ _).trans (by norm_num)
  · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
    let B' : Finset (Fin n) := if 2 * B.card ≥ n then B else Finset.univ \ B
    have hB'_cross : ∀ e : EdgeSlot n, edgeCrosses B' e ↔ edgeCrosses B e := by
      intro e
      dsimp only [B']
      split_ifs
      · rfl
      · unfold edgeCrosses
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        by_cases h1 : e.1.1 ∈ B <;> by_cases h2 : e.1.2 ∈ B <;> simp [h1, h2]
    have hB'_card : n ≤ 2 * B'.card := by
      dsimp only [B']
      split_ifs with hge
      · exact hge
      · have hcard : (Finset.univ \ B).card = n - B.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
    let D := unifProbDist (Fin n → Bool)
    let Xn : Fin n → (Fin n → Bool) → Bool := fun i p => p i
    let m : ℕ := B'.card
    let eB' : Fin m ≃ B' := (Fintype.equivFinOfCardEq (Fintype.card_coe B')).symm
    let Xb : Fin m → (Fin n → Bool) → Bool := fun j p => p (eB' j).1
    have hXb_inj : Function.Injective (fun j : Fin m => (eB' j).1) :=
      Subtype.val_injective.comp eB'.injective
    have htail1 : probEvent D (fun p =>
          ε * (n : ℝ) ≤ |(hitCount Xn p : ℝ) - (1 / 2 : ℝ) * (n : ℝ)|) ≤
        2 * Real.exp (-2 * ε ^ 2 * (n : ℝ)) :=
      unif_inj_hoeffding_two_sided id Function.injective_id hε0.le hε_half
    have htail2 : probEvent D (fun p =>
          ε * (m : ℝ) ≤ |(hitCount Xb p : ℝ) - (1 / 2 : ℝ) * (m : ℝ)|) ≤
        2 * Real.exp (-2 * ε ^ 2 * (m : ℝ)) :=
      unif_inj_hoeffding_two_sided (fun j => (eB' j).1) hXb_inj hε0.le hε_half
    have hexp1 : 2 * Real.exp (-2 * ε ^ 2 * (n : ℝ)) ≤ 2 * Real.exp (-ε ^ 2 * (n : ℝ)) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      nlinarith
    have hexp2 : 2 * Real.exp (-2 * ε ^ 2 * (m : ℝ)) ≤ 2 * Real.exp (-ε ^ 2 * (n : ℝ)) := by
      have hm_ge : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hB'_card
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      nlinarith [sq_nonneg ε]
    have hmono : probEvent D (fun p =>
          c * maxCutValue (bipartiteCutGraph (cutOfBoolVec p)) ≤
            cutWeight (bipartiteCutGraph (cutOfBoolVec p)) B) ≤
        probEvent D (fun p =>
          ε * (n : ℝ) ≤ |(hitCount Xn p : ℝ) - (1 / 2 : ℝ) * (n : ℝ)| ∨
          ε * (m : ℝ) ≤ |(hitCount Xb p : ℝ) - (1 / 2 : ℝ) * (m : ℝ)|) := by
      refine probEvent_mono D fun p hp => ?_
      by_contra hnone
      push Not at hnone
      have ha_band : |(hitCount Xn p : ℝ) - (n : ℝ) / 2| < ε * (n : ℝ) := by
        simpa [mul_comm, div_eq_mul_inv] using hnone.1
      have ht_band : |(hitCount Xb p : ℝ) - (m : ℝ) / 2| < ε * (m : ℝ) := by
        simpa [mul_comm, div_eq_mul_inv] using hnone.2
      let A := cutOfBoolVec p
      have ha_eq : (A.card : ℝ) = (hitCount Xn p : ℝ) := by
        unfold A cutOfBoolVec hitCount hitSet Xn; rfl
      have ht_eq : ((A ∩ B').card : ℝ) = (hitCount Xb p : ℝ) := by
        have hbij : (A ∩ B').card = hitCount Xb p := by
          unfold hitCount hitSet Xb
          refine Finset.card_bij (fun v hv => eB'.symm ⟨v, (Finset.mem_inter.mp hv).2⟩) ?_ ?_ ?_
          · intro v hv
            have hvA := (Finset.mem_inter.mp hv).1
            simp only [A, cutOfBoolVec, Finset.mem_filter, Finset.mem_univ, true_and] at hvA
            simp [hvA]
          · intro v1 hv1 v2 hv2 heq
            have h1 := congrArg (fun j => (eB' j).1) heq
            simpa using h1
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨(eB' j).1, Finset.mem_inter.mpr ⟨?_, (eB' j).2⟩, ?_⟩
            · simp [A, cutOfBoolVec, hj]
            · simp
        exact_mod_cast hbij
      let a := (A.card : ℝ)
      let b := (B'.card : ℝ)
      let t := ((A ∩ B').card : ℝ)
      have hmaxA : (1 / 4 - ε ^ 2) * (n : ℝ) ^ 2 < maxCutValue (bipartiteCutGraph A) := by
        rw [maxCutValue_bipartiteCutGraph]
        have hA_le : A.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ A
        have hsub : ((n - A.card : ℕ) : ℝ) = (n : ℝ) - a := Nat.cast_sub hA_le
        rw [hsub]
        have hsq : (a - (n : ℝ) / 2) ^ 2 < (ε * (n : ℝ)) ^ 2 := by
          have ha' : |a - (n : ℝ) / 2| < ε * (n : ℝ) := by dsimp only [a]; rw [ha_eq]; exact ha_band
          rw [← sq_abs (a - (n : ℝ) / 2)]
          exact sq_lt_sq' (by linarith [abs_nonneg (a - (n : ℝ) / 2)]) ha'
        calc (1 / 4 - ε ^ 2) * (n : ℝ) ^ 2
            = (n : ℝ) ^ 2 / 4 - (ε * (n : ℝ)) ^ 2 := by ring
          _ < (n : ℝ) ^ 2 / 4 - (a - (n : ℝ) / 2) ^ 2 := by linarith
          _ = a * ((n : ℝ) - a) := by ring
      have hcross_eq : cutWeight (bipartiteCutGraph A) B =
          (a - t) * (b - t) + t * ((n : ℝ) - a - b + t) := by
        rw [cutWeight_bipartiteCutGraph]
        have hfilt : (Finset.univ.filter fun e : EdgeSlot n => edgeCrosses A e ∧ edgeCrosses B e) =
            Finset.univ.filter fun e : EdgeSlot n => edgeCrosses A e ∧ edgeCrosses B' e := by
          ext e; simp [hB'_cross e]
        rw [hfilt]
        exact bipartite_overlap_card_eq A B'
      have hb_le_n : b ≤ (n : ℝ) := by
        dsimp only [b]
        exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ B' : B'.card ≤ n)
      have ha_amgm : a * ((n : ℝ) - a) ≤ (n : ℝ) ^ 2 / 4 := by
        nlinarith [sq_nonneg (a - (n : ℝ) / 2)]
      have hb_amgm : b * ((n : ℝ) - b) ≤ (n : ℝ) ^ 2 / 4 := by
        nlinarith [sq_nonneg (b - (n : ℝ) / 2)]
      have hquad : (t + (n : ℝ) / 4 - (a + b) / 2) ^ 2 ≤ (9 / 4 : ℝ) * ε ^ 2 * (n : ℝ) ^ 2 := by
        have ht' : |t - b / 2| < ε * b := by dsimp only [t, b]; rw [ht_eq]; exact ht_band
        have ha' : |(n : ℝ) / 2 - a| < ε * (n : ℝ) := by
          dsimp only [a]; rw [abs_sub_comm, ha_eq]; exact ha_band
        have hid : t + (n : ℝ) / 4 - (a + b) / 2 = (t - b / 2) + ((n : ℝ) / 2 - a) / 2 := by ring
        have habs_le : |t + (n : ℝ) / 4 - (a + b) / 2| ≤ (3 / 2 : ℝ) * ε * (n : ℝ) := by
          rw [hid]
          calc |(t - b / 2) + ((n : ℝ) / 2 - a) / 2|
              ≤ |t - b / 2| + |((n : ℝ) / 2 - a) / 2| := abs_add_le _ _
            _ = |t - b / 2| + |(n : ℝ) / 2 - a| / 2 := by rw [abs_div, abs_two]
            _ ≤ ε * b + (ε * (n : ℝ)) / 2 := by linarith
            _ ≤ ε * (n : ℝ) + (ε * (n : ℝ)) / 2 := by nlinarith [hε0.le]
            _ = (3 / 2 : ℝ) * ε * (n : ℝ) := by ring
        have hsq : |t + (n : ℝ) / 4 - (a + b) / 2| ^ 2 ≤ ((3 / 2 : ℝ) * ε * (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        rw [sq_abs] at hsq
        linarith [show ((3 / 2 : ℝ) * ε * (n : ℝ)) ^ 2 = (9 / 4 : ℝ) * ε ^ 2 * (n : ℝ) ^ 2 by ring]
      have hnum_le : cutWeight (bipartiteCutGraph A) B ≤ ((1 + 36 * ε ^ 2) / 8) * (n : ℝ) ^ 2 := by
        rw [hcross_eq]
        have hid2 : (a - t) * (b - t) + t * ((n : ℝ) - a - b + t) =
            2 * ((t + (n : ℝ) / 4 - (a + b) / 2) ^ 2 - (n : ℝ) ^ 2 / 16 +
              a * ((n : ℝ) - a) / 4 + b * ((n : ℝ) - b) / 4) := by ring
        rw [hid2]
        linarith
      have hratio_lt : ((1 + 36 * ε ^ 2) / 8) * (n : ℝ) ^ 2 <
          c * ((1 / 4 - ε ^ 2) * (n : ℝ) ^ 2) := by
        have h1 : (1 + 36 * ε ^ 2) / 8 < c * (1 / 4 - ε ^ 2) := by
          have h := hε_bound.1
          have hden : 0 < 2 - 8 * ε ^ 2 := by linarith [hε_bound.2]
          have hmul := (div_lt_iff₀ hden).mp h
          linarith
        exact (mul_lt_mul_of_pos_right h1 (sq_pos_of_pos hn_pos)).trans_eq (mul_assoc _ _ _)
      have hlt_cut : cutWeight (bipartiteCutGraph A) B < c * maxCutValue (bipartiteCutGraph A) := by
        calc cutWeight (bipartiteCutGraph A) B
            ≤ ((1 + 36 * ε ^ 2) / 8) * (n : ℝ) ^ 2 := hnum_le
          _ < c * ((1 / 4 - ε ^ 2) * (n : ℝ) ^ 2) := hratio_lt
          _ < c * maxCutValue (bipartiteCutGraph A) := mul_lt_mul_of_pos_left hmaxA (by linarith)
      exact absurd hp (not_le.mpr hlt_cut)
    have hunion := probEvent_or_le D
      (fun p => ε * (n : ℝ) ≤ |(hitCount Xn p : ℝ) - (1 / 2 : ℝ) * (n : ℝ)|)
      (fun p => ε * (m : ℝ) ≤ |(hitCount Xb p : ℝ) - (1 / 2 : ℝ) * (m : ℝ)|)
    linarith [hmono, hunion, htail1, htail2, hexp1, hexp2]

/-- **Corollary B.3 (`corB3_good_sets_card_bound`, `App B`):**
for any `B : Finset (Fin n)`, `c > 1 / 2`, and `0 < ε` with `ε^2 < (2c - 1) / (8c + 36)`,
`#{p : Fin n → Bool | cutWeight (bipartiteCutGraph (cutOfBoolVec p)) B ≥ c * maxCutValue ...} ≤
  (2^n : ℝ) * 4 * exp(-ε^2 n)`. -/
theorem corB3_good_sets_card_bound {n : ℕ} (B : Finset (Fin n)) {c ε : ℝ}
    (hc : 1 / 2 < c) (hε0 : 0 < ε) (hε_sq : ε ^ 2 < (2 * c - 1) / (8 * c + 36)) :
    ((Finset.univ.filter fun p : Fin n → Bool =>
        c * maxCutValue (bipartiteCutGraph (cutOfBoolVec p)) ≤
          cutWeight (bipartiteCutGraph (cutOfBoolVec p)) B).card : ℝ) ≤
      (2 ^ n : ℝ) * (4 * Real.exp (-ε ^ 2 * (n : ℝ))) := by
  have hprob := lemB2_random_bipartite_cut_overlap B hc hε0 hε_sq
  have hprob_eq : probEvent (unifProbDist (Fin n → Bool))
      (fun p => c * maxCutValue (bipartiteCutGraph (cutOfBoolVec p)) ≤
        cutWeight (bipartiteCutGraph (cutOfBoolVec p)) B) =
      ((Finset.univ.filter fun p : Fin n → Bool =>
          c * maxCutValue (bipartiteCutGraph (cutOfBoolVec p)) ≤
            cutWeight (bipartiteCutGraph (cutOfBoolVec p)) B).card : ℝ) / (2 ^ n : ℝ) := by
    unfold probEvent unifProbDist
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, div_eq_mul_inv]
    push_cast; ring
  rw [hprob_eq] at hprob
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hprob |>.trans_eq (mul_comm _ _)

/-- A `CutQueryTree` on `bipartiteCutGraph A` takes at most `(Nat.choose n 2 + 1)^d` distinct
return values across all `A : Finset (Fin n)`. -/
private theorem exists_finset_range_eval_bipartite {n : ℕ} :
    ∀ (d : ℕ) (T : CutQueryTree n ℝ (Finset (Fin n)) d),
      ∃ R : Finset (Finset (Fin n)), R.card ≤ (Nat.choose n 2 + 1) ^ d ∧
        ∀ A : Finset (Fin n), T.eval (bipartiteCutGraph A) ∈ R := by
  intro d
  induction d with
  | zero =>
      intro T
      cases T with
      | leaf out => exact ⟨{out}, by simp, fun _ => Finset.mem_singleton_self _⟩
  | succ d ih =>
      intro T
      cases T with
      | branch S next =>
          have ih_k : ∀ k : Fin (Nat.choose n 2 + 1),
              ∃ R : Finset (Finset (Fin n)), R.card ≤ (Nat.choose n 2 + 1) ^ d ∧
                ∀ A : Finset (Fin n), (next (k.1 : ℝ)).eval (bipartiteCutGraph A) ∈ R := fun k =>
            ih (next (k.1 : ℝ))
          choose R hR_card hR_mem using ih_k
          refine ⟨Finset.univ.biUnion R, ?_, fun A => ?_⟩
          · calc (Finset.univ.biUnion R).card
                ≤ ∑ k : Fin (Nat.choose n 2 + 1), (R k).card := Finset.card_biUnion_le
              _ ≤ ∑ _k : Fin (Nat.choose n 2 + 1), (Nat.choose n 2 + 1) ^ d :=
                  Finset.sum_le_sum fun k _ => hR_card k
              _ = (Nat.choose n 2 + 1) * (Nat.choose n 2 + 1) ^ d := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ = (Nat.choose n 2 + 1) ^ (d + 1) := by rw [pow_succ']
          · let countA : ℕ := (Finset.univ.filter fun e : EdgeSlot n =>
                edgeCrosses A e ∧ edgeCrosses S e).card
            have hle_choose : countA ≤ Nat.choose n 2 := by
              calc countA ≤ (Finset.univ : Finset (EdgeSlot n)).card := Finset.card_filter_le _ _
                _ = Nat.choose n 2 := by rw [Finset.card_univ, card_edgeSlot]
            have hcut_eq : cutWeight (bipartiteCutGraph A) S = (countA : ℝ) :=
              cutWeight_bipartiteCutGraph A S
            have hlt : countA < Nat.choose n 2 + 1 := Nat.lt_succ_of_le hle_choose
            refine Finset.mem_biUnion.mpr ⟨⟨countA, hlt⟩, Finset.mem_univ _, ?_⟩
            change (next (cutWeight (bipartiteCutGraph A) S)).eval (bipartiteCutGraph A) ∈ _
            rw [hcut_eq]
            exact hR_mem ⟨countA, hlt⟩ A

/-- Fiber entropy upper bound on a subset `S` via `entropy2_le_logb2_card` (`Dinur23`). -/
private theorem sum_negMulLogb_le_subset {α : Type*} [Fintype α] (Q : ProbDist α)
    (S : Finset α) :
    let qS := ∑ a ∈ S, Q.p a
    (∑ a ∈ S, -(Q.p a * Real.logb 2 (Q.p a))) ≤
      -(qS * Real.logb 2 qS) + qS * Real.logb 2 (S.card : ℝ) := by
  intro qS
  by_cases hq0 : qS = 0
  · have ha0 : ∀ a ∈ S, Q.p a = 0 := fun a ha => by
      have hle : Q.p a ≤ qS := Finset.single_le_sum (fun x _ => Q.nonneg x) ha
      linarith [Q.nonneg a]
    have hsum0 : (∑ a ∈ S, -(Q.p a * Real.logb 2 (Q.p a))) = 0 :=
      Finset.sum_eq_zero fun a ha => by simp [ha0 a ha]
    rw [hsum0, hq0]
    simp
  · have hq_pos : 0 < qS := lt_of_le_of_ne (Finset.sum_nonneg fun a _ => Q.nonneg a) (Ne.symm hq0)
    let Qsub : ProbDist {a : α // a ∈ S} :=
      { p := fun a => Q.p a.1 / qS
        nonneg := fun a => div_nonneg (Q.nonneg a.1) hq_pos.le
        sum_one := by
          rw [Finset.univ_eq_attach, ← Finset.sum_div]
          have hattach : (∑ a ∈ S.attach, Q.p a.1) = ∑ a ∈ S, Q.p a :=
            Finset.sum_attach S (fun a => Q.p a)
          rw [hattach]
          exact div_self hq0 }
    have hent := entropy2_le_logb2_card Qsub
    have hcard : (Fintype.card {a : α // a ∈ S} : ℝ) = (S.card : ℝ) := by
      rw [Fintype.card_coe]
    rw [hcard] at hent
    have hent_eq : qS * entropy2 Qsub =
        (∑ a ∈ S, -(Q.p a * Real.logb 2 (Q.p a))) + qS * Real.logb 2 qS := by
      unfold entropy2
      dsimp only [Qsub]
      rw [Finset.univ_eq_attach, Finset.mul_sum]
      have hterm : (∑ x ∈ S.attach, qS * -(Q.p x.1 / qS * Real.logb 2 (Q.p x.1 / qS))) =
          ∑ x ∈ S.attach, (-(Q.p x.1 * Real.logb 2 (Q.p x.1)) + Q.p x.1 * Real.logb 2 qS) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rcases (Q.nonneg x.1).eq_or_lt with hz | hp
        · simp [← hz]
        · rw [Real.logb_div hp.ne' hq0]
          field_simp [hq0]
          ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_attach S (fun a => -(Q.p a * Real.logb 2 (Q.p a))),
        Finset.sum_attach S (fun a => Q.p a * Real.logb 2 qS), ← Finset.sum_mul]
    have hmul := mul_le_mul_of_nonneg_left hent hq_pos.le
    linarith

/-- Binary partition entropy bound (`H_2(Q) ≤ 1 + q_1 * log_2 |S_1| + q_0 * log_2 |S_0|`). -/
private theorem entropy2_le_one_add_split {α : Type*} [Fintype α] [DecidableEq α]
    (Q : ProbDist α) (P : α → Bool) :
    let S1 := Finset.univ.filter fun a => P a = true
    let S0 := Finset.univ.filter fun a => P a = false
    let q1 := ∑ a ∈ S1, Q.p a
    let q0 := ∑ a ∈ S0, Q.p a
    entropy2 Q ≤ 1 + q1 * Real.logb 2 (S1.card : ℝ) + q0 * Real.logb 2 (S0.card : ℝ) := by
  intro S1 S0 q1 q0
  have hpart : S1 ∪ S0 = Finset.univ ∧ Disjoint S1 S0 := by
    refine ⟨?_, ?_⟩
    · ext a; simp [S1, S0]
    · rw [Finset.disjoint_filter]; intro a _ h1 h0; simp [h1] at h0
  have hq_sum : q1 + q0 = 1 := by
    dsimp only [q1, q0]
    rw [← Finset.sum_union hpart.2, hpart.1]
    exact Q.sum_one
  have hq1_nn : 0 ≤ q1 := Finset.sum_nonneg fun a _ => Q.nonneg a
  have hq0_nn : 0 ≤ q0 := Finset.sum_nonneg fun a _ => Q.nonneg a
  let Bdist : ProbDist Bool :=
    { p := fun b => if b then q1 else q0
      nonneg := fun b => by cases b <;> simp [hq1_nn, hq0_nn]
      sum_one := by simp [Fintype.sum_bool, hq_sum] }
  have hB_le1 : entropy2 Bdist ≤ 1 := by
    have h := entropy2_le_logb2_card Bdist
    simpa [Fintype.card_bool, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hB_eq : entropy2 Bdist = -(q1 * Real.logb 2 q1) + -(q0 * Real.logb 2 q0) := by
    unfold entropy2
    simp [Fintype.sum_bool, Bdist]
    ring
  have hent_split : entropy2 Q =
      (∑ a ∈ S1, -(Q.p a * Real.logb 2 (Q.p a))) +
      (∑ a ∈ S0, -(Q.p a * Real.logb 2 (Q.p a))) := by
    unfold entropy2
    rw [← Finset.sum_union hpart.2, hpart.1]
  have hs1 := sum_negMulLogb_le_subset Q S1
  have hs0 := sum_negMulLogb_le_subset Q S0
  linarith

/-- Constant `CutQueryTree` returning `out` after `d` dummy queries (witnesses `Nonempty`). -/
private def constCutQueryTree {n : ℕ} {F α : Type} (out : α) : (d : ℕ) → CutQueryTree n F α d
  | 0 => .leaf out
  | d + 1 => .branch ∅ fun _ => constCutQueryTree out d

/-- **Theorem B.1 (`thmB1_rand_above_half_cut_find_lb`, `App B`):**
for `1 / 2 < c`, `0 < p ≤ 1`, `0 < ε` with `ε^2 < (2c - 1) / (8c + 36)`, and `n ≥ 2`, any
randomized `q`-query algorithm `D : CutRandTree n ℝ (Finset (Fin n)) q` finding a `c`-approximate
max cut on every `bipartiteCutGraph (cutOfBoolVec A)` with probability at least `p` must satisfy
`n * p * ε^2 * Real.logb 2 (Real.exp 1) - 2 * p - 1 ≤ 4 * q * Real.logb 2 n`
(yielding `q ≥ (n / log_2 n) * (p * ε^2 * log_2 e / 4 - o(1))` and hence `Ω(n / log n)`). -/
theorem thmB1_rand_above_half_cut_find_lb {n q : ℕ} (hn : 2 ≤ n) {c p ε : ℝ}
    (hc : 1 / 2 < c) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε0 : 0 < ε)
    (hε_sq : ε ^ 2 < (2 * c - 1) / (8 * c + 36))
    (D : CutRandTree n ℝ (Finset (Fin n)) q)
    (hsucc : ∀ A : Fin n → Bool,
      p ≤ D.prob fun T => decide (c * maxCutValue (bipartiteCutGraph (cutOfBoolVec A)) ≤
        cutWeight (bipartiteCutGraph (cutOfBoolVec A)) (T.eval (bipartiteCutGraph (cutOfBoolVec A))))) :
    (n : ℝ) * p * ε ^ 2 * Real.logb 2 (Real.exp 1) - 2 * p - 1 ≤
      4 * (q : ℝ) * Real.logb 2 (n : ℝ) := by
  classical
  have _ := hp1
  let P : ProbDist (Fin n → Bool) := unifProbDist (Fin n → Bool)
  let isSucc : CutQueryTree n ℝ (Finset (Fin n)) q → (Fin n → Bool) → Bool := fun T A =>
    decide (c * maxCutValue (bipartiteCutGraph (cutOfBoolVec A)) ≤
      cutWeight (bipartiteCutGraph (cutOfBoolVec A)) (T.eval (bipartiteCutGraph (cutOfBoolVec A))))
  let succProbDet : CutQueryTree n ℝ (Finset (Fin n)) q → ℝ := fun T =>
    probEvent P (fun A => isSucc T A = true)
  have hex_det : ∃ T : CutQueryTree n ℝ (Finset (Fin n)) q, p ≤ succProbDet T := by
    have : Nonempty (CutQueryTree n ℝ (Finset (Fin n)) q) := ⟨constCutQueryTree ∅ q⟩
    let cost : CutQueryTree n ℝ (Finset (Fin n)) q → (Fin n → Bool) → ℝ := fun T A =>
      if isSucc T A = true then 0 else 1
    have hfin : (Set.range cost).Finite := by
      refine Set.Finite.subset (Set.Finite.pi fun _ => Set.toFinite ({0, 1} : Set ℝ)) ?_
      rintro f ⟨T, rfl⟩ A
      dsimp only [cost]
      split_ifs <;> simp
    have hy := (finite_yao_minimax cost hfin (1 - p)).mp ?_ (InputDist.uniform (Fin n → Bool))
    · obtain ⟨T, hT⟩ := hy
      refine ⟨T, ?_⟩
      have hcost_eq : (InputDist.uniform (Fin n → Bool)).expect (fun A => cost T A) =
          1 - succProbDet T := by
        have hP_unif : ∀ A : Fin n → Bool,
            P.p A = (Fintype.card (Fin n → Bool) : ℝ)⁻¹ := fun _ => rfl
        have hcost_pt : ∀ A : Fin n → Bool,
            (Fintype.card (Fin n → Bool) : ℝ)⁻¹ * cost T A =
              P.p A - (if isSucc T A = true then P.p A else 0) := by
          intro A
          rw [hP_unif A]
          dsimp only [cost]
          split_ifs <;> ring
        calc (InputDist.uniform (Fin n → Bool)).expect (fun A => cost T A)
            = ∑ A : Fin n → Bool, (Fintype.card (Fin n → Bool) : ℝ)⁻¹ * cost T A := rfl
          _ = ∑ A : Fin n → Bool, (P.p A - if isSucc T A = true then P.p A else 0) :=
              Finset.sum_congr rfl fun A _ => hcost_pt A
          _ = (∑ A : Fin n → Bool, P.p A) -
                ∑ A : Fin n → Bool, if isSucc T A = true then P.p A else 0 :=
              Finset.sum_sub_distrib _ _
          _ = 1 - succProbDet T := by
              rw [P.sum_one]
              rfl
      linarith
    · refine ⟨D, fun A => ?_⟩
      have hcost_D : D.expect (fun T => cost T A) = 1 - D.prob (fun T => isSucc T A) := by
        have haux : ∀ L : List (ℝ × CutQueryTree n ℝ (Finset (Fin n)) q),
            (L.map fun e => e.1 * cost e.2 A).sum =
              (L.map Prod.fst).sum -
                (L.map fun e => e.1 * (if isSucc e.2 A = true then (1 : ℝ) else 0)).sum := by
          intro L
          induction L with
          | nil => simp
          | cons hd tl ih =>
              simp only [List.map_cons, List.sum_cons, ih]
              dsimp only [cost]
              by_cases h : isSucc hd.2 A = true
              · simp [h]
              · simp [h]; ring
        unfold FinDist.expect FinDist.prob
        rw [haux D.entries, D.sum_one]
        rfl
      linarith [hsucc A]
  obtain ⟨T, hT_succ⟩ := hex_det
  by_cases hsmall : (n : ℝ) * ε ^ 2 * Real.logb 2 (Real.exp 1) < 2
  · have hmul : (n : ℝ) * p * ε ^ 2 * Real.logb 2 (Real.exp 1) < 2 * p := by
      nlinarith [show (n : ℝ) * p * ε ^ 2 * Real.logb 2 (Real.exp 1) =
        p * ((n : ℝ) * ε ^ 2 * Real.logb 2 (Real.exp 1)) by ring]
    have hrhs_nn : 0 ≤ 4 * (q : ℝ) * Real.logb 2 (n : ℝ) := by
      have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
      positivity
    linarith
  · have hge2 : 2 ≤ (n : ℝ) * ε ^ 2 * Real.logb 2 (Real.exp 1) := le_of_not_gt hsmall
    let f : (Fin n → Bool) → Finset (Fin n) := fun A => T.eval (bipartiteCutGraph (cutOfBoolVec A))
    let J : ProbDist ((Fin n → Bool) × Finset (Fin n)) :=
      { p := fun AB => if f AB.1 = AB.2 then P.p AB.1 else 0
        nonneg := fun AB => by split_ifs; exact P.nonneg AB.1; exact le_rfl
        sum_one := by
          rw [Fintype.sum_prod_type]
          calc ∑ A : Fin n → Bool, ∑ B : Finset (Fin n), (if f A = B then P.p A else 0)
              = ∑ A : Fin n → Bool, P.p A := by
                refine Finset.sum_congr rfl fun A _ => ?_
                simp
            _ = 1 := P.sum_one }
    have hfst : fstMarginal J = P := by
      ext A
      unfold fstMarginal
      dsimp only [J]
      simp
    have hHA : entropy2 (fstMarginal J) = (n : ℝ) := by
      rw [hfst]
      have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast; rfl
      have hp_unif : ∀ A : Fin n → Bool, P.p A = ((2 : ℝ) ^ n)⁻¹ := fun _ => by
        change (Fintype.card (Fin n → Bool) : ℝ)⁻¹ = ((2 : ℝ) ^ n)⁻¹
        rw [hcard]
      have hsum : entropy2 P =
          ∑ _A : Fin n → Bool, -(((2 : ℝ) ^ n)⁻¹ * Real.logb 2 (((2 : ℝ) ^ n)⁻¹)) := by
        unfold entropy2
        simp_rw [hp_unif]
      rw [hsum]
      calc ∑ _A : Fin n → Bool, -(((2 : ℝ) ^ n)⁻¹ * Real.logb 2 (((2 : ℝ) ^ n)⁻¹))
          = (Fintype.card (Fin n → Bool) : ℝ) *
              (-(((2 : ℝ) ^ n)⁻¹ * Real.logb 2 (((2 : ℝ) ^ n)⁻¹))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (2 : ℝ) ^ n * (-(((2 : ℝ) ^ n)⁻¹ * (-(n : ℝ)))) := by
            rw [hcard, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
        _ = (n : ℝ) := by
            have h2n : ((2 : ℝ) ^ n) ≠ 0 := by positivity
            field_simp [h2n]
    obtain ⟨R, hR_card, hR_mem⟩ := exists_finset_range_eval_bipartite q T
    have hHC : entropy2 (sndMarginal J) ≤ 2 * (q : ℝ) * Real.logb 2 (n : ℝ) := by
      let Q_R : ProbDist {B : Finset (Fin n) // B ∈ R} :=
        { p := fun B => (sndMarginal J).p B.1
          nonneg := fun B => (sndMarginal J).nonneg B.1
          sum_one := by
            rw [Finset.univ_eq_attach]
            have hsum_R : ∑ B ∈ R, (sndMarginal J).p B = ∑ B : Finset (Fin n), (sndMarginal J).p B := by
              refine Finset.sum_subset (Finset.subset_univ R) fun B _ hBnotR => ?_
              unfold sndMarginal
              dsimp only [J]
              refine Finset.sum_eq_zero fun A _ => ?_
              have hne : f A ≠ B := fun heq => hBnotR (heq ▸ hR_mem (cutOfBoolVec A))
              simp [hne]
            rw [Finset.sum_attach R (fun B => (sndMarginal J).p B), hsum_R, (sndMarginal J).sum_one] }
      have hHQ_eq : entropy2 (sndMarginal J) = entropy2 Q_R := by
        unfold entropy2
        rw [Finset.univ_eq_attach, Finset.sum_attach R (fun B => -((sndMarginal J).p B *
          Real.logb 2 ((sndMarginal J).p B)))]
        refine (Finset.sum_subset (Finset.subset_univ R) fun B _ hBnotR => ?_).symm
        have h0 : (sndMarginal J).p B = 0 := by
          unfold sndMarginal; dsimp only [J]
          refine Finset.sum_eq_zero fun A _ => ?_
          have hne : f A ≠ B := fun heq => hBnotR (heq ▸ hR_mem (cutOfBoolVec A))
          simp [hne]
        simp [h0]
      have hcard_R : (R.card : ℝ) ≤ (n : ℝ) ^ (2 * q) := by
        have hch_le : Nat.choose n 2 + 1 ≤ n ^ 2 := by
          have hdvd : 2 ∣ n * (n - 1) := by
            rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
            · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
            · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
          have hch : 2 * Nat.choose n 2 = n * (n - 1) := by
            rw [Nat.choose_two_right, Nat.mul_div_cancel' hdvd]
          rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
          have hch' : 2 * Nat.choose (2 + k) 2 = (2 + k) * (1 + k) := by
            simpa [Nat.add_sub_cancel_left] using hch
          nlinarith
        have hpow_le : (Nat.choose n 2 + 1) ^ q ≤ (n ^ 2) ^ q :=
          Nat.pow_le_pow_left hch_le q
        have htot : R.card ≤ n ^ (2 * q) := by
          calc R.card ≤ (Nat.choose n 2 + 1) ^ q := hR_card
            _ ≤ (n ^ 2) ^ q := hpow_le
            _ = n ^ (2 * q) := by rw [← pow_mul]
        exact_mod_cast htot
      have hR_pos : 0 < R.card := Finset.card_pos.mpr ⟨f (fun _ => false), hR_mem _⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hent_le := entropy2_le_logb2_card Q_R
      rw [Fintype.card_coe] at hent_le
      calc entropy2 (sndMarginal J) = entropy2 Q_R := hHQ_eq
        _ ≤ Real.logb 2 (R.card : ℝ) := hent_le
        _ ≤ Real.logb 2 ((n : ℝ) ^ (2 * q)) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hR_pos) hcard_R
        _ = 2 * (q : ℝ) * Real.logb 2 (n : ℝ) := by
            rw [Real.logb_pow]; push_cast; ring
    have hH_cond_lb : (n : ℝ) - 2 * (q : ℝ) * Real.logb 2 (n : ℝ) ≤ condEntropy2 J := by
      have h1 := mutualInfo2_eq_entropy2_sub_condEntropy2 J
      have h2 := mutualInfo2_le_entropy2_snd J
      linarith
    have hH_cond_ub : condEntropy2 J ≤
        (n : ℝ) * (1 - p * ε ^ 2 * Real.logb 2 (Real.exp 1)) + 2 * p + 1 := by
      rw [condEntropy2_eq_expect]
      let gB : Finset (Fin n) → (Fin n → Bool) → Bool := fun B A =>
        decide (c * maxCutValue (bipartiteCutGraph (cutOfBoolVec A)) ≤
          cutWeight (bipartiteCutGraph (cutOfBoolVec A)) B)
      let qB : Finset (Fin n) → ℝ := fun B =>
        ∑ A ∈ Finset.univ.filter (fun A => gB B A = true), (condFst J B).p A
      have hfiber_ub : ∀ B : Finset (Fin n), 0 < (sndMarginal J).p B →
          entropy2 (condFst J B) ≤
            1 + qB B * ((n : ℝ) + 2 - ε ^ 2 * Real.logb 2 (Real.exp 1) * (n : ℝ)) +
              (1 - qB B) * (n : ℝ) := by
        intro B hB_pos
        let Q := condFst J B
        have hsplit := entropy2_le_one_add_split Q (gB B)
        let S1 := Finset.univ.filter fun A : Fin n → Bool => gB B A = true
        let S0 := Finset.univ.filter fun A : Fin n → Bool => gB B A = false
        have hq0_eq : (∑ A ∈ S0, Q.p A) = 1 - qB B := by
          have hdisj : Disjoint S1 S0 := by
            rw [Finset.disjoint_filter]; intro A _ h1 h0; simp [h1] at h0
          have hunion : S1 ∪ S0 = Finset.univ := by
            ext A; simp [S1, S0]
          have hsum := Q.sum_one
          rw [← hunion, Finset.sum_union hdisj] at hsum
          dsimp only [qB]
          linarith
        have hq1_nn : 0 ≤ qB B := Finset.sum_nonneg fun A _ => Q.nonneg A
        have hq0_nn : 0 ≤ 1 - qB B := hq0_eq ▸ Finset.sum_nonneg fun A _ => Q.nonneg A
        have hS0_le : (∑ A ∈ S0, Q.p A) * Real.logb 2 (S0.card : ℝ) ≤ (1 - qB B) * (n : ℝ) := by
          rw [hq0_eq]
          by_cases hS0_empty : S0.card = 0
          · rw [hS0_empty]; simp; positivity
          · have hS0_pos : 0 < S0.card := Nat.pos_of_ne_zero hS0_empty
            have hle_2n : (S0.card : ℝ) ≤ (2 : ℝ) ^ n := by
              have h1 : S0.card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ S0
              rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
              exact_mod_cast h1
            have hlog_le : Real.logb 2 (S0.card : ℝ) ≤ (n : ℝ) := by
              calc Real.logb 2 (S0.card : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ n) :=
                    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hS0_pos) hle_2n
                _ = (n : ℝ) := by
                    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
            exact mul_le_mul_of_nonneg_left hlog_le hq0_nn
        have hS1_le : qB B * Real.logb 2 (S1.card : ℝ) ≤
            qB B * ((n : ℝ) + 2 - ε ^ 2 * Real.logb 2 (Real.exp 1) * (n : ℝ)) := by
          by_cases hS1_empty : S1.card = 0
          · rw [hS1_empty]; simp
            have hpos_rhs : 0 ≤ (n : ℝ) + 2 - ε ^ 2 * Real.logb 2 (Real.exp 1) * (n : ℝ) := by
              have hlog2e_le : Real.logb 2 (Real.exp 1) ≤ 2 := by
                rw [Real.logb, Real.log_exp]
                have h2 : Real.exp 1 < (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
                have hl : Real.log (Real.exp 1) ≤ Real.log ((2 : ℝ) ^ 2) :=
                  Real.log_le_log (Real.exp_pos _) h2.le
                rw [Real.log_exp, Real.log_pow] at hl
                norm_num at hl
                have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
                exact (div_le_iff₀ hlog2_pos).mpr (by linarith)
              have hε_lt_half : ε ^ 2 < 1 / 2 := by
                have h1 := (lt_div_iff₀ (by linarith : 0 < 8 * c + 36)).mp hε_sq
                nlinarith
              have hlog2e_nn : 0 ≤ Real.logb 2 (Real.exp 1) :=
                Real.logb_nonneg (by norm_num) (Real.one_le_exp (by norm_num))
              have hprod_le : ε ^ 2 * Real.logb 2 (Real.exp 1) ≤ 1 := by
                nlinarith [sq_nonneg ε]
              nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
            exact mul_nonneg hq1_nn hpos_rhs
          · have hS1_pos : 0 < S1.card := Nat.pos_of_ne_zero hS1_empty
            have hS1_eq : S1 = Finset.univ.filter (fun p : Fin n → Bool =>
                c * maxCutValue (bipartiteCutGraph (cutOfBoolVec p)) ≤
                  cutWeight (bipartiteCutGraph (cutOfBoolVec p)) B) := by
              ext p; simp [S1, gB]
            have hcorB3 := corB3_good_sets_card_bound B hc hε0 hε_sq
            rw [← hS1_eq] at hcorB3
            have hlog_b3 : Real.logb 2 (S1.card : ℝ) ≤
                (n : ℝ) + 2 - ε ^ 2 * Real.logb 2 (Real.exp 1) * (n : ℝ) := by
              have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
                (by exact_mod_cast hS1_pos) hcorB3
              have hrhs_eq : Real.logb 2 ((2 ^ n : ℝ) * (4 * Real.exp (-ε ^ 2 * (n : ℝ)))) =
                  (n : ℝ) + 2 - ε ^ 2 * Real.logb 2 (Real.exp 1) * (n : ℝ) := by
                have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
                have hexp_pos : 0 < Real.exp (-ε ^ 2 * (n : ℝ)) := Real.exp_pos _
                rw [Real.logb_mul h2n (by positivity),
                  Real.logb_mul (by norm_num : (4 : ℝ) ≠ 0) hexp_pos.ne',
                  Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
                  show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.logb_pow,
                  Real.logb_self_eq_one (by norm_num), mul_one,
                  Real.logb, Real.logb, Real.log_exp, Real.log_exp]
                ring
              linarith
            exact mul_le_mul_of_nonneg_left hlog_b3 hq1_nn
        linarith
      have hsucc_sum : p ≤ ∑ B : Finset (Fin n), (sndMarginal J).p B * qB B := by
        have hcond_eq : ∀ B : Finset (Fin n), (sndMarginal J).p B * qB B =
            ∑ A ∈ Finset.univ.filter (fun A => gB B A = true), J.p (A, B) := by
          intro B
          dsimp only [qB]
          rw [Finset.mul_sum]
          by_cases hB : 0 < (sndMarginal J).p B
          · refine Finset.sum_congr rfl fun A _ => ?_
            simp only [condFst, hB, ↓reduceDIte]
            field_simp [hB.ne']
          · have hB0 : (sndMarginal J).p B = 0 :=
              le_antisymm (le_of_not_gt hB) ((sndMarginal J).nonneg B)
            simp only [hB0, zero_mul, Finset.sum_const_zero]
            symm
            refine Finset.sum_eq_zero fun A _ => ?_
            exact le_antisymm (hB0 ▸ le_sndMarginal J A B) (J.nonneg (A, B))
        simp_rw [hcond_eq]
        have hreord :
            (∑ B : Finset (Fin n), ∑ A ∈ Finset.univ.filter (fun A => gB B A = true), J.p (A, B)) =
            ∑ A : Fin n → Bool, if isSucc T A = true then P.p A else 0 := by
          calc (∑ B : Finset (Fin n), ∑ A ∈ Finset.univ.filter (fun A => gB B A = true), J.p (A, B))
              = ∑ B : Finset (Fin n), ∑ A : Fin n → Bool,
                  if gB B A = true then J.p (A, B) else 0 := by
                  refine Finset.sum_congr rfl fun B _ => Finset.sum_filter _ _
            _ = ∑ A : Fin n → Bool, ∑ B : Finset (Fin n),
                  if gB B A = true then J.p (A, B) else 0 := Finset.sum_comm
            _ = ∑ A : Fin n → Bool, if isSucc T A = true then P.p A else 0 := by
                  refine Finset.sum_congr rfl fun A _ => ?_
                  rw [Finset.sum_eq_single (f A)]
                  · dsimp only [J, isSucc, gB, f]
                    simp
                  · intro B _ hne
                    dsimp only [J]
                    simp [hne.symm]
                  · intro hnot
                    exact absurd (Finset.mem_univ (f A)) hnot
        rw [hreord]
        exact hT_succ
      let q_tot : ℝ := ∑ B : Finset (Fin n), (sndMarginal J).p B * qB B
      calc ∑ B : Finset (Fin n), (sndMarginal J).p B * entropy2 (condFst J B)
          ≤ ∑ B : Finset (Fin n), (sndMarginal J).p B *
              (1 + qB B * ((n : ℝ) + 2 - ε ^ 2 * Real.logb 2 (Real.exp 1) * (n : ℝ)) +
                (1 - qB B) * (n : ℝ)) := by
            refine Finset.sum_le_sum fun B _ => ?_
            rcases ((sndMarginal J).nonneg B).eq_or_lt with hB0 | hB_pos
            · simp [← hB0]
            · exact mul_le_mul_of_nonneg_left (hfiber_ub B hB_pos) hB_pos.le
        _ = ∑ B : Finset (Fin n),
              ((sndMarginal J).p B * ((n : ℝ) + 1) +
               ((sndMarginal J).p B * qB B) * (2 - ε ^ 2 * Real.logb 2 (Real.exp 1) * (n : ℝ))) := by
            refine Finset.sum_congr rfl fun B _ => by ring
        _ = (∑ B : Finset (Fin n), (sndMarginal J).p B) * ((n : ℝ) + 1) +
              q_tot * (2 - ε ^ 2 * Real.logb 2 (Real.exp 1) * (n : ℝ)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
        _ = (n : ℝ) + 1 + q_tot * (2 - ε ^ 2 * Real.logb 2 (Real.exp 1) * (n : ℝ)) := by
            rw [(sndMarginal J).sum_one, one_mul]
        _ ≤ (n : ℝ) + 1 + p * (2 - ε ^ 2 * Real.logb 2 (Real.exp 1) * (n : ℝ)) := by
            have hneg_slope : 2 - ε ^ 2 * Real.logb 2 (Real.exp 1) * (n : ℝ) ≤ 0 := by linarith
            nlinarith
        _ = (n : ℝ) * (1 - p * ε ^ 2 * Real.logb 2 (Real.exp 1)) + 2 * p + 1 := by ring
    have hqlog_nn : 0 ≤ (q : ℝ) * Real.logb 2 (n : ℝ) :=
      mul_nonneg (Nat.cast_nonneg q)
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n)))
    linarith

end RandomizedAboveHalf

/-! ## Section 3: `Type 0` Linear-Query Bridge (`LLSZ21`) -/

section LLSZ21Bridge

/-- Compile a `CutQueryTree n ℝ α d` into a `ClockedLinQueryTree n ℝ α d` by mapping every cut
query `S` to the edge-slot indicator vector `cutSlotVec S`. -/
noncomputable def cutTreeToClockedLinQueryTree {n : ℕ} {α : Type} :
    {d : ℕ} → CutQueryTree n ℝ α d → ClockedLinQueryTree n ℝ α d
  | 0, .leaf out => .leaf out
  | _ + 1, .branch S next =>
      .branch (cutSlotVec S) fun val => cutTreeToClockedLinQueryTree (next val)

/-- Semantic preservation for `cutTreeToClockedLinQueryTree`: evaluating the compiled linear
query tree on `G.w` agrees identically with `T.eval G`. -/
@[simp] theorem eval_cutTreeToClockedLinQueryTree {n : ℕ} {α : Type} :
    ∀ {d : ℕ} (T : CutQueryTree n ℝ α d) (G : WeightedGraph n ℝ),
      (cutTreeToClockedLinQueryTree T).eval G.w = T.eval G
  | 0, .leaf _, _ => rfl
  | _ + 1, .branch S next, G => by
      change (cutTreeToClockedLinQueryTree (next (slotDot (cutSlotVec S) G.w))).eval G.w =
        (next (cutWeight G S)).eval G
      rw [← cutWeight_eq_slotDot_cutSlotVec G S]
      exact eval_cutTreeToClockedLinQueryTree (next (cutWeight G S)) G

/-- **LLSZ21 Clocked Linear-Query Bridge (`thm31_clockedLinQuery_bridge`):**
any cut-query-simulated `ClockedLinQueryTree n ℝ ℝ q` (of the form `cutTreeToClockedLinQueryTree T`)
achieving a `c`-approximation in the `(1/2 + ε)` regime (`c > 1 / (1 + ε^2)`) requires
more than `α * n` queries for all `n ≥ N₀`. -/
theorem thm31_clockedLinQuery_bridge {c ε α : ℝ} (hc_gt : 1 / (1 + ε ^ 2) < c) (hc1 : c < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hα : α < (1 - ε) ^ 3 / (108 * (1 + ε))) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (n q : ℕ), N₀ ≤ n → (q : ℝ) ≤ α * (n : ℝ) →
      ∀ T : CutQueryTree n ℝ ℝ q,
        ¬ ∀ G : WeightedGraph n ℝ,
          IsApproxCutVal c (maxCutValue G) ((cutTreeToClockedLinQueryTree T).eval G.w) := by
  obtain ⟨N₀, hN2, hlb⟩ := thm31_det_above_half_query_lb hc_gt hc1 hε0 hε1 hα
  refine ⟨N₀, hN2, fun n q hn hq T hlin => ?_⟩
  apply hlb n q hn hq T
  intro G
  simpa only [eval_cutTreeToClockedLinQueryTree] using hlin G

end LLSZ21Bridge

end PNP.PRW24MaxCutPhaseTransitionTheorem

