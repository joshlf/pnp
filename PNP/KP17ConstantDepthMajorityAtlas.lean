/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KP17MajorityFormulaPrelimsCore
import PNP.KP17HypergeometricBoundsCore
import PNP.KP17DepthTwoMajorityBoundsCore
import PNP.KP17DepthTwoRandomizedBoundsCore
import PNP.KP17DepthThreeRandomAndUBCore
import PNP.KP17DepthThreeWalkTheorem
import PNP.IK10MomentMethodChernoffCore
import PNP.CSS16Depth2AndABFRCore
import PNP.Boppana86ThresholdCollapseCore
import PNP.Allender89Depth3ThresholdCollapseCore
import PNP.WeightedVsMajorityThresholdGHR92Atlas
import PNP.RS17MonotoneApproxMajCircuitCore
import PNP.AC0AverageSensitivityBoppana97Atlas
import PNP.CSS16ThresholdCircuitWireLBAtlas
import PNP.HeytingFPBinaryBridge
import PNP.GrandBarrierSynthesis
import PNP.OptimalProofSystems

/-!
# KP17 Atlas: Computing Majority by Constant Depth Majority Circuits with Low Fan-in Gates

Capstone synthesis of Alexander S. Kulikov and Vladimir V. Podolskii, *Computing Majority by
Constant Depth Majority Circuits with Low Fan-in Gates*, *34th Symposium on Theoretical Aspects
of Computer Science (STACS 2017)*, LIPIcs Vol. 66, pp. 49:1–49:14
(`https://doi.org/10.4230/LIPIcs.STACS.2017.49`; *ECCC TR16-158*,
`https://eccc.weizmann.ac.il/report/2016/158/`; *Theory of Computing Systems* 63(5):956–986,
2019, `https://doi.org/10.1007/s00224-018-9900-3`), covering Section 4.1 (`§4.1` majority gate
fan-in tradeoffs) with zero custom axioms and **zero direct `import Mathlib` statements** in this
atlas module:

1. **Pillar 1 — Concentration & Hypergeometric Combinatorics (`KP17MajorityFormulaPrelimsCore`,
   `KP17HypergeometricBoundsCore`):**
   - `Lemma 1` Hoeffding–Chernoff concentration over `{0, 1}^n` and hypergeometric permutations
     (`lemma1_unifAssign_two_sided`, `lemma1_hypergeom_two_sided`).
   - `[KP17-E7]` Repaired `Lemma 2` (`n^{-2 c^2}` exponent and non-asymptotic Stirling bounds
     `exp(5/6)(n/e)^n √n ≤ n! ≤ e(n/e)^n √n` via MVT), Robbins-free `Lemma 3`, LYM inequality &
     antichain hypergeometric bound (`Lemma 4`), and multiplicative tail (`Lemma 5`).
2. **Pillar 2 — Correlated & Randomized Depth-2 Majority Tradeoffs (`KP17DepthTwoMajorityBoundsCore`,
   `KP17DepthTwoRandomizedBoundsCore`):**
   - `Theorem 6` (`k ≤ O_ε(√n)` correlated upper bound with inline equal-size involution proof of
     `[17, Cor 2.3]`) and `[KP17-E4]` repaired `Theorem 7` (`k ≥ Ω_ε(√n)` lower bound for
     `0 < ε ≤ 1 / 3`).
   - `Lemma 8` (`mintermFinset` / `maxtermFinset` worst-case vs randomized equivalence) and
     `[KP17-E5, E6]` repaired `Theorem 9` (`k ≤ O_d(n^{2/3} √(log n))` randomized upper bound
     using `[q - h + 1 .. q + h]` (`2 h` gates/block) and hypergeometric Chernoff tails).
3. **Pillar 3 — Randomized LB, `k = n - 2` Obstruction, & Deterministic Depth-3 Upper Bound
   (`KP17DepthThreeRandomAndUBCore`):**
   - `Theorem 10` (`k ≥ (1/1000) n^{2/3}` randomized depth-2 lower bound via inline Parseval +
     Cauchy–Schwarz `[15, Thm 2.33]` `[KP17-E7]`), `Lemma 11` (`k = n - 2` standard-majority
     impossibility for odd `n`), and `[KP17-E1]` repaired `Theorem 12` (`k ≤ 8 n^{2/3}` exact
     deterministic depth-3 circuit via `[Q_col - b + 1 .. Q_col + b]`, `2 b` gates/column).
4. **Pillar 4 — Adversarial Random-Walk Deterministic Depth-2 Lower Bounds
   (`KP17DepthThreeWalkTheorem`):**
   - `[KP17-E3]` Two-stage subcube normalization (`n' ≥ 96 n / 100`, `c' ∈ [47/100, 25/48]`,
     `|Z| ≥ 23 n' / 48 > 45 n' / 100`, `s k ≤ 9 n' / 40`), Case 1 hypergeometric non-termination,
     `[KP17-E2]` Case 2.2 zero-coupling supermartingale (`n^{6ε}` in `(6)`, `n^{9ε}` via `(4)`),
     Case 2.1 antichain expectation contradiction, `Theorem 14` (`k^{10} W^3 log^2 n ≥ c n^7`),
     `Theorem 13` (`k^{19} log^2 n ≥ c n^{13}`), and `Corollary 15` (`k^{10} log^2 n ≥ c n^7`).
5. **Finite `decide` Witnesses, Cross-Module Bridges, & Isolated Barrier Capstone
   (`Sections 2–4`):**
   - Exact `decide`-verified `MajDepth2 n (n - 2)` SAT-solver circuits for `n = 7, 9, 11`
     (`TR16-158 §3`), plus `decide` checks refuting `[KP17-E1]` (`11,440` vs `0` errors at `n = 16`),
     `[KP17-E5]` (`48` in-band errors at `n = 8`), and verifying `[KP17-E2, E3, E4]` arithmetic.
   - Live bridges into `IK10`, `CSS16`/`ABFR94`, `Boppana86`, `Allender89`, `GHR92`, `RS17`,
     `Boppana97`, `HeytingFPBinaryBridge` (`Type 0` clocked bridge), and `GrandBarrierSynthesis`,
     with Peano consistency isolated strictly to `kp17_peano_consistent_grand_capstone`.

## References

- Alexander S. Kulikov and Vladimir V. Podolskii (2017), *Computing Majority by Constant Depth
  Majority Circuits with Low Fan-in Gates*, *STACS 2017*, LIPIcs Vol. 66, pp. 49:1–49:14
  (`https://doi.org/10.4230/LIPIcs.STACS.2017.49`; *ECCC TR16-158*,
  `https://eccc.weizmann.ac.il/report/2016/158/`; *ToCS* 2019,
  `https://doi.org/10.1007/s00224-018-9900-3`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KP17ConstantDepthMajorityAtlas

open PNP.KP17MajorityFormulaPrelimsCore
open PNP.KP17HypergeometricBoundsCore
open PNP.KP17DepthTwoMajorityBoundsCore
open PNP.KP17DepthTwoRandomizedBoundsCore
open PNP.KP17DepthThreeRandomAndUBCore
open PNP.KP17DepthThreeWalkTheorem

/-! ## Section 1: Four Pillars & Master KP17 Constant-Depth Majority Package -/

/-- **KP17 Pillar 1 (`kp17_pillar1_hypergeom_concentration`):**
Uniform and permutation Hoeffding bounds (`Lemma 1`), repaired `[KP17-E7]` Stirling bounds and
shifted binomial inequalities (`Lemma 2`), Robbins-free hypergeometric bounds (`Lemma 3`), LYM and
antichain hypergeometric projection bound (`Lemma 4`), and multiplicative hypergeometric tail
(`Lemma 5`). -/
theorem kp17_pillar1_hypergeom_concentration :
    (type_of% @lemma1_unifAssign_two_sided) ∧
    (type_of% @lemma1_hypergeom_two_sided) ∧
    (type_of% @stirling_lower_bound) ∧
    (type_of% @stirling_upper_bound) ∧
    (type_of% @lemma2_central_binom_le) ∧
    (type_of% @lemma2_central_binom_ge) ∧
    (type_of% @lemma2_choose_le_central_mul_exp) ∧
    (type_of% @lemma2_choose_shifted_log_bound) ∧
    (type_of% @lemma3_hypergeom_le) ∧
    (type_of% @lemma3_hypergeom_ge) ∧
    (type_of% @lym_inequality_on) ∧
    (type_of% @lemma4_antichain_hypergeom_le) ∧
    (type_of% @lemma5_hypergeom_tail_le) :=
  ⟨@lemma1_unifAssign_two_sided,
   @lemma1_hypergeom_two_sided,
   @stirling_lower_bound,
   @stirling_upper_bound,
   @lemma2_central_binom_le,
   @lemma2_central_binom_ge,
   @lemma2_choose_le_central_mul_exp,
   @lemma2_choose_shifted_log_bound,
   @lemma3_hypergeom_le,
   @lemma3_hypergeom_ge,
   @lym_inequality_on,
   @lemma4_antichain_hypergeom_le,
   @lemma5_hypergeom_tail_le⟩

/-- **KP17 Pillar 2 (`kp17_pillar2_depth2_corr_and_rand_ub`):**
`Theorem 6` (`O_ε(√n)` correlated depth-2 upper bound via inline `[17, Cor 2.3]`), repaired
`Theorem 7` (`Ω_ε(√n)` correlated lower bound `[KP17-E4]`), `Lemma 8` minterm/maxterm reduction,
repaired block-window `blockMajDepth2` `[KP17-E5]`, and `Theorem 9` randomized depth-2 upper
bound `[KP17-E5, E6]`. -/
theorem kp17_pillar2_depth2_corr_and_rand_ub :
    (type_of% @theorem6_majDepth2_corr_ub) ∧
    (type_of% @theorem7_majDepth2_corr_lb) ∧
    (type_of% @theorem7_majDepth2_corr_lb_pos) ∧
    (type_of% @lemma8_rand_to_det_min_max) ∧
    (type_of% @lemma8_det_sep_to_rand) ∧
    (type_of% @lemma8_det_to_rand_odd) ∧
    (type_of% @blockMajDepth2_eval_eq_of_blocks_in_window) ∧
    (type_of% @theorem9_majDepth2_rand_ub) ∧
    (type_of% @theorem9_majDepth2_rand_ub_all_n) :=
  ⟨@theorem6_majDepth2_corr_ub,
   @theorem7_majDepth2_corr_lb,
   @theorem7_majDepth2_corr_lb_pos,
   @lemma8_rand_to_det_min_max,
   @lemma8_det_sep_to_rand,
   @lemma8_det_to_rand_odd,
   @blockMajDepth2_eval_eq_of_blocks_in_window,
   @theorem9_majDepth2_rand_ub,
   @theorem9_majDepth2_rand_ub_all_n⟩

/-- **KP17 Pillar 3 (`kp17_pillar3_rand_lb_std_obstruction_det_depth3`):**
`Theorem 10` (`n^{2/3}` randomized depth-2 lower bound with inline `[15, Thm 2.33]` Parseval
total-influence bound `[KP17-E7]`), `Lemma 11` (`k = n - 2` standard-majority impossibility for
odd `n`), and repaired `Theorem 12` (`≤ 8 n^{2/3}` deterministic depth-3 upper bound
`[KP17-E1]`). -/
theorem kp17_pillar3_rand_lb_std_obstruction_det_depth3 :
    (type_of% @theorem10_majDepth2_min_max_lb) ∧
    (type_of% @theorem10_majDepth2_rand_lb) ∧
    (type_of% @lemma11_odd_no_std_maj2) ∧
    (type_of% @theorem12_majDepth3_det_ub) :=
  ⟨@theorem10_majDepth2_min_max_lb,
   @theorem10_majDepth2_rand_lb,
   @lemma11_odd_no_std_maj2,
   @theorem12_majDepth3_det_ub⟩

/-- **KP17 Pillar 4 (`kp17_pillar4_det_depth2_walk_lower_bounds`):**
Normalized formula & `[KP17-E3]` zero-pool invariants, Case 1 hypergeometric non-termination,
`[KP17-E2]` Case 2.2 supermartingale hitting probability, Case 2.1 antichain expectation
contradiction, `Theorem 14` (`k^{10} W^3 log^2 n ≥ c n^7`), `Theorem 13`
(`k^{19} log^2 n ≥ c n^{13}`), and `Corollary 15` (`k^{10} log^2 n ≥ c n^7`), in both
polynomial and `rpow` forms. -/
theorem kp17_pillar4_det_depth2_walk_lower_bounds :
    (type_of% @normalized_zero_pool_ge) ∧
    (type_of% @case1_no_early_stop) ∧
    (type_of% @walkHitProb_lt_inv_two_k) ∧
    (type_of% @case2_goodWalk_gate_count) ∧
    (type_of% @walk_antichain_expectation_lb) ∧
    (type_of% @theorem14_majDepth2_boundedWeight_lb) ∧
    (type_of% @theorem14_majDepth2_boundedWeight_rpow_lb) ∧
    (type_of% @theorem13_majDepth2_det_lb) ∧
    (type_of% @theorem13_majDepth2_det_rpow_lb) ∧
    (type_of% @corollary15_majDepth2_unweighted_lb) ∧
    (type_of% @corollary15_majDepth2_unweighted_rpow_lb) :=
  ⟨@normalized_zero_pool_ge,
   @case1_no_early_stop,
   @walkHitProb_lt_inv_two_k,
   @case2_goodWalk_gate_count,
   @walk_antichain_expectation_lb,
   @theorem14_majDepth2_boundedWeight_lb,
   @theorem14_majDepth2_boundedWeight_rpow_lb,
   @theorem13_majDepth2_det_lb,
   @theorem13_majDepth2_det_rpow_lb,
   @corollary15_majDepth2_unweighted_lb,
   @corollary15_majDepth2_unweighted_rpow_lb⟩

/-- **Flagship KP17 Headline Projection (`kp17_flagship_majority_depth_headline`):**
Flat conjunction of the seven main Kulikov–Podolskii theorems (`Theorems 6, 7, 9, 10, 12, 13, 14`,
`Lemma 11`, and `Corollary 15`). -/
theorem kp17_flagship_majority_depth_headline :
    (type_of% @theorem6_majDepth2_corr_ub) ∧
    (type_of% @theorem7_majDepth2_corr_lb) ∧
    (type_of% @theorem9_majDepth2_rand_ub) ∧
    (type_of% @theorem10_majDepth2_rand_lb) ∧
    (type_of% @lemma11_odd_no_std_maj2) ∧
    (type_of% @theorem12_majDepth3_det_ub) ∧
    (type_of% @theorem13_majDepth2_det_rpow_lb) ∧
    (type_of% @theorem14_majDepth2_boundedWeight_rpow_lb) ∧
    (type_of% @corollary15_majDepth2_unweighted_rpow_lb) :=
  ⟨@theorem6_majDepth2_corr_ub,
   @theorem7_majDepth2_corr_lb,
   @theorem9_majDepth2_rand_ub,
   @theorem10_majDepth2_rand_lb,
   @lemma11_odd_no_std_maj2,
   @theorem12_majDepth3_det_ub,
   @theorem13_majDepth2_det_rpow_lb,
   @theorem14_majDepth2_boundedWeight_rpow_lb,
   @corollary15_majDepth2_unweighted_rpow_lb⟩

/-! ## Section 2: Computable Bitmask Soundness & Finite `decide` Witnesses -/

section BitmaskWitnesses

/-- Canonical `Assign n` decoded from the lowest `n` binary bits of `mask`. -/
def bitmaskAssign (n mask : Nat) : Assign n :=
  fun i => mask.testBit i.val

private def encodeSub {n : Nat} (A : Assign n) (off : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      2 * encodeSub A (off + 1) k +
        if hk : off < n then if A ⟨off, hk⟩ then 1 else 0 else 0

private theorem encodeSub_lt_two_pow {n : Nat} (A : Assign n) (off k : Nat) :
    encodeSub A off k < 2 ^ k := by
  induction k generalizing off with
  | zero => simp [encodeSub]
  | succ k ih =>
      unfold encodeSub
      have hih := ih (off + 1)
      rw [Nat.pow_succ]
      split_ifs <;> omega

private theorem testBit_two_mul_add_bit (x b j : Nat) (hb : b ≤ 1) :
    (2 * x + b).testBit j =
      match j with
      | 0 => decide (b = 1)
      | j' + 1 => x.testBit j' := by
  cases j with
  | zero =>
      rw [Nat.testBit_zero]
      have hm : (2 * x + b) % 2 = b := by omega
      rw [hm]
  | succ j' =>
      rw [Nat.testBit_succ]
      have hd : (2 * x + b) / 2 = x := by omega
      rw [hd]

private theorem encodeSub_testBit {n : Nat} (A : Assign n) (off k j : Nat)
    (hjk : j < k) (hjn : off + j < n) :
    (encodeSub A off k).testBit j = A ⟨off + j, hjn⟩ := by
  induction k generalizing off j with
  | zero => omega
  | succ k ih =>
      unfold encodeSub
      have hb : (if hk : off < n then if A ⟨off, hk⟩ then 1 else 0 else 0) ≤ 1 := by
        split_ifs <;> decide
      rw [testBit_two_mul_add_bit _ _ j hb]
      cases j with
      | zero =>
          have h0 : off < n := by omega
          simp only [h0, ↓reduceDIte]
          have hfin : (⟨off + 0, hjn⟩ : Fin n) = ⟨off, h0⟩ := Fin.ext (Nat.add_zero off)
          rw [hfin]
          cases hA : A ⟨off, h0⟩ <;> simp
      | succ j' =>
          have h1 := ih (off + 1) j' (by omega) (by omega)
          exact h1.trans (by congr 1; exact Fin.ext (by dsimp only; omega))

private theorem exists_mask_bitmaskAssign_eq {n : Nat} (A : Assign n) :
    ∃ m < 2 ^ n, bitmaskAssign n m = A := by
  refine ⟨encodeSub A 0 n, encodeSub_lt_two_pow A 0 n, ?_⟩
  funext i
  unfold bitmaskAssign
  have h1 := encodeSub_testBit A 0 n i.val i.isLt (by omega)
  exact h1.trans (by congr 1; exact Fin.ext (Nat.zero_add i.val))

/-- Counts active `1`-bits of `mask` among indices `0 .. k - 1`. -/
def bmCountBits (mask : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bmCountBits mask k + if mask.testBit k then 1 else 0

private theorem bmCountBits_eq_hammingWeight (k mask : Nat) :
    bmCountBits mask k = hammingWeight (bitmaskAssign k mask) := by
  have hsum : ∀ A : Assign k, hammingWeight A =
      ∑ i : Fin k, if A i then 1 else 0 := by
    intro A
    unfold hammingWeight
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum (bitmaskAssign k mask)]
  unfold bitmaskAssign
  have hgen : ∀ m : Nat, (hm : m ≤ k) →
      bmCountBits mask m = ∑ i : Fin m, if mask.testBit i.val then 1 else 0 := by
    intro m _
    induction m with
    | zero => simp [bmCountBits]
    | succ m ih =>
        rw [Fin.sum_univ_castSucc]
        unfold bmCountBits
        rw [ih (by omega)]
        simp
  exact hgen k (le_refl k)

/-- Bitmask evaluator for a standard unweighted majority gate over index list `ws`. -/
def bmMajList (ws : List Nat) (mask : Nat) : Bool :=
  decide ((ws.length + 1) / 2 ≤ ws.countP fun i => mask.testBit i)

/-- Bitmask evaluator for a depth-2 majority formula given bottom wire lists `bot`. -/
def bmMajDepth2Eval (bot : List (List Nat)) (mask : Nat) : Bool :=
  decide ((bot.length + 1) / 2 ≤ bot.countP fun ws => bmMajList ws mask)

/-- Depth-`d` binary tree exhaustive checker over `m ∈ [0 .. 2^d - 1]`. -/
def checkBits (P : Nat → Bool) (acc : Nat) : Nat → Bool
  | 0 => P acc
  | d + 1 => checkBits P (2 * acc) d && checkBits P (2 * acc + 1) d

private theorem mul_pow_succ_split (acc d : Nat) :
    acc * 2 ^ (d + 1) = (2 * acc) * 2 ^ d := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, ← Nat.mul_assoc, Nat.mul_comm acc 2]

private theorem checkBits_true_iff (P : Nat → Bool) (d acc : Nat) :
    checkBits P acc d = true ↔ ∀ m, m < 2 ^ d → P (acc * 2 ^ d + m) = true := by
  induction d generalizing acc with
  | zero =>
      simp only [checkBits, Nat.pow_zero, Nat.mul_one]
      constructor
      · intro h m hm
        have : m = 0 := by omega
        subst this; exact h
      · intro h; exact h 0 (by omega)
  | succ d ih =>
      unfold checkBits
      rw [Bool.and_eq_true, ih (2 * acc), ih (2 * acc + 1)]
      constructor
      · rintro ⟨h0, h1⟩ m hm
        have hlt2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        by_cases hlt : m < 2 ^ d
        · rw [mul_pow_succ_split]
          exact h0 m hlt
        · have hm2 : m - 2 ^ d < 2 ^ d := by omega
          have heq : acc * 2 ^ (d + 1) + m = (2 * acc + 1) * 2 ^ d + (m - 2 ^ d) := by
            rw [mul_pow_succ_split, Nat.add_mul, Nat.one_mul]; omega
          rw [heq]; exact h1 (m - 2 ^ d) hm2
      · intro h
        refine ⟨fun m hm => ?_, fun m hm => ?_⟩
        · have heq : (2 * acc) * 2 ^ d + m = acc * 2 ^ (d + 1) + m := by
            rw [mul_pow_succ_split]
          rw [heq]; apply h; rw [Nat.pow_succ]; omega
        · have heq : (2 * acc + 1) * 2 ^ d + m = acc * 2 ^ (d + 1) + (2 ^ d + m) := by
            rw [mul_pow_succ_split, Nat.add_mul, Nat.one_mul]; omega
          rw [heq]; apply h; rw [Nat.pow_succ]; omega

/-- Builds a verified `MajDepth2 n k` from bottom wire lists of length `k` over `Fin n`. -/
def mkMajDepth2FromWires (n k : Nat) (bot : List (List Nat))
    (hlen : bot.length = k)
    (hfan : ∀ ws ∈ bot, ws.length = k)
    (hmem : ∀ ws ∈ bot, ∀ w ∈ ws, w < n) : MajDepth2 n k :=
  let gates : List (PosThrGate n) :=
    bot.attach.map fun ⟨ws, hws⟩ =>
      PosThrGate.majOfList (ws.attach.map fun ⟨w, hw⟩ => ⟨w, hmem ws hws w hw⟩)
  { bottom := gates
    top := PosThrGate.majOfList (List.finRange gates.length)
    bottom_len := by
      dsimp [gates]; rw [List.length_map, List.length_attach, hlen]
    bottom_fanIn := by
      intro g hg
      dsimp [gates] at hg
      rw [List.mem_map] at hg
      rcases hg with ⟨⟨ws, hws⟩, _, rfl⟩
      unfold PosThrGate.majOfList
      rw [PosThrGate.totalWeight_ofVars, List.length_map, List.length_attach]
      exact le_of_eq (hfan ws hws)
    top_fanIn := by
      unfold PosThrGate.majOfList
      rw [PosThrGate.totalWeight_ofVars, List.length_finRange]
      dsimp [gates]; rw [List.length_map, List.length_attach, hlen] }

private theorem countP_finRange_getElem {α : Type} (L : List α) (p : α → Bool) :
    (List.finRange L.length).countP (fun j : Fin L.length => p L[j.val]) = L.countP p := by
  induction L with
  | nil => simp
  | cons a t ih =>
      let xs : List α := a :: t
      have hfin : List.finRange xs.length =
          0 :: (List.finRange t.length).map Fin.succ := List.finRange_succ
      have h1 : (List.finRange xs.length).countP
          (fun j : Fin xs.length => p xs[j.val]) =
          (if p a then 1 else 0) +
            (List.finRange t.length).countP (fun j : Fin t.length => p t[j.val]) := by
        rw [hfin, List.countP_cons, List.countP_map]
        have hcomp : ((fun j : Fin xs.length => p xs[j.val]) ∘ Fin.succ) =
            (fun j : Fin t.length => p t[j.val]) := by
          funext j; rfl
        rw [hcomp, Nat.add_comm]
        rfl
      rw [h1, ih, List.countP_cons]
      omega

private theorem mkMajDepth2FromWires_eval (n k : Nat) (bot : List (List Nat))
    (hlen : bot.length = k)
    (hfan : ∀ ws ∈ bot, ws.length = k)
    (hmem : ∀ ws ∈ bot, ∀ w ∈ ws, w < n)
    (m : Nat) :
    (mkMajDepth2FromWires n k bot hlen hfan hmem).eval (bitmaskAssign n m) =
      bmMajDepth2Eval bot m := by
  let C := mkMajDepth2FromWires n k bot hlen hfan hmem
  change C.eval (bitmaskAssign n m) = bmMajDepth2Eval bot m
  unfold MajDepth2.eval bmMajDepth2Eval
  have htop : C.top = PosThrGate.majOfList (List.finRange C.bottom.length) := rfl
  rw [htop, PosThrGate.eval_majOfList]
  have hcp := countP_finRange_getElem C.bottom (fun g => g.eval (bitmaskAssign n m))
  change decide ((List.finRange C.bottom.length).length ≤
      2 * (List.finRange C.bottom.length).countP (fun j : Fin C.bottom.length =>
        (fun g : PosThrGate n => g.eval (bitmaskAssign n m)) C.bottom[j.val])) =
    decide ((bot.length + 1) / 2 ≤ bot.countP (fun ws => bmMajList ws m))
  rw [hcp, List.length_finRange]
  have hgates_len : C.bottom.length = bot.length := by
    dsimp [C, mkMajDepth2FromWires]; rw [List.length_map, List.length_attach]
  have hcp_ws : ∀ (l : List Nat) (hl : ∀ w ∈ l, w < n),
      (l.attach.map fun y : {w : Nat // w ∈ l} =>
        (⟨y.1, hl y.1 y.2⟩ : Fin n)).countP (fun i => bitmaskAssign n m i) =
        l.countP (fun w => m.testBit w) := by
    intro l hl
    rw [List.countP_map]
    have hcomp : ((fun i : Fin n => bitmaskAssign n m i) ∘
        fun y : {w : Nat // w ∈ l} => (⟨y.1, hl y.1 y.2⟩ : Fin n)) =
        fun y : {w : Nat // w ∈ l} => m.testBit y.1 := rfl
    rw [hcomp]
    clear hcomp hl
    induction l with
    | nil => simp
    | cons a t ih =>
        simp only [List.attach_cons, List.countP_cons, List.countP_map]
        have hcomp2 : ((fun y : {w : Nat // w ∈ a :: t} => m.testBit y.1) ∘
            fun x : {w : Nat // w ∈ t} => ⟨x.1, List.mem_cons_of_mem a x.2⟩) =
            fun x : {w : Nat // w ∈ t} => m.testBit x.1 := rfl
        rw [hcomp2, ih]
  have hg_ind : ∀ (L : List (List Nat)) (hL : ∀ ws ∈ L, ∀ w ∈ ws, w < n),
      (L.attach.map fun x : {ws : List Nat // ws ∈ L} =>
        PosThrGate.majOfList (x.1.attach.map fun y : {w : Nat // w ∈ x.1} =>
          (⟨y.1, hL x.1 x.2 y.1 y.2⟩ : Fin n))).countP
          (fun g => g.eval (bitmaskAssign n m)) = L.countP (fun ws => bmMajList ws m) := by
    intro L hL
    induction L with
    | nil => simp
    | cons ws rest ih =>
        simp only [List.attach_cons, List.map_cons, List.map_map, List.countP_cons]
        have hhead : (PosThrGate.majOfList (ws.attach.map fun y : {w : Nat // w ∈ ws} =>
            (⟨y.1, hL ws List.mem_cons_self y.1 y.2⟩ : Fin n))).eval (bitmaskAssign n m) =
            bmMajList ws m := by
          rw [PosThrGate.eval_majOfList, List.length_map, List.length_attach, hcp_ws]
          apply Bool.eq_iff_iff.mpr
          simp only [bmMajList, decide_eq_true_eq]
          omega
        have htail := ih (fun ws' hws' w hw => hL ws' (List.mem_cons_of_mem ws hws') w hw)
        rw [List.countP_map] at htail ⊢
        simp only [Function.comp_def] at htail ⊢
        rw [hhead, htail]
  have hgates_cp : C.bottom.countP (fun g => g.eval (bitmaskAssign n m)) =
      bot.countP (fun ws => bmMajList ws m) := by
    dsimp only [C, mkMajDepth2FromWires]
    exact hg_ind bot hmem
  rw [hgates_len, hgates_cp]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem mkMajDepth2FromWires_exact_of_checkBits (n k : Nat) (bot : List (List Nat))
    (hlen : bot.length = k)
    (hfan : ∀ ws ∈ bot, ws.length = k)
    (hmem : ∀ ws ∈ bot, ∀ w ∈ ws, w < n)
    (hchk : checkBits (fun m => bmMajDepth2Eval bot m == decide ((n + 1) / 2 ≤ bmCountBits m n))
      0 n = true) :
    ∀ A : Assign n, (mkMajDepth2FromWires n k bot hlen hfan hmem).eval A = majN n A := by
  intro A
  obtain ⟨m, hm, rfl⟩ := exists_mask_bitmaskAssign_eq A
  have hall := (checkBits_true_iff
    (fun m => bmMajDepth2Eval bot m == decide ((n + 1) / 2 ≤ bmCountBits m n)) n 0).mp hchk
  have h1 := hall m hm
  simp only [Nat.zero_mul, Nat.zero_add, beq_iff_eq] at h1
  rw [mkMajDepth2FromWires_eval, h1, bmCountBits_eq_hammingWeight]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, majN_eq_true_iff]

/-- KP17 (`TR16-158 §3`) SAT-solver depth-2 `k = 5` bottom wires computing `MAJ_7` (note gates 3
and 4 use multiplicity-`2` variable weights). -/
def kp17Wires7 : List (List Nat) :=
  [[0, 1, 2, 3, 4], [0, 1, 2, 5, 6], [0, 3, 4, 5, 6], [1, 1, 3, 4, 5], [2, 3, 4, 6, 6]]

/-- KP17 (`TR16-158 §3`) SAT-solver depth-2 `k = 7` bottom wires computing `MAJ_9`. -/
def kp17Wires9 : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6], [0, 1, 2, 3, 4, 7, 8], [0, 1, 2, 5, 6, 7, 8],
   [0, 3, 4, 5, 6, 7, 8], [0, 2, 4, 4, 6, 8, 8], [0, 1, 3, 5, 5, 7, 7],
   [1, 2, 3, 4, 5, 6, 7]]

/-- KP17 (`TR16-158 §3`) SAT-solver depth-2 `k = 9` bottom wires computing `MAJ_{11}`. -/
def kp17Wires11 : List (List Nat) :=
  [[0, 1, 2, 3, 4, 5, 6, 7, 8], [0, 1, 2, 3, 4, 5, 6, 9, 10],
   [0, 1, 2, 3, 4, 7, 8, 9, 10], [0, 1, 2, 5, 6, 7, 8, 9, 10],
   [0, 3, 4, 5, 6, 7, 8, 9, 10], [0, 1, 1, 3, 5, 5, 7, 9, 9],
   [1, 3, 3, 4, 5, 6, 7, 9, 10], [2, 2, 4, 4, 6, 6, 7, 8, 10],
   [2, 2, 5, 7, 8, 8, 8, 9, 9]]

/-- Exact `MajDepth2 7 5` SAT-solver circuit computing `MAJ_7`. -/
def kp17SATDepth2_7 : MajDepth2 7 5 :=
  mkMajDepth2FromWires 7 5 kp17Wires7 (by decide) (by decide) (by decide)

/-- Exact `MajDepth2 9 7` SAT-solver circuit computing `MAJ_9`. -/
def kp17SATDepth2_9 : MajDepth2 9 7 :=
  mkMajDepth2FromWires 9 7 kp17Wires9 (by decide) (by decide) (by decide)

/-- Exact `MajDepth2 11 9` SAT-solver circuit computing `MAJ_{11}`. -/
def kp17SATDepth2_11 : MajDepth2 11 9 :=
  mkMajDepth2FromWires 11 9 kp17Wires11 (by decide) (by decide) (by decide)

/-- Kernel `decide` proof that `kp17SATDepth2_7` computes `majN 7` on all `128` inputs
(illustrating how bounded-weight gates bypass the unweighted `Lemma 11` obstruction). -/
theorem kp17_sat_witness_7_exact (A : Assign 7) :
    kp17SATDepth2_7.eval A = majN 7 A := by
  refine mkMajDepth2FromWires_exact_of_checkBits 7 5 kp17Wires7 _ _ _ ?_ A
  decide

/-- Kernel `decide` proof that `kp17SATDepth2_9` computes `majN 9` on all `512` inputs. -/
theorem kp17_sat_witness_9_exact (A : Assign 9) :
    kp17SATDepth2_9.eval A = majN 9 A := by
  refine mkMajDepth2FromWires_exact_of_checkBits 9 7 kp17Wires9 _ _ _ ?_ A
  decide

/-- Kernel `decide` proof that `kp17SATDepth2_11` computes `majN 11` on all `2048` inputs. -/
theorem kp17_sat_witness_11_exact (A : Assign 11) :
    kp17SATDepth2_11.eval A = majN 11 A := by
  refine mkMajDepth2FromWires_exact_of_checkBits 11 9 kp17Wires11 _ _ _ ?_ A
  decide

/-- Computable binomial coefficient `Nat.choose n k` for finite kernel `decide` witnesses. -/
def kp17NatChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => kp17NatChoose n k + kp17NatChoose n (k + 1)

private theorem kp17NatChoose_eq (n k : Nat) : kp17NatChoose n k = Nat.choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [kp17NatChoose]
  | succ n ih =>
      cases k with
      | zero => simp [kp17NatChoose]
      | succ k => simp [kp17NatChoose, Nat.choose_succ_succ, ih]

/-- Column-window evaluation on `n = 16` (`m = 2, p = 8, b = 2, Qcol = 4`) given block weights
`(w₀, w₁)` and layer-2 threshold interval `[lo .. hi]` per column. -/
def kp17E1ColEval (lo hi w₀ w₁ : Nat) : Bool :=
  let c₀ := (w₀ + 1) / 2 + (w₁ + 1) / 2
  let c₁ := w₀ / 2 + w₁ / 2
  let trues (c : Nat) : Nat :=
    (List.range (hi + 1 - lo)).countP fun off => decide (lo + off ≤ c)
  let total := 2 * (hi + 1 - lo)
  decide ((total + 1) / 2 ≤ trues c₀ + trues c₁)

/-- Exact total error count over all `65,536` inputs in `{0, 1}^{16}` for `[KP17-E1]` window
`[lo .. hi]`, summing `C(8, w₀) * C(8, w₁)` across `(w₀, w₁) ∈ [0..8]^2`. -/
def kp17E1ErrorWeightSum (lo hi : Nat) : Nat :=
  (List.range 9).foldl (fun acc w₀ =>
    acc + (List.range 9).foldl (fun acc₁ w₁ =>
      if kp17E1ColEval lo hi w₀ w₁ == decide (8 ≤ w₀ + w₁) then acc₁
      else acc₁ + kp17NatChoose 8 w₀ * kp17NatChoose 8 w₁) 0) 0

/-- `[KP17-E1]` (`Theorem 12`) kernel `decide` witness at `n = 16` (`m = 2, p = 8, b = 2, Qcol = 4`):
1. The naive `[Qcol - b .. Qcol + b] = [2 .. 6]` window (`5` gates/column) errs on `11,440 / 65,536`
   inputs (for instance `(w₀, w₁) = (3, 4)` has weight `7 < 8` yet evaluates to `true`);
2. The repaired `[Qcol - b + 1 .. Qcol + b] = [3 .. 6]` window (`4` gates/column) achieves `0 / 65,536`
   errors across every block weight pair. -/
theorem kp17_e1_depth3_window_decide_witness :
    (kp17E1ErrorWeightSum 2 6 = 11440) ∧
    (kp17E1ColEval 2 6 3 4 = true ∧ 3 + 4 < 8) ∧
    (kp17E1ErrorWeightSum 3 6 = 0) := by
  decide

/-- `[KP17-E5]` (`Theorem 9`) finite block-window evaluator on `n = 8` (`p = 4, q = 2, h = 1`):
two blocks `[0..3]` and `[4..7]` with bottom thresholds `[lo .. hi]` per block. -/
def bmBlockEval8 (lo hi mask : Nat) : Bool :=
  let w₀ := bmCountBits mask 4
  let w₁ := bmCountBits mask 8 - w₀
  let blockGates (w : Nat) : Nat :=
    (List.range (hi + 1 - lo)).countP fun off => decide (lo + off ≤ w)
  let total := 2 * (hi + 1 - lo)
  decide ((total + 1) / 2 ≤ blockGates w₀ + blockGates w₁)

/-- Depth-`d` binary-tree sum of a `Nat`-valued indicator over `[0 .. 2^d - 1]`. -/
def sumBits (f : Nat → Nat) (acc : Nat) : Nat → Nat
  | 0 => f acc
  | d + 1 => sumBits f (2 * acc) d + sumBits f (2 * acc + 1) d

/-- Counts `[KP17-E5]` errors on `n = 8` across all `256` inputs via a depth-`8` binary tree
(restricting to in-band inputs `1 ≤ w₀, w₁ ≤ 3` when `inBandOnly = true`). -/
def kp17E5ErrorCount (lo hi : Nat) (inBandOnly : Bool) : Nat :=
  sumBits (fun mask =>
    let w₀ := bmCountBits mask 4
    let w₁ := bmCountBits mask 8 - w₀
    let active := if inBandOnly then decide (1 ≤ w₀ ∧ w₀ ≤ 3 ∧ 1 ≤ w₁ ∧ w₁ ≤ 3) else true
    if active && (bmBlockEval8 lo hi mask != decide (4 ≤ bmCountBits mask 8)) then 1 else 0) 0 8

/-- `[KP17-E5]` (`Theorem 9`) kernel `decide` witness at `n = 8` (`p = 4, q = 2, t = 2, h = 1`):
1. The naive `[1 .. 3]` window (`3` gates/block) errs on `48` in-band inputs (`56` total) and in
   particular misclassifies the weight-`3` balanced-block input `mask = 49` (`w₀ = 1, w₁ = 2`);
2. The repaired `[2 .. 3]` window (`2 h = 2` gates/block) achieves `0` in-band errors across all `256`
   inputs. -/
theorem kp17_e5_block_window_decide_witness :
    (kp17E5ErrorCount 1 3 true = 48 ∧ kp17E5ErrorCount 1 3 false = 56) ∧
    (bmBlockEval8 1 3 49 = true ∧ bmCountBits 49 8 = 3) ∧
    (kp17E5ErrorCount 2 3 true = 0) := by
  decide

/-- `[KP17-E2, E3, E4]` exact cleared-denominator rational `decide` witnesses:
1. `[KP17-E2]`: `(6) -> n^{6ε}` plus `(4)` `(k^3 / n^2) f d` yields `n^{9ε}` (`6 + 3 = 9`), matching
   `Theorem 14` (`10 = 1 + 3 + 6`, `7 = 3 + 4`) and `Theorem 13` (`19 = 10 + 3 * 3`, `13 = 7 + 3 * 2`);
2. `[KP17-E3]`: Stage-1/Stage-2 survival (`577 / 600 ≥ 96 / 100`), threshold window
   `47 / 100 ≤ 25 / 48` (`47 * 48 ≤ 25 * 100`), zero-pool `23 / 48 > 45 / 100`, and Case 1
   hypergeometric base `(9 / 40) / (23 / 48) = 54 / 115 < 1 / 2`;
3. `[KP17-E4]`: `(1 / 2) * (1 - ε / 10)^2 > ε` holds at `ε = 1 / 3` (`3 * 29^2 = 2523 > 1800`) and
   fails by `ε = 1 / 2` (`19^2 = 361 < 400`). -/
theorem kp17_errata_e2_e3_e4_decide_witness :
    (6 + 3 = 9 ∧ 10 = 1 + 3 + 6 ∧ 7 = 3 + 4 ∧ 19 = 10 + 3 * 3 ∧ 13 = 7 + 3 * 2) ∧
    (577 * 100 ≥ 96 * 600 ∧ 47 * 48 ≤ 25 * 100 ∧ 23 * 100 > 45 * 48 ∧
      9 * 48 * 115 = 54 * 40 * 23 ∧ 54 * 2 < 115) ∧
    (3 * 29 ^ 2 > 1800 ∧ 19 ^ 2 < 400) := by
  decide

end BitmaskWitnesses

/-! ## Section 3: Cross-Module Threshold-Circuit & Clocked Complexity Bridges -/

section Bridges

/-- **KP17 Comparative Constant-Depth Threshold & Monotone Circuit Bridge
(`kp17_threshold_and_monotone_circuit_bridge`):**
Unites KP17's constant-depth majority tradeoffs directly alongside the repository's live modules:
1. `IK10MomentMethodChernoffCore` (`ik10_hoeffding_two_sided`, `ik10_chernoff_mult_upper`) and
   `CSS16Depth2AndABFRCore` (`central_binom_sq_mul_le`, `css16_theorem_b_1_depth2_wire_parity`);
2. `Boppana86ThresholdCollapseCore` (`two_pow_le_mul_choose_middle`, `boppana86_maj_monDAG_exp_lb`);
3. `Allender89Depth3ThresholdCollapseCore` (`allender89_ac0_to_depth3_maj`: `AC⁰ ⊆ MAJ_3`);
4. `WeightedVsMajorityThresholdGHR92Atlas` (`weighted_vs_majority_threshold_ghr92_atlas`:
   `MAJ_d = \widehat{LT}_d`, `LT_d ⊆ \widehat{LT}_{d+1}`, `IP_2` depth-2 lower bounds);
5. `RS17MonotoneApproxMajCircuitCore` (`rs17_monotone_ac0_approx_maj_ub`,
   `rs17_monotone_ac0_approx_maj_pure_ac0`: monotone `AC⁰` approximate majority);
6. `AC0AverageSensitivityBoppana97Atlas` (`boppana97_grand_atlas`,
   `boppana97_maj_tc0_vs_pure_ac0`: `MAJ ∈ TC⁰` vs `AC⁰` average sensitivity);
7. `CSS16ThresholdCircuitWireLBAtlas` (`css16_vs_kos04_ips97_tc0_comparative_bridge`: `CSS16`,
   `KOS04`, `IPS97` superlinear wire & `Parity_n` correlation bounds). -/
theorem kp17_threshold_and_monotone_circuit_bridge :
    (type_of% @PNP.IK10MomentMethodChernoffCore.ik10_hoeffding_two_sided.{0}) ∧
    (type_of% @PNP.IK10MomentMethodChernoffCore.ik10_chernoff_mult_upper.{0}) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.central_binom_sq_mul_le) ∧
    (type_of% @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_1_depth2_wire_parity) ∧
    (type_of% @PNP.Boppana86.two_pow_le_mul_choose_middle) ∧
    (type_of% @PNP.Boppana86.boppana86_maj_monDAG_exp_lb) ∧
    (type_of% @PNP.Allender89Depth3ThresholdCollapseCore.allender89_ac0_to_depth3_maj) ∧
    (type_of% @PNP.WeightedVsMajorityThresholdGHR92Atlas.weighted_vs_majority_threshold_ghr92_atlas) ∧
    (type_of% @PNP.RS17MonotoneApproxMajCircuitCore.rs17_monotone_ac0_approx_maj_ub) ∧
    (type_of% @PNP.RS17MonotoneApproxMajCircuitCore.rs17_monotone_ac0_approx_maj_pure_ac0) ∧
    (type_of% @PNP.AC0AverageSensitivityBoppana97Atlas.boppana97_grand_atlas) ∧
    (type_of% @PNP.AC0AverageSensitivityBoppana97Atlas.boppana97_maj_tc0_vs_pure_ac0) ∧
    (type_of% @PNP.CSS16ThresholdCircuitWireLBAtlas.css16_vs_kos04_ips97_tc0_comparative_bridge) :=
  ⟨@PNP.IK10MomentMethodChernoffCore.ik10_hoeffding_two_sided.{0},
   @PNP.IK10MomentMethodChernoffCore.ik10_chernoff_mult_upper.{0},
   @PNP.CSS16Depth2AndABFRCore.central_binom_sq_mul_le,
   @PNP.CSS16Depth2AndABFRCore.css16_theorem_b_1_depth2_wire_parity,
   @PNP.Boppana86.two_pow_le_mul_choose_middle,
   @PNP.Boppana86.boppana86_maj_monDAG_exp_lb,
   @PNP.Allender89Depth3ThresholdCollapseCore.allender89_ac0_to_depth3_maj,
   @PNP.WeightedVsMajorityThresholdGHR92Atlas.weighted_vs_majority_threshold_ghr92_atlas,
   @PNP.RS17MonotoneApproxMajCircuitCore.rs17_monotone_ac0_approx_maj_ub,
   @PNP.RS17MonotoneApproxMajCircuitCore.rs17_monotone_ac0_approx_maj_pure_ac0,
   @PNP.AC0AverageSensitivityBoppana97Atlas.boppana97_grand_atlas,
   @PNP.AC0AverageSensitivityBoppana97Atlas.boppana97_maj_tc0_vs_pure_ac0,
   @PNP.CSS16ThresholdCircuitWireLBAtlas.css16_vs_kos04_ips97_tc0_comparative_bridge⟩

/-- **Computable `Type 0` Clocked `Word`-Majority & `HeytingFPBinaryBridge` Package
(`kp17_clocked_and_heyting_bridge`):**
Pairs KP17's concrete `Type 0` finite depth-2 circuits (`MajDepth2`), `Boppana97`'s `InTC0 majWord`,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis` (the physical clocked `BinaryMachine`
Heyting search-problem lattice and constructivity separations), and
`CSS16ThresholdCircuitWireLBAtlas.css16_four_barriers_peano_free` without any arithmetic consistency
assumptions. -/
theorem kp17_clocked_and_heyting_bridge :
    (∀ A : Assign 7, kp17SATDepth2_7.eval A = majN 7 A) ∧
    (∀ A : Assign 9, kp17SATDepth2_9.eval A = majN 9 A) ∧
    (∀ A : Assign 11, kp17SATDepth2_11.eval A = majN 11 A) ∧
    (type_of% @PNP.AC0AverageSensitivityBoppana97Atlas.majWord_in_TC0) ∧
    (type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis) ∧
    (type_of% @PNP.CSS16ThresholdCircuitWireLBAtlas.css16_four_barriers_peano_free) :=
  ⟨kp17_sat_witness_7_exact,
   kp17_sat_witness_9_exact,
   kp17_sat_witness_11_exact,
   @PNP.AC0AverageSensitivityBoppana97Atlas.majWord_in_TC0,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.CSS16ThresholdCircuitWireLBAtlas.css16_four_barriers_peano_free⟩

end Bridges

/-! ## Section 4: Unconditional Master Package & Isolated Peano Grand Capstone -/

/-- Master **KP17 Constant-Depth Majority Atlas** package uniting Pillars 1–4, the flagship
headline projection, all finite `decide` SAT/errata witnesses, the comparative threshold-circuit
bridge, and the `Type 0` clocked `HeytingFPBinaryBridge` + four-barrier fence. -/
structure KP17ConstantDepthMajorityPackage : Prop where
  -- Pillar 1: Hoeffding–Chernoff (`Lemma 1`), repaired Stirling/`Lemma 2`, `Lemmas 3–5`.
  pillar1HypergeomConcentration : type_of% @kp17_pillar1_hypergeom_concentration
  -- Pillar 2: Correlated `Theorems 6–7` (`[KP17-E4]`), `Lemma 8`, repaired `Theorem 9` (`[E5, E6]`).
  pillar2Depth2CorrAndRandUB : type_of% @kp17_pillar2_depth2_corr_and_rand_ub
  -- Pillar 3: Randomized `Theorem 10` (`[KP17-E7]`), `Lemma 11`, depth-3 `Theorem 12` (`[E1]`).
  pillar3RandLBStdObstructionDetDepth3 : type_of% @kp17_pillar3_rand_lb_std_obstruction_det_depth3
  -- Pillar 4: Normalization (`[KP17-E3]`), walk (`[KP17-E2]`), `Theorems 13–14`, `Corollary 15`.
  pillar4DetDepth2WalkLowerBounds : type_of% @kp17_pillar4_det_depth2_walk_lower_bounds
  -- Flat flagship projection across the main KP17 upper and lower bounds.
  headline : type_of% @kp17_flagship_majority_depth_headline
  -- Kernel `decide` witnesses (`n = 7, 9, 11` SAT circuits, `[KP17-E1..E5]`).
  decideWitnesses :
    (type_of% @kp17_sat_witness_7_exact) ∧
    (type_of% @kp17_sat_witness_9_exact) ∧
    (type_of% @kp17_sat_witness_11_exact) ∧
    (type_of% @kp17_e1_depth3_window_decide_witness) ∧
    (type_of% @kp17_e5_block_window_decide_witness) ∧
    (type_of% @kp17_errata_e2_e3_e4_decide_witness)
  -- Cross-module `IK10` / `CSS16` / `Boppana86` / `Allender89` / `GHR92` / `RS17` / `Boppana97` bridge.
  thresholdAndMonotoneBridge : type_of% @kp17_threshold_and_monotone_circuit_bridge
  -- Clocked `Type 0` `HeytingFPBinaryBridge` and Peano-free four-barrier bridge.
  clockedAndHeytingBridge : type_of% @kp17_clocked_and_heyting_bridge
  -- Live `CSS16` Peano-free master atlas pairing.
  css16MasterAtlas : type_of% @PNP.CSS16ThresholdCircuitWireLBAtlas.css16_peano_free_master_atlas

/-- **Unconditional Master Atlas (`kp17_peano_free_master_atlas`):**
Constructive witness of `KP17ConstantDepthMajorityPackage` over standard Lean foundations
with zero arithmetic consistency assumptions. -/
theorem kp17_peano_free_master_atlas : KP17ConstantDepthMajorityPackage where
  pillar1HypergeomConcentration := kp17_pillar1_hypergeom_concentration
  pillar2Depth2CorrAndRandUB := kp17_pillar2_depth2_corr_and_rand_ub
  pillar3RandLBStdObstructionDetDepth3 := kp17_pillar3_rand_lb_std_obstruction_det_depth3
  pillar4DetDepth2WalkLowerBounds := kp17_pillar4_det_depth2_walk_lower_bounds
  headline := kp17_flagship_majority_depth_headline
  decideWitnesses :=
    ⟨kp17_sat_witness_7_exact,
     kp17_sat_witness_9_exact,
     kp17_sat_witness_11_exact,
     kp17_e1_depth3_window_decide_witness,
     kp17_e5_block_window_decide_witness,
     kp17_errata_e2_e3_e4_decide_witness⟩
  thresholdAndMonotoneBridge := kp17_threshold_and_monotone_circuit_bridge
  clockedAndHeytingBridge := kp17_clocked_and_heyting_bridge
  css16MasterAtlas := PNP.CSS16ThresholdCircuitWireLBAtlas.css16_peano_free_master_atlas

/-- **Isolated Peano-Consistent Grand Capstone (`kp17_peano_consistent_grand_capstone`):**
The *sole* theorem across the seven-module KP17 suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing `kp17_peano_free_master_atlas`
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`,
`GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`, and
`OptimalProofSystems.consistency_switched_verifier_unprovable_soundness`. -/
theorem kp17_peano_consistent_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @kp17_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama) ∧
    (type_of% @PNP.OptimalProofSystems.consistency_switched_verifier_unprovable_soundness) :=
  ⟨@kp17_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis,
   @PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama,
   @PNP.OptimalProofSystems.consistency_switched_verifier_unprovable_soundness⟩

end PNP.KP17ConstantDepthMajorityAtlas
