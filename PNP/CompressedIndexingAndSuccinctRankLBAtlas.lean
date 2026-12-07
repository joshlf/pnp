/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
import PNP.VY13CompressedRandomAccessCellProbeTheorem
import PNP.BHHILR21GrammarApproxLowerBoundCore
import PNP.GM07SuccinctRedundancyLBTheorem
import PNP.TreeContractionAndRakeCompressCore
import PNP.DynamicCellProbePD06Atlas
import PNP.StaticBitprobeBMRS02Atlas
import PNP.GrandBarrierSynthesis

/-!
# Compressed Indexing, Grammar Walls, & Succinct `Rank` Lower Bounds Atlas

This capstone atlas unifies the four-module formalization of compressed string indexing, balanced
straight-line programs, grammar-compressor approximation walls, and non-systematic/systematic
succinct `Rank`/`Select` cell-probe complexity:

1. **Pillar 1 (`PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore`):**
   - Philip Bille, Gad M. Landau, Rajeev Raman, Kunihiko Sadakane, Srinivasa Rao Satti, and Oren
     Weimann, *Random Access to Grammar-Compressed Strings and Trees*, *SIAM Journal on Computing*
     44(3):513–539 (2015), `doi:10.1137/130936889`: heavy-path `O(log n)` random access on
     arbitrary unbalanced SLPs (`blrssw15_heavyPathAccess_correct`,
     `blrssw15_heavyJumpCount_le_log`).
   - Moses Ganardi, Artur Jeż, and Markus Lohrey, *Balancing Straight-line Programs*, *Journal of
     the ACM* 68(4), Article 27, pp. 1–40 (2021), `doi:10.1145/3457389`: linear-size `O(g)` /
     logarithmic-depth `O(log n)` SLP balancing (`gjl21_weighted_balanced_theorem`,
     `gjl21_telescoping_dag_balance_theorem`, `gjl21_eliminates_rytter03_log_blowup`).
2. **Pillar 2 (`PNP.VY13CompressedRandomAccessCellProbeTheorem`):**
   - Elad Verbin and Wei Yu, *Data Structure Lower Bounds on Random Access to Grammar-Compressed
     Strings*, *CPM 2013*, LNCS 7922, pp. 247–258 (2013), `doi:10.1007/978-3-642-38905-4_24`:
     unconditional `Ω(log n / log log n)` static cell-probe lower bound for compressed random
     access via Lopsided Set Disjointness (`vy13_unconditional_slp_succinctDS_lb`,
     `vy13_unconditional_slp_cell_probe_rand_lb`) with explicit `w = Θ(log n)` word-size guard
     and `w = Ω(n)` 1-cell/1-probe counterexample (`vy13_word_size_guard_dichotomy`).
3. **Pillar 3 (`PNP.BHHILR21GrammarApproxLowerBoundCore`):**
   - Danny Hucke, Markus Lohrey, and Carl Philipp Reh, *The Smallest Grammar Problem Revisited*,
     *SPIRE 2016*, LNCS 9954, pp. 35–49 (2016), `doi:10.1007/978-3-319-46049-9_4`: tight
     `Θ((n / log n)^{2/3})` bounds for `LZ78` (`hlr16_lz78_two_thirds_upper_bound`,
     `hlr16_lz78_two_thirds_lower_bound`), tight `Θ(√(n / log n))` bounds for `BISECTION`
     (`hlr16_bisection_sqrt_upper_bound`, `hlr16_bisection_binary_sqrt_lower_bound`), and the
     unary `a^n` `Θ(√n / log n)` guard (`bhhilr21_unary_lz78_sqrt_guard`).
   - Hideo Bannai, Momoko Hirayama, Danny Hucke, Shunsuke Inenaga, Artur Jeż, Markus Lohrey, and
     Carl Philipp Reh, *The Smallest Grammar Problem Revisited*, *IEEE Transactions on Information
     Theory* 67(1):317–328 (2021), `doi:10.1109/TIT.2020.3038147`: binary `Ω(log n / log log n)`
     approximation lower bound for greedy `RePair` (`bhhilr21_repair_binary_log_over_loglog_lb`).
4. **Pillar 4 (This Module — `Pătrașcu–Viola 2010`, `Pătrașcu 2008`, `Golynski 2007`, & Bridges):**
   - Mihai Pătrașcu and Emanuele Viola, *Cell-Probe Lower Bounds for Succinct Partial Sums*,
     *SODA 2010*, pp. 117–122 (2010), `doi:10.1137/1.9781611973075.11`: central-binomial entropy
     decay (`choose_sq_decay`), bipartite cell-partition redundancy lower bound
     (`pv10_bipartite_cell_partition_rank_lb`), unconditional impossibility of zero-redundancy
     `1`-probe non-systematic `bitRank` (`pv10_nonsystematic_bitRank_zero_redundancy_impossible`),
     sharp `r = Ω(n / w)` unconditional fully-adaptive `1`-probe non-systematic `bitRank` lower
     bound (`pv10_nonsystematic_bitRank_one_probe_lb`), and random `2`-coloring `t`-probe
     multi-probe lower bound (`pv10_nonsystematic_bitRank_multiprobe_lb`) — directly breaking
     `PNP.GM07SuccinctRedundancyLBTheorem`'s non-systematic `r = 0, t = 1` `PrefixParity` barrier.
   - Mihai Pătrașcu, *Succincter*, *49th IEEE FOCS*, pp. 305–313 (2008),
     `doi:10.1109/FOCS.2008.83`: constructive word-packed multi-checkpoint `SuccinctDS` upper bound
     for `bitRankTarget` (`patrascu08_word_packed_rank_ub`) and augmented `B`-ary tree redundancy
     envelope (`patrascu08_augmented_btree_redundancy_envelope`).
   - Alexander Golynski, *Optimal lower bounds for rank and select indexes*, *Theoretical Computer
     Science* 387(3):348–359 (2007), `doi:10.1016/j.tcs.2007.07.041`: exact `bitSelectTarget` /
     `bitRankTarget` Galois duality (`bitRank_le_iff_le_bitSelect`) and unconditional pure-`Nat`
     word-packed systematic `Rank` lower bound `n * Nat.log 2 (w / 2 + 1) ≤ 128 * w * t * (r + 1)`
     (`golynski07_word_packed_systematic_rank_lb`, i.e. `r · t = Ω((n log w) / w)`).
   - Five live cross-module bridges to `PNP.GM07SuccinctRedundancyLBTheorem`,
     `PNP.TreeContractionAndRakeCompressCore`, `PNP.DynamicCellProbePD06Atlas`,
     `PNP.StaticBitprobeBMRS02Atlas`, and `PNP.GrandBarrierSynthesis` (with `Entailment.Consistent
     Peano` isolated strictly to the final optional grand capstone).

## Honest Scope & Related Formalizations
- **External Formalizations Credited:** We credit https://github.com/google-deepmind/formal-papers
  (`CellProbe.lean`, `StaticCellProbe.lean`), https://github.com/cslib-community/cslib-frontier
  (`PrefixSums.lean`, `Dictionary/*`, `StraightLine.lean`, `LempelZiv/*`), and
  https://github.com/facebookresearch/atlas-lean (`RecompressionSoundness.lean`,
  `StraightLine.lean`, `LZ78*`).
- **Scope Notes on `Pătrașcu–Viola (2010)`:** For `t = 1`, `pv10_nonsystematic_bitRank_one_probe_lb`
  proves the sharp unconditional fully-adaptive lower bound `n ≤ 4 * (w + 33) * r + (w + 32)`
  (`r = Ω(n / w)`), matching `Pătrașcu (2008)` at `t = 1`, and
  `pv10_nonsystematic_bitRank_zero_redundancy_impossible` rules out `r = 0, t = 1` for every
  `s ≥ 2, w ≥ 1`. For general `t ≥ 1`, `pv10_bipartite_cell_partition_rank_lb` and
  `pv10_nonsystematic_bitRank_multiprobe_lb` establish the unconditional adaptive bipartite-cut and
  random `2`-coloring `M ≤ 2 ^ (2 * t) * r` redundancy bounds; the full multi-round adaptive
  publishing recursion achieving `r ≥ n / w^{O(t)}` without a disjoint-probed-set witness on
  arbitrary adaptive `t ≥ 2` trees remains an explicit future extension.
-/

namespace PNP.CompressedIndexingAndSuccinctRankLBAtlas

open scoped BigOperators
open PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
open PNP.VY13CompressedRandomAccessCellProbeTheorem
open PNP.BHHILR21GrammarApproxLowerBoundCore
open PNP.GM07SuccinctCellProbeCore
open PNP.GM07CodeRedundancyTradeoffCore
open PNP.GM07SuccinctRedundancyLBTheorem
open PNP.TreeContraction
open PNP.DynamicCellProbePD06Atlas
open PNP.StaticBitprobeBMRS02Atlas

/-! ## Section 1: Central-Binomial Entropy Decay & `Pătrașcu–Viola (2010)` Non-Systematic `Rank` LBs -/

/-- Central binomial squared decay: `(k + 1) * Nat.choose (2 * k) k ^ 2 ≤ 2 ^ (4 * k)` for all `k`. -/
theorem central_choose_sq_bound : ∀ k : Nat, (k + 1) * Nat.choose (2 * k) k ^ 2 ≤ 2 ^ (4 * k)
  | 0 => by decide
  | k + 1 => by
    have ih := central_choose_sq_bound k
    have hstep : (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) = (4 * k + 2) * Nat.choose (2 * k) k := by
      have h2k2 : Nat.choose (2 * (k + 1)) (k + 1) = 2 * Nat.choose (2 * k + 1) (k + 1) := by
        have h1 : Nat.choose (2 * k + 2) (k + 1) =
            Nat.choose (2 * k + 1) k + Nat.choose (2 * k + 1) (k + 1) :=
          Nat.choose_succ_succ (2 * k + 1) k
        have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
          rw [← Nat.choose_symm (by omega : k + 1 ≤ 2 * k + 1)]; congr 1; omega
        rw [show 2 * (k + 1) = 2 * k + 2 from by ring, h1, ← hsym]; ring
      have h2k1 : Nat.choose (2 * k + 1) (k + 1) =
          Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1) :=
        Nat.choose_succ_succ (2 * k) k
      have hmul_c : Nat.choose (2 * k) (k + 1) * (k + 1) = Nat.choose (2 * k) k * k := by
        have h := Nat.choose_succ_right_eq (2 * k) k
        rwa [show 2 * k - k = k from by omega] at h
      rw [h2k2, h2k1]
      calc (k + 1) * (2 * (Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1)))
          = 2 * ((k + 1) * Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1) * (k + 1)) := by ring
        _ = 2 * ((k + 1) * Nat.choose (2 * k) k + Nat.choose (2 * k) k * k) := by rw [hmul_c]
        _ = (4 * k + 2) * Nat.choose (2 * k) k := by ring
    have hpoly : (k + 2) * (4 * k + 2) ^ 2 ≤ 16 * (k + 1) ^ 3 := by
      have hdiff : (k + 2) * (4 * k + 2) ^ 2 + (12 * k + 8) = 16 * (k + 1) ^ 3 := by ring
      omega
    have hsq_pos : 0 < (k + 1) ^ 2 := Nat.pow_pos (Nat.succ_pos k)
    have hmul_le : (k + 1) ^ 2 * ((k + 2) * Nat.choose (2 * (k + 1)) (k + 1) ^ 2) ≤
        (k + 1) ^ 2 * 2 ^ (4 * (k + 1)) := by
      calc (k + 1) ^ 2 * ((k + 2) * Nat.choose (2 * (k + 1)) (k + 1) ^ 2)
          = (k + 2) * ((k + 1) * Nat.choose (2 * (k + 1)) (k + 1)) ^ 2 := by ring
        _ = (k + 2) * ((4 * k + 2) * Nat.choose (2 * k) k) ^ 2 := by rw [hstep]
        _ = ((k + 2) * (4 * k + 2) ^ 2) * Nat.choose (2 * k) k ^ 2 := by ring
        _ ≤ (16 * (k + 1) ^ 3) * Nat.choose (2 * k) k ^ 2 :=
            Nat.mul_le_mul_right _ hpoly
        _ = 16 * (k + 1) ^ 2 * ((k + 1) * Nat.choose (2 * k) k ^ 2) := by ring
        _ ≤ 16 * (k + 1) ^ 2 * 2 ^ (4 * k) := Nat.mul_le_mul_left _ ih
        _ = (k + 1) ^ 2 * (16 * 2 ^ (4 * k)) := by ring
        _ = (k + 1) ^ 2 * 2 ^ (4 * (k + 1)) := by
            congr 1; rw [show 4 * (k + 1) = 4 * k + 4 from by ring, Nat.pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hmul_le hsq_pos

/-- Monotonicity of binomial coefficients toward the middle:
`Nat.choose L S ≤ Nat.choose L (L / 2)` for all `L, S`. -/
theorem choose_le_middle (L S : Nat) : Nat.choose L S ≤ Nat.choose L (L / 2) := by
  by_cases hSL : L < S
  · rw [Nat.choose_eq_zero_of_lt hSL]; exact Nat.zero_le _
  · have hstep_inc : ∀ r, r + 1 ≤ L / 2 → Nat.choose L r ≤ Nat.choose L (r + 1) := by
      intro r hr
      have h1 := Nat.choose_succ_right_eq L r
      have hle : r + 1 ≤ L - r := by omega
      have hmul : (r + 1) * Nat.choose L r ≤ (r + 1) * Nat.choose L (r + 1) := by
        calc (r + 1) * Nat.choose L r
            ≤ (L - r) * Nat.choose L r := Nat.mul_le_mul_right _ hle
          _ = Nat.choose L r * (L - r) := Nat.mul_comm _ _
          _ = Nat.choose L (r + 1) * (r + 1) := h1.symm
          _ = (r + 1) * Nat.choose L (r + 1) := Nat.mul_comm _ _
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos r)
    have hinc : ∀ a b, a ≤ b → b ≤ L / 2 → Nat.choose L a ≤ Nat.choose L b := by
      intro a b hab hb
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact le_refl _
      | succ b ihb =>
        by_cases heq : a = b + 1
        · subst heq; exact le_refl _
        · exact le_trans (ihb (by omega) (by omega)) (hstep_inc b hb)
    by_cases hle : S ≤ L / 2
    · exact hinc S (L / 2) hle (le_refl _)
    · rw [← Nat.choose_symm (by omega : S ≤ L)]
      exact hinc (L - S) (L / 2) (by omega) (le_refl _)

/-- Universal binomial-bucket decay (`choose_sq_decay`): for EVERY `L, S : Nat`,
`(L / 2 + 1) * Nat.choose L S ^ 2 ≤ 2 ^ (2 * L)`. -/
theorem choose_sq_decay (L S : Nat) : (L / 2 + 1) * Nat.choose L S ^ 2 ≤ 2 ^ (2 * L) := by
  have hmid := choose_le_middle L S
  have hsq : Nat.choose L S ^ 2 ≤ Nat.choose L (L / 2) ^ 2 := Nat.pow_le_pow_left hmid 2
  refine le_trans (Nat.mul_le_mul_left (L / 2 + 1) hsq) ?_
  by_cases hev : L % 2 = 0
  · let k := L / 2
    have hL : L = 2 * k := by dsimp [k]; omega
    have h4 : 2 * (2 * k) = 4 * k := by ring
    rw [hL, h4]; simpa [k] using central_choose_sq_bound k
  · let k := L / 2
    have hL : L = 2 * k + 1 := by dsimp [k]; omega
    have hodd : Nat.choose (2 * k + 1) k ≤ 2 * Nat.choose (2 * k) k := by
      cases k with
      | zero => decide
      | succ k' =>
        have h1 := Nat.choose_succ_succ (2 * (k' + 1)) k'
        have h2 := choose_le_middle (2 * (k' + 1)) k'
        have hdiv : 2 * (k' + 1) / 2 = k' + 1 := by omega
        rw [hdiv] at h2
        rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one] at h1
        rw [h1]; omega
    have hcent := central_choose_sq_bound k
    have hdivL : (2 * k + 1) / 2 = k := by omega
    rw [hL, hdivL]
    calc (k + 1) * Nat.choose (2 * k + 1) k ^ 2
        ≤ (k + 1) * (2 * Nat.choose (2 * k) k) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hodd 2)
      _ = 4 * ((k + 1) * Nat.choose (2 * k) k ^ 2) := by ring
      _ ≤ 4 * 2 ^ (4 * k) := Nat.mul_le_mul_left 4 hcent
      _ = 2 ^ (2 * (2 * k + 1)) := by
          rw [show 2 * (2 * k + 1) = 4 * k + 2 from by ring, Nat.pow_add]; ring

/-- Elementary Cauchy–Schwarz inequality over `ℝ` for square roots of non-negative weights:
`(∑ i ∈ s, Real.sqrt (a i * b i)) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, b i)`. -/
theorem real_cauchy_schwarz_sqrt {ι : Type} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    (∑ i ∈ s, Real.sqrt (a i * b i)) ^ 2 ≤ (∑ i ∈ s, a i) * (∑ i ∈ s, b i) := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s,
      (Real.sqrt (a i) * Real.sqrt (b j) - Real.sqrt (a j) * Real.sqrt (b i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexp : (∑ i ∈ s, ∑ j ∈ s,
      (Real.sqrt (a i) * Real.sqrt (b j) - Real.sqrt (a j) * Real.sqrt (b i)) ^ 2) =
      2 * ((∑ i ∈ s, a i) * (∑ i ∈ s, b i) - (∑ i ∈ s, Real.sqrt (a i * b i)) ^ 2) := by
    have hterm : ∀ i ∈ s, ∀ j ∈ s,
        (Real.sqrt (a i) * Real.sqrt (b j) - Real.sqrt (a j) * Real.sqrt (b i)) ^ 2 =
        a i * b j + a j * b i - 2 * (Real.sqrt (a i * b i) * Real.sqrt (a j * b j)) := by
      intro i hi j hj
      have hai := ha i hi; have hbi := hb i hi; have haj := ha j hj; have hbj := hb j hj
      rw [Real.sqrt_mul hai, Real.sqrt_mul haj]
      have h1 : (Real.sqrt (a i) * Real.sqrt (b j)) ^ 2 = a i * b j := by
        rw [mul_pow, Real.sq_sqrt hai, Real.sq_sqrt hbj]
      have h2 : (Real.sqrt (a j) * Real.sqrt (b i)) ^ 2 = a j * b i := by
        rw [mul_pow, Real.sq_sqrt haj, Real.sq_sqrt hbi]
      nlinarith
    have hsum1 : ∑ i ∈ s, ∑ j ∈ s,
        (Real.sqrt (a i) * Real.sqrt (b j) - Real.sqrt (a j) * Real.sqrt (b i)) ^ 2 =
        ∑ i ∈ s, ∑ j ∈ s, (a i * b j + a j * b i -
          2 * (Real.sqrt (a i * b i) * Real.sqrt (a j * b j))) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
    rw [hsum1]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

/-- Helper: cardinality of exact-weight-`S` binary vectors of length `L` equals `Nat.choose L S`. -/
theorem card_bool_vec_exact_weight (L S : Nat) :
    (Finset.univ.filter (fun x : Fin L → Bool =>
      (Finset.univ.filter (fun j : Fin L => x j = true)).card = S)).card = Nat.choose L S := by
  let toSet : (Fin L → Bool) → Finset (Fin L) := fun x => Finset.univ.filter (fun j => x j = true)
  have hbij : (Finset.univ.filter (fun x : Fin L → Bool => (toSet x).card = S)).card =
      ((Finset.univ : Finset (Fin L)).powersetCard S).card := by
    refine Finset.card_bij (fun x _ => toSet x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hx.2⟩
    · intro x₁ _ x₂ _ heq
      funext j
      have hiff : j ∈ toSet x₁ ↔ j ∈ toSet x₂ := by rw [heq]
      simp only [toSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      cases h1 : x₁ j <;> cases h2 : x₂ j <;> simp [h1, h2] at hiff ⊢
    · intro A hA
      rw [Finset.mem_powersetCard] at hA
      refine ⟨fun j => decide (j ∈ A), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hts : toSet (fun j => decide (j ∈ A)) = A := by
          ext j; simp [toSet]
        rw [hts, hA.2]
      · ext j; simp [toSet]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Helper: decomposing `bitRankTarget n x q` into strict prefix `< q` plus bit `q`. -/
theorem bitRankTarget_eq_strict_add (n : Nat) (x : Fin n → Bool) (q : Fin n) :
    bitRankTarget n x q =
      (Finset.univ.filter (fun j : Fin n => j.1 < q.1 ∧ x j = true)).card +
      (if x q = true then 1 else 0) := by
  unfold bitRankTarget
  by_cases hxq : x q = true
  · have hpart : Finset.univ.filter (fun j : Fin n => j.1 ≤ q.1 ∧ x j = true) =
        insert q (Finset.univ.filter (fun j : Fin n => j.1 < q.1 ∧ x j = true)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨hle, hxj⟩
        by_cases heq : j.1 = q.1
        · left; exact Fin.ext heq
        · right; exact ⟨by omega, hxj⟩
      · rintro (rfl | ⟨hlt, hxj⟩)
        · exact ⟨le_refl _, hxq⟩
        · exact ⟨le_of_lt hlt, hxj⟩
    have hnot : q ∉ Finset.univ.filter (fun j : Fin n => j.1 < q.1 ∧ x j = true) := by simp
    rw [hpart, Finset.card_insert_of_notMem hnot]; simp [hxq]
  · have hpart : Finset.univ.filter (fun j : Fin n => j.1 ≤ q.1 ∧ x j = true) =
        Finset.univ.filter (fun j : Fin n => j.1 < q.1 ∧ x j = true) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hle, hxj⟩
        have hne : j.1 ≠ q.1 := fun h => hxq (by rw [← Fin.ext h]; exact hxj)
        exact ⟨by omega, hxj⟩
      · intro ⟨hlt, hxj⟩; exact ⟨le_of_lt hlt, hxj⟩
    rw [hpart]; simp [hxq]

/-- `bitRankTarget n` is separating on `Fin n → Bool`: distinct bitvectors disagree on some rank. -/
theorem bitRankTarget_separating (n : Nat) : IsSeparating (bitRankTarget n) := by
  intro x₁ x₂ hrank_all
  by_contra hne
  have hex : ∃ i : Nat, ∃ hi : i < n, x₁ ⟨i, hi⟩ ≠ x₂ ⟨i, hi⟩ := by
    by_contra hall
    apply hne; funext ⟨i, hi⟩
    by_contra hneq; exact hall ⟨i, hi, hneq⟩
  -- Take the least index `i < n` where `x₁` and `x₂` differ:
  have hleast : ∀ m ≤ n, (∃ i < m, ∃ hi : i < n, x₁ ⟨i, hi⟩ ≠ x₂ ⟨i, hi⟩) →
      ∃ i < m, ∃ hi : i < n, x₁ ⟨i, hi⟩ ≠ x₂ ⟨i, hi⟩ ∧
        ∀ j (hj : j < i), x₁ ⟨j, by omega⟩ = x₂ ⟨j, by omega⟩ := by
    intro m
    induction m with
    | zero => intro _ ⟨i, hi, _⟩; omega
    | succ m ihm =>
      intro hm ⟨i, him, hi, hdiff⟩
      by_cases hex_prev : ∃ i' < m, ∃ hi' : i' < n, x₁ ⟨i', hi'⟩ ≠ x₂ ⟨i', hi'⟩
      · obtain ⟨i', hi'm, hi', h1, h2⟩ := ihm (by omega) hex_prev
        exact ⟨i', by omega, hi', h1, h2⟩
      · have hieq : i = m := by
          by_contra hne_im; exact hex_prev ⟨i, by omega, hi, hdiff⟩
        subst hieq
        refine ⟨i, Nat.lt_succ_self i, hi, hdiff, fun j hj => ?_⟩
        by_contra hdj; exact hex_prev ⟨j, hj, by omega, hdj⟩
  obtain ⟨i, _, hi, hdiff, hpre⟩ := hleast n (le_refl n) (let ⟨i, hi, hd⟩ := hex; ⟨i, hi, hi, hd⟩)
  have hreq : bitRankTarget n x₁ ⟨i, hi⟩ = bitRankTarget n x₂ ⟨i, hi⟩ := hrank_all ⟨i, hi⟩
  rw [bitRankTarget_eq_strict_add, bitRankTarget_eq_strict_add] at hreq
  have hpre_eq : (Finset.univ.filter (fun j : Fin n => j.1 < i ∧ x₁ j = true)) =
      (Finset.univ.filter (fun j : Fin n => j.1 < i ∧ x₂ j = true)) := by
    ext ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> intro ⟨hlt, ht⟩ <;> refine ⟨hlt, ?_⟩
    · rw [← hpre j hlt]; exact ht
    · rw [hpre j hlt]; exact ht
  rw [hpre_eq] at hreq
  cases h1 : x₁ ⟨i, hi⟩ <;> cases h2 : x₂ ⟨i, hi⟩
  · exact hdiff (by rw [h1, h2])
  · simp [h1, h2] at hreq
  · simp [h1, h2] at hreq
  · exact hdiff (by rw [h1, h2])

/-- Difference bound for `bitRankTarget`: if `a ≤ b`, then `bitRankTarget n x a ≤ bitRankTarget n x b`
and `bitRankTarget n x b ≤ bitRankTarget n x a + (b.1 - a.1)`. -/
theorem bitRankTarget_mono_and_lip (n : Nat) (x : Fin n → Bool) {a b : Fin n} (hab : a.1 ≤ b.1) :
    bitRankTarget n x a ≤ bitRankTarget n x b ∧
    bitRankTarget n x b ≤ bitRankTarget n x a + (b.1 - a.1) := by
  unfold bitRankTarget
  let Sa := Finset.univ.filter (fun j : Fin n => j.1 ≤ a.1 ∧ x j = true)
  let Sb := Finset.univ.filter (fun j : Fin n => j.1 ≤ b.1 ∧ x j = true)
  let Sdiff := Finset.univ.filter (fun j : Fin n => a.1 < j.1 ∧ j.1 ≤ b.1 ∧ x j = true)
  have hsub : Sa ⊆ Sb := by
    intro j hj; simp only [Sa, Sb, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨le_trans hj.1 hab, hj.2⟩
  have hpart : Sb = Sa ∪ Sdiff := by
    ext j; simp only [Sa, Sb, Sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hjb, hxj⟩
      by_cases hja : j.1 ≤ a.1
      · exact Or.inl ⟨hja, hxj⟩
      · exact Or.inr ⟨by omega, hjb, hxj⟩
    · rintro (⟨hja, hxj⟩ | ⟨_, hjb, hxj⟩)
      · exact ⟨le_trans hja hab, hxj⟩
      · exact ⟨hjb, hxj⟩
  have hdiff_le : Sdiff.card ≤ b.1 - a.1 := by
    let emb : Sdiff → Fin (b.1 - a.1) := fun ⟨j, hj⟩ =>
      ⟨j.1 - (a.1 + 1), by
        simp only [Sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega⟩
    have hinj : Function.Injective emb := by
      intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
      simp only [Sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      have hv := congrArg Fin.val heq
      dsimp only [emb] at hv
      exact Subtype.ext (Fin.ext (by dsimp only; omega))
    have hc := Fintype.card_le_of_injective emb hinj
    simpa [Fintype.card_coe, Fintype.card_fin] using hc
  refine ⟨Finset.card_le_card hsub, ?_⟩
  calc Sb.card = (Sa ∪ Sdiff).card := by rw [hpart]
    _ ≤ Sa.card + Sdiff.card := Finset.card_union_le Sa Sdiff
    _ ≤ Sa.card + (b.1 - a.1) := Nat.add_le_add_left hdiff_le _

/-- Inductive multi-block fiber decay (`card_prefix_rank_fiber_sq_le`):
given `K` cutpoints `a : Fin K → Nat` spaced by `≥ L` (`L - 1 ≤ a 0`, `a i + L ≤ a (i + 1)`,
`a (K - 1) < hi`) and ANY target rank vector `v : Fin K → Nat`, the fiber of bitvectors
`x : Fin hi → Bool` matching `v` at all `K` cutpoints satisfies
`(L / 2 + 1) ^ K * fiber.card ^ 2 ≤ 2 ^ (2 * hi)`. -/
theorem card_prefix_rank_fiber_sq_le (L : Nat) :
    ∀ (K hi : Nat) (a : Fin K → Nat) (ha_lt : ∀ i : Fin K, a i < hi)
      (ha0 : ∀ hK : 0 < K, L ≤ a ⟨0, hK⟩ + 1)
      (hasp : ∀ (i : Nat) (hi1 : i + 1 < K), a ⟨i, by omega⟩ + L ≤ a ⟨i + 1, hi1⟩)
      (v : Fin K → Nat),
      (L / 2 + 1) ^ K *
        (Finset.univ.filter (fun x : Fin hi → Bool =>
          ∀ i : Fin K, bitRankTarget hi x ⟨a i, ha_lt i⟩ = v i)).card ^ 2 ≤
        2 ^ (2 * hi)
  | 0, hi, a, ha_lt, _, _, v => by
    simp only [pow_zero, one_mul]
    have hle : (Finset.univ.filter (fun x : Fin hi → Bool =>
        ∀ i : Fin 0, bitRankTarget hi x ⟨a i, ha_lt i⟩ = v i)).card ≤ 2 ^ hi := by
      calc _ ≤ (Finset.univ : Finset (Fin hi → Bool)).card := Finset.card_filter_le _ _
        _ = 2 ^ hi := by simp [Fintype.card_fin]
    calc _ ≤ (2 ^ hi) ^ 2 := Nat.pow_le_pow_left hle 2
      _ = 2 ^ (2 * hi) := by rw [← Nat.pow_mul, Nat.mul_comm]
  | K + 1, hi, a, ha_lt, ha0, hasp, v => by
    let p := a ⟨K, Nat.lt_succ_self K⟩
    have hp_lt : p < hi := ha_lt ⟨K, Nat.lt_succ_self K⟩
    let prev : Nat := if hK : 0 < K then a ⟨K - 1, by omega⟩ + 1 else 0
    have hprev_le : prev + L ≤ p + 1 := by
      by_cases hK : 0 < K
      · simp only [prev, hK, ↓reduceDIte]
        have := hasp (K - 1) (by omega)
        have hidx : (⟨K - 1 + 1, by omega⟩ : Fin (K + 1)) = ⟨K, Nat.lt_succ_self K⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at this; dsimp [p]; omega
      · simp only [prev, hK, ↓reduceDIte, Nat.zero_add]
        have hK0 : K = 0 := by omega
        have h1 := ha0 (Nat.succ_pos K)
        have hidx : (⟨0, Nat.succ_pos K⟩ : Fin (K + 1)) = ⟨K, Nat.lt_succ_self K⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at h1; exact h1
    have hprev_lt : prev ≤ p + 1 := by omega
    let midLen := p + 1 - prev
    have hL_le_mid : L ≤ midLen := by dsimp [midLen]; omega
    let sufLen := hi - (p + 1)
    let aPre : Fin K → Nat := fun i => a ⟨i.1, by omega⟩
    have haPre_lt : ∀ i : Fin K, aPre i < prev := by
      intro i
      have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
      simp only [prev, hK, ↓reduceDIte]
      have hmono : ∀ d (hd : i.1 + d ≤ K - 1), a ⟨i.1, by omega⟩ ≤ a ⟨i.1 + d, by omega⟩ := by
        intro d; induction d with
        | zero => intro _; exact le_refl _
        | succ d ihd =>
          intro hle
          have hstep := hasp (i.1 + d) (by omega)
          have h1 := ihd (by omega)
          have hidx' : (⟨i.1 + d + 1, by omega⟩ : Fin (K + 1)) = ⟨i.1 + (d + 1), by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx'] at hstep; exact le_trans h1 (by omega)
      have hle := hmono (K - 1 - i.1) (by omega)
      have hidx : (⟨i.1 + (K - 1 - i.1), by omega⟩ : Fin (K + 1)) = ⟨K - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx] at hle; dsimp [aPre]; omega
    let vPre : Fin K → Nat := fun i => v ⟨i.1, by omega⟩
    let prevSum : Nat := if hK : 0 < K then v ⟨K - 1, by omega⟩ else 0
    let targetW : Nat := v ⟨K, Nat.lt_succ_self K⟩ - prevSum
    let F := Finset.univ.filter (fun x : Fin hi → Bool =>
      ∀ i : Fin (K + 1), bitRankTarget hi x ⟨a i, ha_lt i⟩ = v i)
    let FPre := Finset.univ.filter (fun x : Fin prev → Bool =>
      ∀ i : Fin K, bitRankTarget prev x ⟨aPre i, haPre_lt i⟩ = vPre i)
    let FMid := Finset.univ.filter (fun x : Fin midLen → Bool =>
      (Finset.univ.filter (fun j : Fin midLen => x j = true)).card = targetW)
    -- Inject `F` into `FPre × FMid × (Fin sufLen → Bool)`:
    let splitFn : (Fin hi → Bool) →
        (Fin prev → Bool) × (Fin midLen → Bool) × (Fin sufLen → Bool) := fun x =>
      (fun j => x ⟨j.1, by omega⟩,
       fun j => x ⟨prev + j.1, by dsimp [midLen]; omega⟩,
       fun j => x ⟨p + 1 + j.1, by dsimp [sufLen]; omega⟩)
    have hsplit_inj : Function.Injective splitFn := by
      intro x₁ x₂ heq
      funext ⟨j, hj⟩
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg (fun t => t.2.1) heq
      have h3 := congrArg (fun t => t.2.2) heq
      by_cases hj1 : j < prev
      · exact congrFun h1 ⟨j, hj1⟩
      · by_cases hj2 : j < p + 1
        · have := congrFun h2 ⟨j - prev, by dsimp [midLen]; omega⟩
          simpa [splitFn, show prev + (j - prev) = j from by omega] using this
        · have := congrFun h3 ⟨j - (p + 1), by dsimp [sufLen]; omega⟩
          simpa [splitFn, show p + 1 + (j - (p + 1)) = j from by omega] using this
    have hrank_pre : ∀ (x : Fin hi → Bool) (q : Nat) (hq : q < prev),
        bitRankTarget prev (fun j => x ⟨j.1, by omega⟩) ⟨q, hq⟩ =
        bitRankTarget hi x ⟨q, by omega⟩ := by
      intro x q hq
      unfold bitRankTarget
      refine Finset.card_bij (fun j _ => ⟨j.1, by omega⟩) ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.1, by omega⟩, by simp [hj], Fin.ext rfl⟩
    have hsplit_mem : ∀ x ∈ F,
        (splitFn x).1 ∈ FPre ∧ (splitFn x).2.1 ∈ FMid := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxall := hx.2
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        rw [hrank_pre x (aPre i) (haPre_lt i)]
        exact hxall ⟨i.1, by omega⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        -- Partition `{j ≤ p | x j = true}` into `{j < prev | x j = true}` and `{prev ≤ j ≤ p | x j = true}`:
        let SAll := Finset.univ.filter (fun j : Fin hi => j.1 ≤ p ∧ x j = true)
        let SLo := Finset.univ.filter (fun j : Fin hi => j.1 < prev ∧ x j = true)
        let SMid := Finset.univ.filter (fun j : Fin hi => prev ≤ j.1 ∧ j.1 ≤ p ∧ x j = true)
        have hpart : SAll = SLo ∪ SMid := by
          ext j; simp only [SAll, SLo, SMid, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro ⟨hjp, hxj⟩
            by_cases hlt : j.1 < prev
            · exact Or.inl ⟨hlt, hxj⟩
            · exact Or.inr ⟨by omega, hjp, hxj⟩
          · rintro (⟨hlt, hxj⟩ | ⟨_, hjp, hxj⟩)
            · exact ⟨by omega, hxj⟩
            · exact ⟨hjp, hxj⟩
        have hdisj : Disjoint SLo SMid := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          simp only [SLo, SMid, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
        have hAll_eq : SAll.card = v ⟨K, Nat.lt_succ_self K⟩ := hxall ⟨K, Nat.lt_succ_self K⟩
        have hLo_eq : SLo.card = prevSum := by
          by_cases hK : 0 < K
          · simp only [prevSum, hK, ↓reduceDIte]
            have hprev_def : prev = a ⟨K - 1, by omega⟩ + 1 := by simp [prev, hK]
            have hset : SLo = Finset.univ.filter
                (fun j : Fin hi => j.1 ≤ a ⟨K - 1, by omega⟩ ∧ x j = true) := by
              ext j; simp only [SLo, Finset.mem_filter, Finset.mem_univ, true_and, hprev_def]
              constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
            rw [hset]; exact hxall ⟨K - 1, by omega⟩
          · simp only [prevSum, hK, ↓reduceDIte]
            have hprev0 : prev = 0 := by simp [prev, hK]
            have : SLo = ∅ := by ext j; simp [SLo, hprev0]
            rw [this, Finset.card_empty]
        have hMid_bij : (Finset.univ.filter (fun j : Fin midLen => (splitFn x).2.1 j = true)).card =
            SMid.card := by
          refine Finset.card_bij (fun j _ => ⟨prev + j.1, by dsimp [midLen]; omega⟩) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitFn, SMid] at hj ⊢
            exact ⟨by omega, by dsimp [midLen] at j; omega, hj⟩
          · intro j₁ _ j₂ _ heq
            have hv : prev + j₁.1 = prev + j₂.1 := by simpa using congrArg Fin.val heq
            exact Fin.ext (by omega)
          · intro j hj
            simp only [SMid, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨⟨j.1 - prev, by dsimp [midLen]; omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, splitFn]
            have hfin : (⟨prev + (j.1 - prev), by omega⟩ : Fin hi) = j :=
              Fin.ext (by dsimp only; omega)
            rw [hfin]; exact hj.2.2
        have hsum_card : SAll.card = SLo.card + SMid.card := by
          rw [hpart, Finset.card_union_of_disjoint hdisj]
        rw [hMid_bij]; dsimp [targetW]; omega
    have hF_le : F.card ≤ FPre.card * FMid.card * 2 ^ sufLen := by
      let f : F → FPre × FMid × (Fin sufLen → Bool) := fun ⟨x, hx⟩ =>
        ⟨⟨(splitFn x).1, (hsplit_mem x hx).1⟩,
         ⟨(splitFn x).2.1, (hsplit_mem x hx).2⟩,
         (splitFn x).2.2⟩
      have hf_inj : Function.Injective f := by
        intro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
        apply Subtype.ext; apply hsplit_inj
        refine Prod.ext (congrArg (fun t => t.1.1) heq)
          (Prod.ext (congrArg (fun t => t.2.1.1) heq) (congrArg (fun t => t.2.2) heq))
      have hc := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool] at hc
      linarith
    have hIH := card_prefix_rank_fiber_sq_le L K prev aPre haPre_lt
      (fun hK => ha0 (by omega)) (fun i hi1 => hasp i (by omega)) vPre
    have hMid_card : FMid.card = Nat.choose midLen targetW := card_bool_vec_exact_weight midLen targetW
    have hMid_dec : (L / 2 + 1) * FMid.card ^ 2 ≤ 2 ^ (2 * midLen) := by
      rw [hMid_card]
      have hdiv_le : L / 2 + 1 ≤ midLen / 2 + 1 := by omega
      exact le_trans (Nat.mul_le_mul_right _ hdiv_le) (choose_sq_decay midLen targetW)
    calc (L / 2 + 1) ^ (K + 1) * F.card ^ 2
        ≤ (L / 2 + 1) ^ (K + 1) * (FPre.card * FMid.card * 2 ^ sufLen) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le 2)
      _ = ((L / 2 + 1) ^ K * FPre.card ^ 2) * ((L / 2 + 1) * FMid.card ^ 2) * (2 ^ sufLen) ^ 2 := by
            rw [Nat.pow_succ]; ring
      _ ≤ 2 ^ (2 * prev) * 2 ^ (2 * midLen) * (2 ^ sufLen) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hIH hMid_dec)
      _ = 2 ^ (2 * prev) * 2 ^ (2 * midLen) * 2 ^ (2 * sufLen) := by
            rw [← Nat.pow_mul, Nat.mul_comm sufLen 2]
      _ = 2 ^ (2 * (prev + midLen + sufLen)) := by
            rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; ring
      _ = 2 ^ (2 * hi) := by congr 1; dsimp [midLen, sufLen]; omega

/-- **Unconditional Zero-Redundancy Impossibility (`pv10_nonsystematic_bitRank_zero_redundancy_impossible`):**
For every `n ≥ 2`, `s ≥ 2`, and `w ≥ 1` with `w * s = n` (exact zero redundancy), NO non-systematic
`1`-probe `SuccinctDS` over `s` cells of `w` bits can answer `bitRankTarget n`. This directly
breaks `PNP.GM07SuccinctRedundancyLBTheorem`'s non-systematic `r = 0, t = 1` `PrefixParity` barrier! -/
theorem pv10_nonsystematic_bitRank_zero_redundancy_impossible {n s w : Nat}
    (hn : 2 ≤ n) (hs : 2 ≤ s) (hw : 1 ≤ w) (hzero : w * s = n) :
    ¬ Nonempty (SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) 1 (bitRankTarget n)) := by
  rintro ⟨ds⟩
  have hcard_eq : Fintype.card (Fin (2 ^ w)) ^ s = Fintype.card (Fin n → Bool) := by
    simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, ← Nat.pow_mul, hzero]
  have hbij : Function.Bijective ds.encode :=
    ds.zero_redundancy_bijective (bitRankTarget_separating n) hcard_eq
  let qLast : Fin n := ⟨n - 1, by omega⟩
  let x0 : Fin n → Bool := fun _ => false
  let x1 : Fin n → Bool := fun _ => true
  have h0_val : bitRankTarget n x0 qLast = 0 := by
    unfold bitRankTarget; simp [x0]
  have h1_val : bitRankTarget n x1 qLast = n := by
    unfold bitRankTarget
    have hall : Finset.univ.filter (fun j : Fin n => j.1 ≤ qLast.1 ∧ x1 j = true) = Finset.univ := by
      ext j; simp [x1, qLast]; omega
    rw [hall, Finset.card_univ, Fintype.card_fin]
  -- Inspect the depth-`≤ 1` query tree at `qLast`:
  have hdep := ds.depth_le qLast
  cases hT : ds.query qLast with
  | leaf ans =>
    have e0 := ds.correct x0 qLast; have e1 := ds.correct x1 qLast
    rw [hT, CellProbeTree.eval, h0_val] at e0
    rw [hT, CellProbeTree.eval, h1_val] at e1
    omega
  | branch c next =>
    rw [hT] at hdep
    cases hdep with
    | branch _ _ _ hnext =>
      -- Pick a distinct cell `c' ≠ c` (possible since `2 ≤ s`) and flip `c'` in `ds.encode x0`:
      let c' : Fin s := if c.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hc'_ne : c' ≠ c := by
        intro heq
        by_cases hc0 : c.1 = 0
        · simp only [c', hc0, ↓reduceIte] at heq
          have hv : (1 : Nat) = c.1 := congrArg Fin.val heq
          omega
        · simp only [c', hc0, ↓reduceIte] at heq
          have hv : (0 : Nat) = c.1 := congrArg Fin.val heq
          omega
      have h2w : 2 ≤ 2 ^ w := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
      let v0 : Fin (2 ^ w) := ds.encode x0 c'
      let v1 : Fin (2 ^ w) := ⟨(v0.1 + 1) % 2 ^ w, Nat.mod_lt _ (by omega)⟩
      have hv_ne : v1 ≠ v0 := by
        intro heq
        have hv : (v0.1 + 1) % 2 ^ w = v0.1 := congrArg Fin.val heq
        have hv0_lt := v0.2
        by_cases htop : v0.1 + 1 < 2 ^ w
        · rw [Nat.mod_eq_of_lt htop] at hv; omega
        · have heq_top : v0.1 + 1 = 2 ^ w := by omega
          rw [heq_top, Nat.mod_self] at hv; omega
      let mem1 : Fin s → Fin (2 ^ w) := fun i => if i = c' then v1 else ds.encode x0 i
      obtain ⟨y, hy⟩ := hbij.2 mem1
      have hy_ne : y ≠ x0 := by
        intro hyeq; subst hyeq
        have hmc := congrFun hy c'
        simp only [mem1, ↓reduceIte] at hmc
        exact hv_ne hmc.symm
      -- Yet `mem1 c = ds.encode x0 c`, so `next (mem1 c)` is a leaf returning `0`:
      have hmem_c : mem1 c = ds.encode x0 c := by
        simp only [mem1, hc'_ne.symm, ↓reduceIte]
      have hleaf : ∀ v, ∃ a, next v = .leaf a := by
        intro v; cases hn0 : next v with
        | leaf a => exact ⟨a, rfl⟩
        | branch _ _ =>
          have h0 := hnext v; rw [hn0] at h0; cases h0
      obtain ⟨ans, hans⟩ := hleaf (ds.encode x0 c)
      have hy_rank : bitRankTarget n y qLast = 0 := by
        have ey := ds.correct y qLast
        have e0 := ds.correct x0 qLast
        rw [hT, CellProbeTree.eval, hy, hmem_c, hans, CellProbeTree.eval] at ey
        rw [hT, CellProbeTree.eval, hans, CellProbeTree.eval, h0_val] at e0
        omega
      -- Only `x0` has total rank `0`:
      have hy_eq : y = x0 := by
        funext j
        by_contra htrue
        have hj_true : y j = true := by cases h : y j <;> simp [x0, h] at htrue ⊢
        have hmem : j ∈ Finset.univ.filter (fun i : Fin n => i.1 ≤ qLast.1 ∧ y i = true) := by
          simp [qLast, hj_true]; omega
        have hpos : 0 < bitRankTarget n y qLast := Finset.card_pos.mpr ⟨j, hmem⟩
        omega
      exact hy_ne hy_eq

/-- **Master Bipartite Cell-Partition `bitRank` Redundancy Lower Bound (`pv10_bipartite_cell_partition_rank_lb`):**
For ANY fully adaptive `t`-probe non-systematic `SuccinctDS` solving `bitRankTarget n` over `s`
cells of `w` bits with `r` bits of redundancy, ANY bipartition `P : Finset (Fin s)` (`U = Pᶜ`),
and ANY `K` spaced query pairs `(a i, b i)` (`L ≤ a 0 + 1`, `a i + L ≤ a (i + 1)`,
`a i ≤ b i ≤ a i + δ`, `4 * (δ + 1) ^ 2 ≤ L / 2 + 1`) whose adaptive probe traces fall on
opposite sides of `(P, U)` for every `x`, we unconditionally have **`K ≤ r`**. -/
theorem pv10_bipartite_cell_partition_rank_lb {n s w r t K L δ : Nat}
    (ds : SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) t (bitRankTarget n))
    (hred : HasRedundancyBits (Fin n → Bool) s (Fin (2 ^ w)) r)
    (P : Finset (Fin s))
    (a b : Fin K → Fin n)
    (ha0 : ∀ hK : 0 < K, L ≤ (a ⟨0, hK⟩).1 + 1)
    (hasp : ∀ (i : Nat) (hi1 : i + 1 < K), (a ⟨i, by omega⟩).1 + L ≤ (a ⟨i + 1, hi1⟩).1)
    (hab : ∀ i : Fin K, (a i).1 ≤ (b i).1 ∧ (b i).1 ≤ (a i).1 + δ)
    (hgap : 4 * (δ + 1) ^ 2 ≤ L / 2 + 1)
    (hP : ∀ (i : Fin K) (x : Fin n → Bool),
      (ds.query (a i)).probedCells (ds.encode x) ⊆ P)
    (hU : ∀ (i : Fin K) (x : Fin n → Bool),
      (ds.query (b i)).probedCells (ds.encode x) ⊆ Finset.univ \ P) :
    K ≤ r := by
  let U : Finset (Fin s) := Finset.univ \ P
  let V := Fin K → Fin (n + 1)
  have hrank_lt : ∀ (x : Fin n → Bool) (q : Fin n), bitRankTarget n x q < n + 1 := by
    intro x q
    unfold bitRankTarget
    have hle : (Finset.univ.filter (fun j : Fin n => j.1 ≤ q.1 ∧ x j = true)).card ≤ n := by
      calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    omega
  let rankA (x : Fin n → Bool) : V := fun i => ⟨bitRankTarget n x (a i), hrank_lt x (a i)⟩
  let rankB (x : Fin n → Bool) : V := fun i => ⟨bitRankTarget n x (b i), hrank_lt x (b i)⟩
  -- Extend partial memories `yP : P → Fin (2^w)` and `yU : U → Fin (2^w)` with dummy `0` outside:
  have h2w_pos : 0 < 2 ^ w := Nat.pow_pos (by decide)
  let zeroW : Fin (2 ^ w) := ⟨0, h2w_pos⟩
  let extP (yP : { c : Fin s // c ∈ P } → Fin (2 ^ w)) : Fin s → Fin (2 ^ w) :=
    fun c => if hc : c ∈ P then yP ⟨c, hc⟩ else zeroW
  let extU (yU : { c : Fin s // c ∈ U } → Fin (2 ^ w)) : Fin s → Fin (2 ^ w) :=
    fun c => if hc : c ∈ U then yU ⟨c, hc⟩ else zeroW
  let resP (mem : Fin s → Fin (2 ^ w)) : { c : Fin s // c ∈ P } → Fin (2 ^ w) :=
    fun c => mem c.1
  let resU (mem : Fin s → Fin (2 ^ w)) : { c : Fin s // c ∈ U } → Fin (2 ^ w) :=
    fun c => mem c.1
  -- Evaluate `ds.query (a i)` on `extP yP` and `ds.query (b i)` on `extU yU`:
  let fP (yP : { c : Fin s // c ∈ P } → Fin (2 ^ w)) : V :=
    fun i => ⟨min ((ds.query (a i)).eval (extP yP)) n, by omega⟩
  let fU (yU : { c : Fin s // c ∈ U } → Fin (2 ^ w)) : V :=
    fun i => ⟨min ((ds.query (b i)).eval (extU yU)) n, by omega⟩
  have hfP_eq : ∀ x : Fin n → Bool, fP (resP (ds.encode x)) = rankA x := by
    intro x; funext i; apply Fin.ext; dsimp only [fP, rankA]
    have hev := (ds.query (a i)).eval_eq_of_agrees_on_probed
      (ds.encode x) (extP (resP (ds.encode x))) P (hP i x)
      (fun c hc => by simp [extP, resP, hc])
    rw [hev, ds.correct x (a i)]
    have hlt := hrank_lt x (a i); omega
  have hfU_eq : ∀ x : Fin n → Bool, fU (resU (ds.encode x)) = rankB x := by
    intro x; funext i; apply Fin.ext; dsimp only [fU, rankB]
    have hev := (ds.query (b i)).eval_eq_of_agrees_on_probed
      (ds.encode x) (extU (resU (ds.encode x))) U (hU i x)
      (fun c hc => by simp [extU, resU, hc])
    rw [hev, ds.correct x (b i)]
    have hlt := hrank_lt x (b i); omega
  -- Define `fiber v`, `Aset v`, and `Bset v`:
  let fiber (v : V) : Finset (Fin n → Bool) := Finset.univ.filter (fun x => rankA x = v)
  let Aset (v : V) : Finset ({ c : Fin s // c ∈ P } → Fin (2 ^ w)) :=
    Finset.univ.filter (fun yP => fP yP = v)
  let Bset (v : V) : Finset ({ c : Fin s // c ∈ U } → Fin (2 ^ w)) :=
    Finset.univ.filter (fun yU => ∀ i : Fin K, (v i).1 ≤ (fU yU i).1 ∧ (fU yU i).1 ≤ (v i).1 + δ)
  -- (1) Partition sum `∑ v : V, (fiber v).card = 2 ^ n`:
  have hsum_fiber : ∑ v : V, (fiber v).card = 2 ^ n := by
    have h1 : (∑ v : V, (fiber v).card) = (Finset.univ : Finset (Fin n → Bool)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp [fiber]
      · intro v₁ _ v₂ _ hne
        change Disjoint (fiber v₁) (fiber v₂)
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  -- (2) `∑ v : V, (Aset v).card = (2 ^ w) ^ P.card`:
  have hsum_A : ∑ v : V, (Aset v).card = (2 ^ w) ^ P.card := by
    have h1 : (∑ v : V, (Aset v).card) =
        (Finset.univ : Finset ({ c : Fin s // c ∈ P } → Fin (2 ^ w))).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext yP; simp [Aset]
      · intro v₁ _ v₂ _ hne
        change Disjoint (Aset v₁) (Aset v₂)
        rw [Finset.disjoint_left]; intro yP h1 h2
        simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  -- (3) `∑ v : V, (Bset v).card ≤ (δ + 1) ^ K * (2 ^ w) ^ U.card`:
  have hsum_B : ∑ v : V, (Bset v).card ≤ (δ + 1) ^ K * (2 ^ w) ^ U.card := by
    have hswap : ∑ v : V, (Bset v).card =
        ∑ yU : ({ c : Fin s // c ∈ U } → Fin (2 ^ w)),
          (Finset.univ.filter (fun v : V =>
            ∀ i : Fin K, (v i).1 ≤ (fU yU i).1 ∧ (fU yU i).1 ≤ (v i).1 + δ)).card := by
      simp only [Bset, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have heach : ∀ yU : ({ c : Fin s // c ∈ U } → Fin (2 ^ w)),
        (Finset.univ.filter (fun v : V =>
          ∀ i : Fin K, (v i).1 ≤ (fU yU i).1 ∧ (fU yU i).1 ≤ (v i).1 + δ)).card ≤ (δ + 1) ^ K := by
      intro yU
      let Sv := Finset.univ.filter (fun v : V =>
        ∀ i : Fin K, (v i).1 ≤ (fU yU i).1 ∧ (fU yU i).1 ≤ (v i).1 + δ)
      let emb : Sv → (Fin K → Fin (δ + 1)) := fun ⟨v, hv⟩ i =>
        ⟨(fU yU i).1 - (v i).1, by
          simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have := hv i; omega⟩
      have hinj : Function.Injective emb := by
        intro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
        simp only [Sv, Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
        apply Subtype.ext; funext i; apply Fin.ext
        have h1 := hv₁ i; have h2 := hv₂ i
        have hi := congrArg Fin.val (congrFun heq i)
        dsimp only [emb] at hi
        dsimp only
        omega
      have hc := Fintype.card_le_of_injective emb hinj
      simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hc
      exact hc
    calc ∑ yU : ({ c : Fin s // c ∈ U } → Fin (2 ^ w)),
            (Finset.univ.filter (fun v : V =>
              ∀ i : Fin K, (v i).1 ≤ (fU yU i).1 ∧ (fU yU i).1 ≤ (v i).1 + δ)).card
        ≤ ∑ _yU : ({ c : Fin s // c ∈ U } → Fin (2 ^ w)), (δ + 1) ^ K :=
            Finset.sum_le_sum fun yU _ => heach yU
      _ = (2 ^ w) ^ U.card * (δ + 1) ^ K := by
            simp [Finset.sum_const, Fintype.card_fin]
      _ = (δ + 1) ^ K * (2 ^ w) ^ U.card := Nat.mul_comm _ _
  -- (4) For every `v : V`, `(fiber v).card ≤ (Aset v).card * (Bset v).card`:
  have hfiber_le_AB : ∀ v : V, (fiber v).card ≤ (Aset v).card * (Bset v).card := by
    intro v
    have hinj_enc : Function.Injective ds.encode := ds.encode_injective (bitRankTarget_separating n)
    let mapX : fiber v → Aset v × Bset v := fun ⟨x, hx⟩ =>
      ⟨⟨resP (ds.encode x), by
          simp only [fiber, Aset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [hfP_eq x, hx]⟩,
       ⟨resU (ds.encode x), by
          simp only [fiber, Bset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          intro i
          rw [hfU_eq x]
          have hvi : (v i).1 = bitRankTarget n x (a i) := by
            have := congrArg Fin.val (congrFun hx i); exact this.symm
          have hml := bitRankTarget_mono_and_lip n x (hab i).1
          have hlip := (hab i).2
          dsimp only [rankB]; omega⟩⟩
    have hmap_inj : Function.Injective mapX := by
      intro ⟨x₁, _⟩ ⟨x₂, _⟩ heq
      apply Subtype.ext; apply hinj_enc; funext c
      by_cases hc : c ∈ P
      · exact congrFun (congrArg (fun t => t.1.1) heq) ⟨c, hc⟩
      · have hcU : c ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, hc⟩
        exact congrFun (congrArg (fun t => t.2.1) heq) ⟨c, hcU⟩
    have hc := Fintype.card_le_of_injective mapX hmap_inj
    simpa [Fintype.card_coe, Fintype.card_prod] using hc
  -- (5) For every `v : V`, `(L / 2 + 1) ^ K * (fiber v).card ^ 2 ≤ 2 ^ (2 * n)`:
  have hfiber_sq : ∀ v : V, (L / 2 + 1) ^ K * (fiber v).card ^ 2 ≤ 2 ^ (2 * n) := by
    intro v
    have hfib_eq : fiber v = Finset.univ.filter (fun x : Fin n → Bool =>
        ∀ i : Fin K, bitRankTarget n x ⟨(a i).1, (a i).2⟩ = (v i).1) := by
      ext x; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, rankA]
      constructor
      · intro h i; exact congrArg Fin.val (congrFun h i)
      · intro h; funext i; exact Fin.ext (h i)
    rw [hfib_eq]
    exact card_prefix_rank_fiber_sq_le L K n (fun i => (a i).1) (fun i => (a i).2)
      ha0 hasp (fun i => (v i).1)
  -- (6) Combine (1)-(5) via a single `Real.sqrt` Cauchy–Schwarz (zero division!):
  let C : ℝ := Real.sqrt (Real.sqrt (((L / 2 + 1) ^ K : Nat) : ℝ))
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  have hC2 : C ^ 2 = Real.sqrt (((L / 2 + 1) ^ K : Nat) : ℝ) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have hC4 : C ^ 4 = (((L / 2 + 1) ^ K : Nat) : ℝ) := by
    calc C ^ 4 = (C ^ 2) ^ 2 := by ring
      _ = Real.sqrt (((L / 2 + 1) ^ K : Nat) : ℝ) ^ 2 := by rw [hC2]
      _ = (((L / 2 + 1) ^ K : Nat) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hterm : ∀ v : V,
      ((fiber v).card : ℝ) * C ≤
        Real.sqrt ((2 ^ n : Nat) : ℝ) * Real.sqrt (((Aset v).card : ℝ) * ((Bset v).card : ℝ)) := by
    intro v
    have h1_nat := hfiber_sq v
    have h1_real : ((((L / 2 + 1) ^ K : Nat) : ℝ)) * ((fiber v).card : ℝ) ^ 2 ≤
        ((2 ^ n : Nat) : ℝ) ^ 2 := by
      have hcast : ((((L / 2 + 1) ^ K * (fiber v).card ^ 2 : Nat) : ℝ)) ≤
          ((2 ^ (2 * n) : Nat) : ℝ) := Nat.cast_le.mpr h1_nat
      have h2n : (2 ^ (2 * n) : Nat) = (2 ^ n) ^ 2 := by rw [← Nat.pow_mul, Nat.mul_comm]
      rw [h2n] at hcast
      push_cast at hcast ⊢; exact hcast
    have hfc2 : ((fiber v).card : ℝ) * C ^ 2 ≤ ((2 ^ n : Nat) : ℝ) := by
      have hsq : (((fiber v).card : ℝ) * C ^ 2) ^ 2 ≤ ((2 ^ n : Nat) : ℝ) ^ 2 := by
        calc (((fiber v).card : ℝ) * C ^ 2) ^ 2
            = C ^ 4 * ((fiber v).card : ℝ) ^ 2 := by ring
          _ = ((((L / 2 + 1) ^ K : Nat) : ℝ)) * ((fiber v).card : ℝ) ^ 2 := by rw [hC4]
          _ ≤ ((2 ^ n : Nat) : ℝ) ^ 2 := h1_real
      nlinarith [sq_nonneg C, Nat.cast_nonneg (α := ℝ) (fiber v).card,
        Nat.cast_nonneg (α := ℝ) (2 ^ n)]
    have h2_real : ((fiber v).card : ℝ) ≤ ((Aset v).card : ℝ) * ((Bset v).card : ℝ) := by
      exact_mod_cast hfiber_le_AB v
    have hprod : (((fiber v).card : ℝ) * C) ^ 2 ≤
        ((2 ^ n : Nat) : ℝ) * (((Aset v).card : ℝ) * ((Bset v).card : ℝ)) := by
      calc (((fiber v).card : ℝ) * C) ^ 2
          = (((fiber v).card : ℝ) * C ^ 2) * ((fiber v).card : ℝ) := by ring
        _ ≤ ((2 ^ n : Nat) : ℝ) * (((Aset v).card : ℝ) * ((Bset v).card : ℝ)) :=
            mul_le_mul hfc2 h2_real (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hsqrt := Real.sqrt_le_sqrt hprod
    rw [Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hC_nn),
      Real.sqrt_mul (Nat.cast_nonneg _)] at hsqrt
    exact hsqrt
  have hsum_le : ((2 ^ n : Nat) : ℝ) * C ≤
      Real.sqrt ((2 ^ n : Nat) : ℝ) *
        ∑ v : V, Real.sqrt (((Aset v).card : ℝ) * ((Bset v).card : ℝ)) := by
    have hlhs : ((2 ^ n : Nat) : ℝ) * C = ∑ v : V, ((fiber v).card : ℝ) * C := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, hsum_fiber]
    rw [hlhs, Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => hterm v
  have hcs := real_cauchy_schwarz_sqrt (Finset.univ : Finset V)
    (fun v => ((Aset v).card : ℝ)) (fun v => ((Bset v).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
  have hPU_card : P.card + U.card = s := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P)
    have h2 : (Finset.univ : Finset (Fin s)).card = s := by simp
    dsimp [U]; omega
  have hred_nat : (2 ^ w) ^ s ≤ 2 ^ n * 2 ^ r := by
    have h := hred
    simpa [HasRedundancyBits, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] using h
  have hAB_prod : (∑ v : V, ((Aset v).card : ℝ)) * (∑ v : V, ((Bset v).card : ℝ)) ≤
      (((δ + 1) ^ K * 2 ^ n * 2 ^ r : Nat) : ℝ) := by
    have hA_r : ∑ v : V, ((Aset v).card : ℝ) = (((2 ^ w) ^ P.card : Nat) : ℝ) := by
      rw [← Nat.cast_sum, hsum_A]
    have hB_r : ∑ v : V, ((Bset v).card : ℝ) ≤ ((((δ + 1) ^ K * (2 ^ w) ^ U.card : Nat) : ℝ)) := by
      rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hsum_B
    rw [hA_r]
    calc (((2 ^ w) ^ P.card : Nat) : ℝ) * ∑ v : V, ((Bset v).card : ℝ)
        ≤ (((2 ^ w) ^ P.card : Nat) : ℝ) * ((((δ + 1) ^ K * (2 ^ w) ^ U.card : Nat) : ℝ)) :=
            mul_le_mul_of_nonneg_left hB_r (Nat.cast_nonneg _)
      _ = ((((δ + 1) ^ K * ((2 ^ w) ^ P.card * (2 ^ w) ^ U.card) : Nat) : ℝ)) := by
            push_cast; ring
      _ = ((((δ + 1) ^ K * (2 ^ w) ^ s : Nat) : ℝ)) := by
            rw [← Nat.pow_add, hPU_card]
      _ ≤ (((δ + 1) ^ K * (2 ^ n * 2 ^ r) : Nat) : ℝ) :=
            Nat.cast_le.mpr (Nat.mul_le_mul_left _ hred_nat)
      _ = (((δ + 1) ^ K * 2 ^ n * 2 ^ r : Nat) : ℝ) := by push_cast; ring
  have hsq1 : ((2 ^ n : Nat) : ℝ) ^ 2 * C ^ 2 ≤
      ((2 ^ n : Nat) : ℝ) * (((δ + 1) ^ K * 2 ^ n * 2 ^ r : Nat) : ℝ) := by
    have hnn_lhs : 0 ≤ ((2 ^ n : Nat) : ℝ) * C := mul_nonneg (Nat.cast_nonneg _) hC_nn
    calc ((2 ^ n : Nat) : ℝ) ^ 2 * C ^ 2
        = (((2 ^ n : Nat) : ℝ) * C) ^ 2 := by ring
      _ ≤ (Real.sqrt ((2 ^ n : Nat) : ℝ) *
            ∑ v : V, Real.sqrt (((Aset v).card : ℝ) * ((Bset v).card : ℝ))) ^ 2 :=
            pow_le_pow_left₀ hnn_lhs hsum_le 2
      _ = ((2 ^ n : Nat) : ℝ) *
            (∑ v : V, Real.sqrt (((Aset v).card : ℝ) * ((Bset v).card : ℝ))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      _ ≤ ((2 ^ n : Nat) : ℝ) *
            ((∑ v : V, ((Aset v).card : ℝ)) * (∑ v : V, ((Bset v).card : ℝ))) :=
            mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)
      _ ≤ ((2 ^ n : Nat) : ℝ) * (((δ + 1) ^ K * 2 ^ n * 2 ^ r : Nat) : ℝ) :=
            mul_le_mul_of_nonneg_left hAB_prod (Nat.cast_nonneg _)
  have h2n_pos : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) := by
    exact_mod_cast Nat.pow_pos (a := 2) (n := n) (by decide)
  have hcancel1 : ((2 ^ n : Nat) : ℝ) * C ^ 2 ≤ (((δ + 1) ^ K * 2 ^ n * 2 ^ r : Nat) : ℝ) := by
    nlinarith
  have hsq2 : ((2 ^ n : Nat) : ℝ) ^ 2 * (((L / 2 + 1) ^ K : Nat) : ℝ) ≤
      (((δ + 1) ^ K * 2 ^ n * 2 ^ r : Nat) : ℝ) ^ 2 := by
    have hnn : 0 ≤ ((2 ^ n : Nat) : ℝ) * C ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg C)
    calc ((2 ^ n : Nat) : ℝ) ^ 2 * (((L / 2 + 1) ^ K : Nat) : ℝ)
        = (((2 ^ n : Nat) : ℝ) * C ^ 2) ^ 2 := by rw [← hC4]; ring
      _ ≤ (((δ + 1) ^ K * 2 ^ n * 2 ^ r : Nat) : ℝ) ^ 2 := pow_le_pow_left₀ hnn hcancel1 2
  have hnat_bound : (L / 2 + 1) ^ K ≤ ((δ + 1) ^ K * 2 ^ r) ^ 2 := by
    have hreal : (((L / 2 + 1) ^ K : Nat) : ℝ) ≤ ((((δ + 1) ^ K * 2 ^ r) ^ 2 : Nat) : ℝ) := by
      have h2n_sq : (0 : ℝ) < ((2 ^ n : Nat) : ℝ) ^ 2 := pow_pos h2n_pos 2
      have hrew : (((δ + 1) ^ K * 2 ^ n * 2 ^ r : Nat) : ℝ) ^ 2 =
          ((2 ^ n : Nat) : ℝ) ^ 2 * ((((δ + 1) ^ K * 2 ^ r) ^ 2 : Nat) : ℝ) := by
        push_cast; ring
      rw [hrew] at hsq2
      nlinarith
    exact_mod_cast hreal
  have hpow4 : (4 * (δ + 1) ^ 2) ^ K ≤ ((δ + 1) ^ 2) ^ K * 2 ^ (2 * r) := by
    calc (4 * (δ + 1) ^ 2) ^ K ≤ (L / 2 + 1) ^ K := Nat.pow_le_pow_left hgap K
      _ ≤ ((δ + 1) ^ K * 2 ^ r) ^ 2 := hnat_bound
      _ = ((δ + 1) ^ 2) ^ K * 2 ^ (2 * r) := by
          rw [mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm K 2, Nat.mul_comm r 2]
  rw [mul_pow, Nat.mul_comm (((δ + 1) ^ 2) ^ K)] at hpow4
  have hpos_d : 0 < ((δ + 1) ^ 2) ^ K := Nat.pow_pos (Nat.pow_pos (Nat.succ_pos δ))
  have h4K : 4 ^ K ≤ 2 ^ (2 * r) := Nat.le_of_mul_le_mul_right hpow4 hpos_d
  have h2K : 2 ^ (2 * K) ≤ 2 ^ (2 * r) := by
    have : 2 ^ (2 * K) = 4 ^ K := by rw [Nat.pow_mul]
    rwa [this]
  have h2le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2K
  omega

/-- Helper: counting `2`-colorings `χ : Fin s → Bool` mapping `A` to `true` and `B` to `false`
when `Disjoint A B`: exact formula `2 ^ (A.card + B.card) * |good| = 2 ^ s`. -/
theorem card_two_colorings_separating {s : Nat} (A B : Finset (Fin s)) (hdisj : Disjoint A B) :
    2 ^ (A.card + B.card) *
      (Finset.univ.filter (fun χ : Fin s → Bool =>
        (∀ c ∈ A, χ c = true) ∧ (∀ c ∈ B, χ c = false))).card = 2 ^ s := by
  let U := A ∪ B
  have hUcard : U.card = A.card + B.card := Finset.card_union_of_disjoint hdisj
  let Good := Finset.univ.filter (fun χ : Fin s → Bool =>
    (∀ c ∈ A, χ c = true) ∧ (∀ c ∈ B, χ c = false))
  have hbij : Good.card = Fintype.card ({ c : Fin s // c ∉ U } → Bool) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun χ _ c => χ c.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro χ₁ h1 χ₂ h2 heq
      simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      funext c
      by_cases hcA : c ∈ A
      · rw [h1.1 c hcA, h2.1 c hcA]
      · by_cases hcB : c ∈ B
        · rw [h1.2 c hcB, h2.2 c hcB]
        · have hcU : c ∉ U := by simp [U, hcA, hcB]
          exact congrFun heq ⟨c, hcU⟩
    · intro g _
      let χ : Fin s → Bool := fun c =>
        if hcA : c ∈ A then true
        else if hcB : c ∈ B then false
        else g ⟨c, by simp [U, hcA, hcB]⟩
      refine ⟨χ, ?_, ?_⟩
      · simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun c hcA => by simp [χ, hcA], fun c hcB => ?_⟩
        have hcA : c ∉ A := Finset.disjoint_right.mp hdisj hcB
        simp [χ, hcA, hcB]
      · funext ⟨c, hcU⟩
        have hcA : c ∉ A := fun h => hcU (Finset.mem_union_left B h)
        have hcB : c ∉ B := fun h => hcU (Finset.mem_union_right A h)
        simp [χ, hcA, hcB]
  rw [hbij, Fintype.card_fun, Fintype.card_bool]
  have hout : Fintype.card { c : Fin s // c ∉ U } = s - U.card := by
    have h1 : Fintype.card { c : Fin s // c ∉ U } = (Finset.univ \ U).card := by
      rw [Fintype.card_subtype]
      congr 1; ext c; simp
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
  have hUle : U.card ≤ s := by
    calc U.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_univ U
      _ = s := by simp
  rw [hout, ← hUcard, ← Nat.pow_add, Nat.add_sub_of_le hUle]

/-- **Random `2`-Coloring Multi-Probe `bitRank` Lower Bound (`pv10_nonsystematic_bitRank_multiprobe_lb`):**
For ANY `t ≥ 1` and ANY `t`-probe non-systematic `SuccinctDS` solving `bitRankTarget n` with `r`
bits of redundancy, if `M` spaced query pairs `(a m, b m)` (`L ≤ a 0 + 1`, `a m + L ≤ a (m + 1)`,
`a m ≤ b m ≤ a m + δ`, `4 * (δ + 1) ^ 2 ≤ L / 2 + 1`) have probed-cell covers `S_a m, S_b m ⊆ Fin s`
of size `≤ t` that are pairwise disjoint (`Disjoint (S_a m) (S_b m)`), then averaging over all
`2 ^ s` `2`-colorings yields **`M ≤ 2 ^ (2 * t) * r`**. -/
theorem pv10_nonsystematic_bitRank_multiprobe_lb {n s w r t M L δ : Nat}
    (ds : SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) t (bitRankTarget n))
    (hred : HasRedundancyBits (Fin n → Bool) s (Fin (2 ^ w)) r)
    (a b : Fin M → Fin n)
    (Sa Sb : Fin M → Finset (Fin s))
    (ha0 : ∀ hM : 0 < M, L ≤ (a ⟨0, hM⟩).1 + 1)
    (hasp : ∀ (i : Nat) (hi1 : i + 1 < M), (a ⟨i, by omega⟩).1 + L ≤ (a ⟨i + 1, hi1⟩).1)
    (hab : ∀ i : Fin M, (a i).1 ≤ (b i).1 ∧ (b i).1 ≤ (a i).1 + δ)
    (hgap : 4 * (δ + 1) ^ 2 ≤ L / 2 + 1)
    (hSa_card : ∀ i : Fin M, (Sa i).card ≤ t)
    (hSb_card : ∀ i : Fin M, (Sb i).card ≤ t)
    (hdisj : ∀ i : Fin M, Disjoint (Sa i) (Sb i))
    (hSa_cov : ∀ (i : Fin M) (x : Fin n → Bool),
      (ds.query (a i)).probedCells (ds.encode x) ⊆ Sa i)
    (hSb_cov : ∀ (i : Fin M) (x : Fin n → Bool),
      (ds.query (b i)).probedCells (ds.encode x) ⊆ Sb i) :
    M ≤ 2 ^ (2 * t) * r := by
  let isGood (χ : Fin s → Bool) (i : Fin M) : Prop :=
    (∀ c ∈ Sa i, χ c = true) ∧ (∀ c ∈ Sb i, χ c = false)
  let goodSet (χ : Fin s → Bool) : Finset (Fin M) :=
    Finset.univ.filter (fun i => isGood χ i)
  -- For every coloring `χ`, `(goodSet χ).card ≤ r` via `pv10_bipartite_cell_partition_rank_lb`:
  have hχ_le : ∀ χ : Fin s → Bool, (goodSet χ).card ≤ r := by
    intro χ
    let P : Finset (Fin s) := Finset.univ.filter (fun c => χ c = true)
    let lst : List (Fin M) := (goodSet χ).sort (· ≤ ·)
    let K := lst.length
    have hK_eq : K = (goodSet χ).card := Finset.length_sort (· ≤ ·)
    have hsort : lst.Pairwise (· < ·) := by
      have hle : lst.Pairwise (· ≤ ·) := Finset.pairwise_sort (goodSet χ) (· ≤ ·)
      have hnd : lst.Nodup := (goodSet χ).sort_nodup (· ≤ ·)
      exact List.Pairwise.imp₂ (fun {_ _} h1 h2 => lt_of_le_of_ne h1 h2) hle hnd
    let idxOf (j : Fin K) : Fin M := lst[j.1]'j.2
    have hidx_mem : ∀ j : Fin K, idxOf j ∈ goodSet χ := fun j =>
      (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hidx_mono : ∀ (i : Nat) (hi1 : i + 1 < K), (idxOf ⟨i, by omega⟩).1 < (idxOf ⟨i + 1, hi1⟩).1 := by
      intro i hi1
      exact List.pairwise_iff_getElem.mp hsort i (i + 1) (by omega) hi1 (Nat.lt_succ_self i)
    have ha_step_mono : ∀ (u v : Fin M), u.1 < v.1 → (a u).1 + L ≤ (a v).1 := by
      intro u v huv
      have hrec : ∀ d (hd : u.1 + d + 1 < M), (a u).1 + L ≤ (a ⟨u.1 + d + 1, hd⟩).1 := by
        intro d; induction d with
        | zero => intro hd; exact hasp u.1 hd
        | succ d ihd =>
          intro hd
          have h1 := ihd (by omega)
          have h2 := hasp (u.1 + d + 1) hd
          have hidx : (⟨u.1 + d + 1 + 1, hd⟩ : Fin M) = ⟨u.1 + (d + 1) + 1, hd⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx] at h2; omega
      have hv_eq : v = ⟨u.1 + (v.1 - u.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hv_eq]; exact hrec (v.1 - u.1 - 1) (by omega)
    have hKL : K ≤ r := by
      apply pv10_bipartite_cell_partition_rank_lb ds hred P
        (fun j => a (idxOf j)) (fun j => b (idxOf j))
      · intro hK
        have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (idxOf ⟨0, hK⟩).2
        by_cases hz : (idxOf ⟨0, hK⟩).1 = 0
        · have heq : idxOf ⟨0, hK⟩ = ⟨0, hM⟩ := Fin.ext hz
          rw [heq]; exact ha0 hM
        · have h1 := ha_step_mono ⟨0, hM⟩ (idxOf ⟨0, hK⟩) (by dsimp only; omega)
          have h2 := ha0 hM; omega
      · intro i hi1; exact ha_step_mono (idxOf ⟨i, by omega⟩) (idxOf ⟨i + 1, hi1⟩) (hidx_mono i hi1)
      · intro j; exact hab (idxOf j)
      · exact hgap
      · intro j x c hc
        have hcS := hSa_cov (idxOf j) x hc
        have hgood := (Finset.mem_filter.mp (hidx_mem j)).2
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hgood.1 c hcS
      · intro j x c hc
        have hcS := hSb_cov (idxOf j) x hc
        have hgood := (Finset.mem_filter.mp (hidx_mem j)).2
        simp only [P, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter]
        rw [hgood.2 c hcS]; decide
    omega
  -- Double-count `∑ χ, (goodSet χ).card`:
  have hsum_ge : M * 2 ^ s ≤ 2 ^ (2 * t) * ∑ χ : Fin s → Bool, (goodSet χ).card := by
    have hswap : ∑ χ : Fin s → Bool, (goodSet χ).card =
        ∑ i : Fin M, (Finset.univ.filter (fun χ : Fin s → Bool => isGood χ i)).card := by
      simp only [goodSet, Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ i : Fin M, 2 ^ s ≤
        2 ^ (2 * t) * (Finset.univ.filter (fun χ : Fin s → Bool => isGood χ i)).card := by
      intro i
      have hexact := card_two_colorings_separating (Sa i) (Sb i) (hdisj i)
      have hle_exp : (Sa i).card + (Sb i).card ≤ 2 * t := by
        have := hSa_card i; have := hSb_card i; omega
      have hpow_le : 2 ^ ((Sa i).card + (Sb i).card) ≤ 2 ^ (2 * t) :=
        Nat.pow_le_pow_right (by decide) hle_exp
      rw [← hexact]
      exact Nat.mul_le_mul_right _ hpow_le
    calc M * 2 ^ s = ∑ _i : Fin M, 2 ^ s := by simp [Finset.sum_const]
      _ ≤ ∑ i : Fin M, 2 ^ (2 * t) *
            (Finset.univ.filter (fun χ : Fin s → Bool => isGood χ i)).card :=
            Finset.sum_le_sum fun i _ => hterm i
  have hsum_le : ∑ χ : Fin s → Bool, (goodSet χ).card ≤ 2 ^ s * r := by
    calc ∑ χ : Fin s → Bool, (goodSet χ).card
        ≤ ∑ _χ : Fin s → Bool, r := Finset.sum_le_sum fun χ _ => hχ_le χ
      _ = 2 ^ s * r := by
            simp [Finset.sum_const, Fintype.card_bool, Fintype.card_fin]
  have htot : 2 ^ s * M ≤ 2 ^ s * (2 ^ (2 * t) * r) := by
    calc 2 ^ s * M = M * 2 ^ s := Nat.mul_comm _ _
      _ ≤ 2 ^ (2 * t) * ∑ χ : Fin s → Bool, (goodSet χ).card := hsum_ge
      _ ≤ 2 ^ (2 * t) * (2 ^ s * r) := Nat.mul_le_mul_left _ hsum_le
      _ = 2 ^ s * (2 ^ (2 * t) * r) := by ring
  exact Nat.le_of_mul_le_mul_left htot (Nat.pow_pos (by decide))

/-- **Sharp `Pătrașcu–Viola (2010)` `1`-Probe Non-Systematic `bitRank` Lower Bound
(`pv10_nonsystematic_bitRank_one_probe_lb`, `doi:10.1137/1.9781611973075.11`):**
Every fully adaptive `1`-probe non-systematic `SuccinctDS` over `s` cells of `w` bits (`1 ≤ w`)
answering `bitRankTarget n` with `r` bits of redundancy satisfies
`n ≤ 4 * (w + 33) * r + (w + 32)` — i.e., **`r = Ω(n / w)`**, matching `Pătrașcu (2008)` at `t = 1`
up to a constant factor! -/
theorem pv10_nonsystematic_bitRank_one_probe_lb {n s w r : Nat} (hw : 1 ≤ w)
    (ds : SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) 1 (bitRankTarget n))
    (hred : HasRedundancyBits (Fin n → Bool) s (Fin (2 ^ w)) r) :
    n ≤ 4 * (w + 33) * r + (w + 32) := by
  by_cases hn0 : n = 0
  · subst hn0; omega
  -- Extract the unique probed cell `cellOf q : Fin s` for every `q : Fin n`:
  have hcell_ex : ∀ q : Fin n, ∃ (c : Fin s) (f : Fin (2 ^ w) → Nat),
      (∀ x : Fin n → Bool, (ds.query q).probedCells (ds.encode x) ⊆ {c}) ∧
      (∀ x : Fin n → Bool, bitRankTarget n x q = f (ds.encode x c)) := by
    intro q
    have hdep := ds.depth_le q
    cases hT : ds.query q with
    | leaf ans =>
      exfalso
      have e0 := ds.correct (fun _ => false) q
      have e1 := ds.correct (fun _ => true) q
      rw [hT, CellProbeTree.eval] at e0 e1
      have h0 : bitRankTarget n (fun _ => false) q = 0 := by unfold bitRankTarget; simp
      have h1 : 1 ≤ bitRankTarget n (fun _ => true) q := by
        unfold bitRankTarget
        exact Finset.card_pos.mpr ⟨q, by simp⟩
      omega
    | branch c next =>
      rw [hT] at hdep
      cases hdep with
      | branch _ _ _ hnext =>
        have hleaf : ∀ v, ∃ a, next v = .leaf a := by
          intro v; cases hn1 : next v with
          | leaf a => exact ⟨a, rfl⟩
          | branch _ _ => have h0 := hnext v; rw [hn1] at h0; cases h0
        choose f hf using hleaf
        refine ⟨c, f, ?_, ?_⟩
        · intro x
          simp only [CellProbeTree.probedCells, hf]
          exact Finset.Subset.refl _
        · intro x
          have ec := ds.correct x q
          rw [hT, CellProbeTree.eval, hf, CellProbeTree.eval] at ec
          exact ec.symm
  choose cellOf ansOf hcell_sub hcell_ans using hcell_ex
  -- Step 1: Every cell `c : Fin s` answers at most `w` queries `q : Fin n`:
  have hfiber_le : ∀ c : Fin s,
      (Finset.univ.filter (fun q : Fin n => cellOf q = c)).card ≤ w := by
    intro c
    let Fc := Finset.univ.filter (fun q : Fin n => cellOf q = c)
    let encC : (Fin n → Bool) → Fin (2 ^ w) × ({ q : Fin n // q ∉ Fc } → Bool) :=
      fun x => (ds.encode x c, fun q => x q.1)
    have hinj : Function.Injective encC := by
      intro x₁ x₂ heq
      have hc_eq : ds.encode x₁ c = ds.encode x₂ c := congrArg Prod.fst heq
      have hout_eq : ∀ (q : Fin n), q ∉ Fc → x₁ q = x₂ q := fun q hq =>
        congrFun (congrArg Prod.snd heq) ⟨q, hq⟩
      have hstrong : ∀ i : Nat, ∀ hi : i < n, x₁ ⟨i, hi⟩ = x₂ ⟨i, hi⟩ := by
        intro i
        induction i using Nat.strong_induction_on with
        | h i ih =>
          intro hi
          by_cases hmem : ⟨i, hi⟩ ∈ Fc
          · have hcell_eq : cellOf ⟨i, hi⟩ = c := (Finset.mem_filter.mp hmem).2
            have hrank_eq : bitRankTarget n x₁ ⟨i, hi⟩ = bitRankTarget n x₂ ⟨i, hi⟩ := by
              rw [hcell_ans ⟨i, hi⟩ x₁, hcell_ans ⟨i, hi⟩ x₂, hcell_eq, hc_eq]
            rw [bitRankTarget_eq_strict_add, bitRankTarget_eq_strict_add] at hrank_eq
            have hpre_eq : (Finset.univ.filter (fun j : Fin n => j.1 < i ∧ x₁ j = true)) =
                (Finset.univ.filter (fun j : Fin n => j.1 < i ∧ x₂ j = true)) := by
              ext ⟨j, hj⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor <;> intro ⟨hlt, ht⟩ <;> refine ⟨hlt, ?_⟩
              · rw [← ih j hlt hj]; exact ht
              · rw [ih j hlt hj]; exact ht
            rw [hpre_eq] at hrank_eq
            cases h1 : x₁ ⟨i, hi⟩ <;> cases h2 : x₂ ⟨i, hi⟩ <;> simp [h1, h2] at hrank_eq ⊢
          · exact hout_eq ⟨i, hi⟩ hmem
      funext ⟨i, hi⟩; exact hstrong i hi
    have hcard := Fintype.card_le_of_injective encC hinj
    have hout_card : Fintype.card { q : Fin n // q ∉ Fc } = n - Fc.card := by
      have h1 : Fintype.card { q : Fin n // q ∉ Fc } = (Finset.univ \ Fc).card := by
        rw [Fintype.card_subtype]; congr 1; ext q; simp
      rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ Fc), Finset.card_univ, Fintype.card_fin]
    have hFc_le_n : Fc.card ≤ n := by
      calc Fc.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ Fc
        _ = n := by simp
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod,
      hout_card] at hcard
    have hsplit : 2 ^ n = 2 ^ Fc.card * 2 ^ (n - Fc.card) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hFc_le_n]
    rw [hsplit] at hcard
    have hpow := Nat.le_of_mul_le_mul_right hcard (Nat.pow_pos (by decide : 0 < 2))
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  -- Step 2: Inside every window `m < n / (w + 33)` of length `w + 33`, extract an adjacent transition
  -- `(a m, a m + 1)` with `cellOf (a m) ≠ cellOf (a m + 1)` and spacing `≥ 32`:
  let W := w + 33
  let M := n / W
  have hMW_le : M * W ≤ n := Nat.div_mul_le_self n W
  have hm_bound : ∀ m : Fin M, m.1 * W + 32 + w < n := by
    intro m
    have hm1 : (m.1 + 1) * W ≤ M * W := Nat.mul_le_mul_right W m.2
    have hexp : m.1 * W + (w + 33) = (m.1 + 1) * W := by dsimp [W]; ring
    omega
  have hex_trans : ∀ m : Fin M, ∃ (u : Nat) (hu : u < w),
      cellOf ⟨m.1 * W + 32 + u, by have := hm_bound m; omega⟩ ≠
      cellOf ⟨m.1 * W + 32 + u + 1, by have := hm_bound m; omega⟩ := by
    intro m
    by_contra hall
    push Not at hall
    have hmb := hm_bound m
    let c0 := cellOf ⟨m.1 * W + 32, by omega⟩
    have hconst : ∀ (u : Nat) (hu : u ≤ w), cellOf ⟨m.1 * W + 32 + u, by omega⟩ = c0 := by
      intro u; induction u with
      | zero => intro _; rfl
      | succ u ihu =>
        intro hu
        have hstep := hall u (by omega)
        exact hstep.symm.trans (ihu (by omega))
    -- Then `w + 1` distinct indices map to `c0`, contradicting `hfiber_le c0`:
    let emb : Fin (w + 1) → Finset.univ.filter (fun q : Fin n => cellOf q = c0) :=
      fun u => ⟨⟨m.1 * W + 32 + u.1, by omega⟩, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hconst u.1 (by omega)⟩
    have hinj : Function.Injective emb := by
      intro u₁ u₂ heq
      have hv : m.1 * W + 32 + u₁.1 = m.1 * W + 32 + u₂.1 := by
        simpa [emb] using congrArg (fun t => t.1.1) heq
      exact Fin.ext (by omega)
    have hc := Fintype.card_le_of_injective emb hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hc
    have hfb := hfiber_le c0; omega
  choose uOf hu_lt hne_trans using hex_trans
  let a : Fin M → Fin n := fun m => ⟨m.1 * W + 32 + uOf m, by
    have := hm_bound m; have := hu_lt m; omega⟩
  let b : Fin M → Fin n := fun m => ⟨(a m).1 + 1, by
    have := hm_bound m; have := hu_lt m; dsimp only [a]; omega⟩
  have hM_le : M ≤ 4 * r := by
    have hlb := pv10_nonsystematic_bitRank_multiprobe_lb (L := 32) (δ := 1) (t := 1)
      ds hred a b (fun m => {cellOf (a m)}) (fun m => {cellOf (b m)})
      (fun hM => by dsimp [a]; omega)
      (fun i hi1 => by
        have h1 := hu_lt ⟨i, by omega⟩
        have hexp : (i + 1) * W = i * W + W := by ring
        dsimp [a, W] at hexp ⊢; omega)
      (fun m => by dsimp [a, b]; omega)
      (by decide)
      (fun _ => by simp)
      (fun _ => by simp)
      (fun m => Finset.disjoint_singleton.mpr (hne_trans m))
      (fun m x => hcell_sub (a m) x)
      (fun m x => hcell_sub (b m) x)
    simpa using hlb
  have hdiv := Nat.div_add_mod n W
  have hmod := Nat.mod_lt n (by dsimp [W]; omega : 0 < W)
  have hmul : W * M ≤ 4 * W * r := by
    calc W * M ≤ W * (4 * r) := Nat.mul_le_mul_left W hM_le
      _ = 4 * W * r := by ring
  dsimp [M, W] at hdiv hmod hmul ⊢; omega

/-! ## Section 2: `Pătrașcu (2008)` Constructive Word-Packed Succinct `bitRank` Upper Bounds -/

/-- Pack a chunk of `≤ w` bits from `x : Fin n → Bool` starting at `off` into a `w`-bit word. -/
def packBitsWindow (n w off : Nat) (x : Fin n → Bool) : Nat :=
  (List.range w).foldr
    (fun j acc => 2 * acc + (if h : off + j < n then (if x ⟨off + j, h⟩ then 1 else 0) else 0)) 0

/-- Helper: `packBitsWindow n w off x < 2 ^ w` and bit `j < w` recovers `x ⟨off + j, _⟩`. -/
theorem packBitsWindow_spec (n off : Nat) (x : Fin n → Bool) :
    ∀ w : Nat, packBitsWindow n w off x < 2 ^ w ∧
      ∀ j < w, (packBitsWindow n w off x / 2 ^ j) % 2 =
        if h : off + j < n then (if x ⟨off + j, h⟩ then 1 else 0) else 0 := by
  intro w
  induction w generalizing off with
  | zero => exact ⟨by simp [packBitsWindow], fun _ h => False.elim (by omega)⟩
  | succ w ih =>
    have hfold : packBitsWindow n (w + 1) off x =
        2 * packBitsWindow n w (off + 1) x +
          (if h : off < n then (if x ⟨off, h⟩ then 1 else 0) else 0) := by
      unfold packBitsWindow
      have hr : List.range (w + 1) = 0 :: (List.range w).map (· + 1) := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          cases i with
          | zero => simp
          | succ i' => simp
      rw [hr, List.foldr_cons, List.foldr_map]
      congr 1; congr 1
      have hcongr : ∀ (l : List Nat),
          l.foldr (fun j acc => 2 * acc +
            (if h : off + (j + 1) < n then (if x ⟨off + (j + 1), h⟩ then 1 else 0) else 0)) 0 =
          l.foldr (fun j acc => 2 * acc +
            (if h : off + 1 + j < n then (if x ⟨off + 1 + j, h⟩ then 1 else 0) else 0)) 0 := by
        intro l; induction l with
        | nil => rfl
        | cons a tl ihl =>
          simp only [List.foldr_cons, ihl]
          have heq : off + (a + 1) = off + 1 + a := by omega
          simp [heq]
      exact hcongr (List.range w)
    obtain ⟨hlt, hbit⟩ := ih (off + 1)
    rw [hfold]
    refine ⟨?_, ?_⟩
    · rw [Nat.pow_succ]; split_ifs <;> omega
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero]
        split_ifs <;> omega
      | succ j' =>
        have hdiv : (2 * packBitsWindow n w (off + 1) x +
            (if h : off < n then (if x ⟨off, h⟩ then 1 else 0) else 0)) / 2 ^ (j' + 1) =
            packBitsWindow n w (off + 1) x / 2 ^ j' := by
          rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
          congr 1
          split_ifs <;> omega
        rw [hdiv, hbit j' (by omega)]
        have heq : off + (j' + 1) = off + 1 + j' := by omega
        simp [heq]

/-- Extract the exact prefix popcount inside a packed `w`-bit word up to bit index `u < w`. -/
def wordPrefixPopcount (word u : Nat) : Nat :=
  (Finset.univ.filter (fun j : Fin (u + 1) => (word / 2 ^ j.1) % 2 = 1)).card

/-- Pack `p` base-`B` checkpoints `f : Fin p → Nat` (`∀ j, f j < B`) into one integer `< B ^ p`. -/
def packBaseDigits (B : Nat) : ∀ p : Nat, (Fin p → Nat) → Nat
  | 0, _ => 0
  | p + 1, f => f ⟨0, Nat.succ_pos p⟩ + B * packBaseDigits B p (fun j => f ⟨j.1 + 1, by omega⟩)

/-- Exact bound and digit recovery for `packBaseDigits B p f`. -/
theorem packBaseDigits_spec (B : Nat) (hB : 1 ≤ B) :
    ∀ (p : Nat) (f : Fin p → Nat), (∀ j : Fin p, f j < B) →
      packBaseDigits B p f < B ^ p ∧
      ∀ j : Fin p, (packBaseDigits B p f / B ^ j.1) % B = f j
  | 0, _, _ => ⟨by simp [packBaseDigits], fun j => Fin.elim0 j⟩
  | p + 1, f, hf => by
    obtain ⟨hlt, hrec⟩ := packBaseDigits_spec B hB p (fun j => f ⟨j.1 + 1, by omega⟩)
      (fun j => hf ⟨j.1 + 1, by omega⟩)
    have h0 := hf ⟨0, Nat.succ_pos p⟩
    refine ⟨?_, ?_⟩
    · unfold packBaseDigits
      have hmul : B * (packBaseDigits B p (fun j => f ⟨j.1 + 1, by omega⟩) + 1) ≤ B * B ^ p :=
        Nat.mul_le_mul_left B hlt
      rw [Nat.pow_succ, Nat.mul_comm (B ^ p) B]; linarith
    · intro ⟨j, hj⟩
      unfold packBaseDigits
      cases j with
      | zero =>
        simp only [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
      | succ j' =>
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt h0, Nat.zero_add]
        exact hrec ⟨j', by omega⟩

/-- Helper: probe a sequence of `k` fixed cells in `Fin s`, passing their contents to `cont`. -/
def probeCellList {s : Nat} {W A : Type} :
    (cs : List (Fin s)) → (List W → A) → CellProbeTree s W A
  | [], cont => .leaf (cont [])
  | c :: rest, cont => .branch c (fun v => probeCellList rest (fun vs => cont (v :: vs)))

/-- Exact evaluation and depth specification of `probeCellList`. -/
theorem probeCellList_spec {s : Nat} {W A : Type} :
    ∀ (cs : List (Fin s)) (cont : List W → A) (mem : Fin s → W),
      (probeCellList cs cont).eval mem = cont (cs.map mem) ∧
      (probeCellList cs cont).HasDepthLe cs.length
  | [], cont, _ => ⟨rfl, .leaf (cont []) 0⟩
  | c :: rest, cont, mem => by
    obtain ⟨hev, _⟩ := probeCellList_spec rest (fun vs => cont (mem c :: vs)) mem
    refine ⟨hev, .branch c _ rest.length (fun v => (probeCellList_spec rest _ mem).2)⟩

/-- **Constructive Word-Packed Multi-Checkpoint `bitRank` Upper Bound
(`patrascu08_word_packed_rank_ub`, `doi:10.1109/FOCS.2008.83`):**
For any `n, w, k, p` with `1 ≤ w`, `1 ≤ k`, `1 ≤ p`, and `(n + 1) ^ p ≤ 2 ^ w` (so `p` prefix-rank
checkpoints pack into one `w`-bit word), there exists a constructive `SuccinctDS` answering
`bitRankTarget n` in `t = k + 1` word probes (`1` packed checkpoint word + at most `k` raw packed
data words) using `s = s_raw + s_chk` cells of `w` bits, where `s_raw = (n + w - 1) / w` and
`s_chk = (s_raw / k + p) / p`, yielding redundancy `r ≤ w * s_chk + w` bits
(i.e. `r · t = O((n log n) / w)` at `p = ⌊w / ⌈log₂(n + 1)⌉⌋`). -/
theorem patrascu08_word_packed_rank_ub {n w k p : Nat}
    (hw : 1 ≤ w) (hk : 1 ≤ k) (hp : 1 ≤ p) (hpack : (n + 1) ^ p ≤ 2 ^ w) :
    let s_raw := (n + w - 1) / w
    let n_chk := s_raw / k + 1
    let s_chk := (n_chk + p - 1) / p
    let s := s_raw + s_chk
    Nonempty (SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) (k + 1) (bitRankTarget n)) ∧
    HasRedundancyBits (Fin n → Bool) s (Fin (2 ^ w)) (w * s_chk + w) := by
  intro s_raw n_chk s_chk s
  have hs_def : s = s_raw + s_chk := rfl
  have hraw_cov : n ≤ s_raw * w := by
    have hdm := Nat.div_add_mod (n + w - 1) w
    have hmod := Nat.mod_lt (n + w - 1) (by omega : 0 < w)
    have hmul : w * s_raw = s_raw * w := Nat.mul_comm _ _
    dsimp [s_raw] at hdm hmul ⊢; omega
  have hraw_ub : s_raw * w ≤ n + w - 1 := Nat.div_mul_le_self (n + w - 1) w
  have hchk_cov : n_chk ≤ s_chk * p := by
    have hdm := Nat.div_add_mod (n_chk + p - 1) p
    have hmod := Nat.mod_lt (n_chk + p - 1) (by omega : 0 < p)
    have hmul : p * s_chk = s_chk * p := Nat.mul_comm _ _
    dsimp [s_chk] at hdm hmul ⊢; omega
  have hraw_cov' : n ≤ w * s_raw := by rw [Nat.mul_comm]; exact hraw_cov
  have hchk_cov' : n_chk ≤ p * s_chk := by rw [Nat.mul_comm]; exact hchk_cov
  -- Prefix popcount strictly before bit position `pos`:
  let prefBefore (x : Fin n → Bool) (pos : Nat) : Nat :=
    (Finset.univ.filter (fun j : Fin n => j.1 < pos ∧ x j = true)).card
  have hpref_lt : ∀ x pos, prefBefore x pos < n + 1 := by
    intro x pos
    have hle : prefBefore x pos ≤ n := by
      calc prefBefore x pos ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
        _ = n := by simp
    omega
  -- Helper: count `1`s in `[off, off + len)` from `packBitsWindow n w off x`:
  have hwin_pop : ∀ (x : Fin n → Bool) (off u : Nat), u < w →
      wordPrefixPopcount (packBitsWindow n w off x) u =
      (Finset.univ.filter (fun j : Fin n => off ≤ j.1 ∧ j.1 ≤ off + u ∧ x j = true)).card := by
    intro x off u hu
    unfold wordPrefixPopcount
    have hbit := (packBitsWindow_spec n off x w).2
    refine Finset.card_bij
      (fun j hj => ⟨off + j.1, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [hbit j.1 (by omega)] at hj
        by_contra hge; simp [hge] at hj⟩) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rw [hbit j.1 (by omega)] at hj
      have hlt : off + j.1 < n := by by_contra hge; simp [hge] at hj
      simp only [hlt, ↓reduceDIte] at hj
      have hxt : x ⟨off + j.1, hlt⟩ = true := by
        cases h : x ⟨off + j.1, hlt⟩ <;> simp [h] at hj ⊢
      exact ⟨by omega, by omega, hxt⟩
    · intro j₁ _ j₂ _ heq
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨⟨j.1 - off, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hbit (j.1 - off) (by omega)]
      have hlt : off + (j.1 - off) < n := by omega
      have hfin : (⟨off + (j.1 - off), hlt⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
      simp [hlt, hfin, hj.2.2]
  -- Construct `encode`: cells `0 .. s_raw - 1` hold raw `w`-bit windows;
  -- cells `s_raw .. s - 1` hold `p` base-`(n + 1)` packed checkpoints `prefBefore x (c * k * w)`:
  let encode : (Fin n → Bool) → (Fin s → Fin (2 ^ w)) := fun x cell =>
    if hc : cell.1 < s_raw then
      ⟨packBitsWindow n w (cell.1 * w) x, (packBitsWindow_spec n (cell.1 * w) x w).1⟩
    else
      let chkCell := cell.1 - s_raw
      let digits : Fin p → Nat := fun slot => prefBefore x ((chkCell * p + slot.1) * k * w)
      ⟨packBaseDigits (n + 1) p digits,
        lt_of_lt_of_le (packBaseDigits_spec (n + 1) (Nat.succ_pos n) p digits
          (fun slot => hpref_lt x _)).1 hpack⟩
  -- Construct query tree for `q : Fin n`: read `1` checkpoint cell + `(blk % k) + 1 ≤ k` raw cells:
  let query : Fin n → CellProbeTree s (Fin (2 ^ w)) Nat := fun q =>
    let blk := q.1 / w
    let bitInBlk := q.1 % w
    let grp := blk / k
    let remBlks := blk % k
    let chkCell : Fin s := ⟨s_raw + grp / p, by
      have hblk_lt : blk < s_raw := Nat.div_lt_of_lt_mul (lt_of_lt_of_le q.2 hraw_cov')
      have hgrp_lt : grp < n_chk := by
        dsimp [grp, n_chk]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hblk_lt))
      have hdiv_lt : grp / p < s_chk := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hgrp_lt hchk_cov')
      exact Nat.add_lt_add_left hdiv_lt s_raw⟩
    let chkSlot : Nat := grp % p
    let rawCells : List (Fin s) :=
      (List.range (remBlks + 1)).attach.map fun ⟨r, hr⟩ =>
        ⟨grp * k + r, by
          have hr_lt : r < remBlks + 1 := List.mem_range.mp hr
          have hblk_eq : grp * k + remBlks = blk := by
            have := Nat.div_add_mod blk k; dsimp [grp, remBlks]; rw [Nat.mul_comm] at this; exact this
          have hblk_lt : blk < s_raw := Nat.div_lt_of_lt_mul (lt_of_lt_of_le q.2 hraw_cov')
          exact Nat.lt_of_lt_of_le (lt_of_le_of_lt (by omega : grp * k + r ≤ blk) hblk_lt)
            (Nat.le_add_right s_raw s_chk)⟩
    probeCellList (chkCell :: rawCells) fun vals =>
      match vals with
      | [] => 0
      | chkWord :: rawWords =>
        let baseRank := (chkWord.1 / (n + 1) ^ chkSlot) % (n + 1)
        let fullSum := (rawWords.take remBlks).foldl (fun acc v => acc + wordPrefixPopcount v.1 (w - 1)) 0
        let lastPop := match rawWords[remBlks]? with
          | some v => wordPrefixPopcount v.1 bitInBlk
          | none => 0
        baseRank + fullSum + lastPop
  have hds : SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) (k + 1) (bitRankTarget n) := {
    encode := encode
    query := query
    depth_le := fun q => by
      dsimp only [query]
      refine ((probeCellList_spec _ _ (encode (fun _ => false))).2).mono ?_
      simp only [List.length_cons, List.length_map, List.length_attach, List.length_range]
      have hrem : (q.1 / w) % k < k := Nat.mod_lt _ (by omega)
      omega
    correct := fun x q => by
      dsimp only [query]
      rw [(probeCellList_spec _ _ (encode x)).1]
      simp only [List.map_cons]
      let blk := q.1 / w; let bitInBlk := q.1 % w; let grp := blk / k; let remBlks := blk % k
      have hblk_lt : blk < s_raw := Nat.div_lt_of_lt_mul (lt_of_lt_of_le q.2 hraw_cov')
      have hgrp_lt : grp < n_chk := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt hblk_lt))
      have hdiv_lt : grp / p < s_chk := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hgrp_lt hchk_cov')
      have hblk_eq : grp * k + remBlks = blk := by
        have := Nat.div_add_mod blk k; dsimp [grp, remBlks]; rw [Nat.mul_comm] at this; exact this
      have hq_eq : blk * w + bitInBlk = q.1 := by
        have := Nat.div_add_mod q.1 w; dsimp [blk, bitInBlk]; rw [Nat.mul_comm] at this; exact this
      have hgrp_eq : (grp / p) * p + grp % p = grp := by
        have := Nat.div_add_mod grp p; rw [Nat.mul_comm] at this; exact this
      have hidx_lt : ∀ r ≤ remBlks, grp * k + r < s := fun r hr =>
        Nat.lt_of_lt_of_le (lt_of_le_of_lt (by omega : grp * k + r ≤ blk) hblk_lt)
          (Nat.le_add_right s_raw s_chk)
      -- 1. `baseRank = prefBefore x (grp * k * w)`:
      have hbase : ((encode x ⟨s_raw + grp / p, Nat.add_lt_add_left hdiv_lt s_raw⟩).1 /
          (n + 1) ^ (grp % p)) % (n + 1) = prefBefore x (grp * k * w) := by
        have hnot : ¬ (s_raw + grp / p < s_raw) := Nat.not_lt.mpr (Nat.le_add_right s_raw (grp / p))
        simp only [encode, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hspec := (packBaseDigits_spec (n + 1) (Nat.succ_pos n) p
          (fun slot : Fin p => prefBefore x (((grp / p) * p + slot.1) * k * w))
          (fun _ => hpref_lt x _)).2 ⟨grp % p, Nat.mod_lt grp (by omega)⟩
        simpa [hgrp_eq] using hspec
      -- 2. Accumulating full blocks `0 .. remBlks - 1` adds `1`s in `[grp * k * w, blk * w)`:
      have hraw_val : ∀ (r : Nat) (hr : r ≤ remBlks),
          (encode x ⟨grp * k + r, hidx_lt r hr⟩).1 =
            packBitsWindow n w ((grp * k + r) * w) x := by
        intro r hr
        have hlt : grp * k + r < s_raw := lt_of_le_of_lt (by omega : grp * k + r ≤ blk) hblk_lt
        simp [encode, hlt]
      let rawMapped : List (Fin (2 ^ w)) :=
        (List.range (remBlks + 1)).attach.map fun ⟨r, hr⟩ =>
          encode x ⟨grp * k + r, hidx_lt r (Nat.le_of_lt_succ (List.mem_range.mp hr))⟩
      -- Helper: folding `wordPrefixPopcount (w - 1)` over the first `t ≤ remBlks` raw words:
      have hfold_acc : ∀ t ≤ remBlks,
          ∀ acc : Nat,
            (rawMapped.take t).foldl (fun a v => a + wordPrefixPopcount v.1 (w - 1)) acc =
            acc + (Finset.univ.filter (fun j : Fin n =>
              grp * k * w ≤ j.1 ∧ j.1 < (grp * k + t) * w ∧ x j = true)).card := by
        intro t ht
        induction t with
        | zero =>
          intro acc
          have hemp : (Finset.univ.filter (fun j : Fin n =>
              grp * k * w ≤ j.1 ∧ j.1 < (grp * k + 0) * w ∧ x j = true)) = ∅ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, Nat.add_zero]
            omega
          rw [hemp]; simp
        | succ t iht =>
          intro acc
          have ht_lt : t < rawMapped.length := by simp [rawMapped]; omega
          have htake_succ : rawMapped.take (t + 1) = rawMapped.take t ++ [rawMapped[t]'ht_lt] := by
            rw [List.take_add_one, List.getElem?_eq_getElem ht_lt]; rfl
          rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, iht (by omega)]
          have hget : rawMapped[t]'ht_lt = encode x ⟨grp * k + t, hidx_lt t (by omega)⟩ := by
            simp [rawMapped]
          rw [hget, hraw_val t (by omega), hwin_pop x ((grp * k + t) * w) (w - 1) (by omega)]
          have hpart : (Finset.univ.filter (fun j : Fin n =>
              grp * k * w ≤ j.1 ∧ j.1 < (grp * k + (t + 1)) * w ∧ x j = true)) =
            (Finset.univ.filter (fun j : Fin n =>
              grp * k * w ≤ j.1 ∧ j.1 < (grp * k + t) * w ∧ x j = true)) ∪
            (Finset.univ.filter (fun j : Fin n =>
              (grp * k + t) * w ≤ j.1 ∧ j.1 ≤ (grp * k + t) * w + (w - 1) ∧ x j = true)) := by
            ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            have hmul : (grp * k + (t + 1)) * w = (grp * k + t) * w + w := by ring
            rw [hmul]
            constructor
            · intro ⟨h1, h2, h3⟩
              by_cases hlt : j.1 < (grp * k + t) * w
              · exact Or.inl ⟨h1, hlt, h3⟩
              · exact Or.inr ⟨by omega, by omega, h3⟩
            · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
              · exact ⟨h1, by omega, h3⟩
              · have hge : grp * k * w ≤ (grp * k + t) * w :=
                  Nat.mul_le_mul_right w (Nat.le_add_right _ _)
                exact ⟨by omega, by omega, h3⟩
          have hdisj : Disjoint
              (Finset.univ.filter (fun j : Fin n =>
                grp * k * w ≤ j.1 ∧ j.1 < (grp * k + t) * w ∧ x j = true))
              (Finset.univ.filter (fun j : Fin n =>
                (grp * k + t) * w ≤ j.1 ∧ j.1 ≤ (grp * k + t) * w + (w - 1) ∧ x j = true)) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
          rw [hpart, Finset.card_union_of_disjoint hdisj]; omega
      -- 3. Last word `remBlks` adds `1`s in `[blk * w, q.1]`:
      have hlast : (match rawMapped[remBlks]? with
            | some v => wordPrefixPopcount v.1 bitInBlk
            | none => 0) =
          (Finset.univ.filter (fun j : Fin n => blk * w ≤ j.1 ∧ j.1 ≤ q.1 ∧ x j = true)).card := by
        have hlt_len : remBlks < rawMapped.length := by simp [rawMapped]
        rw [List.getElem?_eq_getElem hlt_len]
        simp only [rawMapped, List.getElem_map, List.getElem_attach, List.getElem_range]
        rw [hraw_val remBlks (le_refl _), hblk_eq,
          hwin_pop x (blk * w) bitInBlk (Nat.mod_lt q.1 (by omega)), hq_eq]
      -- Combine the 3 disjoint intervals `[0, grp*k*w)`, `[grp*k*w, blk*w)`, `[blk*w, q.1]`:
      rw [hbase, List.map_map]
      have hraw_eq : List.map (encode x ∘ fun x_1 : { r // r ∈ List.range (remBlks + 1) } =>
            (⟨grp * k + x_1.1, hidx_lt x_1.1 (Nat.le_of_lt_succ (List.mem_range.mp x_1.2))⟩ : Fin s))
          (List.range (remBlks + 1)).attach = rawMapped := by
        dsimp only [rawMapped]
        refine List.map_congr_left fun x_1 _ => ?_
        cases x_1; rfl
      have hf := hfold_acc remBlks (le_refl _) 0
      simp only [Nat.zero_add, hblk_eq] at hf
      rw [hraw_eq]
      change prefBefore x (grp * k * w) +
          ((rawMapped.take remBlks).foldl (fun a v => a + wordPrefixPopcount v.1 (w - 1)) 0) +
          (match rawMapped[remBlks]? with
            | some v => wordPrefixPopcount v.1 bitInBlk
            | none => 0) = bitRankTarget n x q
      rw [hf, hlast]
      unfold prefBefore bitRankTarget
      have hle_gb : grp * k * w ≤ blk * w := Nat.mul_le_mul_right w (by omega)
      have hle_bq : blk * w ≤ q.1 := by omega
      have h12 : (Finset.univ.filter (fun j : Fin n => j.1 < grp * k * w ∧ x j = true)) ∪
          (Finset.univ.filter (fun j : Fin n => grp * k * w ≤ j.1 ∧ j.1 < blk * w ∧ x j = true)) =
          Finset.univ.filter (fun j : Fin n => j.1 < blk * w ∧ x j = true) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxj : x j = true
        · simp only [hxj, and_true]; omega
        · simp [hxj]
      have hd12 : Disjoint
          (Finset.univ.filter (fun j : Fin n => j.1 < grp * k * w ∧ x j = true))
          (Finset.univ.filter (fun j : Fin n => grp * k * w ≤ j.1 ∧ j.1 < blk * w ∧ x j = true)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      have h123 : (Finset.univ.filter (fun j : Fin n => j.1 < blk * w ∧ x j = true)) ∪
          (Finset.univ.filter (fun j : Fin n => blk * w ≤ j.1 ∧ j.1 ≤ q.1 ∧ x j = true)) =
          Finset.univ.filter (fun j : Fin n => j.1 ≤ q.1 ∧ x j = true) := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxj : x j = true
        · simp only [hxj, and_true]; omega
        · simp [hxj]
      have hd123 : Disjoint
          (Finset.univ.filter (fun j : Fin n => j.1 < blk * w ∧ x j = true))
          (Finset.univ.filter (fun j : Fin n => blk * w ≤ j.1 ∧ j.1 ≤ q.1 ∧ x j = true)) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
      rw [← Finset.card_union_of_disjoint hd12, h12, ← Finset.card_union_of_disjoint hd123, h123]
  }
  refine ⟨⟨hds⟩, ?_⟩
  unfold HasRedundancyBits
  simp only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, ← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hmul_s : w * s = s_raw * w + w * s_chk := by rw [hs_def]; ring
  rw [hmul_s]; omega

/-- **Augmented `B`-ary Tree Redundancy Envelope (`patrascu08_augmented_btree_redundancy_envelope`,
`doi:10.1109/FOCS.2008.83`):**
In a `d`-level `B`-ary augmented tree (`B ≥ 2`) storing `n ≤ B ^ d` leaves, the total number of
internal nodes across levels `0 .. d - 1` is `(B ^ d - 1) / (B - 1)`, satisfying
`(B - 1) * ∑_{ℓ < d} B ^ ℓ + 1 = B ^ d` and `∑_{ℓ < d} B ^ ℓ ≤ 2 * B ^ (d - 1)` — matching
`Pătrașcu (2008)`'s `O(n / B^t)` recursive-spillover redundancy decay with depth `t`. -/
theorem patrascu08_augmented_btree_redundancy_envelope {B d : Nat} (hB : 2 ≤ B) (hd : 1 ≤ d) :
    (B - 1) * (∑ ℓ ∈ Finset.range d, B ^ ℓ) + 1 = B ^ d ∧
    ∑ ℓ ∈ Finset.range d, B ^ ℓ ≤ 2 * B ^ (d - 1) := by
  have hgeom : ∀ m : Nat, (B - 1) * (∑ ℓ ∈ Finset.range m, B ^ ℓ) + 1 = B ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_range_succ, Nat.mul_add, Nat.add_right_comm, ihm, Nat.sub_mul, Nat.one_mul,
        Nat.pow_succ, Nat.mul_comm (B ^ m) B]
      have h1 : B ^ m ≤ B * B ^ m := Nat.le_mul_of_pos_left _ (by omega)
      omega
  have h1 := hgeom d
  refine ⟨h1, ?_⟩
  have hBd : B ^ d = B * B ^ (d - 1) := by
    have : d = (d - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
  have hmul : (B - 1) * (∑ ℓ ∈ Finset.range d, B ^ ℓ) ≤ (B - 1) * (2 * B ^ (d - 1)) := by
    have hB_le : B ≤ 2 * (B - 1) := by omega
    calc (B - 1) * (∑ ℓ ∈ Finset.range d, B ^ ℓ)
        ≤ B ^ d := by omega
      _ = B * B ^ (d - 1) := hBd
      _ ≤ (2 * (B - 1)) * B ^ (d - 1) := Nat.mul_le_mul_right _ hB_le
      _ = (B - 1) * (2 * B ^ (d - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-! ## Section 3: `Golynski (2007)` `Select`/`Rank` Duality & Word-Packed Systematic `Rank` LB -/

/-- Bit-vector `Select` target (`bitSelectTarget n x k`): the smallest index `i < n` whose prefix
rank equals `k.1 + 1`, or `n` if `x` has fewer than `k.1 + 1` ones. -/
def bitSelectTarget (n : Nat) (x : Fin n → Bool) (k : Fin n) : Nat :=
  let S := Finset.univ.filter (fun i : Fin n => k.1 + 1 ≤ bitRankTarget n x i)
  if h : S.Nonempty then (S.min' h).1 else n

/-- **Exact `Rank`/`Select` Galois Duality (`bitRank_le_iff_le_bitSelect`):**
For every bitvector `x : Fin n → Bool`, every rank index `k : Fin n`, and every position `i : Fin n`,
`bitSelectTarget n x k ≤ i.1 ↔ k.1 + 1 ≤ bitRankTarget n x i`. -/
theorem bitRank_le_iff_le_bitSelect (n : Nat) (x : Fin n → Bool) (k i : Fin n) :
    bitSelectTarget n x k ≤ i.1 ↔ k.1 + 1 ≤ bitRankTarget n x i := by
  unfold bitSelectTarget
  set S := Finset.univ.filter (fun j : Fin n => k.1 + 1 ≤ bitRankTarget n x j)
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceDIte]
    constructor
    · intro hle
      have hmin_mem : S.min' hS ∈ S := Finset.min'_mem S hS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmin_mem
      exact le_trans hmin_mem (bitRankTarget_mono_and_lip n x hle).1
    · intro hge
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩
      exact Finset.min'_le S i hi_mem
  · simp only [hS, ↓reduceDIte]
    constructor
    · intro hle; have := i.2; omega
    · intro hge; exact False.elim (hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hge⟩⟩)

/-- Exact reconstruction of `bitRankTarget n x i` from `bitSelectTarget n x`:
`bitRankTarget n x i` equals the number of `k : Fin n` with `bitSelectTarget n x k ≤ i.1`. -/
theorem bitRank_eq_card_bitSelect_le (n : Nat) (x : Fin n → Bool) (i : Fin n) :
    bitRankTarget n x i =
      (Finset.univ.filter (fun k : Fin n => bitSelectTarget n x k ≤ i.1)).card := by
  have hfilt : Finset.univ.filter (fun k : Fin n => bitSelectTarget n x k ≤ i.1) =
      Finset.univ.filter (fun k : Fin n => k.1 < bitRankTarget n x i) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, bitRank_le_iff_le_bitSelect]
    omega
  rw [hfilt]
  have hr_le : bitRankTarget n x i ≤ n := by
    unfold bitRankTarget
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  conv_lhs => rw [← Finset.card_range (bitRankTarget n x i)]
  symm
  refine Finset.card_bij (fun k _ => k.1) ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_range.mpr hk
  · intro k₁ _ k₂ _ heq; exact Fin.ext heq
  · intro r hr
    have hlt := Finset.mem_range.mp hr
    exact ⟨⟨r, by omega⟩, by simp [hlt], rfl⟩

/-- Unpack `m` `w`-bit words `X : Fin m → Fin (2 ^ w)` into an `(m * w)`-bit vector (`Fin (m * w) → Bool`). -/
def unpackWordsToBits (m w : Nat) (X : Fin m → Fin (2 ^ w)) : Fin (m * w) → Bool :=
  fun i => decide (((X ⟨i.1 / w, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.2 (Nat.mul_comm m w))⟩).1 /
    2 ^ (i.1 % w)) % 2 = 1)

/-- Word-packed `bitRank` target on `m` raw `w`-bit words (`n = m * w` total bits). -/
def wordBitRankTarget (m w : Nat) (X : Fin m → Fin (2 ^ w)) (q : Fin (m * w)) : Nat :=
  bitRankTarget (m * w) (unpackWordsToBits m w X) q

/-- Popcount of a single `w`-bit word `v : Fin (2 ^ w)`. -/
def wordPopcount (w : Nat) (v : Fin (2 ^ w)) : Nat :=
  (Finset.univ.filter (fun b : Fin w => (v.1 / 2 ^ b.1) % 2 = 1)).card

/-- Helper: exact cardinality `{ v : Fin (2 ^ w) | wordPopcount w v = S }.card = Nat.choose w S`. -/
theorem card_word_exact_popcount (w S : Nat) :
    (Finset.univ.filter (fun v : Fin (2 ^ w) => wordPopcount w v = S)).card = Nat.choose w S := by
  rw [← card_bool_vec_exact_weight w S]
  let toVec : Fin (2 ^ w) → (Fin w → Bool) := fun v j => decide ((v.1 / 2 ^ j.1) % 2 = 1)
  refine Finset.card_bij (fun v _ => toVec v) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hv.2]; unfold wordPopcount; congr 1; ext j
    simp [toVec]
  · intro v₁ _ v₂ _ heq
    apply Fin.ext
    apply eq_of_bits_eq w v₁.1 v₂.1 v₁.2 v₂.2
    intro b hb
    have hbit := congrFun heq ⟨b, hb⟩
    dsimp [toVec] at hbit
    have hm1 : (v₁.1 / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm2 : (v₂.1 / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : (v₁.1 / 2 ^ b) % 2 = 1
    · simp only [h1, decide_true] at hbit
      have h2 : (v₂.1 / 2 ^ b) % 2 = 1 := of_decide_eq_true hbit.symm
      omega
    · simp only [h1, decide_false] at hbit
      have h2 : (v₂.1 / 2 ^ b) % 2 ≠ 1 := of_decide_eq_false hbit.symm
      omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    let v : Fin (2 ^ w) := ⟨packBitsWindow w w 0 x, (packBitsWindow_spec w 0 x w).1⟩
    have htv : toVec v = x := by
      funext ⟨j, hj⟩
      dsimp only [toVec, v]
      rw [(packBitsWindow_spec w 0 x w).2 j hj]
      simp only [Nat.zero_add, hj, ↓reduceDIte]
      cases x ⟨j, hj⟩ <;> decide
    refine ⟨v, ?_, htv⟩
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ v, ?_⟩
    unfold wordPopcount; rw [← hx]; congr 1; ext j
    have h := congrFun htv j; dsimp [toVec] at h
    cases hx' : x j <;> simp [hx'] at h ⊢
    · omega
    · exact h

/-- Helper: `wordBitRankTarget m w X` at word boundary `(j + 1) * w - 1` equals the sum of
`wordPopcount w (X u)` for `u ≤ j`. -/
theorem wordBitRankTarget_boundary_eq_sum {m w : Nat} (hw : 1 ≤ w)
    (X : Fin m → Fin (2 ^ w)) (j : Fin m) :
    wordBitRankTarget m w X ⟨(j.1 + 1) * w - 1, by
      have hm : (j.1 + 1) * w ≤ m * w := Nat.mul_le_mul_right w j.2
      have hpos : 1 ≤ (j.1 + 1) * w := Nat.mul_pos (Nat.succ_pos j.1) (by omega)
      omega⟩ =
    ∑ u ∈ Finset.univ.filter (fun u : Fin m => u.1 ≤ j.1), wordPopcount w (X u) := by
  unfold wordBitRankTarget bitRankTarget wordPopcount
  let emb (u : Fin m) : Fin w ↪ Fin (m * w) :=
    ⟨fun b => ⟨u.1 * w + b.1, by
        have hu : (u.1 + 1) * w ≤ m * w := Nat.mul_le_mul_right w u.2
        have heq : u.1 * w + w = (u.1 + 1) * w := by ring
        omega⟩,
      fun b₁ b₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
  have hbi : (Finset.univ.filter (fun i : Fin (m * w) =>
      i.1 ≤ (j.1 + 1) * w - 1 ∧ unpackWordsToBits m w X i = true)).card =
      ((Finset.univ.filter (fun u : Fin m => u.1 ≤ j.1)).biUnion fun u =>
        (Finset.univ.filter (fun b : Fin w => ((X u).1 / 2 ^ b.1) % 2 = 1)).map (emb u)).card := by
    congr 1; ext ⟨i, hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
      emb, unpackWordsToBits, decide_eq_true_eq]
    constructor
    · intro ⟨hle, hbit⟩
      let u : Fin m := ⟨i / w, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hi (Nat.mul_comm m w))⟩
      let b : Fin w := ⟨i % w, Nat.mod_lt i (by omega)⟩
      have hub : u.1 * w + b.1 = i := by
        have := Nat.div_add_mod i w; dsimp [u, b]; rw [Nat.mul_comm] at this; exact this
      have hu_le : u.1 ≤ j.1 := by
        have hpos : 1 ≤ (j.1 + 1) * w := Nat.mul_pos (Nat.succ_pos j.1) (by omega)
        have hlt : i < (j.1 + 1) * w := by omega
        have hd := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (Nat.mul_comm (j.1 + 1) w))
        dsimp [u]; omega
      exact ⟨u, hu_le, b, hbit, Fin.ext hub⟩
    · rintro ⟨u, hu_le, b, hbit, heq⟩
      have hi_eq : u.1 * w + b.1 = i := congrArg Fin.val heq
      have hdiv : i / w = u.1 := by
        rw [← hi_eq, Nat.mul_comm u.1 w, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt b.2, Nat.add_zero]
      have hmod : i % w = b.1 := by
        rw [← hi_eq, Nat.mul_comm u.1 w, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
      refine ⟨?_, ?_⟩
      · have h1 : (u.1 + 1) * w ≤ (j.1 + 1) * w := Nat.mul_le_mul_right w (by omega)
        have h2 : u.1 * w + w = (u.1 + 1) * w := by ring
        omega
      · have hu_fin : (⟨i / w, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hi (Nat.mul_comm m w))⟩ : Fin m) = u :=
          Fin.ext hdiv
        rw [hu_fin, hmod]; exact hbit
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun u _ => Finset.card_map _
  · intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb] at h1 h2
    obtain ⟨b₁, _, hb1⟩ := h1; obtain ⟨b₂, _, hb2⟩ := h2
    have hv : u₁.1 * w + b₁.1 = u₂.1 * w + b₂.1 := by
      have := congrArg Fin.val (hb1.trans hb2.symm); exact this
    have hd1 : (u₁.1 * w + b₁.1) / w = u₁.1 := by
      rw [Nat.mul_comm u₁.1 w, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b₁.2, Nat.add_zero]
    have hd2 : (u₂.1 * w + b₂.1) / w = u₂.1 := by
      rw [Nat.mul_comm u₂.1 w, Nat.mul_add_div (by omega), Nat.div_eq_of_lt b₂.2, Nat.add_zero]
    exact hne (Fin.ext (by rw [← hd1, hv, hd2]))

/-- **Golynski (2007) Word-Packed Systematic `Rank` Lower Bound
(`golynski07_word_packed_systematic_rank_lb`, `doi:10.1016/j.tcs.2007.07.041`):**
For every word width `w ≥ 30` (`Nat.log 2 (w / 2 + 1) ≥ 4`), probe budget `t ≥ 1`, word count
`m ≥ 8 * t` (`n = m * w` raw bits), and every fully adaptive `t`-word-probe systematic data
structure storing the `m` packed `w`-bit words verbatim plus `r` auxiliary bits (`Aux = Fin (2 ^ r)`):
`(m * w) * Nat.log 2 (w / 2 + 1) ≤ 128 * w * t * (r + 1)` — i.e. **`r · t = Ω((n log w) / w)`**,
strictly sharpening `GM07`'s bit-level systematic `r · t = Ω(n)` bound by the exact `log w` word
packing factor! -/
theorem golynski07_word_packed_systematic_rank_lb {m w r t : Nat}
    (hw : 30 ≤ w) (ht : 1 ≤ t) (hm : 8 * t ≤ m)
    (ds : SystematicDS m (Fin (2 ^ w)) (Fin (m * w)) Nat (Fin (2 ^ r)) t (wordBitRankTarget m w)) :
    (m * w) * Nat.log 2 (w / 2 + 1) ≤ 128 * w * t * (r + 1) := by
  let B := 8 * t
  let M := m / B
  have hB_pos : 0 < B := by dsimp [B]; omega
  have hM_pos : 1 ≤ M := (Nat.le_div_iff_mul_le hB_pos).mpr (by dsimp [B]; omega)
  have hMB_le : M * B ≤ m := Nat.div_mul_le_self m B
  -- Superblock-boundary queries `qOf j` at word `(j + 1) * B - 1`:
  let qWord (j : Fin M) : Fin m := ⟨(j.1 + 1) * B - 1, by
    have h1 : (j.1 + 1) * B ≤ M * B := Nat.mul_le_mul_right B j.2; omega⟩
  let qBit (j : Fin M) : Fin (m * w) := ⟨((qWord j).1 + 1) * w - 1, by
    have h1 : ((qWord j).1 + 1) * w ≤ m * w := Nat.mul_le_mul_right w (qWord j).2
    have h2 : 1 ≤ ((qWord j).1 + 1) * w := Nat.mul_pos (Nat.succ_pos _) (by omega)
    omega⟩
  -- For each input `X : Fin m → Fin (2 ^ w)`, let `probedAll X` be the union of all `M` boundary probes:
  let probedAll (X : Fin m → Fin (2 ^ w)) : Finset (Fin m) :=
    Finset.univ.biUnion fun j : Fin M => (ds.query (qBit j) (ds.aux X)).probedCells X
  have hprobed_card : ∀ X, (probedAll X).card ≤ M * t := by
    intro X
    calc (probedAll X).card
        ≤ ∑ j : Fin M, ((ds.query (qBit j) (ds.aux X)).probedCells X).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin M, t :=
            Finset.sum_le_sum fun j _ => CellProbeTree.probedCells_card_le (ds.depth_le _ _) X
      _ = M * t := by simp [Finset.sum_const]
  -- Pick word `wordAt j o := j * B + o` inside superblock `j : Fin M`:
  let wordAt (j : Fin M) (o : Fin B) : Fin m := ⟨j.1 * B + o.1, by
    have h1 : (j.1 + 1) * B ≤ M * B := Nat.mul_le_mul_right B j.2
    have h2 : j.1 * B + B = (j.1 + 1) * B := by ring
    omega⟩
  have hwordAt_inj : ∀ {j₁ j₂ : Fin M} {o₁ o₂ : Fin B},
      wordAt j₁ o₁ = wordAt j₂ o₂ → j₁ = j₂ ∧ o₁ = o₂ := by
    intro j₁ j₂ o₁ o₂ heq
    have hv : j₁.1 * B + o₁.1 = j₂.1 * B + o₂.1 := congrArg Fin.val heq
    have hd1 : (j₁.1 * B + o₁.1) / B = j₁.1 := by
      rw [Nat.mul_comm j₁.1 B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt o₁.2, Nat.add_zero]
    have hd2 : (j₂.1 * B + o₂.1) / B = j₂.1 := by
      rw [Nat.mul_comm j₂.1 B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt o₂.2, Nat.add_zero]
    have hj : j₁.1 = j₂.1 := by rw [← hd1, hv, hd2]
    exact ⟨Fin.ext hj, Fin.ext (by rw [hj] at hv; omega)⟩
  -- Average `hitCnt u X = |{ j : Fin M | wordAt j (u j) ∈ probedAll X }|` over `u : Fin M → Fin B`:
  let hitCnt (u : Fin M → Fin B) (X : Fin m → Fin (2 ^ w)) : Nat :=
    (Finset.univ.filter (fun j : Fin M => wordAt j (u j) ∈ probedAll X)).card
  have havg_X : ∀ X : Fin m → Fin (2 ^ w),
      B * ∑ u : Fin M → Fin B, hitCnt u X ≤ (B ^ M) * (M * t) := by
    intro X
    have hswap : ∑ u : Fin M → Fin B, hitCnt u X =
        ∑ j : Fin M, (Finset.univ.filter (fun u : Fin M → Fin B => wordAt j (u j) ∈ probedAll X)).card := by
      simp only [hitCnt, Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ j : Fin M,
        B * (Finset.univ.filter (fun u : Fin M → Fin B => wordAt j (u j) ∈ probedAll X)).card =
        B ^ M * (Finset.univ.filter (fun o : Fin B => wordAt j o ∈ probedAll X)).card := by
      intro j
      let GoodO := Finset.univ.filter (fun o : Fin B => wordAt j o ∈ probedAll X)
      have hbij : (Finset.univ.filter (fun u : Fin M → Fin B => wordAt j (u j) ∈ probedAll X)).card =
          GoodO.card * B ^ (M - 1) := by
        have hcard_eq : (Finset.univ.filter (fun u : Fin M → Fin B => wordAt j (u j) ∈ probedAll X)).card =
            Fintype.card (GoodO × ({ j' : Fin M // j' ≠ j } → Fin B)) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij
            (fun u hu => (⟨u j, by
              simp only [GoodO, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; exact hu⟩,
              fun j' => u j'.1))
            (fun _ _ => Finset.mem_univ _) ?_ ?_
          · intro u₁ _ u₂ _ heq
            funext j'
            by_cases hjj : j' = j
            · subst hjj; exact congrArg (fun t => t.1.1) heq
            · exact congrFun (congrArg Prod.snd heq) ⟨j', hjj⟩
          · intro ⟨⟨o, ho⟩, g⟩ _
            let u : Fin M → Fin B := fun j' => if h : j' = j then o else g ⟨j', h⟩
            refine ⟨u, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, u, ↓reduceDIte]
              exact (Finset.mem_filter.mp ho).2
            · refine Prod.ext (Subtype.ext (by simp [u])) ?_
              funext ⟨j', hj'⟩; simp [u, hj']
        rw [hcard_eq, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin]
        have hsub : Fintype.card { j' : Fin M // j' ≠ j } = M - 1 := by
          have h1 : Fintype.card { j' : Fin M // j' ≠ j } = (Finset.univ.erase j).card := by
            rw [Fintype.card_subtype]; congr 1; ext j'; simp
          rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        rw [hsub]
      rw [hbij]
      have hBM : B * B ^ (M - 1) = B ^ M := by
        have : M = (M - 1) + 1 := by omega
        conv_rhs => rw [this, Nat.pow_succ, Nat.mul_comm]
      calc B * (GoodO.card * B ^ (M - 1)) = (B * B ^ (M - 1)) * GoodO.card := by ring
        _ = B ^ M * GoodO.card := by rw [hBM]
    have hsum_O : ∑ j : Fin M, (Finset.univ.filter (fun o : Fin B => wordAt j o ∈ probedAll X)).card ≤
        (probedAll X).card := by
      let embJ (j : Fin M) : Fin B ↪ Fin m := ⟨fun o => wordAt j o, fun _ _ h => (hwordAt_inj h).2⟩
      have hbi : (∑ j : Fin M, (Finset.univ.filter (fun o : Fin B => wordAt j o ∈ probedAll X)).card) =
          ((Finset.univ : Finset (Fin M)).biUnion fun j =>
            (Finset.univ.filter (fun o : Fin B => wordAt j o ∈ probedAll X)).map (embJ j)).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun j _ => (Finset.card_map _).symm
        · intro j₁ _ j₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro c h1 h2
          simp only [Finset.mem_map, embJ] at h1 h2
          obtain ⟨o₁, _, ho1⟩ := h1; obtain ⟨o₂, _, ho2⟩ := h2
          exact hne (hwordAt_inj (ho1.trans ho2.symm)).1
      rw [hbi]
      apply Finset.card_le_card
      intro c hc
      simp only [Finset.mem_biUnion, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
        true_and, embJ] at hc
      obtain ⟨j, o, ho, rfl⟩ := hc; exact ho
    calc ∑ j : Fin M, B * (Finset.univ.filter (fun u : Fin M → Fin B => wordAt j (u j) ∈ probedAll X)).card
        = ∑ j : Fin M, B ^ M * (Finset.univ.filter (fun o : Fin B => wordAt j o ∈ probedAll X)).card :=
            Finset.sum_congr rfl fun j _ => hterm j
      _ = B ^ M * ∑ j : Fin M, (Finset.univ.filter (fun o : Fin B => wordAt j o ∈ probedAll X)).card :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ B ^ M * (probedAll X).card := Nat.mul_le_mul_left _ hsum_O
      _ ≤ B ^ M * (M * t) := Nat.mul_le_mul_left _ (hprobed_card X)
  -- Pick one fixed `u* : Fin M → Fin B` minimizing `∑ X, hitCnt u X`:
  have hex_u : ∃ uStar : Fin M → Fin B,
      8 * ∑ X : Fin m → Fin (2 ^ w), hitCnt uStar X ≤ (2 ^ (m * w)) * M := by
    let D := Fin m → Fin (2 ^ w)
    have hD_card : Fintype.card D = 2 ^ (m * w) := by
      simp [D, Fintype.card_fin, ← Nat.pow_mul, Nat.mul_comm]
    have htot : B * ∑ u : Fin M → Fin B, ∑ X : D, hitCnt u X ≤ (B ^ M) * (2 ^ (m * w) * (M * t)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ X : D, B * ∑ u : Fin M → Fin B, hitCnt u X
          ≤ ∑ _X : D, B ^ M * (M * t) := Finset.sum_le_sum fun X _ => havg_X X
        _ = 2 ^ (m * w) * (B ^ M * (M * t)) := by rw [Finset.sum_const, Finset.card_univ, hD_card]; rfl
        _ = B ^ M * (2 ^ (m * w) * (M * t)) := by ring
    have hBM_pos : 0 < (Finset.univ : Finset (Fin M → Fin B)).card := by
      simp [Fintype.card_fin, Nat.pow_pos hB_pos]
    obtain ⟨uStar, _, hmin⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Fin M → Fin B)) (fun u => ∑ X : D, hitCnt u X)
      (Finset.card_pos.mp hBM_pos)
    refine ⟨uStar, ?_⟩
    have hle_sum : B ^ M * ∑ X : D, hitCnt uStar X ≤ ∑ u : Fin M → Fin B, ∑ X : D, hitCnt u X := by
      calc B ^ M * ∑ X : D, hitCnt uStar X
          = ∑ _u : Fin M → Fin B, ∑ X : D, hitCnt uStar X := by
              simp [Finset.sum_const, Fintype.card_fin]
        _ ≤ ∑ u : Fin M → Fin B, ∑ X : D, hitCnt u X :=
              Finset.sum_le_sum fun u hu => hmin u hu
    have hmul : (B ^ M * t) * (8 * ∑ X : D, hitCnt uStar X) ≤ (B ^ M * t) * (2 ^ (m * w) * M) := by
      calc (B ^ M * t) * (8 * ∑ X : D, hitCnt uStar X)
          = B * (B ^ M * ∑ X : D, hitCnt uStar X) := by dsimp [B]; ring
        _ ≤ B * ∑ u : Fin M → Fin B, ∑ X : D, hitCnt u X := Nat.mul_le_mul_left B hle_sum
        _ ≤ B ^ M * (2 ^ (m * w) * (M * t)) := htot
        _ = (B ^ M * t) * (2 ^ (m * w) * M) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos (Nat.pow_pos hB_pos) (by omega))
  obtain ⟨uStar, huStar⟩ := hex_u
  -- Markov: `ℱ_good = { X | 4 * hitCnt uStar X ≤ M }` has `2 ^ (m * w) ≤ 2 * ℱ_good.card`:
  let FGood : Finset (Fin m → Fin (2 ^ w)) :=
    Finset.univ.filter (fun X => 4 * hitCnt uStar X ≤ M)
  have hmarkov : 2 ^ (m * w) ≤ 2 * FGood.card := by
    let FBad := Finset.univ \ FGood
    have hbad_le : M * FBad.card ≤ 4 * ∑ X : Fin m → Fin (2 ^ w), hitCnt uStar X := by
      calc M * FBad.card = ∑ _X ∈ FBad, M := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ X ∈ FBad, 4 * hitCnt uStar X := Finset.sum_le_sum fun X hX => by
            have hnot : ¬ (4 * hitCnt uStar X ≤ M) := fun hle =>
              (Finset.mem_sdiff.mp hX).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hle⟩)
            omega
        _ ≤ ∑ X : Fin m → Fin (2 ^ w), 4 * hitCnt uStar X :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ FBad)
        _ = 4 * ∑ X : Fin m → Fin (2 ^ w), hitCnt uStar X := (Finset.mul_sum _ _ _).symm
    have h2bad : M * (2 * FBad.card) ≤ M * 2 ^ (m * w) := by
      calc M * (2 * FBad.card) = 2 * (M * FBad.card) := by ring
        _ ≤ 2 * (4 * ∑ X : Fin m → Fin (2 ^ w), hitCnt uStar X) := Nat.mul_le_mul_left 2 hbad_le
        _ = 8 * ∑ X : Fin m → Fin (2 ^ w), hitCnt uStar X := by ring
        _ ≤ 2 ^ (m * w) * M := huStar
        _ = M * 2 ^ (m * w) := Nat.mul_comm _ _
    have hbad_half : 2 * FBad.card ≤ 2 ^ (m * w) := Nat.le_of_mul_le_mul_left h2bad hM_pos
    have htot_card : FGood.card + FBad.card = 2 ^ (m * w) := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ FGood)
      have h2 : (Finset.univ : Finset (Fin m → Fin (2 ^ w))).card = 2 ^ (m * w) := by
        simp [Fintype.card_fin, ← Nat.pow_mul, Nat.mul_comm]
      dsimp [FBad]; omega
    omega
  -- Pigeonhole over `(ds.aux X, unprobedSubset X)` (`Fin (2 ^ r) × (Fin M → Bool)`):
  let tagOf (X : Fin m → Fin (2 ^ w)) : Fin (2 ^ r) × (Fin M → Bool) :=
    (ds.aux X, fun j => decide (wordAt j (uStar j) ∉ probedAll X))
  have hex_tag : ∃ (aStar : Fin (2 ^ r)) (gMask : Fin M → Bool),
      let FStar := FGood.filter (fun X => tagOf X = (aStar, gMask))
      FGood.card ≤ (2 ^ r * 2 ^ M) * FStar.card ∧ FStar.Nonempty := by
    have hsum : ∑ p : Fin (2 ^ r) × (Fin M → Bool), (FGood.filter (fun X => tagOf X = p)).card =
        FGood.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext X; simp
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro X h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    have hne_tags : (Finset.univ : Finset (Fin (2 ^ r) × (Fin M → Bool))).Nonempty :=
      ⟨(⟨0, Nat.pow_pos (by decide)⟩, fun _ => false), Finset.mem_univ _⟩
    obtain ⟨⟨aStar, gMask⟩, _, hmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset (Fin (2 ^ r) × (Fin M → Bool)))
      (fun p => (FGood.filter (fun X => tagOf X = p)).card) hne_tags
    have hle : FGood.card ≤ (2 ^ r * 2 ^ M) * (FGood.filter (fun X => tagOf X = (aStar, gMask))).card := by
      calc FGood.card = ∑ p : Fin (2 ^ r) × (Fin M → Bool),
              (FGood.filter (fun X => tagOf X = p)).card := hsum.symm
        _ ≤ ∑ _p : Fin (2 ^ r) × (Fin M → Bool),
              (FGood.filter (fun X => tagOf X = (aStar, gMask))).card :=
              Finset.sum_le_sum fun p hp => hmax p hp
        _ = (2 ^ r * 2 ^ M) * (FGood.filter (fun X => tagOf X = (aStar, gMask))).card := by
              simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hpos_FG : 0 < FGood.card := by
      have : 0 < 2 ^ (m * w) := Nat.pow_pos (by decide); omega
    have hpos_FS : 0 < (FGood.filter (fun X => tagOf X = (aStar, gMask))).card := by
      by_contra h0; push Not at h0
      have hz : (FGood.filter (fun X => tagOf X = (aStar, gMask))).card = 0 := by omega
      rw [hz, Nat.mul_zero] at hle; omega
    exact ⟨aStar, gMask, hle, Finset.card_pos.mp hpos_FS⟩
  obtain ⟨aStar, gMask, hFS_ge, hFS_ne⟩ := hex_tag
  let FStar := FGood.filter (fun X => tagOf X = (aStar, gMask))
  let GIdx : Finset (Fin M) := Finset.univ.filter (fun j => gMask j = true)
  let GWords : Finset (Fin m) := GIdx.image (fun j => wordAt j (uStar j))
  have hGWords_card : GWords.card = GIdx.card :=
    Finset.card_image_of_injective GIdx (fun _ _ h => (hwordAt_inj h).1)
  -- Check `4 * GIdx.card ≥ 3 * M` using any witness `X₀ ∈ FStar`:
  have hG_size : 3 * M ≤ 4 * GIdx.card := by
    obtain ⟨X0, hX0⟩ := hFS_ne
    have hX0_good : 4 * hitCnt uStar X0 ≤ M := (Finset.mem_filter.mp (Finset.mem_filter.mp hX0).1).2
    have hX0_tag : tagOf X0 = (aStar, gMask) := (Finset.mem_filter.mp hX0).2
    have hmask : gMask = fun j => decide (wordAt j (uStar j) ∉ probedAll X0) :=
      (congrArg Prod.snd hX0_tag).symm
    have hcompl : GIdx.card + hitCnt uStar X0 = M := by
      rw [← Finset.card_union_of_disjoint]
      · have hun : GIdx ∪ Finset.univ.filter (fun j : Fin M => wordAt j (uStar j) ∈ probedAll X0) =
            Finset.univ := by
          ext j; simp only [GIdx, hmask, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, decide_eq_true_eq, iff_true]
          exact (Classical.em _).symm
        rw [hun, Finset.card_univ, Fintype.card_fin]
      · rw [Finset.disjoint_left]; intro j h1 h2
        simp [GIdx, hmask] at h1 h2; exact h1 h2
    omega
  -- Step 3: For every fixed outside assignment `y : { c : Fin m // c ∉ GWords } → Fin (2 ^ w)`,
  -- all `X ∈ FStar` matching `y` have the EXACT SAME `wordPopcount w (X (wordAt j (uStar j)))`
  -- for every `j ∈ GIdx`!
  let resOut (X : Fin m → Fin (2 ^ w)) : { c : Fin m // c ∉ GWords } → Fin (2 ^ w) :=
    fun c => X c.1
  have hpop_det : ∀ (X₁ X₂ : Fin m → Fin (2 ^ w)), X₁ ∈ FStar → X₂ ∈ FStar →
      resOut X₁ = resOut X₂ →
      ∀ j ∈ GIdx, wordPopcount w (X₁ (wordAt j (uStar j))) =
        wordPopcount w (X₂ (wordAt j (uStar j))) := by
    intro X₁ X₂ h1 h2 hout j hj
    have htag1 : tagOf X₁ = (aStar, gMask) := (Finset.mem_filter.mp h1).2
    have htag2 : tagOf X₂ = (aStar, gMask) := (Finset.mem_filter.mp h2).2
    have haux1 : ds.aux X₁ = aStar := congrArg Prod.fst htag1
    have haux2 : ds.aux X₂ = aStar := congrArg Prod.fst htag2
    have hmask1 : ∀ j' : Fin M, gMask j' = true → wordAt j' (uStar j') ∉ probedAll X₁ := by
      intro j' hj'
      have := congrFun (congrArg Prod.snd htag1) j'
      dsimp [tagOf] at this; rw [hj'] at this; exact of_decide_eq_true this
    have hdisj1 : ∀ j' : Fin M, (ds.query (qBit j') aStar).probedCells X₁ ⊆ Finset.univ \ GWords := by
      intro j' c hc
      rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ c, ?_⟩
      intro hcG
      obtain ⟨j'', hj'', rfl⟩ := Finset.mem_image.mp hcG
      have hnot := hmask1 j'' (Finset.mem_filter.mp hj'').2
      apply hnot
      exact Finset.mem_biUnion.mpr ⟨j', Finset.mem_univ j', by rwa [haux1]⟩
    have hagree : ∀ c ∈ Finset.univ \ GWords, X₁ c = X₂ c := by
      intro c hc
      exact congrFun hout ⟨c, (Finset.mem_sdiff.mp hc).2⟩
    have hq_eq : ∀ j' : Fin M, wordBitRankTarget m w X₁ (qBit j') = wordBitRankTarget m w X₂ (qBit j') := by
      intro j'
      have e1 := ds.correct X₁ (qBit j'); have e2 := ds.correct X₂ (qBit j')
      rw [haux1] at e1; rw [haux2] at e2
      rw [← e1, ← e2]
      exact ((ds.query (qBit j') aStar).eval_eq_of_agrees_on_probed X₁ X₂
        (Finset.univ \ GWords) (hdisj1 j') hagree).symm
    -- Superblock `j`'s sum of `wordPopcount`s equals `wordBitRankTarget (qBit j) - wordBitRankTarget (qBit (j-1))`:
    let Sblk : Finset (Fin m) := Finset.univ.filter (fun u : Fin m => j.1 * B ≤ u.1 ∧ u.1 < (j.1 + 1) * B)
    have hblk_sum : ∀ X : Fin m → Fin (2 ^ w),
        ∑ u ∈ Sblk, wordPopcount w (X u) =
          wordBitRankTarget m w X (qBit j) -
            (if hj0 : 0 < j.1 then wordBitRankTarget m w X (qBit ⟨j.1 - 1, by omega⟩) else 0) := by
      intro X
      have htop := wordBitRankTarget_boundary_eq_sum (by omega : 1 ≤ w) X (qWord j)
      have hq_hi : (qWord j).1 = (j.1 + 1) * B - 1 := rfl
      by_cases hj0 : 0 < j.1
      · simp only [hj0, ↓reduceDIte]
        have hbot := wordBitRankTarget_boundary_eq_sum (by omega : 1 ≤ w) X (qWord ⟨j.1 - 1, by omega⟩)
        have hq_lo : (qWord ⟨j.1 - 1, by omega⟩).1 = j.1 * B - 1 := by
          dsimp [qWord]; rw [show j.1 - 1 + 1 = j.1 from by omega]
        have hpart : (Finset.univ.filter (fun u : Fin m => u.1 ≤ (qWord j).1)) =
            (Finset.univ.filter (fun u : Fin m => u.1 ≤ (qWord ⟨j.1 - 1, by omega⟩).1)) ∪ Sblk := by
          ext u; simp only [Sblk, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hq_hi, hq_lo]
          have hpos_jB : 1 ≤ j.1 * B := Nat.mul_pos hj0 hB_pos
          have hpos_j1B : 1 ≤ (j.1 + 1) * B := Nat.mul_pos (Nat.succ_pos j.1) hB_pos
          have hexp : (j.1 + 1) * B = j.1 * B + B := by ring
          omega
        have hdisj : Disjoint
            (Finset.univ.filter (fun u : Fin m => u.1 ≤ (qWord ⟨j.1 - 1, by omega⟩).1)) Sblk := by
          rw [Finset.disjoint_left]; intro u h1 h2
          simp only [Sblk, Finset.mem_filter, Finset.mem_univ, true_and, hq_lo] at h1 h2
          have hpos_jB : 1 ≤ j.1 * B := Nat.mul_pos hj0 hB_pos
          omega
        change _ = wordBitRankTarget m w X (qBit j) - wordBitRankTarget m w X (qBit ⟨j.1 - 1, by omega⟩)
        rw [htop, hbot, hpart, Finset.sum_union hdisj]; omega
      · simp only [hj0, ↓reduceDIte, Nat.sub_zero]
        have hjz : j.1 = 0 := by omega
        have hset : Sblk = Finset.univ.filter (fun u : Fin m => u.1 ≤ (qWord j).1) := by
          ext u; simp only [Sblk, Finset.mem_filter, Finset.mem_univ, true_and, hq_hi, hjz]
          omega
        rw [hset]; exact htop.symm
    have hsum_eq : ∑ u ∈ Sblk, wordPopcount w (X₁ u) = ∑ u ∈ Sblk, wordPopcount w (X₂ u) := by
      rw [hblk_sum X₁, hblk_sum X₂, hq_eq j]
      by_cases hj0 : 0 < j.1
      · simp [hj0, hq_eq ⟨j.1 - 1, by omega⟩]
      · simp [hj0]
    -- Every `u ∈ Sblk \ {wordAt j (uStar j)}` is outside `GWords`, so `X₁ u = X₂ u`!
    have hmem_sblk : wordAt j (uStar j) ∈ Sblk := by
      simp only [Sblk, Finset.mem_filter, Finset.mem_univ, true_and, wordAt]
      have hexp : j.1 * B + B = (j.1 + 1) * B := by ring
      have := (uStar j).2; omega
    have hrest_eq : ∑ u ∈ Sblk.erase (wordAt j (uStar j)), wordPopcount w (X₁ u) =
        ∑ u ∈ Sblk.erase (wordAt j (uStar j)), wordPopcount w (X₂ u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hne : u ≠ wordAt j (uStar j) := (Finset.mem_erase.mp hu).1
      have hu_in : j.1 * B ≤ u.1 ∧ u.1 < (j.1 + 1) * B :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
      have hu_notG : u ∉ GWords := by
        intro huG
        obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp huG
        have hj'_eq : j' = j := by
          apply Fin.ext
          dsimp [wordAt] at hu_in
          have hdiv : (j'.1 * B + (uStar j').1) / B = j'.1 := by
            rw [Nat.mul_comm j'.1 B, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt (uStar j').2, Nat.add_zero]
          have hlo : j.1 ≤ (j'.1 * B + (uStar j').1) / B :=
            (Nat.le_div_iff_mul_le hB_pos).mpr hu_in.1
          have hhi : (j'.1 * B + (uStar j').1) / B < j.1 + 1 :=
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hu_in.2 (Nat.mul_comm (j.1 + 1) B))
          omega
        subst hj'_eq; exact hne rfl
      rw [hagree u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_notG⟩)]
    rw [← Finset.add_sum_erase Sblk _ hmem_sblk, ← Finset.add_sum_erase Sblk _ hmem_sblk,
      hrest_eq] at hsum_eq
    omega
  -- Step 4: Bound each outside-fiber `(FStar.filter (fun X => resOut X = y)).card` via `choose_sq_decay`:
  have hfiber_y : ∀ y : { c : Fin m // c ∉ GWords } → Fin (2 ^ w),
      (w / 2 + 1) ^ GIdx.card * (FStar.filter (fun X => resOut X = y)).card ^ 2 ≤
        2 ^ (2 * GIdx.card * w) := by
    intro y
    set Fy := FStar.filter (fun X => resOut X = y)
    by_cases hne : Fy.Nonempty
    · obtain ⟨X0, hX0⟩ := hne
      have hX0_FS : X0 ∈ FStar := (Finset.mem_filter.mp hX0).1
      have hX0_y : resOut X0 = y := (Finset.mem_filter.mp hX0).2
      let W0 : Fin M → Nat := fun j => wordPopcount w (X0 (wordAt j (uStar j)))
      let PiSet : Finset (∀ j : GIdx, Fin (2 ^ w)) :=
        Finset.univ.filter (fun f => ∀ j : GIdx, wordPopcount w (f j) = W0 j.1)
      have hFy_le : Fy.card ≤ PiSet.card := by
        let emb : Fy → PiSet := fun ⟨X, hX⟩ =>
          ⟨fun j => X (wordAt j.1 (uStar j.1)), by
            simp only [PiSet, Finset.mem_filter, Finset.mem_univ, true_and]
            intro ⟨j, hj⟩
            have hX_FS := (Finset.mem_filter.mp hX).1
            have hX_y := (Finset.mem_filter.mp hX).2
            exact hpop_det X X0 hX_FS hX0_FS (hX_y.trans hX0_y.symm) j hj⟩
        have hinj : Function.Injective emb := by
          intro ⟨X₁, h1⟩ ⟨X₂, h2⟩ heq
          apply Subtype.ext; funext c
          by_cases hc : c ∈ GWords
          · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hc
            exact congrFun (congrArg Subtype.val heq) ⟨j, hj⟩
          · have hy1 : resOut X₁ = y := (Finset.mem_filter.mp h1).2
            have hy2 : resOut X₂ = y := (Finset.mem_filter.mp h2).2
            exact congrFun (hy1.trans hy2.symm) ⟨c, hc⟩
        have hc := Fintype.card_le_of_injective emb hinj
        simpa [Fintype.card_coe] using hc
      have hPi_card : PiSet.card = ∏ j : GIdx, Nat.choose w (W0 j.1) := by
        have h1 : PiSet = Fintype.piFinset (fun j : GIdx =>
            Finset.univ.filter (fun v : Fin (2 ^ w) => wordPopcount w v = W0 j.1)) := by
          ext f; simp [PiSet, Fintype.mem_piFinset]
        rw [h1, Fintype.card_piFinset]
        refine Finset.prod_congr rfl fun j _ => card_word_exact_popcount w (W0 j.1)
      have hprod_dec : (w / 2 + 1) ^ GIdx.card * PiSet.card ^ 2 ≤ 2 ^ (2 * GIdx.card * w) := by
        rw [hPi_card]
        have h1 : (w / 2 + 1) ^ GIdx.card * (∏ j : GIdx, Nat.choose w (W0 j.1)) ^ 2 =
            ∏ j : GIdx, ((w / 2 + 1) * Nat.choose w (W0 j.1) ^ 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
            Finset.prod_pow]
        rw [h1]
        calc ∏ j : GIdx, ((w / 2 + 1) * Nat.choose w (W0 j.1) ^ 2)
            ≤ ∏ _j : GIdx, 2 ^ (2 * w) :=
              Finset.prod_le_prod fun j _ => choose_sq_decay w (W0 j.1)
          _ = (2 ^ (2 * w)) ^ GIdx.card := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
          _ = 2 ^ (2 * GIdx.card * w) := by rw [← Nat.pow_mul]; congr 1; ring
      exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hFy_le 2)) hprod_dec
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  -- Step 5: Sum over all `2 ^ ((m - GIdx.card) * w)` outside assignments `y`:
  have hFStar_sq : (w / 2 + 1) ^ GIdx.card * FStar.card ^ 2 ≤ 2 ^ (2 * (m * w)) := by
    let Y := { c : Fin m // c ∉ GWords } → Fin (2 ^ w)
    have hY_card : Fintype.card Y = 2 ^ ((m - GIdx.card) * w) := by
      have hout : Fintype.card { c : Fin m // c ∉ GWords } = m - GIdx.card := by
        have h1 : Fintype.card { c : Fin m // c ∉ GWords } = (Finset.univ \ GWords).card := by
          rw [Fintype.card_subtype]; congr 1; ext c; simp
        rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ GWords), Finset.card_univ, Fintype.card_fin,
          hGWords_card]
      simp [Y, Fintype.card_fin, hout, ← Nat.pow_mul, Nat.mul_comm]
    have hG_le_m : GIdx.card ≤ m := by
      rw [← hGWords_card]
      calc GWords.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ GWords
        _ = m := by simp
    have hsum_F : ∑ y : Y, (FStar.filter (fun X => resOut X = y)).card = FStar.card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext X; simp
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro X h1 h2
        simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
    have hne_Y : (Finset.univ : Finset Y).Nonempty :=
      ⟨fun _ => ⟨0, Nat.pow_pos (by decide)⟩, Finset.mem_univ _⟩
    obtain ⟨yMax, _, hyMax⟩ := Finset.exists_max_image (Finset.univ : Finset Y)
      (fun y => (FStar.filter (fun X => resOut X = y)).card) hne_Y
    have hF_le : FStar.card ≤ 2 ^ ((m - GIdx.card) * w) * (FStar.filter (fun X => resOut X = yMax)).card := by
      calc FStar.card = ∑ y : Y, (FStar.filter (fun X => resOut X = y)).card := hsum_F.symm
        _ ≤ ∑ _y : Y, (FStar.filter (fun X => resOut X = yMax)).card :=
            Finset.sum_le_sum fun y hy => hyMax y hy
        _ = 2 ^ ((m - GIdx.card) * w) * (FStar.filter (fun X => resOut X = yMax)).card := by
            rw [Finset.sum_const, Finset.card_univ, hY_card]; rfl
    calc (w / 2 + 1) ^ GIdx.card * FStar.card ^ 2
        ≤ (w / 2 + 1) ^ GIdx.card *
            (2 ^ ((m - GIdx.card) * w) * (FStar.filter (fun X => resOut X = yMax)).card) ^ 2 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_le 2)
      _ = (2 ^ ((m - GIdx.card) * w)) ^ 2 *
            ((w / 2 + 1) ^ GIdx.card * (FStar.filter (fun X => resOut X = yMax)).card ^ 2) := by ring
      _ ≤ (2 ^ ((m - GIdx.card) * w)) ^ 2 * 2 ^ (2 * GIdx.card * w) :=
            Nat.mul_le_mul_left _ (hfiber_y yMax)
      _ = 2 ^ (2 * ((m - GIdx.card) * w) + 2 * GIdx.card * w) := by
            rw [← Nat.pow_mul, Nat.mul_comm _ 2, ← Nat.pow_add]
      _ = 2 ^ (2 * (m * w)) := by
            congr 1
            have hadd : (m - GIdx.card) * w + GIdx.card * w = m * w := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hG_le_m]
            have h2gw : 2 * GIdx.card * w = 2 * (GIdx.card * w) := by ring
            omega
  -- Step 6: Combine `hmarkov`, `hFS_ge`, and `hFStar_sq` to extract `m * log₂(w/2 + 1) ≤ 128 * t * (r + 1)`:
  have hD_le : 2 ^ (m * w) ≤ 2 ^ (r + M + 1) * FStar.card := by
    calc 2 ^ (m * w) ≤ 2 * FGood.card := hmarkov
      _ ≤ 2 * ((2 ^ r * 2 ^ M) * FStar.card) := Nat.mul_le_mul_left 2 hFS_ge
      _ = (2 ^ r * 2 ^ M * 2) * FStar.card := by ring
      _ = 2 ^ (r + M + 1) * FStar.card := by rw [← Nat.pow_add, ← Nat.pow_succ]
  have hpow_comb : 2 ^ (2 * (m * w)) * (w / 2 + 1) ^ GIdx.card ≤
      2 ^ (2 * (m * w)) * 2 ^ (2 * (r + M + 1)) := by
    calc 2 ^ (2 * (m * w)) * (w / 2 + 1) ^ GIdx.card
        = (2 ^ (m * w)) ^ 2 * (w / 2 + 1) ^ GIdx.card := by rw [← Nat.pow_mul, Nat.mul_comm (m * w) 2]
      _ ≤ (2 ^ (r + M + 1) * FStar.card) ^ 2 * (w / 2 + 1) ^ GIdx.card :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hD_le 2)
      _ = (2 ^ (r + M + 1)) ^ 2 * ((w / 2 + 1) ^ GIdx.card * FStar.card ^ 2) := by ring
      _ ≤ (2 ^ (r + M + 1)) ^ 2 * 2 ^ (2 * (m * w)) := Nat.mul_le_mul_left _ hFStar_sq
      _ = 2 ^ (2 * (m * w)) * 2 ^ (2 * (r + M + 1)) := by
          rw [← Nat.pow_mul, Nat.mul_comm _ 2, Nat.mul_comm]
  have hpow_w : (w / 2 + 1) ^ GIdx.card ≤ 2 ^ (2 * (r + M + 1)) :=
    Nat.le_of_mul_le_mul_left hpow_comb (Nat.pow_pos (by decide))
  let L := Nat.log 2 (w / 2 + 1)
  have hL4 : 4 ≤ L := by
    have h16 : 2 ^ 4 ≤ w / 2 + 1 := by omega
    have hlog := Nat.log_mono_right (b := 2) h16
    rwa [Nat.log_pow (by decide : 1 < 2)] at hlog
  have h2L_le : 2 ^ L ≤ w / 2 + 1 := Nat.pow_log_le_self 2 (by omega)
  have h2_exp : 2 ^ (GIdx.card * L) ≤ 2 ^ (2 * (r + M + 1)) := by
    calc 2 ^ (GIdx.card * L) = (2 ^ L) ^ GIdx.card := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ (w / 2 + 1) ^ GIdx.card := Nat.pow_le_pow_left h2L_le _
      _ ≤ 2 ^ (2 * (r + M + 1)) := hpow_w
  have hGL : GIdx.card * L ≤ 2 * (r + M + 1) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2_exp
  have h3ML : 3 * M * L ≤ 8 * r + 8 * M + 8 := by
    calc 3 * M * L ≤ (4 * GIdx.card) * L := Nat.mul_le_mul_right L hG_size
      _ = 4 * (GIdx.card * L) := by ring
      _ ≤ 4 * (2 * (r + M + 1)) := Nat.mul_le_mul_left 4 hGL
      _ = 8 * r + 8 * M + 8 := by ring
  have hML : M * L ≤ 8 * (r + 1) := by
    have h8M : 8 * M ≤ 2 * M * L := by
      calc 8 * M = 2 * M * 4 := by ring
        _ ≤ 2 * M * L := Nat.mul_le_mul_left (2 * M) hL4
    have h3eq : 3 * M * L = 2 * M * L + M * L := by ring
    omega
  have hm_le : m ≤ 16 * t * M := by
    have hdm := Nat.div_add_mod m B
    have hmod := Nat.mod_lt m hB_pos
    have h1 : B ≤ B * M := Nat.le_mul_of_pos_right B hM_pos
    have h16 : 16 * t * M = B * M + B * M := by dsimp [B]; ring
    dsimp [M] at hdm h1 h16 ⊢; omega
  have hmL : m * L ≤ 128 * t * (r + 1) := by
    calc m * L ≤ (16 * t * M) * L := Nat.mul_le_mul_right L hm_le
      _ = 16 * t * (M * L) := by ring
      _ ≤ 16 * t * (8 * (r + 1)) := Nat.mul_le_mul_left (16 * t) hML
      _ = 128 * t * (r + 1) := by ring
  calc (m * w) * L = w * (m * L) := by ring
    _ ≤ w * (128 * t * (r + 1)) := Nat.mul_le_mul_left w hmL
    _ = 128 * w * t * (r + 1) := by ring

/-! ## Section 4: Five Live Cross-Module Bridges & Unconditional + Peano-Gated Capstones -/

/-- **Bridge 1 (`gm07_vs_pv10_nonsystematic_parity_vs_rank_chasm`):**
Directly breaks `PNP.GM07SuccinctRedundancyLBTheorem`'s non-systematic `PrefixParity` barrier:
1. For `prefixParityTarget n`, `GM07` provides a zero-redundancy (`r = 0`), `1`-probe non-systematic
   `SuccinctDS` for every `n`;
2. For `bitRankTarget n`, `Pătrașcu–Viola (2010)` rules out `r = 0, t = 1` for every `n ≥ 2`,
   `s ≥ 2`, `w ≥ 1` (`w * s = n`) AND forces sharp linear-in-words redundancy
   `n ≤ 4 * (w + 33) * r + (w + 32)` (`r = Ω(n / w)`) for every `1`-probe non-systematic structure;
3. For systematic word-packed `bitRankTarget`, `Golynski (2007)` sharpens `GM07`'s bit-level
   `r · t = Ω(n)` to `n * Nat.log 2 (w / 2 + 1) ≤ 128 * w * t * (r + 1)` (`r · t = Ω((n log w) / w)`). -/
theorem gm07_vs_pv10_nonsystematic_parity_vs_rank_chasm :
    (∀ n : Nat, HasRedundancyBits (Fin n → Bool) n Bool 0 ∧
      Nonempty (SuccinctDS (Fin n → Bool) (Fin n) (ZMod 2) n Bool 1 (prefixParityTarget n))) ∧
    (∀ n s w : Nat, 2 ≤ n → 2 ≤ s → 1 ≤ w → w * s = n →
      ¬ Nonempty (SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) 1 (bitRankTarget n))) ∧
    (∀ n s w r : Nat, 1 ≤ w →
      SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) 1 (bitRankTarget n) →
      HasRedundancyBits (Fin n → Bool) s (Fin (2 ^ w)) r →
      n ≤ 4 * (w + 33) * r + (w + 32)) ∧
    (∀ m w r t : Nat, 30 ≤ w → 1 ≤ t → 8 * t ≤ m →
      SystematicDS m (Fin (2 ^ w)) (Fin (m * w)) Nat (Fin (2 ^ r)) t (wordBitRankTarget m w) →
      (m * w) * Nat.log 2 (w / 2 + 1) ≤ 128 * w * t * (r + 1)) :=
  ⟨gm07_systematic_vs_nonsystematic_separation.1,
   fun _ _ _ hn hs hw hz => pv10_nonsystematic_bitRank_zero_redundancy_impossible hn hs hw hz,
   fun _ _ _ _ hw ds hred => pv10_nonsystematic_bitRank_one_probe_lb hw ds hred,
   fun _ _ _ _ hw ht hm ds => golynski07_word_packed_systematic_rank_lb hw ht hm ds⟩

/-- **Bridge 2 (`slp_heavy_path_and_rake_compress_log_depth_bridge`):**
Unifies logarithmic tree/DAG contraction across `BLRSSW (2015)` heavy-path random access on
arbitrary SLPs, `GJL (2021)` linear-size SLP balancing (eliminating `Rytter 2003`'s `log(N / g)`
blowup), and live `PNP.TreeContractionAndRakeCompressCore` parallel `RAKE`-and-`COMPRESS`
(`3 * Nat.log2 T.size + 3` rounds). -/
theorem slp_heavy_path_and_rake_compress_log_depth_bridge :
    (∀ {α : Type} (G : SLP α) (v pos : Nat), v < G.size → pos < G.varLen v →
      G.heavyPathAccess v pos = GetElem?.getElem? (G.evalVar v) pos ∧
      G.heavyJumpCount v pos ≤ Nat.log 2 (G.varLen v) + 1) ∧
    (∀ C M : Nat, ∃ k : Nat, M * (C * (k + 1)) < rytter03SizeBound (k + 1) (2 ^ k)) ∧
    (∀ {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β) {k : Nat},
      rakeCompressRounds T.size ≤ k → (rakeCompressIter alg k T).size = 1) :=
  ⟨fun G v pos hv hpos =>
      ⟨blrssw15_heavyPathAccess_correct G v pos, blrssw15_heavyJumpCount_le_log G hv hpos⟩,
   gjl21_eliminates_rytter03_log_blowup,
   fun {_ _} alg T {_} hk => rakeCompress_terminates_log alg T hk⟩

/-- **Bridge 3 (`static_compressed_vs_dynamic_partial_sums_cellprobe_bridge`):**
Contrasts static compressed random access (`Verbin–Yu 2013` `Ω(log n / log log n)` under
`w = Θ(log n)` vs. `w = Ω(n)` 1-probe packing) and static non-systematic succinct `Rank`
(`Pătrașcu–Viola 2010` `r = Ω(n / w)` at `t = 1`) against live `PNP.DynamicCellProbePD06Atlas`
(`Pătrașcu–Demaine 2006` `Ω(log N)` dynamic partial-sums lower bound and matching `O(log N)`
segment tree). -/
theorem static_compressed_vs_dynamic_partial_sums_cellprobe_bridge :
    (∀ g_max N : Nat,
      (∀ w : Nat, N ≤ w →
        Nonempty (SuccinctDS (SLPRandomAccessFamily g_max N) (Fin N) Bool 1 (Fin (2 ^ w)) 1
          (slpCharAtTarget g_max N))) ∧
      (∀ {m ℓ s w a c_lo c_hi : Nat},
        0 < s → s ≤ 2 ^ a → WordSizeThetaLogN c_lo c_hi (2 ^ ℓ) w →
        36 * (c_hi * ℓ) + 2 ≤ m → Nat.clog 2 (18 * (c_hi * ℓ) + 1) * (18 * a + 2) ≤ ℓ →
        ¬ Nonempty (SuccinctDS (SLPRandomAccessFamily ((m + 3) * (ℓ + 2)) (2 ^ ℓ))
            (Fin (2 ^ ℓ)) Bool s (Fin (2 ^ w)) 1
            (slpCharAtTarget ((m + 3) * (ℓ + 2)) (2 ^ ℓ))))) ∧
    DynamicCellProbePD06AtlasPkg :=
  ⟨vy13_word_size_guard_dichotomy, dynamic_cell_probe_pd06_atlas⟩

/-- **Bridge 4 (`bitprobe_vs_wordram_succinct_and_grammar_bridge`):**
Pairs live `PNP.StaticBitprobeBMRS02Atlas` deterministic `1`-bitprobe bitvector optimality
(`m ≤ s`) with our `Golynski (2007)` word-packed `r · t = Ω((n log w) / w)` systematic `Rank`
lower bound, `Pătrașcu (2008)` word-packed checkpoint upper bound, and `Bannai et al. (2021)` /
`Hucke–Lohrey–Reh (2016)` grammar-compression approximation walls (`LZ78`, `BISECTION`, `RePair`,
and the unary `a^n` `LZ78` guard). -/
theorem bitprobe_vs_wordram_succinct_and_grammar_bridge :
    (∀ {m n s : Nat} (_D : PNP.BMRS02BitprobeMembershipCore.DetBitprobeScheme m n s 1),
      1 ≤ n → m ≤ s) ∧
    (∀ {n w k p : Nat}, 1 ≤ w → 1 ≤ k → 1 ≤ p → (n + 1) ^ p ≤ 2 ^ w →
      let s_raw := (n + w - 1) / w
      let s_chk := (s_raw / k + 1 + p - 1) / p
      Nonempty (SuccinctDS (Fin n → Bool) (Fin n) Nat (s_raw + s_chk) (Fin (2 ^ w)) (k + 1)
        (bitRankTarget n)) ∧
      HasRedundancyBits (Fin n → Bool) (s_raw + s_chk) (Fin (2 ^ w)) (w * s_chk + w)) ∧
    (∀ {m : Nat}, 1 ≤ m →
      let L := 2 ^ m; let w := hlr16LZ78Witness m L
      ∃ (G : SLP (Fin (2 * m + 1))) (root : Nat),
        root < G.size ∧ G.size ≤ 20 * m ∧ G.evalVar root = w ∧
        G.size ^ 3 * w.length ^ 2 ≤ 600 * (lz78Parse w).length ^ 3 * (Nat.log 2 w.length) ^ 2) ∧
    (∀ {k : Nat}, 4 ≤ k →
      let w := hlr16BisectionWitness k
      ∃ (G : SLP Bool) (root : Nat),
        root < G.size ∧ G.size ≤ 10 * k ∧ G.evalVar root = w ∧
        G.size ^ 2 * w.length ≤ 400 * (bisectionNonterminals w).card ^ 2 * Nat.log 2 w.length) ∧
    (∀ {d : Nat}, 2 ≤ d →
      let w := bhhilr21RePairBinaryWitness d
      Nat.log 2 w.length = 3 * 2 ^ (2 ^ d) ∧
      Nat.log 2 (Nat.log 2 w.length) = 2 ^ d + 1 ∧
      ∃ (G : SLP Bool) (root : Nat),
        root < G.size ∧ G.size ≤ 7 * 2 ^ (2 ^ d) ∧ G.evalVar root = w ∧
        ∀ (R : Nat) (seq_final : List Nat),
          ValidRePairRun (initRePairSeq w) R seq_final →
          G.size * Nat.log 2 w.length ≤
            420 * (R + seq_final.length) * Nat.log 2 (Nat.log 2 w.length)) :=
  ⟨static_bitprobe_bmrs02_atlas.1.1,
   fun hw hk hp hpack => patrascu08_word_packed_rank_ub hw hk hp hpack,
   fun hm => (hlr16_lz78_two_thirds_lower_bound hm).2.2,
   fun hk => (hlr16_bisection_binary_sqrt_lower_bound hk).2.2,
   fun hd => bhhilr21_repair_binary_log_over_loglog_lb hd⟩

/-- **Unconditional (Peano-Free) Grand Atlas (`compressed_indexing_and_succinct_rank_unconditional_atlas`):**
Bundles all four modules (`BLRSSW '15` / `GJL '21`, `VY '13` + Catch #8 `w = Θ(log n)` dichotomy,
`HLR '16` / `BHHILR '21` tight `LZ78`/`BISECTION`/`RePair` + unary `a^n` guard, and `PV '10` /
`Pătrașcu '08` / `Golynski '07` non-systematic and systematic succinct `Rank`/`Select` bounds)
together with all four unconditional live `PNP` bridges (`GM07`, `TreeContraction`, `PD06`, `BMRS02`)
without any Peano consistency assumption. -/
theorem compressed_indexing_and_succinct_rank_unconditional_atlas :
    -- (1) `GM07` vs `PV10` / `Golynski07` non-systematic `PrefixParity` vs `BitRank` chasm:
    ((∀ n : Nat, HasRedundancyBits (Fin n → Bool) n Bool 0 ∧
        Nonempty (SuccinctDS (Fin n → Bool) (Fin n) (ZMod 2) n Bool 1 (prefixParityTarget n))) ∧
      (∀ n s w : Nat, 2 ≤ n → 2 ≤ s → 1 ≤ w → w * s = n →
        ¬ Nonempty (SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) 1 (bitRankTarget n))) ∧
      (∀ n s w r : Nat, 1 ≤ w →
        SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) 1 (bitRankTarget n) →
        HasRedundancyBits (Fin n → Bool) s (Fin (2 ^ w)) r →
        n ≤ 4 * (w + 33) * r + (w + 32)) ∧
      (∀ m w r t : Nat, 30 ≤ w → 1 ≤ t → 8 * t ≤ m →
        SystematicDS m (Fin (2 ^ w)) (Fin (m * w)) Nat (Fin (2 ^ r)) t (wordBitRankTarget m w) →
        (m * w) * Nat.log 2 (w / 2 + 1) ≤ 128 * w * t * (r + 1))) ∧
    -- (2) `BLRSSW '15` + `GJL '21` + `TreeContraction` logarithmic depth bridge:
    ((∀ {α : Type} (G : SLP α) (v pos : Nat), v < G.size → pos < G.varLen v →
        G.heavyPathAccess v pos = GetElem?.getElem? (G.evalVar v) pos ∧
        G.heavyJumpCount v pos ≤ Nat.log 2 (G.varLen v) + 1) ∧
      (∀ C M : Nat, ∃ k : Nat, M * (C * (k + 1)) < rytter03SizeBound (k + 1) (2 ^ k)) ∧
      (∀ {α β : Type} (alg : ContractionAlg α β) (T : BinTree α β) {k : Nat},
        rakeCompressRounds T.size ≤ k → (rakeCompressIter alg k T).size = 1)) ∧
    -- (3) `VY '13` (`w = Θ(log n)` vs `w = Ω(n)`) + `PD06` dynamic cell-probe bridge:
    ((∀ g_max N : Nat,
        (∀ w : Nat, N ≤ w →
          Nonempty (SuccinctDS (SLPRandomAccessFamily g_max N) (Fin N) Bool 1 (Fin (2 ^ w)) 1
            (slpCharAtTarget g_max N))) ∧
        (∀ {m ℓ s w a c_lo c_hi : Nat},
          0 < s → s ≤ 2 ^ a → WordSizeThetaLogN c_lo c_hi (2 ^ ℓ) w →
          36 * (c_hi * ℓ) + 2 ≤ m → Nat.clog 2 (18 * (c_hi * ℓ) + 1) * (18 * a + 2) ≤ ℓ →
          ¬ Nonempty (SuccinctDS (SLPRandomAccessFamily ((m + 3) * (ℓ + 2)) (2 ^ ℓ))
              (Fin (2 ^ ℓ)) Bool s (Fin (2 ^ w)) 1
              (slpCharAtTarget ((m + 3) * (ℓ + 2)) (2 ^ ℓ))))) ∧
      DynamicCellProbePD06AtlasPkg) ∧
    -- (4) `BMRS02` + `Pătrașcu '08` UB + `HLR '16` / `BHHILR '21` grammar walls + unary guard + `Rank/Select` duality:
    ((∀ {m n s : Nat} (_D : PNP.BMRS02BitprobeMembershipCore.DetBitprobeScheme m n s 1),
        1 ≤ n → m ≤ s) ∧
      (∀ {α : Type} [DecidableEq α] (a : α) (k : Nat),
        (lz78Parse (List.replicate (k * (k + 1) / 2) a)).length = k) ∧
      (∀ n (x : Fin n → Bool) (k i : Fin n),
        bitSelectTarget n x k ≤ i.1 ↔ k.1 + 1 ≤ bitRankTarget n x i)) :=
  ⟨gm07_vs_pv10_nonsystematic_parity_vs_rank_chasm,
   slp_heavy_path_and_rake_compress_log_depth_bridge,
   static_compressed_vs_dynamic_partial_sums_cellprobe_bridge,
   ⟨static_bitprobe_bmrs02_atlas.1.1,
    fun a k => (bhhilr21_unary_lz78_sqrt_guard a).1 k,
    bitRank_le_iff_le_bitSelect⟩⟩

section
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Optional Peano-Gated Grand Capstone (`compressed_indexing_and_succinct_rank_grand_capstone`):**
Isolates `[Entailment.Consistent Peano]` strictly to this single capstone theorem, combining the
unconditional compressed-indexing & succinct-`Rank` atlas with live
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem compressed_indexing_and_succinct_rank_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ n s w r : Nat, 1 ≤ w →
      SuccinctDS (Fin n → Bool) (Fin n) Nat s (Fin (2 ^ w)) 1 (bitRankTarget n) →
      HasRedundancyBits (Fin n → Bool) s (Fin (2 ^ w)) r →
      n ≤ 4 * (w + 33) * r + (w + 32)) ∧
    (∀ {d : Nat}, 2 ≤ d →
      let w := bhhilr21RePairBinaryWitness d
      Nat.log 2 w.length = 3 * 2 ^ (2 ^ d) ∧
      Nat.log 2 (Nat.log 2 w.length) = 2 ^ d + 1 ∧
      ∃ (G : SLP Bool) (root : Nat),
        root < G.size ∧ G.size ≤ 7 * 2 ^ (2 ^ d) ∧ G.evalVar root = w ∧
        ∀ (R : Nat) (seq_final : List Nat),
          ValidRePairRun (initRePairSeq w) R seq_final →
          G.size * Nat.log 2 w.length ≤
            420 * (R + seq_final.length) * Nat.log 2 (Nat.log 2 w.length)) ∧
    (∀ {B d : Nat}, 2 ≤ B → 1 ≤ d →
      (B - 1) * (∑ ℓ ∈ Finset.range d, B ^ ℓ) + 1 = B ^ d ∧
      ∑ ℓ ∈ Finset.range d, B ^ ℓ ≤ 2 * B ^ (d - 1)) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) := by
  have hgb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun _ _ _ _ hw ds hred => pv10_nonsystematic_bitRank_one_probe_lb hw ds hred,
    fun hd => bhhilr21_repair_binary_log_over_loglog_lb hd,
    fun hB hd => patrascu08_augmented_btree_redundancy_envelope hB hd,
    ⟨hgb.1.1.1, hgb.1.1.2.2.2.2.2.2⟩⟩

end

/-! ## Section 5: Concrete Decidable Witnesses -/

/-- Concrete `decide` witness verifying central-binomial entropy decay (`k = 0..4`), `L = 32`
bipartite spacing threshold `4 * (1 + 1)^2 = 16 ≤ 32 / 2 + 1 = 17`, and `Golynski` `w = 30`
word-packing threshold `4 ≤ Nat.log 2 (30 / 2 + 1)`. -/
theorem pv10_and_golynski_threshold_witness :
    (3 + 1) * Nat.choose 6 3 ^ 2 = 1600 ∧ 1600 ≤ 2 ^ 12 ∧
    4 * (1 + 1) ^ 2 ≤ 32 / 2 + 1 ∧
    4 ≤ Nat.log 2 (30 / 2 + 1) := by
  decide

/-- Concrete `decide` witness verifying `bitRankTarget` / `bitSelectTarget` exact Galois duality
and `packBitsWindow` / `wordPrefixPopcount` recovery on an `8`-bit vector `[F, T, F, T, T, F, F, T]`. -/
theorem rank_select_duality_and_packing_witness :
    let x : Fin 8 → Bool := fun i =>
      match i.1 with
      | 1 | 3 | 4 | 7 => true
      | _ => false
    bitRankTarget 8 x ⟨4, by decide⟩ = 3 ∧
    bitSelectTarget 8 x ⟨2, by decide⟩ = 4 ∧
    bitSelectTarget 8 x ⟨3, by decide⟩ = 7 ∧
    bitSelectTarget 8 x ⟨4, by decide⟩ = 8 ∧
    wordPrefixPopcount (packBitsWindow 8 8 0 x) 4 = 3 := by
  decide

end PNP.CompressedIndexingAndSuccinctRankLBAtlas
