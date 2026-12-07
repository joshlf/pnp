/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Rack82RelativizedRPModelCore

/-!
# Rackoff (1982) Two-Oracle Relativized Separations: `P^A = RP^A ⊊ NP^A` and `P^B ⊊ RP^B = NP^B`

This module formalizes the two flagship relativized oracle separation theorems of Charles Rackoff,
*"Relativized Questions Involving Probabilistic Algorithms"*, *Journal of the ACM*
**29**(1):261–268 (1982), `doi:10.1145/322290.322306` (preliminary version in *10th ACM STOC*,
1978, pp. 338–342, `doi:10.1145/800133.804363`).

## Main Contents

1. **Exact Double-Counting & Rackoff Heavy-Query Lemma (Section 1):**
   - Exact double-counting identity (`rack82_query_double_count`): summing over all `w ∈ {0, 1}^n`
     the probability `Pr_r[M^O(x, r) queries w]` is bounded by the per-run query budget `t`.
   - Heavy-query cardinality bound (`rack82_heavy_query_card_bound`): for any threshold `p > 0`,
     the set `Heavy := {w ∈ {0, 1}^n | Pr_r[M^O(x, r) queries w] ≥ p}` satisfies
     `p * |Heavy| ≤ t`. In particular, for `p = 1 / (2 * t)`, `|Heavy| ≤ 2 * t ^ 2`.
   - **Key Rackoff Counting Lemma (`rack82_single_witness_low_rp_hit_prob`):**
     Flipping one string `w ∉ Heavy` at length `n` changes `M.accProb O x` by strictly less than
     `1 / (2 * t)` (and when `2 * t^2 < 2^n`, such a non-heavy string always exists).
   - Multi-constraint witness selection (`rack82_exists_unqueried_nonheavy_witness`).
2. **Flagship Theorem 1 — Oracle `A` (`P^A = RP^A ⊊ NP^A`) (Section 2):**
   - Splits `oracleA` cleanly into an even-length coding oracle `oracleQ` (defined purely by
     structural recursion on word length, completely independent of odd lengths) and an odd-length
     sparse diagonalizer `oracleD` planting at most one unqueried secret witness `w_k` at each
     super-exponentially spaced odd length `diagLenA k`.
   - Any `RP^{oracleA}` machine `M_i` on `x` (time budget `< T`) is simulated deterministically in
     `P^{oracleA}` (`simDetMachA i`): Phase 1 brute-forces all small stages `2^(diagLenA j) ≤ 16 T²`
     (`< 32 T²` queries), Phase 2 queries all `≤ 4 T²` heavy strings (`≥ 1/(4 T)` hit probability)
     at the unique large stage `diagLenA k* ≤ T`, and a final `oracleQ` query checks threshold
     `1/4 ≤ accProb`. If `w_{k*}` is non-heavy, single-witness perturbation sensitivity bounds the
     probability shift by `< 1/(4 T) ≤ 1/4`, cleanly separating `≥ 1/2` from `0`!
   - Proves `rack82_oracleA_P_eq_RP`, `rack82_oracleA_testLang_in_NP`,
     `rack82_oracleA_testLang_not_in_P`, and **`rack82_oracle_P_eq_RP_ne_NP`**.
3. **Flagship Theorem 2 — Oracle `B` (`P^B ⊊ RP^B = NP^B`) (Section 3):**
   - Defines `oracleB` by structural recursion on word length with odd diagonalization schedule
     `diagLenB k` (`2 * T_k + 2 < 2 ^ (diagLenB k / 2)`), `≥ 1/2`-dense witness regions at every
     accepting `diagLenB k` and every even length `≥ 2`, `false`-restraint preserving `D_k`'s query
     trace, and `[false, false]`-prefixed dense `NP`-to-`RP` coding blocks.
   - Proves `rack82_oracleB_RP_eq_NP`, `rack82_oracleB_testLang_in_RP`,
     `rack82_oracleB_testLang_not_in_P`, and **`rack82_oracle_P_ne_RP_eq_NP`**.
4. **Unified Rackoff (1982) Relativization Barrier (Section 4):**
   - **`rack82_full_relativization_barrier`:** Unconditionally exhibits both `oracleA`
     (`P^A = RP^A ⊊ NP^A`) and `oracleB` (`P^B ⊊ RP^B = NP^B`).
-/

set_option autoImplicit false

namespace PNP.Rack82TwoOracleSeparationsCore

open scoped BigOperators
open PNP.Rack82RelativizedRPModelCore

/-! ## Section 1: Exact Double-Counting & Rackoff Heavy-Query Lemma -/

/-- Query hit count `|{r | w ∈ M.traceAt O x r}|` for a probabilistic machine `M` on `(O, x)`
and candidate query word `w`. -/
def queryHitCount (M : ProbOracleMach) (O : Oracle) (x w : Word) : Nat :=
  (Finset.univ.filter fun r : Fin (2 ^ (M.coinBound.eval x.length)) =>
    w ∈ M.traceAt O x r).card

/-- Rational query hit probability `Pr_r[M^O(x, r) queries w]`. -/
def queryHitProb (M : ProbOracleMach) (O : Oracle) (x w : Word) : ℚ :=
  (queryHitCount M O x w : ℚ) / (2 ^ (M.coinBound.eval x.length) : ℚ)

/-- The set of length-`n` strings `w` queried by `M^O(x)` with probability at least `p`. -/
def heavyQuerySet (M : ProbOracleMach) (O : Oracle) (x : Word) (n : Nat) (p : ℚ) :
    Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun w : Fin (2 ^ n) => p ≤ queryHitProb M O x (finToWord n w)

/-- Pointwise oracle update flipping a single word `w₀` to Boolean `b`. -/
def updateOracle (O : Oracle) (w₀ : Word) (b : Bool) : Oracle :=
  fun q => if q = w₀ then b else O q

/-- Helper: for any fixed coin string `r`, the number of `n`-bit words `w : Fin (2 ^ n)`
appearing in `M.traceAt O x r` is at most `(M.traceAt O x r).length ≤ M.timeBound.eval |x|`. -/
theorem card_queried_words_le (M : ProbOracleMach) (O : Oracle) (x : Word) (n : Nat)
    (r : Fin (2 ^ (M.coinBound.eval x.length))) :
    (Finset.univ.filter fun w : Fin (2 ^ n) => finToWord n w ∈ M.traceAt O x r).card ≤
      M.timeBound.eval x.length := by
  let S : Finset (Fin (2 ^ n)) :=
    Finset.univ.filter fun w : Fin (2 ^ n) => finToWord n w ∈ M.traceAt O x r
  have hsub : S.image (finToWord n) ⊆ (M.traceAt O x r).toFinset := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
    exact List.mem_toFinset.mpr (Finset.mem_filter.mp hw).2
  have hinj : S.card = (S.image (finToWord n)).card :=
    (Finset.card_image_of_injective S (fun _ _ h => finToWord_injective h)).symm
  calc S.card = (S.image (finToWord n)).card := hinj
    _ ≤ (M.traceAt O x r).toFinset.card := Finset.card_le_card hsub
    _ ≤ (M.traceAt O x r).length := List.toFinset_card_le _
    _ ≤ M.timeBound.eval x.length := M.traceAt_length_le O x r

/-- **Exact Double-Counting Identity (`rack82_query_double_count`):**
Summing `Pr_r[M^O(x, r) queries finToWord n w]` over all `w ∈ Fin (2 ^ n)` is at most the
per-run query budget `M.timeBound.eval |x|`. -/
theorem rack82_query_double_count (M : ProbOracleMach) (O : Oracle) (x : Word) (n : Nat) :
    ∑ w : Fin (2 ^ n), queryHitProb M O x (finToWord n w) ≤ (M.timeBound.eval x.length : ℚ) := by
  set m := M.coinBound.eval x.length
  set T := M.timeBound.eval x.length
  have hswap :
      ∑ w : Fin (2 ^ n), queryHitCount M O x (finToWord n w) =
      ∑ r : Fin (2 ^ m),
        (Finset.univ.filter fun w : Fin (2 ^ n) => finToWord n w ∈ M.traceAt O x r).card := by
    simp only [queryHitCount, Finset.card_filter]
    exact Finset.sum_comm
  have hnat : ∑ w : Fin (2 ^ n), queryHitCount M O x (finToWord n w) ≤ 2 ^ m * T := by
    rw [hswap]
    calc ∑ r : Fin (2 ^ m),
          (Finset.univ.filter fun w : Fin (2 ^ n) => finToWord n w ∈ M.traceAt O x r).card
        ≤ ∑ _r : Fin (2 ^ m), T :=
          Finset.sum_le_sum fun r _ => card_queried_words_le M O x n r
      _ = 2 ^ m * T := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h2m_pos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  unfold queryHitProb
  have hsum_div : (∑ w : Fin (2 ^ n), (queryHitCount M O x (finToWord n w) : ℚ) / (2 ^ m : ℚ)) =
      (∑ w : Fin (2 ^ n), (queryHitCount M O x (finToWord n w) : ℚ)) / (2 ^ m : ℚ) := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [hsum_div, div_le_iff₀ h2m_pos]
  have hq : (∑ w : Fin (2 ^ n), (queryHitCount M O x (finToWord n w) : ℚ)) ≤
      (2 ^ m : ℚ) * (T : ℚ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hnat
  linarith

/-- **Rackoff Heavy-Query Cardinality Bound (`rack82_heavy_query_card_bound`):**
For every threshold `p > 0`, the set `heavyQuerySet M O x n p` of length-`n` words queried with
probability at least `p` satisfies `p * |heavyQuerySet| ≤ M.timeBound.eval |x|`. -/
theorem rack82_heavy_query_card_bound (M : ProbOracleMach) (O : Oracle) (x : Word) (n : Nat)
    {p : ℚ} (_hp : 0 < p) :
    p * ((heavyQuerySet M O x n p).card : ℚ) ≤ (M.timeBound.eval x.length : ℚ) := by
  have h1 : p * ((heavyQuerySet M O x n p).card : ℚ) ≤
      ∑ w ∈ heavyQuerySet M O x n p, queryHitProb M O x (finToWord n w) := by
    calc p * ((heavyQuerySet M O x n p).card : ℚ)
        = ∑ _w ∈ heavyQuerySet M O x n p, p := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ heavyQuerySet M O x n p, queryHitProb M O x (finToWord n w) := by
            apply Finset.sum_le_sum
            intro w hw
            exact (Finset.mem_filter.mp hw).2
  have h2 : ∑ w ∈ heavyQuerySet M O x n p, queryHitProb M O x (finToWord n w) ≤
      ∑ w : Fin (2 ^ n), queryHitProb M O x (finToWord n w) := by
    apply Finset.sum_le_univ_sum_of_nonneg
    intro w
    unfold queryHitProb; positivity
  exact le_trans h1 (le_trans h2 (rack82_query_double_count M O x n))

/-- Specialized Rackoff `1 / (2 * t)` heavy-query bound: for `t = M.timeBound.eval |x| ≥ 1`,
`|heavyQuerySet M O x n (1 / (2 * t))| ≤ 2 * t ^ 2`. -/
theorem rack82_heavy_query_card_two_t_sq (M : ProbOracleMach) (O : Oracle) (x : Word) (n : Nat)
    (ht : 1 ≤ M.timeBound.eval x.length) :
    (heavyQuerySet M O x n (1 / (2 * (M.timeBound.eval x.length : ℚ)))).card ≤
      2 * (M.timeBound.eval x.length) ^ 2 := by
  set t := M.timeBound.eval x.length
  have ht_pos : (0 : ℚ) < (t : ℚ) := by exact_mod_cast ht
  have hp : (0 : ℚ) < 1 / (2 * (t : ℚ)) := by positivity
  have hbd := rack82_heavy_query_card_bound M O x n hp
  have hmul : ((heavyQuerySet M O x n (1 / (2 * (t : ℚ)))).card : ℚ) ≤ 2 * (t : ℚ) ^ 2 := by
    have h2t_pos : (0 : ℚ) < 2 * (t : ℚ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hbd (le_of_lt h2t_pos)
    have hcancel : (2 * (t : ℚ)) * (1 / (2 * (t : ℚ)) *
        ((heavyQuerySet M O x n (1 / (2 * (t : ℚ)))).card : ℚ)) =
        ((heavyQuerySet M O x n (1 / (2 * (t : ℚ)))).card : ℚ) := by
      field_simp [ne_of_gt h2t_pos]
    rw [hcancel] at h1
    nlinarith
  exact_mod_cast hmul

/-- **Single-Witness Perturbation Sensitivity (`rack82_single_witness_accProb_diff_le`):**
Flipping a single oracle bit at `w₀` changes `M.accProb O x` by at most `queryHitProb M O x w₀`
in absolute value. -/
theorem rack82_single_witness_accProb_diff_le (M : ProbOracleMach) (O : Oracle) (x w₀ : Word)
    (b : Bool) :
    |M.accProb (updateOracle O w₀ b) x - M.accProb O x| ≤ queryHitProb M O x w₀ := by
  set m := M.coinBound.eval x.length
  let O' := updateOracle O w₀ b
  let AccO : Finset (Fin (2 ^ m)) := Finset.univ.filter fun r => M.evalAt O x r = true
  let AccO' : Finset (Fin (2 ^ m)) := Finset.univ.filter fun r => M.evalAt O' x r = true
  let Hit : Finset (Fin (2 ^ m)) := Finset.univ.filter fun r => w₀ ∈ M.traceAt O x r
  have hnohit : ∀ r : Fin (2 ^ m), w₀ ∉ M.traceAt O x r → M.evalAt O x r = M.evalAt O' x r := by
    intro r hnot
    apply M.evalAt_congr_on_trace O O' x r
    intro q hq
    have hne : q ≠ w₀ := fun heq => hnot (heq ▸ hq)
    simp [O', updateOracle, hne]
  have hsub1 : AccO' ⊆ AccO ∪ Hit := by
    intro r hr
    by_cases hhit : w₀ ∈ M.traceAt O x r
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hhit⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩)
      rw [hnohit r hhit]
      exact (Finset.mem_filter.mp hr).2
  have hsub2 : AccO ⊆ AccO' ∪ Hit := by
    intro r hr
    by_cases hhit : w₀ ∈ M.traceAt O x r
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hhit⟩)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩)
      rw [← hnohit r hhit]
      exact (Finset.mem_filter.mp hr).2
  have hc1 : AccO'.card ≤ AccO.card + Hit.card :=
    le_trans (Finset.card_le_card hsub1) (Finset.card_union_le _ _)
  have hc2 : AccO.card ≤ AccO'.card + Hit.card :=
    le_trans (Finset.card_le_card hsub2) (Finset.card_union_le _ _)
  have h2m_pos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  have hq1 : (AccO'.card : ℚ) ≤ (AccO.card : ℚ) + (Hit.card : ℚ) := by exact_mod_cast hc1
  have hq2 : (AccO.card : ℚ) ≤ (AccO'.card : ℚ) + (Hit.card : ℚ) := by exact_mod_cast hc2
  unfold ProbOracleMach.accProb ProbOracleMach.accCount queryHitProb queryHitCount
  rw [← sub_div, abs_div, abs_of_pos h2m_pos, div_le_div_iff_of_pos_right h2m_pos]
  rw [abs_le]
  constructor <;> linarith

/-- **Key Rackoff Counting Lemma (`rack82_single_witness_low_rp_hit_prob`):**
For any `ProbOracleMach M`, input `x`, oracle `O`, and length `n` with `t = M.timeBound.eval |x|`:
1. If `1 ≤ t` and `w ∉ heavyQuerySet M O x n (1 / (2 * t))`, then flipping `finToWord n w` changes
   `M.accProb O x` by strictly less than `1 / (2 * t) ≤ 1 / 2`.
2. Whenever `2 * t ^ 2 < 2 ^ n`, there exists `w ∈ Fin (2 ^ n)` with
   `queryHitProb M O x (finToWord n w) < 1 / (2 * t)`. -/
theorem rack82_single_witness_low_rp_hit_prob (M : ProbOracleMach) (O : Oracle) (x : Word)
    (n : Nat) (ht : 1 ≤ M.timeBound.eval x.length) :
    (∀ w : Fin (2 ^ n), w ∉ heavyQuerySet M O x n (1 / (2 * (M.timeBound.eval x.length : ℚ))) →
      queryHitProb M O x (finToWord n w) < 1 / (2 * (M.timeBound.eval x.length : ℚ)) ∧
      ∀ b : Bool,
        |M.accProb (updateOracle O (finToWord n w) b) x - M.accProb O x| <
          1 / (2 * (M.timeBound.eval x.length : ℚ))) ∧
    (2 * (M.timeBound.eval x.length) ^ 2 < 2 ^ n →
      ∃ w : Fin (2 ^ n),
        queryHitProb M O x (finToWord n w) < 1 / (2 * (M.timeBound.eval x.length : ℚ)) ∧
        ∀ b : Bool,
          |M.accProb (updateOracle O (finToWord n w) b) x - M.accProb O x| <
            1 / (2 * (M.timeBound.eval x.length : ℚ))) := by
  set t := M.timeBound.eval x.length
  set p : ℚ := 1 / (2 * (t : ℚ))
  have hpart1 : ∀ w : Fin (2 ^ n), w ∉ heavyQuerySet M O x n p →
      queryHitProb M O x (finToWord n w) < p ∧
      ∀ b : Bool, |M.accProb (updateOracle O (finToWord n w) b) x - M.accProb O x| < p := by
    intro w hw
    simp only [heavyQuerySet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hw
    exact ⟨hw, fun b => lt_of_le_of_lt (rack82_single_witness_accProb_diff_le M O x (finToWord n w) b) hw⟩
  refine ⟨hpart1, fun hlt => ?_⟩
  have hcard_le := rack82_heavy_query_card_two_t_sq M O x n ht
  have hcard_lt : (heavyQuerySet M O x n p).card < (Finset.univ : Finset (Fin (2 ^ n))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    dsimp only [p, t] at hcard_le hlt ⊢
    omega
  have hne : ((Finset.univ : Finset (Fin (2 ^ n))) \ heavyQuerySet M O x n p).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨w, hw⟩ := hne
  exact ⟨w, hpart1 w (Finset.mem_sdiff.mp hw).2⟩

/-- Multi-constraint witness selection: given a deterministic trace `detTrace` and a finite forbidden
set `forb : Finset (Fin (2 ^ n))` with `detTrace.length + forb.card < 2 ^ n`, there exists an
`n`-bit witness `w : Fin (2 ^ n)` outside both `detTrace` and `forb`. -/
theorem rack82_exists_unqueried_nonheavy_witness (n : Nat) (detTrace : List Word)
    (forb : Finset (Fin (2 ^ n))) (hsum : detTrace.length + forb.card < 2 ^ n) :
    ∃ w : Fin (2 ^ n), finToWord n w ∉ detTrace ∧ w ∉ forb := by
  let Q : Finset (Fin (2 ^ n)) := Finset.univ.filter fun w => finToWord n w ∈ detTrace
  have hQ_le : Q.card ≤ detTrace.length := by
    have hinj : Q.card = (Q.image (finToWord n)).card :=
      (Finset.card_image_of_injective Q (fun _ _ h => finToWord_injective h)).symm
    have hsub : Q.image (finToWord n) ⊆ detTrace.toFinset := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hw).2
    calc Q.card = (Q.image (finToWord n)).card := hinj
      _ ≤ detTrace.toFinset.card := Finset.card_le_card hsub
      _ ≤ detTrace.length := List.toFinset_card_le _
  have hunion_lt : (Q ∪ forb).card < (Finset.univ : Finset (Fin (2 ^ n))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hle := Finset.card_union_le Q forb
    omega
  have hne : ((Finset.univ : Finset (Fin (2 ^ n))) \ (Q ∪ forb)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨w, hw⟩ := hne
  have hnot := (Finset.mem_sdiff.mp hw).2
  rw [Finset.mem_union, not_or] at hnot
  refine ⟨w, ?_, hnot.2⟩
  intro hmem
  exact hnot.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hmem⟩)

/-- `queryHitProb` depends only on oracle values at lengths `≤ M.timeBound.eval |x|`. -/
theorem queryHitProb_congr_of_agree_le (M : ProbOracleMach) (O₁ O₂ : Oracle) (x w : Word)
    (hagree : ∀ q : Word, q.length ≤ M.timeBound.eval x.length → O₁ q = O₂ q) :
    queryHitProb M O₁ x w = queryHitProb M O₂ x w := by
  unfold queryHitProb queryHitCount
  apply congrArg (fun c : Nat => (c : ℚ) / (2 ^ (M.coinBound.eval x.length) : ℚ))
  apply congrArg Finset.card
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have heq := evalProg_congr_on_trace O₁ O₂ M.prog (M.timeBound.eval x.length) x
    (finToWord (M.coinBound.eval x.length) r) 0 (M.timeBound.eval x.length)
    (fun q hq => hagree q (M.traceAt_word_length_le O₁ x r hq))
  have htr : M.traceAt O₁ x r = M.traceAt O₂ x r := congrArg (fun t => t.2.1) heq
  rw [htr]

/-! ## Section 2: Flagship Theorem 1 — Rackoff Oracle `A` (`P^A = RP^A ⊊ NP^A`) -/

/-- Canonical unary witness-existence test language `L_O := {1^n | ∃ w ∈ {0, 1}^n, O w = true}`. -/
def diagTestLang (O : Oracle) : Lang :=
  fun x => isUnary x && decide (∃ w : Fin (2 ^ x.length), O (finToWord x.length w) = true)

/-- Concrete `NP^O` machine deciding `diagTestLang O` for every oracle `O`. -/
def diagTestNPMach : NPOracleMach where
  prog := .andP .isUnaryX (.query .varAux)
  timeBound := PolyBound.linear 1 1
  witBound := PolyBound.id

/-- **`diagTestLang O ∈ NP^O` for every oracle `O` (`diagTestLang_in_NP`).** -/
theorem diagTestLang_in_NP (O : Oracle) : InNPRel O (diagTestLang O) := by
  refine ⟨diagTestNPMach, fun x => ?_⟩
  unfold diagTestLang NPOracleMach.accepts NPOracleMach.evalAt diagTestNPMach
  simp only [Bool.and_eq_true, decide_eq_true_eq, PolyBound.eval_linear]
  have hid : PolyBound.id.eval x.length = x.length := PolyBound.eval_id x.length
  have hlen_le : ∀ w : Fin (2 ^ (PolyBound.id.eval x.length)),
      (finToWord (PolyBound.id.eval x.length) w).length ≤ 1 * x.length + 1 := by
    intro w; rw [finToWord_length, hid]; omega
  constructor
  · rintro ⟨hu, ⟨w, hw⟩⟩
    let w' : Fin (2 ^ (PolyBound.id.eval x.length)) := w.cast (by rw [hid])
    have hw' : finToWord (PolyBound.id.eval x.length) w' = finToWord x.length w :=
      finToWord_cast hid.symm w
    have hlen_w : (finToWord x.length w).length ≤ 1 * x.length + 1 := by
      rw [finToWord_length]; omega
    refine ⟨w', ?_⟩
    simp only [evalProg, evalWordExpr, hu, Bool.true_and, hw', hlen_w, ↓reduceIte, hw]
  · rintro ⟨w', hw'⟩
    simp only [evalProg, evalWordExpr, Bool.and_eq_true, hlen_le w', ↓reduceIte] at hw'
    let w : Fin (2 ^ x.length) := w'.cast (by rw [hid])
    have hw_eq : finToWord x.length w = finToWord (PolyBound.id.eval x.length) w' :=
      finToWord_cast hid w'
    exact ⟨hw'.1, ⟨w, by rw [hw_eq]; exact hw'.2⟩⟩

/-- Constructive exponential-dominance helper: `k * k ≤ 2 ^ k` for all `k ≥ 4`. -/
theorem sq_le_two_pow {k : Nat} (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
      by_cases hm : m = 3
      · subst hm; decide
      · have hm4 : 4 ≤ m := by omega
        have hih := ih hm4
        have hlin : 2 * m + 1 ≤ m * m := by nlinarith
        calc (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
          _ ≤ m * m + m * m := Nat.add_le_add_left hlin _
          _ = 2 * (m * m) := by ring
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Constructive exponential-dominance witness `expDomOdd p minN`: an odd integer `2 ^ s + 1`
strictly above `minN` at which `2 * p.eval n + 2 < 2 ^ (n / 2)` (and hence `< 2 ^ n`). -/
def expDomOdd (p : PolyBound) (minN : Nat) : Nat :=
  2 ^ max (minN + 4) (2 * (p.coeff + p.deg + p.const + 10)) + 1

/-- `expDomOdd p minN` is strictly odd (`% 2 = 1`). -/
theorem expDomOdd_odd (p : PolyBound) (minN : Nat) : expDomOdd p minN % 2 = 1 := by
  unfold expDomOdd
  set s := max (minN + 4) (2 * (p.coeff + p.deg + p.const + 10))
  have hs : 1 ≤ s := by omega
  have heven : 2 ^ s % 2 = 0 := by
    cases h : s with
    | zero => omega
    | succ m => rw [Nat.pow_succ]; omega
  omega

/-- `minN < expDomOdd p minN`. -/
theorem minN_lt_expDomOdd (p : PolyBound) (minN : Nat) : minN < expDomOdd p minN := by
  unfold expDomOdd
  have h1 : minN + 4 ≤ max (minN + 4) (2 * (p.coeff + p.deg + p.const + 10)) := Nat.le_max_left _ _
  have h2 : max (minN + 4) (2 * (p.coeff + p.deg + p.const + 10)) <
      2 ^ max (minN + 4) (2 * (p.coeff + p.deg + p.const + 10)) := Nat.lt_two_pow_self
  omega

/-- At `n = expDomOdd p minN`, `2 * p.eval n + 2 < 2 ^ (n / 2)`. -/
theorem two_mul_eval_lt_two_pow_half_expDomOdd (p : PolyBound) (minN : Nat) :
    2 * p.eval (expDomOdd p minN) + 2 < 2 ^ (expDomOdd p minN / 2) := by
  set s := max (minN + 4) (2 * (p.coeff + p.deg + p.const + 10))
  have hs_ge : 2 * (p.coeff + p.deg + p.const + 10) ≤ s := Nat.le_max_right _ _
  have hs4 : 4 ≤ s := by omega
  have hhalf : (2 ^ s + 1) / 2 = 2 ^ (s - 1) := by
    cases h : s with
    | zero => omega
    | succ m =>
        simp only [Nat.succ_sub_one]
        rw [Nat.pow_succ, Nat.mul_comm]
        omega
  have hn_le : 2 ^ s + 1 ≤ 2 ^ (s + 1) := by
    have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    rw [Nat.pow_succ]; omega
  have hpow : (2 ^ s + 1) ^ p.deg ≤ 2 ^ ((s + 1) * p.deg) := by
    calc (2 ^ s + 1) ^ p.deg ≤ (2 ^ (s + 1)) ^ p.deg := Nat.pow_le_pow_left hn_le p.deg
      _ = 2 ^ ((s + 1) * p.deg) := by rw [← Nat.pow_mul]
  have hcoeff : p.coeff + p.const + 2 < 2 ^ (p.coeff + p.const + 2) := Nat.lt_two_pow_self
  have hbound : 2 * p.eval (2 ^ s + 1) + 2 ≤ 2 * (p.coeff + p.const + 2) * (2 ^ s + 1) ^ p.deg := by
    unfold PolyBound.eval
    have h1 : 1 ≤ (2 ^ s + 1) ^ p.deg := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h1 : 2 * (p.coeff + p.const + 2) * (2 ^ s + 1) ^ p.deg <
      2 ^ (1 + (p.coeff + p.const + 2) + (s + 1) * p.deg) := by
    have hpos : 0 < (2 ^ s + 1) ^ p.deg := Nat.pow_pos (by omega)
    calc 2 * (p.coeff + p.const + 2) * (2 ^ s + 1) ^ p.deg
        < 2 * 2 ^ (p.coeff + p.const + 2) * (2 ^ s + 1) ^ p.deg := by
          have := Nat.mul_lt_mul_of_pos_left hcoeff (by decide : 0 < 2)
          exact Nat.mul_lt_mul_of_pos_right this hpos
      _ ≤ 2 * 2 ^ (p.coeff + p.const + 2) * 2 ^ ((s + 1) * p.deg) :=
          Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (1 + (p.coeff + p.const + 2) + (s + 1) * p.deg) := by
          rw [Nat.pow_add 2 (1 + (p.coeff + p.const + 2)) ((s + 1) * p.deg),
            Nat.pow_add 2 1 (p.coeff + p.const + 2), Nat.pow_one]
  have hexp : 1 + (p.coeff + p.const + 2) + (s + 1) * p.deg ≤ 2 ^ (s - 1) := by
    have hsq : s * s ≤ 2 ^ s := sq_le_two_pow hs4
    have h2 : 2 ^ s = 2 * 2 ^ (s - 1) := by
      cases h : s with
      | zero => omega
      | succ m => simp only [Nat.succ_sub_one]; rw [Nat.pow_succ, Nat.mul_comm]
    have htwo_le : 2 * (1 + (p.coeff + p.const + 2) + (s + 1) * p.deg) ≤ s * s := by
      have hc : 2 * (p.coeff + p.const + 10) ≤ s := by omega
      have hd : 2 * p.deg + 20 ≤ s := by omega
      nlinarith
    omega
  have h2 : 2 ^ (1 + (p.coeff + p.const + 2) + (s + 1) * p.deg) ≤ 2 ^ (2 ^ (s - 1)) :=
    Nat.pow_le_pow_right (by decide) hexp
  change 2 * p.eval (2 ^ s + 1) + 2 < 2 ^ ((2 ^ s + 1) / 2)
  rw [hhalf]
  exact lt_of_le_of_lt hbound (lt_of_lt_of_le h1 h2)

/-- Corollary: `2 * p.eval (expDomOdd p minN) + 2 < 2 ^ (expDomOdd p minN)`. -/
theorem two_mul_eval_lt_two_pow_expDomOdd (p : PolyBound) (minN : Nat) :
    2 * p.eval (expDomOdd p minN) + 2 < 2 ^ (expDomOdd p minN) :=
  lt_of_lt_of_le (two_mul_eval_lt_two_pow_half_expDomOdd p minN)
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _))

/-- Super-exponential odd diagonalization schedule `diagLenA k` for Rackoff Oracle `A`:
each `diagLenA k` is odd, satisfies `2 ^ diagLenA k < diagLenA (k + 1)` and
`D_k.timeBound.eval (diagLenA k) < diagLenA (k + 1)`, and dominates `2 * D_k.timeBound + 2`. -/
def diagLenA : Nat → Nat
  | 0 => expDomOdd (enumDetOracleMach 0).timeBound 3
  | k + 1 =>
      let prev := diagLenA k
      let prevMax := max (2 ^ prev) ((enumDetOracleMach k).timeBound.eval prev)
      expDomOdd (enumDetOracleMach (k + 1)).timeBound prevMax

/-- Every `diagLenA k` is strictly odd (`% 2 = 1`). -/
theorem diagLenA_odd (k : Nat) : diagLenA k % 2 = 1 := by
  cases k <;> exact expDomOdd_odd _ _

/-- `2 ^ diagLenA k < diagLenA (k + 1)`. -/
theorem diagLenA_gt_two_pow (k : Nat) : 2 ^ diagLenA k < diagLenA (k + 1) := by
  dsimp only [diagLenA]
  have hlt := minN_lt_expDomOdd (enumDetOracleMach (k + 1)).timeBound
    (max (2 ^ diagLenA k) ((enumDetOracleMach k).timeBound.eval (diagLenA k)))
  have hle : 2 ^ diagLenA k ≤
      max (2 ^ diagLenA k) ((enumDetOracleMach k).timeBound.eval (diagLenA k)) :=
    Nat.le_max_left _ _
  omega

/-- `diagLenA` is strictly increasing. -/
theorem diagLenA_strictMono : StrictMono diagLenA := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact lt_trans Nat.lt_two_pow_self (diagLenA_gt_two_pow k)

/-- Every query made by `enumDetOracleMach k` on `1^{diagLenA k}` has length `< diagLenA (k + 1)`. -/
theorem diagLenA_gt_prev_time (k : Nat) :
    (enumDetOracleMach k).timeBound.eval (diagLenA k) < diagLenA (k + 1) := by
  dsimp only [diagLenA]
  have hlt := minN_lt_expDomOdd (enumDetOracleMach (k + 1)).timeBound
    (max (2 ^ diagLenA k) ((enumDetOracleMach k).timeBound.eval (diagLenA k)))
  have hle : (enumDetOracleMach k).timeBound.eval (diagLenA k) ≤
      max (2 ^ diagLenA k) ((enumDetOracleMach k).timeBound.eval (diagLenA k)) :=
    Nat.le_max_right _ _
  omega

/-- Base unfolding lemma for `diagLenA 0` preventing premature exponent evaluation. -/
private theorem diagLenA_zero : diagLenA 0 = expDomOdd (enumDetOracleMach 0).timeBound 3 := rfl

/-- At `n = diagLenA k`, `2 * D_k.timeBound.eval n + 2 < 2 ^ n`. -/
theorem diagLenA_dom (k : Nat) :
    2 * (enumDetOracleMach k).timeBound.eval (diagLenA k) + 2 < 2 ^ diagLenA k := by
  cases k with
  | zero =>
      rw [diagLenA_zero]
      exact two_mul_eval_lt_two_pow_expDomOdd (enumDetOracleMach 0).timeBound 3
  | succ k =>
      dsimp only [diagLenA]
      exact two_mul_eval_lt_two_pow_expDomOdd _ _

/-- `k < diagLenA k` for all `k`. -/
theorem lt_diagLenA (k : Nat) : k < diagLenA k := by
  induction k with
  | zero =>
      rw [diagLenA_zero]
      have h := minN_lt_expDomOdd (enumDetOracleMach 0).timeBound 3
      omega
  | succ k ih =>
      have h : diagLenA k < diagLenA (k + 1) := diagLenA_strictMono (Nat.lt_succ_self k)
      omega

/-- Find the unique stage index `k` if `ℓ = diagLenA k`. -/
def findDiagStageA (ℓ : Nat) : Option Nat :=
  (List.range (ℓ + 1)).find? fun k => decide (diagLenA k = ℓ)

/-- `findDiagStageA (diagLenA k) = some k`. -/
theorem findDiagStageA_diagLenA (k : Nat) : findDiagStageA (diagLenA k) = some k := by
  unfold findDiagStageA
  cases h : (List.range (diagLenA k + 1)).find? (fun j => decide (diagLenA j = diagLenA k)) with
  | none =>
      have hmem : k ∈ List.range (diagLenA k + 1) :=
        List.mem_range.mpr (Nat.lt_succ_of_lt (lt_diagLenA k))
      have hfalse := List.find?_eq_none.mp h k hmem
      simp at hfalse
  | some j =>
      have hj := List.find?_some h
      simp only [decide_eq_true_eq] at hj
      exact congrArg some (diagLenA_strictMono.injective hj)

/-- If `findDiagStageA ℓ = some k`, then `diagLenA k = ℓ`. -/
theorem diagLenA_of_findDiagStageA {ℓ k : Nat} (h : findDiagStageA ℓ = some k) :
    diagLenA k = ℓ := by
  unfold findDiagStageA at h
  simpa using List.find?_some h

/-- First `n`-bit word not appearing in a trace list `tr`. -/
def firstUnqueriedWord (n : Nat) (tr : List Word) : Option (Fin (2 ^ n)) :=
  (List.finRange (2 ^ n)).find? fun w => decide (finToWord n w ∉ tr)

/-- Whenever `tr.length < 2 ^ n`, `firstUnqueriedWord n tr` returns `some w` with
`finToWord n w ∉ tr`. -/
theorem firstUnqueriedWord_some {n : Nat} {tr : List Word} (hlt : tr.length < 2 ^ n) :
    ∃ w : Fin (2 ^ n), firstUnqueriedWord n tr = some w ∧ finToWord n w ∉ tr := by
  have hex := rack82_exists_unqueried_nonheavy_witness n tr ∅ (by simpa using hlt)
  obtain ⟨w0, hw0, _⟩ := hex
  unfold firstUnqueriedWord
  cases hf : (List.finRange (2 ^ n)).find? (fun w => decide (finToWord n w ∉ tr)) with
  | none =>
      have hfalse := List.find?_eq_none.mp hf w0 (List.mem_finRange w0)
      simp [hw0] at hfalse
  | some w =>
      have hw := List.find?_some hf
      simp only [decide_eq_true_eq] at hw
      exact ⟨w, rfl, hw⟩

/-- Small diagonalization stages below budget `T` satisfying `2 ^ diagLenA k ≤ 16 * T * T`. -/
def smallStagesA (T : Nat) : List Nat :=
  (List.range (T + 1)).filter fun k => decide (diagLenA k ≤ T ∧ 2 ^ diagLenA k ≤ 16 * T * T)

/-- Flat list of all words at all small diagonalization stages below `T`. -/
def smallWordsA (T : Nat) : List Word :=
  (smallStagesA T).flatMap fun k => (List.finRange (2 ^ diagLenA k)).map (finToWord (diagLenA k))

/-- Helper: `isUnary (unaryWord n) = true`. -/
private theorem isUnary_unaryWord (n : Nat) : isUnary (unaryWord n) = true :=
  (isUnary_iff_eq_unaryWord (unaryWord n)).mpr (by simp)

/-- Helper: for any `Nodup` list `l`, `(l.map f).sum = ∑ k ∈ l.toFinset, f k`. -/
private theorem sum_map_eq_sum_toFinset (f : Nat → Nat) :
    ∀ (l : List Nat), l.Nodup → (l.map f).sum = ∑ k ∈ l.toFinset, f k
  | [], _ => by simp
  | a :: t, hnd => by
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd'⟩
      have hnot_fs : a ∉ t.toFinset := by simpa using hnot
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hnot_fs]
      rw [sum_map_eq_sum_toFinset f t hnd']

/-- Sum of powers of 2 over `Finset.range (M + 1)` is strictly less than `2 * 2 ^ M`. -/
private theorem sum_two_pow_range_lt (M : Nat) :
    ∑ m ∈ Finset.range (M + 1), 2 ^ m < 2 * 2 ^ M := by
  induction M with
  | zero => decide
  | succ m ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ]
      omega

/-- Total number of words across all small stages is strictly less than `32 * T * T` for `1 ≤ T`. -/
theorem smallWordsA_length_lt {T : Nat} (hT : 1 ≤ T) :
    (smallWordsA T).length < 32 * T * T := by
  unfold smallWordsA
  rw [List.length_flatMap]
  have hmap : ((smallStagesA T).map fun k =>
      ((List.finRange (2 ^ diagLenA k)).map (finToWord (diagLenA k))).length).sum =
      ((smallStagesA T).map fun k => 2 ^ diagLenA k).sum := by
    congr 1; apply List.map_congr_left; intro k _; simp
  rw [hmap]
  have hnd : (smallStagesA T).Nodup := (List.nodup_range).filter _
  let S : Finset Nat := (smallStagesA T).toFinset
  have hsum_eq : ((smallStagesA T).map fun k => 2 ^ diagLenA k).sum =
      ∑ k ∈ S, 2 ^ diagLenA k :=
    sum_map_eq_sum_toFinset (fun k => 2 ^ diagLenA k) (smallStagesA T) hnd
  rw [hsum_eq]
  by_cases hemp : S = ∅
  · rw [hemp, Finset.sum_empty]; nlinarith
  · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    set M : Nat := S.sup diagLenA
    have hM_le : 2 ^ M ≤ 16 * T * T := by
      obtain ⟨k0, hk0, hmax⟩ := Finset.exists_mem_eq_sup S hne diagLenA
      have hMeq : M = diagLenA k0 := hmax
      rw [hMeq]
      have hmem : k0 ∈ smallStagesA T := List.mem_toFinset.mp hk0
      simp only [smallStagesA, List.mem_filter, decide_eq_true_eq] at hmem
      exact hmem.2.2
    have hsub : S.image diagLenA ⊆ Finset.range (M + 1) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := diagLenA) hk))
    have hinj : ∑ k ∈ S, 2 ^ diagLenA k = ∑ m ∈ S.image diagLenA, 2 ^ m :=
      (Finset.sum_image (fun a _ b _ h => diagLenA_strictMono.injective h)).symm
    have hle : ∑ m ∈ S.image diagLenA, 2 ^ m ≤ ∑ m ∈ Finset.range (M + 1), 2 ^ m :=
      Finset.sum_le_sum_of_subset hsub
    have hlt := sum_two_pow_range_lt M
    have h1 : ∑ k ∈ S, 2 ^ diagLenA k < 2 * 2 ^ M := lt_of_le_of_lt (hinj ▸ hle) hlt
    have h2 : 2 * 2 ^ M ≤ 2 * (16 * T * T) := Nat.mul_le_mul_left 2 hM_le
    linarith

/-- Membership characterization for `smallWordsA T`. -/
theorem mem_smallWordsA_iff {T : Nat} {w : Word} :
    w ∈ smallWordsA T ↔
      ∃ k : Nat, diagLenA k = w.length ∧ diagLenA k ≤ T ∧ 2 ^ diagLenA k ≤ 16 * T * T := by
  unfold smallWordsA smallStagesA
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · rintro ⟨k, ⟨_, hle, hpow⟩, ⟨u, rfl⟩⟩
    exact ⟨k, by simp, hle, hpow⟩
  · rintro ⟨k, hlen, hle, hpow⟩
    refine ⟨k, ⟨by have := lt_diagLenA k; omega, hle, hpow⟩, ⟨wordToFin w hlen.symm, ?_⟩⟩
    exact finToWord_wordToFin w hlen.symm

/-- Every word in `smallWordsA T` has length `≤ T`. -/
theorem smallWordsA_word_length_le {T : Nat} {w : Word} (hw : w ∈ smallWordsA T) :
    w.length ≤ T := by
  obtain ⟨k, hlen, hle, _⟩ := mem_smallWordsA_iff.mp hw
  omega

/-- Unique large diagonalization stage `k` with `diagLenA k ≤ T` and `16 * T * T < 2 ^ diagLenA k`. -/
def largeStageA (T : Nat) : Option Nat :=
  (List.range (T + 1)).find? fun k => decide (diagLenA k ≤ T ∧ 16 * T * T < 2 ^ diagLenA k)

/-- Uniqueness of the large stage below `T`: super-exponential spacing allows at most one. -/
theorem largeStageA_unique {T k₁ k₂ : Nat}
    (h1a : diagLenA k₁ ≤ T) (h1b : 16 * T * T < 2 ^ diagLenA k₁)
    (h2a : diagLenA k₂ ≤ T) (h2b : 16 * T * T < 2 ^ diagLenA k₂) : k₁ = k₂ := by
  have hT : 1 ≤ T := by have := lt_diagLenA k₁; omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsucc : diagLenA (k₁ + 1) ≤ diagLenA k₂ :=
      diagLenA_strictMono.monotone (Nat.succ_le_of_lt hlt)
    have hpow := diagLenA_gt_two_pow k₁
    nlinarith
  · have hsucc : diagLenA (k₂ + 1) ≤ diagLenA k₁ :=
      diagLenA_strictMono.monotone (Nat.succ_le_of_lt hgt)
    have hpow := diagLenA_gt_two_pow k₂
    nlinarith

/-- Characterization of `largeStageA T = some k`. -/
theorem largeStageA_eq_some_iff {T k : Nat} :
    largeStageA T = some k ↔ diagLenA k ≤ T ∧ 16 * T * T < 2 ^ diagLenA k := by
  unfold largeStageA
  constructor
  · intro h
    simpa using List.find?_some h
  · rintro ⟨hle, hgt⟩
    cases hf : (List.range (T + 1)).find?
        (fun j => decide (diagLenA j ≤ T ∧ 16 * T * T < 2 ^ diagLenA j)) with
    | none =>
        have hmem : k ∈ List.range (T + 1) :=
          List.mem_range.mpr (by have := lt_diagLenA k; omega)
        have hfalse := List.find?_eq_none.mp hf k hmem
        simp [hle, hgt] at hfalse
    | some j =>
        have hj := List.find?_some hf
        simp only [decide_eq_true_eq] at hj
        exact congrArg some (largeStageA_unique hj.1 hj.2 hle hgt)

/-- Combine an even-length oracle `Q` with a finite list `S` of odd-length witnesses. -/
def overlayWords (Q : Oracle) (S : List Word) : Oracle :=
  fun w => if w.length % 2 = 0 then Q w else decide (w ∈ S)

/-- Select words from `ws` whose paired Boolean answer in `tr` is `true`. -/
def zipFilter : List Word → List Bool → List Word
  | [], _ => []
  | _, [] => []
  | w :: ws, b :: bs => if b then w :: zipFilter ws bs else zipFilter ws bs

/-- Exact membership characterization of `zipFilter ws tr` when `tr` records `O` on `ws`. -/
theorem mem_zipFilter_iff (O : Oracle) :
    ∀ (ws : List Word) (tr : List Bool),
      ws.length ≤ tr.length →
      (∀ s, s < ws.length → tr.getD s false = O (ws.getD s [])) →
      ∀ w : Word, w ∈ zipFilter ws tr ↔ w ∈ ws ∧ O w = true
  | [], _, _, _, w => by simp [zipFilter]
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | w0 :: ws, b :: bs, hlen, htr, w => by
      have hlen' : ws.length ≤ bs.length := by simp at hlen; omega
      have hb : b = O w0 := by simpa using htr 0 (by simp)
      have htr' : ∀ s, s < ws.length → bs.getD s false = O (ws.getD s []) := by
        intro s hs
        simpa using htr (s + 1) (by simp; omega)
      have ih := mem_zipFilter_iff O ws bs hlen' htr' w
      simp only [zipFilter, hb, List.mem_cons]
      cases hO : O w0 with
      | true =>
          simp only [↓reduceIte, List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨hmem, hOw⟩)
            · exact ⟨Or.inl rfl, hO⟩
            · exact ⟨Or.inr hmem, hOw⟩
          · rintro ⟨rfl | hmem, hOw⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hmem, hOw⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ih]
          constructor
          · rintro ⟨hmem, hOw⟩; exact ⟨Or.inr hmem, hOw⟩
          · rintro ⟨rfl | hmem, hOw⟩
            · rw [hO] at hOw; cases hOw
            · exact ⟨hmem, hOw⟩

/-- Computable deterministic list of all length-`n` words queried with probability `≥ 1 / (4 * T)`. -/
def heavyWordsList (M : ProbOracleMach) (O : Oracle) (x : Word) (n T : Nat) : List Word :=
  ((List.finRange (2 ^ n)).filter fun w =>
    decide ((1 : ℚ) / (4 * (T : ℚ)) ≤ queryHitProb M O x (finToWord n w))).map (finToWord n)

/-- Length of `heavyWordsList M O x n T` is at most `4 * T * T` when `1 ≤ T` and
`M.timeBound.eval |x| < T`. -/
theorem heavyWordsList_length_le (M : ProbOracleMach) (O : Oracle) (x : Word) (n T : Nat)
    (hT : 1 ≤ T) (hM : M.timeBound.eval x.length < T) :
    (heavyWordsList M O x n T).length ≤ 4 * T * T := by
  unfold heavyWordsList
  rw [List.length_map]
  have hnd : ((List.finRange (2 ^ n)).filter fun w =>
      decide ((1 : ℚ) / (4 * (T : ℚ)) ≤ queryHitProb M O x (finToWord n w))).Nodup :=
    (List.nodup_finRange _).filter _
  have hcard_eq : ((List.finRange (2 ^ n)).filter fun w =>
      decide ((1 : ℚ) / (4 * (T : ℚ)) ≤ queryHitProb M O x (finToWord n w))).length =
      (heavyQuerySet M O x n ((1 : ℚ) / (4 * (T : ℚ)))).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext w
    simp [heavyQuerySet]
  rw [hcard_eq]
  have hT_pos : (0 : ℚ) < (T : ℚ) := by exact_mod_cast hT
  have hp : (0 : ℚ) < (1 : ℚ) / (4 * (T : ℚ)) := by positivity
  have hbd := rack82_heavy_query_card_bound M O x n hp
  have h4T_pos : (0 : ℚ) < 4 * (T : ℚ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbd (le_of_lt h4T_pos)
  have hcancel : (4 * (T : ℚ)) * ((1 : ℚ) / (4 * (T : ℚ)) *
      ((heavyQuerySet M O x n ((1 : ℚ) / (4 * (T : ℚ)))).card : ℚ)) =
      ((heavyQuerySet M O x n ((1 : ℚ) / (4 * (T : ℚ)))).card : ℚ) := by
    field_simp [ne_of_gt h4T_pos]
  rw [hcancel] at hmul
  have hMq : (M.timeBound.eval x.length : ℚ) ≤ (T : ℚ) := by exact_mod_cast le_of_lt hM
  have hq : ((heavyQuerySet M O x n ((1 : ℚ) / (4 * (T : ℚ)))).card : ℚ) ≤ 4 * (T : ℚ) * (T : ℚ) := by
    nlinarith
  exact_mod_cast hq

/-- Membership characterization for `heavyWordsList`. -/
theorem mem_heavyWordsList_iff (M : ProbOracleMach) (O : Oracle) (x : Word) (n T : Nat) (w : Word) :
    w ∈ heavyWordsList M O x n T ↔
      ∃ u : Fin (2 ^ n), finToWord n u = w ∧
        (1 : ℚ) / (4 * (T : ℚ)) ≤ queryHitProb M O x w := by
  unfold heavyWordsList
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u, rfl, hu⟩
  · rintro ⟨u, rfl, hu⟩; exact ⟨u, hu, rfl⟩

/-- Every word in `heavyWordsList M O x n T` has length `n`. -/
theorem heavyWordsList_word_length {M : ProbOracleMach} {O : Oracle} {x w : Word} {n T : Nat}
    (hw : w ∈ heavyWordsList M O x n T) : w.length = n := by
  obtain ⟨u, rfl, _⟩ := (mem_heavyWordsList_iff M O x n T w).mp hw
  exact finToWord_length n u

/-- `heavyWordsList` depends only on `O` at lengths `≤ M.timeBound.eval |x|`. -/
theorem heavyWordsList_congr_of_agree_le (M : ProbOracleMach) (O₁ O₂ : Oracle) (x : Word)
    (n T : Nat) (hagree : ∀ q : Word, q.length ≤ M.timeBound.eval x.length → O₁ q = O₂ q) :
    heavyWordsList M O₁ x n T = heavyWordsList M O₂ x n T := by
  unfold heavyWordsList
  congr 1
  apply List.filter_congr
  intro w _
  rw [queryHitProb_congr_of_agree_le M O₁ O₂ x (finToWord n w) hagree]

/-- Time budget `T := (enumProbOracleMach i).timeBound.eval |x| + 1` used by the `Q` protocol. -/
def simBudgetA (i : Nat) (x : Word) : Nat :=
  (enumProbOracleMach i).timeBound.eval x.length + 1

/-- Phase 1 candidate list (all words at all small stages below `simBudgetA i x`). -/
def phase1WordsA (i : Nat) (x : Word) : List Word :=
  smallWordsA (simBudgetA i x)

/-- Witnesses recovered during Phase 1 from transcript `tr`. -/
def smallFoundA (i : Nat) (x : Word) (tr : Word) : List Word :=
  zipFilter (phase1WordsA i x) (tr.take (32 * simBudgetA i x * simBudgetA i x))

/-- Phase 2 candidate list (heavy words at the unique large stage, if any). -/
def phase2WordsA (Q : Oracle) (i : Nat) (x : Word) (tr : Word) : List Word :=
  let T := simBudgetA i x
  match largeStageA T with
  | none => []
  | some k =>
      heavyWordsList (enumProbOracleMach i) (overlayWords Q (smallFoundA i x tr)) x (diagLenA k) T

/-- Candidate query word at outer step `s` of the `P^{oracleA}` simulator protocol. -/
def nextCandWordA (Q : Oracle) (i : Nat) (x : Word) (tr : Word) (s : Nat) : Word :=
  let T := simBudgetA i x
  if s < 32 * T * T then
    (phase1WordsA i x).getD s []
  else
    (phase2WordsA Q i x tr).getD (s - 32 * T * T) []

/-- Combined set of odd-length witnesses found across Phases 1 and 2 from transcript `tr`. -/
def finalFoundA (Q : Oracle) (i : Nat) (x : Word) (tr : Word) : List Word :=
  let T := simBudgetA i x
  smallFoundA i x tr ++ zipFilter (phase2WordsA Q i x tr) (tr.drop (32 * T * T))

/-- Every word in `phase2WordsA Q i x tr` comes from the unique large stage `k` (if any) and has
length `diagLenA k ≤ simBudgetA i x`. -/
theorem phase2WordsA_mem_spec {Q : Oracle} {i : Nat} {x tr w : Word}
    (hw : w ∈ phase2WordsA Q i x tr) :
    ∃ k : Nat, largeStageA (simBudgetA i x) = some k ∧ w.length = diagLenA k ∧
      diagLenA k ≤ simBudgetA i x := by
  unfold phase2WordsA at hw
  dsimp only at hw
  cases hst : largeStageA (simBudgetA i x) with
  | none => rw [hst] at hw; cases hw
  | some k =>
      rw [hst] at hw
      dsimp only at hw
      exact ⟨k, rfl, heavyWordsList_word_length hw, (largeStageA_eq_some_iff.mp hst).1⟩

/-- Every candidate word proposed by `nextCandWordA` has length `≤ simBudgetA i x`. -/
theorem nextCandWordA_length_le (Q : Oracle) (i : Nat) (x tr : Word) (s : Nat) :
    (nextCandWordA Q i x tr s).length ≤ simBudgetA i x := by
  unfold nextCandWordA
  dsimp only
  split_ifs with hs
  · by_cases hlt : s < (phase1WordsA i x).length
    · rw [List.getD_eq_getElem _ _ hlt]
      exact smallWordsA_word_length_le (List.getElem_mem hlt)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; simp
  · by_cases hlt : s - 32 * simBudgetA i x * simBudgetA i x < (phase2WordsA Q i x tr).length
    · rw [List.getD_eq_getElem _ _ hlt]
      obtain ⟨_, _, hlen, hle⟩ := phase2WordsA_mem_spec (List.getElem_mem hlt)
      rw [hlen]; exact hle
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; simp

/-- Congruence of `phase2WordsA` when two even-length oracles agree on lengths
`≤ (enumProbOracleMach i).timeBound.eval |x|`. -/
theorem phase2WordsA_congr (Q₁ Q₂ : Oracle) (i : Nat) (x tr : Word)
    (hagree : ∀ q : Word, q.length ≤ (enumProbOracleMach i).timeBound.eval x.length → Q₁ q = Q₂ q) :
    phase2WordsA Q₁ i x tr = phase2WordsA Q₂ i x tr := by
  unfold phase2WordsA
  dsimp only
  cases hlg : largeStageA (simBudgetA i x) with
  | none => rfl
  | some k =>
      apply heavyWordsList_congr_of_agree_le
      intro q hq
      unfold overlayWords
      split_ifs
      · exact hagree q hq
      · rfl

/-- Canonical bit-query base word for `oracleQ` (tag `true`). -/
def qBitBase (i : Nat) (x tr qBuf : Word) : Word :=
  pairWord (true :: unaryWord i) (pairWord x (pairWord tr (pairWord qBuf [])))

/-- Canonical padded even-length bit-query word for `oracleQ`. -/
def qBitQuery (i : Nat) (x tr qBuf : Word) : Word :=
  let b := qBitBase i x tr qBuf
  let t := nextPow2 (b.length + (enumProbOracleMach i).timeBound.eval x.length + 1)
  b ++ List.replicate (t - b.length) false

/-- Canonical final decision query base word for `oracleQ` (tag `false`). -/
def qDecBase (i : Nat) (x tr : Word) : Word :=
  pairWord (false :: unaryWord i) (pairWord x (pairWord tr []))

/-- Canonical padded even-length final decision query word for `oracleQ`. -/
def qDecQuery (i : Nat) (x tr : Word) : Word :=
  let b := qDecBase i x tr
  let t := nextPow2 (b.length + (enumProbOracleMach i).timeBound.eval x.length + 1)
  b ++ List.replicate (t - b.length) false

/-- `qBitQuery` has strictly even length strictly exceeding `(enumProbOracleMach i).timeBound.eval |x|`. -/
theorem qBitQuery_props (i : Nat) (x tr qBuf : Word) :
    (qBitQuery i x tr qBuf).length % 2 = 0 ∧
    (enumProbOracleMach i).timeBound.eval x.length < (qBitQuery i x tr qBuf).length := by
  unfold qBitQuery
  have hlt := lt_nextPow2 ((qBitBase i x tr qBuf).length +
    (enumProbOracleMach i).timeBound.eval x.length + 1)
  have hlen : (qBitBase i x tr qBuf ++ List.replicate
      (nextPow2 ((qBitBase i x tr qBuf).length +
        (enumProbOracleMach i).timeBound.eval x.length + 1) -
        (qBitBase i x tr qBuf).length) false).length =
      nextPow2 ((qBitBase i x tr qBuf).length +
        (enumProbOracleMach i).timeBound.eval x.length + 1) := by
    simp only [List.length_append, List.length_replicate]; omega
  rw [hlen]
  exact ⟨nextPow2_even _, by omega⟩

/-- `qDecQuery` has strictly even length strictly exceeding `(enumProbOracleMach i).timeBound.eval |x|`. -/
theorem qDecQuery_props (i : Nat) (x tr : Word) :
    (qDecQuery i x tr).length % 2 = 0 ∧
    (enumProbOracleMach i).timeBound.eval x.length < (qDecQuery i x tr).length := by
  unfold qDecQuery
  have hlt := lt_nextPow2 ((qDecBase i x tr).length +
    (enumProbOracleMach i).timeBound.eval x.length + 1)
  have hlen : (qDecBase i x tr ++ List.replicate
      (nextPow2 ((qDecBase i x tr).length +
        (enumProbOracleMach i).timeBound.eval x.length + 1) -
        (qDecBase i x tr).length) false).length =
      nextPow2 ((qDecBase i x tr).length +
        (enumProbOracleMach i).timeBound.eval x.length + 1) := by
    simp only [List.length_append, List.length_replicate]; omega
  rw [hlen]
  exact ⟨nextPow2_even _, by omega⟩

/-- Exact decoding of `qBitQuery`. -/
theorem decode_qBitQuery (i : Nat) (x tr qBuf : Word) :
    fstWord (qBitQuery i x tr qBuf) = true :: unaryWord i ∧
    fstWord (sndWord (qBitQuery i x tr qBuf)) = x ∧
    fstWord (sndWord (sndWord (qBitQuery i x tr qBuf))) = tr ∧
    fstWord (sndWord (sndWord (sndWord (qBitQuery i x tr qBuf)))) = qBuf := by
  unfold qBitQuery qBitBase pairWord fstWord sndWord
  simp only [List.append_assoc, decodeSelfDelim_append, List.nil_append, and_self]

/-- Exact decoding of `qDecQuery`. -/
theorem decode_qDecQuery (i : Nat) (x tr : Word) :
    fstWord (qDecQuery i x tr) = false :: unaryWord i ∧
    fstWord (sndWord (qDecQuery i x tr)) = x ∧
    fstWord (sndWord (sndWord (qDecQuery i x tr))) = tr := by
  unfold qDecQuery qDecBase pairWord fstWord sndWord
  simp only [List.append_assoc, decodeSelfDelim_append, List.nil_append, and_self]

/-- Single-length evaluator for the even-length coding oracle `oracleQ`, reading only `Q_below`. -/
def oracleQEval (Q_below : Oracle) (q : Word) : Bool :=
  if q.length % 2 ≠ 0 then false
  else
    match fstWord q with
    | true :: u =>
        let i := u.length
        let r1 := sndWord q
        let x := fstWord r1
        let r2 := sndWord r1
        let tr := fstWord r2
        let qBuf := fstWord (sndWord r2)
        if qBitQuery i x tr qBuf = q then
          (selfDelim (nextCandWordA Q_below i x tr tr.length)).getD qBuf.length false
        else false
    | false :: u =>
        let i := u.length
        let r1 := sndWord q
        let x := fstWord r1
        let r2 := sndWord r1
        let tr := fstWord r2
        if qDecQuery i x tr = q then
          decide ((1 / 4 : ℚ) ≤
            (enumProbOracleMach i).accProb
              (overlayWords Q_below (finalFoundA Q_below i x tr)) x)
        else false
    | [] => false

/-- Length-stratified construction of the even-length coding oracle `oracleQBelow ℓ` (ordinary
structural recursion on length `ℓ`, returning `false` on all words of length `≥ ℓ`). -/
def oracleQBelow : Nat → Oracle
  | 0, _ => false
  | ℓ + 1, q =>
      if q.length < ℓ then oracleQBelow ℓ q
      else if q.length = ℓ then oracleQEval (oracleQBelow ℓ) q
      else false

/-- Full even-length coding oracle `oracleQ` (100% independent of all odd-length witnesses). -/
def oracleQ (q : Word) : Bool :=
  oracleQBelow (q.length + 1) q

/-- Prefix stability: `oracleQBelow ℓ` agrees with `oracleQ` on all words of length `< ℓ`. -/
theorem oracleQBelow_agrees : ∀ (ℓ : Nat) (q : Word), q.length < ℓ → oracleQBelow ℓ q = oracleQ q
  | 0, _, h => by omega
  | ℓ + 1, q, h => by
      by_cases hlt : q.length < ℓ
      · simp only [oracleQBelow, hlt, ↓reduceIte]
        exact oracleQBelow_agrees ℓ q hlt
      · have heq : q.length = ℓ := by omega
        subst heq
        rfl

/-- `oracleQ` returns `false` on every odd-length word. -/
theorem oracleQ_odd {q : Word} (hodd : q.length % 2 = 1) : oracleQ q = false := by
  have hne : q.length % 2 ≠ 0 := by omega
  simp [oracleQ, oracleQBelow, oracleQEval, hne]

/-- Exact evaluation of `oracleQ` on `qBitQuery i x tr qBuf`. -/
theorem oracleQ_qBitQuery (i : Nat) (x tr qBuf : Word) :
    oracleQ (qBitQuery i x tr qBuf) =
      (selfDelim (nextCandWordA oracleQ i x tr tr.length)).getD qBuf.length false := by
  obtain ⟨heven, hgt⟩ := qBitQuery_props i x tr qBuf
  obtain ⟨h1, h2, h3, h4⟩ := decode_qBitQuery i x tr qBuf
  have hagree : ∀ q : Word, q.length ≤ (enumProbOracleMach i).timeBound.eval x.length →
      oracleQBelow (qBitQuery i x tr qBuf).length q = oracleQ q := fun q hq =>
    oracleQBelow_agrees _ q (lt_of_le_of_lt hq hgt)
  have hph2 := phase2WordsA_congr (oracleQBelow (qBitQuery i x tr qBuf).length) oracleQ i x tr hagree
  have heval : oracleQ (qBitQuery i x tr qBuf) =
      oracleQEval (oracleQBelow (qBitQuery i x tr qBuf).length) (qBitQuery i x tr qBuf) := by
    simp only [oracleQ, oracleQBelow, lt_irrefl, ↓reduceIte]
  rw [heval]
  unfold oracleQEval
  simp only [heven, ne_eq, not_true_eq_false, ↓reduceIte, h1, h2, h3, h4, unaryWord_length]
  unfold nextCandWordA
  simp only [hph2]

/-- Exact evaluation of `oracleQ` on `qDecQuery i x tr`. -/
theorem oracleQ_qDecQuery (i : Nat) (x tr : Word) :
    oracleQ (qDecQuery i x tr) =
      decide ((1 / 4 : ℚ) ≤
        (enumProbOracleMach i).accProb (overlayWords oracleQ (finalFoundA oracleQ i x tr)) x) := by
  obtain ⟨heven, hgt⟩ := qDecQuery_props i x tr
  obtain ⟨h1, h2, h3⟩ := decode_qDecQuery i x tr
  have hagree : ∀ q : Word, q.length ≤ (enumProbOracleMach i).timeBound.eval x.length →
      oracleQBelow (qDecQuery i x tr).length q = oracleQ q := fun q hq =>
    oracleQBelow_agrees _ q (lt_of_le_of_lt hq hgt)
  have hph2 := phase2WordsA_congr (oracleQBelow (qDecQuery i x tr).length) oracleQ i x tr hagree
  have heval : oracleQ (qDecQuery i x tr) =
      oracleQEval (oracleQBelow (qDecQuery i x tr).length) (qDecQuery i x tr) := by
    simp only [oracleQ, oracleQBelow, lt_irrefl, ↓reduceIte]
  rw [heval]
  unfold oracleQEval
  simp only [heven, ne_eq, not_true_eq_false, ↓reduceIte, h1, h2, h3, unaryWord_length]
  have hfin : finalFoundA (oracleQBelow (qDecQuery i x tr).length) i x tr =
      finalFoundA oracleQ i x tr := by
    unfold finalFoundA; dsimp only; rw [hph2]
  rw [hfin]
  apply congrArg (fun p : ℚ => decide ((1 / 4 : ℚ) ≤ p))
  apply ProbOracleMach.accProb_congr_of_agree_le
  intro q hq
  unfold overlayWords
  split_ifs
  · exact hagree q hq
  · rfl

/-- Odd-length sparse diagonalization stages: `oracleDStageA k` is the list of all witnesses
planted at stages `< k` (at most one witness per stage `j < k`). -/
def oracleDStageA : Nat → List Word
  | 0 => []
  | k + 1 =>
      let prev := oracleDStageA k
      let O_k := overlayWords oracleQ prev
      let D_k := enumDetOracleMach k
      let n_k := diagLenA k
      if D_k.eval O_k (unaryWord n_k) = false then
        match firstUnqueriedWord n_k (D_k.trace O_k (unaryWord n_k)) with
        | some w => finToWord n_k w :: prev
        | none => prev
      else prev

/-- Optional single secret witness planted at odd diagonalization stage `k`. -/
def plantedWitnessA (k : Nat) : Option Word :=
  let prev := oracleDStageA k
  let O_k := overlayWords oracleQ prev
  let D_k := enumDetOracleMach k
  let n_k := diagLenA k
  if D_k.eval O_k (unaryWord n_k) = false then
    (firstUnqueriedWord n_k (D_k.trace O_k (unaryWord n_k))).map (finToWord n_k)
  else none

/-- Every word in `oracleDStageA k` has length `diagLenA j` for some `j < k` and equals
`plantedWitnessA j`. -/
theorem mem_oracleDStageA_iff :
    ∀ (k : Nat) (w : Word), w ∈ oracleDStageA k ↔ ∃ j < k, plantedWitnessA j = some w
  | 0, _ => by simp [oracleDStageA]
  | k + 1, w => by
      have ih := mem_oracleDStageA_iff k w
      dsimp only [oracleDStageA]
      split_ifs with hev
      · cases hf : firstUnqueriedWord (diagLenA k)
            ((enumDetOracleMach k).trace (overlayWords oracleQ (oracleDStageA k))
              (unaryWord (diagLenA k))) with
        | none =>
            simp only [ih]
            constructor
            · rintro ⟨j, hj, hpw⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hpw⟩
            · rintro ⟨j, hj, hpw⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact ⟨j, hlt, hpw⟩
              · simp [plantedWitnessA, hev, hf] at hpw
        | some u =>
            simp only [List.mem_cons, ih]
            constructor
            · rintro (rfl | ⟨j, hj, hpw⟩)
              · exact ⟨k, Nat.lt_succ_self k, by simp [plantedWitnessA, hev, hf]⟩
              · exact ⟨j, Nat.lt_succ_of_lt hj, hpw⟩
            · rintro ⟨j, hj, hpw⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact Or.inr ⟨j, hlt, hpw⟩
              · simp only [plantedWitnessA, hev, ↓reduceIte, hf, Option.map_some,
                  Option.some.injEq] at hpw
                exact Or.inl hpw.symm
      · simp only [ih]
        constructor
        · rintro ⟨j, hj, hpw⟩; exact ⟨j, Nat.lt_succ_of_lt hj, hpw⟩
        · rintro ⟨j, hj, hpw⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact ⟨j, hlt, hpw⟩
          · simp [plantedWitnessA, hev] at hpw

/-- If `plantedWitnessA k = some w`, then `w.length = diagLenA k`. -/
theorem plantedWitnessA_length {k : Nat} {w : Word} (h : plantedWitnessA k = some w) :
    w.length = diagLenA k := by
  unfold plantedWitnessA at h
  dsimp only at h
  split_ifs at h with hev
  rcases Option.map_eq_some_iff.mp h with ⟨u, _, rfl⟩
  exact finToWord_length _ _

/-- **Rackoff (1982) Oracle `A` (`oracleA`):**
Even-length words are answered by `oracleQ` (independent of odd lengths); odd-length words
are `true` iff `q.length = diagLenA k` and `q` is the unique planted witness `plantedWitnessA k`. -/
def oracleA (q : Word) : Bool :=
  if q.length % 2 = 0 then oracleQ q
  else
    match findDiagStageA q.length with
    | none => false
    | some k => decide (plantedWitnessA k = some q)

/-- `oracleA` agrees with `oracleQ` on all even-length words. -/
theorem oracleA_even {q : Word} (he : q.length % 2 = 0) : oracleA q = oracleQ q := by
  simp [oracleA, he]

/-- On any word `q` of odd length `diagLenA k`, `oracleA q = true ↔ plantedWitnessA k = some q`. -/
theorem oracleA_at_diagLenA {k : Nat} {q : Word} (hlen : q.length = diagLenA k) :
    oracleA q = decide (plantedWitnessA k = some q) := by
  have hodd : diagLenA k % 2 = 1 := diagLenA_odd k
  have hne : diagLenA k % 2 ≠ 0 := by omega
  unfold oracleA
  simp only [hlen, hne, ↓reduceIte, findDiagStageA_diagLenA]

/-- **`diagTestLang oracleA ∈ NP^{oracleA}` (`rack82_oracleA_testLang_in_NP`).** -/
theorem rack82_oracleA_testLang_in_NP : InNPRel oracleA (diagTestLang oracleA) :=
  diagTestLang_in_NP oracleA

/-- **`diagTestLang oracleA ∉ P^{oracleA}` (`rack82_oracleA_testLang_not_in_P`).** -/
theorem rack82_oracleA_testLang_not_in_P : ¬ InPRel oracleA (diagTestLang oracleA) := by
  rintro ⟨D, hD⟩
  obtain ⟨k, hk⟩ := enumDetOracleMach_surj D
  subst hk
  set n := diagLenA k
  set O_k := overlayWords oracleQ (oracleDStageA k)
  set x := unaryWord n
  have hagree : ∀ q ∈ (enumDetOracleMach k).trace O_k x, O_k q = oracleA q := by
    intro q hq
    have hq_len : q.length ≤ (enumDetOracleMach k).timeBound.eval n := by
      simpa [x, unaryWord_length] using (enumDetOracleMach k).trace_word_length_le O_k x hq
    have hq_lt : q.length < diagLenA (k + 1) := lt_of_le_of_lt hq_len (diagLenA_gt_prev_time k)
    by_cases he : q.length % 2 = 0
    · simp [O_k, overlayWords, oracleA, he]
    · simp only [O_k, overlayWords, oracleA, he, ↓reduceIte]
      cases hst : findDiagStageA q.length with
      | none =>
          apply decide_eq_false
          intro hmem
          obtain ⟨j, _, hpw⟩ := (mem_oracleDStageA_iff k q).mp hmem
          have hlen := plantedWitnessA_length hpw
          rw [hlen, findDiagStageA_diagLenA] at hst
          cases hst
      | some j =>
          have hj_len : diagLenA j = q.length := diagLenA_of_findDiagStageA hst
          have hj_lt_succ : j < k + 1 := by
            by_contra hge
            have hle := diagLenA_strictMono.monotone (Nat.le_of_not_lt hge)
            omega
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj_lt_succ with hj_lt | hj_eq
          · apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq, mem_oracleDStageA_iff]
            constructor
            · rintro ⟨j', _, hpw⟩
              have hlen' := plantedWitnessA_length hpw
              have hjeq : j' = j := diagLenA_strictMono.injective (by omega)
              subst hjeq; exact hpw
            · intro hpw; exact ⟨j, hj_lt, hpw⟩
          · subst j
            have hnot_prev : q ∉ oracleDStageA k := by
              intro hmem
              obtain ⟨j', hj', hpw⟩ := (mem_oracleDStageA_iff k q).mp hmem
              have hlen' := plantedWitnessA_length hpw
              have := diagLenA_strictMono hj'
              omega
            have hnot_pw : plantedWitnessA k ≠ some q := by
              intro hpw
              unfold plantedWitnessA at hpw
              dsimp only at hpw
              split_ifs at hpw with hev
              rcases Option.map_eq_some_iff.mp hpw with ⟨u, hu, rfl⟩
              have htr_lt : ((enumDetOracleMach k).trace O_k x).length < 2 ^ n := by
                have h1 := (enumDetOracleMach k).trace_length_le O_k x
                rw [show x.length = n from unaryWord_length n] at h1
                have h2 : 2 * (enumDetOracleMach k).timeBound.eval n + 2 < 2 ^ n := diagLenA_dom k
                omega
              obtain ⟨w0, hw0, hnot⟩ := firstUnqueriedWord_some htr_lt
              change firstUnqueriedWord n ((enumDetOracleMach k).trace O_k x) = some u at hu
              rw [hw0] at hu
              cases hu
              exact hnot hq
            simp [hnot_prev, hnot_pw]
  have heval_eq : (enumDetOracleMach k).eval O_k x = (enumDetOracleMach k).eval oracleA x :=
    ((enumDetOracleMach k).eval_congr_on_trace O_k oracleA x hagree).1
  have hDx := hD x
  rw [← heval_eq] at hDx
  cases hev : (enumDetOracleMach k).eval O_k x with
  | false =>
      have htr_lt : ((enumDetOracleMach k).trace O_k x).length < 2 ^ n := by
        have h1 := (enumDetOracleMach k).trace_length_le O_k x
        rw [show x.length = n from unaryWord_length n] at h1
        have h2 : 2 * (enumDetOracleMach k).timeBound.eval n + 2 < 2 ^ n := diagLenA_dom k
        omega
      obtain ⟨w0, hw0, _⟩ := firstUnqueriedWord_some htr_lt
      have hpw : plantedWitnessA k = some (finToWord n w0) := by
        unfold plantedWitnessA
        dsimp only
        have hev' : (enumDetOracleMach k).eval (overlayWords oracleQ (oracleDStageA k))
            (unaryWord (diagLenA k)) = false := hev
        simp only [hev', ↓reduceIte]
        have hw0' : firstUnqueriedWord (diagLenA k)
            ((enumDetOracleMach k).trace (overlayWords oracleQ (oracleDStageA k))
              (unaryWord (diagLenA k))) = some w0 := hw0
        rw [hw0']; rfl
      have hL : diagTestLang oracleA x = true := by
        unfold diagTestLang
        simp only [x, isUnary_unaryWord, Bool.true_and, decide_eq_true_eq]
        refine ⟨w0.cast (by rw [unaryWord_length]), ?_⟩
        rw [finToWord_cast (unaryWord_length n).symm w0, oracleA_at_diagLenA (finToWord_length n w0),
          hpw]
        simp
      rw [hev, hL] at hDx; cases hDx
  | true =>
      have hpw : plantedWitnessA k = none := by
        unfold plantedWitnessA; dsimp only
        have hev' : (enumDetOracleMach k).eval (overlayWords oracleQ (oracleDStageA k))
            (unaryWord (diagLenA k)) = true := hev
        simp [hev']
      have hL : diagTestLang oracleA x = false := by
        unfold diagTestLang
        simp only [x, isUnary_unaryWord, Bool.true_and, decide_eq_false_iff_not, not_exists]
        intro w hw
        have hlen_w : (finToWord (unaryWord n).length w).length = diagLenA k := by
          rw [finToWord_length, unaryWord_length]
        rw [oracleA_at_diagLenA hlen_w, hpw] at hw
        simp at hw
      rw [hev, hL] at hDx; cases hDx

/-- Auxiliary `buildWordPure` identity when the bit function ignores `acc`. -/
private theorem buildWordPure_const (g : Nat → Bool) :
    ∀ (k : Nat) (acc : Word) (start : Nat),
      buildWordPure (fun _ idx => g idx) k acc start =
        acc ++ List.ofFn (fun t : Fin k => g (start + t.val))
  | 0, acc, _ => by simp [buildWordPure]
  | k + 1, acc, start => by
      simp only [buildWordPure, buildWordPure_const g k (acc ++ [g start]) (start + 1),
        List.ofFn_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ, List.append_assoc,
        List.singleton_append]
      congr 2
      congr 1
      funext t
      have : start + 1 + t.val = start + (t.val + 1) := by omega
      rw [this]

/-- Reading `len` bits of `selfDelim q` (with `2 * q.length + 2 ≤ len`) recovers `q` via `fstWord`. -/
private theorem fstWord_ofFn_selfDelim (q : Word) {len : Nat} (hlen : 2 * q.length + 2 ≤ len) :
    fstWord (List.ofFn (fun t : Fin len => (selfDelim q).getD t.val false)) = q := by
  have hsd_len : (selfDelim q).length = 2 * q.length + 2 := selfDelim_length q
  have htake : List.ofFn (fun t : Fin len => (selfDelim q).getD t.val false) =
      selfDelim q ++ List.replicate (len - (selfDelim q).length) false := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, List.length_replicate]; omega
    · intro idx h1 h2
      simp only [List.getElem_ofFn]
      by_cases hlt : idx < (selfDelim q).length
      · rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_left hlt]
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt),
          List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_replicate]
  rw [htake, fstWord, decodeSelfDelim_append]

/-- Deterministic polynomial-time `oracleA` simulator `simDetMachA i` for `enumProbOracleMach i`. -/
def simDetMachA (i : Nat) : DetOracleMach :=
  let M := enumProbOracleMach i
  let tBound := M.timeBound.addConst 1
  let roundsBound := (tBound.mul tBound).scale 36
  let bitSteps := (tBound.scale 2).addConst 2
  let innerBase : WordExpr :=
    .pairE (.constW (true :: unaryWord i))
      (.pairE .varX (.pairE (.sndE (.fstE .varAux)) (.pairE (.sndE .varAux) (.constW []))))
  let innerProg : OracleProg :=
    .buildAux .varX bitSteps
      (.query (.padNextPow2 innerBase M.timeBound))
      (.query (.fstE (.sndE .varAux)))
  let finalBase : WordExpr :=
    .pairE (.constW (false :: unaryWord i))
      (.pairE .varX (.pairE (.sndE .varAux) (.constW [])))
  let outerProg : OracleProg :=
    .buildAux .varX roundsBound innerProg (.query (.padNextPow2 finalBase M.timeBound))
  let queryBudget := (roundsBound.mul (bitSteps.addConst 1)).addConst 1
  let maxBase :=
    (((((PolyBound.ofConst (2 * i + 20)).add (PolyBound.linear 2 4)).add
      (roundsBound.scale 2)).add (bitSteps.scale 2)).add M.timeBound).addConst 16
  let maxLenBound := (maxBase.scale 2).addConst 4
  { prog := outerProg
    timeBound := queryBudget.add maxLenBound }

/-- Bounded-index variant of `evalBuildAux_exact` exposing `idx < limit` to `hstep`. -/
private theorem evalBuildAux_exact_lt (evalBit : Word → Nat → Nat → Bool × List Word × Nat)
    (f : Word → Nat → Bool) (cost limit : Nat)
    (hstep : ∀ acc idx r, acc.length = idx → idx < limit → cost ≤ r →
      (evalBit acc idx r).1 = f acc idx ∧ r - cost ≤ (evalBit acc idx r).2.2) :
    ∀ (k : Nat) (acc : Word) (start remQ : Nat),
      acc.length = start → start + k ≤ limit → k * cost ≤ remQ →
      (evalBuildAux evalBit k acc start remQ).1 = buildWordPure f k acc start ∧
      remQ - k * cost ≤ (evalBuildAux evalBit k acc start remQ).2.2
  | 0, _, _, _, _, _, _ => by simp [evalBuildAux, buildWordPure]
  | k + 1, acc, start, remQ, hlen, hlim, hrem => by
      have hcost : cost ≤ remQ := by
        have h1 : 1 * cost ≤ (k + 1) * cost := Nat.mul_le_mul_right cost (Nat.succ_pos k)
        rw [Nat.one_mul] at h1; omega
      obtain ⟨hb, hrem1⟩ := hstep acc start remQ hlen (by omega) hcost
      rcases h1eq : evalBit acc start remQ with ⟨b, qs₁, rem₁⟩
      simp only [h1eq] at hb hrem1
      subst hb
      have hrem_tail : k * cost ≤ rem₁ := by rw [Nat.succ_mul] at hrem; omega
      have hlen' : (acc ++ [f acc start]).length = start + 1 := by simp [hlen]
      obtain ⟨ih_w, ih_rem⟩ := evalBuildAux_exact_lt evalBit f cost limit hstep k
        (acc ++ [f acc start]) (start + 1) rem₁ hlen' (by omega) hrem_tail
      rcases h2eq : evalBuildAux evalBit k (acc ++ [f acc start]) (start + 1) rem₁ with
        ⟨acc', qs₂, rem₂⟩
      simp only [h2eq] at ih_w ih_rem
      simp only [evalBuildAux, buildWordPure, h1eq, h2eq, ih_w]
      exact ⟨trivial, by have hsm : (k + 1) * cost = k * cost + cost := Nat.succ_mul k cost; omega⟩

/-- Length and prefix-bit characterization of `buildWordPure`. -/
private theorem buildWordPure_props (f : Word → Nat → Bool) :
    ∀ (k : Nat) (acc : Word) (start : Nat),
      acc.length = start →
      (buildWordPure f k acc start).length = start + k ∧
      (buildWordPure f k acc start).take start = acc ∧
      ∀ s, start ≤ s → s < start + k →
        (buildWordPure f k acc start).getD s false =
          f ((buildWordPure f k acc start).take s) s
  | 0, acc, start, hlen => by
      simp only [buildWordPure, Nat.add_zero]
      refine ⟨hlen, by rw [← hlen, List.take_length], fun s h1 h2 => by omega⟩
  | k + 1, acc, start, hlen => by
      have hlen' : (acc ++ [f acc start]).length = start + 1 := by simp [hlen]
      obtain ⟨ih_len, ih_take, ih_get⟩ :=
        buildWordPure_props f k (acc ++ [f acc start]) (start + 1) hlen'
      set w := buildWordPure f k (acc ++ [f acc start]) (start + 1)
      have htake_s : w.take start = acc := by
        have h1 : w.take start = (w.take (start + 1)).take start := by
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ start)]
        rw [h1, ih_take, List.take_append_of_le_length (by omega), ← hlen, List.take_length]
      refine ⟨by change w.length = start + (k + 1); omega, htake_s, fun s hs1 hs2 => ?_⟩
      change w.getD s false = f (w.take s) s
      by_cases hseq : s = start
      · subst s
        have hlt : start < w.length := by omega
        have hlt1 : start < (w.take (start + 1)).length := by
          rw [ih_take]; simp [hlen]
        have hget : w.getD start false = (w.take (start + 1)).getD start false := by
          rw [List.getD_eq_getElem _ _ hlt, List.getD_eq_getElem _ _ hlt1, List.getElem_take]
        rw [hget, ih_take, htake_s, List.getD_eq_getElem _ _ (by simp [hlen]),
          List.getElem_append_right (by omega)]
        simp [hlen]
      · exact ih_get s (by omega) (by omega)

/-- Syntactic unfolding equation for `evalProg` on `.buildAux` avoiding deep `whnf`. -/
private theorem evalProg_buildAux_eq (O : Oracle) (maxLen : Nat) (x aux : Word) (j remQ : Nat)
    (lenSrc : WordExpr) (steps : PolyBound) (bitProg cont : OracleProg) :
    evalProg O maxLen x aux j (.buildAux lenSrc steps bitProg cont) remQ =
      let k := steps.eval (evalWordExpr x aux j lenSrc).length
      let (built, qs₁, rem₁) :=
        evalBuildAux (fun acc idx r => evalProg O maxLen x (pairWord aux acc) idx bitProg r)
          k [] 0 remQ
      let (b, qs₂, rem₂) := evalProg O maxLen x (pairWord aux built) 0 cont rem₁
      (b, qs₁ ++ qs₂, rem₂) := rfl

/-- Exact evaluation of `simDetMachA i` on `oracleA` and `x`: it builds an `R'`-bit transcript
(`R' ≥ 36 * T * T`) recording `oracleA` answers to `nextCandWordA`, then tests `1/4 ≤ M_i.accProb`. -/
theorem simDetMachA_eval (i : Nat) (x : Word) :
    ∃ tr : Word,
      36 * simBudgetA i x * simBudgetA i x ≤ tr.length ∧
      (∀ s, s < tr.length →
        tr.getD s false = oracleA (nextCandWordA oracleQ i x (tr.take s) s)) ∧
      (simDetMachA i).eval oracleA x =
        decide ((1 / 4 : ℚ) ≤
          (enumProbOracleMach i).accProb (overlayWords oracleQ (finalFoundA oracleQ i x tr)) x) := by
  set M := enumProbOracleMach i
  set T := simBudgetA i x
  set R := 36 * T * T
  set B := 2 * T + 2
  set tBound := M.timeBound.addConst 1
  set roundsBound := (tBound.mul tBound).scale 36
  set bitSteps := (tBound.scale 2).addConst 2
  set queryBudget := (roundsBound.mul (bitSteps.addConst 1)).addConst 1
  set maxBase :=
    (((((PolyBound.ofConst (2 * i + 20)).add (PolyBound.linear 2 4)).add
      (roundsBound.scale 2)).add (bitSteps.scale 2)).add M.timeBound).addConst 16
  set maxLenBound := (maxBase.scale 2).addConst 4
  set rem0 := (simDetMachA i).timeBound.eval x.length
  have hT_eq : tBound.eval x.length = T := by
    simp only [tBound, T, simBudgetA, M, PolyBound.eval_addConst]
  have hR_le : R ≤ roundsBound.eval x.length := by
    have hmul := tBound.le_eval_mul tBound x.length
    simp only [roundsBound, PolyBound.eval_scale, R, ← hT_eq]
    nlinarith
  have hB_eq : bitSteps.eval x.length = B := by
    simp only [bitSteps, PolyBound.eval_addConst, PolyBound.eval_scale, B, ← hT_eq]
  set R' := roundsBound.eval x.length
  have hqBudget_le : R' * (B + 1) + 1 ≤ rem0 := by
    have h1 := roundsBound.le_eval_mul (bitSteps.addConst 1) x.length
    have h2 := queryBudget.le_eval_add maxLenBound x.length
    have hrem_eq : rem0 = (queryBudget.add maxLenBound).eval x.length := rfl
    have h1' : R' * (B + 1) ≤ (roundsBound.mul (bitSteps.addConst 1)).eval x.length := by
      simpa only [PolyBound.eval_addConst, hB_eq] using h1
    have hq_eq : queryBudget.eval x.length =
        (roundsBound.mul (bitSteps.addConst 1)).eval x.length + 1 :=
      PolyBound.eval_addConst _ 1 x.length
    omega
  have hmaxBase_ge :
      (2 * i + 20) + (2 * x.length + 4) + 2 * R' + 2 * B + M.timeBound.eval x.length + 16 ≤
        maxBase.eval x.length := by
    let p0 := PolyBound.ofConst (2 * i + 20)
    let p1 := p0.add (PolyBound.linear 2 4)
    let p2 := p1.add (roundsBound.scale 2)
    let p3 := p2.add (bitSteps.scale 2)
    let p4 := p3.add M.timeBound
    have h1 : (2 * i + 20) + (2 * x.length + 4) ≤ p1.eval x.length := by
      simpa only [p0, PolyBound.eval_ofConst, PolyBound.eval_linear] using
        p0.le_eval_add (PolyBound.linear 2 4) x.length
    have h2 : p1.eval x.length + 2 * R' ≤ p2.eval x.length := by
      simpa only [PolyBound.eval_scale] using p1.le_eval_add (roundsBound.scale 2) x.length
    have h3 : p2.eval x.length + 2 * B ≤ p3.eval x.length := by
      simpa only [PolyBound.eval_scale, hB_eq] using p2.le_eval_add (bitSteps.scale 2) x.length
    have h4 : p3.eval x.length + M.timeBound.eval x.length ≤ p4.eval x.length :=
      p3.le_eval_add M.timeBound x.length
    have h5 : maxBase.eval x.length = p4.eval x.length + 16 :=
      PolyBound.eval_addConst p4 16 x.length
    omega
  have hrem0_ge_len : 2 * maxBase.eval x.length + 4 ≤ rem0 := by
    have h2 := queryBudget.le_eval_add maxLenBound x.length
    have hrem_eq : rem0 = (queryBudget.add maxLenBound).eval x.length := rfl
    have hml : maxLenBound.eval x.length = 2 * maxBase.eval x.length + 4 := by
      simp only [maxLenBound, PolyBound.eval_addConst, PolyBound.eval_scale]
    omega
  let innerBase : WordExpr :=
    .pairE (.constW (true :: unaryWord i))
      (.pairE .varX (.pairE (.sndE (.fstE .varAux)) (.pairE (.sndE .varAux) (.constW []))))
  let innerProg : OracleProg :=
    .buildAux .varX bitSteps
      (.query (.padNextPow2 innerBase M.timeBound))
      (.query (.fstE (.sndE .varAux)))
  let finalBase : WordExpr :=
    .pairE (.constW (false :: unaryWord i))
      (.pairE .varX (.pairE (.sndE .varAux) (.constW [])))
  let fOuter : Word → Nat → Bool := fun tr s => oracleA (nextCandWordA oracleQ i x tr s)
  have houter_step : ∀ tr s rem, tr.length = s → s < R' → B + 1 ≤ rem →
      (evalProg oracleA rem0 x (pairWord [] tr) s innerProg rem).1 = fOuter tr s ∧
      rem - (B + 1) ≤ (evalProg oracleA rem0 x (pairWord [] tr) s innerProg rem).2.2 := by
    intro tr s rem hlen hsR hrem
    let q_s := nextCandWordA oracleQ i x tr s
    let g : Nat → Bool := fun t => (selfDelim q_s).getD t false
    have hinner_step : ∀ qBuf t r, qBuf.length = t → t < B → 1 ≤ r →
        (evalProg oracleA rem0 x (pairWord (pairWord [] tr) qBuf) t
          (.query (.padNextPow2 innerBase M.timeBound)) r).1 = g t ∧
        r - 1 ≤ (evalProg oracleA rem0 x (pairWord (pairWord [] tr) qBuf) t
          (.query (.padNextPow2 innerBase M.timeBound)) r).2.2 := by
      intro qBuf t r hqlen htB hr
      cases r with
      | zero => omega
      | succ r' =>
          have heval_base : evalWordExpr x (pairWord (pairWord [] tr) qBuf) t innerBase =
              qBitBase i x tr qBuf := by
            simp [innerBase, evalWordExpr, fstWord_pairWord, sndWord_pairWord, qBitBase]
          have heval_q : evalWordExpr x (pairWord (pairWord [] tr) qBuf) t
              (.padNextPow2 innerBase M.timeBound) = qBitQuery i x tr qBuf := by
            unfold evalWordExpr; dsimp only; rw [heval_base]; rfl
          have hqb_len : (qBitQuery i x tr qBuf).length ≤ rem0 := by
            unfold qBitQuery
            have hM_eq : (enumProbOracleMach i).timeBound.eval x.length = M.timeBound.eval x.length := rfl
            rw [hM_eq]
            have hlt := lt_nextPow2 ((qBitBase i x tr qBuf).length +
              M.timeBound.eval x.length + 1)
            have hle_np := nextPow2_le ((qBitBase i x tr qBuf).length +
              M.timeBound.eval x.length + 1)
            have hblen : (qBitBase i x tr qBuf).length =
                2 * i + 2 * x.length + 2 * s + 2 * t + 10 := by
              simp [qBitBase, pairWord_length, unaryWord_length, hlen, hqlen]; omega
            have hqlen_eq : (qBitBase i x tr qBuf ++ List.replicate
                (nextPow2 ((qBitBase i x tr qBuf).length + M.timeBound.eval x.length + 1) -
                  (qBitBase i x tr qBuf).length) false).length =
                nextPow2 ((qBitBase i x tr qBuf).length + M.timeBound.eval x.length + 1) := by
              simp only [List.length_append, List.length_replicate]; omega
            rw [hqlen_eq]
            omega
          have hbit_eq : oracleA (qBitQuery i x tr qBuf) = g t := by
            rw [oracleA_even (qBitQuery_props i x tr qBuf).1, oracleQ_qBitQuery, hlen, hqlen]
          simp only [evalProg, heval_q, hqb_len, ↓reduceIte, hbit_eq]
          exact ⟨trivial, by omega⟩
    have hB_le : B * 1 ≤ rem := by omega
    obtain ⟨hbuilt, hrem1⟩ := evalBuildAux_exact_lt
      (fun qBuf t r => evalProg oracleA rem0 x (pairWord (pairWord [] tr) qBuf) t
        (.query (.padNextPow2 innerBase M.timeBound)) r)
      (fun _ t => g t) 1 B hinner_step B [] 0 rem rfl (by omega) hB_le
    have hqBuf_eq : buildWordPure (fun _ t => g t) B [] 0 =
        List.ofFn (fun t : Fin B => (selfDelim q_s).getD t.val false) := by
      simpa [g] using buildWordPure_const g B [] 0
    have hqs_le : q_s.length ≤ T := nextCandWordA_length_le oracleQ i x tr s
    have hfst_qBuf : fstWord (buildWordPure (fun _ t => g t) B [] 0) = q_s := by
      rw [hqBuf_eq]
      exact fstWord_ofFn_selfDelim q_s (by omega)
    have hqs_len : q_s.length ≤ rem0 := by omega
    rcases heq_in : evalBuildAux
        (fun qBuf t r => evalProg oracleA rem0 x (pairWord (pairWord [] tr) qBuf) t
          (.query (.padNextPow2 innerBase M.timeBound)) r) B [] 0 rem with ⟨qBuf, qs₁, rem₁⟩
    simp only [heq_in] at hbuilt hrem1
    have hrem1_pos : 1 ≤ rem₁ := by omega
    cases hrem1_eq : rem₁ with
    | zero => omega
    | succ rem₂ =>
        have hcont : evalProg oracleA rem0 x (pairWord (pairWord [] tr) qBuf) 0
            (.query (.fstE (.sndE .varAux))) (rem₂ + 1) = (fOuter tr s, [q_s], rem₂) := by
          simp only [evalProg, evalWordExpr, sndWord_pairWord, hbuilt, hfst_qBuf, hqs_len,
            ↓reduceIte, fOuter, q_s]
        have heval_in : evalProg oracleA rem0 x (pairWord [] tr) s innerProg rem =
            (fOuter tr s, qs₁ ++ [q_s], rem₂) := by
          dsimp only [innerProg]
          rw [evalProg_buildAux_eq]
          have hstep_len : bitSteps.eval (evalWordExpr x (pairWord [] tr) s .varX).length = B := hB_eq
          dsimp only
          rw [hstep_len, heq_in]
          dsimp only
          rw [hrem1_eq, hcont]
        rw [heval_in]
        dsimp only
        exact ⟨rfl, by omega⟩
  obtain ⟨houter_built, houter_rem⟩ := evalBuildAux_exact_lt
    (fun tr s r => evalProg oracleA rem0 x (pairWord [] tr) s innerProg r)
    fOuter (B + 1) R' houter_step R' [] 0 rem0 rfl (by omega) (by omega)
  let tr := buildWordPure fOuter R' [] 0
  obtain ⟨htr_len, _, htr_get⟩ := buildWordPure_props fOuter R' [] 0 rfl
  have htr_len' : tr.length = R' := by simpa [tr] using htr_len
  have hR_le' : 36 * simBudgetA i x * simBudgetA i x ≤ tr.length := by
    have h1 : 36 * simBudgetA i x * simBudgetA i x = R := rfl
    omega
  refine ⟨tr, hR_le', fun s hs => htr_get s (Nat.zero_le s) (by omega), ?_⟩
  rcases heq_out : evalBuildAux
      (fun tr s r => evalProg oracleA rem0 x (pairWord [] tr) s innerProg r)
      R' [] 0 rem0 with ⟨built, qs₁, rem₁⟩
  simp only [heq_out] at houter_built houter_rem
  have hrem1_pos : 1 ≤ rem₁ := by omega
  cases hrem1_eq : rem₁ with
  | zero => omega
  | succ rem₂ =>
      have hfb_eval : evalWordExpr x (pairWord [] tr) 0 finalBase = qDecBase i x tr := by
        simp [finalBase, evalWordExpr, sndWord_pairWord, qDecBase]
      have hfq_eval : evalWordExpr x (pairWord [] tr) 0 (.padNextPow2 finalBase M.timeBound) =
          qDecQuery i x tr := by
        unfold evalWordExpr; dsimp only; rw [hfb_eval]; rfl
      have hfq_len : (qDecQuery i x tr).length ≤ rem0 := by
        unfold qDecQuery
        have hM_eq : (enumProbOracleMach i).timeBound.eval x.length = M.timeBound.eval x.length := rfl
        rw [hM_eq]
        have hlt := lt_nextPow2 ((qDecBase i x tr).length + M.timeBound.eval x.length + 1)
        have hle_np := nextPow2_le ((qDecBase i x tr).length + M.timeBound.eval x.length + 1)
        have hblen : (qDecBase i x tr).length =
            2 * i + 2 * x.length + 2 * tr.length + 8 := by
          simp [qDecBase, pairWord_length, unaryWord_length]; omega
        have hqlen_eq : (qDecBase i x tr ++ List.replicate
            (nextPow2 ((qDecBase i x tr).length + M.timeBound.eval x.length + 1) -
              (qDecBase i x tr).length) false).length =
            nextPow2 ((qDecBase i x tr).length + M.timeBound.eval x.length + 1) := by
          simp only [List.length_append, List.length_replicate]; omega
        rw [hqlen_eq]
        omega
      have hfinal_ans : oracleA (qDecQuery i x tr) =
          decide ((1 / 4 : ℚ) ≤ M.accProb (overlayWords oracleQ (finalFoundA oracleQ i x tr)) x) := by
        rw [oracleA_even (qDecQuery_props i x tr).1, oracleQ_qDecQuery]
      have hprog_out : (simDetMachA i).prog =
          .buildAux .varX roundsBound innerProg (.query (.padNextPow2 finalBase M.timeBound)) := rfl
      unfold DetOracleMach.eval
      rw [hprog_out]
      change (evalProg oracleA rem0 x [] 0
        (.buildAux .varX roundsBound innerProg (.query (.padNextPow2 finalBase M.timeBound)))
        rem0).1 = _
      rw [evalProg_buildAux_eq]
      have hR'_eq : roundsBound.eval (evalWordExpr x [] 0 .varX).length = R' := rfl
      dsimp only
      rw [hR'_eq, heq_out]
      dsimp only
      rw [houter_built, hrem1_eq]
      change (evalProg oracleA rem0 x (pairWord [] tr) 0
        (.query (.padNextPow2 finalBase M.timeBound)) (rem₂ + 1)).1 = _
      simp only [evalProg, hfq_eval, hfq_len, ↓reduceIte, hfinal_ans]

/-- **`P^{oracleA} = RP^{oracleA}` (`rack82_oracleA_P_eq_RP`):**
Every language in `RP^{oracleA}` is decided deterministically in `P^{oracleA}` by `simDetMachA i`,
powered by `rack82_heavy_query_card_bound` and `rack82_single_witness_accProb_diff_le`. -/
theorem rack82_oracleA_P_eq_RP :
    ∀ L : Lang, InPRel oracleA L ↔ InRPRel oracleA L := by
  intro L
  refine ⟨inPRel_subset_inRPRel, fun hRP => ?_⟩
  obtain ⟨M, hM⟩ := hRP
  obtain ⟨i, hi⟩ := enumProbOracleMach_surj M
  subst hi
  refine ⟨simDetMachA i, fun x => ?_⟩
  obtain ⟨tr, htr_len, htr_get, heval⟩ := simDetMachA_eval i x
  rw [heval]
  set T := simBudgetA i x
  have htr_len' : 36 * T * T ≤ tr.length := htr_len
  have h32_4 : 32 * T * T + 4 * T * T = 36 * T * T := by ring
  have htr_32 : 32 * T * T ≤ tr.length := by omega
  have htr_rem : 4 * T * T ≤ tr.length - 32 * T * T := by omega
  have hT_pos : 1 ≤ T := by unfold T simBudgetA; omega
  have hM_lt_T : (enumProbOracleMach i).timeBound.eval x.length < T := by
    unfold T simBudgetA; omega
  have hp1_len : (phase1WordsA i x).length < 32 * T * T := smallWordsA_length_lt hT_pos
  have hsmall_mem : ∀ w : Word,
      w ∈ smallFoundA i x tr ↔ w ∈ phase1WordsA i x ∧ oracleA w = true := by
    intro w
    unfold smallFoundA
    apply mem_zipFilter_iff oracleA
    · simp only [List.length_take]; change (phase1WordsA i x).length ≤ min (32 * T * T) tr.length
      omega
    · intro s hs
      have hs_lt : s < 32 * T * T := lt_trans hs hp1_len
      have htake_get : (tr.take (32 * T * T)).getD s false = tr.getD s false := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
          List.getElem_take]
      change (tr.take (32 * T * T)).getD s false = oracleA ((phase1WordsA i x).getD s [])
      rw [htake_get, htr_get s (by omega)]
      unfold nextCandWordA
      dsimp only
      have hs_lt' : s < 32 * simBudgetA i x * simBudgetA i x := hs_lt
      simp [hs_lt']
  have hph2_len : (phase2WordsA oracleQ i x tr).length ≤ 4 * T * T := by
    unfold phase2WordsA
    dsimp only
    cases hlg : largeStageA (simBudgetA i x) with
    | none => simp
    | some k => exact heavyWordsList_length_le _ _ _ _ T hT_pos hM_lt_T
  have hheavy_mem : ∀ w : Word,
      w ∈ zipFilter (phase2WordsA oracleQ i x tr) (tr.drop (32 * T * T)) ↔
        w ∈ phase2WordsA oracleQ i x tr ∧ oracleA w = true := by
    intro w
    apply mem_zipFilter_iff oracleA
    · simp only [List.length_drop]; omega
    · intro s hs
      have hs_lt : s < 4 * T * T := lt_of_lt_of_le hs hph2_len
      have hidx : 32 * T * T + s < tr.length := by omega
      have hdrop_get : (tr.drop (32 * T * T)).getD s false = tr.getD (32 * T * T + s) false := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hidx,
          List.getElem_drop]
      rw [hdrop_get, htr_get (32 * T * T + s) hidx]
      unfold nextCandWordA
      dsimp only
      have hnot_lt : ¬(32 * T * T + s < 32 * T * T) := by omega
      have hsub : 32 * T * T + s - 32 * T * T = s := by omega
      have htake_eq : (tr.take (32 * T * T + s)).take (32 * T * T) = tr.take (32 * T * T) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have hsm_eq : smallFoundA i x (tr.take (32 * T * T + s)) = smallFoundA i x tr := by
        unfold smallFoundA; change zipFilter _ ((tr.take (32 * T * T + s)).take (32 * T * T)) = _
        rw [htake_eq]
      have hp2_eq : phase2WordsA oracleQ i x (tr.take (32 * T * T + s)) =
          phase2WordsA oracleQ i x tr := by
        unfold phase2WordsA; dsimp only; rw [hsm_eq]
      change oracleA (if 32 * T * T + s < 32 * T * T then _
        else (phase2WordsA oracleQ i x (tr.take (32 * T * T + s))).getD (32 * T * T + s - 32 * T * T) []) = _
      simp only [hnot_lt, ↓reduceIte, hsub, hp2_eq]
  have hfinal_mem : ∀ w : Word,
      w ∈ finalFoundA oracleQ i x tr ↔
        (w ∈ phase1WordsA i x ∧ oracleA w = true) ∨
        (w ∈ phase2WordsA oracleQ i x tr ∧ oracleA w = true) := by
    intro w
    have hdef : finalFoundA oracleQ i x tr =
        smallFoundA i x tr ++ zipFilter (phase2WordsA oracleQ i x tr) (tr.drop (32 * T * T)) := rfl
    rw [hdef, List.mem_append, hsmall_mem, hheavy_mem]
  set O_sim := overlayWords oracleQ (finalFoundA oracleQ i x tr)
  have hOsim_even : ∀ q, q.length % 2 = 0 → O_sim q = oracleA q := fun q he => by
    simp [O_sim, overlayWords, oracleA, he]
  have hOsim_small : ∀ q, q.length ≤ (enumProbOracleMach i).timeBound.eval x.length →
      q.length % 2 ≠ 0 →
      (∀ k, largeStageA T = some k → q.length ≠ diagLenA k) → O_sim q = oracleA q := by
    intro q hqlen hodd hnot_large
    simp only [O_sim, overlayWords, hodd, ↓reduceIte, oracleA]
    cases hst : findDiagStageA q.length with
    | none =>
        apply decide_eq_false
        intro hmem
        rw [hfinal_mem] at hmem
        rcases hmem with ⟨hp1, _⟩ | ⟨hp2, _⟩
        · obtain ⟨k, hlen, _, _⟩ := mem_smallWordsA_iff.mp hp1
          rw [← hlen, findDiagStageA_diagLenA] at hst; cases hst
        · obtain ⟨k, _, hlen, _⟩ := phase2WordsA_mem_spec hp2
          rw [hlen, findDiagStageA_diagLenA] at hst; cases hst
    | some k =>
        have hk_len : diagLenA k = q.length := diagLenA_of_findDiagStageA hst
        have hk_le_T : diagLenA k ≤ T := by omega
        have hnot_big : ¬(16 * T * T < 2 ^ diagLenA k) := by
          intro hbig
          have hlg := largeStageA_eq_some_iff.mpr ⟨hk_le_T, hbig⟩
          exact hnot_large k hlg hk_len.symm
        have hle_pow : 2 ^ diagLenA k ≤ 16 * simBudgetA i x * simBudgetA i x := by
          change 2 ^ diagLenA k ≤ 16 * T * T; omega
        have hq_in_p1 : q ∈ phase1WordsA i x :=
          mem_smallWordsA_iff.mpr ⟨k, hk_len, hk_le_T, hle_pow⟩
        apply Bool.eq_iff_iff.mpr
        rw [decide_eq_true_eq, hfinal_mem, decide_eq_true_eq]
        constructor
        · rintro (⟨_, hOq⟩ | ⟨_, hOq⟩)
          · simpa [oracleA, hodd, hst] using hOq
          · simpa [oracleA, hodd, hst] using hOq
        · intro hpw
          refine Or.inl ⟨hq_in_p1, ?_⟩
          simp [oracleA, hodd, hst, hpw]
  have hOsim_agree_case :
      (∀ q, q.length ≤ (enumProbOracleMach i).timeBound.eval x.length → O_sim q = oracleA q) →
      decide ((1 / 4 : ℚ) ≤ (enumProbOracleMach i).accProb O_sim x) = L x := by
    intro hagree
    have hacc := (enumProbOracleMach i).accProb_congr_of_agree_le O_sim oracleA x hagree
    rw [hacc]
    cases hL : L x with
    | true =>
        have hhalf := (hM x).1 hL
        exact decide_eq_true (by linarith)
    | false =>
        have hzero := ((enumProbOracleMach i).accProb_eq_zero_iff oracleA x).mpr ((hM x).2 hL)
        rw [hzero]; norm_num
  cases hlg : largeStageA T with
  | none =>
      apply hOsim_agree_case
      intro q hqlen
      by_cases he : q.length % 2 = 0
      · exact hOsim_even q he
      · exact hOsim_small q hqlen he (fun k hk => by rw [hlg] at hk; cases hk)
  | some k =>
      cases hpw : plantedWitnessA k with
      | none =>
          apply hOsim_agree_case
          intro q hqlen
          by_cases he : q.length % 2 = 0
          · exact hOsim_even q he
          · by_cases hlen : q.length = diagLenA k
            · have hOq_false : oracleA q = false := by
                rw [oracleA_at_diagLenA hlen, hpw]; rfl
              rw [hOq_false]
              simp only [O_sim, overlayWords, he, ↓reduceIte]
              apply decide_eq_false
              intro hmem
              rw [hfinal_mem] at hmem
              rcases hmem with ⟨_, hOq⟩ | ⟨_, hOq⟩ <;> (rw [hOq_false] at hOq; cases hOq)
            · exact hOsim_small q hqlen he (fun k' hk' => by
                rw [hlg] at hk'; cases hk'; exact hlen)
      | some wstar =>
          have hwstar_len : wstar.length = diagLenA k := plantedWitnessA_length hpw
          have hwstar_A : oracleA wstar = true := by
            rw [oracleA_at_diagLenA hwstar_len, hpw]; simp
          by_cases hmem_h : wstar ∈ phase2WordsA oracleQ i x tr
          · apply hOsim_agree_case
            intro q hqlen
            by_cases he : q.length % 2 = 0
            · exact hOsim_even q he
            · by_cases hlen : q.length = diagLenA k
              · by_cases hqw : q = wstar
                · subst hqw
                  rw [hwstar_A]
                  simp only [O_sim, overlayWords, he, ↓reduceIte, decide_eq_true_eq]
                  rw [hfinal_mem]
                  exact Or.inr ⟨hmem_h, hwstar_A⟩
                · have hOq_false : oracleA q = false := by
                    rw [oracleA_at_diagLenA hlen, hpw]; simp [Ne.symm hqw]
                  rw [hOq_false]
                  simp only [O_sim, overlayWords, he, ↓reduceIte]
                  apply decide_eq_false
                  intro hmem
                  rw [hfinal_mem] at hmem
                  rcases hmem with ⟨_, hOq⟩ | ⟨_, hOq⟩ <;> (rw [hOq_false] at hOq; cases hOq)
              · exact hOsim_small q hqlen he (fun k' hk' => by
                  rw [hlg] at hk'; cases hk'; exact hlen)
          · -- `wstar` is non-heavy: `finalFoundA = smallFoundA` on all queries, and `oracleA`
            -- agrees with `updateOracle O_sim wstar true` on all lengths `≤ M.timeBound.eval |x|`!
            have hOsim_eq_Osmall :
                ∀ q, q.length ≤ (enumProbOracleMach i).timeBound.eval x.length →
                  O_sim q = overlayWords oracleQ (smallFoundA i x tr) q := by
              intro q _
              by_cases he : q.length % 2 = 0
              · simp [O_sim, overlayWords, he]
              · simp only [O_sim, overlayWords, he, ↓reduceIte]
                apply Bool.eq_iff_iff.mpr
                rw [decide_eq_true_eq, decide_eq_true_eq, hfinal_mem, hsmall_mem]
                simp only [or_iff_left_iff_imp]
                rintro ⟨hp2, hOq⟩
                exfalso
                obtain ⟨k', hk', hq_len, _⟩ := phase2WordsA_mem_spec hp2
                have hkeq : k' = k := by rw [hlg] at hk'; cases hk'; rfl
                subst hkeq
                rw [oracleA_at_diagLenA hq_len, hpw, decide_eq_true_eq] at hOq
                cases hOq
                exact hmem_h hp2
            have hA_eq_upd :
                ∀ q, q.length ≤ (enumProbOracleMach i).timeBound.eval x.length →
                  oracleA q = updateOracle O_sim wstar true q := by
              intro q hqlen
              by_cases hqw : q = wstar
              · subst hqw; simp [updateOracle, hwstar_A]
              · simp only [updateOracle, hqw, ↓reduceIte]
                by_cases he : q.length % 2 = 0
                · exact (hOsim_even q he).symm
                · by_cases hlen : q.length = diagLenA k
                  · have hOq_false : oracleA q = false := by
                      rw [oracleA_at_diagLenA hlen, hpw]; simp [Ne.symm hqw]
                    rw [hOq_false]
                    simp only [O_sim, overlayWords, he, ↓reduceIte]
                    symm; apply decide_eq_false
                    intro hmem
                    rw [hfinal_mem] at hmem
                    rcases hmem with ⟨_, hOq⟩ | ⟨_, hOq⟩ <;> (rw [hOq_false] at hOq; cases hOq)
                  · exact (hOsim_small q hqlen he (fun k' hk' => by
                      rw [hlg] at hk'; cases hk'; exact hlen)).symm
            have hdiff := rack82_single_witness_accProb_diff_le (enumProbOracleMach i) O_sim x wstar true
            have hacc_A : (enumProbOracleMach i).accProb oracleA x =
                (enumProbOracleMach i).accProb (updateOracle O_sim wstar true) x :=
              (enumProbOracleMach i).accProb_congr_of_agree_le oracleA _ x hA_eq_upd
            have hhit_eq : queryHitProb (enumProbOracleMach i) O_sim x wstar =
                queryHitProb (enumProbOracleMach i) (overlayWords oracleQ (smallFoundA i x tr)) x
                  wstar :=
              queryHitProb_congr_of_agree_le _ _ _ x wstar hOsim_eq_Osmall
            have hhit_lt : queryHitProb (enumProbOracleMach i) O_sim x wstar <
                (1 : ℚ) / (4 * (T : ℚ)) := by
              rw [hhit_eq]
              by_contra hnot_lt
              have hge : (1 : ℚ) / (4 * (T : ℚ)) ≤
                  queryHitProb (enumProbOracleMach i)
                    (overlayWords oracleQ (smallFoundA i x tr)) x wstar :=
                le_of_not_gt hnot_lt
              apply hmem_h
              have hlg' : largeStageA (simBudgetA i x) = some k := hlg
              unfold phase2WordsA
              dsimp only
              rw [hlg']
              dsimp only
              exact (mem_heavyWordsList_iff _ _ _ _ _ _).mpr
                ⟨wordToFin wstar hwstar_len, finToWord_wordToFin wstar hwstar_len, hge⟩
            have hquart : (1 : ℚ) / (4 * (T : ℚ)) ≤ 1 / 4 := by
              have hTq : (1 : ℚ) ≤ (T : ℚ) := by exact_mod_cast hT_pos
              have h4T : (4 : ℚ) ≤ 4 * (T : ℚ) := by linarith
              exact one_div_le_one_div_of_le (by norm_num) h4T
            have hlt_q : |(enumProbOracleMach i).accProb oracleA x -
                (enumProbOracleMach i).accProb O_sim x| < 1 / 4 := by
              rw [hacc_A]
              exact lt_of_le_of_lt hdiff (lt_of_lt_of_le hhit_lt hquart)
            rw [abs_lt] at hlt_q
            cases hL : L x with
            | true =>
                have hhalf := (hM x).1 hL
                exact decide_eq_true (by linarith)
            | false =>
                have hzero := ((enumProbOracleMach i).accProb_eq_zero_iff oracleA x).mpr ((hM x).2 hL)
                rw [hzero] at hlt_q
                exact decide_eq_false (by linarith)

/-- **Flagship Theorem 1 — Rackoff (1982) Oracle `A` (`rack82_oracle_P_eq_RP_ne_NP`):**
There exists an explicit oracle `A` such that `P^A = RP^A ⊊ NP^A` (every language in `RP^A` lies in
`P^A`, yet there exists a language in `NP^A \ P^A`). -/
theorem rack82_oracle_P_eq_RP_ne_NP :
    ∃ A : Oracle,
      (∀ L : Lang, InPRel A L ↔ InRPRel A L) ∧
      ∃ L : Lang, InNPRel A L ∧ ¬ InPRel A L :=
  ⟨oracleA, rack82_oracleA_P_eq_RP,
    diagTestLang oracleA, rack82_oracleA_testLang_in_NP, rack82_oracleA_testLang_not_in_P⟩

/-! ## Section 3: Flagship Theorem 2 — Rackoff Oracle `B` (`P^B ⊊ RP^B = NP^B`) -/

/-- Super-exponential odd diagonalization schedule `diagLenB k` for Rackoff Oracle `B`:
each `diagLenB k` is odd, satisfies `D_k.timeBound.eval (diagLenB k) < diagLenB (k + 1)`, and
satisfies `2 * D_k.timeBound.eval (diagLenB k) + 2 < 2 ^ (diagLenB k / 2)`. -/
def diagLenB : Nat → Nat
  | 0 => expDomOdd (enumDetOracleMach 0).timeBound 3
  | k + 1 =>
      let prev := diagLenB k
      let prevMax := max prev ((enumDetOracleMach k).timeBound.eval prev)
      expDomOdd (enumDetOracleMach (k + 1)).timeBound prevMax

/-- Every `diagLenB k` is strictly odd (`% 2 = 1`). -/
theorem diagLenB_odd (k : Nat) : diagLenB k % 2 = 1 := by
  cases k <;> exact expDomOdd_odd _ _

/-- `diagLenB` is strictly increasing. -/
theorem diagLenB_strictMono : StrictMono diagLenB := by
  apply strictMono_nat_of_lt_succ
  intro k
  dsimp only [diagLenB]
  have hlt := minN_lt_expDomOdd (enumDetOracleMach (k + 1)).timeBound
    (max (diagLenB k) ((enumDetOracleMach k).timeBound.eval (diagLenB k)))
  have hle : diagLenB k ≤ max (diagLenB k) ((enumDetOracleMach k).timeBound.eval (diagLenB k)) :=
    Nat.le_max_left _ _
  omega

/-- Every query of `enumDetOracleMach k` on `1^{diagLenB k}` has length `< diagLenB (k + 1)`. -/
theorem diagLenB_gt_prev_time (k : Nat) :
    (enumDetOracleMach k).timeBound.eval (diagLenB k) < diagLenB (k + 1) := by
  dsimp only [diagLenB]
  have hlt := minN_lt_expDomOdd (enumDetOracleMach (k + 1)).timeBound
    (max (diagLenB k) ((enumDetOracleMach k).timeBound.eval (diagLenB k)))
  have hle : (enumDetOracleMach k).timeBound.eval (diagLenB k) ≤
      max (diagLenB k) ((enumDetOracleMach k).timeBound.eval (diagLenB k)) :=
    Nat.le_max_right _ _
  omega

/-- Base unfolding lemma for `diagLenB 0` preventing premature exponent evaluation. -/
private theorem diagLenB_zero : diagLenB 0 = expDomOdd (enumDetOracleMach 0).timeBound 3 := rfl

/-- Half-exponent dominance at `diagLenB k`:
`2 * D_k.timeBound.eval (diagLenB k) + 2 < 2 ^ (diagLenB k / 2)`. -/
theorem diagLenB_dom_half (k : Nat) :
    2 * (enumDetOracleMach k).timeBound.eval (diagLenB k) + 2 < 2 ^ (diagLenB k / 2) := by
  cases k with
  | zero =>
      rw [diagLenB_zero]
      exact two_mul_eval_lt_two_pow_half_expDomOdd (enumDetOracleMach 0).timeBound 3
  | succ k =>
      dsimp only [diagLenB]
      exact two_mul_eval_lt_two_pow_half_expDomOdd _ _

/-- Full-exponent dominance at `diagLenB k`:
`2 * D_k.timeBound.eval (diagLenB k) + 2 < 2 ^ (diagLenB k)`. -/
theorem diagLenB_dom (k : Nat) :
    2 * (enumDetOracleMach k).timeBound.eval (diagLenB k) + 2 < 2 ^ diagLenB k := by
  cases k with
  | zero =>
      rw [diagLenB_zero]
      exact two_mul_eval_lt_two_pow_expDomOdd (enumDetOracleMach 0).timeBound 3
  | succ k =>
      dsimp only [diagLenB]
      exact two_mul_eval_lt_two_pow_expDomOdd _ _

/-- `k < diagLenB k` for all `k`. -/
theorem lt_diagLenB (k : Nat) : k < diagLenB k := by
  induction k with
  | zero =>
      rw [diagLenB_zero]
      have h := minN_lt_expDomOdd (enumDetOracleMach 0).timeBound 3
      omega
  | succ k ih =>
      have h : diagLenB k < diagLenB (k + 1) := diagLenB_strictMono (Nat.lt_succ_self k)
      omega

/-- Find the unique stage index `k` if `ℓ = diagLenB k`. -/
def findDiagStageB (ℓ : Nat) : Option Nat :=
  (List.range (ℓ + 1)).find? fun k => decide (diagLenB k = ℓ)

/-- `findDiagStageB (diagLenB k) = some k`. -/
theorem findDiagStageB_diagLenB (k : Nat) : findDiagStageB (diagLenB k) = some k := by
  unfold findDiagStageB
  cases h : (List.range (diagLenB k + 1)).find? (fun j => decide (diagLenB j = diagLenB k)) with
  | none =>
      have hmem : k ∈ List.range (diagLenB k + 1) :=
        List.mem_range.mpr (Nat.lt_succ_of_lt (lt_diagLenB k))
      have hfalse := List.find?_eq_none.mp h k hmem
      simp at hfalse
  | some j =>
      have hj := List.find?_some h
      simp only [decide_eq_true_eq] at hj
      exact congrArg some (diagLenB_strictMono.injective hj)

/-- If `findDiagStageB ℓ = some k`, then `diagLenB k = ℓ`. -/
theorem diagLenB_of_findDiagStageB {ℓ k : Nat} (h : findDiagStageB ℓ = some k) :
    diagLenB k = ℓ := by
  unfold findDiagStageB at h
  simpa using List.find?_some h

/-- Largest diagonalization stage `k` strictly below `ℓ`, i.e., `diagLenB k < ℓ < diagLenB (k + 1)`. -/
def prevDiagStageB (ℓ : Nat) : Option Nat :=
  (List.range ℓ).reverse.find? fun k => decide (diagLenB k < ℓ)

/-- If `diagLenB k < ℓ < diagLenB (k + 1)`, then `prevDiagStageB ℓ = some k`. -/
theorem prevDiagStageB_between {k ℓ : Nat} (h1 : diagLenB k < ℓ) (h2 : ℓ < diagLenB (k + 1)) :
    prevDiagStageB ℓ = some k := by
  unfold prevDiagStageB
  cases hf : (List.range ℓ).reverse.find? (fun j => decide (diagLenB j < ℓ)) with
  | none =>
      have hmem : k ∈ (List.range ℓ).reverse :=
        List.mem_reverse.mpr (List.mem_range.mpr (lt_trans (lt_diagLenB k) h1))
      have hfalse := List.find?_eq_none.mp hf k hmem
      simp [h1] at hfalse
  | some j =>
      have hj : diagLenB j < ℓ := by simpa using List.find?_some hf
      have hj_le_k : j ≤ k := by
        by_contra hgt
        have hle : diagLenB (k + 1) ≤ diagLenB j :=
          diagLenB_strictMono.monotone (Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt))
        omega
      have hk_le_j : k ≤ j := by
        by_contra hlt
        have hj_lt_k : j < k := Nat.lt_of_not_ge hlt
        have hfind := List.find?_eq_some_iff_append.mp hf
        rcases hfind with ⟨_, l1, l2, hrev, hnone⟩
        have hk_mem : k ∈ l1 ++ j :: l2 := by
          rw [← hrev]
          exact List.mem_reverse.mpr (List.mem_range.mpr (lt_trans (lt_diagLenB k) h1))
        -- Since `(List.range ℓ).reverse` is strictly decreasing, `k > j` must appear in `l1`!
        have hsorted : (l1 ++ j :: l2).Pairwise (· > ·) := by
          rw [← hrev]
          have hinc : (List.range ℓ).Pairwise (· < ·) := List.pairwise_lt_range
          exact List.pairwise_reverse.mpr hinc
        have hk_in_l1 : k ∈ l1 := by
          rcases List.mem_append.mp hk_mem with hl1 | hl2
          · exact hl1
          · rcases List.mem_cons.mp hl2 with rfl | htail
            · omega
            · have hpair := (List.pairwise_append.mp hsorted).2.1
              have hjgt := (List.pairwise_cons.mp hpair).1 k htail
              omega
        have hfalse := hnone k hk_in_l1
        simp [h1] at hfalse
      exact congrArg some (by omega)

/-- If `prevDiagStageB ℓ = some k`, then `diagLenB k < ℓ`. -/
theorem diagLenB_lt_of_prevDiagStageB {ℓ k : Nat} (h : prevDiagStageB ℓ = some k) :
    diagLenB k < ℓ := by
  unfold prevDiagStageB at h
  simpa using List.find?_some h

/-- Truncate an oracle to lengths strictly below `bound` (returning `false` at lengths `≥ bound`). -/
def truncOracle (O : Oracle) (bound : Nat) : Oracle :=
  fun q => if q.length < bound then O q else false

/-- Base prefix for canonical `NP`-to-`RP` coding in `oracleB`, tagged with `[false, false]`. -/
def npCodeBase (i : Nat) (x : Word) : Word :=
  false :: false :: pairWord (unaryWord i) (pairWord x [])

/-- Half-length `p = nextPow2 (|npCodeBase i x| + M_i.timeBound.eval |x| + 1)` of an `NP` coding
block in `oracleB` (total word length is `2 * p`, strictly even and `≥ 4`). -/
def npCodeHalfLen (i : Nat) (x : Word) : Nat :=
  nextPow2 ((npCodeBase i x).length + (enumNPOracleMach i).timeBound.eval x.length + 1)

/-- Padded length-`p` prefix of the `NP` coding block for `(i, x)` in `oracleB`. -/
def npCodePrefix (i : Nat) (x : Word) : Word :=
  let b := npCodeBase i x
  let p := npCodeHalfLen i x
  b ++ List.replicate (p - b.length) false

/-- Full length-`2 * p` `NP` coding probe word `npCodePrefix i x ++ r` in `oracleB`. -/
def npCodeWord (i : Nat) (x r : Word) : Word :=
  npCodePrefix i x ++ r

/-- Length and dominance properties of `npCodePrefix i x`. -/
theorem npCodePrefix_props (i : Nat) (x : Word) :
    (npCodePrefix i x).length = npCodeHalfLen i x ∧
    (enumNPOracleMach i).timeBound.eval x.length < npCodeHalfLen i x ∧
    2 ≤ npCodeHalfLen i x := by
  unfold npCodePrefix npCodeHalfLen
  have hlt := lt_nextPow2 ((npCodeBase i x).length +
    (enumNPOracleMach i).timeBound.eval x.length + 1)
  have hbase_ge : 2 ≤ (npCodeBase i x).length := by simp [npCodeBase]
  refine ⟨by simp only [List.length_append, List.length_replicate]; omega, by omega, by omega⟩

/-- Decoding `(i, x)` from `npCodeWord i x r`. -/
theorem decode_npCodeWord (i : Nat) (x r : Word) :
    (npCodeWord i x r).take 2 = [false, false] ∧
    (fstWord ((npCodeWord i x r).drop 2)).length = i ∧
    fstWord (sndWord ((npCodeWord i x r).drop 2)) = x := by
  unfold npCodeWord npCodePrefix npCodeBase pairWord fstWord sndWord
  simp only [List.cons_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
    List.drop_zero, List.append_assoc, decodeSelfDelim_append, List.nil_append, unaryWord_length,
    and_self]

/-- Single-length evaluator for Rackoff Oracle `B`, reading only `O_below` (which is `false` on
all lengths `≥ q.length`). -/
def oracleBEval (O_below : Oracle) (q : Word) : Bool :=
  let ℓ := q.length
  if ℓ = 0 then false
  else if ℓ % 2 = 1 then
    match findDiagStageB ℓ with
    | none => false
    | some k =>
        let D_k := enumDetOracleMach k
        if D_k.eval O_below (unaryWord ℓ) = false then
          decide (q ∉ D_k.trace O_below (unaryWord ℓ))
        else false
  else
    let restraint : List Word :=
      match prevDiagStageB ℓ with
      | none => []
      | some k =>
          (enumDetOracleMach k).trace (truncOracle O_below (diagLenB k)) (unaryWord (diagLenB k))
    if q ∈ restraint then false
    else
      match q with
      | false :: false :: rest =>
          let i := (fstWord rest).length
          let x := fstWord (sndWord rest)
          let p := npCodeHalfLen i x
          if ℓ = 2 * p ∧ q.take p = npCodePrefix i x then
            (enumNPOracleMach i).acceptsBool O_below x
          else false
      | _ => true

/-- Length-stratified construction of Rackoff Oracle `B` (`oracleBBelow ℓ`, ordinary structural
recursion on word length `ℓ`, returning `false` on all words of length `≥ ℓ`). -/
def oracleBBelow : Nat → Oracle
  | 0, _ => false
  | ℓ + 1, q =>
      if q.length < ℓ then oracleBBelow ℓ q
      else if q.length = ℓ then oracleBEval (oracleBBelow ℓ) q
      else false

/-- **Rackoff (1982) Oracle `B` (`oracleB`):**
Simultaneously realizes `P^{oracleB} ⊊ RP^{oracleB} = NP^{oracleB}`. -/
def oracleB (q : Word) : Bool :=
  oracleBBelow (q.length + 1) q

/-- `oracleBBelow ℓ q = false` whenever `ℓ ≤ q.length`. -/
theorem oracleBBelow_false_of_ge : ∀ (ℓ : Nat) (q : Word), ℓ ≤ q.length → oracleBBelow ℓ q = false
  | 0, _, _ => rfl
  | ℓ + 1, q, h => by
      unfold oracleBBelow
      have h1 : ¬(q.length < ℓ) := by omega
      have h2 : q.length ≠ ℓ := by omega
      simp [h1, h2]

/-- Prefix stability: `oracleBBelow ℓ` agrees with `oracleB` on all words of length `< ℓ`. -/
theorem oracleBBelow_agrees : ∀ (ℓ : Nat) (q : Word), q.length < ℓ → oracleBBelow ℓ q = oracleB q
  | 0, _, h => by omega
  | ℓ + 1, q, h => by
      by_cases hlt : q.length < ℓ
      · unfold oracleBBelow
        simp only [hlt, ↓reduceIte]
        exact oracleBBelow_agrees ℓ q hlt
      · have heq : q.length = ℓ := by omega
        subst heq; rfl

/-- `truncOracle (oracleBBelow ℓ) m = oracleBBelow m` whenever `m ≤ ℓ`. -/
theorem truncOracle_oracleBBelow {m ℓ : Nat} (hle : m ≤ ℓ) :
    truncOracle (oracleBBelow ℓ) m = oracleBBelow m := by
  funext q
  unfold truncOracle
  split_ifs with hlt
  · rw [oracleBBelow_agrees ℓ q (lt_of_lt_of_le hlt hle), oracleBBelow_agrees m q hlt]
  · exact (oracleBBelow_false_of_ge m q (Nat.le_of_not_lt hlt)).symm

/-- Active restraint trace at even length `ℓ` in `oracleB`. -/
def restraintListB (ℓ : Nat) : List Word :=
  match prevDiagStageB ℓ with
  | none => []
  | some k =>
      (enumDetOracleMach k).trace (oracleBBelow (diagLenB k)) (unaryWord (diagLenB k))

/-- At any even length `ℓ = 2 * p`, `|restraintListB ℓ| < 2 ^ (p - 1)`. -/
theorem restraintListB_length_lt {p : Nat} (hp : 1 ≤ p) :
    (restraintListB (2 * p)).length < 2 ^ (p - 1) := by
  unfold restraintListB
  cases hprev : prevDiagStageB (2 * p) with
  | none => simp
  | some k =>
      have hlt : diagLenB k < 2 * p := diagLenB_lt_of_prevDiagStageB hprev
      have hodd : diagLenB k % 2 = 1 := diagLenB_odd k
      have hhalf_le : diagLenB k / 2 ≤ p - 1 := by omega
      have htr_le : ((enumDetOracleMach k).trace (oracleBBelow (diagLenB k))
          (unaryWord (diagLenB k))).length ≤ (enumDetOracleMach k).timeBound.eval (diagLenB k) := by
        simpa [unaryWord_length] using
          (enumDetOracleMach k).trace_length_le (oracleBBelow (diagLenB k)) (unaryWord (diagLenB k))
      have hdom := diagLenB_dom_half k
      have hpow : 2 ^ (diagLenB k / 2) ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) hhalf_le
      have htr_lt_half : ((enumDetOracleMach k).trace (oracleBBelow (diagLenB k))
          (unaryWord (diagLenB k))).length < 2 ^ (diagLenB k / 2) := by omega
      exact lt_of_lt_of_le htr_lt_half hpow

/-- Exact evaluation of `oracleB` on any `NP` coding probe `npCodeWord i x r` (`r.length = p`). -/
theorem oracleB_npCodeWord (i : Nat) (x r : Word) (hr : r.length = npCodeHalfLen i x) :
    oracleB (npCodeWord i x r) =
      if npCodeWord i x r ∈ restraintListB (2 * npCodeHalfLen i x) then false
      else (enumNPOracleMach i).acceptsBool oracleB x := by
  obtain ⟨hp_len, hT_lt_p, hp_ge2⟩ := npCodePrefix_props i x
  set p := npCodeHalfLen i x
  have hlen : (npCodeWord i x r).length = 2 * p := by
    unfold npCodeWord; rw [List.length_append, hp_len, hr]; omega
  have hne0 : 2 * p ≠ 0 := by omega
  have hmod : (2 * p) % 2 ≠ 1 := by omega
  have htake : (npCodeWord i x r).take p = npCodePrefix i x := by
    unfold npCodeWord; exact List.take_left' hp_len
  have hpref_cons : ∃ rest : Word, npCodeWord i x r = false :: false :: rest ∧
      (fstWord rest).length = i ∧ fstWord (sndWord rest) = x := by
    obtain ⟨ht2, hi, hx⟩ := decode_npCodeWord i x r
    cases hq : npCodeWord i x r with
    | nil => simp [hq] at ht2
    | cons a l1 =>
        cases l1 with
        | nil => simp [hq] at ht2
        | cons b rest =>
            simp only [hq, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at ht2
            rcases ht2 with ⟨rfl, rfl⟩
            simp only [hq, List.drop_succ_cons, List.drop_zero] at hi hx
            exact ⟨rest, rfl, hi, hx⟩
  obtain ⟨rest, hcons, hrest_i, hrest_x⟩ := hpref_cons
  have hrestr_eq :
      (match prevDiagStageB (2 * p) with
       | none => []
       | some k => (enumDetOracleMach k).trace
           (truncOracle (oracleBBelow (2 * p)) (diagLenB k)) (unaryWord (diagLenB k))) =
      restraintListB (2 * p) := by
    unfold restraintListB
    cases hprev : prevDiagStageB (2 * p) with
    | none => rfl
    | some k =>
        have hlt : diagLenB k < 2 * p := diagLenB_lt_of_prevDiagStageB hprev
        dsimp only
        rw [truncOracle_oracleBBelow (le_of_lt hlt)]
  have hacc_eq : (enumNPOracleMach i).acceptsBool (oracleBBelow (2 * p)) x =
      (enumNPOracleMach i).acceptsBool oracleB x := by
    apply Bool.eq_iff_iff.mpr
    rw [NPOracleMach.acceptsBool_iff, NPOracleMach.acceptsBool_iff]
    apply NPOracleMach.accepts_congr_of_agree_le
    intro q hq
    exact oracleBBelow_agrees (2 * p) q (by omega)
  have hevalB : oracleB (npCodeWord i x r) = oracleBEval (oracleBBelow (2 * p)) (npCodeWord i x r) := by
    unfold oracleB oracleBBelow
    simp only [lt_irrefl, ↓reduceIte, hlen]
  rw [hevalB]
  unfold oracleBEval
  simp only [hlen, hne0, ↓reduceIte, hmod, hrestr_eq]
  split_ifs with hmem
  · rfl
  · conv_lhs => rw [hcons]
    dsimp only
    rw [hrest_i, hrest_x, ← hcons]
    change (if 2 * p = 2 * p ∧ (npCodeWord i x r).take p = npCodePrefix i x
      then (enumNPOracleMach i).acceptsBool (oracleBBelow (2 * p)) x else false) = _
    simp only [htake, and_self, ↓reduceIte, hacc_eq]

/-- Single-query `ProbOracleMach` simulating `enumNPOracleMach i` under `oracleB` in `RP^{oracleB}`. -/
def npToRPMach (i : Nat) : ProbOracleMach :=
  let M := enumNPOracleMach i
  let baseExpr : WordExpr :=
    .append (.constW [false, false])
      (.pairE (.constW (unaryWord i)) (.pairE .varX (.constW [])))
  let baseLenBound : PolyBound :=
    (PolyBound.linear 2 (2 * i + 10)).add M.timeBound
  let halfBound : PolyBound := (baseLenBound.scale 2).addConst 4
  { prog := .query (.append (.padNextPow2 baseExpr M.timeBound)
      (.takeNextPow2 baseExpr M.timeBound .varAux))
    timeBound := (halfBound.scale 2).addConst 2
    coinBound := halfBound }

/-- **`NP^{oracleB} ⊆ RP^{oracleB}` (hence `RP^{oracleB} = NP^{oracleB}`) (`rack82_oracleB_RP_eq_NP`).** -/
theorem rack82_oracleB_RP_eq_NP :
    ∀ L : Lang, InRPRel oracleB L ↔ InNPRel oracleB L := by
  intro L
  refine ⟨inRPRel_subset_inNPRel, fun hNP => ?_⟩
  obtain ⟨M, hM⟩ := hNP
  obtain ⟨i, hi⟩ := enumNPOracleMach_surj M
  subst hi
  refine ⟨npToRPMach i, fun x => ?_⟩
  set p := npCodeHalfLen i x
  obtain ⟨hp_len, _, hp_ge2⟩ := npCodePrefix_props i x
  have hp_le_coin : p ≤ (npToRPMach i).coinBound.eval x.length := by
    unfold npToRPMach p npCodeHalfLen npCodeBase
    have hnp_le := nextPow2_le ((false :: false :: pairWord (unaryWord i) (pairWord x [])).length +
      (enumNPOracleMach i).timeBound.eval x.length + 1)
    have hblen : (false :: false :: pairWord (unaryWord i) (pairWord x [])).length =
        2 * i + 2 * x.length + 6 := by
      simp [pairWord_length, unaryWord_length]; omega
    have hadd := (PolyBound.linear 2 (2 * i + 10)).le_eval_add (enumNPOracleMach i).timeBound x.length
    simp only [PolyBound.eval_addConst, PolyBound.eval_scale, PolyBound.eval_linear] at hadd ⊢
    omega
  have h2p_le_time : 2 * p ≤ (npToRPMach i).timeBound.eval x.length := by
    have h1 : (npToRPMach i).timeBound.eval x.length =
        2 * (npToRPMach i).coinBound.eval x.length + 2 := by
      simp [npToRPMach, PolyBound.eval_addConst, PolyBound.eval_scale]
    omega
  have heval_r : ∀ r : Fin (2 ^ ((npToRPMach i).coinBound.eval x.length)),
      (npToRPMach i).evalAt oracleB x r =
        oracleB (npCodeWord i x (finToWord p (truncCoins hp_le_coin r))) := by
    intro r
    have hbase : evalWordExpr x (finToWord ((npToRPMach i).coinBound.eval x.length) r) 0
        (.append (.constW [false, false])
          (.pairE (.constW (unaryWord i)) (.pairE .varX (.constW [])))) = npCodeBase i x := by
      simp [evalWordExpr, npCodeBase]
    have hpad : evalWordExpr x (finToWord ((npToRPMach i).coinBound.eval x.length) r) 0
        (.padNextPow2 (.append (.constW [false, false])
          (.pairE (.constW (unaryWord i)) (.pairE .varX (.constW []))))
          (enumNPOracleMach i).timeBound) = npCodePrefix i x := by
      unfold evalWordExpr
      dsimp only
      rw [hbase]
      rfl
    have htake : evalWordExpr x (finToWord ((npToRPMach i).coinBound.eval x.length) r) 0
        (.takeNextPow2 (.append (.constW [false, false])
          (.pairE (.constW (unaryWord i)) (.pairE .varX (.constW []))))
          (enumNPOracleMach i).timeBound .varAux) = finToWord p (truncCoins hp_le_coin r) := by
      unfold evalWordExpr
      dsimp only
      rw [hbase]
      exact take_finToWord_eq_truncCoins hp_le_coin r
    have hq_len : (npCodeWord i x (finToWord p (truncCoins hp_le_coin r))).length ≤
        (npToRPMach i).timeBound.eval x.length := by
      unfold npCodeWord; rw [List.length_append, hp_len, finToWord_length]; omega
    have ht_pos : 1 ≤ (npToRPMach i).timeBound.eval x.length := by omega
    cases ht : (npToRPMach i).timeBound.eval x.length with
    | zero => omega
    | succ t' =>
        have hq_le' : (npCodeWord i x (finToWord p (truncCoins hp_le_coin r))).length ≤ t' + 1 := by
          omega
        have hstep : ∀ (e : WordExpr),
            evalWordExpr x (finToWord ((npToRPMach i).coinBound.eval x.length) r) 0 e =
              npCodeWord i x (finToWord p (truncCoins hp_le_coin r)) →
            (evalProg oracleB (t' + 1) x (finToWord ((npToRPMach i).coinBound.eval x.length) r) 0
              (.query e) (t' + 1)).1 =
              oracleB (npCodeWord i x (finToWord p (truncCoins hp_le_coin r))) := by
          intro e he
          simp only [evalProg, he, hq_le', ↓reduceIte]
        unfold ProbOracleMach.evalAt
        rw [ht]
        apply hstep
        unfold evalWordExpr
        rw [hpad, htake]
        rfl
  constructor
  · intro hx
    have hacc_true : (enumNPOracleMach i).acceptsBool oracleB x = true :=
      ((enumNPOracleMach i).acceptsBool_iff oracleB x).mpr ((hM x).mp hx)
    let P : Fin (2 ^ p) → Bool := fun u => oracleB (npCodeWord i x (finToWord p u))
    have hprob_eq : (npToRPMach i).accProb oracleB x =
        ((Finset.univ.filter fun u : Fin (2 ^ p) => P u = true).card : ℚ) / (2 ^ p : ℚ) := by
      rw [← prob_truncCoins hp_le_coin P]
      unfold ProbOracleMach.accProb ProbOracleMach.accCount
      apply congrArg (fun c : Nat => (c : ℚ) / (2 ^ ((npToRPMach i).coinBound.eval x.length) : ℚ))
      apply congrArg Finset.card
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, heval_r r]
    rw [hprob_eq]
    let Bad : Finset (Fin (2 ^ p)) :=
      Finset.univ.filter fun u => npCodeWord i x (finToWord p u) ∈ restraintListB (2 * p)
    have hBad_le : Bad.card ≤ (restraintListB (2 * p)).length := by
      have hinj : Function.Injective (fun u : Fin (2 ^ p) => npCodeWord i x (finToWord p u)) := by
        intro u₁ u₂ heq
        unfold npCodeWord at heq
        exact finToWord_injective (List.append_cancel_left heq)
      have hcard_img := (Finset.card_image_of_injective Bad hinj).symm
      have hsub : Bad.image (fun u => npCodeWord i x (finToWord p u)) ⊆
          (restraintListB (2 * p)).toFinset := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
      calc Bad.card = (Bad.image _).card := hcard_img
        _ ≤ (restraintListB (2 * p)).toFinset.card := Finset.card_le_card hsub
        _ ≤ (restraintListB (2 * p)).length := List.toFinset_card_le _
    have hGood_ge : 2 ^ p - Bad.card ≤ (Finset.univ.filter fun u : Fin (2 ^ p) => P u = true).card := by
      have hsub : (Finset.univ \ Bad) ⊆ Finset.univ.filter fun u : Fin (2 ^ p) => P u = true := by
        intro u hu
        have hnot : npCodeWord i x (finToWord p u) ∉ restraintListB (2 * npCodeHalfLen i x) := by
          intro hmem
          exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hmem⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
        rw [oracleB_npCodeWord i x (finToWord p u) (finToWord_length p u)]
        simp [hnot, hacc_true]
      have hsdiff : (Finset.univ \ Bad).card = 2 ^ p - Bad.card := by
        have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (2 ^ p))) Bad
        simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
        omega
      rw [← hsdiff]
      exact Finset.card_le_card hsub
    have hBad_lt : Bad.card < 2 ^ (p - 1) := lt_of_le_of_lt hBad_le (restraintListB_length_lt (by omega))
    have h2p_eq : 2 ^ p = 2 * 2 ^ (p - 1) := by
      cases hp : p with
      | zero => omega
      | succ m => simp only [Nat.succ_sub_one]; rw [Nat.pow_succ, Nat.mul_comm]
    have hcard_half : 2 ^ p ≤ 2 * (Finset.univ.filter fun u : Fin (2 ^ p) => P u = true).card := by
      omega
    have h2p_pos : (0 : ℚ) < (2 ^ p : ℚ) := by positivity
    rw [div_le_div_iff₀ (by norm_num) h2p_pos]
    have hq : (2 ^ p : ℚ) ≤ 2 * ((Finset.univ.filter fun u : Fin (2 ^ p) => P u = true).card : ℚ) := by
      exact_mod_cast hcard_half
    linarith
  · intro hx r
    have hacc_false : (enumNPOracleMach i).acceptsBool oracleB x = false := by
      rw [Bool.eq_false_iff]
      intro ht
      have hL := (hM x).mpr (((enumNPOracleMach i).acceptsBool_iff oracleB x).mp ht)
      rw [hx] at hL; cases hL
    rw [heval_r r, oracleB_npCodeWord i x _ (finToWord_length p _)]
    split_ifs <;> simp [hacc_false]

/-- One-query uniform-sampling `ProbOracleMach` deciding `diagTestLang oracleB` in `RP^{oracleB}`. -/
def diagTestRPMach : ProbOracleMach where
  prog := .andP .isUnaryX (.query .varAux)
  timeBound := PolyBound.linear 1 1
  coinBound := PolyBound.id

/-- **`diagTestLang oracleB ∈ RP^{oracleB}` (`rack82_oracleB_testLang_in_RP`):**
At every word length `n`, `oracleB ∩ {0, 1}^n` is either empty or has cardinality `≥ 2 ^ (n - 1)`,
so a single uniform random sample achieves acceptance probability `≥ 1/2` on `true` and `0` on `false`. -/
theorem rack82_oracleB_testLang_in_RP : InRPRel oracleB (diagTestLang oracleB) := by
  refine ⟨diagTestRPMach, fun x => ?_⟩
  have hid : diagTestRPMach.coinBound.eval x.length = x.length := PolyBound.eval_id x.length
  have heval_r : ∀ r : Fin (2 ^ (diagTestRPMach.coinBound.eval x.length)),
      diagTestRPMach.evalAt oracleB x r =
        (isUnary x && oracleB (finToWord x.length (r.cast (by rw [hid])))) := by
    intro r
    have hcast : finToWord (diagTestRPMach.coinBound.eval x.length) r =
        finToWord x.length (r.cast (by rw [hid])) := (finToWord_cast hid r).symm
    have hlen : (finToWord x.length (r.cast (by rw [hid]))).length ≤ 1 * x.length + 1 := by
      rw [finToWord_length]; omega
    unfold ProbOracleMach.evalAt
    have htime : diagTestRPMach.timeBound.eval x.length = 1 * x.length + 1 :=
      PolyBound.eval_linear 1 1 x.length
    have hprog : diagTestRPMach.prog = .andP .isUnaryX (.query .varAux) := rfl
    rw [htime, hprog, hcast]
    simp only [evalProg, evalWordExpr, hlen, ↓reduceIte]
  constructor
  · intro hx
    set n := x.length
    unfold diagTestLang at hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨hu, ⟨w0, hw0⟩⟩ := hx
    rw [diagTestRPMach.accProb_ge_half_iff oracleB x]
    unfold ProbOracleMach.accCount
    have hacc_eq : (Finset.univ.filter fun r : Fin (2 ^ (diagTestRPMach.coinBound.eval x.length)) =>
        diagTestRPMach.evalAt oracleB x r = true).card =
        (Finset.univ.filter fun r : Fin (2 ^ n) =>
          oracleB (finToWord n r) = true).card := by
      refine Finset.card_bij (fun r _ => r.cast (by rw [hid])) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_r r, hu, Bool.true_and] at hr ⊢
        exact hr
      · intro r₁ _ r₂ _ heq; ext; simpa using congrArg Fin.val heq
      · intro r hr
        refine ⟨r.cast (by rw [hid]), ?_, by ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval_r, hu, Bool.true_and] at hr ⊢
        simpa using hr
    rw [hacc_eq, hid]
    have hw0' : oracleB (finToWord n w0) = true := hw0
    have hn_ne0 : n ≠ 0 := by
      intro h0
      have hlen0 : (finToWord n w0).length = 0 := by simp [h0]
      unfold oracleB oracleBBelow oracleBEval at hw0'
      simp [hlen0] at hw0'
    by_cases hodd : n % 2 = 1
    · cases hst : findDiagStageB n with
      | none =>
          exfalso
          have hlen_w0 : (finToWord n w0).length = n := finToWord_length n w0
          unfold oracleB oracleBBelow oracleBEval at hw0'
          simp [hlen_w0, hn_ne0, hodd, hst] at hw0'
      | some k =>
          have hDk_false : (enumDetOracleMach k).eval (oracleBBelow n) (unaryWord n) = false := by
            by_contra hne
            have ht : (enumDetOracleMach k).eval (oracleBBelow n) (unaryWord n) = true := by
              cases h : (enumDetOracleMach k).eval (oracleBBelow n) (unaryWord n) <;> simp_all
            have hlen_w0 : (finToWord n w0).length = n := finToWord_length n w0
            unfold oracleB oracleBBelow oracleBEval at hw0'
            simp [hlen_w0, hn_ne0, hodd, hst, ht] at hw0'
          let tr := (enumDetOracleMach k).trace (oracleBBelow n) (unaryWord n)
          let Bad : Finset (Fin (2 ^ n)) := Finset.univ.filter fun r => finToWord n r ∈ tr
          have hBad_le : Bad.card ≤ tr.length := by
            have hcard_img := (Finset.card_image_of_injective Bad
              (fun _ _ h => finToWord_injective h)).symm
            have hsub : Bad.image (finToWord n) ⊆ tr.toFinset := by
              intro q hq; rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
              exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
            calc Bad.card = (Bad.image (finToWord n)).card := hcard_img
              _ ≤ tr.toFinset.card := Finset.card_le_card hsub
              _ ≤ tr.length := List.toFinset_card_le _
          have htr_le : tr.length ≤ (enumDetOracleMach k).timeBound.eval n := by
            simpa [tr, unaryWord_length] using
              (enumDetOracleMach k).trace_length_le (oracleBBelow n) (unaryWord n)
          have hdom : 2 * (enumDetOracleMach k).timeBound.eval n + 2 < 2 ^ n := by
            have heq := diagLenB_of_findDiagStageB hst
            rw [← heq]; exact diagLenB_dom k
          have hsub : (Finset.univ \ Bad) ⊆
              Finset.univ.filter fun r : Fin (2 ^ n) => oracleB (finToWord n r) = true := by
            intro r hr
            have hnot : finToWord n r ∉ tr := fun hmem =>
              (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            unfold oracleB oracleBBelow oracleBEval
            simp [finToWord_length, hn_ne0, hodd, hst, hDk_false, tr, hnot]
          have hsdiff : (Finset.univ \ Bad).card = 2 ^ n - Bad.card := by
            have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (2 ^ n))) Bad
            simp only [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at h1
            omega
          have hcard_ge := Finset.card_le_card hsub
          omega
    · -- Even length `n = 2 * p ≥ 2`: at least `3 * 2^(n - 2)` words do not start with `[false, false]`,
      -- and at most `|restraintListB n| < 2^(p - 1) ≤ 2^(n - 2)` are restrained!
      set p := n / 2
      have hn_eq : n = 2 * p := by omega
      have hp_ge1 : 1 ≤ p := by omega
      let NonFF : Finset (Fin (2 ^ n)) :=
        Finset.univ.filter fun r => (finToWord n r).take 2 ≠ [false, false]
      let Bad : Finset (Fin (2 ^ n)) :=
        Finset.univ.filter fun r => finToWord n r ∈ restraintListB n
      have hNonFF_card : NonFF.card = 3 * 2 ^ (n - 2) := by
        have h2le : 2 ≤ n := by omega
        have hcomp : (Finset.univ.filter fun r : Fin (2 ^ n) =>
            (finToWord n r).take 2 = [false, false]).card + NonFF.card = 2 ^ n := by
          have hdisj : Disjoint
              (Finset.univ.filter fun r : Fin (2 ^ n) => (finToWord n r).take 2 = [false, false])
              NonFF := by
            rw [Finset.disjoint_left]; intro r h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          rw [← Finset.card_union_of_disjoint hdisj]
          have hunion : (Finset.univ.filter fun r : Fin (2 ^ n) =>
              (finToWord n r).take 2 = [false, false]) ∪ NonFF = Finset.univ := by
            ext r; simp only [NonFF, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            exact iff_true_intro (em _)
          rw [hunion, Finset.card_univ, Fintype.card_fin]
        have hFF_card : (Finset.univ.filter fun r : Fin (2 ^ n) =>
            (finToWord n r).take 2 = [false, false]).card = 2 ^ (n - 2) := by
          let P0 : Fin (2 ^ 2) → Bool := fun u => decide (finToWord 2 u = [false, false])
          have htr := card_filter_truncCoins h2le P0
          have heq_f : (Finset.univ.filter fun r : Fin (2 ^ n) =>
              (finToWord n r).take 2 = [false, false]) =
              (Finset.univ.filter fun r : Fin (2 ^ n) => P0 (truncCoins h2le r) = true) := by
            ext r; simp [P0, take_finToWord_eq_truncCoins h2le r]
          have hP0_card : (Finset.univ.filter fun u : Fin (2 ^ 2) => P0 u = true).card = 1 := by
            decide
          rw [heq_f, htr, hP0_card, Nat.one_mul]
        have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
          have hs : n = (n - 2) + 2 := by omega
          conv_lhs => rw [hs, Nat.pow_add]
          ring
        omega
      have hBad_le : Bad.card ≤ (restraintListB n).length := by
        have hcard_img := (Finset.card_image_of_injective Bad
          (fun _ _ h => finToWord_injective h)).symm
        have hsub : Bad.image (finToWord n) ⊆ (restraintListB n).toFinset := by
          intro q hq; rcases Finset.mem_image.mp hq with ⟨u, hu, rfl⟩
          exact List.mem_toFinset.mpr (Finset.mem_filter.mp hu).2
        calc Bad.card = (Bad.image (finToWord n)).card := hcard_img
          _ ≤ (restraintListB n).toFinset.card := Finset.card_le_card hsub
          _ ≤ (restraintListB n).length := List.toFinset_card_le _
      have hBad_lt : Bad.card < 2 ^ (n - 2) := by
        have h1 : (restraintListB n).length < 2 ^ (p - 1) := by
          rw [hn_eq]; exact restraintListB_length_lt hp_ge1
        have h2 : 2 ^ (p - 1) ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hrestr_eq :
          (match prevDiagStageB n with
           | none => []
           | some k => (enumDetOracleMach k).trace
               (truncOracle (oracleBBelow n) (diagLenB k)) (unaryWord (diagLenB k))) =
          restraintListB n := by
        unfold restraintListB
        cases hprev : prevDiagStageB n with
        | none => rfl
        | some k =>
            have hlt := diagLenB_lt_of_prevDiagStageB hprev
            dsimp only
            rw [truncOracle_oracleBBelow (le_of_lt hlt)]
      have hsub : (NonFF \ Bad) ⊆
          Finset.univ.filter fun r : Fin (2 ^ n) => oracleB (finToWord n r) = true := by
        intro r hr
        have hnonff : (finToWord n r).take 2 ≠ [false, false] :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).2
        have hnotbad : finToWord n r ∉ restraintListB n := fun hmem =>
          (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hmem⟩)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        unfold oracleB oracleBBelow oracleBEval
        simp only [lt_irrefl, ↓reduceIte, finToWord_length, hn_ne0, hodd, hrestr_eq, hnotbad]
        cases hw : finToWord n r with
        | nil => rfl
        | cons a l1 =>
            cases a with
            | true => rfl
            | false =>
                cases l1 with
                | nil => rfl
                | cons b rest =>
                    cases b with
                    | true => rfl
                    | false => exfalso; apply hnonff; simp [hw]
      have hcard_sdiff : NonFF.card - Bad.card ≤ (NonFF \ Bad).card := by
        have h1 : (NonFF \ Bad).card + (NonFF ∩ Bad).card = NonFF.card :=
          Finset.card_sdiff_add_card_inter NonFF Bad
        have h2 : (NonFF ∩ Bad).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hcard_ge : NonFF.card - Bad.card ≤
          (Finset.univ.filter fun r : Fin (2 ^ n) => oracleB (finToWord n r) = true).card :=
        le_trans hcard_sdiff (Finset.card_le_card hsub)
      have hpow : 2 ^ n = 4 * 2 ^ (n - 2) := by
        have hs : n = (n - 2) + 2 := by omega
        conv_lhs => rw [hs, Nat.pow_add]
        ring
      omega
  · intro hx r
    rw [heval_r r]
    unfold diagTestLang at hx
    cases hu : isUnary x with
    | false => simp
    | true =>
        simp only [hu, Bool.true_and, decide_eq_false_iff_not, not_exists] at hx
        have hfalse : oracleB (finToWord x.length (r.cast (by rw [hid]))) = false :=
          Bool.eq_false_iff.mpr (fun ht => hx (r.cast (by rw [hid])) ht)
        simp [hfalse]

/-- **`diagTestLang oracleB ∉ P^{oracleB}` (`rack82_oracleB_testLang_not_in_P`):**
For every deterministic machine `D_k`, `oracleB` preserves `D_k`'s entire query trace on
`1^{diagLenB k}` (via length-`< diagLenB k` prefix stability plus `restraintListB` on
`(diagLenB k, diagLenB (k + 1))`) while diagonalizing `diagTestLang oracleB (1^{diagLenB k})`. -/
theorem rack82_oracleB_testLang_not_in_P : ¬ InPRel oracleB (diagTestLang oracleB) := by
  rintro ⟨D, hD⟩
  obtain ⟨k, hk⟩ := enumDetOracleMach_surj D
  subst hk
  set n := diagLenB k
  set O_k := oracleBBelow n
  set x := unaryWord n
  have hagree : ∀ q ∈ (enumDetOracleMach k).trace O_k x, O_k q = oracleB q := by
    intro q hq
    have hq_len : q.length ≤ (enumDetOracleMach k).timeBound.eval n := by
      simpa [x, unaryWord_length] using (enumDetOracleMach k).trace_word_length_le O_k x hq
    have hq_lt_next : q.length < diagLenB (k + 1) := lt_of_le_of_lt hq_len (diagLenB_gt_prev_time k)
    by_cases hlt : q.length < n
    · exact oracleBBelow_agrees n q hlt
    · have hge : n ≤ q.length := Nat.le_of_not_lt hlt
      have hOfalse : O_k q = false := oracleBBelow_false_of_ge n q hge
      rw [hOfalse]
      symm
      by_cases heq : q.length = n
      · have hne0 : n ≠ 0 := by have := lt_diagLenB k; omega
        have hodd : n % 2 = 1 := diagLenB_odd k
        have hfind_n : findDiagStageB n = some k := findDiagStageB_diagLenB k
        unfold oracleB oracleBBelow oracleBEval
        simp only [lt_irrefl, ↓reduceIte, heq, hne0, hodd, hfind_n]
        split_ifs
        · exact decide_eq_false (not_not.mpr hq)
        · rfl
      · have hgt : n < q.length := by omega
        have hne0 : q.length ≠ 0 := by omega
        by_cases hodd : q.length % 2 = 1
        · have hfind : findDiagStageB q.length = none := by
            cases hf : findDiagStageB q.length with
            | none => rfl
            | some j =>
                exfalso
                have hj := diagLenB_of_findDiagStageB hf
                have hj_gt : k < j := by
                  by_contra hle
                  have := diagLenB_strictMono.monotone (Nat.le_of_not_lt hle)
                  omega
                have hj_ge : diagLenB (k + 1) ≤ diagLenB j :=
                  diagLenB_strictMono.monotone (Nat.succ_le_of_lt hj_gt)
                omega
          unfold oracleB oracleBBelow oracleBEval
          simp [hne0, hodd, hfind]
        · have hprev : prevDiagStageB q.length = some k := prevDiagStageB_between hgt hq_lt_next
          unfold oracleB oracleBBelow oracleBEval
          simp only [lt_irrefl, ↓reduceIte, hne0, hodd, hprev]
          rw [truncOracle_oracleBBelow (le_of_lt hgt)]
          have hq_mem : q ∈ (enumDetOracleMach k).trace (oracleBBelow n)
              (unaryWord (diagLenB k)) := hq
          simp only [hq_mem, ↓reduceIte]
  have heval_eq : (enumDetOracleMach k).eval O_k x = (enumDetOracleMach k).eval oracleB x :=
    ((enumDetOracleMach k).eval_congr_on_trace O_k oracleB x hagree).1
  have hDx := hD x
  rw [← heval_eq] at hDx
  have hne0 : n ≠ 0 := by have := lt_diagLenB k; omega
  have hodd : n % 2 = 1 := diagLenB_odd k
  have hfind_n : findDiagStageB n = some k := findDiagStageB_diagLenB k
  cases hev : (enumDetOracleMach k).eval O_k x with
  | false =>
      have htr_lt : ((enumDetOracleMach k).trace O_k x).length < 2 ^ n := by
        have h1 := (enumDetOracleMach k).trace_length_le O_k x
        rw [show x.length = n from unaryWord_length n] at h1
        have h2 : 2 * (enumDetOracleMach k).timeBound.eval n + 2 < 2 ^ n := diagLenB_dom k
        omega
      obtain ⟨w0, _, hnot⟩ := firstUnqueriedWord_some htr_lt
      have hL : diagTestLang oracleB x = true := by
        unfold diagTestLang
        simp only [x, isUnary_unaryWord, Bool.true_and, decide_eq_true_eq]
        refine ⟨w0.cast (by rw [unaryWord_length]), ?_⟩
        rw [finToWord_cast (unaryWord_length n).symm w0]
        unfold oracleB oracleBBelow oracleBEval
        simp only [lt_irrefl, ↓reduceIte, finToWord_length, hne0, hodd, hfind_n]
        have hev' : (enumDetOracleMach k).eval (oracleBBelow n) (unaryWord n) = false := hev
        simp only [hev', ↓reduceIte, decide_eq_true_eq]
        exact hnot
      rw [hev, hL] at hDx; cases hDx
  | true =>
      have hL : diagTestLang oracleB x = false := by
        unfold diagTestLang
        simp only [x, isUnary_unaryWord, Bool.true_and, decide_eq_false_iff_not, not_exists]
        intro w hw
        have hlen_w : (finToWord (unaryWord n).length w).length = n := by
          rw [finToWord_length, unaryWord_length]
        unfold oracleB oracleBBelow oracleBEval at hw
        simp only [lt_irrefl, ↓reduceIte, hlen_w, hne0, hodd, hfind_n] at hw
        have hev' : (enumDetOracleMach k).eval (oracleBBelow n) (unaryWord n) = true := hev
        simp [hev'] at hw
      rw [hev, hL] at hDx; cases hDx

/-- **Flagship Theorem 2 — Rackoff (1982) Oracle `B` (`rack82_oracle_P_ne_RP_eq_NP`):**
There exists an explicit oracle `B` such that `P^B ⊊ RP^B = NP^B` (every language in `NP^B` lies in
`RP^B`, yet there exists a language in `RP^B \ P^B`). -/
theorem rack82_oracle_P_ne_RP_eq_NP :
    ∃ B : Oracle,
      (∀ L : Lang, InRPRel B L ↔ InNPRel B L) ∧
      ∃ L : Lang, InRPRel B L ∧ ¬ InPRel B L :=
  ⟨oracleB, rack82_oracleB_RP_eq_NP,
    diagTestLang oracleB, rack82_oracleB_testLang_in_RP, rack82_oracleB_testLang_not_in_P⟩

/-! ## Section 4: Unified Rackoff (1982) Relativization Barrier -/

/-- **Unified Rackoff (1982) Relativization Barrier (`rack82_full_relativization_barrier`):**
Unconditionally exhibits BOTH relativized worlds simultaneously:
1. Oracle `A` with `P^A = RP^A ⊊ NP^A` (`InPRel A = InRPRel A` and `∃ L ∈ NP^A \ P^A`);
2. Oracle `B` with `P^B ⊊ RP^B = NP^B` (`InRPRel B = InNPRel B` and `∃ L ∈ RP^B \ P^B`).
Consequently, neither `P vs. RP` nor `RP vs. NP` can be resolved by any relativizing argument. -/
theorem rack82_full_relativization_barrier :
    (∃ A : Oracle,
      (∀ L : Lang, InPRel A L ↔ InRPRel A L) ∧
      ∃ L : Lang, InNPRel A L ∧ ¬ InPRel A L) ∧
    (∃ B : Oracle,
      (∀ L : Lang, InRPRel B L ↔ InNPRel B L) ∧
      ∃ L : Lang, InRPRel B L ∧ ¬ InPRel B L) :=
  ⟨rack82_oracle_P_eq_RP_ne_NP, rack82_oracle_P_ne_RP_eq_NP⟩

end PNP.Rack82TwoOracleSeparationsCore

