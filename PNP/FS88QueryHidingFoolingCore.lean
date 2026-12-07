/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FS88OracleInteractiveProofCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Query-Mass Double Counting and Single-Point Oracle-Flip Protocol Coupling (Fortnow–Sipser 1988)

This module proves the two central combinatorial and probabilistic lemmas of Lance Fortnow and
Michael Sipser, *"Are there interactive protocols for co-NP languages?"*, *Information Processing
Letters* 28(5):249–251 (August 1988), `doi:10.1016/0020-0190(88)90199-8`.

## Core Results

1. **Query-Hit Probability & Double Counting (`sum_hitProb_le_queryBound`):**
   - For any interactive verifier `V`, prover `P`, oracle `A`, input `x`, and word `w`, define
     `hitProb V P A x w := Pr_c [w ∈ queriedStrings V P A x c]`.
   - Swapping the double sum over `(w ∈ {0,1}^n, c ∈ Fin (2 ^ r(|x|)))` establishes the exact
     integer identity `sum_hitCoins_card_eq` and rational query-mass bound:
     `∑ w ∈ allWordsOfLen n, hitProb V P A x w ≤ V.queryBound x.length`.
2. **Computable Minimum-Hit Selector & Pigeonhole (`findMinHitWord`, `exists_rarely_queried_word`):**
   - `findMinHitWord V P A x n` computably selects a length-`n` word minimizing `hitProb`.
   - Whenever `3 * V.queryBound n < 2 ^ n`, `findMinHitWord` yields an explicit length-`n`
     word `w*` satisfying `hitProb V P A (1^n) w* ≤ V.queryBound n / 2^n < 1/3`.
3. **Single-Point Oracle-Flip Protocol Coupling (`flip_oracle_acceptance_drop_le_hitProb`):**
   - Perturbing `A` at a single word `w*` (`insertOracle A w*` or `flipOracle A w*`) while
     keeping the exact same prover `P` preserves the entire transcript and acceptance bit on
     every coin outcome `c` that never queries `w*`.
   - Hence `|acceptProb V P A' x - acceptProb V P A x| ≤ hitProb V P A x w*`, and in
     particular `acceptProb V P A' x ≥ acceptProb V P A x - hitProb V P A x w*`.
   - **Soundness Refutation (`fooling_refutes_soundness`):** If `acceptProb V P A (1^n) ≥ 2/3`
     and `3 * V.queryBound n < 2 ^ n`, then inserting `w*` into `A` removes `1^n` from
     `CoUnaryLang (insertOracle A w*)` while `P` still forces `V` to accept with probability
     strictly greater than `1/3`.
-/

namespace PNP.FS88

/-! ## Section 1: Query-Hit Coins, Query-Hit Probability, and Double Counting -/

/-- Set of coin outcomes on which verifier `V` (interacting with `P` and `A` on `x`) queries
the specific word `w`. -/
def hitCoins (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x w : Word) :
    Finset (Fin (2 ^ V.coinBits x.length)) :=
  Finset.univ.filter (fun c => w ∈ queriedStrings V P A x c)

/-- Exact rational query-hit probability `Pr_c [w ∈ queriedStrings V P A x c]`. -/
def hitProb (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x w : Word) : ℚ :=
  ((hitCoins V P A x w).card : ℚ) / (2 ^ V.coinBits x.length : ℚ)

/-- Every query-hit probability is nonnegative. -/
theorem hitProb_nonneg (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x w : Word) :
    0 ≤ hitProb V P A x w := by
  unfold hitProb
  exact div_nonneg (Nat.cast_nonneg _) (le_of_lt (two_pow_rat_pos _))

/-- Every query-hit probability is at most `1`. -/
theorem hitProb_le_one (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x w : Word) :
    hitProb V P A x w ≤ 1 := by
  unfold hitProb
  rw [div_le_one (two_pow_rat_pos _)]
  have hle : (hitCoins V P A x w).card ≤ 2 ^ V.coinBits x.length := by
    calc (hitCoins V P A x w).card
        ≤ (Finset.univ : Finset (Fin (2 ^ V.coinBits x.length))).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 ^ V.coinBits x.length := by simp
  exact_mod_cast hle

/-- **Exact Integer Double-Counting Identity:** Summing hit-coin counts across all `2 ^ n`
words of length `n` equals summing, over all coin outcomes `c`, the number of length-`n`
queries issued on coin `c`. -/
theorem sum_hitCoins_card_eq (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) (n : ℕ) :
    ∑ w ∈ allWordsOfLen n, (hitCoins V P A x w).card =
      ∑ c : Fin (2 ^ V.coinBits x.length),
        ((queriedStrings V P A x c).filter (fun w => w.length = n)).card := by
  have hL : ∀ w : Word,
      (hitCoins V P A x w).card =
        ∑ c : Fin (2 ^ V.coinBits x.length),
          if w ∈ queriedStrings V P A x c then 1 else 0 := by
    intro w
    rw [hitCoins, Finset.card_filter]
  simp_rw [hL]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hR : (∑ w ∈ allWordsOfLen n, if w ∈ queriedStrings V P A x c then 1 else 0) =
      ((allWordsOfLen n).filter (fun w => w ∈ queriedStrings V P A x c)).card := by
    rw [Finset.card_filter]
  rw [hR]
  congr 1
  ext w
  simp [and_comm]

/-- Integer total query-mass upper bound over `{0,1}^n`. -/
theorem sum_hitCoins_card_le (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) (n : ℕ) :
    ∑ w ∈ allWordsOfLen n, (hitCoins V P A x w).card ≤
      2 ^ V.coinBits x.length * V.queryBound x.length := by
  rw [sum_hitCoins_card_eq]
  calc ∑ c : Fin (2 ^ V.coinBits x.length),
          ((queriedStrings V P A x c).filter (fun w => w.length = n)).card
      ≤ ∑ _c : Fin (2 ^ V.coinBits x.length), V.queryBound x.length := by
        refine Finset.sum_le_sum fun c _ => ?_
        exact le_trans (Finset.card_filter_le _ _) (card_queriedStrings_le V P A x c)
    _ = 2 ^ V.coinBits x.length * V.queryBound x.length := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Flagship Lemma 1 (Fortnow–Sipser Query-Mass Double-Counting Bound):**
The sum of query-hit probabilities over all `2 ^ n` words of length `n` is at most the
verifier's per-coin query bound `V.queryBound x.length`. -/
theorem sum_hitProb_le_queryBound (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word)
    (n : ℕ) :
    ∑ w ∈ allWordsOfLen n, hitProb V P A x w ≤ (V.queryBound x.length : ℚ) := by
  unfold hitProb
  rw [← Finset.sum_div]
  rw [div_le_iff₀ (two_pow_rat_pos (V.coinBits x.length))]
  have hcast :
      (∑ w ∈ allWordsOfLen n, ((hitCoins V P A x w).card : ℚ)) =
        ((∑ w ∈ allWordsOfLen n, (hitCoins V P A x w).card : ℕ) : ℚ) := by
    push_cast
    rfl
  rw [hcast]
  have hnat := sum_hitCoins_card_le V P A x n
  have hq : ((∑ w ∈ allWordsOfLen n, (hitCoins V P A x w).card : ℕ) : ℚ) ≤
      ((2 ^ V.coinBits x.length * V.queryBound x.length : ℕ) : ℚ) := by
    exact_mod_cast hnat
  simpa [mul_comm] using hq

/-- Unary specialization of `sum_hitProb_le_queryBound` on input `1^n`. -/
theorem sum_hitProb_unary_le_queryBound (V : OracleIPVerifier) (P : Prover) (A : Oracle) (n : ℕ) :
    ∑ w ∈ allWordsOfLen n, hitProb V P A (unaryWord n) w ≤ (V.queryBound n : ℚ) := by
  simpa [unaryWord_length] using sum_hitProb_le_queryBound V P A (unaryWord n) n

/-! ## Section 2: Computable Minimum-Hit Selector & Averaging / Pigeonhole -/

/-- Computable argmin fold over a list, returning an element minimizing `f : α → ℕ`. -/
def argminList {α : Type} (f : α → ℕ) : List α → α → α
  | [], best => best
  | a :: as, best => argminList f as (if f a < f best then a else best)

/-- `argminList` always preserves a predicate satisfied by the seed and every list element. -/
theorem argminList_prop {α : Type} (f : α → ℕ) (P : α → Prop) :
    ∀ (xs : List α) (best : α), P best → (∀ a ∈ xs, P a) → P (argminList f xs best)
  | [], best, hbest, _ => hbest
  | a :: as, best, hbest, hxs => by
    simp only [argminList]
    apply argminList_prop f P as
    · split_ifs
      · exact hxs a (List.mem_cons_self)
      · exact hbest
    · intro x hx
      exact hxs x (List.mem_cons_of_mem a hx)

/-- `argminList` achieves a value `≤ f best` and `≤ f a` for every `a ∈ xs`. -/
theorem argminList_le {α : Type} (f : α → ℕ) :
    ∀ (xs : List α) (best : α),
      f (argminList f xs best) ≤ f best ∧ ∀ a ∈ xs, f (argminList f xs best) ≤ f a
  | [], best => ⟨le_rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  | a :: as, best => by
    simp only [argminList]
    let next := if f a < f best then a else best
    have ih := argminList_le f as next
    have hnext_le_best : f next ≤ f best := by
      dsimp only [next]; split_ifs with h <;> omega
    have hnext_le_a : f next ≤ f a := by
      dsimp only [next]; split_ifs with h <;> omega
    refine ⟨le_trans ih.1 hnext_le_best, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_trans ih.1 hnext_le_a
    · exact ih.2 x hx'

/-- Computable canonical selector choosing a length-`n` word with minimal query-hit count. -/
def findMinHitWord (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) (n : ℕ) : Word :=
  argminList (fun w => (hitCoins V P A x w).card) (wordList n) (unaryWord n)

/-- `findMinHitWord` always returns a word of length `n`. -/
theorem findMinHitWord_length (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word) (n : ℕ) :
    (findMinHitWord V P A x n).length = n :=
  argminList_prop _ (fun w => w.length = n) (wordList n) (unaryWord n)
    (unaryWord_length n) (fun w hw => (mem_wordList_iff n w).mp hw)

/-- `findMinHitWord` minimizes `hitProb` across all words in `allWordsOfLen n`. -/
theorem findMinHitWord_hitProb_le (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word)
    (n : ℕ) {w : Word} (hw : w ∈ allWordsOfLen n) :
    hitProb V P A x (findMinHitWord V P A x n) ≤ hitProb V P A x w := by
  unfold hitProb
  apply div_le_div_of_nonneg_right _ (le_of_lt (two_pow_rat_pos _))
  have hmem : w ∈ wordList n := hw
  exact_mod_cast (argminList_le (fun u => (hitCoins V P A x u).card)
    (wordList n) (unaryWord n)).2 w hmem

/-- **Averaging / Pigeonhole Bound for `findMinHitWord`:**
`hitProb V P A x (findMinHitWord V P A x n) ≤ V.queryBound x.length / 2 ^ n`. -/
theorem findMinHitWord_hitProb_le_div (V : OracleIPVerifier) (P : Prover) (A : Oracle) (x : Word)
    (n : ℕ) :
    hitProb V P A x (findMinHitWord V P A x n) ≤ (V.queryBound x.length : ℚ) / (2 ^ n : ℚ) := by
  rw [le_div_iff₀ (two_pow_rat_pos n)]
  calc hitProb V P A x (findMinHitWord V P A x n) * (2 ^ n : ℚ)
      = ∑ _w ∈ allWordsOfLen n, hitProb V P A x (findMinHitWord V P A x n) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ w ∈ allWordsOfLen n, hitProb V P A x w :=
        Finset.sum_le_sum fun w hw => findMinHitWord_hitProb_le V P A x n hw
    _ ≤ (V.queryBound x.length : ℚ) := sum_hitProb_le_queryBound V P A x n

/-- Strict `< 1 / 3` hit-probability bound for `findMinHitWord` whenever `3 * q < 2 ^ n`. -/
theorem findMinHitWord_hitProb_lt_third (V : OracleIPVerifier) (P : Prover) (A : Oracle) (n : ℕ)
    (hq : 3 * V.queryBound n < 2 ^ n) :
    hitProb V P A (unaryWord n) (findMinHitWord V P A (unaryWord n) n) < (1 : ℚ) / 3 := by
  have hle := findMinHitWord_hitProb_le_div V P A (unaryWord n) n
  rw [unaryWord_length] at hle
  have hdiv : (V.queryBound n : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / 3 := by
    rw [div_lt_div_iff₀ (two_pow_rat_pos n) (by norm_num : (0 : ℚ) < 3)]
    have hqRat : (3 : ℚ) * (V.queryBound n : ℚ) < (2 ^ n : ℚ) := by
      exact_mod_cast hq
    linarith
  exact lt_of_le_of_lt hle hdiv

/-- **Existential Pigeonhole Theorem (`exists_rarely_queried_word`):**
Whenever `3 * V.queryBound n < 2 ^ n`, there exists a length-`n` word `w*` queried with
probability at most `V.queryBound n / 2 ^ n` and strictly less than `1 / 3`. -/
theorem exists_rarely_queried_word (V : OracleIPVerifier) (P : Prover) (A : Oracle) (n : ℕ)
    (hq : 3 * V.queryBound n < 2 ^ n) :
    ∃ w : Word, w.length = n ∧
      hitProb V P A (unaryWord n) w ≤ (V.queryBound n : ℚ) / (2 ^ n : ℚ) ∧
      hitProb V P A (unaryWord n) w < (1 : ℚ) / 3 :=
  ⟨findMinHitWord V P A (unaryWord n) n,
    findMinHitWord_length V P A (unaryWord n) n,
    by simpa [unaryWord_length] using findMinHitWord_hitProb_le_div V P A (unaryWord n) n,
    findMinHitWord_hitProb_lt_third V P A n hq⟩

/-! ## Section 3: Single-Point Oracle-Flip Protocol Coupling & Soundness Refutation -/

/-- On every coin outcome `c` where `w` is not queried under `A`, inserting `w` into `A` leaves
the interactive transcript, queried set, and final decision bit-for-bit identical. -/
theorem runProtocolPair_insertOracle_eq_of_not_mem (V : OracleIPVerifier) (P : Prover)
    (A : Oracle) (x w : Word) (c : Fin (2 ^ V.coinBits x.length))
    (hnot : w ∉ queriedStrings V P A x c) :
    runProtocolPair V P (insertOracle A w) x c = runProtocolPair V P A x c :=
  runProtocolPair_eq_of_oracle_agree_on_queried V P A (insertOracle A w) x c fun _ hu =>
    insertOracle_ne A fun heq => hnot (heq ▸ hu)

/-- On every coin outcome `c` where `w` is not queried under `A`, flipping `A` at `w` leaves
the interactive transcript, queried set, and final decision bit-for-bit identical. -/
theorem runProtocolPair_flipOracle_eq_of_not_mem (V : OracleIPVerifier) (P : Prover)
    (A : Oracle) (x w : Word) (c : Fin (2 ^ V.coinBits x.length))
    (hnot : w ∉ queriedStrings V P A x c) :
    runProtocolPair V P (flipOracle A w) x c = runProtocolPair V P A x c :=
  runProtocolPair_eq_of_oracle_agree_on_queried V P A (flipOracle A w) x c fun _ hu =>
    flipOracle_ne A fun heq => hnot (heq ▸ hu)

/-- General coin-set coupling: if `A'` agrees with `A` everywhere except possibly at `w`,
then every coin accepted under `A` is either still accepted under `A'` or hits `w` under `A`. -/
theorem acceptCoins_subset_of_agree_ne (V : OracleIPVerifier) (P : Prover)
    (A A' : Oracle) (x w : Word) (hAgree : ∀ u : Word, u ≠ w → A' u = A u) :
    acceptCoins V P A x ⊆ acceptCoins V P A' x ∪ hitCoins V P A x w := by
  intro c hc
  by_cases hhit : w ∈ queriedStrings V P A x c
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hhit⟩)
  · apply Finset.mem_union_left
    simp only [acceptCoins, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have heq : runProtocol V P A' x c = runProtocol V P A x c :=
      runProtocol_eq_of_oracle_agree_on_queried V P A A' x c fun u hu =>
        hAgree u fun h => hhit (h ▸ hu)
    rw [heq, hc]

/-- Symmetric coin-set coupling: if `A'` agrees with `A` everywhere except possibly at `w`,
then every coin accepted under `A'` is either already accepted under `A` or hits `w` under `A`. -/
theorem acceptCoins_prime_subset_of_agree_ne (V : OracleIPVerifier) (P : Prover)
    (A A' : Oracle) (x w : Word) (hAgree : ∀ u : Word, u ≠ w → A' u = A u) :
    acceptCoins V P A' x ⊆ acceptCoins V P A x ∪ hitCoins V P A x w := by
  intro c hc
  by_cases hhit : w ∈ queriedStrings V P A x c
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hhit⟩)
  · apply Finset.mem_union_left
    simp only [acceptCoins, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    have heq : runProtocol V P A' x c = runProtocol V P A x c :=
      runProtocol_eq_of_oracle_agree_on_queried V P A A' x c fun u hu =>
        hAgree u fun h => hhit (h ▸ hu)
    rw [← heq, hc]

/-- General single-point acceptance-probability drop bound. -/
theorem acceptance_drop_le_hitProb_of_agree_ne (V : OracleIPVerifier) (P : Prover)
    (A A' : Oracle) (x w : Word) (hAgree : ∀ u : Word, u ≠ w → A' u = A u) :
    acceptProb V P A x - hitProb V P A x w ≤ acceptProb V P A' x := by
  have hsub := acceptCoins_subset_of_agree_ne V P A A' x w hAgree
  have hcard : (acceptCoins V P A x).card ≤
      (acceptCoins V P A' x).card + (hitCoins V P A x w).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcardQ : ((acceptCoins V P A x).card : ℚ) ≤
      ((acceptCoins V P A' x).card : ℚ) + ((hitCoins V P A x w).card : ℚ) := by
    exact_mod_cast hcard
  have hpos := two_pow_rat_pos (V.coinBits x.length)
  unfold acceptProb hitProb
  rw [sub_le_iff_le_add, ← add_div]
  exact div_le_div_of_nonneg_right hcardQ (le_of_lt hpos)

/-- General two-sided single-point acceptance-probability coupling bound. -/
theorem abs_sub_acceptProb_le_hitProb_of_agree_ne (V : OracleIPVerifier) (P : Prover)
    (A A' : Oracle) (x w : Word) (hAgree : ∀ u : Word, u ≠ w → A' u = A u) :
    |acceptProb V P A' x - acceptProb V P A x| ≤ hitProb V P A x w := by
  have hlow := acceptance_drop_le_hitProb_of_agree_ne V P A A' x w hAgree
  have hsub' := acceptCoins_prime_subset_of_agree_ne V P A A' x w hAgree
  have hcard' : (acceptCoins V P A' x).card ≤
      (acceptCoins V P A x).card + (hitCoins V P A x w).card :=
    le_trans (Finset.card_le_card hsub') (Finset.card_union_le _ _)
  have hcardQ' : ((acceptCoins V P A' x).card : ℚ) ≤
      ((acceptCoins V P A x).card : ℚ) + ((hitCoins V P A x w).card : ℚ) := by
    exact_mod_cast hcard'
  have hpos := two_pow_rat_pos (V.coinBits x.length)
  have hhigh : acceptProb V P A' x - acceptProb V P A x ≤ hitProb V P A x w := by
    unfold acceptProb hitProb
    rw [sub_le_iff_le_add, ← add_div]
    have hcomm : ((acceptCoins V P A' x).card : ℚ) ≤
        ((hitCoins V P A x w).card : ℚ) + ((acceptCoins V P A x).card : ℚ) := by
      linarith
    exact div_le_div_of_nonneg_right hcomm (le_of_lt hpos)
  exact abs_le.mpr ⟨by linarith, hhigh⟩

/-- **Flagship Lemma 2 (Fortnow–Sipser Single-Point Oracle-Flip Protocol Coupling):**
Flipping `A` at a single word `w` and keeping the exact same prover `P` reduces `V`'s
acceptance probability by at most `hitProb V P A x w`. -/
theorem flip_oracle_acceptance_drop_le_hitProb (V : OracleIPVerifier) (P : Prover)
    (A : Oracle) (x w : Word) :
    acceptProb V P A x - hitProb V P A x w ≤ acceptProb V P (flipOracle A w) x :=
  acceptance_drop_le_hitProb_of_agree_ne V P A (flipOracle A w) x w fun _ h =>
    flipOracle_ne A h

/-- Insertion-oracle specialization of `flip_oracle_acceptance_drop_le_hitProb`:
inserting `w` into `A` reduces `V`'s acceptance probability by at most `hitProb V P A x w`. -/
theorem insertOracle_acceptance_drop_le_hitProb (V : OracleIPVerifier) (P : Prover)
    (A : Oracle) (x w : Word) :
    acceptProb V P A x - hitProb V P A x w ≤ acceptProb V P (insertOracle A w) x :=
  acceptance_drop_le_hitProb_of_agree_ne V P A (insertOracle A w) x w fun _ h =>
    insertOracle_ne A h

/-- Two-sided coupling bound for `insertOracle A w`. -/
theorem abs_sub_insertOracle_acceptProb_le_hitProb (V : OracleIPVerifier) (P : Prover)
    (A : Oracle) (x w : Word) :
    |acceptProb V P (insertOracle A w) x - acceptProb V P A x| ≤ hitProb V P A x w :=
  abs_sub_acceptProb_le_hitProb_of_agree_ne V P A (insertOracle A w) x w fun _ h =>
    insertOracle_ne A h

/-- **Soundness-Refutation Theorem (`fooling_refutes_soundness`):**
If `3 * V.queryBound n < 2 ^ n` and prover `P` makes `V` accept `1^n` against `A` with
probability `≥ 2/3`, then inserting the rarely-queried length-`n` word
`w* = findMinHitWord V P A (1^n) n` removes `1^n` from `CoUnaryLang (insertOracle A w*)`
while the SAME prover `P` still makes `V` accept `1^n` with probability strictly `> 1/3`. -/
theorem fooling_refutes_soundness (V : OracleIPVerifier) (P : Prover) (A : Oracle) (n : ℕ)
    (hq : 3 * V.queryBound n < 2 ^ n)
    (hacc : (2 : ℚ) / 3 ≤ acceptProb V P A (unaryWord n)) :
    let wStar := findMinHitWord V P A (unaryWord n) n
    wStar.length = n ∧
      ¬ CoUnaryLang (insertOracle A wStar) (unaryWord n) ∧
      (1 : ℚ) / 3 < acceptProb V P (insertOracle A wStar) (unaryWord n) := by
  dsimp only
  set wStar := findMinHitWord V P A (unaryWord n) n
  have hlen : wStar.length = n := findMinHitWord_length V P A (unaryWord n) n
  have hhit : hitProb V P A (unaryWord n) wStar < (1 : ℚ) / 3 :=
    findMinHitWord_hitProb_lt_third V P A n hq
  have hdrop := insertOracle_acceptance_drop_le_hitProb V P A (unaryWord n) wStar
  refine ⟨hlen, ?_, by linarith⟩
  intro hmem
  have hfalse : insertOracle A wStar wStar = false :=
    (mem_coUnaryLang_unaryWord (insertOracle A wStar) n).mp hmem wStar hlen
  simp at hfalse

end PNP.FS88
