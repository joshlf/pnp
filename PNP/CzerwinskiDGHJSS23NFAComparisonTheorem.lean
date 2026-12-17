/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KutribMW24UnaryXNFADeterminizationCore
import Mathlib.Data.Nat.ChineseRemainder
import PNP.Raskin18TournamentAndChebyshevCore
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.PrimeFin

/-!
# Unary NFA Inclusion via the Comparison Normal Form (Czerwiński et al. 2023, Theorem 2)

This module formalizes the combinatorial core of Theorem 2 of:
- Wojciech Czerwiński, Maciej Dębski, Tomasz Gogasz, Gordon Hoi, Sanjay Jain,
  Michał Skrzypczak, Frank Stephan, and Christopher Tan,
  *Languages Given by Finite Automata over the Unary Alphabet*,
  FSTTCS 2023, LIPIcs 284, Art. 22, pp. 22:1–22:20 (`doi:10.4230/LIPIcs.FSTTCS.2023.22`);
  journal version J. Comput. Syst. Sci. 2025 (`doi:10.1016/j.jcss.2025.103634`);
  `arXiv:2302.06435` (v3). The FSTTCS version prints the third author as "Gogasz"; the arXiv
  metadata uses "Gogacz".

Theorem 2 decides `Lang(N₁) ⊆ Lang(N₂)` for unary NFAs with at most `n` states by bringing both
automata into Chrobak normal form, equalizing the stems, replacing all cycles by a few long cycles
of lengths `r · q²` (the *comparison normal form*), and then comparing residue classes modulo `r`
with the Chinese Remainder Theorem.

## Main results (all kernel-checked)

1. **Chrobak semantics.** `nfa_accepts_iff_lang`: NFA acceptance (`0 < acceptPathCount`) of a
   `ChrobakNormalFormXNFA` equals the explicit predicate `lang` (tail lookup, or some cycle
   accepting at offset `z - (tailLen + 1)`).
2. **Stem equalization.** `lang_lengthenStem`: lengthening the stem by one state (rotating every
   cycle by one, the new stem state accepting iff some cycle entry state accepts) preserves the
   language; `stem_equalization` iterates this to a common stem length.
3. **Cycle merging.** `cycAccepts_mergeCycles`: all cycles whose lengths divide `w` can be merged
   into one cycle of length `w` (state `s` accepting iff some merged cycle accepts `s mod len`);
   `lang_comparisonNormalForm`: the comparison normal form has the same language whenever every
   cycle length divides one of the new lengths.
4. **CRT comparison criterion.** `crt_comparison`: for stemless cycle automata whose cycles have
   lengths `r · f(q)`, `q ∈ Q'`, with `f` pairwise coprime, inclusion holds iff for every
   `s < r` either (A) some cycle `q` of the second automaton accepts all `s + t · r`, `t < f(q)`,
   or (B) cycle by cycle, every `s + t · r` accepted by the first is accepted by the second.
5. **Divisibility with the repaired index set.** `dvd_bigR_mul_sq`: every cycle length
   `0 < ℓ ≤ n` divides `r · q²` for some `q ∈ Q' = Q ∪ {1}`.
6. **Size bounds.** `bigR_le_pow` proves `r ≤ n ^ |P|`, `card_bigP_le` proves
   `|P| ≤ B + (S / B²) · log₂ n`, `card_bigP_le_tight` removes the extra `log n` factor on paired
   large primes (`|P| ≤ |primesBelow B| + 2 * S / B²`), `card_primesBelow_chebyshev_ub` proves the
   pure-`ℕ` Erdős-Chebyshev prime-counting upper bound from `erdos_primorial_le_four_pow`, and
   `bigR_log_cube_le` packages the unconditional `2 ^ O((n log n) ^ (1/3))` bound
   `(Nat.log 2 r) ^ 3 ≤ 104 ^ 3 * (n * Nat.log 2 n)` for every `n ≥ 64`.
7. **End-to-end.** `unary_nfa_inclusion_iff`: for unary NFAs `M₁`, `M₂` there are Chrobak normal
   forms with a common stem such that `Lang(M₁) ⊆ Lang(M₂)` iff a finite stem check holds and the
   CRT criterion holds on the comparison normal forms.

## Repair of the published argument: the index `q = 1`

The FSTTCS text sets `Q = {prime p ≤ n : p ∉ P}` and `X = {r · q² : q ∈ Q}`; the arXiv v3 text
already writes `Q = {prime p ≤ n : p ∉ P} ∪ {1}`. A cycle whose length has all prime factors in
`P` divides `r`, so it divides some element of `X` only if `Q` is nonempty. We prove:
- `printedQ_eq_empty_of_lt` / `printedCNF_negative_control`: when `n < B` (in particular for the
  one-state universal automaton, `n = 1`, for every threshold) the printed `Q` is empty, the
  printed comparison normal form has no cycles at all, and it rejects a word the automaton accepts.
- `printedQ_nonempty`: when `9 ≤ B`, `8 * 2 ^ 16 ≤ n`, and `8 * B ≤ n`, the elementary Chebyshev
  prime supply in `PNP.Raskin18TournamentAndChebyshevCore` yields a prime in `[n / 8, n]` outside
  `P`, so the printed `Q` is nonempty and `printedCNF_lang` shows the printed construction is then
  correct. Hence the omission only matters for small `n`, which the paper's "assume `n` is large
  enough" covers only implicitly.
- With `Q' = Q ∪ {1}` (`repairedQ`) the construction is correct for every `n` and `B`
  (`lang_repairedCNF`), without needing any lower bound on `n`.

## Not formalized

- Running time and space: we prove the decision criterion and the size bounds in `ℕ`, not the
  complexity of an implementation.
- The `2 ^ O((n log n) ^ (1/3))` modulus bound IS proved unconditionally in pure `ℕ`
  (`bigR_log_cube_le`: `(Nat.log 2 r) ^ 3 ≤ 104 ^ 3 * (n * Nat.log 2 n)` for `n ≥ 64`) via the
  elementary Erdős primorial bound `erdos_primorial_le_four_pow` (pure `ℕ`, no PNT).
- The NLOGSPACE variant of the algorithm.
-/

set_option autoImplicit false

namespace PNP.CzerwinskiDGHJSS23NFAComparisonTheorem

open PNP.KutribMW24UnaryXNFACore
open PNP.KutribMW24UnaryXNFADeterminizationCore

/-! ## Section 1: Explicit NFA semantics of Chrobak normal forms -/

/-- Whether some cycle of `cs` accepts at offset `y`; every cycle is entered at its state `0`. -/
def cycAccepts (cs : List ChrobakCycle) (y : ℕ) : Bool :=
  cs.any fun c => c.accept ⟨y % c.len, Nat.mod_lt _ c.len_pos⟩

/-- The NFA language of a Chrobak normal form as a Boolean predicate on word lengths: a tail
lookup for `z ≤ tailLen`, and otherwise some cycle accepting at offset `z - (tailLen + 1)`. -/
def lang (C : ChrobakNormalFormXNFA) (z : ℕ) : Bool :=
  if h : z ≤ C.tailLen then C.tailAccept ⟨z, Nat.lt_succ_of_le h⟩
  else cycAccepts C.cycles (z - (C.tailLen + 1))

/-- NFA acceptance (at least one accepting path) of the concrete automaton `C.toUnaryXNFA`
coincides with `lang C`. -/
theorem nfa_accepts_iff_lang (C : ChrobakNormalFormXNFA) (z : ℕ) :
    0 < C.toUnaryXNFA.acceptPathCount z ↔ lang C z = true := by
  by_cases h : z ≤ C.tailLen
  · rw [C.acceptPathCount_tail h]
    by_cases ha : C.tailAccept ⟨z, by omega⟩ = true
    · simp [lang, h, ha]
    · simp [lang, h, ha]
  · rw [C.acceptPathCount_cycle (by omega)]
    simp only [lang, h, dite_false, cycAccepts, List.any_eq_true]
    constructor
    · intro hpos
      obtain ⟨idx, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      refine ⟨C.cycles[idx], List.getElem_mem _, ?_⟩
      split_ifs at hi with hacc
      · exact hacc
      · exact absurd rfl hi
    · rintro ⟨c, hc, hacc⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      apply Nat.pos_of_ne_zero
      intro h0
      have := (Finset.sum_eq_zero_iff.mp h0) ⟨i, hi⟩ (Finset.mem_univ _)
      simp [hacc] at this

/-! ## Section 2: Stem equalization -/

/-- Rotates a cycle by one: new state `h` behaves like old state `(h + 1) mod len`. -/
def rotateCycle (c : ChrobakCycle) : ChrobakCycle where
  len := c.len
  len_pos := c.len_pos
  accept h := c.accept ⟨(h.val + 1) % c.len, Nat.mod_lt _ c.len_pos⟩

/-- Rotating every cycle by one shifts the cycle acceptance predicate by one. -/
theorem cycAccepts_map_rotate (cs : List ChrobakCycle) (y : ℕ) :
    cycAccepts (cs.map rotateCycle) y = cycAccepts cs (y + 1) := by
  simp only [cycAccepts, List.any_map]
  congr 1
  funext c
  simp [rotateCycle, Nat.mod_add_mod]

/-- Lengthens the stem by one state: the new last stem state accepts iff some cycle accepts at
its entry state, and every cycle is rotated by one. -/
def lengthenStem (C : ChrobakNormalFormXNFA) : ChrobakNormalFormXNFA where
  tailLen := C.tailLen + 1
  tailAccept i :=
    if h : i.val ≤ C.tailLen then C.tailAccept ⟨i.val, Nat.lt_succ_of_le h⟩
    else cycAccepts C.cycles 0
  cycles := C.cycles.map rotateCycle

/-- Lengthening the stem by one preserves the language. -/
theorem lang_lengthenStem (C : ChrobakNormalFormXNFA) (z : ℕ) :
    lang (lengthenStem C) z = lang C z := by
  by_cases h1 : z ≤ C.tailLen
  · have h1' : z ≤ C.tailLen + 1 := by omega
    simp [lang, lengthenStem, h1, h1']
  · by_cases h2 : z = C.tailLen + 1
    · subst h2
      simp [lang, lengthenStem]
    · have h3 : ¬ z ≤ C.tailLen + 1 := by omega
      simp only [lang, lengthenStem, h1, h3, dite_false]
      rw [cycAccepts_map_rotate]
      congr 1
      omega

/-- Lengthens the stem `k` times. -/
def lengthenStemBy : ℕ → ChrobakNormalFormXNFA → ChrobakNormalFormXNFA
  | 0, C => C
  | k + 1, C => lengthenStem (lengthenStemBy k C)

/-- `lengthenStemBy k` adds `k` to the stem length. -/
theorem tailLen_lengthenStemBy (k : ℕ) (C : ChrobakNormalFormXNFA) :
    (lengthenStemBy k C).tailLen = C.tailLen + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [lengthenStemBy, lengthenStem, ih, Nat.add_assoc]

/-- `lengthenStemBy k` preserves the language. -/
theorem lang_lengthenStemBy (k : ℕ) (C : ChrobakNormalFormXNFA) :
    lang (lengthenStemBy k C) = lang C := by
  induction k with
  | zero => rfl
  | succ k ih => funext z; simp [lengthenStemBy, lang_lengthenStem, ih]

/-- `lengthenStemBy k` preserves the list of cycle lengths. -/
theorem cycleLens_lengthenStemBy (k : ℕ) (C : ChrobakNormalFormXNFA) :
    (lengthenStemBy k C).cycles.map ChrobakCycle.len = C.cycles.map ChrobakCycle.len := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [lengthenStemBy, lengthenStem, List.map_map]
      rw [← ih]
      rfl

/-- Stem equalization: two Chrobak normal forms can be given a common stem length (the larger
of the two) without changing their languages or their cycle lengths. -/
theorem stem_equalization (C₁ C₂ : ChrobakNormalFormXNFA) :
    ∃ D₁ D₂ : ChrobakNormalFormXNFA,
      D₁.tailLen = max C₁.tailLen C₂.tailLen ∧ D₂.tailLen = max C₁.tailLen C₂.tailLen ∧
      lang D₁ = lang C₁ ∧ lang D₂ = lang C₂ ∧
      D₁.cycles.map ChrobakCycle.len = C₁.cycles.map ChrobakCycle.len ∧
      D₂.cycles.map ChrobakCycle.len = C₂.cycles.map ChrobakCycle.len := by
  refine ⟨lengthenStemBy (max C₁.tailLen C₂.tailLen - C₁.tailLen) C₁,
    lengthenStemBy (max C₁.tailLen C₂.tailLen - C₂.tailLen) C₂, ?_, ?_,
    lang_lengthenStemBy _ _, lang_lengthenStemBy _ _,
    cycleLens_lengthenStemBy _ _, cycleLens_lengthenStemBy _ _⟩
  · rw [tailLen_lengthenStemBy]; omega
  · rw [tailLen_lengthenStemBy]; omega

/-! ## Section 3: Cycle merging and the comparison normal form -/

/-- Acceptance of state `s` of the merged cycle of length `w` built from `cs`: some cycle of `cs`
whose length divides `w` accepts at `s mod len`. -/
def mergedAccept (cs : List ChrobakCycle) (w s : ℕ) : Bool :=
  cs.any fun c => decide (c.len ∣ w) && c.accept ⟨s % c.len, Nat.mod_lt _ c.len_pos⟩

/-- The single cycle of length `w` merging all cycles of `cs` whose lengths divide `w`. -/
def mergeCycles (cs : List ChrobakCycle) (w : ℕ) (hw : 0 < w) : ChrobakCycle where
  len := w
  len_pos := hw
  accept s := mergedAccept cs w s.val

/-- `mergedAccept cs w` is `w`-periodic. -/
theorem mergedAccept_mod (cs : List ChrobakCycle) (w y : ℕ) :
    mergedAccept cs w (y % w) = mergedAccept cs w y := by
  simp only [mergedAccept]
  congr 1
  funext c
  by_cases h : c.len ∣ w
  · simp [h, Nat.mod_mod_of_dvd _ h]
  · simp [h]

/-- Cycle merging: if every cycle length of `cs` divides `w`, the single merged cycle of length
`w` accepts exactly the offsets accepted by `cs` (the case `cs = [c]` widens one cycle). -/
theorem cycAccepts_mergeCycles (cs : List ChrobakCycle) (w : ℕ) (hw : 0 < w)
    (hdvd : ∀ c ∈ cs, c.len ∣ w) (y : ℕ) :
    cycAccepts [mergeCycles cs w hw] y = cycAccepts cs y := by
  have hm : (mergeCycles cs w hw).accept ⟨y % w, Nat.mod_lt _ hw⟩ = mergedAccept cs w y :=
    mergedAccept_mod cs w y
  simp only [cycAccepts, List.any_cons, List.any_nil, Bool.or_false]
  change (mergeCycles cs w hw).accept ⟨y % w, Nat.mod_lt _ hw⟩ = _
  rw [hm, Bool.eq_iff_iff]
  simp only [mergedAccept, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, -, ha⟩; exact ⟨c, hc, ha⟩
  · rintro ⟨c, hc, ha⟩; exact ⟨c, hc, hdvd c hc, ha⟩

/-- If every cycle length of `cs` divides some `L q`, `q ∈ qs`, then acceptance by `cs` equals
acceptance by the family of merged cycles of lengths `L q`. -/
theorem cycAccepts_iff_merged (cs : List ChrobakCycle) (L : ℕ → ℕ) (qs : Finset ℕ)
    (hcover : ∀ c ∈ cs, ∃ q ∈ qs, c.len ∣ L q) (y : ℕ) :
    cycAccepts cs y = true ↔ ∃ q ∈ qs, mergedAccept cs (L q) (y % L q) = true := by
  simp only [mergedAccept_mod]
  simp only [cycAccepts, mergedAccept, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, ha⟩
    obtain ⟨q, hq, hd⟩ := hcover c hc
    exact ⟨q, hq, c, hc, hd, ha⟩
  · rintro ⟨_, _, c, hc, -, ha⟩
    exact ⟨c, hc, ha⟩

/-- The comparison normal form of `C` for the index list `qs` and lengths `L`: the same stem,
and for each `q ∈ qs` one merged cycle of length `L q`. -/
def comparisonNormalForm (C : ChrobakNormalFormXNFA) (L : ℕ → ℕ) (qs : List ℕ)
    (hL : ∀ q ∈ qs, 0 < L q) : ChrobakNormalFormXNFA where
  tailLen := C.tailLen
  tailAccept := C.tailAccept
  cycles := qs.attach.map fun q => mergeCycles C.cycles (L q.1) (hL q.1 q.2)

/-- Cycle acceptance of the comparison normal form. -/
theorem cycAccepts_comparisonNormalForm (C : ChrobakNormalFormXNFA) (L : ℕ → ℕ) (qs : List ℕ)
    (hL : ∀ q ∈ qs, 0 < L q) (y : ℕ) :
    cycAccepts (comparisonNormalForm C L qs hL).cycles y = true ↔
      ∃ q ∈ qs, mergedAccept C.cycles (L q) (y % L q) = true := by
  simp only [comparisonNormalForm, cycAccepts, List.any_map, List.any_eq_true, List.mem_attach,
    true_and, Function.comp_apply, Subtype.exists]
  constructor
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, h⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, h⟩

/-- The comparison normal form has the language of `C` whenever every cycle length of `C`
divides one of the new lengths `L q`, `q ∈ qs`. -/
theorem lang_comparisonNormalForm (C : ChrobakNormalFormXNFA) (L : ℕ → ℕ) (qs : Finset ℕ)
    (hL : ∀ q ∈ qs.toList, 0 < L q) (hcover : ∀ c ∈ C.cycles, ∃ q ∈ qs, c.len ∣ L q) :
    lang (comparisonNormalForm C L qs.toList hL) = lang C := by
  funext z
  by_cases h : z ≤ C.tailLen
  · simp [lang, comparisonNormalForm, h]
  · have h' : ¬ z ≤ (comparisonNormalForm C L qs.toList hL).tailLen := h
    simp only [lang, h, h', dite_false]
    rw [Bool.eq_iff_iff, cycAccepts_comparisonNormalForm, cycAccepts_iff_merged C.cycles L qs hcover]
    simp only [Finset.mem_toList]
    rfl

/-! ## Section 4: The CRT comparison criterion -/

/-- The finite comparison criterion of the proof of Theorem 2: for every residue `s < r`,
either (A) some cycle `q` of the second automaton accepts every state `s + t · r`, `t < f q`,
or (B) for every `q` and `t < f q`, state `s + t · r` of cycle `q` accepting in the first
automaton implies it is accepting in the second. -/
def crtCriterion (r : ℕ) (f : ℕ → ℕ) (qs : Finset ℕ) (A₁ A₂ : ℕ → ℕ → Bool) : Prop :=
  ∀ s < r, (∃ q ∈ qs, ∀ t < f q, A₂ q (s + t * r) = true) ∨
    (∀ q ∈ qs, ∀ t < f q, A₁ q (s + t * r) = true → A₂ q (s + t * r) = true)

/-- Decomposition of a remainder modulo `r · m` into a remainder modulo `r` plus a multiple
of `r`. -/
theorem mod_mul_decomp (y r m : ℕ) : y % (r * m) = y % r + (y / r % m) * r := by
  rw [Nat.mod_mul, Nat.mul_comm r]

/-- CRT comparison criterion: for stemless cycle automata with cycles of lengths `r · f q`,
`q ∈ qs` (state acceptance `A₁ q`, `A₂ q`), with `f` pairwise coprime on `qs`, inclusion of
languages is equivalent to `crtCriterion`. -/
theorem crt_comparison (r : ℕ) (f : ℕ → ℕ) (qs : Finset ℕ) (A₁ A₂ : ℕ → ℕ → Bool)
    (hr : 0 < r) (hf : ∀ q ∈ qs, 0 < f q)
    (hcop : Set.Pairwise (qs : Set ℕ) (Function.onFun Nat.Coprime f)) :
    (∀ y, (∃ q ∈ qs, A₁ q (y % (r * f q)) = true) → ∃ q ∈ qs, A₂ q (y % (r * f q)) = true) ↔
      crtCriterion r f qs A₁ A₂ := by
  constructor
  · intro hinc s hs
    by_contra hneg
    simp only [not_or, not_exists, not_and, not_forall, Bool.not_eq_true] at hneg
    obtain ⟨hA, hB⟩ := hneg
    obtain ⟨q₀, hq₀, t₀, ht₀, h₁, h₂⟩ := hB
    choose! g hg using fun q hq => hA q hq
    let T : ℕ → ℕ := fun q => if q = q₀ then t₀ else g q
    have hT : ∀ q ∈ qs, T q < f q ∧ A₂ q (s + T q * r) = false := by
      intro q hq
      by_cases hqq : q = q₀
      · subst hqq; simp [T, ht₀, h₂]
      · obtain ⟨hg₁, hg₂⟩ := hg q hq
        simp only [T, hqq, ite_false]
        exact ⟨hg₁, hg₂⟩
    let K := Nat.chineseRemainderOfFinset T f qs (fun q hq => (hf q hq).ne') hcop
    have hy : ∀ q ∈ qs, (s + K.1 * r) % (r * f q) = s + T q * r := by
      intro q hq
      have hK : K.1 % f q = T q := by
        have := K.2 q hq
        rw [Nat.ModEq] at this
        rw [this, Nat.mod_eq_of_lt (hT q hq).1]
      have hmod : (s + K.1 * r) % r = s := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
      have hdiv : (s + K.1 * r) / r = K.1 := by
        rw [Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hs, Nat.zero_add]
      rw [mod_mul_decomp, hmod, hdiv, hK]
    have hacc₁ : ∃ q ∈ qs, A₁ q ((s + K.1 * r) % (r * f q)) = true := by
      refine ⟨q₀, hq₀, ?_⟩
      rw [hy q₀ hq₀]
      simpa [T] using h₁
    obtain ⟨q, hq, hacc⟩ := hinc _ hacc₁
    rw [hy q hq, (hT q hq).2] at hacc
    exact Bool.false_ne_true hacc
  · rintro hcrit y ⟨q₀, hq₀, h₁⟩
    have hs : y % r < r := Nat.mod_lt _ hr
    rcases hcrit (y % r) hs with ⟨q, hq, hall⟩ | hB
    · exact ⟨q, hq, by rw [mod_mul_decomp]; exact hall _ (Nat.mod_lt _ (hf q hq))⟩
    · refine ⟨q₀, hq₀, ?_⟩
      rw [mod_mul_decomp] at h₁ ⊢
      exact hB q₀ hq₀ _ (Nat.mod_lt _ (hf q₀ hq₀)) h₁

/-! ## Section 5: The prime sets `P`, `Q`, `Q'`, the modulus `r`, and the `q = 1` repair -/

/-- The prime set `P` of the proof of Theorem 2 for the state bound `n`, the threshold `B`
(`(n log n)^{1/3}` in the paper), and the finite set `Ls` of cycle lengths of both automata:
the primes `p ≤ n` with `p < B`, or with `p · q ∣ ℓ` for some `ℓ ∈ Ls` and some prime `q ≥ B`
(`q = p` allowed). -/
def bigP (n B : ℕ) (Ls : Finset ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun p => p.Prime ∧
    (p < B ∨ ∃ ℓ ∈ Ls, ∃ q ∈ Finset.range (n + 1), q.Prime ∧ B ≤ q ∧ p * q ∣ ℓ)

/-- The modulus `r = ∏_{p ∈ P} p ^ k_p`, where `k_p = Nat.log p n` is the largest `k` with
`p ^ k ≤ n`. -/
def bigR (n B : ℕ) (Ls : Finset ℕ) : ℕ := ∏ p ∈ bigP n B Ls, p ^ Nat.log p n

/-- The index set `Q` as printed in the FSTTCS version: the primes `p ≤ n` outside `P`. -/
def printedQ (n B : ℕ) (Ls : Finset ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun p => p.Prime ∧ p ∉ bigP n B Ls

/-- The repaired index set `Q' = Q ∪ {1}`. -/
def repairedQ (n B : ℕ) (Ls : Finset ℕ) : Finset ℕ := insert 1 (printedQ n B Ls)

/-- Introduction rule for membership in `P`. -/
theorem mem_bigP_of {n B : ℕ} {Ls : Finset ℕ} {p : ℕ} (hpn : p ≤ n) (hp : p.Prime)
    (h : p < B ∨ ∃ ℓ ∈ Ls, ∃ q ∈ Finset.range (n + 1), q.Prime ∧ B ≤ q ∧ p * q ∣ ℓ) :
    p ∈ bigP n B Ls :=
  Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpn), hp, h⟩

/-- The modulus `r` is positive. -/
theorem bigR_pos (n B : ℕ) (Ls : Finset ℕ) : 0 < bigR n B Ls :=
  Finset.prod_pos fun _ hp => pow_pos (Finset.mem_filter.mp hp).2.1.pos _

/-- Every element of `Q'` is `1` or a prime. -/
theorem one_or_prime_of_mem_repairedQ {n B : ℕ} {Ls : Finset ℕ} {q : ℕ}
    (hq : q ∈ repairedQ n B Ls) : q = 1 ∨ q.Prime := by
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact Or.inl rfl
  · exact Or.inr (Finset.mem_filter.mp hq).2.1

/-- Every element of `Q'` is positive. -/
theorem repairedQ_pos {n B : ℕ} {Ls : Finset ℕ} {q : ℕ} (hq : q ∈ repairedQ n B Ls) : 0 < q := by
  rcases one_or_prime_of_mem_repairedQ hq with rfl | hp
  · exact Nat.one_pos
  · exact hp.pos

/-- The squares `q²`, `q ∈ Q'`, are pairwise coprime (so `gcd(r q², r q'²) = r`). -/
theorem repairedQ_pairwise_coprime (n B : ℕ) (Ls : Finset ℕ) :
    Set.Pairwise (repairedQ n B Ls : Set ℕ) (Function.onFun Nat.Coprime fun q => q ^ 2) := by
  intro a ha b hb hab
  simp only [Function.onFun]
  rcases one_or_prime_of_mem_repairedQ (Finset.mem_coe.mp ha) with rfl | hpa
  · simp
  rcases one_or_prime_of_mem_repairedQ (Finset.mem_coe.mp hb) with rfl | hpb
  · simp
  exact Nat.Coprime.pow 2 2 ((Nat.coprime_primes hpa hpb).2 hab)

/-- The exponent of any prime in `0 < ℓ ≤ n` is at most `Nat.log p n`. -/
theorem factorization_le_log {ℓ n : ℕ} (hℓ : ℓ ≠ 0) (hle : ℓ ≤ n) (p : ℕ) :
    ℓ.factorization p ≤ Nat.log p n := by
  by_cases hp : p.Prime
  · exact Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hℓ).trans hle)
  · simp [Nat.factorization_eq_zero_of_not_prime ℓ hp]

/-- For `p ∈ P`, the exponent of `p` in `r` is at least `Nat.log p n`. -/
theorem log_le_factorization_bigR {n B : ℕ} {Ls : Finset ℕ} {p : ℕ} (hp : p ∈ bigP n B Ls) :
    Nat.log p n ≤ (bigR n B Ls).factorization p :=
  ((Finset.mem_filter.mp hp).2.1.pow_dvd_iff_le_factorization (bigR_pos n B Ls).ne').mp
    (Finset.dvd_prod_of_mem _ hp)

/-- Every cycle length `0 < ℓ ≤ n` in `Ls` divides `r · q²` for some `q ∈ Q' = Q ∪ {1}`:
`q = 1` if all prime factors of `ℓ` lie in `P`, and otherwise `q` is the unique prime factor of
`ℓ` outside `P` (which then divides `ℓ` exactly once). -/
theorem dvd_bigR_mul_sq (n B : ℕ) (Ls : Finset ℕ) {ℓ : ℕ} (hℓ : ℓ ∈ Ls) (hpos : 0 < ℓ)
    (hle : ℓ ≤ n) : ∃ q ∈ repairedQ n B Ls, ℓ ∣ bigR n B Ls * q ^ 2 := by
  have hℓ0 : ℓ ≠ 0 := hpos.ne'
  have hr0 : bigR n B Ls ≠ 0 := (bigR_pos n B Ls).ne'
  have hdle : ∀ d, d ∣ ℓ → d ≤ n := fun d hd => (Nat.le_of_dvd hpos hd).trans hle
  by_cases hall : ∀ p, p.Prime → p ∣ ℓ → p ∈ bigP n B Ls
  · refine ⟨1, Finset.mem_insert_self _ _, ?_⟩
    rw [one_pow, Nat.mul_one]
    refine (Nat.factorization_prime_le_iff_dvd hℓ0 hr0).mp fun p hp => ?_
    by_cases hd : p ∣ ℓ
    · exact (factorization_le_log hℓ0 hle p).trans (log_le_factorization_bigR (hall p hp hd))
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  · push Not at hall
    obtain ⟨p₀, hp₀, hd₀, hn₀⟩ := hall
    have hp₀n : p₀ ≤ n := hdle p₀ hd₀
    have hB₀ : B ≤ p₀ := by
      by_contra h
      exact hn₀ (mem_bigP_of hp₀n hp₀ (Or.inl (by omega)))
    have hpair : ∀ q, q.Prime → B ≤ q → p₀ * q ∣ ℓ → False := fun q hq hBq hdq =>
      hn₀ (mem_bigP_of hp₀n hp₀ (Or.inr ⟨ℓ, hℓ, q,
        Finset.mem_range.mpr (Nat.lt_succ_of_le (hdle q ((dvd_mul_left q p₀).trans hdq))),
        hq, hBq, hdq⟩))
    have hother : ∀ p, p.Prime → p ∣ ℓ → p ≠ p₀ → p ∈ bigP n B Ls := by
      intro p hp hd hne
      by_contra hnp
      have hBp : B ≤ p := by
        by_contra h
        exact hnp (mem_bigP_of (hdle p hd) hp (Or.inl (by omega)))
      exact hpair p hp hBp
        (Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp₀ hp).2 (Ne.symm hne)) hd₀ hd)
    have hsq : ℓ.factorization p₀ ≤ 1 := by
      by_contra h
      push Not at h
      exact hpair p₀ hp₀ hB₀ (by
        rw [← pow_two]
        exact (hp₀.pow_dvd_iff_le_factorization hℓ0).mpr (by omega))
    refine ⟨p₀, Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp₀n), hp₀, hn₀⟩), ?_⟩
    have hrq0 : bigR n B Ls * p₀ ^ 2 ≠ 0 := Nat.mul_ne_zero hr0 (pow_ne_zero _ hp₀.ne_zero)
    refine (Nat.factorization_prime_le_iff_dvd hℓ0 hrq0).mp fun p hp => ?_
    have hr_le : (bigR n B Ls).factorization p ≤ (bigR n B Ls * p₀ ^ 2).factorization p :=
      (Nat.factorization_le_iff_dvd hr0 hrq0).mpr (dvd_mul_right _ _) p
    by_cases hd : p ∣ ℓ
    · by_cases hpp : p = p₀
      · rw [hpp]
        have h2 : 2 ≤ (bigR n B Ls * p₀ ^ 2).factorization p₀ :=
          (hp₀.pow_dvd_iff_le_factorization hrq0).mp (dvd_mul_left _ _)
        omega
      · exact (factorization_le_log hℓ0 hle p).trans
          ((log_le_factorization_bigR (hother p hp hd hpp)).trans hr_le)
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

/-- Negative control, parametric form: if `n < B`, every prime `p ≤ n` is small, so the printed
index set `Q` is empty and the printed set `X = {r q² : q ∈ Q}` has no elements at all. -/
theorem printedQ_eq_empty_of_lt {n B : ℕ} (Ls : Finset ℕ) (h : n < B) : printedQ n B Ls = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro p hp
  simp only [printedQ, Finset.mem_filter, Finset.mem_range] at hp
  exact hp.2.2 (mem_bigP_of (by omega) hp.2.1 (Or.inl (by omega)))

/-- For sufficiently large `n` relative to `B`, the printed construction is not affected:
when `9 ≤ B`, `8 * 2 ^ 16 ≤ n`, `8 * B ≤ n`, and all cycle lengths lie in `(0, n]`,
`Raskin18TournamentAndChebyshevCore.centralBinom_chebyshev_bound` supplies a prime
`p ∈ [n / 8, n]`. Since `B ≤ n / 8 ≤ p` and `9 * p > n`, `p` is neither small nor paired with
any prime `q ≥ B` dividing a length `≤ n`, so `p ∈ printedQ n B Ls`. -/
theorem printedQ_nonempty {n B : ℕ} (Ls : Finset ℕ) (hB : 9 ≤ B)
    (hn : 8 * 2 ^ 16 ≤ n) (hBn : 8 * B ≤ n) (hLs : ∀ ℓ ∈ Ls, 0 < ℓ ∧ ℓ ≤ n) :
    (printedQ n B Ls).Nonempty := by
  set M := n / 8
  have hM16 : 2 ^ 16 ≤ M := by omega
  have hM1 : 1 ≤ M := le_trans (by decide) hM16
  have hcard_pos :
      0 < (PNP.Raskin18TournamentAndChebyshevCore.primesInInterval M (8 * M)).card := by
    by_contra h0
    have hzero :
        (PNP.Raskin18TournamentAndChebyshevCore.primesInInterval M (8 * M)).card = 0 := by
      omega
    have hcb := PNP.Raskin18TournamentAndChebyshevCore.centralBinom_chebyshev_bound hM1
    rw [hzero, add_zero] at hcb
    set s := Nat.sqrt (8 * M)
    have hs_sq : s ^ 2 ≤ 8 * M := by simpa [sq] using Nat.sqrt_le (8 * M)
    have hM_lt_sq : 8 * M < (s + 1) ^ 2 := by
      have := Nat.lt_succ_sqrt (8 * M); simpa [sq] using this
    have hs_ge : 724 ≤ s := by
      have : 724 ^ 2 ≤ 8 * M := by omega
      exact Nat.le_sqrt.mpr (by simpa [sq] using this)
    have h8M1 : 8 * M + 1 ≤ (8 * M) ^ 2 := by nlinarith
    have hlog_pow : 8 * M < 2 ^ (Nat.log 2 (8 * M) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) (8 * M)
    set L := Nat.log 2 (8 * M) + 1
    have hpow_le : (8 * M + 1) * (8 * M) ^ s ≤ 2 ^ (L * (s + 2)) := by
      calc (8 * M + 1) * (8 * M) ^ s
          ≤ (8 * M) ^ 2 * (8 * M) ^ s := Nat.mul_le_mul_right _ h8M1
        _ = (8 * M) ^ (s + 2) := by rw [← pow_add, add_comm]
        _ ≤ (2 ^ L) ^ (s + 2) := Nat.pow_le_pow_left hlog_pow.le _
        _ = 2 ^ (L * (s + 2)) := by rw [← pow_mul]
    have hL_le_s : 16 * L ≤ s := by
      set t := s / 16
      have ht45 : 45 ≤ t := by omega
      have ht_pow : (s + 1) ^ 2 < 2 ^ t := by
        have hs1 : s + 1 ≤ 8 * (4 * (t - 6)) := by omega
        have h4 := PNP.Raskin18TournamentAndChebyshevCore.four_mul_sq_lt_two_pow (t - 6) (by omega)
        calc (s + 1) ^ 2 ≤ (8 * (4 * (t - 6))) ^ 2 := Nat.pow_le_pow_left hs1 2
          _ = 64 * (4 * (t - 6)) ^ 2 := by ring
          _ < 64 * 2 ^ (t - 6) := Nat.mul_lt_mul_of_pos_left h4 (by decide)
          _ = 2 ^ 6 * 2 ^ (t - 6) := by norm_num
          _ = 2 ^ t := by rw [← pow_add]; congr 1; omega
      have h8M_lt : 8 * M < 2 ^ t := lt_trans hM_lt_sq ht_pow
      have hlog_lt : Nat.log 2 (8 * M) < t :=
        (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr h8M_lt
      omega
    have hL_bound : L * (s + 2) < 6 * M := by
      have : 16 * (L * (s + 2)) ≤ s * (s + 2) := by
        calc 16 * (L * (s + 2)) = (16 * L) * (s + 2) := by ring
          _ ≤ s * (s + 2) := Nat.mul_le_mul_right _ hL_le_s
      nlinarith
    have hpow_lt : 2 ^ (L * (s + 2)) < 2 ^ (6 * M) :=
      Nat.pow_lt_pow_right (by decide) hL_bound
    exact not_lt_of_ge hcb (lt_of_le_of_lt hpow_le hpow_lt)
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp hcard_pos
  simp only [PNP.Raskin18TournamentAndChebyshevCore.primesInInterval, Finset.mem_filter,
    Finset.mem_Icc] at hp_mem
  obtain ⟨⟨hMp, hp8M⟩, hp⟩ := hp_mem
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, ?_⟩⟩
  intro hmem
  simp only [bigP, Finset.mem_filter, Finset.mem_range] at hmem
  rcases hmem.2.2 with h | ⟨ℓ, hℓ, q, -, -, hBq, hd⟩
  · omega
  · have h1 := hLs ℓ hℓ
    have h2 : p * 9 ≤ p * q := Nat.mul_le_mul_left p (by omega)
    have h3 : p * q ≤ ℓ := Nat.le_of_dvd h1.1 hd
    omega

/-- Positivity of the comparison lengths `r · q²` over the repaired index set. -/
theorem repaired_len_pos (n B : ℕ) (Ls : Finset ℕ) :
    ∀ q ∈ (repairedQ n B Ls).toList, 0 < bigR n B Ls * q ^ 2 := fun _ hq =>
  Nat.mul_pos (bigR_pos n B Ls) (pow_pos (repairedQ_pos (Finset.mem_toList.mp hq)) 2)

/-- Positivity of the comparison lengths `r · q²` over the printed index set. -/
theorem printed_len_pos (n B : ℕ) (Ls : Finset ℕ) :
    ∀ q ∈ (printedQ n B Ls).toList, 0 < bigR n B Ls * q ^ 2 := fun q hq =>
  repaired_len_pos n B Ls q
    (Finset.mem_toList.mpr (Finset.mem_insert_of_mem (Finset.mem_toList.mp hq)))

/-- The repaired comparison normal form: one merged cycle of length `r · q²` per `q ∈ Q'`. -/
noncomputable def repairedCNF (C : ChrobakNormalFormXNFA) (n B : ℕ) (Ls : Finset ℕ) : ChrobakNormalFormXNFA :=
  comparisonNormalForm C (fun q => bigR n B Ls * q ^ 2) (repairedQ n B Ls).toList
    (repaired_len_pos n B Ls)

/-- The printed comparison normal form: one merged cycle of length `r · q²` per `q ∈ Q`. -/
noncomputable def printedCNF (C : ChrobakNormalFormXNFA) (n B : ℕ) (Ls : Finset ℕ) : ChrobakNormalFormXNFA :=
  comparisonNormalForm C (fun q => bigR n B Ls * q ^ 2) (printedQ n B Ls).toList
    (printed_len_pos n B Ls)

/-- The repaired comparison normal form has the same language as `C`, for every `n` and `B`,
provided all cycle lengths of `C` lie in `Ls` and are at most `n`. -/
theorem lang_repairedCNF (C : ChrobakNormalFormXNFA) (n B : ℕ) (Ls : Finset ℕ)
    (hLs : ∀ c ∈ C.cycles, c.len ∈ Ls) (hle : ∀ c ∈ C.cycles, c.len ≤ n) :
    lang (repairedCNF C n B Ls) = lang C :=
  lang_comparisonNormalForm C _ _ _ fun c hc =>
    dvd_bigR_mul_sq n B Ls (hLs c hc) c.len_pos (hle c hc)

/-- When the printed `Q` is nonempty (e.g. by `printedQ_nonempty`), the printed comparison
normal form also has the language of `C`: lengths dividing `r` divide every `r q²`. -/
theorem printedCNF_lang (C : ChrobakNormalFormXNFA) (n B : ℕ) (Ls : Finset ℕ)
    (hLs : ∀ c ∈ C.cycles, c.len ∈ Ls) (hle : ∀ c ∈ C.cycles, c.len ≤ n)
    (hne : (printedQ n B Ls).Nonempty) : lang (printedCNF C n B Ls) = lang C := by
  obtain ⟨q₀, hq₀⟩ := hne
  refine lang_comparisonNormalForm C _ _ _ fun c hc => ?_
  obtain ⟨q, hq, hd⟩ := dvd_bigR_mul_sq n B Ls (hLs c hc) c.len_pos (hle c hc)
  rcases Finset.mem_insert.mp hq with rfl | hq
  · refine ⟨q₀, hq₀, hd.trans ?_⟩
    rw [one_pow, Nat.mul_one]
    exact dvd_mul_right _ _
  · exact ⟨q, hq, hd⟩

/-- The one-state unary automaton with an accepting self-loop; it accepts every length. -/
def univNFA : UnaryXNFA Unit where
  start := ()
  step _ _ := true
  accept _ := true

/-- `univNFA` has exactly one path of every length. -/
theorem univNFA_pathCount (k : ℕ) : univNFA.pathCount () k () = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [UnaryXNFA.pathCount_succ, Fintype.sum_unique]
      exact ih

/-- `univNFA` accepts every length (as an NFA). -/
theorem univNFA_accepts (z : ℕ) : 0 < univNFA.acceptPathCount z := by
  have h : univNFA.acceptPathCount z = 1 := by
    unfold UnaryXNFA.acceptPathCount UnaryXNFA.acceptPathCountFrom
    rw [Fintype.sum_unique]
    exact univNFA_pathCount z
  omega

/-- Negative control for the printed construction: for the one-state universal automaton
(`n = 1`) and every threshold `B` and every Chrobak normal form `C` of it, the printed `Q` is
empty, so the printed comparison normal form has no cycles and rejects the length
`C.tailLen + 1`, which the automaton accepts. -/
theorem printedCNF_negative_control (C : ChrobakNormalFormXNFA)
    (hC : ∀ z, 0 < univNFA.acceptPathCount z ↔ lang C z = true) (B : ℕ) (Ls : Finset ℕ) :
    Fintype.card Unit = 1 ∧ printedQ (Fintype.card Unit) B Ls = ∅ ∧
      lang C (C.tailLen + 1) = true ∧
      lang (printedCNF C (Fintype.card Unit) B Ls) (C.tailLen + 1) = false := by
  have hQ : printedQ 1 B Ls = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    simp only [printedQ, Finset.mem_filter, Finset.mem_range] at hp
    have := hp.2.1.two_le
    omega
  rw [Fintype.card_unit]
  refine ⟨rfl, hQ, (hC _).mp (univNFA_accepts _), ?_⟩
  have hnot : ¬ C.tailLen + 1 ≤ (printedCNF C 1 B Ls).tailLen := by
    simp [printedCNF, comparisonNormalForm]
  have hcyc : ∀ y, cycAccepts (printedCNF C 1 B Ls).cycles y ≠ true := by
    intro y
    rw [printedCNF, Ne, cycAccepts_comparisonNormalForm]
    simp [hQ]
  simp only [lang, hnot, dite_false]
  simpa using hcyc _

/-! ## Section 6: Size bookkeeping in `ℕ` -/

/-- `r ≤ n ^ |P|`, since every factor `p ^ Nat.log p n` is at most `n`. -/
theorem bigR_le_pow (n B : ℕ) (Ls : Finset ℕ) (hn : 0 < n) :
    bigR n B Ls ≤ n ^ (bigP n B Ls).card :=
  Finset.prod_le_pow_card _ _ _ fun p _ => Nat.pow_log_le_self p hn.ne'

/-- A positive number `ℓ` has at most `log₂ ℓ` distinct prime factors. -/
theorem card_primeFactors_le_log {ℓ : ℕ} (hℓ : ℓ ≠ 0) : ℓ.primeFactors.card ≤ Nat.log 2 ℓ := by
  apply Nat.le_log_of_pow_le one_lt_two
  calc 2 ^ ℓ.primeFactors.card ≤ ∏ p ∈ ℓ.primeFactors, p :=
        Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ ℓ := Nat.le_of_dvd (Nat.pos_of_ne_zero hℓ) (Nat.prod_primeFactors_dvd ℓ)

/-- `|P| ≤ B + (S / B²) · log₂ n` when the cycle lengths in `Ls` lie in `(0, n]` and sum to at
most `S`: the primes below `B` number at most `B`, and every other prime of `P` divides one of
the at most `S / B²` lengths `ℓ ≥ B²`, each of which has at most `log₂ n` prime factors. -/
theorem card_bigP_le (n B : ℕ) (Ls : Finset ℕ) (hB : 1 ≤ B) (hLs : ∀ ℓ ∈ Ls, 0 < ℓ ∧ ℓ ≤ n)
    (S : ℕ) (hS : ∑ ℓ ∈ Ls, ℓ ≤ S) : (bigP n B Ls).card ≤ B + S / B ^ 2 * Nat.log 2 n := by
  set big := Ls.filter fun ℓ => B ^ 2 ≤ ℓ
  have hsub : bigP n B Ls ⊆ Finset.range B ∪ big.biUnion Nat.primeFactors := by
    intro p hp
    simp only [bigP, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨-, hpp, hor⟩ := hp
    rw [Finset.mem_union, Finset.mem_range, Finset.mem_biUnion]
    by_cases hpB : p < B
    · exact Or.inl hpB
    · right
      rcases hor with h | ⟨ℓ, hℓ, q, -, -, hBq, hd⟩
      · exact absurd h hpB
      · have hℓpos := (hLs ℓ hℓ).1
        refine ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, ?_⟩,
          Nat.mem_primeFactors.mpr ⟨hpp, (dvd_mul_right p q).trans hd, hℓpos.ne'⟩⟩
        calc B ^ 2 = B * B := sq B
          _ ≤ p * q := Nat.mul_le_mul (by omega) hBq
          _ ≤ ℓ := Nat.le_of_dvd hℓpos hd
  have hbigcard : big.card ≤ S / B ^ 2 := by
    rw [Nat.le_div_iff_mul_le (pow_pos (by omega) 2)]
    calc big.card * B ^ 2 = ∑ _ℓ ∈ big, B ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ ℓ ∈ big, ℓ := Finset.sum_le_sum fun ℓ hℓ => (Finset.mem_filter.mp hℓ).2
      _ ≤ ∑ ℓ ∈ Ls, ℓ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ S := hS
  calc (bigP n B Ls).card ≤ (Finset.range B ∪ big.biUnion Nat.primeFactors).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range B).card + (big.biUnion Nat.primeFactors).card := Finset.card_union_le _ _
    _ ≤ B + ∑ _ℓ ∈ big, Nat.log 2 n := by
        rw [Finset.card_range]
        refine Nat.add_le_add_left (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun ℓ hℓ => ?_)) B
        have h := hLs ℓ (Finset.mem_filter.mp hℓ).1
        exact (card_primeFactors_le_log h.1.ne').trans (Nat.log_mono_right h.2)
    _ = B + big.card * Nat.log 2 n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ B + S / B ^ 2 * Nat.log 2 n := Nat.add_le_add_left (Nat.mul_le_mul_right _ hbigcard) B

/-- The set of primes strictly below `B`. -/
def primesBelow (B : ℕ) : Finset ℕ :=
  (Finset.range B).filter Nat.Prime

/-- Pure-`ℕ` Erdős-Chebyshev prime-counting upper bound (pure `ℕ`): for `B ≥ 4`,
`(primesBelow B).card * Nat.log 2 (Nat.sqrt B) ≤ 2 * B + Nat.sqrt B * Nat.log 2 (Nat.sqrt B)`.
Proved directly from `erdos_primorial_le_four_pow` (`∏_{p ≤ B} p ≤ 4 ^ B`). -/
theorem card_primesBelow_chebyshev_ub {B : ℕ} (hB : 4 ≤ B) :
    (primesBelow B).card * Nat.log 2 (Nat.sqrt B) ≤
      2 * B + Nat.sqrt B * Nat.log 2 (Nat.sqrt B) := by
  set sqB := Nat.sqrt B
  have hsqB2 : 2 ≤ sqB := by
    have : 2 ^ 2 ≤ B := by omega
    exact Nat.le_sqrt.mpr (by simpa [sq] using this)
  set hi := (primesBelow B).filter (fun p => sqB ≤ p)
  set lo := (primesBelow B).filter (fun p => p < sqB)
  have hpart : (primesBelow B).card = hi.card + lo.card := by
    have hunion : hi ∪ lo = primesBelow B := by
      ext p
      simp only [hi, lo, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hle : sqB ≤ p
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr ⟨h, by omega⟩
    have hdisj : Disjoint hi lo := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [hi, lo, Finset.mem_filter] at hp1 hp2
      omega
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hlo_le : lo.card ≤ sqB := by
    calc lo.card ≤ (Finset.range sqB).card := by
          apply Finset.card_le_card
          intro p hp
          simp only [lo, primesBelow, Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact hp.2
      _ = sqB := Finset.card_range sqB
  have hprod_le : sqB ^ hi.card ≤ 4 ^ B := by
    calc sqB ^ hi.card = ∏ _p ∈ hi, sqB := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ hi, p := Finset.prod_le_prod (fun p hp => (Finset.mem_filter.mp hp).2)
      _ ≤ ∏ p ∈ (Finset.range (B + 1)).filter Nat.Prime, p := by
          apply Finset.prod_le_prod_of_subset_of_one_le
          · intro p hp
            simp only [hi, primesBelow, Finset.mem_filter, Finset.mem_range] at hp ⊢
            exact ⟨by omega, hp.1.2⟩
          · intro p hp _
            simp only [Finset.mem_filter] at hp
            exact hp.2.one_lt.le
      _ ≤ 4 ^ B := PNP.Raskin18TournamentAndChebyshevCore.erdos_primorial_le_four_pow B
  have hpow2 : 2 ^ (hi.card * Nat.log 2 sqB) ≤ 2 ^ (2 * B) := by
    calc 2 ^ (hi.card * Nat.log 2 sqB)
        = (2 ^ Nat.log 2 sqB) ^ hi.card := by rw [mul_comm, pow_mul]
      _ ≤ sqB ^ hi.card := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
      _ ≤ 4 ^ B := hprod_le
      _ = (2 ^ 2) ^ B := by norm_num
      _ = 2 ^ (2 * B) := by rw [← pow_mul]
  have hhi_mul : hi.card * Nat.log 2 sqB ≤ 2 * B :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow2
  calc (primesBelow B).card * Nat.log 2 sqB
      = (hi.card + lo.card) * Nat.log 2 sqB := by rw [hpart]
    _ = hi.card * Nat.log 2 sqB + lo.card * Nat.log 2 sqB := by ring
    _ ≤ 2 * B + sqB * Nat.log 2 sqB :=
        Nat.add_le_add hhi_mul (Nat.mul_le_mul_right _ hlo_le)

/-- Elementary growth lemma: `k * B ^ 2 ≤ 2 * B ^ k` for `B ≥ 2` and `k ≥ 2`. -/
theorem mul_sq_le_two_mul_pow {B k : ℕ} (hB : 2 ≤ B) (hk : 2 ≤ k) :
    k * B ^ 2 ≤ 2 * B ^ k := by
  induction k, hk using Nat.le_induction with
  | base => omega
  | succ m hm ih =>
      have h1 : (m + 1) * B ^ 2 ≤ 2 * (m * B ^ 2) := by
        have : m + 1 ≤ 2 * m := by omega
        calc (m + 1) * B ^ 2 ≤ (2 * m) * B ^ 2 := Nat.mul_le_mul_right (B ^ 2) this
          _ = 2 * (m * B ^ 2) := by ring
      have h2 : 2 * (2 * B ^ m) ≤ 2 * B ^ (m + 1) := by
        rw [pow_succ]
        have : 2 * B ^ m ≤ B ^ m * B := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hB
        omega
      omega

/-- Every length `ℓ > 0` contributing `k` primes `p ≥ B` (each paired with a prime `q ≥ B`
such that `p * q ∣ ℓ`) satisfies `k * B ^ 2 ≤ 2 * ℓ`. -/
theorem card_paired_primes_mul_sq_le {ℓ B : ℕ} (hℓ : 0 < ℓ) (hB : 2 ≤ B)
    (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ B ≤ p ∧ ∃ q, q.Prime ∧ B ≤ q ∧ p * q ∣ ℓ) :
    T.card * B ^ 2 ≤ 2 * ℓ := by
  rcases Nat.lt_or_ge T.card 2 with hlt | hge
  · rcases Nat.eq_zero_or_pos T.card with h0 | h1
    · rw [h0]; simp
    · have hcard1 : T.card = 1 := by omega
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨-, hBp, q, -, hBq, hd⟩ := hT p hp
      have hle : B ^ 2 ≤ ℓ := by
        calc B ^ 2 = B * B := sq B
          _ ≤ p * q := Nat.mul_le_mul hBp hBq
          _ ≤ ℓ := Nat.le_of_dvd hℓ hd
      rw [hcard1, one_mul]
      omega
  · have hprod_dvd : (∏ p ∈ T, p) ∣ ℓ := by
      clear hge
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
          rw [Finset.prod_insert has]
          have ha := hT a (Finset.mem_insert_self a s)
          have hadvd : a ∣ ℓ := (dvd_mul_right a _).trans ha.2.2.choose_spec.2.2
          have hsdvd : (∏ p ∈ s, p) ∣ ℓ :=
            ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
          have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
            Nat.Coprime.prod_right fun p hp =>
              (Nat.coprime_primes ha.1 (hT p (Finset.mem_insert_of_mem hp)).1).mpr
                (fun heq => has (heq ▸ hp))
          exact hcop.mul_dvd_of_dvd_of_dvd hadvd hsdvd
    have hpow_le : B ^ T.card ≤ ℓ := by
      calc B ^ T.card = ∏ _p ∈ T, B := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ T, p := Finset.prod_le_prod (fun p hp => (hT p hp).2.1)
        _ ≤ ℓ := Nat.le_of_dvd hℓ hprod_dvd
    exact (mul_sq_le_two_mul_pow hB hge).trans (Nat.mul_le_mul_left 2 hpow_le)

/-- Tight bound on `|P|` without an extra `log n` factor on paired large primes:
`(bigP n B Ls).card ≤ (primesBelow B).card + 2 * S / B ^ 2` for `B ≥ 2`. -/
theorem card_bigP_le_tight (n B : ℕ) (Ls : Finset ℕ) (hB : 2 ≤ B)
    (hLs : ∀ ℓ ∈ Ls, 0 < ℓ ∧ ℓ ≤ n) (S : ℕ) (hS : ∑ ℓ ∈ Ls, ℓ ≤ S) :
    (bigP n B Ls).card ≤ (primesBelow B).card + 2 * S / B ^ 2 := by
  classical
  let paired : ℕ → Finset ℕ := fun ℓ =>
    (bigP n B Ls).filter fun p => B ≤ p ∧ ∃ q, q.Prime ∧ B ≤ q ∧ p * q ∣ ℓ
  have hsub : bigP n B Ls ⊆ primesBelow B ∪ Ls.biUnion paired := by
    intro p hp
    simp only [bigP, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpn, hpp, hor⟩ := hp
    rw [Finset.mem_union, Finset.mem_biUnion]
    by_cases hpB : p < B
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpB, hpp⟩)
    · right
      rcases hor with h | ⟨ℓ, hℓ, q, hqn, hqp, hBq, hd⟩
      · exact absurd h hpB
      · exact ⟨ℓ, hℓ, Finset.mem_filter.mpr
          ⟨mem_bigP_of (by omega) hpp (Or.inr ⟨ℓ, hℓ, q, Finset.mem_range.mpr hqn, hqp, hBq, hd⟩),
            by omega, q, hqp, hBq, hd⟩⟩
  have hsum_paired : (∑ ℓ ∈ Ls, (paired ℓ).card) * B ^ 2 ≤ 2 * S := by
    rw [Finset.sum_mul]
    calc ∑ ℓ ∈ Ls, (paired ℓ).card * B ^ 2
        ≤ ∑ ℓ ∈ Ls, 2 * ℓ := Finset.sum_le_sum fun ℓ hℓ => by
          apply card_paired_primes_mul_sq_le (hLs ℓ hℓ).1 hB (paired ℓ)
          intro p hp
          simp only [paired, bigP, Finset.mem_filter] at hp
          exact ⟨hp.1.2.1, hp.2.1, hp.2.2⟩
      _ = 2 * ∑ ℓ ∈ Ls, ℓ := by rw [← Finset.mul_sum]
      _ ≤ 2 * S := Nat.mul_le_mul_left 2 hS
  have hbi_le : (Ls.biUnion paired).card ≤ 2 * S / B ^ 2 := by
    refine Finset.card_biUnion_le.trans ?_
    exact (Nat.le_div_iff_mul_le (pow_pos (by omega) 2)).mpr hsum_paired
  calc (bigP n B Ls).card ≤ (primesBelow B ∪ Ls.biUnion paired).card := Finset.card_le_card hsub
    _ ≤ (primesBelow B).card + (Ls.biUnion paired).card := Finset.card_union_le _ _
    _ ≤ (primesBelow B).card + 2 * S / B ^ 2 := Nat.add_le_add_left hbi_le _

/-- Pure-`ℕ` Theorem 2 exponent inequalities combining `bigR_le_pow`, `card_bigP_le_tight`, and
`card_primesBelow_chebyshev_ub`. -/
theorem bigR_theorem2_exponent_bound (n B : ℕ) (Ls : Finset ℕ) (hn : 2 ≤ n) (hB : 4 ≤ B)
    (hLs : ∀ ℓ ∈ Ls, 0 < ℓ ∧ ℓ ≤ n) (S : ℕ) (hS : ∑ ℓ ∈ Ls, ℓ ≤ S) :
    bigR n B Ls ≤ 2 ^ ((Nat.log 2 n + 1) * (bigP n B Ls).card) ∧
      (bigP n B Ls).card * Nat.log 2 (Nat.sqrt B) ≤
        2 * B + Nat.sqrt B * Nat.log 2 (Nat.sqrt B) +
          (2 * S / B ^ 2) * Nat.log 2 (Nat.sqrt B) := by
  constructor
  · have hr := bigR_le_pow n B Ls (by omega)
    have hn_le : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by decide) n).le
    calc bigR n B Ls ≤ n ^ (bigP n B Ls).card := hr
      _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ (bigP n B Ls).card := Nat.pow_le_pow_left hn_le _
      _ = 2 ^ ((Nat.log 2 n + 1) * (bigP n B Ls).card) := by rw [← pow_mul]
  · have hP := card_bigP_le_tight n B Ls (by omega) hLs S hS
    have hπ := card_primesBelow_chebyshev_ub hB
    set lB := Nat.log 2 (Nat.sqrt B)
    calc (bigP n B Ls).card * lB
        ≤ ((primesBelow B).card + 2 * S / B ^ 2) * lB := Nat.mul_le_mul_right _ hP
      _ = (primesBelow B).card * lB + (2 * S / B ^ 2) * lB := by ring
      _ ≤ (2 * B + Nat.sqrt B * lB) + (2 * S / B ^ 2) * lB := Nat.add_le_add_right hπ _

/-- **Pure-`ℕ` `2 ^ O((n log n) ^ (1/3))` modulus bound (Theorem 2).**
For every `n ≥ 64` and every cycle-length set `Ls ⊆ (0, n]` with `∑ ℓ ∈ Ls, ℓ ≤ 2 * n`,
there exists a threshold `B ≥ 8` (the least integer with `n * Nat.log 2 n ≤ B ^ 3`) such that
`(Nat.log 2 (bigR n B Ls)) ^ 3 ≤ 104 ^ 3 * (n * Nat.log 2 n)`, i.e.
`bigR n B Ls = 2 ^ O((n * log n) ^ (1/3))`. -/
theorem bigR_log_cube_le (n : ℕ) (Ls : Finset ℕ) (hn : 64 ≤ n)
    (hLs : ∀ ℓ ∈ Ls, 0 < ℓ ∧ ℓ ≤ n) (hS : ∑ ℓ ∈ Ls, ℓ ≤ 2 * n) :
    ∃ B : ℕ, 8 ≤ B ∧
      (Nat.log 2 (bigR n B Ls)) ^ 3 ≤ 104 ^ 3 * (n * Nat.log 2 n) := by
  classical
  set L := Nat.log 2 n
  have hL6 : 6 ≤ L := Nat.le_log_of_pow_le (by decide) (by simpa using hn)
  have hex : ∃ b : ℕ, n * L ≤ b ^ 3 := ⟨n * L, by
    have h1 : 1 ≤ n * L := by nlinarith
    calc n * L = n * L * 1 * 1 := by ring
      _ ≤ n * L * (n * L) * (n * L) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h1
      _ = (n * L) ^ 3 := by ring⟩
  set B := Nat.find hex
  have hB_cube : n * L ≤ B ^ 3 := Nat.find_spec hex
  have hB8 : 8 ≤ B := by
    by_contra hlt
    have hB7 : B ≤ 7 := by omega
    have h1 : B ^ 3 ≤ 7 ^ 3 := Nat.pow_le_pow_left hB7 3
    have h2 : 64 * 6 ≤ n * L := Nat.mul_le_mul hn hL6
    omega
  have hB_min : (B - 1) ^ 3 < n * L := by
    have h := Nat.find_min hex (show B - 1 < B by omega)
    omega
  set sqB := Nat.sqrt B
  have hsqB2 : 2 ≤ sqB := by
    have : 2 ^ 2 ≤ B := by omega
    exact Nat.le_sqrt.mpr (by simpa [sq] using this)
  set lB := Nat.log 2 sqB
  have hlB1 : 1 ≤ lB := Nat.le_log_of_pow_le (by decide) (by simpa using hsqB2)
  have hB_lt_sq : B < (sqB + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt B; simpa [sq] using this
  have hsqB_lt_pow : sqB + 1 ≤ 2 ^ (lB + 1) := Nat.lt_pow_succ_log_self (by decide) sqB
  have hB_le_pow : B ≤ 2 ^ (2 * (lB + 1)) := by
    calc B ≤ (sqB + 1) ^ 2 := hB_lt_sq.le
      _ ≤ (2 ^ (lB + 1)) ^ 2 := Nat.pow_le_pow_left hsqB_lt_pow 2
      _ = 2 ^ (2 * (lB + 1)) := by rw [← pow_mul, mul_comm]
  have hn_le_B3 : n ≤ B ^ 3 := le_trans (Nat.le_mul_of_pos_right n (by omega)) hB_cube
  have hL_le : L ≤ 6 * (lB + 1) := by
    have h2L : 2 ^ L ≤ 2 ^ (6 * (lB + 1)) := by
      calc 2 ^ L ≤ n := Nat.pow_log_le_self 2 (by omega)
        _ ≤ B ^ 3 := hn_le_B3
        _ ≤ (2 ^ (2 * (lB + 1))) ^ 3 := Nat.pow_le_pow_left hB_le_pow 3
        _ = 2 ^ (6 * (lB + 1)) := by rw [← pow_mul]; congr 1; ring
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2L
  have hL1_le_13lB : L + 1 ≤ 13 * lB := by omega
  obtain ⟨hr_pow, hP_mul⟩ := bigR_theorem2_exponent_bound n B Ls (by omega) (by omega) hLs (2 * n) hS
  have hlB_le_sqB : lB ≤ sqB :=
    le_trans (Nat.lt_two_pow_self (n := lB)).le (Nat.pow_log_le_self 2 (by omega))
  have hsqB_mul_lB : sqB * lB ≤ B := by
    calc sqB * lB ≤ sqB * sqB := Nat.mul_le_mul_left _ hlB_le_sqB
      _ = sqB ^ 2 := (sq sqB).symm
      _ ≤ B := by simpa [sq] using Nat.sqrt_le B
  have hB_le_n : B ≤ n := by
    apply Nat.find_min' hex
    have hL_le_n : L ≤ n := Nat.log_le_self 2 n
    calc n * L ≤ n * n := Nat.mul_le_mul_left n hL_le_n
      _ ≤ n * n * n := Nat.le_mul_of_pos_right _ (by omega)
      _ = n ^ 3 := by ring
  have hlB_le_L : lB ≤ L := Nat.log_mono_right (le_trans (Nat.sqrt_le_self B) hB_le_n)
  have hterm3 : 4 * n / B ^ 2 * lB ≤ 4 * B := by
    have h1 : 4 * n / B ^ 2 * B ^ 2 ≤ 4 * n := Nat.div_mul_le_self (4 * n) (B ^ 2)
    have h2 : (4 * n / B ^ 2 * lB) * B ^ 2 ≤ (4 * B) * B ^ 2 := by
      calc (4 * n / B ^ 2 * lB) * B ^ 2 = (4 * n / B ^ 2 * B ^ 2) * lB := by ring
        _ ≤ (4 * n) * lB := Nat.mul_le_mul_right _ h1
        _ ≤ (4 * n) * L := Nat.mul_le_mul_left _ hlB_le_L
        _ = 4 * (n * L) := by ring
        _ ≤ 4 * B ^ 3 := Nat.mul_le_mul_left 4 hB_cube
        _ = (4 * B) * B ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_right h2 (pow_pos (by omega) 2)
  have hP_mul_le : (bigP n B Ls).card * lB ≤ 7 * B := by
    have hP_mul' : (bigP n B Ls).card * lB ≤ 2 * B + sqB * lB + 4 * n / B ^ 2 * lB := by
      simpa only [sqB, lB, show 2 * (2 * n) = 4 * n by ring] using hP_mul
    omega
  have hlogR : Nat.log 2 (bigR n B Ls) ≤ (L + 1) * (bigP n B Ls).card := by
    calc Nat.log 2 (bigR n B Ls)
        ≤ Nat.log 2 (2 ^ ((L + 1) * (bigP n B Ls).card)) := Nat.log_mono_right hr_pow
      _ = (L + 1) * (bigP n B Ls).card := Nat.log_pow (by decide) _
  have hlogR_le : Nat.log 2 (bigR n B Ls) ≤ 104 * (B - 1) := by
    calc Nat.log 2 (bigR n B Ls) ≤ (L + 1) * (bigP n B Ls).card := hlogR
      _ ≤ (13 * lB) * (bigP n B Ls).card := Nat.mul_le_mul_right _ hL1_le_13lB
      _ = 13 * ((bigP n B Ls).card * lB) := by ring
      _ ≤ 13 * (7 * B) := Nat.mul_le_mul_left 13 hP_mul_le
      _ ≤ 104 * (B - 1) := by omega
  refine ⟨B, hB8, ?_⟩
  calc (Nat.log 2 (bigR n B Ls)) ^ 3
      ≤ (104 * (B - 1)) ^ 3 := Nat.pow_le_pow_left hlogR_le 3
    _ = 104 ^ 3 * (B - 1) ^ 3 := by ring
    _ ≤ 104 ^ 3 * (n * L) := Nat.mul_le_mul_left _ hB_min.le

/-! ## Section 7: End-to-end inclusion criterion -/

/-- The finite set of cycle lengths occurring in `C₁` or `C₂`. -/
def lengthSet (C₁ C₂ : ChrobakNormalFormXNFA) : Finset ℕ :=
  ((C₁.cycles ++ C₂.cycles).map ChrobakCycle.len).toFinset

/-- Finite stem check: at every common stem position, acceptance by `C₁` implies acceptance
by `C₂`. -/
def stemCheck (C₁ C₂ : ChrobakNormalFormXNFA) : Prop :=
  ∀ z (h₁ : z ≤ C₁.tailLen) (h₂ : z ≤ C₂.tailLen),
    C₁.tailAccept ⟨z, Nat.lt_succ_of_le h₁⟩ = true → C₂.tailAccept ⟨z, Nat.lt_succ_of_le h₂⟩ = true

/-- The CRT criterion on the (repaired) comparison normal forms of `C₁` and `C₂`: cycle
lengths `r · q²`, `q ∈ Q'`, with state acceptance given by `mergedAccept`. -/
def cnfCriterion (C₁ C₂ : ChrobakNormalFormXNFA) (n B : ℕ) : Prop :=
  crtCriterion (bigR n B (lengthSet C₁ C₂)) (fun q => q ^ 2) (repairedQ n B (lengthSet C₁ C₂))
    (fun q s => mergedAccept C₁.cycles (bigR n B (lengthSet C₁ C₂) * q ^ 2) s)
    (fun q s => mergedAccept C₂.cycles (bigR n B (lengthSet C₁ C₂) * q ^ 2) s)

/-- With equal stem lengths, language inclusion splits into the stem check and inclusion of
the cycle parts. -/
theorem lang_incl_iff (C₁ C₂ : ChrobakNormalFormXNFA) (hT : C₁.tailLen = C₂.tailLen) :
    (∀ z, lang C₁ z = true → lang C₂ z = true) ↔
      stemCheck C₁ C₂ ∧ ∀ y, cycAccepts C₁.cycles y = true → cycAccepts C₂.cycles y = true := by
  constructor
  · intro h
    refine ⟨fun z h₁ h₂ ha => ?_, fun y hy => ?_⟩
    · have := h z (by simp [lang, h₁, ha])
      simpa [lang, h₂] using this
    · have hn₁ : ¬ y + C₁.tailLen + 1 ≤ C₁.tailLen := by omega
      have hn₂ : ¬ y + C₁.tailLen + 1 ≤ C₂.tailLen := by omega
      have e₁ : y + C₁.tailLen + 1 - (C₁.tailLen + 1) = y := by omega
      have e₂ : y + C₁.tailLen + 1 - (C₂.tailLen + 1) = y := by omega
      have := h (y + C₁.tailLen + 1) (by simp only [lang, hn₁, dite_false, e₁]; exact hy)
      simpa only [lang, hn₂, dite_false, e₂] using this
  · rintro ⟨hs, hc⟩ z hz
    by_cases h₁ : z ≤ C₁.tailLen
    · have h₂ : z ≤ C₂.tailLen := by omega
      simp only [lang, h₁, h₂, ↓reduceDIte] at hz ⊢
      exact hs z h₁ h₂ hz
    · have h₂ : ¬ z ≤ C₂.tailLen := by omega
      simp only [lang, h₁, h₂, dite_false] at hz ⊢
      rw [← hT]
      exact hc _ hz

/-- Theorem 2, decision criterion for Chrobak normal forms with a common stem: if all cycle
lengths are at most `n`, then for every threshold `B`, `Lang(C₁) ⊆ Lang(C₂)` iff the stem check
and the CRT criterion on the comparison normal forms hold. -/
theorem inclusion_iff_criterion (C₁ C₂ : ChrobakNormalFormXNFA) (hT : C₁.tailLen = C₂.tailLen)
    (n B : ℕ) (hle : ∀ c ∈ C₁.cycles ++ C₂.cycles, c.len ≤ n) :
    (∀ z, lang C₁ z = true → lang C₂ z = true) ↔ stemCheck C₁ C₂ ∧ cnfCriterion C₁ C₂ n B := by
  rw [lang_incl_iff C₁ C₂ hT]
  apply and_congr_right'
  have hcover : ∀ c ∈ C₁.cycles ++ C₂.cycles, ∃ q ∈ repairedQ n B (lengthSet C₁ C₂),
      c.len ∣ bigR n B (lengthSet C₁ C₂) * q ^ 2 := fun c hc =>
    dvd_bigR_mul_sq n B _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)) c.len_pos
      (hle c hc)
  have h₁ := cycAccepts_iff_merged C₁.cycles (fun q => bigR n B (lengthSet C₁ C₂) * q ^ 2)
    (repairedQ n B (lengthSet C₁ C₂)) fun c hc => hcover c (List.mem_append_left _ hc)
  have h₂ := cycAccepts_iff_merged C₂.cycles (fun q => bigR n B (lengthSet C₁ C₂) * q ^ 2)
    (repairedQ n B (lengthSet C₁ C₂)) fun c hc => hcover c (List.mem_append_right _ hc)
  simp only [h₁, h₂]
  exact crt_comparison _ _ _ _ _ (bigR_pos n B _) (fun q hq => pow_pos (repairedQ_pos hq) 2)
    (repairedQ_pairwise_coprime n B _)

/-- The sum of the distinct elements of a list of naturals is at most the list sum. -/
theorem sum_toFinset_le (l : List ℕ) : ∑ x ∈ l.toFinset, x ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.toFinset_cons, List.sum_cons]
      by_cases ha : a ∈ l.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        omega
      · rw [Finset.sum_insert ha]
        omega

/-- Size bookkeeping for two automata: if the cycle lengths of each form sum to at most `n`,
then `|P| ≤ B + (2n / B²) · log₂ n`. -/
theorem card_bigP_le_of_chrobak (C₁ C₂ : ChrobakNormalFormXNFA) (n B : ℕ) (hB : 1 ≤ B)
    (h₁ : (C₁.cycles.map ChrobakCycle.len).sum ≤ n)
    (h₂ : (C₂.cycles.map ChrobakCycle.len).sum ≤ n) :
    (bigP n B (lengthSet C₁ C₂)).card ≤ B + 2 * n / B ^ 2 * Nat.log 2 n := by
  apply card_bigP_le n B _ hB
  · intro ℓ hℓ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hℓ)
    refine ⟨c.len_pos, ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact (List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)).trans h₁
    · exact (List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)).trans h₂
  · calc ∑ ℓ ∈ lengthSet C₁ C₂, ℓ ≤ ((C₁.cycles ++ C₂.cycles).map ChrobakCycle.len).sum :=
          sum_toFinset_le _
      _ = (C₁.cycles.map ChrobakCycle.len).sum + (C₂.cycles.map ChrobakCycle.len).sum := by
          rw [List.map_append, List.sum_append]
      _ ≤ 2 * n := by omega

/-- **Theorem 2 (decision criterion, end-to-end).** For unary NFAs `M₁`, `M₂` (acceptance
`0 < acceptPathCount`) with `n = max |Q₁| |Q₂|` and any threshold `B`, there are Chrobak normal
forms `C₁`, `C₂` with a common stem, recognizing the same languages, whose cycle lengths sum to
at most `n` each, such that `Lang(M₁) ⊆ Lang(M₂)` iff the finite stem check holds and the CRT
criterion holds on the repaired comparison normal forms; moreover `r ≤ n ^ |P|` and
`|P| ≤ B + (2n / B²) · log₂ n`. -/
theorem unary_nfa_inclusion_iff {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂]
    [DecidableEq Q₂] (M₁ : UnaryXNFA Q₁) (M₂ : UnaryXNFA Q₂) (B : ℕ) :
    ∃ C₁ C₂ : ChrobakNormalFormXNFA,
      C₁.tailLen = C₂.tailLen ∧
      (∀ z, 0 < M₁.acceptPathCount z ↔ lang C₁ z = true) ∧
      (∀ z, 0 < M₂.acceptPathCount z ↔ lang C₂ z = true) ∧
      (C₁.cycles.map ChrobakCycle.len).sum ≤ max (Fintype.card Q₁) (Fintype.card Q₂) ∧
      (C₂.cycles.map ChrobakCycle.len).sum ≤ max (Fintype.card Q₁) (Fintype.card Q₂) ∧
      ((∀ z, 0 < M₁.acceptPathCount z → 0 < M₂.acceptPathCount z) ↔
        stemCheck C₁ C₂ ∧ cnfCriterion C₁ C₂ (max (Fintype.card Q₁) (Fintype.card Q₂)) B) ∧
      bigR (max (Fintype.card Q₁) (Fintype.card Q₂)) B (lengthSet C₁ C₂) ≤
        max (Fintype.card Q₁) (Fintype.card Q₂) ^
          (bigP (max (Fintype.card Q₁) (Fintype.card Q₂)) B (lengthSet C₁ C₂)).card ∧
      (1 ≤ B → (bigP (max (Fintype.card Q₁) (Fintype.card Q₂)) B (lengthSet C₁ C₂)).card ≤
        B + 2 * max (Fintype.card Q₁) (Fintype.card Q₂) / B ^ 2 *
          Nat.log 2 (max (Fintype.card Q₁) (Fintype.card Q₂))) := by
  obtain ⟨E₁, -, hsum₁, -, hacc₁⟩ := unaryNFA_to_chrobakNormalForm M₁
  obtain ⟨E₂, -, hsum₂, -, hacc₂⟩ := unaryNFA_to_chrobakNormalForm M₂
  obtain ⟨C₁, C₂, hT₁, hT₂, hl₁, hl₂, hm₁, hm₂⟩ := stem_equalization E₁ E₂
  have hL₁ : ∀ z, 0 < M₁.acceptPathCount z ↔ lang C₁ z = true := fun z => by
    rw [← hacc₁, nfa_accepts_iff_lang, hl₁]
  have hL₂ : ∀ z, 0 < M₂.acceptPathCount z ↔ lang C₂ z = true := fun z => by
    rw [← hacc₂, nfa_accepts_iff_lang, hl₂]
  have hs₁ : (C₁.cycles.map ChrobakCycle.len).sum ≤ max (Fintype.card Q₁) (Fintype.card Q₂) := by
    rw [hm₁]; exact hsum₁.trans (le_max_left _ _)
  have hs₂ : (C₂.cycles.map ChrobakCycle.len).sum ≤ max (Fintype.card Q₁) (Fintype.card Q₂) := by
    rw [hm₂]; exact hsum₂.trans (le_max_right _ _)
  have hlen : ∀ c ∈ C₁.cycles ++ C₂.cycles,
      c.len ≤ max (Fintype.card Q₁) (Fintype.card Q₂) := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact (List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)).trans hs₁
    · exact (List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)).trans hs₂
  have hn : 0 < max (Fintype.card Q₁) (Fintype.card Q₂) :=
    lt_max_of_lt_left (Fintype.card_pos_iff.mpr ⟨M₁.start⟩)
  refine ⟨C₁, C₂, hT₁.trans hT₂.symm, hL₁, hL₂, hs₁, hs₂, ?_, bigR_le_pow _ B _ hn,
    fun hB => card_bigP_le_of_chrobak C₁ C₂ _ B hB hs₁ hs₂⟩
  rw [← inclusion_iff_criterion C₁ C₂ (hT₁.trans hT₂.symm) _ B hlen]
  exact forall_congr' fun z => imp_congr (hL₁ z) (hL₂ z)


/-- **Theorem 2 (end-to-end with the `2 ^ O((n log n) ^ (1/3))` modulus bound).**
For unary NFAs `M₁`, `M₂` with `64 ≤ n = max |Q₁| |Q₂|`, there exist Chrobak normal forms `C₁`, `C₂`
with equal stem lengths and a threshold `B ≥ 8` such that `Lang(M₁) ⊆ Lang(M₂)` holds iff the
stem check and CRT comparison criterion hold, while the comparison modulus `r` satisfies
`(Nat.log 2 r) ^ 3 ≤ 104 ^ 3 * (n * Nat.log 2 n)`. -/
theorem theorem2_unary_nfa_inclusion_subexp {Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (M₁ : UnaryXNFA Q₁) (M₂ : UnaryXNFA Q₂)
    (hn : 64 ≤ max (Fintype.card Q₁) (Fintype.card Q₂)) :
    let n := max (Fintype.card Q₁) (Fintype.card Q₂)
    ∃ C₁ C₂ : ChrobakNormalFormXNFA, ∃ B : ℕ,
      8 ≤ B ∧ C₁.tailLen = C₂.tailLen ∧
      ((∀ z, 0 < M₁.acceptPathCount z → 0 < M₂.acceptPathCount z) ↔
        stemCheck C₁ C₂ ∧ cnfCriterion C₁ C₂ n B) ∧
      (Nat.log 2 (bigR n B (lengthSet C₁ C₂))) ^ 3 ≤ 104 ^ 3 * (n * Nat.log 2 n) := by
  intro n
  obtain ⟨E₁, -, hsum₁, -, hacc₁⟩ := unaryNFA_to_chrobakNormalForm M₁
  obtain ⟨E₂, -, hsum₂, -, hacc₂⟩ := unaryNFA_to_chrobakNormalForm M₂
  obtain ⟨C₁, C₂, hT₁, hT₂, hl₁, hl₂, hm₁, hm₂⟩ := stem_equalization E₁ E₂
  have hL₁ : ∀ z, 0 < M₁.acceptPathCount z ↔ lang C₁ z = true := fun z => by
    rw [← hacc₁, nfa_accepts_iff_lang, hl₁]
  have hL₂ : ∀ z, 0 < M₂.acceptPathCount z ↔ lang C₂ z = true := fun z => by
    rw [← hacc₂, nfa_accepts_iff_lang, hl₂]
  have hs₁ : (C₁.cycles.map ChrobakCycle.len).sum ≤ n := by
    rw [hm₁]; exact hsum₁.trans (le_max_left _ _)
  have hs₂ : (C₂.cycles.map ChrobakCycle.len).sum ≤ n := by
    rw [hm₂]; exact hsum₂.trans (le_max_right _ _)
  have hlen : ∀ c ∈ C₁.cycles ++ C₂.cycles, c.len ≤ n := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact (List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)).trans hs₁
    · exact (List.le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)).trans hs₂
  have hLs : ∀ ℓ ∈ lengthSet C₁ C₂, 0 < ℓ ∧ ℓ ≤ n := by
    intro ℓ hℓ
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hℓ)
    exact ⟨c.len_pos, hlen c hc⟩
  have hS : ∑ ℓ ∈ lengthSet C₁ C₂, ℓ ≤ 2 * n := by
    calc ∑ ℓ ∈ lengthSet C₁ C₂, ℓ ≤ ((C₁.cycles ++ C₂.cycles).map ChrobakCycle.len).sum :=
          sum_toFinset_le _
      _ = (C₁.cycles.map ChrobakCycle.len).sum + (C₂.cycles.map ChrobakCycle.len).sum := by
          rw [List.map_append, List.sum_append]
      _ ≤ 2 * n := by omega
  obtain ⟨B, hB8, hcube⟩ := bigR_log_cube_le n (lengthSet C₁ C₂) hn hLs hS
  refine ⟨C₁, C₂, B, hB8, hT₁.trans hT₂.symm, ?_, hcube⟩
  rw [← inclusion_iff_criterion C₁ C₂ (hT₁.trans hT₂.symm) n B hlen]
  exact forall_congr' fun z => imp_congr (hL₁ z) (hL₂ z)

end PNP.CzerwinskiDGHJSS23NFAComparisonTheorem
