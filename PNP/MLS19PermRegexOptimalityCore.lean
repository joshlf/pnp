/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MF71AutomataSuccinctnessCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Molina Lovett–Shallit (`2019`) Permutation Regular Expressions: Core Construction and Structural Optimality

This module formalizes the syntactic, combinatorial, and structural-induction core of Antonio Molina
Lovett and Jeffrey Shallit, *Optimal Regular Expressions for Permutations*, 46th International
Colloquium on Automata, Languages, and Programming (*ICALP 2019*), LIPIcs Vol. 132, Art. 121,
pp. 121:1–121:12 (`https://doi.org/10.4230/LIPIcs.ICALP.2019.121`,
`https://doi.org/10.48550/arXiv.1812.06347`):

1. **Alphabetic length and permutation languages (`Section 1`):** `alphLen` counts alphabet-symbol
   occurrences (`RegularExpression.char`) and is bounded by `MF71AutomataSuccinctnessCore.regexSize`.
   `permLang S` denotes all duplicate-free words over the exact symbol set `S`, with finite listing
   `permFinset S` of exact cardinality `|S|!`.
2. **Divide-and-conquer regular expression `R_n` and recurrence `f(n)` (`Section 2`):**
   `permRegexList`, `permRegex`, and `permRegexFin n` construct the divide-and-conquer expression
   splitting every alphabet of size `n ≥ 2` into subsets of size `⌊n/2⌋` and `⌈n/2⌉`, recognizing
   `permLang` with exact alphabetic length `permOptLen n` (OEIS A320460), verified for `n = 1..10`
   together with the power-of-two closed form.
3. **Exponential growth and balanced-split combinatorics (`Section 3`):** pure-`ℕ` proofs of
   Lemma 8 (`f(n + 1) ≥ 3 f(n)`), the Ellul et al. (`2^{n-1}`) and Agrawal et al. (`n 2^{n-1}`)
   bounds, the `n < 12` and `n / 6 ≤ k < ⌊n / 2⌋` cases of Lemma 1 (equations `(7)` and `(8)`), and
   the binomial lower bound `C(n, k) ≥ n 4^{k - 1}` for `n ≥ 12, 1 ≤ k < n / 6` (with boundary
   counterexamples outside `1 ≤ k < n / 6`).
4. **Division-free structural-induction Lemma 2 (`Section 4`):** proves
   `|W| · f(|S|) ≤ |S|! · alphLen E` directly by structural induction over all six constructors of
   `RegularExpression α` (handling `.zero`, `.epsilon`, `.star`, and empty-side `.comp` factors
   such as `∅* · a` with no minimality or division assumptions), plus the explicit `∅* · a`
   counterexample showing optimal expressions need not omit `.star` or `.zero`.
-/

set_option autoImplicit false

namespace PNP.MLS19PermRegexOptimalityCore

open scoped Computability
open PNP.MF71AutomataSuccinctnessCore

/-! ## Section 1: Alphabetic Length and Permutation Languages -/

/-- Alphabetic length of a Kleene regular expression: the number of occurrences of alphabet
symbols (`.char`), ignoring `.zero`, `.epsilon`, `+`, `·`, and `*`. -/
def alphLen {α : Type*} : RegularExpression α → ℕ
  | .zero => 0
  | .epsilon => 0
  | .char _ => 1
  | .plus r₁ r₂ => alphLen r₁ + alphLen r₂
  | .comp r₁ r₂ => alphLen r₁ + alphLen r₂
  | .star r => alphLen r

/-- `alphLen` of `.zero` is `0`. -/
@[simp] theorem alphLen_zero {α : Type*} : alphLen (.zero : RegularExpression α) = 0 := rfl

/-- `alphLen` of `0` (`RegularExpression.zero`) is `0`. -/
@[simp] theorem alphLen_zero_val {α : Type*} : alphLen (0 : RegularExpression α) = 0 := rfl

/-- `alphLen` of `.epsilon` is `0`. -/
@[simp] theorem alphLen_epsilon {α : Type*} : alphLen (.epsilon : RegularExpression α) = 0 := rfl

/-- `alphLen` of `1` (`RegularExpression.epsilon`) is `0`. -/
@[simp] theorem alphLen_one_val {α : Type*} : alphLen (1 : RegularExpression α) = 0 := rfl

/-- `alphLen` of `.char a` is `1`. -/
@[simp] theorem alphLen_char {α : Type*} (a : α) : alphLen (RegularExpression.char a) = 1 := rfl

/-- `alphLen` is additive over `.plus`. -/
@[simp] theorem alphLen_plus {α : Type*} (r₁ r₂ : RegularExpression α) :
    alphLen (.plus r₁ r₂) = alphLen r₁ + alphLen r₂ := rfl

/-- `alphLen` is additive over `+`. -/
@[simp] theorem alphLen_add {α : Type*} (r₁ r₂ : RegularExpression α) :
    alphLen (r₁ + r₂) = alphLen r₁ + alphLen r₂ := rfl

/-- `alphLen` is additive over `.comp`. -/
@[simp] theorem alphLen_comp {α : Type*} (r₁ r₂ : RegularExpression α) :
    alphLen (.comp r₁ r₂) = alphLen r₁ + alphLen r₂ := rfl

/-- `alphLen` is additive over `*`. -/
@[simp] theorem alphLen_mul {α : Type*} (r₁ r₂ : RegularExpression α) :
    alphLen (r₁ * r₂) = alphLen r₁ + alphLen r₂ := rfl

/-- `alphLen` is unchanged by `.star`. -/
@[simp] theorem alphLen_star {α : Type*} (r : RegularExpression α) :
    alphLen (.star r) = alphLen r := rfl

/-- Alphabetic length is always bounded above by structural AST size `MF71.regexSize`. -/
theorem alphLen_le_regexSize {α : Type*} (r : RegularExpression α) :
    alphLen r ≤ regexSize r := by
  induction r with
  | zero => simp [regexSize]
  | epsilon => simp [regexSize]
  | char _ => simp [regexSize]
  | plus r₁ r₂ ih₁ ih₂ => simp only [alphLen, regexSize]; omega
  | comp r₁ r₂ ih₁ ih₂ => simp only [alphLen, regexSize]; omega
  | star r ih => simp only [alphLen, regexSize]; omega

/-- Disjunction of a list of regular expressions via `.plus`, mapping `[]` to `.zero` and `[r]`
to `r`. -/
def regexSum {α : Type*} : List (RegularExpression α) → RegularExpression α
  | [] => .zero
  | [r] => r
  | r :: r' :: rs => .plus r (regexSum (r' :: rs))

/-- Alphabetic length of `regexSum rs` equals the sum of alphabetic lengths of its terms. -/
theorem alphLen_regexSum {α : Type*} (rs : List (RegularExpression α)) :
    alphLen (regexSum rs) = (rs.map alphLen).sum := by
  induction rs with
  | nil => simp [regexSum]
  | cons r rs ih =>
    cases rs with
    | nil => simp [regexSum]
    | cons r' rs' =>
      simp only [regexSum, alphLen_plus, List.map_cons, List.sum_cons]
      rw [ih]
      simp

/-- A word matches `regexSum rs` iff it matches some expression in `rs`. -/
theorem mem_matches'_regexSum {α : Type*} (rs : List (RegularExpression α)) (w : List α) :
    w ∈ (regexSum rs).matches' ↔ ∃ r ∈ rs, w ∈ r.matches' := by
  induction rs with
  | nil =>
    simp only [regexSum, RegularExpression.zero_def, RegularExpression.matches'_zero,
      List.not_mem_nil, false_and, exists_false, iff_false]
    exact id
  | cons r rs ih =>
    cases rs with
    | nil =>
      simp [regexSum]
    | cons r' rs' =>
      simp only [regexSum, RegularExpression.plus_def, RegularExpression.matches'_add,
        Language.mem_add]
      rw [ih]
      constructor
      · rintro (hr | ⟨t, ht, hw⟩)
        · exact ⟨r, List.mem_cons_self, hr⟩
        · exact ⟨t, List.mem_cons_of_mem r ht, hw⟩
      · rintro ⟨t, ht, hw⟩
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl hw
        · exact Or.inr ⟨t, ht', hw⟩

/-- The permutation language `P(S)` over a finite symbol set `S : Finset α`: all duplicate-free
words whose symbol set equals `S`. -/
def permLang {α : Type*} [DecidableEq α] (S : Finset α) : Language α :=
  { w : List α | w.Nodup ∧ w.toFinset = S }

/-- The canonical permutation language `P_n` over `Σ_n = Fin n`. -/
def permLangFin (n : ℕ) : Language (Fin n) :=
  permLang Finset.univ

/-- Characterization of `permLang L.toFinset` via list permutations when `L` is duplicate-free. -/
theorem mem_permLang_iff_perm {α : Type*} [DecidableEq α] {L : List α} (hL : L.Nodup)
    (w : List α) :
    w ∈ permLang L.toFinset ↔ w.Perm L := by
  change (w.Nodup ∧ w.toFinset = L.toFinset) ↔ w.Perm L
  constructor
  · rintro ⟨hw, hset⟩
    rw [List.perm_ext_iff_of_nodup hw hL]
    intro x
    have hx := congrArg (fun s : Finset α => x ∈ s) hset
    simpa [List.mem_toFinset] using hx
  · intro hp
    refine ⟨hp.nodup_iff.mpr hL, ?_⟩
    ext x
    simp [List.mem_toFinset, hp.mem_iff]

/-- Every word in `permLang S` has length equal to `S.card`. -/
theorem length_eq_card_of_mem_permLang {α : Type*} [DecidableEq α] {S : Finset α} {w : List α}
    (hw : w ∈ permLang S) : w.length = S.card := by
  obtain ⟨hnd, hset⟩ := hw
  rw [← hset, List.toFinset_card_of_nodup hnd]

/-- If `w ∈ permLang ∅`, then `w = []`. -/
theorem eq_nil_of_mem_permLang_empty {α : Type*} [DecidableEq α] {w : List α}
    (hw : w ∈ permLang (∅ : Finset α)) : w = [] := by
  have hlen := length_eq_card_of_mem_permLang hw
  simp only [Finset.card_empty, List.length_eq_zero_iff] at hlen
  exact hlen

/-- The empty word `[]` is never in `permLang S` when `1 ≤ S.card`. -/
theorem nil_not_mem_permLang {α : Type*} [DecidableEq α] {S : Finset α} (hS : 1 ≤ S.card) :
    [] ∉ permLang S := by
  intro h
  have hlen := length_eq_card_of_mem_permLang h
  simp only [List.length_nil] at hlen
  omega

/-- Finite set of all permutations of a finite alphabet `S : Finset α`. -/
noncomputable def permFinset {α : Type*} [DecidableEq α] (S : Finset α) : Finset (List α) :=
  S.toList.permutations.toFinset

/-- Membership in `permFinset S` is equivalent to membership in `permLang S`. -/
theorem mem_permFinset {α : Type*} [DecidableEq α] {S : Finset α} {w : List α} :
    w ∈ permFinset S ↔ w ∈ permLang S := by
  rw [permFinset, List.mem_toFinset, List.mem_permutations]
  have hnd : S.toList.Nodup := S.nodup_toList
  have hset : S.toList.toFinset = S := by
    ext x
    simp
  have h := mem_permLang_iff_perm hnd w
  rw [hset] at h
  exact h.symm

/-- `permFinset S` has exact cardinality `S.card!`. -/
theorem permFinset_card {α : Type*} [DecidableEq α] (S : Finset α) :
    (permFinset S).card = S.card.factorial := by
  rw [permFinset, List.toFinset_card_of_nodup (List.nodup_permutations _ S.nodup_toList),
    List.length_permutations, Finset.length_toList]

/-- Any finite subset `W` of `permLang S` has cardinality at most `S.card!`. -/
theorem card_le_factorial_of_subset_permLang {α : Type*} [DecidableEq α] {S : Finset α}
    {W : Finset (List α)} (hW : ∀ w ∈ W, w ∈ permLang S) :
    W.card ≤ S.card.factorial := by
  rw [← permFinset_card S]
  exact Finset.card_le_card (fun w hw => mem_permFinset.mpr (hW w hw))

/-! ## Section 2: Divide-and-Conquer Construction `R_n` and Recurrence `f(n)` (OEIS A320460) -/

/-- Exact alphabetic length `f(n)` (OEIS A320460) of the divide-and-conquer regular expression
`R_n`: `f(0) = 0`, `f(1) = 1`, and for `n ≥ 2`,
`f(n) = C(n, ⌊n / 2⌋) * (f(⌊n / 2⌋) + f(⌈n / 2⌉))`. -/
def permOptLen (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else n.choose (n / 2) * (permOptLen (n / 2) + permOptLen ((n + 1) / 2))
termination_by n

/-- Base value `f(0) = 0`. -/
@[simp] theorem permOptLen_zero : permOptLen 0 = 0 := by
  rw [permOptLen]; rfl

/-- Base value `f(1) = 1`. -/
@[simp] theorem permOptLen_one : permOptLen 1 = 1 := by
  rw [permOptLen]; rfl

/-- Recurrence unfolding of `permOptLen n` for `n ≥ 2`. -/
theorem permOptLen_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    permOptLen n = n.choose (n / 2) * (permOptLen (n / 2) + permOptLen ((n + 1) / 2)) := by
  rw [permOptLen]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [h0, h1]

/-- Even-argument recurrence `f(2m) = 2 * C(2m, m) * f(m)` for `m ≥ 1`. -/
theorem permOptLen_even {m : ℕ} (hm : 1 ≤ m) :
    permOptLen (2 * m) = 2 * (2 * m).choose m * permOptLen m := by
  rw [permOptLen_of_two_le (by omega)]
  have h1 : 2 * m / 2 = m := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]
  ring

/-- Odd-argument recurrence `f(2m + 1) = C(2m + 1, m) * (f(m) + f(m + 1))` for `m ≥ 1`. -/
theorem permOptLen_odd {m : ℕ} (hm : 1 ≤ m) :
    permOptLen (2 * m + 1) = (2 * m + 1).choose m * (permOptLen m + permOptLen (m + 1)) := by
  rw [permOptLen_of_two_le (by omega)]
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
  rw [h1, h2]

/-- Positivity `1 ≤ f(n)` for every `n ≥ 1`. -/
theorem permOptLen_pos : ∀ {n : ℕ}, 1 ≤ n → 1 ≤ permOptLen n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; simp
    · rw [permOptLen_of_two_le (by omega)]
      have hc : 1 ≤ n.choose (n / 2) := Nat.choose_pos (by omega)
      have ha : 1 ≤ permOptLen (n / 2) := ih (n / 2) (by omega) (by omega)
      nlinarith

/-- Exact value `f(2) = 4`. -/
theorem permOptLen_2 : permOptLen 2 = 4 := by
  have := permOptLen_even (m := 1) (by omega); simp at this; exact this

/-- Exact value `f(3) = 15`. -/
theorem permOptLen_3 : permOptLen 3 = 15 := by
  have := permOptLen_odd (m := 1) (by omega)
  rw [permOptLen_one, permOptLen_2] at this
  simpa using this

/-- Exact value `f(4) = 48`. -/
theorem permOptLen_4 : permOptLen 4 = 48 := by
  have := permOptLen_even (m := 2) (by omega)
  rw [permOptLen_2] at this
  simpa [Nat.choose] using this

/-- Exact value `f(5) = 190`. -/
theorem permOptLen_5 : permOptLen 5 = 190 := by
  have := permOptLen_odd (m := 2) (by omega)
  rw [permOptLen_2, permOptLen_3] at this
  simpa [Nat.choose] using this

/-- Exact value `f(6) = 600`. -/
theorem permOptLen_6 : permOptLen 6 = 600 := by
  have := permOptLen_even (m := 3) (by omega)
  rw [permOptLen_3] at this
  simpa [Nat.choose] using this

/-- Exact value `f(7) = 2205`. -/
theorem permOptLen_7 : permOptLen 7 = 2205 := by
  have := permOptLen_odd (m := 3) (by omega)
  rw [permOptLen_3, permOptLen_4] at this
  simpa [Nat.choose] using this

/-- Exact value `f(8) = 6720`. -/
theorem permOptLen_8 : permOptLen 8 = 6720 := by
  have := permOptLen_even (m := 4) (by omega)
  rw [permOptLen_4] at this
  simpa [Nat.choose] using this

/-- Exact value `f(9) = 29988`. -/
theorem permOptLen_9 : permOptLen 9 = 29988 := by
  have := permOptLen_odd (m := 4) (by omega)
  rw [permOptLen_4, permOptLen_5] at this
  simpa [Nat.choose] using this

/-- Exact value `f(10) = 95760`. -/
theorem permOptLen_10 : permOptLen 10 = 95760 := by
  have := permOptLen_even (m := 5) (by omega)
  rw [permOptLen_5] at this
  simpa [Nat.choose] using this

/-- Exact OEIS A320460 table for `n = 1..10` (Section 2 of Molina Lovett–Shallit 2019). -/
theorem permOptLen_table_1_to_10 :
    permOptLen 1 = 1 ∧ permOptLen 2 = 4 ∧ permOptLen 3 = 15 ∧ permOptLen 4 = 48 ∧
    permOptLen 5 = 190 ∧ permOptLen 6 = 600 ∧ permOptLen 7 = 2205 ∧ permOptLen 8 = 6720 ∧
    permOptLen 9 = 29988 ∧ permOptLen 10 = 95760 :=
  ⟨permOptLen_one, permOptLen_2, permOptLen_3, permOptLen_4, permOptLen_5,
   permOptLen_6, permOptLen_7, permOptLen_8, permOptLen_9, permOptLen_10⟩

/-- Power-of-two recurrence `f(2^{m+1}) = 2 * C(2^{m+1}, 2^m) * f(2^m)`. -/
theorem permOptLen_pow_two_succ (m : ℕ) :
    permOptLen (2 ^ (m + 1)) = 2 * (2 ^ (m + 1)).choose (2 ^ m) * permOptLen (2 ^ m) := by
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  rw [hpow]
  exact permOptLen_even (Nat.one_le_two_pow)

/-- Exact power-of-two closed form from Section 2 (division-free):
`(∏_{j=0}^{m-1} (2^j)!) * f(2^m) = 2^m * (2^m)!`. -/
theorem permOptLen_pow_two_closed_form (m : ℕ) :
    (∏ j ∈ Finset.range m, (2 ^ j).factorial) * permOptLen (2 ^ m) =
      2 ^ m * (2 ^ m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, permOptLen_pow_two_succ]
    have hmul : (2 ^ (m + 1)).choose (2 ^ m) * (2 ^ m).factorial * (2 ^ m).factorial =
        (2 ^ (m + 1)).factorial := by
      have hsub : 2 ^ (m + 1) - 2 ^ m = 2 ^ m :=
        Nat.sub_eq_of_eq_add (by ring)
      simpa [hsub] using
        Nat.choose_mul_factorial_mul_factorial (n := 2 ^ (m + 1)) (k := 2 ^ m)
          (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))
    calc
      ((∏ j ∈ Finset.range m, (2 ^ j).factorial) * (2 ^ m).factorial) *
          (2 * (2 ^ (m + 1)).choose (2 ^ m) * permOptLen (2 ^ m))
          = 2 * (2 ^ (m + 1)).choose (2 ^ m) * (2 ^ m).factorial *
              ((∏ j ∈ Finset.range m, (2 ^ j).factorial) * permOptLen (2 ^ m)) := by ring
      _ = 2 * (2 ^ (m + 1)).choose (2 ^ m) * (2 ^ m).factorial *
            (2 ^ m * (2 ^ m).factorial) := by rw [ih]
      _ = (2 * 2 ^ m) *
            ((2 ^ (m + 1)).choose (2 ^ m) * (2 ^ m).factorial * (2 ^ m).factorial) := by ring
      _ = 2 ^ (m + 1) * (2 ^ (m + 1)).factorial := by
            rw [hmul, pow_succ']

/-- Helper: filtering out all elements of a nonempty sublist strictly decreases list length. -/
private theorem length_filter_notMem_lt {α : Type*} [DecidableEq α] {L T : List α}
    (hsub : List.Sublist T L) (hpos : 0 < T.length) :
    (L.filter (fun x => decide (x ∉ T))).length < L.length := by
  rw [List.length_filter_lt_length_iff_exists]
  cases T with
  | nil => simp at hpos
  | cons x xs =>
    refine ⟨x, hsub.subset List.mem_cons_self, ?_⟩
    simp

/-- Divide-and-conquer regular expression `E(L)` over a list `L` of alphabet symbols (equation `(1)`
of Molina Lovett–Shallit 2019). For duplicate-free `L` of length `n ≥ 1`, `permRegexList L`
matches `permLang L.toFinset` with exact alphabetic length `permOptLen n`. -/
def permRegexList {α : Type*} [DecidableEq α] (L : List α) : RegularExpression α :=
  match L with
  | [] => .epsilon
  | [a] => .char a
  | a :: b :: rest =>
    let full := a :: b :: rest
    let k := full.length / 2
    let subs := List.sublistsLen k full
    regexSum (subs.attach.map fun ⟨T, hT⟩ =>
      have hmem := List.mem_sublistsLen.mp hT
      have hTlt : T.length < full.length := by
        have : full.length ≥ 2 := by simp [full]
        rw [hmem.2]; omega
      have hTpos : 0 < T.length := by
        have : full.length ≥ 2 := by simp [full]
        rw [hmem.2]; omega
      let comp := full.filter (fun x => decide (x ∉ T))
      have hclt : comp.length < full.length := length_filter_notMem_lt hmem.1 hTpos
      .comp (permRegexList T) (permRegexList comp))
termination_by L.length
decreasing_by
  · exact hTlt
  · simpa [comp, full] using hclt

/-- Divide-and-conquer regular expression `E(S)` over an ordered finite alphabet `S : Finset α`. -/
def permRegex {α : Type*} [LinearOrder α] (S : Finset α) : RegularExpression α :=
  permRegexList (S.sort (· ≤ ·))

/-- Divide-and-conquer regular expression `R_n = E(Σ_n)` over `Σ_n = Fin n`. -/
def permRegexFin (n : ℕ) : RegularExpression (Fin n) :=
  permRegexList (List.finRange n)

/-- For a duplicate-free list `L` and a sublist `T <+ L`, `T ++ L.filter (· ∉ T)` is a
permutation of `L`. -/
private theorem perm_append_filter_notMem {α : Type*} [DecidableEq α] {L T : List α}
    (hL : L.Nodup) (hsub : List.Sublist T L) :
    (T ++ L.filter (fun x => decide (x ∉ T))).Perm L := by
  have hTnd : T.Nodup := hL.sublist hsub
  have hCnd : (L.filter (fun x => decide (x ∉ T))).Nodup := hL.filter _
  have hdisj : ∀ a ∈ T, ∀ b ∈ L.filter (fun x => decide (x ∉ T)), a ≠ b := by
    intro a ha b hb hab
    subst hab
    rw [List.mem_filter] at hb
    exact of_decide_eq_true hb.2 ha
  rw [List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨hTnd, hCnd, hdisj⟩) hL]
  intro x
  simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (hxT | ⟨hxL, _⟩)
    · exact hsub.subset hxT
    · exact hxL
  · intro hxL
    by_cases hxT : x ∈ T
    · exact Or.inl hxT
    · exact Or.inr ⟨hxL, hxT⟩

/-- Every subset `U ⊆ L.toFinset` of cardinality `k` arises as the `toFinset` of a sublist
`T ∈ List.sublistsLen k L` when `L` is duplicate-free. -/
private theorem exists_sublist_toFinset {α : Type*} [DecidableEq α] {L : List α} (hL : L.Nodup)
    {U : Finset α} (hU : U ⊆ L.toFinset) :
    ∃ T ∈ List.sublistsLen U.card L, T.toFinset = U := by
  let T := L.filter (fun x => decide (x ∈ U))
  have hsub : List.Sublist T L := List.filter_sublist
  have hTnd : T.Nodup := hL.filter _
  have hTset : T.toFinset = U := by
    ext x
    simp only [T, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨List.mem_toFinset.mp (hU hx), hx⟩⟩
  have hTlen : T.length = U.card := by
    rw [← hTset, List.toFinset_card_of_nodup hTnd]
  exact ⟨T, List.mem_sublistsLen.mpr ⟨hsub, hTlen⟩, hTset⟩

/-- **Correctness of `permRegexList`:** for every nonempty duplicate-free list `L`,
`permRegexList L` recognizes exactly `permLang L.toFinset`. -/
theorem permRegexList_matches' {α : Type*} [DecidableEq α] :
    ∀ (L : List α), L.Nodup → L ≠ [] → (permRegexList L).matches' = permLang L.toFinset := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h n ih =>
    intro hL hne
    cases L with
    | nil => exact absurd rfl hne
    | cons a tail =>
      cases tail with
      | nil =>
        conv_lhs => unfold permRegexList
        rw [RegularExpression.matches'_char]
        ext w
        change w = [a] ↔ w.Nodup ∧ w.toFinset = ({a} : Finset α)
        constructor
        · rintro rfl; simp
        · rintro ⟨hnd, hset⟩
          have hwlen : w.length = 1 := by
            rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_singleton]
          cases w with
          | nil => simp at hwlen
          | cons x xs =>
            cases xs with
            | nil =>
              have hx : x ∈ ({a} : Finset α) := by
                rw [← hset]; simp
              simp only [Finset.mem_singleton] at hx
              rw [hx]
            | cons _ _ => simp at hwlen
      | cons b rest =>
        set full := a :: b :: rest
        have hfull_len : full.length = n := hlen
        have h2 : 2 ≤ n := by rw [← hfull_len]; simp [full]
        conv_lhs => unfold permRegexList
        ext w
        rw [mem_matches'_regexSum]
        simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨T, hT, rfl⟩, hw⟩
          rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul] at hw
          obtain ⟨u, hu, v, hv, rfl⟩ := hw
          have hmem := List.mem_sublistsLen.mp hT
          set comp := full.filter (fun x => decide (x ∉ T))
          have hTpos : 0 < T.length := by rw [hmem.2, hfull_len]; omega
          have hTne : T ≠ [] := List.ne_nil_of_length_pos hTpos
          have hTlt : T.length < n := by rw [hmem.2, hfull_len]; omega
          have hclt : comp.length < n := by
            rw [← hfull_len]; exact length_filter_notMem_lt hmem.1 hTpos
          have hperm := perm_append_filter_notMem hL hmem.1
          have hclen : comp.length = n - n / 2 := by
            have := hperm.length_eq
            change (T ++ comp).length = full.length at this
            rw [List.length_append, hmem.2, hfull_len] at this
            omega
          have hcne : comp ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hu' : u ∈ permLang T.toFinset := by
            rwa [ih T.length hTlt T rfl (hL.sublist hmem.1) hTne] at hu
          have hv' : v ∈ permLang comp.toFinset := by
            rwa [ih comp.length hclt comp rfl (hL.filter _) hcne] at hv
          rw [mem_permLang_iff_perm (hL.sublist hmem.1)] at hu'
          rw [mem_permLang_iff_perm (hL.filter _)] at hv'
          rw [mem_permLang_iff_perm hL]
          exact (hu'.append hv').trans hperm
        · intro hw
          have hwlen : w.length = n := by
            have := length_eq_card_of_mem_permLang hw
            rw [List.toFinset_card_of_nodup hL, hfull_len] at this
            exact this
          let u := w.take (n / 2)
          let v := w.drop (n / 2)
          have huv : u ++ v = w := List.take_append_drop (n / 2) w
          obtain ⟨hwnd, hwset⟩ := hw
          have hund : u.Nodup := hwnd.sublist (List.take_sublist _ _)
          have hvnd : v.Nodup := hwnd.sublist (List.drop_sublist _ _)
          have hu_len : u.length = n / 2 := by
            simp only [u, List.length_take, hwlen]; omega
          have hu_sub : u.toFinset ⊆ full.toFinset := by
            rw [← hwset]
            intro x hx
            rw [List.mem_toFinset] at hx ⊢
            exact (List.take_sublist _ _).subset hx
          have hu_card : u.toFinset.card = n / 2 := by
            rw [List.toFinset_card_of_nodup hund, hu_len]
          obtain ⟨T, hT, hTset⟩ := exists_sublist_toFinset hL hu_sub
          rw [hu_card] at hT
          have hT' : T ∈ List.sublistsLen (full.length / 2) full := by rwa [hfull_len]
          have hmem := List.mem_sublistsLen.mp hT'
          set comp := full.filter (fun x => decide (x ∉ T))
          have hTpos : 0 < T.length := by rw [hmem.2, hfull_len]; omega
          have hTne : T ≠ [] := List.ne_nil_of_length_pos hTpos
          have hTlt : T.length < n := by rw [hmem.2, hfull_len]; omega
          have hclt : comp.length < n := by
            rw [← hfull_len]; exact length_filter_notMem_lt hmem.1 hTpos
          have hperm := perm_append_filter_notMem hL hmem.1
          have hclen : comp.length = n - n / 2 := by
            have := hperm.length_eq
            change (T ++ comp).length = full.length at this
            rw [List.length_append, hmem.2, hfull_len] at this
            omega
          have hcne : comp ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hdisj_uv : ∀ a ∈ u, ∀ b ∈ v, a ≠ b :=
            (List.nodup_append.mp (huv.symm ▸ hwnd)).2.2
          have hvset : v.toFinset = comp.toFinset := by
            ext x
            simp only [comp, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
            constructor
            · intro hxv
              have hxfull : x ∈ full := by
                have : x ∈ w := huv ▸ List.mem_append_right u hxv
                exact List.mem_toFinset.mp (hwset ▸ List.mem_toFinset.mpr this)
              have hxnotT : x ∉ T := by
                intro hxT
                have hxu : x ∈ u := by
                  have : x ∈ T.toFinset := List.mem_toFinset.mpr hxT
                  rw [hTset, List.mem_toFinset] at this
                  exact this
                exact hdisj_uv x hxu x hxv rfl
              exact ⟨hxfull, hxnotT⟩
            · rintro ⟨hxfull, hxnotT⟩
              have hxw : x ∈ w := List.mem_toFinset.mp (hwset.symm ▸ List.mem_toFinset.mpr hxfull)
              rw [← huv, List.mem_append] at hxw
              rcases hxw with hxu | hxv
              · exfalso
                apply hxnotT
                have : x ∈ u.toFinset := List.mem_toFinset.mpr hxu
                rw [← hTset, List.mem_toFinset] at this
                exact this
              · exact hxv
          refine ⟨_, ⟨T, hT', rfl⟩, ?_⟩
          rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul]
          refine ⟨u, ?_, v, ?_, huv⟩
          · rw [ih T.length hTlt T rfl (hL.sublist hmem.1) hTne]
            exact ⟨hund, hTset.symm⟩
          · rw [ih comp.length hclt comp rfl (hL.filter _) hcne]
            exact ⟨hvnd, hvset⟩

/-- **Exact Alphabetic Length of `permRegexList`:** for every nonempty duplicate-free list `L`,
`alphLen (permRegexList L) = permOptLen L.length`. -/
theorem permRegexList_alphLen {α : Type*} [DecidableEq α] :
    ∀ (L : List α), L.Nodup → L ≠ [] → alphLen (permRegexList L) = permOptLen L.length := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h n ih =>
    intro hL hne
    cases L with
    | nil => exact absurd rfl hne
    | cons a tail =>
      cases tail with
      | nil =>
        conv_lhs => unfold permRegexList
        have hn1 : n = 1 := by simpa using hlen.symm
        rw [hn1, permOptLen_one, alphLen_char]
      | cons b rest =>
        set full := a :: b :: rest
        have hfull_len : full.length = n := hlen
        have h2 : 2 ≤ n := by rw [← hfull_len]; simp [full]
        conv_lhs => unfold permRegexList
        rw [alphLen_regexSum, List.map_map, permOptLen_of_two_le h2]
        have hterm : ∀ x ∈ (List.sublistsLen (full.length / 2) full).attach,
            (alphLen ∘ fun (p : { T // T ∈ List.sublistsLen (full.length / 2) full }) =>
              RegularExpression.comp (permRegexList p.1)
                (permRegexList (full.filter (fun y => decide (y ∉ p.1))))) x =
              permOptLen (n / 2) + permOptLen ((n + 1) / 2) := by
          intro ⟨T, hT⟩ _
          simp only [Function.comp_apply, alphLen_comp]
          have hmem := List.mem_sublistsLen.mp hT
          set comp := full.filter (fun y => decide (y ∉ T))
          have hTlen : T.length = n / 2 := by rw [hmem.2, hfull_len]
          have hTpos : 0 < T.length := by omega
          have hTne : T ≠ [] := List.ne_nil_of_length_pos hTpos
          have hTlt : T.length < n := by omega
          have hperm := perm_append_filter_notMem hL hmem.1
          have hclen : comp.length = (n + 1) / 2 := by
            have := hperm.length_eq
            change (T ++ comp).length = full.length at this
            rw [List.length_append, hTlen, hfull_len] at this
            omega
          have hcne : comp ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hclt : comp.length < n := by omega
          rw [ih T.length hTlt T rfl (hL.sublist hmem.1) hTne,
              ih comp.length hclt comp rfl (hL.filter _) hcne,
              hTlen, hclen]
        rw [List.map_congr_left hterm, List.map_const', List.sum_replicate_nat, List.length_attach,
            List.length_sublistsLen, hfull_len]

/-- `permRegex S` recognizes `permLang S` for every nonempty ordered finite alphabet `S`. -/
theorem permRegex_matches' {α : Type*} [LinearOrder α] {S : Finset α} (hS : S.Nonempty) :
    (permRegex S).matches' = permLang S := by
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hne : S.sort (· ≤ ·) ≠ [] := by
    intro h
    obtain ⟨x, hx⟩ := hS
    have := (Finset.mem_sort (· ≤ ·)).mpr hx
    rw [h] at this
    exact List.not_mem_nil this
  have hset : (S.sort (· ≤ ·)).toFinset = S := by
    ext x
    simp
  rw [permRegex, permRegexList_matches' _ hnd hne, hset]

/-- `permRegex S` has exact alphabetic length `permOptLen S.card`. -/
theorem permRegex_alphLen {α : Type*} [LinearOrder α] {S : Finset α} (hS : S.Nonempty) :
    alphLen (permRegex S) = permOptLen S.card := by
  have hnd : (S.sort (· ≤ ·)).Nodup := S.sort_nodup (· ≤ ·)
  have hne : S.sort (· ≤ ·) ≠ [] := by
    intro h
    obtain ⟨x, hx⟩ := hS
    have := (Finset.mem_sort (· ≤ ·)).mpr hx
    rw [h] at this
    exact List.not_mem_nil this
  rw [permRegex, permRegexList_alphLen _ hnd hne, Finset.length_sort]

/-- `permRegexFin n` (`R_n`) recognizes `permLangFin n` (`P_n`) for every `n ≥ 1`. -/
theorem permRegexFin_matches' {n : ℕ} (hn : 1 ≤ n) :
    (permRegexFin n).matches' = permLangFin n := by
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hne : List.finRange n ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_finRange, List.length_nil] at this
    omega
  have hset : (List.finRange n).toFinset = Finset.univ := by
    ext x
    simp
  rw [permRegexFin, permRegexList_matches' _ hnd hne, hset, permLangFin]

/-- `permRegexFin n` (`R_n`) has exact alphabetic length `permOptLen n` (`f(n)`). -/
theorem permRegexFin_alphLen {n : ℕ} (hn : 1 ≤ n) :
    alphLen (permRegexFin n) = permOptLen n := by
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  have hne : List.finRange n ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_finRange, List.length_nil] at this
    omega
  rw [permRegexFin, permRegexList_alphLen _ hnd hne, List.length_finRange]

/-! ## Section 3: Lemma 8 and Pure-`ℕ` Ingredients of Lemma 1 -/

/-- **Lemma 8 (Molina Lovett–Shallit 2019, Section 6):** `f(n + 1) ≥ 3 f(n)` for every `n ≥ 1`. -/
theorem mls19_lemma8 : ∀ {n : ℕ}, 1 ≤ n → 3 * permOptLen n ≤ permOptLen (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst h1; rw [permOptLen_one, permOptLen_2]; omega
    · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm : 1 ≤ m := by omega
        have hih : 3 * permOptLen m ≤ permOptLen (m + 1) := ih m (by omega) hm
        have h2m : m + m = 2 * m := by omega
        rw [h2m, permOptLen_even hm, permOptLen_odd hm]
        have hch : (2 * m).choose m * (2 * m + 1) = (2 * m + 1).choose m * (m + 1) := by
          simpa [show 2 * m + 1 - m = m + 1 by omega] using
            Nat.choose_mul_succ_eq (2 * m) m
        have hmul : (m + 1) * (3 * (2 * (2 * m).choose m * permOptLen m)) ≤
            (m + 1) * ((2 * m + 1).choose m * (permOptLen m + permOptLen (m + 1))) := by
          calc
            (m + 1) * (3 * (2 * (2 * m).choose m * permOptLen m))
                = (3 * m + 3) * (2 * (2 * m).choose m * permOptLen m) := by ring
            _ ≤ (4 * m + 2) * (2 * (2 * m).choose m * permOptLen m) := by
                  exact Nat.mul_le_mul_right _ (by omega)
            _ = ((2 * m).choose m * (2 * m + 1)) * (permOptLen m + 3 * permOptLen m) := by ring
            _ = ((2 * m + 1).choose m * (m + 1)) * (permOptLen m + 3 * permOptLen m) := by
                  rw [hch]
            _ ≤ ((2 * m + 1).choose m * (m + 1)) * (permOptLen m + permOptLen (m + 1)) := by
                  exact Nat.mul_le_mul_left _ (by omega)
            _ = (m + 1) * ((2 * m + 1).choose m * (permOptLen m + permOptLen (m + 1))) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      · have hm : 1 ≤ m := by omega
        have hih : 3 * permOptLen m ≤ permOptLen (m + 1) := ih m (by omega) hm
        have heq : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [heq, permOptLen_even (by omega), permOptLen_odd hm]
        have hch : (2 * m + 1).choose m * (2 * m + 2) = (2 * m + 2).choose (m + 1) * (m + 1) := by
          have h1 := Nat.choose_mul_succ_eq (2 * m + 1) (m + 1)
          have hsym : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m :=
            Nat.choose_symm_half m
          simpa [hsym, show 2 * m + 1 + 1 - (m + 1) = m + 1 by omega] using h1
        have hch2 : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
          have hmul : (m + 1) * (2 * (m + 1)).choose (m + 1) =
              (m + 1) * (2 * (2 * m + 1).choose m) := by
            have : 2 * (m + 1) = 2 * m + 2 := by omega
            rw [this]
            linarith
          exact Nat.eq_of_mul_eq_mul_left (by omega) hmul
        rw [hch2]
        nlinarith

/-- Iterated Lemma 8: `3^d * f(m) ≤ f(m + d)` for all `m ≥ 1` and `d : ℕ`. -/
theorem mls19_lemma8_iter {m : ℕ} (hm : 1 ≤ m) (d : ℕ) :
    3 ^ d * permOptLen m ≤ permOptLen (m + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := mls19_lemma8 (n := m + d) (by omega)
    calc
      3 ^ (d + 1) * permOptLen m = 3 * (3 ^ d * permOptLen m) := by ring
      _ ≤ 3 * permOptLen (m + d) := Nat.mul_le_mul_left 3 ih
      _ ≤ permOptLen (m + d + 1) := hstep

/-- Monotonicity of `permOptLen` on positive integers. -/
theorem permOptLen_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    permOptLen m ≤ permOptLen n := by
  have hd : m + (n - m) = n := by omega
  rw [← hd]
  have h1 := mls19_lemma8_iter hm (n - m)
  have hpow : 1 ≤ 3 ^ (n - m) := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- Exponential lower bound `3^{n - 1} ≤ f(n)` for all `n ≥ 1`. -/
theorem permOptLen_ge_three_pow {n : ℕ} (hn : 1 ≤ n) :
    3 ^ (n - 1) ≤ permOptLen n := by
  have h := mls19_lemma8_iter (m := 1) (by omega) (n - 1)
  have h1 : 1 + (n - 1) = n := by omega
  rw [h1, permOptLen_one, mul_one] at h
  exact h

/-- Explicit improvement over the Ellul et al. (`2^{n-1}`) and Agrawal et al. (`n 2^{n-1}`) lower
bounds: `n * 2^{n - 1} ≤ f(n)` for every `n ≥ 1`. -/
theorem permOptLen_ge_mul_two_pow : ∀ {n : ℕ}, 1 ≤ n → n * 2 ^ (n - 1) ≤ permOptLen n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    rcases n with _ | _ | n
    · simp
    · rw [permOptLen_2]; norm_num
    · have hih := ih (by omega)
      have h8 := mls19_lemma8 (n := n + 2) (by omega)
      have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
      simp only [Nat.add_sub_cancel] at hih ⊢
      rw [hpow]
      have hlin : (n + 3) * 2 ≤ 3 * (n + 2) := by omega
      calc
        (n + 3) * (2 * 2 ^ (n + 1)) = ((n + 3) * 2) * 2 ^ (n + 1) := by ring
        _ ≤ (3 * (n + 2)) * 2 ^ (n + 1) := Nat.mul_le_mul_right _ hlin
        _ = 3 * ((n + 2) * 2 ^ (n + 1)) := by ring
        _ ≤ 3 * permOptLen (n + 2) := Nat.mul_le_mul_left 3 hih
        _ ≤ permOptLen (n + 3) := h8

/-- Equation `(7)` of Molina Lovett–Shallit (2019), division-free:
`2 * (⌈n / 2⌉ + 1) < 3 * ⌊n / 2⌋` for all `n ≥ 10`. -/
theorem mls19_eq7_nat {n : ℕ} (hn : 10 ≤ n) :
    2 * ((n + 1) / 2 + 1) < 3 * (n / 2) := by omega

/-- Equation `(8)` of Molina Lovett–Shallit (2019), division-free:
`⌈n / 2⌉ + 2 ≤ 3 * (k + 1)` whenever `n ≤ 6 * k`. -/
theorem mls19_eq8_nat {n k : ℕ} (hk : n ≤ 6 * k) :
    (n + 1) / 2 + 2 ≤ 3 * (k + 1) := by omega

/-- Factorial ratio identity `(a + d)! = a! * ∏_{j=0}^{d-1} (a + 1 + j)`. -/
private theorem factorial_add_eq_mul_prod (a d : ℕ) :
    (a + d).factorial = a.factorial * ∏ j ∈ Finset.range d, (a + 1 + j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih]
    have h : a + (d + 1) = (a + d) + 1 := by omega
    rw [h, Nat.factorial_succ]
    ring

/-- **Lemma 1 (Middle Range `n / 6 ≤ k < ⌊n / 2⌋`):** pure-`ℕ` division-free proof of strict
inequality `f(n) < C(n, k) * (f(k) + f(n - k))` for `n ≥ 12` and `n ≤ 6 * k` with `k < n / 2`. -/
theorem mls19_lemma1_mid_strict {n k : ℕ} (hn : 12 ≤ n) (hlo : n ≤ 6 * k) (hhi : k < n / 2) :
    permOptLen n < n.choose k * (permOptLen k + permOptLen (n - k)) := by
  set h := n / 2
  set c := (n + 1) / 2
  set d := h - k
  have hhc : h + c = n := by omega
  have hd : 1 ≤ d := by omega
  have hk_add_d : k + d = h := by omega
  have hc_add_d : c + d = n - k := by omega
  have h1 : n.choose k * (n - k).factorial * k.factorial = n.factorial := by
    rw [mul_assoc, mul_comm (n - k).factorial k.factorial, ← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have h2 : n.choose h * c.factorial * h.factorial = n.factorial := by
    have hnh : n - h = c := by omega
    rw [mul_assoc, mul_comm c.factorial h.factorial, ← mul_assoc, ← hnh]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)
  have hch_eq : n.choose k * (∏ j ∈ Finset.range d, (c + 1 + j)) =
      n.choose h * (∏ j ∈ Finset.range d, (k + 1 + j)) := by
    have hfac1 : (n - k).factorial = c.factorial * ∏ j ∈ Finset.range d, (c + 1 + j) := by
      rw [← hc_add_d, factorial_add_eq_mul_prod]
    have hfac2 : h.factorial = k.factorial * ∏ j ∈ Finset.range d, (k + 1 + j) := by
      rw [← hk_add_d, factorial_add_eq_mul_prod]
    have hcomb : (k.factorial * c.factorial) *
        (n.choose k * ∏ j ∈ Finset.range d, (c + 1 + j)) =
        (k.factorial * c.factorial) *
        (n.choose h * ∏ j ∈ Finset.range d, (k + 1 + j)) := by
      calc
        (k.factorial * c.factorial) * (n.choose k * ∏ j ∈ Finset.range d, (c + 1 + j))
            = n.choose k * (c.factorial * ∏ j ∈ Finset.range d, (c + 1 + j)) * k.factorial := by
                ring
        _ = n.choose k * (n - k).factorial * k.factorial := by rw [← hfac1]
        _ = n.factorial := h1
        _ = n.choose h * c.factorial * h.factorial := h2.symm
        _ = n.choose h * c.factorial * (k.factorial * ∏ j ∈ Finset.range d, (k + 1 + j)) := by
              rw [hfac2]
        _ = (k.factorial * c.factorial) * (n.choose h * ∏ j ∈ Finset.range d, (k + 1 + j)) := by
              ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos c)) hcomb
  have hprod_lt : 2 * (∏ j ∈ Finset.range d, (c + 1 + j)) <
      3 ^ d * (∏ j ∈ Finset.range d, (k + 1 + j)) := by
    have hd_eq : d = (d - 1) + 1 := by omega
    rw [hd_eq]
    rw [Finset.prod_range_succ' (fun j => c + 1 + j) (d - 1)]
    rw [Finset.prod_range_succ (fun j => k + 1 + j) (d - 1)]
    have hhead : 2 * (c + 1) < 3 * h := mls19_eq7_nat (by omega)
    have hlast : k + 1 + (d - 1) = h := by omega
    have htail : (∏ j ∈ Finset.range (d - 1), (c + 1 + (j + 1))) ≤
        3 ^ (d - 1) * (∏ j ∈ Finset.range (d - 1), (k + 1 + j)) := by
      have h3 : 3 ^ (d - 1) * (∏ j ∈ Finset.range (d - 1), (k + 1 + j)) =
          ∏ j ∈ Finset.range (d - 1), (3 * (k + 1 + j)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [h3]
      refine Finset.prod_le_prod ?_
      intro j _
      have h8 := mls19_eq8_nat hlo
      omega
    have htail_pos : 0 < ∏ j ∈ Finset.range (d - 1), (k + 1 + j) :=
      Finset.prod_pos (fun j _ => by omega)
    have hpow_pos : 0 < 3 ^ (d - 1) := Nat.pow_pos (by omega)
    rw [hlast]
    calc
      2 * ((∏ j ∈ Finset.range (d - 1), (c + 1 + (j + 1))) * (c + 1 + 0))
          = (2 * (c + 1)) * (∏ j ∈ Finset.range (d - 1), (c + 1 + (j + 1))) := by ring
      _ ≤ (2 * (c + 1)) * (3 ^ (d - 1) * (∏ j ∈ Finset.range (d - 1), (k + 1 + j))) :=
            Nat.mul_le_mul_left _ htail
      _ < (3 * h) * (3 ^ (d - 1) * (∏ j ∈ Finset.range (d - 1), (k + 1 + j))) :=
            Nat.mul_lt_mul_of_pos_right hhead (Nat.mul_pos hpow_pos htail_pos)
      _ = 3 ^ (d - 1 + 1) * ((∏ j ∈ Finset.range (d - 1), (k + 1 + j)) * h) := by
            rw [pow_succ']; ring
  have hprod_pos : 0 < ∏ j ∈ Finset.range d, (c + 1 + j) :=
    Finset.prod_pos (fun j _ => by omega)
  have hchoose_pos : 0 < n.choose h := Nat.choose_pos (by omega)
  have hchoose_lt : 2 * n.choose h < 3 ^ d * n.choose k := by
    have hmul : (2 * n.choose h) * (∏ j ∈ Finset.range d, (c + 1 + j)) <
        (3 ^ d * n.choose k) * (∏ j ∈ Finset.range d, (c + 1 + j)) := by
      calc
        (2 * n.choose h) * (∏ j ∈ Finset.range d, (c + 1 + j))
            = n.choose h * (2 * (∏ j ∈ Finset.range d, (c + 1 + j))) := by ring
        _ < n.choose h * (3 ^ d * (∏ j ∈ Finset.range d, (k + 1 + j))) :=
              Nat.mul_lt_mul_of_pos_left hprod_lt hchoose_pos
        _ = 3 ^ d * (n.choose h * (∏ j ∈ Finset.range d, (k + 1 + j))) := by ring
        _ = 3 ^ d * (n.choose k * (∏ j ∈ Finset.range d, (c + 1 + j))) := by rw [← hch_eq]
        _ = (3 ^ d * n.choose k) * (∏ j ∈ Finset.range d, (c + 1 + j)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hfh_le_fc : permOptLen h ≤ permOptLen c := permOptLen_mono (by omega) (by omega)
  have hfc_iter : 3 ^ d * permOptLen c ≤ permOptLen (n - k) := by
    rw [← hc_add_d]
    exact mls19_lemma8_iter (by omega) d
  have hsum_pos : 0 < permOptLen h + permOptLen c := by
    have := permOptLen_pos (n := h) (by omega); omega
  have h2lt : 2 * permOptLen n < 2 * (n.choose k * (permOptLen k + permOptLen (n - k))) := by
    rw [permOptLen_of_two_le (by omega)]
    calc
      2 * (n.choose h * (permOptLen h + permOptLen c))
          = (2 * n.choose h) * (permOptLen h + permOptLen c) := by ring
      _ < (3 ^ d * n.choose k) * (permOptLen h + permOptLen c) :=
            Nat.mul_lt_mul_of_pos_right hchoose_lt hsum_pos
      _ ≤ (3 ^ d * n.choose k) * (2 * permOptLen c) :=
            Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (n.choose k * (3 ^ d * permOptLen c)) := by ring
      _ ≤ 2 * (n.choose k * permOptLen (n - k)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hfc_iter)
      _ ≤ 2 * (n.choose k * (permOptLen k + permOptLen (n - k))) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  omega

/-- Descending factorial as a finite product:
`n.descFactorial k = ∏ j ∈ Finset.range k, (n - j)`. -/
private theorem descFactorial_eq_prod_range (n k : ℕ) :
    n.descFactorial k = ∏ j ∈ Finset.range k, (n - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, mul_comm]

/-- Binomial lower bound from Section 6 of Molina Lovett–Shallit (2019):
for `n ≥ 12` and `1 ≤ k < n / 6` (i.e. `6 * k < n`), `C(n, k) ≥ n * 4^{k - 1}`. -/
theorem mls19_choose_ge_mul_four_pow {n k : ℕ} (hn : 12 ≤ n) (hk1 : 1 ≤ k) (hk : 6 * k < n) :
    n * 4 ^ (k - 1) ≤ n.choose k := by
  have hmul : k.factorial * (n * 4 ^ (k - 1)) ≤ k.factorial * n.choose k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, descFactorial_eq_prod_range]
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk_eq, Finset.prod_range_succ' (fun j => n - j) (k - 1)]
    have hfac : k.factorial = ∏ j ∈ Finset.range (k - 1), (j + 2) := by
      have h0 : 1 + (k - 1) = k := by omega
      conv_lhs => rw [← h0]
      rw [factorial_add_eq_mul_prod 1 (k - 1), Nat.factorial_one, one_mul]
      refine Finset.prod_congr rfl ?_
      intro j _; omega
    rw [hfac, show n - 0 = n by omega]
    have h4 : (∏ j ∈ Finset.range (k - 1), (j + 2)) * (n * 4 ^ (k - 1)) =
        (∏ j ∈ Finset.range (k - 1), (4 * (j + 2))) * n := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      ring
    rw [h4]
    refine Nat.mul_le_mul_right n ?_
    refine Finset.prod_le_prod ?_
    intro j hj
    rw [Finset.mem_range] at hj
    omega
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos k)

/-- Boundary counterexamples proving the `1 ≤ k < n / 6` guard on `mls19_choose_ge_mul_four_pow`
is genuinely required: `C(4, 2) = 6 < 16 = 4 * 4^1` and `C(8, 2) = 28 < 32 = 8 * 4^1`. -/
theorem mls19_choose_ge_mul_four_pow_counterexamples :
    Nat.choose 4 2 < 4 * 4 ^ (2 - 1) ∧ Nat.choose 8 2 < 8 * 4 ^ (2 - 1) := by
  decide

/-- Exact value `f(11) = 364980`. -/
theorem permOptLen_11 : permOptLen 11 = 364980 := by
  have := permOptLen_odd (m := 5) (by omega)
  rw [permOptLen_5, permOptLen_6] at this
  simpa [Nat.choose] using this

/-- **Lemma 1 (Small Base Cases `n < 12`):** strict inequality
`f(n) < C(n, k) * (f(k) + f(n - k))` for every `1 ≤ n < 12` and `1 ≤ k < ⌊n / 2⌋`. -/
theorem mls19_lemma1_small_strict {n k : ℕ} (hn1 : 1 ≤ n) (hn : n < 12)
    (hk1 : 1 ≤ k) (hk : k < n / 2) :
    permOptLen n < n.choose k * (permOptLen k + permOptLen (n - k)) := by
  interval_cases n <;> interval_cases k <;>
    simp only [Nat.reduceSub, permOptLen_one, permOptLen_2, permOptLen_3, permOptLen_4,
      permOptLen_5, permOptLen_6, permOptLen_7, permOptLen_8, permOptLen_9, permOptLen_10,
      permOptLen_11] <;>
    decide

/-! ## Section 4: Division-Free Structural Induction (Lemma 2) and Conditional Theorem 3 -/

/-- The balanced-split optimality property (Lemma 1 inequality), discharged unconditionally in
`PNP.MLS19PermRegexBoundsAndOptTheorem`. -/
def BalancedSplitOptimal : Prop :=
  ∀ n k : ℕ, 1 ≤ n → 0 < k → k < n →
    permOptLen n ≤ n.choose k * (permOptLen k + permOptLen (n - k))

/-- Concatenation decomposition lemma: if `E₁ · E₂` matches only words in `permLang S`, and
`u₀ ∈ L(E₁)`, `v₀ ∈ L(E₂)`, then `S` partitions disjointly into `S₁ = u₀.toFinset` and
`S₂ = v₀.toFinset`, with `L(E₁) ⊆ permLang S₁` and `L(E₂) ⊆ permLang S₂`. -/
private theorem comp_partition_permLang {α : Type*} [DecidableEq α]
    {E₁ E₂ : RegularExpression α} {S : Finset α}
    (hsub : ∀ w, w ∈ (RegularExpression.comp E₁ E₂).matches' → w ∈ permLang S)
    {u₀ v₀ : List α} (hu₀ : u₀ ∈ E₁.matches') (hv₀ : v₀ ∈ E₂.matches') :
    Disjoint u₀.toFinset v₀.toFinset ∧
    u₀.toFinset ∪ v₀.toFinset = S ∧
    (∀ u, u ∈ E₁.matches' → u ∈ permLang u₀.toFinset) ∧
    (∀ v, v ∈ E₂.matches' → v ∈ permLang v₀.toFinset) := by
  have hmem0 : u₀ ++ v₀ ∈ permLang S := by
    apply hsub
    rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul]
    exact ⟨u₀, hu₀, v₀, hv₀, rfl⟩
  obtain ⟨hnd0, hset0⟩ := hmem0
  have hnd_parts := List.nodup_append.mp hnd0
  have hdisj : Disjoint u₀.toFinset v₀.toFinset := by
    rw [Finset.disjoint_left]
    intro x hxu hxv
    exact hnd_parts.2.2 x (List.mem_toFinset.mp hxu) x (List.mem_toFinset.mp hxv) rfl
  have hunion : u₀.toFinset ∪ v₀.toFinset = S := by
    rw [← List.toFinset_append, hset0]
  refine ⟨hdisj, hunion, ?_, ?_⟩
  · intro u hu
    have hmem : u ++ v₀ ∈ permLang S := by
      apply hsub
      rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul]
      exact ⟨u, hu, v₀, hv₀, rfl⟩
    obtain ⟨hnd, hset⟩ := hmem
    have hp := List.nodup_append.mp hnd
    refine ⟨hp.1, ?_⟩
    ext x
    have hx_in : x ∈ u.toFinset ∪ v₀.toFinset ↔ x ∈ u₀.toFinset ∪ v₀.toFinset := by
      rw [← List.toFinset_append, hset, hunion]
    simp only [Finset.mem_union] at hx_in
    constructor
    · intro hxu
      have hxnotv : x ∉ v₀.toFinset := by
        intro hxv
        exact hp.2.2 x (List.mem_toFinset.mp hxu) x (List.mem_toFinset.mp hxv) rfl
      exact (hx_in.mp (Or.inl hxu)).resolve_right hxnotv
    · intro hxu₀
      have hxnotv : x ∉ v₀.toFinset := Finset.disjoint_left.mp hdisj hxu₀
      exact (hx_in.mpr (Or.inl hxu₀)).resolve_right hxnotv
  · intro v hv
    have hmem : u₀ ++ v ∈ permLang S := by
      apply hsub
      rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul]
      exact ⟨u₀, hu₀, v, hv, rfl⟩
    obtain ⟨hnd, hset⟩ := hmem
    have hp := List.nodup_append.mp hnd
    refine ⟨hp.2.1, ?_⟩
    ext x
    have hx_in : x ∈ u₀.toFinset ∪ v.toFinset ↔ x ∈ u₀.toFinset ∪ v₀.toFinset := by
      rw [← List.toFinset_append, hset, hunion]
    simp only [Finset.mem_union] at hx_in
    constructor
    · intro hxv
      have hxnotu : x ∉ u₀.toFinset := by
        intro hxu
        exact hp.2.2 x (List.mem_toFinset.mp hxu) x (List.mem_toFinset.mp hxv) rfl
      exact (hx_in.mp (Or.inr hxv)).resolve_left hxnotu
    · intro hxv₀
      have hxnotu : x ∉ u₀.toFinset := Finset.disjoint_right.mp hdisj hxv₀
      exact (hx_in.mpr (Or.inr hxv₀)).resolve_left hxnotu

/-- **Division-Free Structural-Induction Lemma 2 (Molina Lovett–Shallit 2019, Section 3):**
assuming `BalancedSplitOptimal`, for *every* Kleene `RegularExpression α` `E` whose language lies
in `permLang S` (`|S| ≥ 1`) and *every* finite witness set `W ⊆ L(E)`,
`|W| · f(|S|) ≤ |S|! · alphLen E`.

Handles all six constructors (`.zero`, `.epsilon`, `.char`, `.plus`, `.comp`, `.star`) directly
with zero division and zero minimality assumptions (in particular handling empty-side factors such
as `∅* · a`). -/
theorem mls19_lemma2_structural {α : Type*} [DecidableEq α] (hBal : BalancedSplitOptimal)
    (E : RegularExpression α) :
    ∀ (S : Finset α) (W : Finset (List α)),
      1 ≤ S.card →
      (∀ w, w ∈ E.matches' → w ∈ permLang S) →
      (∀ w ∈ W, w ∈ E.matches') →
      W.card * permOptLen S.card ≤ S.card.factorial * alphLen E := by
  classical
  induction E with
  | zero =>
    intro S W _ _ hW
    have hWempty : W = ∅ := by
      ext w
      simp only [Finset.notMem_empty, iff_false]
      intro hw
      exact hW w hw
    simp [hWempty]
  | epsilon =>
    intro S W hS hsub _
    exfalso
    have hnil : ([] : List α) ∈ (RegularExpression.epsilon : RegularExpression α).matches' := by
      rw [RegularExpression.one_def, RegularExpression.matches'_epsilon]
      rfl
    exact nil_not_mem_permLang hS (hsub [] hnil)
  | char a =>
    intro S W hS hsub hW
    have ha : [a] ∈ permLang S := by
      apply hsub
      rw [RegularExpression.matches'_char]
      rfl
    have hlen : S.card = 1 := (length_eq_card_of_mem_permLang ha).symm
    have hWsub : W ⊆ {[a]} := by
      intro w hw
      have := hW w hw
      rw [RegularExpression.matches'_char] at this
      exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp this)
    have hWle : W.card ≤ 1 := by
      simpa using Finset.card_le_card hWsub
    rw [hlen, permOptLen_one, Nat.factorial_one, alphLen_char]
    omega
  | star E' _ =>
    intro S _ hS hsub _
    exfalso
    have hnil : ([] : List α) ∈ (RegularExpression.star E').matches' := by
      rw [RegularExpression.matches'_star]
      exact Language.nil_mem_kstar _
    exact nil_not_mem_permLang hS (hsub [] hnil)
  | plus E₁ E₂ ih₁ ih₂ =>
    intro S W hS hsub hW
    have hsub₁ : ∀ w, w ∈ E₁.matches' → w ∈ permLang S := by
      intro w hw
      apply hsub
      rw [RegularExpression.plus_def, RegularExpression.matches'_add, Language.mem_add]
      exact Or.inl hw
    have hsub₂ : ∀ w, w ∈ E₂.matches' → w ∈ permLang S := by
      intro w hw
      apply hsub
      rw [RegularExpression.plus_def, RegularExpression.matches'_add, Language.mem_add]
      exact Or.inr hw
    let W₁ := W.filter (fun w => w ∈ E₁.matches')
    let W₂ := W.filter (fun w => w ∈ E₂.matches')
    have hWcov : W ⊆ W₁ ∪ W₂ := by
      intro w hw
      have hm := hW w hw
      rw [RegularExpression.plus_def, RegularExpression.matches'_add, Language.mem_add] at hm
      rw [Finset.mem_union]
      rcases hm with h1 | h2
      · exact Or.inl (Finset.mem_filter.mpr ⟨hw, h1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hw, h2⟩)
    have hcard : W.card ≤ W₁.card + W₂.card :=
      (Finset.card_le_card hWcov).trans (Finset.card_union_le W₁ W₂)
    have h1 := ih₁ S W₁ hS hsub₁ (fun w hw => (Finset.mem_filter.mp hw).2)
    have h2 := ih₂ S W₂ hS hsub₂ (fun w hw => (Finset.mem_filter.mp hw).2)
    rw [alphLen_plus]
    calc
      W.card * permOptLen S.card
          ≤ (W₁.card + W₂.card) * permOptLen S.card := Nat.mul_le_mul_right _ hcard
      _ = W₁.card * permOptLen S.card + W₂.card * permOptLen S.card := by ring
      _ ≤ S.card.factorial * alphLen E₁ + S.card.factorial * alphLen E₂ := Nat.add_le_add h1 h2
      _ = S.card.factorial * (alphLen E₁ + alphLen E₂) := by ring
  | comp E₁ E₂ ih₁ ih₂ =>
    intro S W hS hsub hW
    by_cases hWne : W.Nonempty
    · obtain ⟨w₀, hw₀⟩ := hWne
      have hm₀ := hW w₀ hw₀
      rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul] at hm₀
      obtain ⟨u₀, hu₀, v₀, hv₀, _⟩ := hm₀
      obtain ⟨hdisj, hunion, hsub₁, hsub₂⟩ := comp_partition_permLang hsub hu₀ hv₀
      set S₁ := u₀.toFinset
      set S₂ := v₀.toFinset
      have hcard_sum : S₁.card + S₂.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      by_cases hS₁ : S₁.card = 0
      · have hS₁e : S₁ = ∅ := Finset.card_eq_zero.mp hS₁
        have hS₂eq : S₂ = S := by simpa [hS₁e] using hunion
        have hW₂ : ∀ w ∈ W, w ∈ E₂.matches' := by
          intro w hw
          have hm := hW w hw
          rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul] at hm
          obtain ⟨u, hu, v, hv, rfl⟩ := hm
          have hu_nil : u = [] := eq_nil_of_mem_permLang_empty (hS₁e ▸ hsub₁ u hu)
          simpa [hu_nil] using hv
        have h2 := ih₂ S W hS (hS₂eq ▸ hsub₂) hW₂
        rw [alphLen_comp]
        exact h2.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
      · by_cases hS₂ : S₂.card = 0
        · have hS₂e : S₂ = ∅ := Finset.card_eq_zero.mp hS₂
          have hS₁eq : S₁ = S := by simpa [hS₂e] using hunion
          have hW₁ : ∀ w ∈ W, w ∈ E₁.matches' := by
            intro w hw
            have hm := hW w hw
            rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul] at hm
            obtain ⟨u, hu, v, hv, rfl⟩ := hm
            have hv_nil : v = [] := eq_nil_of_mem_permLang_empty (hS₂e ▸ hsub₂ v hv)
            simpa [hv_nil] using hu
          have h1 := ih₁ S W hS (hS₁eq ▸ hsub₁) hW₁
          rw [alphLen_comp]
          exact h1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
        · have hS₁pos : 1 ≤ S₁.card := by omega
          have hS₂pos : 1 ≤ S₂.card := by omega
          let n₁ := S₁.card
          let n₂ := S₂.card
          let n := S.card
          let W₁ : Finset (List α) := W.image (List.take n₁)
          let W₂ : Finset (List α) := W.image (List.drop n₁)
          have hW₁mem : ∀ u ∈ W₁, u ∈ E₁.matches' := by
            intro u hu
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
            have hm := hW w hw
            rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul] at hm
            obtain ⟨u', hu', v', _, rfl⟩ := hm
            have hlen_u' : u'.length = n₁ := length_eq_card_of_mem_permLang (hsub₁ u' hu')
            simpa [hlen_u'] using hu'
          have hW₂mem : ∀ v ∈ W₂, v ∈ E₂.matches' := by
            intro v hv
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
            have hm := hW w hw
            rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.mem_mul] at hm
            obtain ⟨u', hu', v', hv', rfl⟩ := hm
            have hlen_u' : u'.length = n₁ := length_eq_card_of_mem_permLang (hsub₁ u' hu')
            simpa [hlen_u'] using hv'
          have hW_sub_prod : W ⊆ (W₁ ×ˢ W₂).image (fun p => p.1 ++ p.2) := by
            intro w hw
            rw [Finset.mem_image]
            refine ⟨(w.take n₁, w.drop n₁), ?_, List.take_append_drop n₁ w⟩
            exact Finset.mem_product.mpr
              ⟨Finset.mem_image_of_mem _ hw, Finset.mem_image_of_mem _ hw⟩
          have hWcard : W.card ≤ W₁.card * W₂.card := by
            calc
              W.card ≤ ((W₁ ×ˢ W₂).image (fun p => p.1 ++ p.2)).card :=
                Finset.card_le_card hW_sub_prod
              _ ≤ (W₁ ×ˢ W₂).card := Finset.card_image_le
              _ = W₁.card * W₂.card := Finset.card_product W₁ W₂
          have hW₁_le : W₁.card ≤ n₁.factorial :=
            card_le_factorial_of_subset_permLang (fun u hu => hsub₁ u (hW₁mem u hu))
          have hW₂_le : W₂.card ≤ n₂.factorial :=
            card_le_factorial_of_subset_permLang (fun v hv => hsub₂ v (hW₂mem v hv))
          have h1 := ih₁ S₁ W₁ hS₁pos hsub₁ hW₁mem
          have h2 := ih₂ S₂ W₂ hS₂pos hsub₂ hW₂mem
          have hsplit : permOptLen n ≤ n.choose n₁ * (permOptLen n₁ + permOptLen n₂) := by
            have hn₂ : n - n₁ = n₂ := by omega
            rw [← hn₂]
            exact hBal n n₁ hS (by omega) (by omega)
          have hfac : n.choose n₁ * n₁.factorial * n₂.factorial = n.factorial := by
            have hn₂ : n - n₁ = n₂ := by omega
            rw [← hn₂]
            exact Nat.choose_mul_factorial_mul_factorial (by omega)
          rw [alphLen_comp]
          calc
            W.card * permOptLen n
                ≤ (W₁.card * W₂.card) * (n.choose n₁ * (permOptLen n₁ + permOptLen n₂)) :=
                  Nat.mul_le_mul hWcard hsplit
            _ = n.choose n₁ * (W₂.card * (W₁.card * permOptLen n₁) +
                  W₁.card * (W₂.card * permOptLen n₂)) := by ring
            _ ≤ n.choose n₁ * (n₂.factorial * (n₁.factorial * alphLen E₁) +
                  n₁.factorial * (n₂.factorial * alphLen E₂)) := by
                  refine Nat.mul_le_mul_left _ (Nat.add_le_add ?_ ?_)
                  · exact Nat.mul_le_mul hW₂_le h1
                  · exact Nat.mul_le_mul hW₁_le h2
            _ = (n.choose n₁ * n₁.factorial * n₂.factorial) * (alphLen E₁ + alphLen E₂) := by ring
            _ = n.factorial * (alphLen E₁ + alphLen E₂) := by rw [hfac]
    · rw [Finset.not_nonempty_iff_eq_empty] at hWne
      simp [hWne]

/-- Minimum alphabetic length `ℓ(n, k)` of a regular expression specifying a subset of `P_n` of
cardinality at least `k` (Section 3 of Molina Lovett–Shallit 2019). -/
noncomputable def minPermAlphLen (n k : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ E : RegularExpression (Fin n),
    alphLen E = m ∧
    (∀ w, w ∈ E.matches' → w ∈ permLangFin n) ∧
    ∃ W : Finset (List (Fin n)), k ≤ W.card ∧ ∀ w ∈ W, w ∈ E.matches' }

/-- The feasibility set defining `minPermAlphLen n k` is nonempty whenever `1 ≤ n` and `k ≤ n!`,
witnessed by `permRegexFin n`. -/
theorem minPermAlphLen_set_nonempty {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n.factorial) :
    { m : ℕ | ∃ E : RegularExpression (Fin n),
      alphLen E = m ∧
      (∀ w, w ∈ E.matches' → w ∈ permLangFin n) ∧
      ∃ W : Finset (List (Fin n)), k ≤ W.card ∧ ∀ w ∈ W, w ∈ E.matches' }.Nonempty := by
  refine ⟨permOptLen n, permRegexFin n, permRegexFin_alphLen hn, ?_, ?_⟩
  · intro w hw; rwa [permRegexFin_matches' hn] at hw
  · refine ⟨permFinset (Finset.univ : Finset (Fin n)), ?_, ?_⟩
    · rw [permFinset_card, Finset.card_univ, Fintype.card_fin]; exact hk
    · intro w hw
      rw [permRegexFin_matches' hn, permLangFin]
      exact mem_permFinset.mp hw

/-- Upper bound `ℓ(n, k) ≤ f(n)` for all `1 ≤ n` and `k ≤ n!`. -/
theorem minPermAlphLen_le_permOptLen {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n.factorial) :
    minPermAlphLen n k ≤ permOptLen n := by
  apply Nat.sInf_le
  refine ⟨permRegexFin n, permRegexFin_alphLen hn, ?_, ?_⟩
  · intro w hw; rwa [permRegexFin_matches' hn] at hw
  · refine ⟨permFinset (Finset.univ : Finset (Fin n)), ?_, ?_⟩
    · rw [permFinset_card, Finset.card_univ, Fintype.card_fin]; exact hk
    · intro w hw
      rw [permRegexFin_matches' hn, permLangFin]
      exact mem_permFinset.mp hw

/-- Conditional pure-`ℕ` Lemma 2 for `minPermAlphLen`:
`k * f(n) ≤ n! * ℓ(n, k)` for all `1 ≤ n` and `k ≤ n!`. -/
theorem mls19_lemma2_conditional_nat (hBal : BalancedSplitOptimal)
    {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n.factorial) :
    k * permOptLen n ≤ n.factorial * minPermAlphLen n k := by
  have hmem := Nat.sInf_mem (minPermAlphLen_set_nonempty hn hk)
  obtain ⟨E, hElen, hEsub, W, hWk, hWE⟩ := hmem
  have hstruct := mls19_lemma2_structural hBal E (Finset.univ : Finset (Fin n)) W
    (by simp [hn]) hEsub hWE
  simp only [Finset.card_univ, Fintype.card_fin] at hstruct
  rw [hElen] at hstruct
  exact (Nat.mul_le_mul_right _ hWk).trans hstruct

/-- Conditional exact optimality of `permRegexFin n` (`Theorem 3`) for any finite alphabet `S`. -/
theorem mls19_thm3_conditional_finset {α : Type*} [DecidableEq α] (hBal : BalancedSplitOptimal)
    {S : Finset α} (hS : 1 ≤ S.card) (E : RegularExpression α)
    (hE : E.matches' = permLang S) :
    permOptLen S.card ≤ alphLen E := by
  have hstruct := mls19_lemma2_structural hBal E S (permFinset S) hS
    (fun w hw => hE ▸ hw)
    (fun w hw => hE.symm ▸ mem_permFinset.mp hw)
  rw [permFinset_card] at hstruct
  exact Nat.le_of_mul_le_mul_left hstruct (Nat.factorial_pos S.card)

/-- Explicit counterexample witnessing why Lemma 2 must handle all six constructors of
`RegularExpression α` directly: `E := ∅* · 0` specifies `P_1` with minimum alphabetic length
`1 = f(1)` even though `E` syntactically contains both `.star` and `.zero`. -/
theorem mls19_e1_star_empty_counterexample :
    let E : RegularExpression (Fin 1) := .comp (.star .zero) (.char 0)
    E.matches' = permLangFin 1 ∧ alphLen E = permOptLen 1 := by
  intro E
  refine ⟨?_, by simp [E]⟩
  ext w
  simp only [E, RegularExpression.comp_def, RegularExpression.matches'_mul,
    RegularExpression.matches'_star, RegularExpression.zero_def, RegularExpression.matches'_zero,
    RegularExpression.matches'_char, Language.mem_mul]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    have hu' : u = [] := by
      rw [Language.mem_kstar] at hu
      obtain ⟨L, rfl, hL⟩ := hu
      cases L with
      | nil => rfl
      | cons y ys => exact False.elim (hL y List.mem_cons_self)
    have hv' : v = [0] := Set.mem_singleton_iff.mp hv
    subst hu'; subst hv'
    change ([0] : List (Fin 1)).Nodup ∧ ([0] : List (Fin 1)).toFinset = Finset.univ
    refine ⟨by simp, ?_⟩
    ext x
    fin_cases x
    simp
  · intro hw
    have hlen := length_eq_card_of_mem_permLang hw
    simp only [Finset.card_univ, Fintype.card_fin] at hlen
    cases w with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        fin_cases a
        exact ⟨[], Language.nil_mem_kstar _, [0], Set.mem_singleton_iff.mpr rfl, rfl⟩
      | cons _ _ => simp at hlen

end PNP.MLS19PermRegexOptimalityCore
