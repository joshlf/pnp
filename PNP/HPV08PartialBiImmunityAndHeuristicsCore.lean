/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hitchcock–Pavan–Vinodchandran (2008): Partial `P`-Bi-Immunity and Consistent `P`-Heuristics

This module establishes the computational model, fixed-length slice density calculus, and core
partial bi-immunity theorems for John M. Hitchcock, Aduri Pavan, and N. V. Vinodchandran,
*"Partial Bi-immunity, Scaled Dimension, and NP-Completeness"*, *Theory of Computing Systems*
**42**(1):131–142 (2008), `doi:10.1007/s00224-007-9000-2` (conference version in *19th IEEE
CCC '04*, pp. 136–143, `doi:10.1109/ccc.2004.1313842`).

## Main Components

1. **Binary words, pairing, binary naturals, and fixed-length slices (Section 1).**
   Defines binary words `Word := List Bool`, languages `Lang := Word → Bool`, self-delimiting
   pairing `pairWord`/`unpairWord`, LSB-first natural encodings `natOfWord`/`wordOfNat`, fixed-width
   bit vectors `fixedBits`, and the exact length-`n` slice `sliceFinset L n` with cardinality
   `sliceCard L n`.
2. **Unified clocked word-program model `Prog` and Gödel coding (Section 2).**
   Defines a concrete sequential step-counted word-program algebra `Prog` equipped with a
   fuel-bounded universal evaluator `evalSteps`/`evalOut`, exact additive fuel monotonicity
   (`evalSteps_add`), a linear output-length-versus-time invariant (`evalSteps_length_le`), and an
   explicit invertible Gödel numbering `encodeProg`/`decodeProg`.
3. **Complexity classes `InFP`, `InP`, `InNP`, `InEXP`, and closure laws (Section 3).**
   Defines polynomial-time functions `InFP`, deterministic polynomial time `InP`, nondeterministic
   polynomial time `InNP`, and deterministic exponential time `InEXP` over the single unified model
   `Prog`. Proves closure of `InP` under complement, intersection, union, and `InFP`-pullback,
   inclusions `InP ⊆ InNP` and `InP ⊆ InEXP`, and membership of the tally singleton set
   `zeroTallyLang` and the half-slice prefix set `zeroPrefixLang` in `InP`.
4. **Almost-everywhere `f(n)`-partial `P`-bi-immunity and consistent `P`-heuristics (Section 4).**
   Defines `IsAEPartialPBiImmune f L` and globally `L`-consistent three-valued `P`-heuristics, and
   proves three core theorems:
   - `hpv08_partial_bi_immune_iff_heuristic_bound`: exact equivalence between almost-everywhere
     `f`-partial `P`-bi-immunity and sub-`f(n)` slice decision bounds on every slice-consistent
     `P`-heuristic (plus the `2 · f(n)` global-consistency abstention corollary).
   - `hpv08_no_lang_in_P_is_half_exp_bi_immune`: no language in `InP` can be `2^(n - 1)`-partially
     `P`-bi-immune.
   - `hpv08_ae_one_partial_bi_immune_impossible`: no language whatsoever can be almost-everywhere
     `1`-partially `P`-bi-immune (witnessed at every length by `zeroTallyLang ∈ InP`).

## Scope Notes

- All complexity classes (`InFP`, `InP`, `InNP`, `InEXP`) are defined natively over the concrete
  sequential clocked algebra `Prog` with explicit fuel accounting (including `budget + 1` charges
  for bounded universal simulation `univSim` and per-iteration charges for `foldNat`). Equivalence
  with multitape Turing machines is not mechanized.
-/

set_option autoImplicit false

namespace PNP.HPV08

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, Binary Naturals, and Slices -/

/-- Binary words over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang : Type := Word → Bool

/-- Complement of a decision language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Intersection of two decision languages. -/
def interLang (A B : Lang) : Lang := fun x => A x && B x

/-- Union of two decision languages. -/
def unionLang (A B : Lang) : Lang := fun x => A x || B x

/-- Complement is an involution on languages. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x
  simp [complLang]

/-- Self-delimiting bit-doubling prefix used by `pairWord`: prefixes each bit with `true`. -/
def doubleBits : Word → Word
  | [] => []
  | b :: bs => true :: b :: doubleBits bs

/-- Length of `doubleBits w` is exactly twice `w.length`. -/
@[simp] theorem doubleBits_length (w : Word) : (doubleBits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons _ bs ih => simp [doubleBits, ih]; omega

/-- Self-delimiting pairing of two binary words into a single binary word. -/
def pairWord (u v : Word) : Word := doubleBits u ++ false :: v

/-- Length of `pairWord u v` is `2 * u.length + 1 + v.length`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + 1 + v.length := by
  simp [pairWord, doubleBits_length]; omega

/-- Decoder inverse to `pairWord`, scanning `(true, b)` pairs until a `false` delimiter. -/
def unpairWord : Word → Word × Word
  | true :: b :: rest =>
      let p := unpairWord rest
      (b :: p.1, p.2)
  | false :: rest => ([], rest)
  | _ => ([], [])

/-- `unpairWord` is a total left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) : unpairWord (pairWord u v) = (u, v) := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
      show (b :: (unpairWord (pairWord bs v)).1, (unpairWord (pairWord bs v)).2) = (b :: bs, v)
      rw [ih]

/-- First projection of `unpairWord` has length at most `w.length`. -/
theorem unpairWord_fst_length_le (w : Word) : (unpairWord w).1.length ≤ w.length := by
  match w with
  | [] => simp [unpairWord]
  | [false] => simp [unpairWord]
  | [true] => simp [unpairWord]
  | false :: rest => simp [unpairWord]
  | true :: b :: rest =>
      have ih := unpairWord_fst_length_le rest
      simp [unpairWord]
      omega

/-- Second projection of `unpairWord` has length at most `w.length`. -/
theorem unpairWord_snd_length_le (w : Word) : (unpairWord w).2.length ≤ w.length := by
  match w with
  | [] => simp [unpairWord]
  | [false] => simp [unpairWord]
  | [true] => simp [unpairWord]
  | false :: rest => simp [unpairWord]
  | true :: b :: rest =>
      have ih := unpairWord_snd_length_le rest
      simp [unpairWord]
      omega

/-- LSB-first natural number decoded from a binary word. -/
def natOfWord : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfWord bs

/-- Canonical LSB-first binary word encoding of a natural number (`0 ↦ []`). -/
def wordOfNat (n : Nat) : Word :=
  if h : n = 0 then []
  else (n % 2 == 1) :: wordOfNat (n / 2)
termination_by n
decreasing_by omega

/-- `wordOfNat 0` is the empty word. -/
@[simp] theorem wordOfNat_zero : wordOfNat 0 = [] := by
  rw [wordOfNat]; simp

/-- Unfolding equation for `wordOfNat` on positive naturals. -/
theorem wordOfNat_pos {n : Nat} (hn : n ≠ 0) :
    wordOfNat n = (n % 2 == 1) :: wordOfNat (n / 2) := by
  rw [wordOfNat]; simp [hn]

/-- `natOfWord` is a left inverse to `wordOfNat`. -/
@[simp] theorem natOfWord_wordOfNat (n : Nat) : natOfWord (wordOfNat n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst h; simp [natOfWord]
    · rw [wordOfNat_pos h, natOfWord, ih (n / 2) (by omega)]
      by_cases hmod : n % 2 = 1
      · simp [hmod]; omega
      · have h0 : n % 2 = 0 := by omega
        simp [h0]; omega

/-- Length of `wordOfNat n` is bounded above by `n`. -/
theorem wordOfNat_length_le (n : Nat) : (wordOfNat n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst h; simp
    · rw [wordOfNat_pos h, List.length_cons]
      have hsub := ih (n / 2) (by omega)
      omega

/-- Binary word length of `wordOfNat n` is at most `k` whenever `n < 2 ^ k`. -/
theorem wordOfNat_length_le_of_lt_two_pow {n k : Nat} (h : n < 2 ^ k) :
    (wordOfNat n).length ≤ k := by
  induction k generalizing n with
  | zero =>
      have hn : n = 0 := by omega
      subst hn; simp
  | succ k ih =>
      by_cases hn : n = 0
      · subst hn; simp
      · rw [wordOfNat_pos hn, List.length_cons]
        have hdiv : n / 2 < 2 ^ k := by
          have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          omega
        have := ih hdiv
        omega

/-- Every binary word `w` decodes to a natural strictly less than `2 ^ w.length`. -/
theorem natOfWord_lt_two_pow (w : Word) : natOfWord w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfWord]
  | cons b bs ih =>
      simp only [natOfWord, List.length_cons]
      have hpow : 2 ^ (bs.length + 1) = 2 * 2 ^ bs.length := by ring
      cases b with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; omega
      | true => simp only [↓reduceIte]; omega

/-- Length of `wordOfNat (2 ^ n)` is exactly `n + 1`. -/
theorem wordOfNat_two_pow_length (n : Nat) : (wordOfNat (2 ^ n)).length = n + 1 := by
  induction n with
  | zero =>
      rw [show (2 : Nat) ^ 0 = 1 by rfl, wordOfNat_pos (by omega)]
      simp
  | succ n ih =>
      have hne : 2 ^ (n + 1) ≠ 0 := by positivity
      rw [wordOfNat_pos hne, List.length_cons]
      have hdiv : 2 ^ (n + 1) / 2 = 2 ^ n := by
        rw [show 2 ^ (n + 1) = 2 ^ n * 2 by ring]
        exact Nat.mul_div_cancel (2 ^ n) (by omega)
      rw [hdiv, ih]

/-- Fixed-width LSB-first binary word of exact length `n` representing `w mod 2^n`. -/
def fixedBits : Nat → Nat → Word
  | 0, _ => []
  | n + 1, w => (w % 2 == 1) :: fixedBits n (w / 2)

/-- `fixedBits n w` always has exact length `n`. -/
@[simp] theorem fixedBits_length (n w : Nat) : (fixedBits n w).length = n := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih => simp [fixedBits, ih]

/-- Decoding `fixedBits n w` recovers `w % 2 ^ n`. -/
theorem natOfWord_fixedBits (n w : Nat) : natOfWord (fixedBits n w) = w % 2 ^ n := by
  induction n generalizing w with
  | zero => simp [fixedBits, natOfWord, Nat.mod_one]
  | succ n ih =>
      simp only [fixedBits, natOfWord, ih]
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      have hdiv1 := Nat.div_add_mod w 2
      have hdiv2 := Nat.div_add_mod (w / 2) (2 ^ n)
      have hlt2 : (w / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
      have hmod_eq : w % (2 * 2 ^ n) = w % 2 + 2 * ((w / 2) % 2 ^ n) := by
        have hdecomp : w = (2 * 2 ^ n) * (w / 2 / 2 ^ n) + (w % 2 + 2 * ((w / 2) % 2 ^ n)) := by
          nlinarith
        have hlt : w % 2 + 2 * ((w / 2) % 2 ^ n) < 2 * 2 ^ n := by omega
        conv_lhs => rw [hdecomp]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hpow, hmod_eq]
      by_cases hmod : w % 2 = 1
      · simp [hmod]
      · have h0 : w % 2 = 0 := by omega
        simp [h0]

/-- For `w < 2 ^ n`, decoding `fixedBits n w` recovers `w` identically. -/
theorem natOfWord_fixedBits_of_lt {n w : Nat} (hw : w < 2 ^ n) :
    natOfWord (fixedBits n w) = w := by
  rw [natOfWord_fixedBits, Nat.mod_eq_of_lt hw]

/-- Any word `y` of length `n` equals `fixedBits n (natOfWord y)`. -/
theorem fixedBits_natOfWord (y : Word) : fixedBits y.length (natOfWord y) = y := by
  induction y with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons, fixedBits, natOfWord]
      cases b with
      | false =>
          have hm : (0 + 2 * natOfWord bs) % 2 = 0 := by omega
          have hd : (0 + 2 * natOfWord bs) / 2 = natOfWord bs := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, hm, hd, ih]
          rfl
      | true =>
          have hm : (1 + 2 * natOfWord bs) % 2 = 1 := by omega
          have hd : (1 + 2 * natOfWord bs) / 2 = natOfWord bs := by omega
          simp only [↓reduceIte, hm, hd, beq_self_eq_true, ih]

/-- The finite set of all binary words of exact length `n`. -/
def wordsOfLen (n : Nat) : Finset Word :=
  (Finset.range (2 ^ n)).image (fixedBits n)

/-- Membership in `wordsOfLen n` characterizes exact length `n`. -/
@[simp] theorem mem_wordsOfLen {n : Nat} {y : Word} :
    y ∈ wordsOfLen n ↔ y.length = n := by
  constructor
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩
    exact fixedBits_length n w
  · intro hlen
    refine Finset.mem_image.mpr ⟨natOfWord y, Finset.mem_range.mpr ?_, ?_⟩
    · rw [← hlen]; exact natOfWord_lt_two_pow y
    · rw [← hlen]; exact fixedBits_natOfWord y

/-- There are exactly `2 ^ n` binary words of length `n`. -/
@[simp] theorem card_wordsOfLen (n : Nat) : (wordsOfLen n).card = 2 ^ n := by
  unfold wordsOfLen
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range (2 ^ n)
  · intro a ha b hb hab
    have ha' : a < 2 ^ n := Finset.mem_range.mp ha
    have hb' : b < 2 ^ n := Finset.mem_range.mp hb
    have h1 := congrArg natOfWord hab
    rw [natOfWord_fixedBits_of_lt ha', natOfWord_fixedBits_of_lt hb'] at h1
    exact h1

/-- The length-`n` slice `L^{=n}` of a language `L`, as a `Finset Word`. -/
def sliceFinset (L : Lang) (n : Nat) : Finset Word :=
  (wordsOfLen n).filter (fun x => L x = true)

/-- Membership in `sliceFinset L n`. -/
@[simp] theorem mem_sliceFinset {L : Lang} {n : Nat} {x : Word} :
    x ∈ sliceFinset L n ↔ x.length = n ∧ L x = true := by
  simp [sliceFinset]

/-- Cardinality `|L^{=n}|` of the length-`n` slice of a language `L`. -/
def sliceCard (L : Lang) (n : Nat) : Nat := (sliceFinset L n).card

/-- Slice cardinality never exceeds `2 ^ n`. -/
theorem sliceCard_le_two_pow (L : Lang) (n : Nat) : sliceCard L n ≤ 2 ^ n := by
  calc
    sliceCard L n ≤ (wordsOfLen n).card := Finset.card_filter_le _ _
    _ = 2 ^ n := card_wordsOfLen n

/-- Slice cardinalities of `L` and its complement `complLang L` sum to `2 ^ n`. -/
theorem sliceCard_add_compl (L : Lang) (n : Nat) :
    sliceCard L n + sliceCard (complLang L) n = 2 ^ n := by
  unfold sliceCard sliceFinset complLang
  have hpart := Finset.card_filter_add_card_filter_not
    (s := wordsOfLen n) (p := fun x => L x = true)
  rw [card_wordsOfLen] at hpart
  have hcompl :
      (wordsOfLen n).filter (fun x => (!L x) = true) =
      (wordsOfLen n).filter (fun x => ¬(L x = true)) := by
    ext x
    simp
  rw [hcompl]
  exact hpart

/-- Slice-level inclusion `A^{=n} ⊆ L^{=n}` at length `n`. -/
def SliceSubset (A L : Lang) (n : Nat) : Prop :=
  ∀ x : Word, x.length = n → A x = true → L x = true

/-- Slice inclusion implies monotonicity of `sliceCard`. -/
theorem sliceCard_le_of_sliceSubset {A B : Lang} {n : Nat} (h : SliceSubset A B n) :
    sliceCard A n ≤ sliceCard B n := by
  apply Finset.card_le_card
  intro x hx
  rw [mem_sliceFinset] at hx ⊢
  exact ⟨hx.1, h x hx.1 hx.2⟩

/-- Slice cardinality of a union is at most the sum of the slice cardinalities. -/
theorem sliceCard_union_le (A B : Lang) (n : Nat) :
    sliceCard (unionLang A B) n ≤ sliceCard A n + sliceCard B n := by
  unfold sliceCard
  have hsub : sliceFinset (unionLang A B) n ⊆ sliceFinset A n ∪ sliceFinset B n := by
    intro x hx
    rw [mem_sliceFinset] at hx
    rw [Finset.mem_union, mem_sliceFinset, mem_sliceFinset]
    simp only [unionLang, Bool.or_eq_true] at hx
    rcases hx.2 with hA | hB
    · exact Or.inl ⟨hx.1, hA⟩
    · exact Or.inr ⟨hx.1, hB⟩
  calc
    (sliceFinset (unionLang A B) n).card
        ≤ (sliceFinset A n ∪ sliceFinset B n).card := Finset.card_le_card hsub
    _ ≤ (sliceFinset A n).card + (sliceFinset B n).card := Finset.card_union_le _ _

/-- At every length `n ≥ 1`, either `L` or its complement contains at least `2 ^ (n - 1)` strings
of length `n`. -/
theorem sliceCard_or_compl_ge_half (L : Lang) {n : Nat} (hn : 1 ≤ n) :
    2 ^ (n - 1) ≤ sliceCard L n ∨ 2 ^ (n - 1) ≤ sliceCard (complLang L) n := by
  have hsum := sliceCard_add_compl L n
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => simp [Nat.pow_succ]; omega
  omega

/-- The union of `wordsOfLen ℓ` over all lengths `ℓ < N` has cardinality strictly less than `2 ^ N`. -/
theorem card_words_lt_len (N : Nat) :
    ((Finset.range N).biUnion wordsOfLen).card < 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      have hsub :
          (Finset.range (N + 1)).biUnion wordsOfLen =
            (Finset.range N).biUnion wordsOfLen ∪ wordsOfLen N := by
        rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
      rw [hsub]
      calc
        ((Finset.range N).biUnion wordsOfLen ∪ wordsOfLen N).card
            ≤ ((Finset.range N).biUnion wordsOfLen).card + (wordsOfLen N).card :=
              Finset.card_union_le _ _
        _ < 2 ^ N + 2 ^ N := by
              rw [card_wordsOfLen]
              omega
        _ = 2 ^ (N + 1) := by ring

/-! ## Section 2: Unified Clocked Word-Program Model (`Prog`) and Gödel Coding -/

/-- Binary natural arithmetic operations provided by `Prog.arith`. -/
inductive ArithOp : Type where
  -- Unpacks `(a, b)` via `unpairWord` and returns `wordOfNat (natOfWord a + natOfWord b)`.
  | add
  -- Unpacks `(a, b)` via `unpairWord` and returns `wordOfNat (natOfWord a - natOfWord b)`.
  | sub
  -- Unpacks `(a, b)` via `unpairWord` and returns `[decide (natOfWord a ≤ natOfWord b)]`.
  | le
  -- Returns `wordOfNat (2 ^ natOfWord x)` in `natOfWord x + x.length + 1` steps.
  | pow2
  deriving DecidableEq, Repr

/-- Concrete sequential word-program algebra with explicit step accounting, bounded iteration,
and bounded universal self-simulation (`univSim`). -/
inductive Prog : Type where
  -- Returns a constant binary word `w`.
  | const (w : Word)
  -- Identity map on binary words.
  | id
  -- Prepends a single bit `b`.
  | cons (b : Bool)
  -- Drops the first bit (returning `[]` on `[]`).
  | tail
  -- Extracts the first bit as a singleton word (or `[]` on `[]`).
  | headBit
  -- Returns `[true]` iff the input word is empty, else `[false]`.
  | isNil
  -- Returns `wordOfNat x.length`.
  | len
  -- Unpacks `(nWord, wWord)` and returns `fixedBits (natOfWord nWord) (natOfWord wWord)`.
  | padToLen
  -- Evaluates `p x` and `q x` sequentially and returns `pairWord u v`.
  | pair (p q : Prog)
  -- First projection of `unpairWord`.
  | fst
  -- Second projection of `unpairWord`.
  | snd
  -- Unpacks `(u, v)` and returns `[decide (u = v)]`.
  | eqPair
  -- Unpacks `(u, v)` and returns `u ++ v`.
  | appendPair
  -- Executes binary arithmetic operation `op`.
  | arith (op : ArithOp)
  -- Sequential composition: evaluates `q x`, then `p (q x)`.
  | comp (p q : Prog)
  -- Conditional branch on whether `(pCond x).head? == some true`.
  | cond (pCond pTrue pFalse : Prog)
  -- Bounded loop: evaluates `M := natOfWord (pBound x)`, `acc₀ := pInit x`, then iterates
  -- `acc ← pStep (pairWord (wordOfNat k) (pairWord acc x))` for `k = 0, ..., M - 1`.
  | foldNat (pBound pInit pStep : Prog)
  -- Universal step-bounded simulation: evaluates `(code, arg, budget)`, requires `budget ≤ rem`,
  -- simulates `decodeProg code` on `arg` for `budget` steps, deducts `budget` from remaining fuel,
  -- and returns `true :: out` on halt or `[]` on timeout / invalid code.
  | univSim (pCode pArg pBudget : Prog)
  deriving DecidableEq, Repr

/-- Injectively encodes a binary word as a positive natural number via a sentinel `true` bit. -/
def encodeWord (w : Word) : Nat := natOfWord (w ++ [true])

/-- Inverse decoder for `encodeWord`. -/
def decodeWord (n : Nat) : Word := (wordOfNat n).dropLast

/-- `wordOfNat (natOfWord (w ++ [true]))` recovers `w ++ [true]` exactly. -/
theorem wordOfNat_natOfWord_append_true (w : Word) :
    wordOfNat (natOfWord (w ++ [true])) = w ++ [true] := by
  induction w with
  | nil =>
      simp only [List.nil_append, natOfWord, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
      rw [wordOfNat_pos (by omega)]
      simp
  | cons b bs ih =>
      have hpos : 0 < natOfWord (bs ++ [true]) := by
        clear ih
        induction bs with
        | nil => simp [natOfWord]
        | cons b' bs' ih' =>
            simp only [List.cons_append, natOfWord]
            cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hne : natOfWord ((b :: bs) ++ [true]) ≠ 0 := by
        simp only [List.cons_append, natOfWord]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      rw [wordOfNat_pos hne]
      simp only [List.cons_append, natOfWord]
      cases b with
      | false =>
          have hm : (0 + 2 * natOfWord (bs ++ [true])) % 2 = 0 := by omega
          have hd : (0 + 2 * natOfWord (bs ++ [true])) / 2 = natOfWord (bs ++ [true]) := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, hm, hd, ih]
          rfl
      | true =>
          have hm : (1 + 2 * natOfWord (bs ++ [true])) % 2 = 1 := by omega
          have hd : (1 + 2 * natOfWord (bs ++ [true])) / 2 = natOfWord (bs ++ [true]) := by omega
          simp only [↓reduceIte, hm, hd, beq_self_eq_true, ih]

/-- `decodeWord` is a total left inverse to `encodeWord`. -/
@[simp] theorem decodeWord_encodeWord (w : Word) : decodeWord (encodeWord w) = w := by
  unfold decodeWord encodeWord
  rw [wordOfNat_natOfWord_append_true]
  exact List.dropLast_concat

/-- Tag encoding for `ArithOp`. -/
def encodeArithOp : ArithOp → Nat
  | .add => 0
  | .sub => 1
  | .le => 2
  | .pow2 => 3

/-- Tag decoding for `ArithOp`. -/
def decodeArithOp : Nat → Option ArithOp
  | 0 => some .add
  | 1 => some .sub
  | 2 => some .le
  | 3 => some .pow2
  | _ => none

/-- `decodeArithOp` inverts `encodeArithOp`. -/
@[simp] theorem decodeArithOp_encodeArithOp (op : ArithOp) :
    decodeArithOp (encodeArithOp op) = some op := by
  cases op <;> rfl

/-- Helper packing a tag `t < 18` and payload `m` into `t + 18 * m + 1` so `m < packTag t m`. -/
def packTag (t m : Nat) : Nat := t + 18 * m + 1

/-- Explicit Gödel encoding of `Prog` into `Nat`. -/
def encodeProg : Prog → Nat
  | .const w => packTag 0 (encodeWord w)
  | .id => packTag 1 0
  | .cons b => packTag 2 (if b then 1 else 0)
  | .tail => packTag 3 0
  | .headBit => packTag 4 0
  | .isNil => packTag 5 0
  | .len => packTag 6 0
  | .padToLen => packTag 7 0
  | .pair p q => packTag 8 (Nat.pair (encodeProg p) (encodeProg q))
  | .fst => packTag 9 0
  | .snd => packTag 10 0
  | .eqPair => packTag 11 0
  | .appendPair => packTag 12 0
  | .arith op => packTag 13 (encodeArithOp op)
  | .comp p q => packTag 14 (Nat.pair (encodeProg p) (encodeProg q))
  | .cond c t f =>
      packTag 15 (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)))
  | .foldNat b i s =>
      packTag 16 (Nat.pair (encodeProg b) (Nat.pair (encodeProg i) (encodeProg s)))
  | .univSim c a b =>
      packTag 17 (Nat.pair (encodeProg c) (Nat.pair (encodeProg a) (encodeProg b)))

/-- Fuel-bounded recursive Gödel decoder for `Prog`. -/
def decodeProgAux : Nat → Nat → Option Prog
  | 0, _ => none
  | fuel + 1, n =>
      if n = 0 then none
      else
        let body := n - 1
        let tag := body % 18
        let payload := body / 18
        match tag with
        | 0 => some (.const (decodeWord payload))
        | 1 => if payload = 0 then some .id else none
        | 2 => if payload = 0 then some (.cons false)
               else if payload = 1 then some (.cons true) else none
        | 3 => if payload = 0 then some .tail else none
        | 4 => if payload = 0 then some .headBit else none
        | 5 => if payload = 0 then some .isNil else none
        | 6 => if payload = 0 then some .len else none
        | 7 => if payload = 0 then some .padToLen else none
        | 8 =>
            match decodeProgAux fuel payload.unpair.1, decodeProgAux fuel payload.unpair.2 with
            | some p, some q => some (.pair p q)
            | _, _ => none
        | 9 => if payload = 0 then some .fst else none
        | 10 => if payload = 0 then some .snd else none
        | 11 => if payload = 0 then some .eqPair else none
        | 12 => if payload = 0 then some .appendPair else none
        | 13 => (decodeArithOp payload).map Prog.arith
        | 14 =>
            match decodeProgAux fuel payload.unpair.1, decodeProgAux fuel payload.unpair.2 with
            | some p, some q => some (.comp p q)
            | _, _ => none
        | 15 =>
            let tf := payload.unpair.2
            match decodeProgAux fuel payload.unpair.1,
                  decodeProgAux fuel tf.unpair.1,
                  decodeProgAux fuel tf.unpair.2 with
            | some c, some t, some f => some (.cond c t f)
            | _, _, _ => none
        | 16 =>
            let is := payload.unpair.2
            match decodeProgAux fuel payload.unpair.1,
                  decodeProgAux fuel is.unpair.1,
                  decodeProgAux fuel is.unpair.2 with
            | some b, some i, some s => some (.foldNat b i s)
            | _, _, _ => none
        | 17 =>
            let ab := payload.unpair.2
            match decodeProgAux fuel payload.unpair.1,
                  decodeProgAux fuel ab.unpair.1,
                  decodeProgAux fuel ab.unpair.2 with
            | some c, some a, some b => some (.univSim c a b)
            | _, _, _ => none
        | _ => none

/-- Total Gödel decoder `decodeProg : Nat → Option Prog`. -/
def decodeProg (n : Nat) : Option Prog := decodeProgAux (n + 1) n

/-- Unpacking `packTag t m` with `t < 18` recovers `t` and `m`. -/
private theorem packTag_mod_div {t m : Nat} (ht : t < 18) :
    (packTag t m - 1) % 18 = t ∧ (packTag t m - 1) / 18 = m := by
  unfold packTag
  omega

/-- Auxiliary correctness lemma for `decodeProgAux` whenever `encodeProg p < fuel`. -/
theorem decodeProgAux_encodeProg (p : Prog) :
    ∀ fuel : Nat, encodeProg p < fuel → decodeProgAux fuel (encodeProg p) = some p := by
  induction p with
  | const w =>
      intro fuel hf
      cases fuel with
      | zero => omega
      | succ fuel' =>
          have hne : packTag 0 (encodeWord w) ≠ 0 := by unfold packTag; omega
          have ⟨hmod, hdiv⟩ := packTag_mod_div (m := encodeWord w) (by omega : 0 < 18)
          simp only [encodeProg, decodeProgAux, hne, ↓reduceIte, hmod, hdiv, decodeWord_encodeWord]
  | id =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ _ => simp [encodeProg, decodeProgAux, packTag]
  | cons b =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ _ => cases b <;> simp [encodeProg, decodeProgAux, packTag]
  | tail =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ _ => simp [encodeProg, decodeProgAux, packTag]
  | headBit =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ _ => simp [encodeProg, decodeProgAux, packTag]
  | isNil =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ _ => simp [encodeProg, decodeProgAux, packTag]
  | len =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ _ => simp [encodeProg, decodeProgAux, packTag]
  | padToLen =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ _ => simp [encodeProg, decodeProgAux, packTag]
  | fst =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ _ => simp [encodeProg, decodeProgAux, packTag]
  | snd =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ _ => simp [encodeProg, decodeProgAux, packTag]
  | eqPair =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ _ => simp [encodeProg, decodeProgAux, packTag]
  | appendPair =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ _ => simp [encodeProg, decodeProgAux, packTag]
  | arith op =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ _ => cases op <;> simp [encodeProg, decodeProgAux, encodeArithOp, decodeArithOp, packTag]
  | pair p q ihp ihq =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ fuel' =>
          have hne : packTag 8 (Nat.pair (encodeProg p) (encodeProg q)) ≠ 0 := by
            unfold packTag; omega
          have ⟨hmod, hdiv⟩ :=
            packTag_mod_div (m := Nat.pair (encodeProg p) (encodeProg q)) (by omega : 8 < 18)
          have hp_le := Nat.left_le_pair (encodeProg p) (encodeProg q)
          have hq_le := Nat.right_le_pair (encodeProg p) (encodeProg q)
          have hpf : encodeProg p < fuel' := by simp only [encodeProg, packTag] at hf; omega
          have hqf : encodeProg q < fuel' := by simp only [encodeProg, packTag] at hf; omega
          simp only [encodeProg, decodeProgAux, hne, ↓reduceIte, hmod, hdiv, Nat.unpair_pair,
            ihp fuel' hpf, ihq fuel' hqf]
  | comp p q ihp ihq =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ fuel' =>
          have hne : packTag 14 (Nat.pair (encodeProg p) (encodeProg q)) ≠ 0 := by
            unfold packTag; omega
          have ⟨hmod, hdiv⟩ :=
            packTag_mod_div (m := Nat.pair (encodeProg p) (encodeProg q)) (by omega : 14 < 18)
          have hp_le := Nat.left_le_pair (encodeProg p) (encodeProg q)
          have hq_le := Nat.right_le_pair (encodeProg p) (encodeProg q)
          have hpf : encodeProg p < fuel' := by simp only [encodeProg, packTag] at hf; omega
          have hqf : encodeProg q < fuel' := by simp only [encodeProg, packTag] at hf; omega
          simp only [encodeProg, decodeProgAux, hne, ↓reduceIte, hmod, hdiv, Nat.unpair_pair,
            ihp fuel' hpf, ihq fuel' hqf]
  | cond c t f ihc iht ihf =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ fuel' =>
          have hne : packTag 15 (Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f))) ≠ 0 := by
            unfold packTag; omega
          have ⟨hmod, hdiv⟩ := packTag_mod_div
            (m := Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)))
            (by omega : 15 < 18)
          have hc_le := Nat.left_le_pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f))
          have htf_le := Nat.right_le_pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f))
          have ht_le := Nat.left_le_pair (encodeProg t) (encodeProg f)
          have hf_le := Nat.right_le_pair (encodeProg t) (encodeProg f)
          have hcf : encodeProg c < fuel' := by simp only [encodeProg, packTag] at hf; omega
          have htf : encodeProg t < fuel' := by simp only [encodeProg, packTag] at hf; omega
          have hff : encodeProg f < fuel' := by simp only [encodeProg, packTag] at hf; omega
          simp only [encodeProg, decodeProgAux, hne, ↓reduceIte, hmod, hdiv, Nat.unpair_pair,
            ihc fuel' hcf, iht fuel' htf, ihf fuel' hff]
  | foldNat b i s ihb ihi ihs =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ fuel' =>
          have hne : packTag 16 (Nat.pair (encodeProg b) (Nat.pair (encodeProg i) (encodeProg s))) ≠ 0 := by
            unfold packTag; omega
          have ⟨hmod, hdiv⟩ := packTag_mod_div
            (m := Nat.pair (encodeProg b) (Nat.pair (encodeProg i) (encodeProg s)))
            (by omega : 16 < 18)
          have hb_le := Nat.left_le_pair (encodeProg b) (Nat.pair (encodeProg i) (encodeProg s))
          have his_le := Nat.right_le_pair (encodeProg b) (Nat.pair (encodeProg i) (encodeProg s))
          have hi_le := Nat.left_le_pair (encodeProg i) (encodeProg s)
          have hs_le := Nat.right_le_pair (encodeProg i) (encodeProg s)
          have hbf : encodeProg b < fuel' := by simp only [encodeProg, packTag] at hf; omega
          have hif : encodeProg i < fuel' := by simp only [encodeProg, packTag] at hf; omega
          have hsf : encodeProg s < fuel' := by simp only [encodeProg, packTag] at hf; omega
          simp only [encodeProg, decodeProgAux, hne, ↓reduceIte, hmod, hdiv, Nat.unpair_pair,
            ihb fuel' hbf, ihi fuel' hif, ihs fuel' hsf]
  | univSim c a b ihc iha ihb =>
      intro fuel hf; cases fuel with
      | zero => omega
      | succ fuel' =>
          have hne : packTag 17 (Nat.pair (encodeProg c) (Nat.pair (encodeProg a) (encodeProg b))) ≠ 0 := by
            unfold packTag; omega
          have ⟨hmod, hdiv⟩ := packTag_mod_div
            (m := Nat.pair (encodeProg c) (Nat.pair (encodeProg a) (encodeProg b)))
            (by omega : 17 < 18)
          have hc_le := Nat.left_le_pair (encodeProg c) (Nat.pair (encodeProg a) (encodeProg b))
          have hab_le := Nat.right_le_pair (encodeProg c) (Nat.pair (encodeProg a) (encodeProg b))
          have ha_le := Nat.left_le_pair (encodeProg a) (encodeProg b)
          have hb_le := Nat.right_le_pair (encodeProg a) (encodeProg b)
          have hcf : encodeProg c < fuel' := by simp only [encodeProg, packTag] at hf; omega
          have haf : encodeProg a < fuel' := by simp only [encodeProg, packTag] at hf; omega
          have hbf : encodeProg b < fuel' := by simp only [encodeProg, packTag] at hf; omega
          simp only [encodeProg, decodeProgAux, hne, ↓reduceIte, hmod, hdiv, Nat.unpair_pair,
            ihc fuel' hcf, iha fuel' haf, ihb fuel' hbf]

/-- `decodeProg` is a total left inverse to `encodeProg`. -/
@[simp] theorem decodeProg_encodeProg (p : Prog) : decodeProg (encodeProg p) = some p :=
  decodeProgAux_encodeProg p (encodeProg p + 1) (Nat.lt_succ_self _)

/-- Evaluates an arithmetic primitive `ArithOp` together with its explicit step cost. -/
def evalArith (op : ArithOp) (x : Word) : Word × Nat :=
  match op with
  | .add =>
      let p := unpairWord x
      (wordOfNat (natOfWord p.1 + natOfWord p.2), x.length + 1)
  | .sub =>
      let p := unpairWord x
      (wordOfNat (natOfWord p.1 - natOfWord p.2), x.length + 1)
  | .le =>
      let p := unpairWord x
      ([decide (natOfWord p.1 ≤ natOfWord p.2)], x.length + 1)
  | .pow2 =>
      let n := natOfWord x
      (wordOfNat (2 ^ n), n + x.length + 1)

/-- Output length of `evalArith op x` is bounded by `x.length + cost`. -/
theorem evalArith_length_le (op : ArithOp) (x : Word) :
    (evalArith op x).1.length ≤ x.length + (evalArith op x).2 := by
  cases op with
  | add =>
      dsimp only [evalArith]
      have h1 := natOfWord_lt_two_pow (unpairWord x).1
      have h2 := natOfWord_lt_two_pow (unpairWord x).2
      have hl1 := unpairWord_fst_length_le x
      have hl2 := unpairWord_snd_length_le x
      have hsum : natOfWord (unpairWord x).1 + natOfWord (unpairWord x).2 < 2 ^ (x.length + 1) := by
        have hp1 : 2 ^ (unpairWord x).1.length ≤ 2 ^ x.length :=
          Nat.pow_le_pow_right (by omega) hl1
        have hp2 : 2 ^ (unpairWord x).2.length ≤ 2 ^ x.length :=
          Nat.pow_le_pow_right (by omega) hl2
        have hpow : 2 ^ (x.length + 1) = 2 ^ x.length + 2 ^ x.length := by ring
        omega
      have hlen := wordOfNat_length_le_of_lt_two_pow hsum
      omega
  | sub =>
      dsimp only [evalArith]
      have h1 := natOfWord_lt_two_pow (unpairWord x).1
      have hl1 := unpairWord_fst_length_le x
      have hp1 : 2 ^ (unpairWord x).1.length ≤ 2 ^ x.length :=
        Nat.pow_le_pow_right (by omega) hl1
      have hlt : natOfWord (unpairWord x).1 - natOfWord (unpairWord x).2 < 2 ^ x.length := by
        omega
      have hlen := wordOfNat_length_le_of_lt_two_pow hlt
      omega
  | le =>
      dsimp only [evalArith]; simp; omega
  | pow2 =>
      dsimp only [evalArith]
      rw [wordOfNat_two_pow_length]
      omega

/-- Helper to spend an explicit cost `c` out of `fuel`, returning remaining fuel if sufficient. -/
def spendFuel (fuel cost : Nat) : Option Nat :=
  if cost ≤ fuel then some (fuel - cost) else none

/-- Helper lemma for `spendFuel` under additive fuel increases. -/
private theorem spendFuel_add {fuel cost r : Nat} (d : Nat)
    (h : spendFuel fuel cost = some r) :
    spendFuel (fuel + d) cost = some (r + d) := by
  unfold spendFuel at h ⊢
  split at h
  · rename_i hc
    have hr : r = fuel - cost := (Option.some.inj h).symm
    have hc' : cost ≤ fuel + d := by omega
    simp only [hc', ↓reduceIte, Option.some.injEq]
    omega
  · cases h

/-- Helper lemma extracting exact inequality and remainder from `spendFuel`. -/
private theorem spendFuel_spec {fuel cost r : Nat} (h : spendFuel fuel cost = some r) :
    cost ≤ fuel ∧ r = fuel - cost := by
  unfold spendFuel at h
  split at h
  · exact ⟨‹cost ≤ fuel›, (Option.some.inj h).symm⟩
  · cases h

mutual
  /-- Sequential step-counted evaluator for `Prog`, returning `(output, remaining_fuel)`. -/
  def evalSteps (p : Prog) (x : Word) (fuel : Nat) : Option (Word × Nat) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match p with
      | .const w => (spendFuel fuel' w.length).map (fun r => (w, r))
      | .id => some (x, fuel')
      | .cons b => some (b :: x, fuel')
      | .tail => some (x.tail, fuel')
      | .headBit =>
          let out := match x with | b :: _ => [b] | [] => []
          some (out, fuel')
      | .isNil => some ([x.isEmpty], fuel')
      | .len => (spendFuel fuel' x.length).map (fun r => (wordOfNat x.length, r))
      | .padToLen =>
          let pr := unpairWord x
          let n := natOfWord pr.1
          let w := natOfWord pr.2
          (spendFuel fuel' (n + x.length)).map (fun r => (fixedBits n w, r))
      | .pair p q =>
          match evalSteps p x fuel' with
          | none => none
          | some (u, r₁) =>
              if _ : r₁ ≤ fuel' then
                match evalSteps q x r₁ with
                | none => none
                | some (v, r₂) =>
                    let out := pairWord u v
                    (spendFuel r₂ out.length).map (fun r₃ => (out, r₃))
              else none
      | .fst => (spendFuel fuel' x.length).map (fun r => ((unpairWord x).1, r))
      | .snd => (spendFuel fuel' x.length).map (fun r => ((unpairWord x).2, r))
      | .eqPair =>
          let pr := unpairWord x
          (spendFuel fuel' x.length).map (fun r => ([decide (pr.1 = pr.2)], r))
      | .appendPair =>
          let pr := unpairWord x
          (spendFuel fuel' x.length).map (fun r => (pr.1 ++ pr.2, r))
      | .arith op =>
          let res := evalArith op x
          (spendFuel fuel' res.2).map (fun r => (res.1, r))
      | .comp p q =>
          match evalSteps q x fuel' with
          | none => none
          | some (y, r₁) =>
              if _ : r₁ ≤ fuel' then evalSteps p y r₁ else none
      | .cond pCond pTrue pFalse =>
          match evalSteps pCond x fuel' with
          | none => none
          | some (c, r₁) =>
              if _ : r₁ ≤ fuel' then
                if c.head? == some true then evalSteps pTrue x r₁ else evalSteps pFalse x r₁
              else none
      | .foldNat pBound pInit pStep =>
          match evalSteps pBound x fuel' with
          | none => none
          | some (bw, r₁) =>
              if _ : r₁ ≤ fuel' then
                match evalSteps pInit x r₁ with
                | none => none
                | some (acc0, r₂) =>
                    if _ : r₂ ≤ fuel' then
                      evalFoldAux pStep x 0 (natOfWord bw) acc0 r₂
                    else none
              else none
      | .univSim pCode pArg pBudget =>
          match evalSteps pCode x fuel' with
          | none => none
          | some (cw, r₁) =>
              if _ : r₁ ≤ fuel' then
                match evalSteps pArg x r₁ with
                | none => none
                | some (aw, r₂) =>
                    if _ : r₂ ≤ fuel' then
                      match evalSteps pBudget x r₂ with
                      | none => none
                      | some (bw, r₃) =>
                          let b := natOfWord bw
                          if _ : r₃ ≤ fuel' ∧ b ≤ r₃ then
                            let out :=
                              match decodeProg (natOfWord cw) with
                              | none => []
                              | some q =>
                                  match evalSteps q aw b with
                                  | none => []
                                  | some (res, _) => true :: res
                            some (out, r₃ - b)
                          else none
                    else none
              else none
  termination_by fuel
  decreasing_by all_goals omega

  /-- Bounded loop helper for `Prog.foldNat`, charging at least 1 step plus the step-body cost
  on every iteration. -/
  def evalFoldAux (pStep : Prog) (x : Word) (idx remaining : Nat) (acc : Word) (fuel : Nat) :
      Option (Word × Nat) :=
    match remaining with
    | 0 => some (acc, fuel)
    | rem' + 1 =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
          let arg := pairWord (wordOfNat idx) (pairWord acc x)
          match spendFuel fuel' arg.length with
          | none => none
          | some r₀ =>
              if _ : r₀ ≤ fuel' then
                match evalSteps pStep arg r₀ with
                | none => none
                | some (acc', r₁) =>
                    if _ : r₁ ≤ fuel' then
                      evalFoldAux pStep x (idx + 1) rem' acc' r₁
                    else none
              else none
  termination_by fuel
  decreasing_by all_goals omega
end

/-- Output-only wrapper around `evalSteps`. -/
def evalOut (p : Prog) (x : Word) (fuel : Nat) : Option Word :=
  (evalSteps p x fuel).map Prod.fst

/-- Remaining fuel never exceeds initial fuel for both `evalSteps` and `evalFoldAux`. -/
theorem evalSteps_evalFoldAux_rem_le (fuel : Nat) :
    (∀ (p : Prog) (x y : Word) (r : Nat),
      evalSteps p x fuel = some (y, r) → r ≤ fuel) ∧
    (∀ (pStep : Prog) (x acc y : Word) (idx rem r : Nat),
      evalFoldAux pStep x idx rem acc fuel = some (y, r) → r ≤ fuel) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    constructor
    · intro p x y r hev
      cases fuel with
      | zero => simp [evalSteps] at hev
      | succ fuel' =>
        cases p with
        | const w =>
            simp only [evalSteps, Option.map_eq_some_iff] at hev
            rcases hev with ⟨r0, hs, heq⟩
            have := spendFuel_spec hs
            rcases Prod.mk.inj heq with ⟨_, rfl⟩; omega
        | id | cons _ | tail | headBit | isNil =>
            rw [evalSteps.eq_def] at hev
            simp only [Option.some.injEq, Prod.mk.injEq] at hev; omega
        | len | padToLen | fst | snd | eqPair | appendPair | arith _ =>
            simp only [evalSteps, Option.map_eq_some_iff] at hev
            rcases hev with ⟨r0, hs, heq⟩
            have := spendFuel_spec hs
            rcases Prod.mk.inj heq with ⟨_, rfl⟩; omega
        | pair p q =>
            simp only [evalSteps] at hev
            cases hp : evalSteps p x fuel' with
            | none => simp [hp] at hev
            | some ur1 =>
                rcases ur1 with ⟨u, r₁⟩; simp only [hp] at hev
                split at hev
                · rename_i hr1
                  cases hq : evalSteps q x r₁ with
                  | none => simp [hq] at hev
                  | some vr2 =>
                      rcases vr2 with ⟨v, r₂⟩
                      simp only [hq, Option.map_eq_some_iff] at hev
                      rcases hev with ⟨r₃, hs, heq⟩
                      have h2 := (ih r₁ (by omega)).1 q x v r₂ hq
                      have hsp := spendFuel_spec hs
                      rcases Prod.mk.inj heq with ⟨_, rfl⟩; omega
                · cases hev
        | comp p q =>
            simp only [evalSteps] at hev
            cases hq : evalSteps q x fuel' with
            | none => simp [hq] at hev
            | some yr1 =>
                rcases yr1 with ⟨y₁, r₁⟩; simp only [hq] at hev
                split at hev
                · rename_i hr1
                  have h2 := (ih r₁ (by omega)).1 p y₁ y r hev; omega
                · cases hev
        | cond pC pT pF =>
            simp only [evalSteps] at hev
            cases hc : evalSteps pC x fuel' with
            | none => simp [hc] at hev
            | some cr1 =>
                rcases cr1 with ⟨c, r₁⟩; simp only [hc] at hev
                split at hev
                · rename_i hr1
                  split at hev
                  · have h2 := (ih r₁ (by omega)).1 pT x y r hev; omega
                  · have h2 := (ih r₁ (by omega)).1 pF x y r hev; omega
                · cases hev
        | foldNat pB pI pS =>
            simp only [evalSteps] at hev
            cases hb : evalSteps pB x fuel' with
            | none => simp [hb] at hev
            | some bwr1 =>
                rcases bwr1 with ⟨bw, r₁⟩; simp only [hb] at hev
                split at hev
                · rename_i hr1
                  cases hi : evalSteps pI x r₁ with
                  | none => simp [hi] at hev
                  | some ar2 =>
                      rcases ar2 with ⟨acc0, r₂⟩; simp only [hi] at hev
                      split at hev
                      · rename_i hr2
                        have h3 := (ih r₂ (by omega)).2 pS x acc0 y 0 (natOfWord bw) r hev; omega
                      · cases hev
                · cases hev
        | univSim pC pA pB =>
            simp only [evalSteps] at hev
            cases hc : evalSteps pC x fuel' with
            | none => simp [hc] at hev
            | some cwr1 =>
                rcases cwr1 with ⟨cw, r₁⟩; simp only [hc] at hev
                split at hev
                · rename_i hr1
                  cases ha : evalSteps pA x r₁ with
                  | none => simp [ha] at hev
                  | some awr2 =>
                      rcases awr2 with ⟨aw, r₂⟩; simp only [ha] at hev
                      split at hev
                      · rename_i hr2
                        cases hb : evalSteps pB x r₂ with
                        | none => simp [hb] at hev
                        | some bwr3 =>
                            rcases bwr3 with ⟨bw, r₃⟩; simp only [hb] at hev
                            split at hev
                            · rename_i hr3
                              rcases Option.some.inj hev with ⟨_, rfl⟩; omega
                            · cases hev
                      · cases hev
                · cases hev
    · intro pStep x acc y idx rem r hev
      cases rem with
      | zero =>
          simp only [evalFoldAux, Option.some.injEq, Prod.mk.injEq] at hev; omega
      | succ rem' =>
          cases fuel with
          | zero => simp [evalFoldAux] at hev
          | succ fuel' =>
              rw [evalFoldAux] at hev
              generalize harg : pairWord (wordOfNat idx) (pairWord acc x) = arg at hev
              cases hs : spendFuel fuel' arg.length with
              | none => simp [hs] at hev
              | some r₀ =>
                  simp only [hs] at hev
                  split at hev
                  · rename_i hr0
                    cases hp : evalSteps pStep arg r₀ with
                    | none => simp [hp] at hev
                    | some ar1 =>
                        rcases ar1 with ⟨acc', r₁⟩; simp only [hp] at hev
                        split at hev
                        · rename_i hr1
                          have h2 := (ih r₁ (by omega)).2 pStep x acc' y (idx + 1) rem' r hev
                          omega
                        · cases hev
                  · cases hev

/-- Remaining fuel from `evalSteps` never exceeds initial fuel. -/
theorem evalSteps_rem_le {p : Prog} {x y : Word} {fuel r : Nat}
    (h : evalSteps p x fuel = some (y, r)) : r ≤ fuel :=
  (evalSteps_evalFoldAux_rem_le fuel).1 p x y r h

/-- Simultaneous additive fuel monotonicity for `evalSteps` and `evalFoldAux`. -/
theorem evalSteps_evalFoldAux_add (fuel : Nat) :
    (∀ (p : Prog) (x y : Word) (r d : Nat),
      evalSteps p x fuel = some (y, r) →
      evalSteps p x (fuel + d) = some (y, r + d)) ∧
    (∀ (pStep : Prog) (x acc y : Word) (idx rem r d : Nat),
      evalFoldAux pStep x idx rem acc fuel = some (y, r) →
      evalFoldAux pStep x idx rem acc (fuel + d) = some (y, r + d)) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    constructor
    · intro p x y r d hev
      cases fuel with
      | zero => simp [evalSteps] at hev
      | succ fuel' =>
        rw [Nat.succ_add]
        cases p with
        | const w =>
            simp only [evalSteps, Option.map_eq_some_iff] at hev ⊢
            rcases hev with ⟨r0, hs, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨r0 + d, spendFuel_add d hs, rfl⟩
        | id | cons _ | tail | headBit | isNil =>
            rw [evalSteps.eq_def] at hev ⊢
            simp only [Option.some.injEq, Prod.mk.injEq] at hev ⊢
            rcases hev with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
        | len | padToLen | fst | snd | eqPair | appendPair | arith _ =>
            simp only [evalSteps, Option.map_eq_some_iff] at hev ⊢
            rcases hev with ⟨r0, hs, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact ⟨r0 + d, spendFuel_add d hs, rfl⟩
        | pair p q =>
            simp only [evalSteps] at hev ⊢
            cases hp : evalSteps p x fuel' with
            | none => simp [hp] at hev
            | some ur1 =>
                rcases ur1 with ⟨u, r₁⟩; simp only [hp] at hev
                split at hev
                · rename_i hr1
                  cases hq : evalSteps q x r₁ with
                  | none => simp [hq] at hev
                  | some vr2 =>
                      rcases vr2 with ⟨v, r₂⟩
                      simp only [hq, Option.map_eq_some_iff] at hev
                      rcases hev with ⟨r₃, hs, heq⟩
                      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                      rw [(ih fuel' (by omega)).1 p x u r₁ d hp]
                      have hr1' : r₁ + d ≤ fuel' + d := by omega
                      simp only [hr1', ↓reduceDIte]
                      rw [(ih r₁ (by omega)).1 q x v r₂ d hq]
                      simp only [spendFuel_add d hs, Option.map_some]
                · cases hev
        | comp p q =>
            simp only [evalSteps] at hev ⊢
            cases hq : evalSteps q x fuel' with
            | none => simp [hq] at hev
            | some yr1 =>
                rcases yr1 with ⟨y₁, r₁⟩; simp only [hq] at hev
                split at hev
                · rename_i hr1
                  rw [(ih fuel' (by omega)).1 q x y₁ r₁ d hq]
                  have hr1' : r₁ + d ≤ fuel' + d := by omega
                  simp only [hr1', ↓reduceDIte]
                  exact (ih r₁ (by omega)).1 p y₁ y r d hev
                · cases hev
        | cond pC pT pF =>
            simp only [evalSteps] at hev ⊢
            cases hc : evalSteps pC x fuel' with
            | none => simp [hc] at hev
            | some cr1 =>
                rcases cr1 with ⟨c, r₁⟩; simp only [hc] at hev
                split at hev
                · rename_i hr1
                  rw [(ih fuel' (by omega)).1 pC x c r₁ d hc]
                  have hr1' : r₁ + d ≤ fuel' + d := by omega
                  simp only [hr1', ↓reduceDIte]
                  by_cases hcond : (c.head? == some true) = true
                  · simp only [hcond, ↓reduceIte] at hev ⊢
                    exact (ih r₁ (by omega)).1 pT x y r d hev
                  · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hev ⊢
                    exact (ih r₁ (by omega)).1 pF x y r d hev
                · cases hev
        | foldNat pB pI pS =>
            simp only [evalSteps] at hev ⊢
            cases hb : evalSteps pB x fuel' with
            | none => simp [hb] at hev
            | some bwr1 =>
                rcases bwr1 with ⟨bw, r₁⟩; simp only [hb] at hev
                split at hev
                · rename_i hr1
                  cases hi : evalSteps pI x r₁ with
                  | none => simp [hi] at hev
                  | some ar2 =>
                      rcases ar2 with ⟨acc0, r₂⟩; simp only [hi] at hev
                      split at hev
                      · rename_i hr2
                        rw [(ih fuel' (by omega)).1 pB x bw r₁ d hb]
                        have hr1' : r₁ + d ≤ fuel' + d := by omega
                        simp only [hr1', ↓reduceDIte]
                        rw [(ih r₁ (by omega)).1 pI x acc0 r₂ d hi]
                        have hr2' : r₂ + d ≤ fuel' + d := by omega
                        simp only [hr2', ↓reduceDIte]
                        exact (ih r₂ (by omega)).2 pS x acc0 y 0 (natOfWord bw) r d hev
                      · cases hev
                · cases hev
        | univSim pC pA pB =>
            simp only [evalSteps] at hev ⊢
            cases hc : evalSteps pC x fuel' with
            | none => simp [hc] at hev
            | some cwr1 =>
                rcases cwr1 with ⟨cw, r₁⟩; simp only [hc] at hev
                split at hev
                · rename_i hr1
                  cases ha : evalSteps pA x r₁ with
                  | none => simp [ha] at hev
                  | some awr2 =>
                      rcases awr2 with ⟨aw, r₂⟩; simp only [ha] at hev
                      split at hev
                      · rename_i hr2
                        cases hb : evalSteps pB x r₂ with
                        | none => simp [hb] at hev
                        | some bwr3 =>
                            rcases bwr3 with ⟨bw, r₃⟩; simp only [hb] at hev
                            split at hev
                            · rename_i hr3
                              rcases Option.some.inj hev with ⟨rfl, rfl⟩
                              rw [(ih fuel' (by omega)).1 pC x cw r₁ d hc]
                              have hr1' : r₁ + d ≤ fuel' + d := by omega
                              simp only [hr1', ↓reduceDIte]
                              rw [(ih r₁ (by omega)).1 pA x aw r₂ d ha]
                              have hr2' : r₂ + d ≤ fuel' + d := by omega
                              simp only [hr2', ↓reduceDIte]
                              rw [(ih r₂ (by omega)).1 pB x bw r₃ d hb]
                              have hr3' : r₃ + d ≤ fuel' + d ∧ natOfWord bw ≤ r₃ + d := by omega
                              simp only [hr3', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
                                true_and]
                              omega
                            · cases hev
                      · cases hev
                · cases hev
    · intro pStep x acc y idx rem r d hev
      cases rem with
      | zero =>
          simp only [evalFoldAux, Option.some.injEq, Prod.mk.injEq] at hev ⊢
          rcases hev with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
      | succ rem' =>
          cases fuel with
          | zero => simp [evalFoldAux] at hev
          | succ fuel' =>
              rw [Nat.succ_add]
              rw [evalFoldAux] at hev ⊢
              generalize harg : pairWord (wordOfNat idx) (pairWord acc x) = arg at hev ⊢
              cases hs : spendFuel fuel' arg.length with
              | none => simp [hs] at hev
              | some r₀ =>
                  simp only [hs] at hev
                  split at hev
                  · rename_i hr0
                    cases hp : evalSteps pStep arg r₀ with
                    | none => simp [hp] at hev
                    | some ar1 =>
                        rcases ar1 with ⟨acc', r₁⟩; simp only [hp] at hev
                        split at hev
                        · rename_i hr1
                          rw [spendFuel_add d hs]
                          have hr0' : r₀ + d ≤ fuel' + d := by omega
                          simp only [hr0', ↓reduceDIte]
                          rw [(ih r₀ (by omega)).1 pStep arg acc' r₁ d hp]
                          have hr1' : r₁ + d ≤ fuel' + d := by omega
                          simp only [hr1', ↓reduceDIte]
                          exact (ih r₁ (by omega)).2 pStep x acc' y (idx + 1) rem' r d hev
                        · cases hev
                  · cases hev

/-- Additive fuel monotonicity for `evalSteps`. -/
theorem evalSteps_add {p : Prog} {x y : Word} {fuel r : Nat} (d : Nat)
    (h : evalSteps p x fuel = some (y, r)) :
    evalSteps p x (fuel + d) = some (y, r + d) :=
  (evalSteps_evalFoldAux_add fuel).1 p x y r d h

/-- Additive fuel monotonicity for `evalFoldAux`. -/
theorem evalFoldAux_add {pStep : Prog} {x acc y : Word} {idx rem fuel r : Nat} (d : Nat)
    (h : evalFoldAux pStep x idx rem acc fuel = some (y, r)) :
    evalFoldAux pStep x idx rem acc (fuel + d) = some (y, r + d) :=
  (evalSteps_evalFoldAux_add fuel).2 pStep x acc y idx rem r d h

/-- Fuel monotonicity for `evalOut`: any halting output is preserved at every larger fuel. -/
theorem evalOut_mono {p : Prog} {x y : Word} {f₁ f₂ : Nat} (hle : f₁ ≤ f₂)
    (h : evalOut p x f₁ = some y) : evalOut p x f₂ = some y := by
  unfold evalOut at h ⊢
  cases hev : evalSteps p x f₁ with
  | none => simp [hev] at h
  | some yr =>
      rcases yr with ⟨y', r⟩
      simp only [hev, Option.map_some, Option.some.injEq] at h
      subst h
      have hadd := evalSteps_add (f₂ - f₁) hev
      rw [Nat.add_sub_cancel' hle] at hadd
      simp [hadd]

/-- Simultaneous linear output-length-versus-time invariant for `evalSteps` and `evalFoldAux`. -/
theorem evalSteps_evalFoldAux_length_le (fuel : Nat) :
    (∀ (p : Prog) (x y : Word) (r : Nat),
      evalSteps p x fuel = some (y, r) → y.length ≤ x.length + (fuel - r)) ∧
    (∀ (pStep : Prog) (x acc y : Word) (idx rem r : Nat),
      evalFoldAux pStep x idx rem acc fuel = some (y, r) →
      y.length ≤ acc.length + (fuel - r)) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    constructor
    · intro p x y r hev
      cases fuel with
      | zero => simp [evalSteps] at hev
      | succ fuel' =>
        cases p with
        | const w =>
            simp only [evalSteps, Option.map_eq_some_iff] at hev
            rcases hev with ⟨r0, hs, heq⟩
            have := spendFuel_spec hs
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega
        | id =>
            simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩; omega
        | cons b =>
            simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩; simp
        | tail =>
            simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            have : x.tail.length ≤ x.length := by cases x <;> simp
            omega
        | headBit =>
            rw [evalSteps.eq_def] at hev
            simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩
            cases x <;> simp
        | isNil =>
            simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl⟩; simp
        | len =>
            simp only [evalSteps, Option.map_eq_some_iff] at hev
            rcases hev with ⟨r0, hs, heq⟩
            have := spendFuel_spec hs
            have := wordOfNat_length_le x.length
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega
        | padToLen =>
            simp only [evalSteps, Option.map_eq_some_iff] at hev
            rcases hev with ⟨r0, hs, heq⟩
            have := spendFuel_spec hs
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            rw [fixedBits_length]; omega
        | fst =>
            simp only [evalSteps, Option.map_eq_some_iff] at hev
            rcases hev with ⟨r0, hs, heq⟩
            have := spendFuel_spec hs
            have := unpairWord_fst_length_le x
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega
        | snd =>
            simp only [evalSteps, Option.map_eq_some_iff] at hev
            rcases hev with ⟨r0, hs, heq⟩
            have := spendFuel_spec hs
            have := unpairWord_snd_length_le x
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega
        | eqPair =>
            simp only [evalSteps, Option.map_eq_some_iff] at hev
            rcases hev with ⟨r0, hs, heq⟩
            have := spendFuel_spec hs
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp; omega
        | appendPair =>
            simp only [evalSteps, Option.map_eq_some_iff] at hev
            rcases hev with ⟨r0, hs, heq⟩
            have := spendFuel_spec hs
            have h1 := unpairWord_fst_length_le x
            have h2 := unpairWord_snd_length_le x
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            simp only [List.length_append]; omega
        | arith op =>
            simp only [evalSteps, Option.map_eq_some_iff] at hev
            rcases hev with ⟨r0, hs, heq⟩
            have := spendFuel_spec hs
            have := evalArith_length_le op x
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega
        | pair p q =>
            simp only [evalSteps] at hev
            cases hp : evalSteps p x fuel' with
            | none => simp [hp] at hev
            | some ur1 =>
                rcases ur1 with ⟨u, r₁⟩; simp only [hp] at hev
                split at hev
                · rename_i hr1
                  cases hq : evalSteps q x r₁ with
                  | none => simp [hq] at hev
                  | some vr2 =>
                      rcases vr2 with ⟨v, r₂⟩
                      simp only [hq, Option.map_eq_some_iff] at hev
                      rcases hev with ⟨r₃, hs, heq⟩
                      have h2 := evalSteps_rem_le hq
                      have hsp := spendFuel_spec hs
                      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; omega
                · cases hev
        | comp p q =>
            simp only [evalSteps] at hev
            cases hq : evalSteps q x fuel' with
            | none => simp [hq] at hev
            | some yr1 =>
                rcases yr1 with ⟨y₁, r₁⟩; simp only [hq] at hev
                split at hev
                · rename_i hr1
                  have h1 := (ih fuel' (by omega)).1 q x y₁ r₁ hq
                  have h2 := (ih r₁ (by omega)).1 p y₁ y r hev
                  have hr2 := evalSteps_rem_le hev
                  omega
                · cases hev
        | cond pC pT pF =>
            simp only [evalSteps] at hev
            cases hc : evalSteps pC x fuel' with
            | none => simp [hc] at hev
            | some cr1 =>
                rcases cr1 with ⟨c, r₁⟩; simp only [hc] at hev
                split at hev
                · rename_i hr1
                  split at hev
                  · have h2 := (ih r₁ (by omega)).1 pT x y r hev
                    have hr2 := evalSteps_rem_le hev; omega
                  · have h2 := (ih r₁ (by omega)).1 pF x y r hev
                    have hr2 := evalSteps_rem_le hev; omega
                · cases hev
        | foldNat pB pI pS =>
            simp only [evalSteps] at hev
            cases hb : evalSteps pB x fuel' with
            | none => simp [hb] at hev
            | some bwr1 =>
                rcases bwr1 with ⟨bw, r₁⟩; simp only [hb] at hev
                split at hev
                · rename_i hr1
                  cases hi : evalSteps pI x r₁ with
                  | none => simp [hi] at hev
                  | some ar2 =>
                      rcases ar2 with ⟨acc0, r₂⟩; simp only [hi] at hev
                      split at hev
                      · rename_i hr2
                        have h1 := (ih r₁ (by omega)).1 pI x acc0 r₂ hi
                        have h2 := (ih r₂ (by omega)).2 pS x acc0 y 0 (natOfWord bw) r hev
                        have hr2' := evalSteps_rem_le hi
                        have hr3 := (evalSteps_evalFoldAux_rem_le r₂).2 pS x acc0 y 0
                          (natOfWord bw) r hev
                        omega
                      · cases hev
                · cases hev
        | univSim pC pA pB =>
            simp only [evalSteps] at hev
            cases hc : evalSteps pC x fuel' with
            | none => simp [hc] at hev
            | some cwr1 =>
                rcases cwr1 with ⟨cw, r₁⟩; simp only [hc] at hev
                split at hev
                · rename_i hr1
                  cases ha : evalSteps pA x r₁ with
                  | none => simp [ha] at hev
                  | some awr2 =>
                      rcases awr2 with ⟨aw, r₂⟩; simp only [ha] at hev
                      split at hev
                      · rename_i hr2
                        cases hb : evalSteps pB x r₂ with
                        | none => simp [hb] at hev
                        | some bwr3 =>
                            rcases bwr3 with ⟨bw, r₃⟩; simp only [hb] at hev
                            split at hev
                            · rename_i hr3
                              rcases Option.some.inj hev with ⟨rfl, rfl⟩
                              have ha_len := (ih r₁ (by omega)).1 pA x aw r₂ ha
                              have hr2_le := evalSteps_rem_le ha
                              have hr3_le := evalSteps_rem_le hb
                              cases hdec : decodeProg (natOfWord cw) with
                              | none => simp
                              | some q =>
                                  cases hq : evalSteps q aw (natOfWord bw) with
                                  | none => simp [hq]
                                  | some resr =>
                                      rcases resr with ⟨res, r4⟩
                                      have hq_len := (ih (natOfWord bw) (by omega)).1 q aw res r4 hq
                                      simp only [hq, List.length_cons]
                                      omega
                            · cases hev
                      · cases hev
                · cases hev
    · intro pStep x acc y idx rem r hev
      cases rem with
      | zero =>
          simp only [evalFoldAux, Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl⟩; omega
      | succ rem' =>
          cases fuel with
          | zero => simp [evalFoldAux] at hev
          | succ fuel' =>
              rw [evalFoldAux] at hev
              generalize harg : pairWord (wordOfNat idx) (pairWord acc x) = arg at hev
              cases hs : spendFuel fuel' arg.length with
              | none => simp [hs] at hev
              | some r₀ =>
                  simp only [hs] at hev
                  have hsp := spendFuel_spec hs
                  split at hev
                  · rename_i hr0
                    cases hp : evalSteps pStep arg r₀ with
                    | none => simp [hp] at hev
                    | some ar1 =>
                        rcases ar1 with ⟨acc', r₁⟩; simp only [hp] at hev
                        split at hev
                        · rename_i hr1
                          have h1 := (ih r₀ (by omega)).1 pStep arg acc' r₁ hp
                          have h2 := (ih r₁ (by omega)).2 pStep x acc' y (idx + 1) rem' r hev
                          have hr1_le := evalSteps_rem_le hp
                          have hr2_le := (evalSteps_evalFoldAux_rem_le r₁).2 pStep x acc' y
                            (idx + 1) rem' r hev
                          omega
                        · cases hev
                  · cases hev

/-- Linear output-length-versus-time invariant for `evalSteps`. -/
theorem evalSteps_length_le {p : Prog} {x y : Word} {fuel r : Nat}
    (h : evalSteps p x fuel = some (y, r)) : y.length ≤ x.length + (fuel - r) :=
  (evalSteps_evalFoldAux_length_le fuel).1 p x y r h

/-- Corollary: any halting output of `evalOut p x fuel` has length at most `x.length + fuel`. -/
theorem evalOut_length_le {p : Prog} {x y : Word} {fuel : Nat}
    (h : evalOut p x fuel = some y) : y.length ≤ x.length + fuel := by
  unfold evalOut at h
  cases hev : evalSteps p x fuel with
  | none => simp [hev] at h
  | some yr =>
      rcases yr with ⟨y', r⟩
      simp only [hev, Option.map_some, Option.some.injEq] at h
      subst h
      have := evalSteps_length_le hev
      omega

/-! ## Section 3: Complexity Classes (`InFP`, `InP`, `InNP`, `InEXP`) and Closure Laws -/

/-- Standard polynomial clock `c * (n + 1) ^ k`. -/
def polyClock (c k n : Nat) : Nat := c * (n + 1) ^ k

/-- Standard exponential clock `2 ^ (c * (n + 1) ^ k)`. -/
def expClock (c k n : Nat) : Nat := 2 ^ (c * (n + 1) ^ k)

/-- Polynomial-time computable word functions over `Prog`. -/
def InFP (f : Word → Word) : Prop :=
  ∃ (p : Prog) (c k : Nat), ∀ x : Word, evalOut p x (polyClock c k x.length) = some (f x)

/-- Deterministic polynomial-time languages over `Prog`. -/
def InP (L : Lang) : Prop :=
  ∃ (p : Prog) (c k : Nat), ∀ x : Word, evalOut p x (polyClock c k x.length) = some [L x]

/-- Nondeterministic polynomial-time languages over `Prog` via polynomial-time verifiers. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Lang), InP V ∧ ∃ (c k : Nat), ∀ x : Word,
    L x = true ↔ ∃ w : Word, w.length ≤ polyClock c k x.length ∧ V (pairWord x w) = true

/-- Deterministic exponential-time languages (`DTIME(2^{poly(n)})`) over `Prog`. -/
def InEXP (L : Lang) : Prop :=
  ∃ (p : Prog) (c k : Nat), ∀ x : Word, evalOut p x (expClock c k x.length) = some [L x]

/-- Any two polynomial clocks are bounded by a single polynomial clock. -/
theorem polyClock_add_le (c₁ k₁ c₂ k₂ n : Nat) :
    polyClock c₁ k₁ n + polyClock c₂ k₂ n ≤ polyClock (c₁ + c₂) (max k₁ k₂) n := by
  unfold polyClock
  have h1 : (n + 1) ^ k₁ ≤ (n + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (n + 1) ^ k₂ ≤ (n + 1) ^ max k₁ k₂ :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  calc
    c₁ * (n + 1) ^ k₁ + c₂ * (n + 1) ^ k₂
        ≤ c₁ * (n + 1) ^ max k₁ k₂ + c₂ * (n + 1) ^ max k₁ k₂ :=
          Nat.add_le_add (Nat.mul_le_mul_left c₁ h1) (Nat.mul_le_mul_left c₂ h2)
    _ = (c₁ + c₂) * (n + 1) ^ max k₁ k₂ := by ring

/-- Every `f ∈ InFP` automatically has a polynomial output-length bound. -/
theorem inFP_output_length_poly {f : Word → Word} (hf : InFP f) :
    ∃ c k : Nat, ∀ x : Word, (f x).length ≤ polyClock c k x.length := by
  rcases hf with ⟨p, c, k, hp⟩
  refine ⟨c + 1, max k 1, fun x => ?_⟩
  have hlen := evalOut_length_le (hp x)
  have h1 : x.length ≤ polyClock 1 1 x.length := by simp [polyClock]
  have h2 := polyClock_add_le 1 1 c k x.length
  have hmax : max 1 k = max k 1 := max_comm 1 k
  have hsum : 1 + c = c + 1 := Nat.add_comm 1 c
  rw [hmax, hsum] at h2
  omega

/-- Composition of polynomial clocks is bounded by a single polynomial clock. -/
theorem polyClock_comp_le (c₁ k₁ c₂ k₂ n : Nat) :
    polyClock c₁ k₁ (polyClock c₂ k₂ n) ≤ polyClock (c₁ * (c₂ + 1) ^ k₁) (k₁ * k₂) n := by
  unfold polyClock
  have hbase : c₂ * (n + 1) ^ k₂ + 1 ≤ (c₂ + 1) * (n + 1) ^ k₂ := by
    have hpos : 1 ≤ (n + 1) ^ k₂ := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hpow : (c₂ * (n + 1) ^ k₂ + 1) ^ k₁ ≤ ((c₂ + 1) * (n + 1) ^ k₂) ^ k₁ :=
    Nat.pow_le_pow_left hbase k₁
  calc
    c₁ * (c₂ * (n + 1) ^ k₂ + 1) ^ k₁
        ≤ c₁ * ((c₂ + 1) * (n + 1) ^ k₂) ^ k₁ := Nat.mul_le_mul_left c₁ hpow
    _ = c₁ * ((c₂ + 1) ^ k₁ * ((n + 1) ^ k₂) ^ k₁) := by rw [Nat.mul_pow]
    _ = c₁ * (c₂ + 1) ^ k₁ * (n + 1) ^ (k₂ * k₁) := by rw [← Nat.pow_mul]; ring
    _ = c₁ * (c₂ + 1) ^ k₁ * (n + 1) ^ (k₁ * k₂) := by rw [Nat.mul_comm k₂ k₁]

/-- Every polynomial clock `polyClock c k n` is eventually dominated by `2 ^ n`. -/
theorem polyClock_le_two_pow_eventually (c k : Nat) :
    ∃ N : Nat, ∀ n ≥ N, polyClock c k n ≤ 2 ^ n := by
  have hmon : ∀ d : Nat, ∃ M : Nat, ∀ m ≥ M, m ^ d ≤ 2 ^ m := by
    intro d
    refine ⟨(d + 1) * ((d + 1) ^ d + 1), fun m hm => ?_⟩
    set t := m / (d + 1) with ht_def
    have ht_ge : (d + 1) ^ d + 1 ≤ t :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr (by rw [Nat.mul_comm]; exact hm)
    have hm_le : m ≤ (d + 1) * (t + 1) := by
      have := Nat.div_add_mod m (d + 1)
      have hmod : m % (d + 1) < d + 1 := Nat.mod_lt m (Nat.succ_pos d)
      nlinarith
    have hpow_t : t + 1 ≤ 2 ^ t := by
      clear ht_ge hm_le hm ht_def
      induction t with
      | zero => simp
      | succ s ih =>
          have : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by ring
          have hpos : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by omega)
          omega
    have hd_pow : (d + 1) ^ d ≤ t + 1 := by omega
    calc
      m ^ d ≤ ((d + 1) * (t + 1)) ^ d := Nat.pow_le_pow_left hm_le d
      _ = (d + 1) ^ d * (t + 1) ^ d := Nat.mul_pow _ _ _
      _ ≤ (t + 1) * (t + 1) ^ d := Nat.mul_le_mul_right _ hd_pow
      _ = (t + 1) ^ (d + 1) := by rw [pow_succ']
      _ ≤ (2 ^ t) ^ (d + 1) := Nat.pow_le_pow_left hpow_t (d + 1)
      _ = 2 ^ (t * (d + 1)) := by rw [← Nat.pow_mul]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by
            rw [Nat.mul_comm]; exact Nat.mul_div_le m (d + 1))
  obtain ⟨M, hM⟩ := hmon (k + 1)
  refine ⟨max M (2 * c + 1), fun n hn => ?_⟩
  unfold polyClock
  have h1 := hM (n + 1) (by omega)
  have h2 : 2 * (c * (n + 1) ^ k) ≤ (n + 1) ^ (k + 1) := by
    have hle : 2 * c ≤ n + 1 := by omega
    calc
      2 * (c * (n + 1) ^ k) = (2 * c) * (n + 1) ^ k := by ring
      _ ≤ (n + 1) * (n + 1) ^ k := Nat.mul_le_mul_right _ hle
      _ = (n + 1) ^ (k + 1) := by rw [pow_succ']
  have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  omega

/-- Every polynomial clock is globally dominated by an exponential clock `expClock (c + k + 1) 1 n`. -/
theorem polyClock_le_expClock (c k n : Nat) :
    polyClock c k n ≤ expClock (c + k + 1) 1 n := by
  unfold polyClock expClock
  have h1 : ∀ m : Nat, m ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        have : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
        omega
  have hc : c ≤ 2 ^ c := h1 c
  have hnk : (n + 1) ^ k ≤ 2 ^ (k * (n + 1)) := by
    calc
      (n + 1) ^ k ≤ (2 ^ (n + 1)) ^ k := Nat.pow_le_pow_left (h1 (n + 1)) k
      _ = 2 ^ ((n + 1) * k) := by rw [← Nat.pow_mul]
      _ = 2 ^ (k * (n + 1)) := by rw [Nat.mul_comm]
  calc
    c * (n + 1) ^ k ≤ 2 ^ c * 2 ^ (k * (n + 1)) := Nat.mul_le_mul hc hnk
    _ = 2 ^ (c + k * (n + 1)) := by rw [← Nat.pow_add]
    _ ≤ 2 ^ ((c + k + 1) * (n + 1) ^ 1) := by
        apply Nat.pow_le_pow_right (by omega)
        simp only [pow_one]
        nlinarith

/-- Helper: extracting remaining fuel from `evalOut p x fuel = some y`. -/
theorem evalSteps_of_evalOut {p : Prog} {x y : Word} {fuel : Nat}
    (h : evalOut p x fuel = some y) :
    ∃ r : Nat, r ≤ fuel ∧ evalSteps p x fuel = some (y, r) := by
  unfold evalOut at h
  cases hev : evalSteps p x fuel with
  | none => simp [hev] at h
  | some yr =>
      rcases yr with ⟨y', r⟩
      simp only [hev, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨r, evalSteps_rem_le hev, rfl⟩

/-- Helper for sequential composition `Prog.comp`: bounds total fuel by `fq + fp + 1`. -/
theorem evalOut_comp {p q : Prog} {x y z : Word} {fq fp : Nat}
    (hq : evalOut q x fq = some y) (hp : evalOut p y fp = some z) :
    evalOut (.comp p q) x (fq + fp + 1) = some z := by
  obtain ⟨rq, hrq, hq'⟩ := evalSteps_of_evalOut hq
  obtain ⟨rp, _, hp'⟩ := evalSteps_of_evalOut hp
  have hq_add := evalSteps_add fp hq'
  have hp_add := evalSteps_add rq hp'
  rw [Nat.add_comm fp rq] at hp_add
  have hle : rq + fp ≤ fq + fp := by omega
  unfold evalOut
  simp only [evalSteps, hq_add, hle, ↓reduceDIte, hp_add, Option.map_some]

/-- Helper for `Prog.cond` true branch. -/
theorem evalOut_cond_true {pC pT pF : Prog} {x c z : Word} {fc ft : Nat}
    (hc : evalOut pC x fc = some c) (hhead : c.head? = some true)
    (ht : evalOut pT x ft = some z) :
    evalOut (.cond pC pT pF) x (fc + ft + 1) = some z := by
  obtain ⟨rc, hrc, hc'⟩ := evalSteps_of_evalOut hc
  obtain ⟨rt, _, ht'⟩ := evalSteps_of_evalOut ht
  have hc_add := evalSteps_add ft hc'
  have ht_add := evalSteps_add rc ht'
  rw [Nat.add_comm ft rc] at ht_add
  have hle : rc + ft ≤ fc + ft := by omega
  unfold evalOut
  simp only [evalSteps, hc_add, hle, ↓reduceDIte, hhead, beq_self_eq_true, ↓reduceIte, ht_add,
    Option.map_some]

/-- Helper for `Prog.cond` false branch. -/
theorem evalOut_cond_false {pC pT pF : Prog} {x c z : Word} {fc ff : Nat}
    (hc : evalOut pC x fc = some c) (hhead : c.head? ≠ some true)
    (hf : evalOut pF x ff = some z) :
    evalOut (.cond pC pT pF) x (fc + ff + 1) = some z := by
  obtain ⟨rc, hrc, hc'⟩ := evalSteps_of_evalOut hc
  obtain ⟨rf, _, hf'⟩ := evalSteps_of_evalOut hf
  have hc_add := evalSteps_add ff hc'
  have hf_add := evalSteps_add rc hf'
  rw [Nat.add_comm ff rc] at hf_add
  have hle : rc + ff ≤ fc + ff := by omega
  have hbeq : (c.head? == some true) = false := by
    cases h : c.head? with
    | none => rfl
    | some b =>
        cases b with
        | false => rfl
        | true => exact absurd h hhead
  unfold evalOut
  simp only [evalSteps, hc_add, hle, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte, hf_add,
    Option.map_some]

/-- Helper for `Prog.pair`: evaluates `pairWord u v` within `fp + fq + |pairWord u v| + 1` steps. -/
theorem evalOut_pair {p q : Prog} {x u v : Word} {fp fq : Nat}
    (hp : evalOut p x fp = some u) (hq : evalOut q x fq = some v) :
    evalOut (.pair p q) x (fp + fq + (pairWord u v).length + 1) = some (pairWord u v) := by
  obtain ⟨rp, hrp, hp'⟩ := evalSteps_of_evalOut hp
  obtain ⟨rq, _, hq'⟩ := evalSteps_of_evalOut hq
  have hp_add := evalSteps_add (fq + (pairWord u v).length) hp'
  have hq_add := evalSteps_add (rp + (pairWord u v).length) hq'
  have hre : rp + (fq + (pairWord u v).length) = fq + (rp + (pairWord u v).length) := by omega
  have hle : rp + (fq + (pairWord u v).length) ≤ fp + (fq + (pairWord u v).length) := by omega
  have hsp : spendFuel (rq + (rp + (pairWord u v).length)) (pairWord u v).length =
      some (rq + rp) := by
    unfold spendFuel
    have hge : (pairWord u v).length ≤ rq + (rp + (pairWord u v).length) := by omega
    simp only [hge, ↓reduceIte, Option.some.injEq]
    omega
  unfold evalOut
  rw [show fp + fq + (pairWord u v).length + 1 = (fp + (fq + (pairWord u v).length)) + 1 by omega]
  simp only [evalSteps, hp_add, hle, ↓reduceDIte]
  rw [hre, hq_add]
  simp only [hsp, Option.map_some]

/-- Constant word functions lie in `InFP`. -/
theorem inFP_const (w : Word) : InFP (fun _ => w) := by
  refine ⟨.const w, w.length + 1, 0, fun x => ?_⟩
  unfold evalOut polyClock
  simp [evalSteps, spendFuel]

/-- The identity word function lies in `InFP`. -/
theorem inFP_id : InFP id := by
  refine ⟨.id, 1, 0, fun x => ?_⟩
  unfold evalOut polyClock
  simp [evalSteps]

/-- `InFP` is closed under composition. -/
theorem inFP_comp {f g : Word → Word} (hf : InFP f) (hg : InFP g) :
    InFP (fun x => f (g x)) := by
  obtain ⟨cg, kg, hglen⟩ := inFP_output_length_poly hg
  rcases hf with ⟨pf, cf, kf, hpf⟩
  rcases hg with ⟨pg, cg', kg', hpg⟩
  let ccomp := cf * (cg + 1) ^ kf
  let kcomp := kf * kg
  refine ⟨.comp pf pg, cg' + ccomp + 1, max kg' kcomp, fun x => ?_⟩
  have hq := hpg x
  have hp := hpf (g x)
  have hle_gx : polyClock cf kf (g x).length ≤ polyClock ccomp kcomp x.length := by
    calc
      polyClock cf kf (g x).length
          ≤ polyClock cf kf (polyClock cg kg x.length) := by
            unfold polyClock
            exact Nat.mul_le_mul_left cf
              (Nat.pow_le_pow_left (Nat.add_le_add_right (hglen x) 1) kf)
      _ ≤ polyClock ccomp kcomp x.length := polyClock_comp_le cf kf cg kg x.length
  have hp' := evalOut_mono hle_gx hp
  have hcomb := evalOut_comp hq hp'
  have htot :
      polyClock cg' kg' x.length + polyClock ccomp kcomp x.length + 1 ≤
        polyClock (cg' + ccomp + 1) (max kg' kcomp) x.length := by
    have h1 := polyClock_add_le cg' kg' ccomp kcomp x.length
    have hpos : 1 ≤ (x.length + 1) ^ max kg' kcomp := Nat.one_le_pow _ _ (by omega)
    unfold polyClock at h1 ⊢
    nlinarith
  exact evalOut_mono htot hcomb

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) := by
  rcases hL with ⟨p, c, k, hp⟩
  refine ⟨.cond p (.const [false]) (.const [true]), c + 3, k, fun x => ?_⟩
  have hpos : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have htot : polyClock c k x.length + 2 + 1 ≤ polyClock (c + 3) k x.length := by
    unfold polyClock; nlinarith
  cases hLx : L x with
  | true =>
      have hp' := hp x; rw [hLx] at hp'
      have hc : evalOut (.const [false]) x 2 = some [false] := by
        unfold evalOut; simp [evalSteps, spendFuel]
      have hcond := evalOut_cond_true (pF := .const [true]) hp' rfl hc
      simpa [complLang, hLx] using evalOut_mono htot hcond
  | false =>
      have hp' := hp x; rw [hLx] at hp'
      have hc : evalOut (.const [true]) x 2 = some [true] := by
        unfold evalOut; simp [evalSteps, spendFuel]
      have hcond := evalOut_cond_false (pT := .const [false]) hp' (by simp) hc
      simpa [complLang, hLx] using evalOut_mono htot hcond

/-- `InP` is closed under intersection. -/
theorem inP_inter {A B : Lang} (hA : InP A) (hB : InP B) : InP (interLang A B) := by
  rcases hA with ⟨pA, cA, kA, hpA⟩
  rcases hB with ⟨pB, cB, kB, hpB⟩
  refine ⟨.cond pA pB (.const [false]), cA + cB + 3, max kA kB, fun x => ?_⟩
  have hpos : 1 ≤ (x.length + 1) ^ max kA kB := Nat.one_le_pow _ _ (by omega)
  have hsum := polyClock_add_le cA kA cB kB x.length
  have hA_le : polyClock cA kA x.length ≤ polyClock cA (max kA kB) x.length := by
    unfold polyClock
    exact Nat.mul_le_mul_left cA (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  cases hAx : A x with
  | true =>
      have hpA' := hpA x; rw [hAx] at hpA'
      have hcond := evalOut_cond_true (pF := .const [false]) hpA' rfl (hpB x)
      have htot : polyClock cA kA x.length + polyClock cB kB x.length + 1 ≤
          polyClock (cA + cB + 3) (max kA kB) x.length := by
        unfold polyClock at hsum ⊢; nlinarith
      simpa [interLang, hAx] using evalOut_mono htot hcond
  | false =>
      have hpA' := hpA x; rw [hAx] at hpA'
      have hc : evalOut (.const [false]) x 2 = some [false] := by
        unfold evalOut; simp [evalSteps, spendFuel]
      have hcond := evalOut_cond_false (pT := pB) hpA' (by simp) hc
      have htot : polyClock cA kA x.length + 2 + 1 ≤
          polyClock (cA + cB + 3) (max kA kB) x.length := by
        unfold polyClock at hA_le ⊢; nlinarith
      simpa [interLang, hAx] using evalOut_mono htot hcond

/-- `InP` is closed under union. -/
theorem inP_union {A B : Lang} (hA : InP A) (hB : InP B) : InP (unionLang A B) := by
  have heq : unionLang A B = complLang (interLang (complLang A) (complLang B)) := by
    funext x
    simp [unionLang, complLang, interLang]
  rw [heq]
  exact inP_compl (inP_inter (inP_compl hA) (inP_compl hB))

/-- `InP` is closed under pullback along polynomial-time functions `g ∈ InFP`. -/
theorem inP_pullback {g : Word → Word} {C : Lang} (hg : InFP g) (hC : InP C) :
    InP (fun x => C (g x)) := by
  have hCfp : InFP (fun y => [C y]) := hC
  exact inFP_comp hCfp hg

/-- Every polynomial-time language lies in `InNP` (via the empty witness). -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  have hfst : InFP (fun z => (unpairWord z).1) := by
    refine ⟨.fst, 1, 1, fun z => ?_⟩
    unfold evalOut polyClock
    simp [evalSteps, spendFuel]
  refine ⟨fun z => L (unpairWord z).1, inP_pullback hfst hL, 0, 0, fun x => ?_⟩
  constructor
  · intro hLx
    exact ⟨[], by simp [polyClock], by simpa using hLx⟩
  · rintro ⟨w, _, hw⟩
    simpa using hw

/-- Every polynomial-time language lies in `InEXP`. -/
theorem inP_subset_inEXP {L : Lang} (hL : InP L) : InEXP L := by
  rcases hL with ⟨p, c, k, hp⟩
  refine ⟨p, c + k + 1, 1, fun x => ?_⟩
  exact evalOut_mono (polyClock_le_expClock c k x.length) (hp x)

/-- The tally singleton language `{0^n : n ∈ ℕ}` accepting all-`false` binary words. -/
def zeroTallyLang : Lang := fun x => x.all (fun b => !b)

/-- A word lies in `zeroTallyLang` iff it equals `List.replicate x.length false`. -/
theorem zeroTallyLang_iff (x : Word) :
    zeroTallyLang x = true ↔ x = List.replicate x.length false := by
  induction x with
  | nil => simp [zeroTallyLang]
  | cons b bs ih =>
      cases b with
      | true => simp [zeroTallyLang, List.replicate_succ]
      | false =>
          simp only [zeroTallyLang, List.all_cons, Bool.not_false, Bool.true_and,
            List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
          exact ih

/-- At every length `n`, `zeroTallyLang` has exact slice cardinality `1`. -/
@[simp] theorem sliceCard_zeroTallyLang (n : Nat) : sliceCard zeroTallyLang n = 1 := by
  unfold sliceCard
  have hset : sliceFinset zeroTallyLang n = {List.replicate n false} := by
    ext x
    rw [mem_sliceFinset, Finset.mem_singleton, zeroTallyLang_iff]
    constructor
    · rintro ⟨rfl, hx⟩; exact hx
    · rintro rfl; exact ⟨by simp, by simp⟩
  rw [hset, Finset.card_singleton]

/-- `zeroTallyLang` is decidable in `InP` (using `padToLen` to construct `0^n` and `eqPair`). -/
theorem zeroTallyLang_inP : InP zeroTallyLang := by
  let pZero : Prog := .comp .padToLen (.pair .len (.const []))
  let pDec : Prog := .comp .eqPair (.pair .id pZero)
  refine ⟨pDec, 20, 2, fun x => ?_⟩
  have hlen : evalOut .len x (x.length + 1) = some (wordOfNat x.length) := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hconst : evalOut (.const []) x 1 = some [] := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hpair1 := evalOut_pair hlen hconst
  have hpad : evalOut .padToLen (pairWord (wordOfNat x.length) [])
      (x.length + (pairWord (wordOfNat x.length) []).length + 1) =
      some (fixedBits x.length 0) := by
    unfold evalOut; simp [evalSteps, spendFuel, natOfWord]
  have hfix : fixedBits x.length 0 = List.replicate x.length false := by
    generalize x.length = n
    induction n with
    | zero => rfl
    | succ n ih => simp [fixedBits, List.replicate_succ, ih]
  rw [hfix] at hpad
  have hpZero := evalOut_comp hpair1 hpad
  have hid : evalOut .id x 1 = some x := by
    unfold evalOut; simp [evalSteps]
  have hpair2 := evalOut_pair hid hpZero
  have heq : evalOut .eqPair (pairWord x (List.replicate x.length false))
      ((pairWord x (List.replicate x.length false)).length + 1) =
      some [decide (x = List.replicate x.length false)] := by
    unfold evalOut; simp [evalSteps, spendFuel]
  have hdec := evalOut_comp hpair2 heq
  have hbool : decide (x = List.replicate x.length false) = zeroTallyLang x := by
    cases h : zeroTallyLang x with
    | true => exact decide_eq_true ((zeroTallyLang_iff x).mp h)
    | false =>
        exact decide_eq_false (fun hx => by
          have := (zeroTallyLang_iff x).mpr hx
          rw [this] at h; cases h)
  rw [hbool] at hdec
  have hwl : (wordOfNat x.length).length ≤ x.length := wordOfNat_length_le x.length
  have hbound :
      1 + ((x.length + 1 + 1 + (pairWord (wordOfNat x.length) []).length + 1) +
        (x.length + (pairWord (wordOfNat x.length) []).length + 1) + 1) +
        (pairWord x (List.replicate x.length false)).length + 1 +
        ((pairWord x (List.replicate x.length false)).length + 1) + 1 ≤
        polyClock 20 2 x.length := by
    simp only [pairWord_length, List.length_nil, List.length_replicate, polyClock]
    nlinarith
  exact evalOut_mono hbound hdec

/-- The half-slice prefix language `{0} · {0, 1}^*` accepting words whose first bit is `false`. -/
def zeroPrefixLang : Lang := fun x =>
  match x with
  | false :: _ => true
  | _ => false

/-- `zeroPrefixLang` is decidable in `InP` (in constant time). -/
theorem zeroPrefixLang_inP : InP zeroPrefixLang := by
  let pDec : Prog := .cond .isNil (.const [false])
    (.cond .headBit (.const [false]) (.const [true]))
  refine ⟨pDec, 10, 0, fun x => ?_⟩
  unfold evalOut polyClock
  cases x with
  | nil =>
      simp [pDec, zeroPrefixLang, evalSteps, spendFuel]
  | cons b bs =>
      cases b <;> simp [pDec, zeroPrefixLang, evalSteps, spendFuel]

/-- For every `n ≥ 1`, `zeroPrefixLang` has exact slice cardinality `2 ^ (n - 1)`. -/
@[simp] theorem sliceCard_zeroPrefixLang {n : Nat} (hn : 1 ≤ n) :
    sliceCard zeroPrefixLang n = 2 ^ (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
      unfold sliceCard
      have hset : sliceFinset zeroPrefixLang (m + 1) = (wordsOfLen m).image (List.cons false) := by
        ext y
        rw [mem_sliceFinset, Finset.mem_image]
        constructor
        · rintro ⟨hlen, hz⟩
          cases y with
          | nil => simp at hlen
          | cons b bs =>
              cases b with
              | true => simp [zeroPrefixLang] at hz
              | false =>
                  exact ⟨bs, mem_wordsOfLen.mpr (by simpa using hlen), rfl⟩
        · rintro ⟨bs, hbs, rfl⟩
          exact ⟨by simp [mem_wordsOfLen.mp hbs], rfl⟩
      rw [hset, Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),
        card_wordsOfLen]
      rfl

/-! ## Section 4: Almost-Everywhere Partial `P`-Bi-Immunity and Consistent `P`-Heuristics -/

/-- Almost-everywhere `f(n)`-partial `P`-bi-immunity (Hitchcock–Pavan–Vinodchandran 2008):
for every polynomial-time language `A ∈ InP`, for all sufficiently large lengths `n`, whenever
`A^{=n} ⊆ L^{=n}` or `A^{=n} ⊆ (complLang L)^{=n}`, the slice cardinality satisfies
`sliceCard A n < f n`. -/
def IsAEPartialPBiImmune (f : Nat → Nat) (L : Lang) : Prop :=
  ∀ A : Lang, InP A → ∃ N : Nat, ∀ n ≥ N,
    (SliceSubset A L n → sliceCard A n < f n) ∧
    (SliceSubset A (complLang L) n → sliceCard A n < f n)

/-- Classical `P`-bi-immunity: neither `L` nor `complLang L` contains an infinite `InP` subset. -/
def IsClassicalPBiImmune (L : Lang) : Prop :=
  ∀ A : Lang, InP A →
    ((∀ x, A x = true → L x = true) ∨ (∀ x, A x = true → L x = false)) →
    ∃ N : Nat, ∀ n ≥ N, sliceCard A n = 0

/-- Almost-everywhere partial `P`-bi-immunity is symmetric under language complementation. -/
theorem isAEPartialPBiImmune_compl_iff (f : Nat → Nat) (L : Lang) :
    IsAEPartialPBiImmune f (complLang L) ↔ IsAEPartialPBiImmune f L := by
  constructor
  · intro h A hA
    obtain ⟨N, hN⟩ := h A hA
    refine ⟨N, fun n hn => ?_⟩
    have ⟨h1, h2⟩ := hN n hn
    rw [complLang_complLang] at h2
    exact ⟨h2, h1⟩
  · intro h A hA
    obtain ⟨N, hN⟩ := h A hA
    refine ⟨N, fun n hn => ?_⟩
    have ⟨h1, h2⟩ := hN n hn
    rw [complLang_complLang]
    exact ⟨h2, h1⟩

/-- Almost-everywhere partial `P`-bi-immunity is monotone in the density threshold `f`. -/
theorem isAEPartialPBiImmune_mono {f g : Nat → Nat} {L : Lang}
    (hfg : ∃ N₀ : Nat, ∀ n ≥ N₀, f n ≤ g n) (hL : IsAEPartialPBiImmune f L) :
    IsAEPartialPBiImmune g L := by
  obtain ⟨N₀, hN₀⟩ := hfg
  intro A hA
  obtain ⟨N₁, hN₁⟩ := hL A hA
  refine ⟨max N₀ N₁, fun n hn => ?_⟩
  have ⟨h1, h2⟩ := hN₁ n (le_trans (le_max_right _ _) hn)
  have hle := hN₀ n (le_trans (le_max_left _ _) hn)
  exact ⟨fun hs => lt_of_lt_of_le (h1 hs) hle, fun hs => lt_of_lt_of_le (h2 hs) hle⟩

/-- Three-valued output of a partial decision heuristic: `bot` (abstain), `zero`, or `one`. -/
inductive TriVal : Type where
  -- Heuristic abstains (`⊥`) on this input.
  | bot
  -- Heuristic outputs `false` (`0`).
  | zero
  -- Heuristic outputs `true` (`1`).
  | one
  deriving DecidableEq, Repr

/-- Positive decision region `{x : h x = .one}` of a three-valued heuristic `h`. -/
def heuristicPos (h : Word → TriVal) : Lang := fun x => decide (h x = .one)

/-- Negative decision region `{x : h x = .zero}` of a three-valued heuristic `h`. -/
def heuristicNeg (h : Word → TriVal) : Lang := fun x => decide (h x = .zero)

/-- Combined decided region `{x : h x ≠ .bot}` of a three-valued heuristic `h`. -/
def heuristicDecided (h : Word → TriVal) : Lang :=
  unionLang (heuristicPos h) (heuristicNeg h)

/-- A three-valued heuristic is polynomial-time computable (`IsPHeuristic`) iff both its positive
and negative decision regions lie in `InP`. -/
def IsPHeuristic (h : Word → TriVal) : Prop :=
  InP (heuristicPos h) ∧ InP (heuristicNeg h)

/-- A three-valued heuristic `h` is globally `L`-consistent if it never errs when it does not
abstain: `h x = .one → L x = true` and `h x = .zero → L x = false`. -/
def IsGloballyConsistentHeuristic (h : Word → TriVal) (L : Lang) : Prop :=
  ∀ x : Word, (h x = .one → L x = true) ∧ (h x = .zero → L x = false)

/-- A three-valued heuristic `h` is slice-consistent with `L` at length `n` if every non-abstaining
decision on `{0, 1}^n` agrees with `L`. -/
def IsSliceConsistentHeuristic (h : Word → TriVal) (L : Lang) (n : Nat) : Prop :=
  SliceSubset (heuristicPos h) L n ∧ SliceSubset (heuristicNeg h) (complLang L) n

/-- Global consistency implies slice consistency at every length `n`. -/
theorem isSliceConsistent_of_global {h : Word → TriVal} {L : Lang}
    (hglob : IsGloballyConsistentHeuristic h L) (n : Nat) :
    IsSliceConsistentHeuristic h L n := by
  constructor
  · intro x _ hx
    exact (hglob x).1 (of_decide_eq_true hx)
  · intro x _ hx
    simp [complLang, (hglob x).2 (of_decide_eq_true hx)]

/-- Exact equivalence between almost-everywhere `f`-partial `P`-bi-immunity and sub-`f(n)` decision
bounds on every slice-consistent polynomial-time three-valued heuristic (with the `2 * f n`
combined-decided bound). -/
theorem hpv08_partial_bi_immune_iff_heuristic_bound (f : Nat → Nat) (L : Lang) :
    IsAEPartialPBiImmune f L ↔
      ∀ h : Word → TriVal, IsPHeuristic h →
        ∃ N : Nat, ∀ n ≥ N, IsSliceConsistentHeuristic h L n →
          sliceCard (heuristicPos h) n < f n ∧
          sliceCard (heuristicNeg h) n < f n ∧
          sliceCard (heuristicDecided h) n < 2 * f n := by
  constructor
  · intro hbi h ⟨hposP, hnegP⟩
    obtain ⟨N₁, hN₁⟩ := hbi (heuristicPos h) hposP
    obtain ⟨N₂, hN₂⟩ := hbi (heuristicNeg h) hnegP
    refine ⟨max N₁ N₂, fun n hn ⟨hsubPos, hsubNeg⟩ => ?_⟩
    have hp := (hN₁ n (le_trans (le_max_left _ _) hn)).1 hsubPos
    have hq := (hN₂ n (le_trans (le_max_right _ _) hn)).2 hsubNeg
    have hdec := sliceCard_union_le (heuristicPos h) (heuristicNeg h) n
    refine ⟨hp, hq, ?_⟩
    unfold heuristicDecided
    omega
  · intro hheur A hA
    let h₁ : Word → TriVal := fun x => if A x = true then .one else .bot
    let h₀ : Word → TriVal := fun x => if A x = true then .zero else .bot
    have hEmptyP : InP (fun _ => false) := by
      refine ⟨.const [false], 2, 0, fun x => ?_⟩
      unfold evalOut polyClock; simp [evalSteps, spendFuel]
    have h₁_pos : heuristicPos h₁ = A := by
      funext x; unfold heuristicPos h₁; cases A x <;> rfl
    have h₁_neg : heuristicNeg h₁ = fun _ => false := by
      funext x; unfold heuristicNeg h₁; cases A x <;> rfl
    have h₀_pos : heuristicPos h₀ = fun _ => false := by
      funext x; unfold heuristicPos h₀; cases A x <;> rfl
    have h₀_neg : heuristicNeg h₀ = A := by
      funext x; unfold heuristicNeg h₀; cases A x <;> rfl
    have hh₁P : IsPHeuristic h₁ := ⟨h₁_pos ▸ hA, h₁_neg ▸ hEmptyP⟩
    have hh₀P : IsPHeuristic h₀ := ⟨h₀_pos ▸ hEmptyP, h₀_neg ▸ hA⟩
    obtain ⟨N₁, hN₁⟩ := hheur h₁ hh₁P
    obtain ⟨N₂, hN₂⟩ := hheur h₀ hh₀P
    refine ⟨max N₁ N₂, fun n hn => ⟨?_, ?_⟩⟩
    · intro hsubL
      have hsc : IsSliceConsistentHeuristic h₁ L n := by
        refine ⟨h₁_pos.symm ▸ hsubL, ?_⟩
        intro x _ hx; rw [h₁_neg] at hx; cases hx
      have := (hN₁ n (le_trans (le_max_left _ _) hn) hsc).1
      rwa [h₁_pos] at this
    · intro hsubC
      have hsc : IsSliceConsistentHeuristic h₀ L n := by
        refine ⟨?_, h₀_neg.symm ▸ hsubC⟩
        intro x _ hx; rw [h₀_pos] at hx; cases hx
      have := (hN₂ n (le_trans (le_max_right _ _) hn) hsc).2.1
      rwa [h₀_neg] at this

/-- Global-consistency corollary of `hpv08_partial_bi_immune_iff_heuristic_bound`:
if `L` is almost-everywhere `f`-partially `P`-bi-immune, then every globally `L`-consistent
`P`-heuristic decides strictly fewer than `2 * f n` strings of length `n` for all sufficiently
large `n` (so its abstention count satisfies `2 ^ n < |abstentions| + 2 * f n`). -/
theorem hpv08_global_consistent_heuristic_bound {f : Nat → Nat} {L : Lang}
    (hbi : IsAEPartialPBiImmune f L) {h : Word → TriVal}
    (hP : IsPHeuristic h) (hglob : IsGloballyConsistentHeuristic h L) :
    ∃ N : Nat, ∀ n ≥ N,
      sliceCard (heuristicDecided h) n < 2 * f n ∧
      2 ^ n < sliceCard (complLang (heuristicDecided h)) n + 2 * f n := by
  obtain ⟨N, hN⟩ := (hpv08_partial_bi_immune_iff_heuristic_bound f L).mp hbi h hP
  refine ⟨N, fun n hn => ?_⟩
  have hdec := (hN n hn (isSliceConsistent_of_global hglob n)).2.2
  have hsum := sliceCard_add_compl (heuristicDecided h) n
  exact ⟨hdec, by omega⟩

/-- No language in `InP` can be almost-everywhere `2 ^ (n - 1)`-partially `P`-bi-immune. -/
theorem hpv08_no_lang_in_P_is_half_exp_bi_immune {L : Lang} (hL : InP L) :
    ¬ IsAEPartialPBiImmune (fun n => 2 ^ (n - 1)) L := by
  intro hbi
  obtain ⟨N₁, hN₁⟩ := hbi L hL
  obtain ⟨N₂, hN₂⟩ := hbi (complLang L) (inP_compl hL)
  let n := max (max N₁ N₂) 1
  have hn1 : n ≥ N₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn2 : n ≥ N₂ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnpos : 1 ≤ n := le_max_right _ _
  have hltL : sliceCard L n < 2 ^ (n - 1) :=
    (hN₁ n hn1).1 (fun _ _ h => h)
  have hltC : sliceCard (complLang L) n < 2 ^ (n - 1) :=
    (hN₂ n hn2).2 (fun _ _ h => h)
  rcases sliceCard_or_compl_ge_half L hnpos with hge | hge <;> omega

/-- Universal impossibility of almost-everywhere `1`-partial `P`-bi-immunity:
for every language `L` whatsoever, `zeroTallyLang ∈ InP` has slice cardinality `1` at every length
`n` and agrees with either `L` or `complLang L` on `0^n`, refuting `f(n) = 1`. -/
theorem hpv08_ae_one_partial_bi_immune_impossible (L : Lang) :
    ¬ IsAEPartialPBiImmune (fun _ => 1) L := by
  intro hbi
  obtain ⟨N, hN⟩ := hbi zeroTallyLang zeroTallyLang_inP
  have ⟨h1, h2⟩ := hN N le_rfl
  cases hval : L (List.replicate N false) with
  | true =>
      have hsub : SliceSubset zeroTallyLang L N := by
        intro x hlen hx
        have hx' := (zeroTallyLang_iff x).mp hx
        rw [hx', hlen]
        exact hval
      have hlt : sliceCard zeroTallyLang N < 1 := h1 hsub
      rw [sliceCard_zeroTallyLang] at hlt
      omega
  | false =>
      have hsub : SliceSubset zeroTallyLang (complLang L) N := by
        intro x hlen hx
        have hx' := (zeroTallyLang_iff x).mp hx
        rw [hx', hlen]
        simp [complLang, hval]
      have hlt : sliceCard zeroTallyLang N < 1 := h2 hsub
      rw [sliceCard_zeroTallyLang] at hlt
      omega

end PNP.HPV08
