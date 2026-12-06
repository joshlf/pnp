/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chew–Machtey (1981): Clocked Oracle Word-Machine and Look-Back Simulator Core

This module establishes the 100%-computable uniform deterministic/oracle polynomial-time word
machine (`WordTrans`, `WordProg`), Gödel coding (`encodeTrans`/`decodeTrans`,
`encodeProg`/`decodeProg`), step-counted operational semantics (`evalTrans`, `evalWPWith`,
`evalWP`), look-back state-machine stepper (`lbStepCap`/`lbRunCap`/`lbStepWith`/`lbRunWith`),
tower schedule (`tower`/`towerStage`), and master stack-composition soundness theorem
(`evalWPWith_stack_sound`) underlying our formalization of:

> Paul Chew & Michael Machtey,
> *"A note on structure and looking back applied to the relative complexity of computable
> functions"*,
> *Journal of Computer and System Sciences* **22**(1):53–59 (February 1981),
> `doi:10.1016/0022-0000(81)90021-0`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CM81

/-! ## Section 1: Binary Words, Ranking, Self-Delimiting Pairing & Channel Specs -/

/-- Binary word over `{false, true}` (`false` represents `0`, `true` represents `1`). -/
abbrev Word := List Bool

/-- Binary language represented by its total characteristic Boolean function `Word → Bool`. -/
abbrev Lang := Word → Bool

/-- Pointwise complement of a language `L`. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Pointwise intersection of two languages `L₁` and `L₂`. -/
def interLang (L₁ L₂ : Lang) : Lang := fun x => L₁ x && L₂ x

/-- Pointwise union of two languages `L₁` and `L₂`. -/
def unionLang (L₁ L₂ : Lang) : Lang := fun x => L₁ x || L₂ x

/-- Pointwise XOR of two languages `L₁` and `L₂`. -/
def xorLang (L₁ L₂ : Lang) : Lang := fun x => xor (L₁ x) (L₂ x)

/-- Tagged disjoint union (`L₀ ⊕ L₁`) placing `L₀` under `false :: ·` and `L₁` under `true :: ·`. -/
def joinLang (L₀ L₁ : Lang) : Lang
  | [] => false
  | false :: x => L₀ x
  | true :: x => L₁ x

/-- Unary representation `1^n` of a natural number `n`. -/
def unary (n : ℕ) : Word := List.replicate n true

/-- `unary n` has exact length `n`. -/
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := by
  simp [unary]

/-- All binary words of exact length `n`, generated without duplicates. -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- All binary words of length at most `n`. -/
def wordsUpTo : ℕ → List Word
  | 0 => [[]]
  | n + 1 => wordsUpTo n ++ wordsOfLen (n + 1)

/-- Exact cardinality of `wordsOfLen n`: `2 ^ n`. -/
@[simp] theorem wordsOfLen_length (n : ℕ) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

/-- Exact membership in `wordsOfLen n`: `w ∈ wordsOfLen n ↔ w.length = n`. -/
theorem mem_wordsOfLen_iff (n : ℕ) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b u =>
        have hu : u.length = n := by simpa using hlen
        cases b
        · exact Or.inl ⟨u, (ih u).mpr hu, rfl⟩
        · exact Or.inr ⟨u, (ih u).mpr hu, rfl⟩

/-- Exact membership in `wordsUpTo n`: `w ∈ wordsUpTo n ↔ w.length ≤ n`. -/
theorem mem_wordsUpTo_iff (n : ℕ) (w : Word) : w ∈ wordsUpTo n ↔ w.length ≤ n := by
  induction n with
  | zero => simp [wordsUpTo]
  | succ n ih => simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]; omega

/-- Exact count of `wordsUpTo n`: `2 ^ (n + 1) - 1`. -/
theorem wordsUpTo_length (n : ℕ) : (wordsUpTo n).length = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hpos : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    simp only [wordsUpTo, List.length_append, wordsOfLen_length, ih, Nat.pow_succ]; omega

/-- LSB-first natural value of a binary word. -/
def bitsToNat : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Decode `n` into a binary word of exact length `len` (LSB-first). -/
def natToBits : ℕ → ℕ → Word
  | 0, _ => []
  | len + 1, n => (n % 2 == 1) :: natToBits len (n / 2)

/-- `natToBits len n` always has length `len`. -/
@[simp] theorem natToBits_length (len n : ℕ) : (natToBits len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih => simp [natToBits, ih]

/-- `bitsToNat w` is strictly below `2 ^ w.length`. -/
theorem bitsToNat_lt (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- `natToBits` is a left inverse to `bitsToNat` at exact length `w.length`. -/
@[simp] theorem natToBits_bitsToNat (w : Word) : natToBits w.length (bitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [bitsToNat, List.length_cons, natToBits, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_add]
      have h1 : (2 * bitsToNat bs) % 2 = 0 := by omega
      have h2 : (2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
      simp [h1, h2, ih]
    · simp only [bitsToNat, List.length_cons, natToBits, ↓reduceIte]
      have h1 : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
      have h2 : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
      simp [h1, h2, ih]

/-- `bitsToNat` is a left inverse to `natToBits len` on numbers `< 2 ^ len`. -/
theorem bitsToNat_natToBits {len n : ℕ} (h : n < 2 ^ len) :
    bitsToNat (natToBits len n) = n := by
  induction len generalizing n with
  | zero => simp at h; subst h; rfl
  | succ len ih =>
    have hdiv : n / 2 < 2 ^ len := by rw [Nat.pow_succ] at h; omega
    simp only [natToBits, bitsToNat, ih hdiv]
    by_cases hodd : n % 2 = 1
    · simp [hodd]; omega
    · have heven : n % 2 = 0 := by omega
      simp [heven]; omega

/-- Length-ordered bijection `wordToNat : Word → ℕ` sending `w` to `(2 ^ |w| - 1) + bitsToNat w`. -/
def wordToNat (w : Word) : ℕ := (2 ^ w.length - 1) + bitsToNat w

/-- Fuel-bounded helper decoding a natural number into its length-ordered binary word. -/
def natToWordAux : ℕ → ℕ → ℕ → Word
  | 0, _, _ => []
  | fuel + 1, len, rem =>
    if rem < 2 ^ len then natToBits len rem
    else natToWordAux fuel (len + 1) (rem - 2 ^ len)

/-- Inverse of `wordToNat`, mapping every `m : ℕ` to its unique length-ordered binary word. -/
def natToWord (m : ℕ) : Word := natToWordAux (m + 1) 0 m

private theorem natToWordAux_spec (len rem fuel : ℕ) (hfuel : rem < fuel) :
    wordToNat (natToWordAux fuel len rem) = (2 ^ len - 1) + rem ∧
      len ≤ (natToWordAux fuel len rem).length := by
  induction fuel generalizing len rem with
  | zero => omega
  | succ fuel ih =>
    unfold natToWordAux
    split_ifs with hlt
    · refine ⟨?_, by simp⟩
      simp only [wordToNat, natToBits_length, bitsToNat_natToBits hlt]
    · have hpow : 1 ≤ 2 ^ len := Nat.one_le_two_pow
      have hrec := ih (len + 1) (rem - 2 ^ len) (by omega)
      refine ⟨?_, by omega⟩
      rw [hrec.1]
      have h2 : 2 ^ (len + 1) = 2 * 2 ^ len := by rw [Nat.pow_succ]; omega
      omega

/-- Right-inverse identity `wordToNat (natToWord m) = m`. -/
@[simp] theorem wordToNat_natToWord (m : ℕ) : wordToNat (natToWord m) = m := by
  simpa [natToWord] using (natToWordAux_spec 0 m (m + 1) (by omega)).1

/-- Strict length-order comparison: shorter words have strictly smaller `wordToNat` indices. -/
theorem wordToNat_lt_of_length_lt {u v : Word} (h : u.length < v.length) :
    wordToNat u < wordToNat v := by
  have hu := bitsToNat_lt u
  have h1 : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow
  have h2 : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by omega) h
  have h3 : 2 ^ (u.length + 1) = 2 * 2 ^ u.length := by rw [Nat.pow_succ]; omega
  unfold wordToNat; omega

/-- Injectivity of `wordToNat`. -/
theorem wordToNat_injective : Function.Injective wordToNat := by
  intro u v h
  have hlen : u.length = v.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Nat.ne_of_lt (wordToNat_lt_of_length_lt hlt) h
    · exact Nat.ne_of_gt (wordToNat_lt_of_length_lt hgt) h
  have hbits : bitsToNat u = bitsToNat v := by unfold wordToNat at h; rw [hlen] at h; omega
  calc u = natToBits u.length (bitsToNat u) := (natToBits_bitsToNat u).symm
    _ = natToBits v.length (bitsToNat v) := by rw [hlen, hbits]
    _ = v := natToBits_bitsToNat v

/-- Left-inverse identity `natToWord (wordToNat w) = w`. -/
@[simp] theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w :=
  wordToNat_injective (wordToNat_natToWord (wordToNat w))

/-- Length monotonicity of `natToWord`: larger indices yield equal or longer words. -/
theorem natToWord_length_mono {m n : ℕ} (h : m ≤ n) :
    (natToWord m).length ≤ (natToWord n).length := by
  by_contra hgt
  have hlt := wordToNat_lt_of_length_lt (Nat.lt_of_not_le hgt)
  rw [wordToNat_natToWord, wordToNat_natToWord] at hlt
  omega

/-- Exact boundary between word length and `wordToNat` rank:
`w.length < len ↔ wordToNat w < 2 ^ len - 1`. -/
theorem length_lt_iff_wordToNat_lt (w : Word) (len : ℕ) :
    w.length < len ↔ wordToNat w < 2 ^ len - 1 := by
  constructor
  · intro hlt
    have hpow : 2 ^ (w.length + 1) ≤ 2 ^ len := Nat.pow_le_pow_right (by omega) hlt
    have hbits := bitsToNat_lt w
    have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    have h2 : 2 ^ (w.length + 1) = 2 * 2 ^ w.length := by rw [Nat.pow_succ]; omega
    unfold wordToNat; omega
  · intro hlt
    by_contra hge
    have hpow : 2 ^ len ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hge)
    have h1 : 1 ≤ 2 ^ len := Nat.one_le_two_pow
    unfold wordToNat at hlt; omega

/-- Exact length bound `(natToWord m).length ≤ m`. -/
theorem natToWord_length_le (m : ℕ) : (natToWord m).length ≤ m := by
  have hpow : (natToWord m).length < 2 ^ (natToWord m).length := Nat.lt_two_pow_self
  have hge : 2 ^ (natToWord m).length - 1 ≤ wordToNat (natToWord m) := by
    unfold wordToNat; omega
  rw [wordToNat_natToWord] at hge; omega

/-- Bit-doubling prefix encoding used for self-delimiting word pairing. -/
def doubleBits : Word → Word
  | [] => []
  | b :: bs => false :: b :: doubleBits bs

/-- Exact length of `doubleBits u`: `2 * u.length`. -/
@[simp] theorem doubleBits_length (u : Word) : (doubleBits u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons _ bs ih => simp [doubleBits, ih]; omega

/-- Self-delimiting pairing of two binary words: `doubleBits u ++ [true, false] ++ v`. -/
def pairWord (u v : Word) : Word := doubleBits u ++ [true, false] ++ v

/-- Exact length of `pairWord u v`: `2 * u.length + 2 + v.length`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + 2 + v.length := by
  simp [pairWord, List.length_append]; omega

/-- Structural decoder inverting `pairWord`. -/
def unpairWord : Word → Word × Word
  | false :: b :: rest =>
    let p := unpairWord rest
    (b :: p.1, p.2)
  | true :: false :: rest => ([], rest)
  | _ => ([], [])

/-- `unpairWord` is an exact left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) : unpairWord (pairWord u v) = (u, v) := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    change unpairWord (false :: b :: pairWord bs v) = (b :: bs, v)
    simp [unpairWord, ih]

/-- First projection of `unpairWord w` has length at most `w.length`. -/
theorem unpairWord_fst_length_le (w : Word) : (unpairWord w).1.length ≤ w.length := by
  match w with
  | false :: b :: rest =>
    have ih := unpairWord_fst_length_le rest
    simp only [unpairWord, List.length_cons] at ih ⊢; omega
  | true :: false :: rest => simp [unpairWord]
  | [] => simp [unpairWord]
  | [_] => simp [unpairWord]
  | true :: true :: _ => simp [unpairWord]

/-- Second projection of `unpairWord w` has length at most `w.length`. -/
theorem unpairWord_snd_length_le (w : Word) : (unpairWord w).2.length ≤ w.length := by
  match w with
  | false :: b :: rest =>
    have ih := unpairWord_snd_length_le rest
    simp only [unpairWord, List.length_cons] at ih ⊢; omega
  | true :: false :: rest => simp only [unpairWord, List.length_cons]; omega
  | [] => simp [unpairWord]
  | [_] => simp [unpairWord]
  | true :: true :: _ => simp [unpairWord]

/-- Encode a triple `(a, b, c)` of natural numbers via iterated `Nat.pair`. -/
def pair3 (a b c : ℕ) : ℕ := Nat.pair a (Nat.pair b c)

/-- Decode a natural number into a triple `(a, b, c)` via iterated `Nat.unpair`. -/
def unpair3 (n : ℕ) : ℕ × ℕ × ℕ :=
  let p := Nat.unpair n
  let q := Nat.unpair p.2
  (p.1, q.1, q.2)

/-- Exact round-trip identity `unpair3 (pair3 a b c) = (a, b, c)`. -/
@[simp] theorem unpair3_pair3 (a b c : ℕ) : unpair3 (pair3 a b c) = (a, b, c) := by
  simp [unpair3, pair3, Nat.unpair_pair]

/-- Every component of `unpair3 n` is bounded above by `n`. -/
theorem unpair3_le (n : ℕ) :
    (unpair3 n).1 ≤ n ∧ (unpair3 n).2.1 ≤ n ∧ (unpair3 n).2.2 ≤ n := by
  unfold unpair3
  have h1 := Nat.unpair_left_le n
  have h2 := Nat.unpair_right_le n
  have h3 := Nat.unpair_left_le (Nat.unpair n).2
  have h4 := Nat.unpair_right_le (Nat.unpair n).2
  exact ⟨h1, le_trans h3 h2, le_trans h4 h2⟩

/-- Encode a 4-tuple `(a, b, c, d)` of natural numbers via iterated `Nat.pair`. -/
def pair4 (a b c d : ℕ) : ℕ := Nat.pair a (pair3 b c d)

/-- Decode a natural number into a 4-tuple `(a, b, c, d)` via iterated `Nat.unpair`. -/
def unpair4 (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let p := Nat.unpair n
  let t := unpair3 p.2
  (p.1, t.1, t.2.1, t.2.2)

/-- Exact round-trip identity `unpair4 (pair4 a b c d) = (a, b, c, d)`. -/
@[simp] theorem unpair4_pair4 (a b c d : ℕ) : unpair4 (pair4 a b c d) = (a, b, c, d) := by
  simp [unpair4, pair4, Nat.unpair_pair]

/-- Quadratic-to-exponential bound: `m * m ≤ 2 ^ m` for every `m ≥ 5`. -/
theorem sq_le_two_pow {m : ℕ} (hm : 5 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    have hlin : 2 * k + 1 ≤ k * k := by nlinarith
    nlinarith

/-- Linear-times-constant exponential domination. -/
theorem mul_succ_le_two_pow (C : ℕ) : ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → C * (q + 1) ≤ 2 ^ q := by
  refine ⟨max (C + 2) 5, fun q hq => ?_⟩
  have hsq : q * q ≤ 2 ^ q := sq_le_two_pow (le_trans (le_max_right _ _) hq)
  have hqC : C + 2 ≤ q := le_trans (le_max_left _ _) hq
  nlinarith

/-- Exponential-over-polynomial domination: for any `c, k : ℕ`, there exists `N₀` such that
`c * (n + 1) ^ k ≤ 2 ^ n` for all `n ≥ N₀`. -/
theorem poly_le_two_pow (c k : ℕ) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → c * (n + 1) ^ k ≤ 2 ^ n := by
  let d := k + 2
  obtain ⟨Q, hQ⟩ := mul_succ_le_two_pow ((c + 1) * (d + 1))
  refine ⟨d * (Q + 1), fun n hn => ?_⟩
  let q := n / d
  have hd_pos : 0 < d := by omega
  have hq_ge : Q ≤ q := by
    have : Q + 1 ≤ n / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [Nat.mul_comm] using hn)
    omega
  have hdom : (c + 1) * (d + 1) * (q + 1) ≤ 2 ^ q := hQ q hq_ge
  have hc_le : c ≤ 2 ^ q := by
    have : 1 ≤ (d + 1) * (q + 1) := by nlinarith
    nlinarith
  have hn_le : n + 1 ≤ d * (q + 1) := by
    have hmod : n % d < d := Nat.mod_lt n hd_pos
    have hdiv : d * q + n % d = n := Nat.div_add_mod n d
    nlinarith
  have hn_pow : n + 1 ≤ 2 ^ q := by
    have : d * (q + 1) ≤ (c + 1) * (d + 1) * (q + 1) := by nlinarith
    exact le_trans hn_le (le_trans this hdom)
  have hmul : c * (n + 1) ^ k ≤ 2 ^ q * (2 ^ q) ^ k :=
    Nat.mul_le_mul hc_le (Nat.pow_le_pow_left hn_pow k)
  have hexp : 2 ^ q * (2 ^ q) ^ k = 2 ^ (q * (k + 1)) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
  have hqn : q * (k + 1) ≤ n := le_trans (Nat.mul_le_mul_left q (by omega)) (Nat.div_mul_le_self n d)
  exact le_trans hmul (by rw [hexp]; exact Nat.pow_le_pow_right (by omega) hqn)

/-- Concrete decidable channel-set specification used to slice the Chew–Machtey look-back
stages into singletons, finite sets, or dyadic periodic predicates (for `B_∞`). -/
inductive ChannelSpec where
  -- Single channel `{i}`.
  | single (i : ℕ)
  -- Finite explicit list of channels.
  | finList (xs : List ℕ)
  -- Periodic dyadic predicate of period `2 ^ bits` given by bit-table `table`.
  | dyadic (bits : ℕ) (table : List Bool)
  deriving DecidableEq, Repr

/-- Evaluate a `ChannelSpec` on channel index `i : ℕ`. -/
def ChannelSpec.eval : ChannelSpec → ℕ → Bool
  | .single i₀, i => i == i₀
  | .finList xs, i => xs.contains i
  | .dyadic bits tbl, i => tbl.getD (i % (2 ^ bits)) false

/-- Encode a list of natural numbers bijectively into `ℕ`. -/
def encodeNatList : List ℕ → ℕ
  | [] => 0
  | a :: as => 1 + Nat.pair a (encodeNatList as)

/-- Decode a natural number back to a `List ℕ`. -/
def decodeNatList (n : ℕ) : List ℕ :=
  match n with
  | 0 => []
  | m + 1 =>
    let p := Nat.unpair m
    p.1 :: decodeNatList p.2
termination_by n
decreasing_by
  have h := Nat.unpair_right_le m; omega

/-- Round-trip identity `decodeNatList (encodeNatList xs) = xs`. -/
@[simp] theorem decodeNatList_encodeNatList (xs : List ℕ) :
    decodeNatList (encodeNatList xs) = xs := by
  induction xs with
  | nil => rw [encodeNatList, decodeNatList.eq_def]
  | cons a as ih =>
    rw [encodeNatList, decodeNatList.eq_def]
    simp only [Nat.add_comm 1, Nat.unpair_pair, ih]

/-- Encode a list of words bijectively into `ℕ`. -/
def encodeWordList : List Word → ℕ
  | [] => 0
  | w :: ws => 1 + Nat.pair (wordToNat w) (encodeWordList ws)

/-- Decode a natural number back to a `List Word`. -/
def decodeWordList (n : ℕ) : List Word :=
  match n with
  | 0 => []
  | m + 1 =>
    let p := Nat.unpair m
    natToWord p.1 :: decodeWordList p.2
termination_by n
decreasing_by
  have h := Nat.unpair_right_le m; omega

/-- Round-trip identity `decodeWordList (encodeWordList ws) = ws`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws := by
  induction ws with
  | nil => rw [encodeWordList, decodeWordList.eq_def]
  | cons w ws ih =>
    rw [encodeWordList, decodeWordList.eq_def]
    simp only [Nat.add_comm 1, Nat.unpair_pair, natToWord_wordToNat, ih]

/-- Encode a `ChannelSpec` injectively into `ℕ`. -/
def encodeChannelSpec : ChannelSpec → ℕ
  | .single i => 1 + 4 * i
  | .finList xs => 2 + 4 * encodeNatList xs
  | .dyadic bits tbl => 3 + 4 * Nat.pair bits (wordToNat tbl)

/-- Decode a natural number to a `ChannelSpec`. -/
def decodeChannelSpec (n : ℕ) : ChannelSpec :=
  match n % 4 with
  | 1 => .single (n / 4)
  | 2 => .finList (decodeNatList (n / 4))
  | 3 =>
    let p := Nat.unpair (n / 4)
    .dyadic p.1 (natToWord p.2)
  | _ => .single 0

/-- Round-trip identity `decodeChannelSpec (encodeChannelSpec cs) = cs`. -/
@[simp] theorem decodeChannelSpec_encodeChannelSpec (cs : ChannelSpec) :
    decodeChannelSpec (encodeChannelSpec cs) = cs := by
  cases cs with
  | single i =>
    unfold encodeChannelSpec decodeChannelSpec
    have h1 : (1 + 4 * i) % 4 = 1 := by omega
    have h2 : (1 + 4 * i) / 4 = i := by omega
    simp [h1, h2]
  | finList xs =>
    unfold encodeChannelSpec decodeChannelSpec
    have h1 : (2 + 4 * encodeNatList xs) % 4 = 2 := by omega
    have h2 : (2 + 4 * encodeNatList xs) / 4 = encodeNatList xs := by omega
    simp [h1, h2]
  | dyadic bits tbl =>
    unfold encodeChannelSpec decodeChannelSpec
    have h1 : (3 + 4 * Nat.pair bits (wordToNat tbl)) % 4 = 3 := by omega
    have h2 : (3 + 4 * Nat.pair bits (wordToNat tbl)) / 4 = Nat.pair bits (wordToNat tbl) := by
      omega
    simp [h1, h2, Nat.unpair_pair]

/-! ## Section 2: Concrete Clocked Transducers (`WordTrans`) and Oracle Programs (`WordProg`) -/

/-- Concrete syntactic language of deterministic polynomial-time word-to-word transducers. -/
inductive WordTrans where
  -- Identity transducer `x ↦ x`.
  | idT
  -- Constant word transducer `x ↦ w`.
  | constT (w : Word)
  -- Prepend bit `b` to the output of `t`.
  | consT (b : Bool) (t : WordTrans)
  -- Drop the first bit of the output of `t`.
  | tailT (t : WordTrans)
  -- Concatenate outputs `t₁(x) ++ t₂(x)`.
  | appendT (t₁ t₂ : WordTrans)
  -- Sequential composition `x ↦ t₂(t₁(x))`.
  | compT (t₂ t₁ : WordTrans)
  -- Self-delimiting pair `x ↦ pairWord (t₁ x) (t₂ x)`.
  | pairT (t₁ t₂ : WordTrans)
  -- Left projection `x ↦ (unpairWord x).1`.
  | projLeftT
  -- Right projection `x ↦ (unpairWord x).2`.
  | projRightT
  -- Unary length transducer `x ↦ unary |x|`.
  | unaryLenT
  -- Universal `NP` padding transducer `x ↦ ⟨1^e, ⟨x, 1^{c(|x|+1)^k}⟩⟩`.
  | padUniversalT (e c k : ℕ)
  -- Branch on whether the input word is empty.
  | iteEmptyT (tNil tCons : WordTrans)
  -- Branch on the head bit of the input word.
  | iteHeadT (tTrue tFalse : WordTrans)
  deriving DecidableEq, Repr

/-- Exact step-counted evaluator for `WordTrans`, returning `some (output, stepsUsed)` with
`output.length < stepsUsed ≤ budget`, or `none` on budget exhaustion. -/
def evalTrans : WordTrans → Word → ℕ → Option (Word × ℕ)
  | _, _, 0 => none
  | .idT, x, b + 1 =>
    let u := x.length + 1
    if u ≤ b + 1 then some (x, u) else none
  | .constT w, _, b + 1 =>
    let u := w.length + 1
    if u ≤ b + 1 then some (w, u) else none
  | .consT bit t, x, b + 1 =>
    match evalTrans t x b with
    | some (y, u) => some (bit :: y, u + 1)
    | none => none
  | .tailT t, x, b + 1 =>
    match evalTrans t x b with
    | some (y, u) => some (y.tail, u + 1)
    | none => none
  | .appendT t₁ t₂, x, b + 1 =>
    match evalTrans t₁ x b with
    | some (y₁, u₁) =>
      match evalTrans t₂ x (b - u₁) with
      | some (y₂, u₂) => some (y₁ ++ y₂, 1 + u₁ + u₂)
      | none => none
    | none => none
  | .compT t₂ t₁, x, b + 1 =>
    match evalTrans t₁ x b with
    | some (y₁, u₁) =>
      match evalTrans t₂ y₁ (b - u₁) with
      | some (y₂, u₂) => some (y₂, 1 + u₁ + u₂)
      | none => none
    | none => none
  | .pairT t₁ t₂, x, b + 1 =>
    match evalTrans t₁ x b with
    | some (y₁, u₁) =>
      match evalTrans t₂ x (b - u₁) with
      | some (y₂, u₂) =>
        let out := pairWord y₁ y₂
        let u := 1 + u₁ + u₂ + out.length
        if u ≤ b + 1 then some (out, u) else none
      | none => none
    | none => none
  | .projLeftT, x, b + 1 =>
    let out := (unpairWord x).1
    let u := x.length + 1
    if u ≤ b + 1 then some (out, u) else none
  | .projRightT, x, b + 1 =>
    let out := (unpairWord x).2
    let u := x.length + 1
    if u ≤ b + 1 then some (out, u) else none
  | .unaryLenT, x, b + 1 =>
    let out := unary x.length
    let u := x.length + 1
    if u ≤ b + 1 then some (out, u) else none
  | .padUniversalT e c k, x, b + 1 =>
    let out := pairWord (unary e) (pairWord x (unary (c * (x.length + 1) ^ k)))
    let u := out.length + 1
    if u ≤ b + 1 then some (out, u) else none
  | .iteEmptyT tNil tCons, x, b + 1 =>
    match evalTrans (match x with | [] => tNil | _ :: _ => tCons) x b with
    | some (y, u) => some (y, u + 1)
    | none => none
  | .iteHeadT tTrue tFalse, x, b + 1 =>
    match evalTrans (match x with | true :: _ => tTrue | _ => tFalse) x b with
    | some (y, u) => some (y, u + 1)
    | none => none

/-- Step-count and output-length invariant of `evalTrans`. -/
theorem evalTrans_bounds {t : WordTrans} {x y : Word} {b u : ℕ}
    (h : evalTrans t x b = some (y, u)) :
    y.length < u ∧ 1 ≤ u ∧ u ≤ b := by
  induction b using Nat.strongRecOn generalizing t x y u with
  | ind b ih =>
    cases b with
    | zero => simp [evalTrans] at h
    | succ b =>
      cases t with
      | idT =>
        simp only [evalTrans] at h; split_ifs at h with hle; cases h; exact ⟨by omega, by omega, hle⟩
      | constT w =>
        simp only [evalTrans] at h; split_ifs at h with hle; cases h; exact ⟨by omega, by omega, hle⟩
      | consT bit t =>
        simp only [evalTrans] at h
        cases ht : evalTrans t x b with
        | none => simp [ht] at h
        | some p =>
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hb := ih b (by omega) ht; simp only [List.length_cons]; omega
      | tailT t =>
        simp only [evalTrans] at h
        cases ht : evalTrans t x b with
        | none => simp [ht] at h
        | some p =>
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hb := ih b (by omega) ht
          have htl : p.1.tail.length ≤ p.1.length := by cases p.1 <;> simp
          omega
      | appendT t₁ t₂ =>
        simp only [evalTrans] at h
        cases h1 : evalTrans t₁ x b with
        | none => simp [h1] at h
        | some p₁ =>
          simp only [h1] at h
          cases h2 : evalTrans t₂ x (b - p₁.2) with
          | none => simp [h2] at h
          | some p₂ =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hb1 := ih b (by omega) h1
            have hb2 := ih (b - p₁.2) (by omega) h2
            simp only [List.length_append]; omega
      | compT t₂ t₁ =>
        simp only [evalTrans] at h
        cases h1 : evalTrans t₁ x b with
        | none => simp [h1] at h
        | some p₁ =>
          simp only [h1] at h
          cases h2 : evalTrans t₂ p₁.1 (b - p₁.2) with
          | none => simp [h2] at h
          | some p₂ =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hb1 := ih b (by omega) h1
            have hb2 := ih (b - p₁.2) (by omega) h2
            omega
      | pairT t₁ t₂ =>
        simp only [evalTrans] at h
        cases h1 : evalTrans t₁ x b with
        | none => simp [h1] at h
        | some p₁ =>
          simp only [h1] at h
          cases h2 : evalTrans t₂ x (b - p₁.2) with
          | none => simp [h2] at h
          | some p₂ =>
            simp only [h2] at h
            split_ifs at h with hle; cases h; exact ⟨by omega, by omega, hle⟩
      | projLeftT =>
        simp only [evalTrans] at h; split_ifs at h with hle; cases h
        have hl := unpairWord_fst_length_le x; exact ⟨by omega, by omega, hle⟩
      | projRightT =>
        simp only [evalTrans] at h; split_ifs at h with hle; cases h
        have hr := unpairWord_snd_length_le x; exact ⟨by omega, by omega, hle⟩
      | unaryLenT =>
        simp only [evalTrans] at h; split_ifs at h with hle; cases h
        simp only [unary_length]; exact ⟨by omega, by omega, hle⟩
      | padUniversalT e c k =>
        simp only [evalTrans] at h; split_ifs at h with hle; cases h; exact ⟨by omega, by omega, hle⟩
      | iteEmptyT tNil tCons =>
        cases x with
        | nil =>
          simp only [evalTrans] at h
          cases ht : evalTrans tNil [] b with
          | none => simp [ht] at h
          | some p =>
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hb := ih b (by omega) ht; omega
        | cons bit rest =>
          simp only [evalTrans] at h
          cases ht : evalTrans tCons (bit :: rest) b with
          | none => simp [ht] at h
          | some p =>
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hb := ih b (by omega) ht; omega
      | iteHeadT tTrue tFalse =>
        cases x with
        | nil =>
          simp only [evalTrans] at h
          cases ht : evalTrans tFalse [] b with
          | none => simp [ht] at h
          | some p =>
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hb := ih b (by omega) ht; omega
        | cons bit rest =>
          cases bit with
          | true =>
            simp only [evalTrans] at h
            cases ht : evalTrans tTrue (true :: rest) b with
            | none => simp [ht] at h
            | some p =>
              simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hb := ih b (by omega) ht; omega
          | false =>
            simp only [evalTrans] at h
            cases ht : evalTrans tFalse (false :: rest) b with
            | none => simp [ht] at h
            | some p =>
              simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hb := ih b (by omega) ht; omega

/-- Budget monotonicity of `evalTrans`. -/
theorem evalTrans_mono {t : WordTrans} {x y : Word} {b₁ b₂ u : ℕ}
    (h : evalTrans t x b₁ = some (y, u)) (hle : b₁ ≤ b₂) :
    evalTrans t x b₂ = some (y, u) := by
  induction b₁ using Nat.strongRecOn generalizing t x y b₂ u with
  | ind b₁ ih =>
    cases b₁ with
    | zero => simp [evalTrans] at h
    | succ b₁ =>
      cases b₂ with
      | zero => omega
      | succ b₂ =>
        have hle' : b₁ ≤ b₂ := by omega
        cases t with
        | idT =>
          simp only [evalTrans] at h ⊢; split_ifs at h with hu; cases h; split_ifs <;> [rfl; omega]
        | constT w =>
          simp only [evalTrans] at h ⊢; split_ifs at h with hu; cases h; split_ifs <;> [rfl; omega]
        | consT bit t =>
          simp only [evalTrans] at h ⊢
          cases ht : evalTrans t x b₁ with
          | none => simp [ht] at h
          | some p => simp only [ht] at h; rw [ih b₁ (by omega) ht hle']; exact h
        | tailT t =>
          simp only [evalTrans] at h ⊢
          cases ht : evalTrans t x b₁ with
          | none => simp [ht] at h
          | some p => simp only [ht] at h; rw [ih b₁ (by omega) ht hle']; exact h
        | appendT t₁ t₂ =>
          simp only [evalTrans] at h ⊢
          cases h1 : evalTrans t₁ x b₁ with
          | none => simp [h1] at h
          | some p₁ =>
            simp only [h1] at h
            cases h2 : evalTrans t₂ x (b₁ - p₁.2) with
            | none => simp [h2] at h
            | some p₂ =>
              simp only [h2] at h
              simp only [ih b₁ (by omega) h1 hle',
                ih (b₁ - p₁.2) (by omega) h2 (Nat.sub_le_sub_right hle' p₁.2)]
              exact h
        | compT t₂ t₁ =>
          simp only [evalTrans] at h ⊢
          cases h1 : evalTrans t₁ x b₁ with
          | none => simp [h1] at h
          | some p₁ =>
            simp only [h1] at h
            cases h2 : evalTrans t₂ p₁.1 (b₁ - p₁.2) with
            | none => simp [h2] at h
            | some p₂ =>
              simp only [h2] at h
              simp only [ih b₁ (by omega) h1 hle',
                ih (b₁ - p₁.2) (by omega) h2 (Nat.sub_le_sub_right hle' p₁.2)]
              exact h
        | pairT t₁ t₂ =>
          simp only [evalTrans] at h ⊢
          cases h1 : evalTrans t₁ x b₁ with
          | none => simp [h1] at h
          | some p₁ =>
            simp only [h1] at h
            cases h2 : evalTrans t₂ x (b₁ - p₁.2) with
            | none => simp [h2] at h
            | some p₂ =>
              simp only [h2] at h
              simp only [ih b₁ (by omega) h1 hle',
                ih (b₁ - p₁.2) (by omega) h2 (Nat.sub_le_sub_right hle' p₁.2)]
              split_ifs at h with hu; cases h
              simp only [show 1 + p₁.2 + p₂.2 + (pairWord p₁.1 p₂.1).length ≤ b₂ + 1 by omega,
                ↓reduceIte]
        | projLeftT =>
          simp only [evalTrans] at h ⊢; split_ifs at h with hu; cases h; split_ifs <;> [rfl; omega]
        | projRightT =>
          simp only [evalTrans] at h ⊢; split_ifs at h with hu; cases h; split_ifs <;> [rfl; omega]
        | unaryLenT =>
          simp only [evalTrans] at h ⊢; split_ifs at h with hu; cases h; split_ifs <;> [rfl; omega]
        | padUniversalT e c k =>
          simp only [evalTrans] at h ⊢; split_ifs at h with hu; cases h; split_ifs <;> [rfl; omega]
        | iteEmptyT tNil tCons =>
          cases x with
          | nil =>
            simp only [evalTrans] at h ⊢
            cases ht : evalTrans tNil [] b₁ with
            | none => simp [ht] at h
            | some p => simp only [ht] at h; rw [ih b₁ (by omega) ht hle']; exact h
          | cons bit rest =>
            simp only [evalTrans] at h ⊢
            cases ht : evalTrans tCons (bit :: rest) b₁ with
            | none => simp [ht] at h
            | some p => simp only [ht] at h; rw [ih b₁ (by omega) ht hle']; exact h
        | iteHeadT tTrue tFalse =>
          cases x with
          | nil =>
            simp only [evalTrans] at h ⊢
            cases ht : evalTrans tFalse [] b₁ with
            | none => simp [ht] at h
            | some p => simp only [ht] at h; rw [ih b₁ (by omega) ht hle']; exact h
          | cons bit rest =>
            cases bit with
            | true =>
              simp only [evalTrans] at h ⊢
              cases ht : evalTrans tTrue (true :: rest) b₁ with
              | none => simp [ht] at h
              | some p => simp only [ht] at h; rw [ih b₁ (by omega) ht hle']; exact h
            | false =>
              simp only [evalTrans] at h ⊢
              cases ht : evalTrans tFalse (false :: rest) b₁ with
              | none => simp [ht] at h
              | some p => simp only [ht] at h; rw [ih b₁ (by omega) ht hle']; exact h

/-- Exact-budget replay for `evalTrans`: if `evalTrans t x b = some (y, u)`, then running at
exact budget `u` already produces `some (y, u)`. -/
theorem evalTrans_exact {t : WordTrans} {x y : Word} {b u : ℕ}
    (h : evalTrans t x b = some (y, u)) : evalTrans t x u = some (y, u) := by
  induction b using Nat.strongRecOn generalizing t x y u with
  | ind b ih =>
    cases b with
    | zero => simp [evalTrans] at h
    | succ b =>
      cases t with
      | idT =>
        simp only [evalTrans] at h; split_ifs at h with hle; cases h; simp [evalTrans]
      | constT w =>
        simp only [evalTrans] at h; split_ifs at h with hle; cases h; simp [evalTrans]
      | consT bit t =>
        simp only [evalTrans] at h
        cases ht : evalTrans t x b with
        | none => simp [ht] at h
        | some p =>
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [evalTrans, ih b (by omega) ht]
      | tailT t =>
        simp only [evalTrans] at h
        cases ht : evalTrans t x b with
        | none => simp [ht] at h
        | some p =>
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [evalTrans, ih b (by omega) ht]
      | appendT t₁ t₂ =>
        simp only [evalTrans] at h
        cases h1 : evalTrans t₁ x b with
        | none => simp [h1] at h
        | some p₁ =>
          simp only [h1] at h
          cases h2 : evalTrans t₂ x (b - p₁.2) with
          | none => simp [h2] at h
          | some p₂ =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have e1 := ih b (by omega) h1
            have e2 := ih (b - p₁.2) (by omega) h2
            rw [show 1 + p₁.2 + p₂.2 = (p₁.2 + p₂.2) + 1 by omega]
            simp only [evalTrans]
            have em1 := evalTrans_mono e1 (by omega : p₁.2 ≤ p₁.2 + p₂.2)
            simp only [em1, show p₁.2 + p₂.2 - p₁.2 = p₂.2 by omega, e2]
            exact congrArg some (Prod.ext rfl (by omega))
      | compT t₂ t₁ =>
        simp only [evalTrans] at h
        cases h1 : evalTrans t₁ x b with
        | none => simp [h1] at h
        | some p₁ =>
          simp only [h1] at h
          cases h2 : evalTrans t₂ p₁.1 (b - p₁.2) with
          | none => simp [h2] at h
          | some p₂ =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have e1 := ih b (by omega) h1
            have e2 := ih (b - p₁.2) (by omega) h2
            rw [show 1 + p₁.2 + p₂.2 = (p₁.2 + p₂.2) + 1 by omega]
            simp only [evalTrans]
            have em1 := evalTrans_mono e1 (by omega : p₁.2 ≤ p₁.2 + p₂.2)
            simp only [em1, show p₁.2 + p₂.2 - p₁.2 = p₂.2 by omega, e2]
            exact congrArg some (Prod.ext rfl (by omega))
      | pairT t₁ t₂ =>
        simp only [evalTrans] at h
        cases h1 : evalTrans t₁ x b with
        | none => simp [h1] at h
        | some p₁ =>
          simp only [h1] at h
          cases h2 : evalTrans t₂ x (b - p₁.2) with
          | none => simp [h2] at h
          | some p₂ =>
            simp only [h2] at h
            split_ifs at h with hle
            cases h
            have e1 := ih b (by omega) h1
            have e2 := ih (b - p₁.2) (by omega) h2
            rw [show 1 + p₁.2 + p₂.2 + (pairWord p₁.1 p₂.1).length =
              (p₁.2 + p₂.2 + (pairWord p₁.1 p₂.1).length) + 1 by omega]
            simp only [evalTrans]
            have em1 := evalTrans_mono e1 (by omega : p₁.2 ≤ p₁.2 + p₂.2 + (pairWord p₁.1 p₂.1).length)
            have em2 := evalTrans_mono e2 (by omega : p₂.2 ≤ p₁.2 + p₂.2 + (pairWord p₁.1 p₂.1).length - p₁.2)
            simp only [em1, em2, show 1 + p₁.2 + p₂.2 + (pairWord p₁.1 p₂.1).length ≤
              p₁.2 + p₂.2 + (pairWord p₁.1 p₂.1).length + 1 by omega, ↓reduceIte]
            exact congrArg some (Prod.ext rfl (by omega))
      | projLeftT =>
        simp only [evalTrans] at h; split_ifs at h with hle; cases h; simp [evalTrans]
      | projRightT =>
        simp only [evalTrans] at h; split_ifs at h with hle; cases h; simp [evalTrans]
      | unaryLenT =>
        simp only [evalTrans] at h; split_ifs at h with hle; cases h; simp [evalTrans]
      | padUniversalT e c k =>
        simp only [evalTrans] at h; split_ifs at h with hle; cases h; simp [evalTrans]
      | iteEmptyT tNil tCons =>
        cases x with
        | nil =>
          simp only [evalTrans] at h
          cases ht : evalTrans tNil [] b with
          | none => simp [ht] at h
          | some p =>
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp only [evalTrans, ih b (by omega) ht]
        | cons bit rest =>
          simp only [evalTrans] at h
          cases ht : evalTrans tCons (bit :: rest) b with
          | none => simp [ht] at h
          | some p =>
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp only [evalTrans, ih b (by omega) ht]
      | iteHeadT tTrue tFalse =>
        cases x with
        | nil =>
          simp only [evalTrans] at h
          cases ht : evalTrans tFalse [] b with
          | none => simp [ht] at h
          | some p =>
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            simp only [evalTrans, ih b (by omega) ht]
        | cons bit rest =>
          cases bit with
          | true =>
            simp only [evalTrans] at h
            cases ht : evalTrans tTrue (true :: rest) b with
            | none => simp [ht] at h
            | some p =>
              simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp only [evalTrans, ih b (by omega) ht]
          | false =>
            simp only [evalTrans] at h
            cases ht : evalTrans tFalse (false :: rest) b with
            | none => simp [ht] at h
            | some p =>
              simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              simp only [evalTrans, ih b (by omega) ht]

/-- Determinism of `evalTrans` across arbitrary budgets. -/
theorem evalTrans_det {t : WordTrans} {x y₁ y₂ : Word} {b₁ b₂ u₁ u₂ : ℕ}
    (h₁ : evalTrans t x b₁ = some (y₁, u₁)) (h₂ : evalTrans t x b₂ = some (y₂, u₂)) :
    y₁ = y₂ ∧ u₁ = u₂ := by
  have hm1 := evalTrans_mono h₁ (le_max_left b₁ b₂)
  have hm2 := evalTrans_mono h₂ (le_max_right b₁ b₂)
  rw [hm1] at hm2; cases hm2; exact ⟨rfl, rfl⟩

/-- Encode `WordTrans` injectively into `ℕ`. -/
def encodeTrans : WordTrans → ℕ
  | .idT => 1
  | .constT w => 2 + 16 * wordToNat w
  | .consT b t => 3 + 16 * Nat.pair (if b then 1 else 0) (encodeTrans t)
  | .tailT t => 4 + 16 * encodeTrans t
  | .appendT t₁ t₂ => 5 + 16 * Nat.pair (encodeTrans t₁) (encodeTrans t₂)
  | .compT t₂ t₁ => 6 + 16 * Nat.pair (encodeTrans t₂) (encodeTrans t₁)
  | .pairT t₁ t₂ => 7 + 16 * Nat.pair (encodeTrans t₁) (encodeTrans t₂)
  | .projLeftT => 8
  | .projRightT => 9
  | .unaryLenT => 10
  | .padUniversalT e c k => 11 + 16 * pair3 e c k
  | .iteEmptyT tNil tCons => 12 + 16 * Nat.pair (encodeTrans tNil) (encodeTrans tCons)
  | .iteHeadT tTrue tFalse => 13 + 16 * Nat.pair (encodeTrans tTrue) (encodeTrans tFalse)

/-- Total decoder inverting `encodeTrans`. -/
def decodeTrans (n : ℕ) : WordTrans :=
  if _ : n = 0 then .idT else
  match n % 16 with
  | 1 => .idT
  | 2 => .constT (natToWord (n / 16))
  | 3 =>
    let q := Nat.unpair (n / 16)
    .consT (q.1 == 1) (decodeTrans q.2)
  | 4 => .tailT (decodeTrans (n / 16))
  | 5 =>
    let q := Nat.unpair (n / 16)
    .appendT (decodeTrans q.1) (decodeTrans q.2)
  | 6 =>
    let q := Nat.unpair (n / 16)
    .compT (decodeTrans q.1) (decodeTrans q.2)
  | 7 =>
    let q := Nat.unpair (n / 16)
    .pairT (decodeTrans q.1) (decodeTrans q.2)
  | 8 => .projLeftT
  | 9 => .projRightT
  | 10 => .unaryLenT
  | 11 =>
    let t := unpair3 (n / 16)
    .padUniversalT t.1 t.2.1 t.2.2
  | 12 =>
    let q := Nat.unpair (n / 16)
    .iteEmptyT (decodeTrans q.1) (decodeTrans q.2)
  | 13 =>
    let q := Nat.unpair (n / 16)
    .iteHeadT (decodeTrans q.1) (decodeTrans q.2)
  | _ => .idT
termination_by n
decreasing_by
  all_goals
    have h1 := Nat.unpair_left_le (n / 16)
    have h2 := Nat.unpair_right_le (n / 16)
    omega

/-- Round-trip identity `decodeTrans (encodeTrans t) = t`. -/
@[simp] theorem decodeTrans_encodeTrans (t : WordTrans) : decodeTrans (encodeTrans t) = t := by
  induction t with
  | idT => rw [encodeTrans, decodeTrans.eq_def]; simp
  | constT w =>
    rw [encodeTrans, decodeTrans.eq_def]
    have h1 : (2 + 16 * wordToNat w) % 16 = 2 := by omega
    have h2 : (2 + 16 * wordToNat w) / 16 = wordToNat w := by omega
    simp [h1, h2]
  | consT b t ih =>
    cases b with
    | false =>
      rw [encodeTrans, decodeTrans.eq_def]
      have h1 : (3 + 16 * Nat.pair 0 (encodeTrans t)) % 16 = 3 := by omega
      have h2 : (3 + 16 * Nat.pair 0 (encodeTrans t)) / 16 =
          Nat.pair 0 (encodeTrans t) := by omega
      simp [h1, h2, Nat.unpair_pair, ih, Nat.add_eq_zero_iff]
    | true =>
      rw [encodeTrans, decodeTrans.eq_def]
      have h1 : (3 + 16 * Nat.pair 1 (encodeTrans t)) % 16 = 3 := by omega
      have h2 : (3 + 16 * Nat.pair 1 (encodeTrans t)) / 16 =
          Nat.pair 1 (encodeTrans t) := by omega
      simp [h1, h2, Nat.unpair_pair, ih, Nat.add_eq_zero_iff]
  | tailT t ih =>
    rw [encodeTrans, decodeTrans.eq_def]
    have h1 : (4 + 16 * encodeTrans t) % 16 = 4 := by omega
    have h2 : (4 + 16 * encodeTrans t) / 16 = encodeTrans t := by omega
    simp [h1, h2, ih]
  | appendT t₁ t₂ ih₁ ih₂ =>
    rw [encodeTrans, decodeTrans.eq_def]
    have h1 : (5 + 16 * Nat.pair (encodeTrans t₁) (encodeTrans t₂)) % 16 = 5 := by omega
    have h2 : (5 + 16 * Nat.pair (encodeTrans t₁) (encodeTrans t₂)) / 16 =
        Nat.pair (encodeTrans t₁) (encodeTrans t₂) := by omega
    simp [h1, h2, Nat.unpair_pair, ih₁, ih₂]
  | compT t₂ t₁ ih₂ ih₁ =>
    rw [encodeTrans, decodeTrans.eq_def]
    have h1 : (6 + 16 * Nat.pair (encodeTrans t₂) (encodeTrans t₁)) % 16 = 6 := by omega
    have h2 : (6 + 16 * Nat.pair (encodeTrans t₂) (encodeTrans t₁)) / 16 =
        Nat.pair (encodeTrans t₂) (encodeTrans t₁) := by omega
    simp [h1, h2, Nat.unpair_pair, ih₁, ih₂]
  | pairT t₁ t₂ ih₁ ih₂ =>
    rw [encodeTrans, decodeTrans.eq_def]
    have h1 : (7 + 16 * Nat.pair (encodeTrans t₁) (encodeTrans t₂)) % 16 = 7 := by omega
    have h2 : (7 + 16 * Nat.pair (encodeTrans t₁) (encodeTrans t₂)) / 16 =
        Nat.pair (encodeTrans t₁) (encodeTrans t₂) := by omega
    simp [h1, h2, Nat.unpair_pair, ih₁, ih₂]
  | projLeftT => rw [encodeTrans, decodeTrans.eq_def]; simp
  | projRightT => rw [encodeTrans, decodeTrans.eq_def]; simp
  | unaryLenT => rw [encodeTrans, decodeTrans.eq_def]; simp
  | padUniversalT e c k =>
    rw [encodeTrans, decodeTrans.eq_def]
    have h1 : (11 + 16 * pair3 e c k) % 16 = 11 := by omega
    have h2 : (11 + 16 * pair3 e c k) / 16 = pair3 e c k := by omega
    simp [h1, h2]
  | iteEmptyT t₁ t₂ ih₁ ih₂ =>
    rw [encodeTrans, decodeTrans.eq_def]
    have h1 : (12 + 16 * Nat.pair (encodeTrans t₁) (encodeTrans t₂)) % 16 = 12 := by omega
    have h2 : (12 + 16 * Nat.pair (encodeTrans t₁) (encodeTrans t₂)) / 16 =
        Nat.pair (encodeTrans t₁) (encodeTrans t₂) := by omega
    simp [h1, h2, Nat.unpair_pair, ih₁, ih₂]
  | iteHeadT t₁ t₂ ih₁ ih₂ =>
    rw [encodeTrans, decodeTrans.eq_def]
    have h1 : (13 + 16 * Nat.pair (encodeTrans t₁) (encodeTrans t₂)) % 16 = 13 := by omega
    have h2 : (13 + 16 * Nat.pair (encodeTrans t₁) (encodeTrans t₂)) / 16 =
        Nat.pair (encodeTrans t₁) (encodeTrans t₂) := by omega
    simp [h1, h2, Nat.unpair_pair, ih₁, ih₂]

/-- Concrete uniform deterministic and oracle word-program syntax for `CM81`. -/
inductive WordProg where
  -- Constant Boolean decision `x ↦ b`.
  | constB (b : Bool)
  -- Empty-word test `x ↦ x.isEmpty`.
  | isEmptyP
  -- Head-bit test `x ↦ x.headD false`.
  | headBitP
  -- Even-length test `x ↦ (x.length % 2 == 0)`.
  | lenEvenP
  -- Finite-table membership test `x ↦ ws.contains x`.
  | memListP (ws : List Word)
  -- Logical negation `!p(x)`.
  | notP (p : WordProg)
  -- Logical conjunction `p(x) && q(x)`.
  | andP (p q : WordProg)
  -- Logical disjunction `p(x) || q(x)`.
  | orP (p q : WordProg)
  -- Logical exclusive-or `xor (p x) (q x)`.
  | xorP (p q : WordProg)
  -- Conditional branch `if cond(x) then t(x) else f(x)`.
  | iteP (cond t f : WordProg)
  -- Precompose transducer `t` before decision program `p`: `p(t(x))`.
  | precompT (t : WordTrans) (p : WordProg)
  -- Oracle membership query `O(x)` (or top interceptor on the oracle stack).
  | querySelf
  -- Push parameterized oracle handler `(c * (|x| + 1)^k, h)` while executing `body`.
  | withOracle (c k : ℕ) (h body : WordProg)
  -- Universal polynomial-time `NP` verifier for `npCompleteLang`.
  | univNPVerifier
  -- Universal exponential-time decider for `npCompleteLang`.
  | univNPDecider
  -- Canonical `E \ P` exponential-budget diagonalizer.
  | expDiagP
  -- Tower-staged `E \ P` diagonalizer separating `≤_m^p` and `≤_T^p` minimal pairs.
  | towerDiagP
  -- Polynomial-time decider collapsing common `≤_m^p`-lower bounds of `towerDiagLang` and its
  -- complement into `InP`.
  | towerMinPairP (t₀ t₁ : WordTrans)
  -- Chew–Machtey look-back gate indicator `(stage(|x|) % 2 == 0) && spec(ch(stage(|x|)/2))`.
  | lbGateP (codeA : ℕ) (spec : ChannelSpec)
  -- Chew–Machtey top-stage channel test `spec(ch(stage(c*(|x|+1)^k)/2))`.
  | lbTopChannelInP (codeA c k : ℕ) (spec : ChannelSpec)
  -- Chew–Machtey look-back oracle query handler on `pairWord (unary M) q`.
  | lbOracleHandler (codeA : ℕ) (spec : ChannelSpec) (useOuterOnTop : Bool)
  deriving DecidableEq, Repr

/-- Syntactic predicate ensuring a `WordProg` never queries an external oracle. -/
def OracleFree : WordProg → Prop
  | .constB _ => True
  | .isEmptyP => True
  | .headBitP => True
  | .lenEvenP => True
  | .memListP _ => True
  | .notP p => OracleFree p
  | .andP p q => OracleFree p ∧ OracleFree q
  | .orP p q => OracleFree p ∧ OracleFree q
  | .xorP p q => OracleFree p ∧ OracleFree q
  | .iteP c t f => OracleFree c ∧ OracleFree t ∧ OracleFree f
  | .precompT _ p => OracleFree p
  | .querySelf => False
  | .withOracle _ _ h _ => OracleFree h
  | .univNPVerifier => True
  | .univNPDecider => True
  | .expDiagP => True
  | .towerDiagP => True
  | .towerMinPairP _ _ => True
  | .lbGateP _ _ => True
  | .lbTopChannelInP _ _ _ _ => True
  | .lbOracleHandler _ _ useOuter => useOuter = false

/-- Encode `WordProg` injectively into `ℕ`. -/
def encodeProg : WordProg → ℕ
  | .constB b => 1 + 32 * (if b then 1 else 0)
  | .isEmptyP => 2
  | .headBitP => 3
  | .lenEvenP => 4
  | .memListP ws => 5 + 32 * encodeWordList ws
  | .notP p => 6 + 32 * encodeProg p
  | .andP p q => 7 + 32 * Nat.pair (encodeProg p) (encodeProg q)
  | .orP p q => 8 + 32 * Nat.pair (encodeProg p) (encodeProg q)
  | .xorP p q => 9 + 32 * Nat.pair (encodeProg p) (encodeProg q)
  | .iteP c t f => 10 + 32 * pair3 (encodeProg c) (encodeProg t) (encodeProg f)
  | .precompT t p => 11 + 32 * Nat.pair (encodeTrans t) (encodeProg p)
  | .querySelf => 12
  | .withOracle c k h body => 13 + 32 * pair4 c k (encodeProg h) (encodeProg body)
  | .univNPVerifier => 15
  | .univNPDecider => 16
  | .expDiagP => 17
  | .towerDiagP => 18
  | .towerMinPairP t₀ t₁ => 19 + 32 * Nat.pair (encodeTrans t₀) (encodeTrans t₁)
  | .lbGateP codeA spec => 20 + 32 * Nat.pair codeA (encodeChannelSpec spec)
  | .lbTopChannelInP codeA c k spec =>
    21 + 32 * pair4 codeA c k (encodeChannelSpec spec)
  | .lbOracleHandler codeA spec useOuter =>
    22 + 32 * pair3 codeA (encodeChannelSpec spec) (if useOuter then 1 else 0)

/-- Total decoder inverting `encodeProg`. -/
def decodeProg (n : ℕ) : WordProg :=
  if _ : n = 0 then .constB false else
  match n % 32 with
  | 1 => .constB (n / 32 == 1)
  | 2 => .isEmptyP
  | 3 => .headBitP
  | 4 => .lenEvenP
  | 5 => .memListP (decodeWordList (n / 32))
  | 6 => .notP (decodeProg (n / 32))
  | 7 =>
    let q := Nat.unpair (n / 32)
    .andP (decodeProg q.1) (decodeProg q.2)
  | 8 =>
    let q := Nat.unpair (n / 32)
    .orP (decodeProg q.1) (decodeProg q.2)
  | 9 =>
    let q := Nat.unpair (n / 32)
    .xorP (decodeProg q.1) (decodeProg q.2)
  | 10 =>
    let t := unpair3 (n / 32)
    .iteP (decodeProg t.1) (decodeProg t.2.1) (decodeProg t.2.2)
  | 11 =>
    let q := Nat.unpair (n / 32)
    .precompT (decodeTrans q.1) (decodeProg q.2)
  | 12 => .querySelf
  | 13 =>
    let q := unpair4 (n / 32)
    .withOracle q.1 q.2.1 (decodeProg q.2.2.1) (decodeProg q.2.2.2)
  | 15 => .univNPVerifier
  | 16 => .univNPDecider
  | 17 => .expDiagP
  | 18 => .towerDiagP
  | 19 =>
    let q := Nat.unpair (n / 32)
    .towerMinPairP (decodeTrans q.1) (decodeTrans q.2)
  | 20 =>
    let q := Nat.unpair (n / 32)
    .lbGateP q.1 (decodeChannelSpec q.2)
  | 21 =>
    let q := unpair4 (n / 32)
    .lbTopChannelInP q.1 q.2.1 q.2.2.1 (decodeChannelSpec q.2.2.2)
  | 22 =>
    let t := unpair3 (n / 32)
    .lbOracleHandler t.1 (decodeChannelSpec t.2.1) (t.2.2 == 1)
  | _ => .constB false
termination_by n
decreasing_by
  all_goals
    try (have := Nat.unpair_left_le (n / 32); omega)
    try (have := Nat.unpair_right_le (n / 32); omega)
    try (have := unpair3_le (n / 32); omega)
    try (
      have hu2 := Nat.unpair_right_le (n / 32)
      have ht2 := unpair3_le (Nat.unpair (n / 32)).2
      change (unpair3 (Nat.unpair (n / 32)).2).2.1 < n
      omega)
    try (
      have hu2 := Nat.unpair_right_le (n / 32)
      have ht2 := unpair3_le (Nat.unpair (n / 32)).2
      change (unpair3 (Nat.unpair (n / 32)).2).2.2 < n
      omega)

/-- Round-trip identity `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg (p : WordProg) : decodeProg (encodeProg p) = p := by
  induction p with
  | constB b => cases b <;> (unfold encodeProg; rw [decodeProg.eq_def]; simp)
  | isEmptyP => rw [encodeProg, decodeProg.eq_def]; simp
  | headBitP => rw [encodeProg, decodeProg.eq_def]; simp
  | lenEvenP => rw [encodeProg, decodeProg.eq_def]; simp
  | memListP ws =>
    rw [encodeProg, decodeProg.eq_def]
    have h1 : (5 + 32 * encodeWordList ws) % 32 = 5 := by omega
    have h2 : (5 + 32 * encodeWordList ws) / 32 = encodeWordList ws := by omega
    simp [h1, h2]
  | notP p ih =>
    rw [encodeProg, decodeProg.eq_def]
    have h1 : (6 + 32 * encodeProg p) % 32 = 6 := by omega
    have h2 : (6 + 32 * encodeProg p) / 32 = encodeProg p := by omega
    simp [h1, h2, ih]
  | andP p q ihp ihq =>
    rw [encodeProg, decodeProg.eq_def]
    have h1 : (7 + 32 * Nat.pair (encodeProg p) (encodeProg q)) % 32 = 7 := by omega
    have h2 : (7 + 32 * Nat.pair (encodeProg p) (encodeProg q)) / 32 =
        Nat.pair (encodeProg p) (encodeProg q) := by omega
    simp [h1, h2, Nat.unpair_pair, ihp, ihq]
  | orP p q ihp ihq =>
    rw [encodeProg, decodeProg.eq_def]
    have h1 : (8 + 32 * Nat.pair (encodeProg p) (encodeProg q)) % 32 = 8 := by omega
    have h2 : (8 + 32 * Nat.pair (encodeProg p) (encodeProg q)) / 32 =
        Nat.pair (encodeProg p) (encodeProg q) := by omega
    simp [h1, h2, Nat.unpair_pair, ihp, ihq]
  | xorP p q ihp ihq =>
    rw [encodeProg, decodeProg.eq_def]
    have h1 : (9 + 32 * Nat.pair (encodeProg p) (encodeProg q)) % 32 = 9 := by omega
    have h2 : (9 + 32 * Nat.pair (encodeProg p) (encodeProg q)) / 32 =
        Nat.pair (encodeProg p) (encodeProg q) := by omega
    simp [h1, h2, Nat.unpair_pair, ihp, ihq]
  | iteP c t f ihc iht ihf =>
    rw [encodeProg, decodeProg.eq_def]
    have h1 : (10 + 32 * pair3 (encodeProg c) (encodeProg t) (encodeProg f)) % 32 = 10 := by omega
    have h2 : (10 + 32 * pair3 (encodeProg c) (encodeProg t) (encodeProg f)) / 32 =
        pair3 (encodeProg c) (encodeProg t) (encodeProg f) := by omega
    simp [h1, h2, ihc, iht, ihf]
  | precompT t p ih =>
    rw [encodeProg, decodeProg.eq_def]
    have h1 : (11 + 32 * Nat.pair (encodeTrans t) (encodeProg p)) % 32 = 11 := by omega
    have h2 : (11 + 32 * Nat.pair (encodeTrans t) (encodeProg p)) / 32 =
        Nat.pair (encodeTrans t) (encodeProg p) := by omega
    simp [h1, h2, Nat.unpair_pair, ih]
  | querySelf => rw [encodeProg, decodeProg.eq_def]; simp
  | withOracle c k h body ihh ihb =>
    rw [encodeProg, decodeProg.eq_def]
    have h1 : (13 + 32 * pair4 c k (encodeProg h) (encodeProg body)) % 32 = 13 := by omega
    have h2 : (13 + 32 * pair4 c k (encodeProg h) (encodeProg body)) / 32 =
        pair4 c k (encodeProg h) (encodeProg body) := by omega
    simp [h1, h2, ihh, ihb]
  | univNPVerifier => rw [encodeProg, decodeProg.eq_def]; simp
  | univNPDecider => rw [encodeProg, decodeProg.eq_def]; simp
  | expDiagP => rw [encodeProg, decodeProg.eq_def]; simp
  | towerDiagP => rw [encodeProg, decodeProg.eq_def]; simp
  | towerMinPairP t₀ t₁ =>
    rw [encodeProg, decodeProg.eq_def]
    have h1 : (19 + 32 * Nat.pair (encodeTrans t₀) (encodeTrans t₁)) % 32 = 19 := by omega
    have h2 : (19 + 32 * Nat.pair (encodeTrans t₀) (encodeTrans t₁)) / 32 =
        Nat.pair (encodeTrans t₀) (encodeTrans t₁) := by omega
    simp [h1, h2, Nat.unpair_pair]
  | lbGateP codeA spec =>
    rw [encodeProg, decodeProg.eq_def]
    have h1 : (20 + 32 * Nat.pair codeA (encodeChannelSpec spec)) % 32 = 20 := by omega
    have h2 : (20 + 32 * Nat.pair codeA (encodeChannelSpec spec)) / 32 =
        Nat.pair codeA (encodeChannelSpec spec) := by omega
    simp [h1, h2, Nat.unpair_pair]
  | lbTopChannelInP codeA c k spec =>
    rw [encodeProg, decodeProg.eq_def]
    have h1 : (21 + 32 * pair4 codeA c k (encodeChannelSpec spec)) % 32 = 21 := by omega
    have h2 : (21 + 32 * pair4 codeA c k (encodeChannelSpec spec)) / 32 =
        pair4 codeA c k (encodeChannelSpec spec) := by omega
    simp [h1, h2]
  | lbOracleHandler codeA spec useOuter =>
    cases useOuter with
    | false =>
      rw [encodeProg, decodeProg.eq_def]
      have h1 : (22 + 32 * pair3 codeA (encodeChannelSpec spec) 0) % 32 = 22 := by omega
      have h2 : (22 + 32 * pair3 codeA (encodeChannelSpec spec) 0) / 32 =
          pair3 codeA (encodeChannelSpec spec) 0 := by omega
      simp [h1, h2, Nat.add_eq_zero_iff]
    | true =>
      rw [encodeProg, decodeProg.eq_def]
      have h1 : (22 + 32 * pair3 codeA (encodeChannelSpec spec) 1) % 32 = 22 := by omega
      have h2 : (22 + 32 * pair3 codeA (encodeChannelSpec spec) 1) / 32 =
          pair3 codeA (encodeChannelSpec spec) 1 := by omega
      simp [h1, h2, Nat.add_eq_zero_iff]

/-! ### Look-Back State Machine and Tower Schedule -/

/-- State of the Chew–Machtey uniform step-bounded look-back simulator. -/
structure LBState where
  -- Current stage index `s`.
  stage : ℕ
  -- Input length `L(s)` at which the current stage was entered.
  stageStart : ℕ
  -- Scanning cursor inside the current stage.
  cursor : ℕ
  deriving DecidableEq, Repr

/-- Channel index assigned to even stage `2 * u`. -/
def cm81Channel (u : ℕ) : ℕ := (unpair4 u).1

/-- One step of the Chew–Machtey look-back simulator at step `t` with a cap-indexed evaluator. -/
def lbStepCap {cap : ℕ}
    (run : WordProg → Word → (b : ℕ) → b ≤ cap → Option (Bool × ℕ))
    (progA : WordProg) (t : ℕ) (ht : t ≤ cap) (st : LBState) : LBState :=
  if st.stage % 2 == 0 then
    let u := st.stage / 2
    let (_, e, c, k) := unpair4 u
    let w := natToWord (Nat.unpair st.cursor).1
    let polyB := c * (w.length + 1) ^ k
    if hcond : st.stageStart ≤ w.length ∧ w.length ≤ t ∧ polyB ≤ t then
      match run progA w t ht with
      | some (aVal, _) =>
        let mRes := (run (decodeProg e) w polyB (by omega)).map Prod.fst
        if mRes != some aVal then ⟨st.stage + 1, t + 1, 0⟩
        else ⟨st.stage, st.stageStart, st.cursor + 1⟩
      | none => ⟨st.stage, st.stageStart, st.cursor + 1⟩
    else ⟨st.stage, st.stageStart, st.cursor + 1⟩
  else
    let w := natToWord st.cursor
    if st.stageStart ≤ w.length then ⟨st.stage + 1, t + 1, 0⟩
    else
      match run progA w t ht with
      | some _ => ⟨st.stage, st.stageStart, st.cursor + 1⟩
      | none => st

/-- Run `n` steps of `lbStepCap` starting from `⟨0, 0, 0⟩`. -/
def lbRunCap {cap : ℕ}
    (run : WordProg → Word → (b : ℕ) → b ≤ cap → Option (Bool × ℕ))
    (progA : WordProg) : (n : ℕ) → n ≤ cap → LBState
  | 0, _ => ⟨0, 0, 0⟩
  | n + 1, hn => lbStepCap run progA n (by omega) (lbRunCap run progA n (by omega))

/-- Unbounded-signature step of the Chew–Machtey look-back simulator. -/
def lbStepWith (run : WordProg → Word → ℕ → Option (Bool × ℕ))
    (progA : WordProg) (t : ℕ) (st : LBState) : LBState :=
  lbStepCap (cap := t) (fun p w b _ => run p w b) progA t (le_refl t) st

/-- Run `n` steps of `lbStepWith` starting from `⟨0, 0, 0⟩`. -/
def lbRunWith (run : WordProg → Word → ℕ → Option (Bool × ℕ))
    (progA : WordProg) : ℕ → LBState
  | 0 => ⟨0, 0, 0⟩
  | n + 1 => lbStepWith run progA n (lbRunWith run progA n)

/-- Agreement between `lbStepCap` and `lbStepWith` when `run` agrees with `runFull`. -/
theorem lbStepCap_eq_lbStepWith {cap : ℕ}
    {run : WordProg → Word → (b : ℕ) → b ≤ cap → Option (Bool × ℕ)}
    {runFull : WordProg → Word → ℕ → Option (Bool × ℕ)}
    (hagree : ∀ p w b (hb : b ≤ cap), run p w b hb = runFull p w b)
    (progA : WordProg) (t : ℕ) (ht : t ≤ cap) (st : LBState) :
    lbStepCap run progA t ht st = lbStepWith runFull progA t st := by
  unfold lbStepWith lbStepCap
  cases heven : (st.stage % 2 == 0) with
  | true =>
    simp only [↓reduceIte]
    by_cases hcond : st.stageStart ≤ (natToWord (Nat.unpair st.cursor).1).length ∧
        (natToWord (Nat.unpair st.cursor).1).length ≤ t ∧
        (unpair4 (st.stage / 2)).2.2.1 *
          ((natToWord (Nat.unpair st.cursor).1).length + 1) ^ (unpair4 (st.stage / 2)).2.2.2 ≤ t
    · simp only [hcond, ↓reduceDIte, hagree]
    · simp only [hcond, ↓reduceDIte]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hlen : st.stageStart ≤ (natToWord st.cursor).length
    · simp only [hlen, ↓reduceIte]
    · simp only [hlen, ↓reduceIte, hagree]

/-- Agreement between `lbRunCap` and `lbRunWith` when `run` agrees with `runFull`. -/
theorem lbRunCap_eq_lbRunWith {cap : ℕ}
    {run : WordProg → Word → (b : ℕ) → b ≤ cap → Option (Bool × ℕ)}
    {runFull : WordProg → Word → ℕ → Option (Bool × ℕ)}
    (hagree : ∀ p w b (hb : b ≤ cap), run p w b hb = runFull p w b)
    (progA : WordProg) (n : ℕ) (hn : n ≤ cap) :
    lbRunCap run progA n hn = lbRunWith runFull progA n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [lbRunCap, lbRunWith]
    rw [ih (by omega)]
    exact lbStepCap_eq_lbStepWith hagree progA n (by omega) _

/-- Fast-growing tower schedule `tower 0 = 0`, `tower (s + 1) = 2 ^ (tower s + s + 4)`. -/
def tower : ℕ → ℕ
  | 0 => 0
  | s + 1 => 2 ^ (tower s + s + 4)

/-- Strict monotonicity `tower s < tower (s + 1)`. -/
theorem tower_lt_succ (s : ℕ) : tower s < tower (s + 1) := by
  have h1 : tower s + s + 4 < 2 ^ (tower s + s + 4) := Nat.lt_two_pow_self
  change tower s < 2 ^ (tower s + s + 4)
  omega

/-- Monotonicity of `tower`. -/
theorem tower_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) : tower s₁ ≤ tower s₂ := by
  induction s₂, h using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih => exact le_trans ih (le_of_lt (tower_lt_succ k))

/-- Strict monotonicity of `tower`. -/
theorem tower_strictMono {s₁ s₂ : ℕ} (h : s₁ < s₂) : tower s₁ < tower s₂ :=
  lt_of_lt_of_le (tower_lt_succ s₁) (tower_mono h)

/-- Lower bound `s ≤ tower s`. -/
theorem le_tower (s : ℕ) : s ≤ tower s := by
  induction s with
  | zero => exact le_refl 0
  | succ s ih => have hlt := tower_lt_succ s; omega

/-- Auxiliary search computing the largest `s` with `tower s ≤ n`. -/
def towerStageAux : ℕ → ℕ → ℕ → ℕ
  | 0, s, _ => s
  | fuel + 1, s, n => if tower (s + 1) ≤ n then towerStageAux fuel (s + 1) n else s

/-- Stage index `towerStage n`: the unique `s` with `tower s ≤ n < tower (s + 1)`. -/
def towerStage (n : ℕ) : ℕ := towerStageAux (n + 1) 0 n

private theorem towerStageAux_spec (fuel s n : ℕ) (hs : tower s ≤ n) (hfuel : n - s < fuel) :
    tower (towerStageAux fuel s n) ≤ n ∧ n < tower (towerStageAux fuel s n + 1) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    unfold towerStageAux
    split_ifs with hnext
    · have hs1 : s + 1 ≤ tower (s + 1) := le_tower (s + 1)
      exact ih (s + 1) hnext (by omega)
    · exact ⟨hs, by omega⟩

/-- Exact bracket characterization of `towerStage n`. -/
theorem towerStage_spec (n : ℕ) :
    tower (towerStage n) ≤ n ∧ n < tower (towerStage n + 1) :=
  towerStageAux_spec (n + 1) 0 n (Nat.zero_le n) (by omega)

/-- Uniqueness of `towerStage`: `towerStage (tower s) = s`. -/
@[simp] theorem towerStage_tower (s : ℕ) : towerStage (tower s) = s := by
  rcases towerStage_spec (tower s) with ⟨hlo, hhi⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.lt_irrefl _ (lt_of_lt_of_le hhi (tower_mono (Nat.succ_le_of_lt hlt)))
  · exact Nat.lt_irrefl _ (lt_of_lt_of_le (tower_strictMono hgt) hlo)

/-- Budget bound for stage `s` of `towerDiagLang`. -/
theorem tower_diag_budget_le (s : ℕ) :
    (unpair3 s).2.1 * (tower s + 1) ^ (unpair3 s).2.2 ≤ 2 ^ (tower s) := by
  have hle := unpair3_le s
  cases s with
  | zero => decide
  | succ r =>
    let s := r + 1
    let m := tower r + r + 4
    have hts : tower s = 2 ^ m := rfl
    have hc : (unpair3 s).2.1 ≤ s := hle.2.1
    have hk : (unpair3 s).2.2 ≤ s := hle.2.2
    have hm_ge : s + 3 ≤ m := by have := le_tower r; omega
    have h1 : tower s + 1 ≤ 2 ^ (m + 1) := by
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [hts, Nat.pow_succ 2 m]; omega
    have h2 : s ≤ 2 ^ m := le_trans (by omega) (le_of_lt Nat.lt_two_pow_self)
    have hpow : (tower s + 1) ^ (unpair3 s).2.2 ≤ (2 ^ (m + 1)) ^ s :=
      le_trans (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_right (by omega) hk)
    have hmul : (unpair3 s).2.1 * (tower s + 1) ^ (unpair3 s).2.2 ≤ 2 ^ (m + s * (m + 1)) := by
      calc (unpair3 s).2.1 * (tower s + 1) ^ (unpair3 s).2.2
        _ ≤ 2 ^ m * (2 ^ (m + 1)) ^ s := Nat.mul_le_mul (le_trans hc h2) hpow
        _ = 2 ^ (m + s * (m + 1)) := by rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring
    have hexp : m + s * (m + 1) ≤ 2 ^ m := by
      by_cases hm4 : m = 4
      · have hs1 : s = 1 := by omega
        rw [hm4, hs1]; decide
      · have hsq := sq_le_two_pow (by omega : 5 ≤ m)
        nlinarith
    rw [hts]
    exact le_trans hmul (Nat.pow_le_pow_right (by omega) hexp)

/-- Strict runtime clearance between consecutive tower levels. -/
theorem two_pow_tower_lt_succ (s : ℕ) : 2 ^ (tower s) + tower s + 8 < tower (s + 1) := by
  change 2 ^ (tower s) + tower s + 8 < 2 ^ (tower s + s + 4)
  have hsplit : 2 ^ (tower s + s + 4) = 2 ^ (tower s) * 2 ^ (s + 4) := by
    rw [Nat.add_assoc, Nat.pow_add]
  have h16 : 16 ≤ 2 ^ (s + 4) := by
    simpa using (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 4 ≤ s + 4))
  have hlt : tower s < 2 ^ (tower s) := Nat.lt_two_pow_self
  have hpos : 1 ≤ 2 ^ (tower s) := Nat.one_le_two_pow
  rw [hsplit]; nlinarith

/-! ### Step-Counted Operational Semantics of `WordProg` -/

/-- The identically-`false` oracle used for oracle-free computation. -/
def emptyOracle : Lang := fun _ => false

/-- Step cost charged for evaluating `lbGateP` on input of length `n`. -/
def lbGateCost (n : ℕ) : ℕ := (n + 1) * (n + 2) + 4

/-- Elementary lower bound `n + 4 ≤ lbGateCost n`. -/
theorem lbGateCost_ge (n : ℕ) : n + 4 ≤ lbGateCost n := by
  unfold lbGateCost; nlinarith

/-- Step cost charged for evaluating `lbOracleHandler` on parameter `M` and query length `qLen`. -/
def lbHandlerCost (M qLen : ℕ) : ℕ :=
  2 * (M + 1) * (M + 2) + 2 * (qLen + 1) * (qLen + 2) + M + qLen + 10

/-- Elementary lower bound `M + qLen + 10 ≤ lbHandlerCost M qLen`. -/
theorem lbHandlerCost_ge (M qLen : ℕ) : M + qLen + 10 ≤ lbHandlerCost M qLen := by
  unfold lbHandlerCost; nlinarith

/-- Exact step-counted evaluator for `WordProg` with an oracle-interceptor stack `stack`.
Returns `some (ans, stepsUsed)` with `1 ≤ stepsUsed ≤ budget`, or `none` on timeout. -/
def evalWPWith (O : Lang) (stack : List (ℕ × WordProg)) (p : WordProg) (x : Word) :
    ℕ → Option (Bool × ℕ)
  | 0 => none
  | b + 1 =>
    match p with
    | .constB v => some (v, 1)
    | .isEmptyP => some (x.isEmpty, 1)
    | .headBitP => some (x.headD false, 1)
    | .lenEvenP =>
      let u := x.length + 1
      if u ≤ b + 1 then some (x.length % 2 == 0, u) else none
    | .memListP ws =>
      let u := ws.length + x.length + 1
      if u ≤ b + 1 then some (ws.contains x, u) else none
    | .notP q =>
      match evalWPWith O stack q x b with
      | some (v, u) => some (!v, u + 1)
      | none => none
    | .andP p₁ p₂ =>
      match evalWPWith O stack p₁ x b with
      | some (v₁, u₁) =>
        match evalWPWith O stack p₂ x (b - u₁) with
        | some (v₂, u₂) => some (v₁ && v₂, 1 + u₁ + u₂)
        | none => none
      | none => none
    | .orP p₁ p₂ =>
      match evalWPWith O stack p₁ x b with
      | some (v₁, u₁) =>
        match evalWPWith O stack p₂ x (b - u₁) with
        | some (v₂, u₂) => some (v₁ || v₂, 1 + u₁ + u₂)
        | none => none
      | none => none
    | .xorP p₁ p₂ =>
      match evalWPWith O stack p₁ x b with
      | some (v₁, u₁) =>
        match evalWPWith O stack p₂ x (b - u₁) with
        | some (v₂, u₂) => some (xor v₁ v₂, 1 + u₁ + u₂)
        | none => none
      | none => none
    | .iteP c t f =>
      match evalWPWith O stack c x b with
      | some (vc, uc) =>
        match evalWPWith O stack (if vc then t else f) x (b - uc) with
        | some (vb, ub) => some (vb, 1 + uc + ub)
        | none => none
      | none => none
    | .precompT t q =>
      match evalTrans t x b with
      | some (y, ut) =>
        match evalWPWith O stack q y (b - ut) with
        | some (vq, uq) => some (vq, 1 + ut + uq)
        | none => none
      | none => none
    | .querySelf =>
      match stack with
      | [] =>
        let u := x.length + 1
        if u ≤ b + 1 then some (O x, u) else none
      | (M, h) :: rest =>
        match evalWPWith O rest h (pairWord (unary M) x) b with
        | some (v, u) => some (v, u + 1)
        | none => none
    | .withOracle c k h body =>
      let M := c * (x.length + 1) ^ k
      match evalWPWith O ((M, h) :: stack) body x b with
      | some (v, u) => some (v, u + 1)
      | none => none
    | .univNPVerifier =>
      let (inst, w) := unpairWord x
      let (eW, rest) := unpairWord inst
      let (uW, mW) := unpairWord rest
      let m := mW.length
      let cost := m + x.length + 2
      if hle : cost ≤ b + 1 then
        if w.length ≤ m then
          let res := (evalWPWith emptyOracle [] (decodeProg eW.length) (pairWord uW w) m).map
            Prod.fst
          some (res == some true, cost)
        else some (false, cost)
      else none
    | .univNPDecider =>
      let (eW, rest) := unpairWord x
      let (uW, mW) := unpairWord rest
      let m := mW.length
      let cost := (2 ^ (m + 1) + 1) * (m + x.length + 2)
      if hle : cost ≤ b + 1 then
        let ans := (wordsUpTo m).any fun w =>
          ((evalWPWith emptyOracle [] (decodeProg eW.length) (pairWord uW w) m).map Prod.fst) ==
            some true
        some (ans, cost)
      else none
    | .expDiagP =>
      let n := x.length
      let e := (Nat.unpair n).1
      let cost := 2 ^ n + n + 2
      if hle : cost ≤ b + 1 then
        let res := (evalWPWith emptyOracle [] (decodeProg e) x (2 ^ n)).map Prod.fst
        some (!(res.getD false), cost)
      else none
    | .towerDiagP =>
      let n := x.length
      let s := towerStage n
      let u3 := unpair3 s
      let e := u3.1
      let c := u3.2.1
      let k := u3.2.2
      let ts := tower s
      let diagB := c * (ts + 1) ^ k
      let cost := 2 ^ n + n + 4
      if hle : cost ≤ b + 1 then
        have hdb : diagB < b + 1 := by
          have h1 := (towerStage_spec n).1
          have h2 := tower_diag_budget_le s
          have h3 : 2 ^ tower s ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) h1
          have hcost : 2 ^ n + n + 4 ≤ b + 1 := hle
          change (unpair3 s).2.1 * (tower s + 1) ^ (unpair3 s).2.2 < b + 1
          omega
        let res :=
          (evalWPWith emptyOracle [] (decodeProg e) (List.replicate ts false) diagB).map Prod.fst
        some (!(res.getD false), cost)
      else none
    | .towerMinPairP t₀ t₁ =>
      match evalTrans t₀ x b with
      | some (q₀, u₀) =>
        match evalTrans t₁ x (b - u₀) with
        | some (q₁, u₁) =>
          let s₀ := towerStage q₀.length
          let s₁ := towerStage q₁.length
          if hlt0 : s₀ < s₁ then
            let u3 := unpair3 s₀
            let e := u3.1
            let c := u3.2.1
            let k := u3.2.2
            let ts := tower s₀
            let diagB := c * (ts + 1) ^ k
            let cost := 1 + u₀ + u₁ + q₁.length + 2
            if hle : cost ≤ b + 1 then
              have hdb : diagB < b + 1 := by
                have h1 := tower_diag_budget_le s₀
                have h2 := two_pow_tower_lt_succ s₀
                have h3 : tower (s₀ + 1) ≤ tower s₁ := tower_mono (Nat.succ_le_of_lt hlt0)
                have h4 : tower s₁ ≤ q₁.length := (towerStage_spec q₁.length).1
                have hcost_le : 1 + u₀ + u₁ + q₁.length + 2 ≤ b + 1 := hle
                change (unpair3 s₀).2.1 * (tower s₀ + 1) ^ (unpair3 s₀).2.2 < b + 1
                omega
              let res :=
                (evalWPWith emptyOracle [] (decodeProg e)
                  (List.replicate ts false) diagB).map Prod.fst
              some (!(res.getD false), cost)
            else none
          else if hlt1 : s₁ < s₀ then
            let u3 := unpair3 s₁
            let e := u3.1
            let c := u3.2.1
            let k := u3.2.2
            let ts := tower s₁
            let diagB := c * (ts + 1) ^ k
            let cost := 1 + u₀ + u₁ + q₀.length + 2
            if hle : cost ≤ b + 1 then
              have hdb : diagB < b + 1 := by
                have h1 := tower_diag_budget_le s₁
                have h2 := two_pow_tower_lt_succ s₁
                have h3 : tower (s₁ + 1) ≤ tower s₀ := tower_mono (Nat.succ_le_of_lt hlt1)
                have h4 : tower s₀ ≤ q₀.length := (towerStage_spec q₀.length).1
                have hcost_le : 1 + u₀ + u₁ + q₀.length + 2 ≤ b + 1 := hle
                change (unpair3 s₁).2.1 * (tower s₁ + 1) ^ (unpair3 s₁).2.2 < b + 1
                omega
              let res :=
                (evalWPWith emptyOracle [] (decodeProg e)
                  (List.replicate ts false) diagB).map Prod.fst
              some (res.getD false, cost)
            else none
          else
            let cost := 1 + u₀ + u₁ + 1
            if cost ≤ b + 1 then some (false, cost) else none
        | none => none
      | none => none
    | .lbGateP codeA spec =>
      let n := x.length
      let cost := lbGateCost n
      if hle : cost ≤ b + 1 then
        have hn : n ≤ b := by have := lbGateCost_ge n; dsimp only [cost] at hle; omega
        let st := lbRunCap (cap := b)
          (fun prog w t ht => evalWPWith emptyOracle [] prog w t) (decodeProg codeA) n hn
        let ans := (st.stage % 2 == 0) && spec.eval (cm81Channel (st.stage / 2))
        some (ans, cost)
      else none
    | .lbTopChannelInP codeA c k spec =>
      let M := c * (x.length + 1) ^ k
      let cost := lbGateCost M
      if hle : cost ≤ b + 1 then
        have hM : M ≤ b := by have := lbGateCost_ge M; dsimp only [cost] at hle; omega
        let st := lbRunCap (cap := b)
          (fun prog w t ht => evalWPWith emptyOracle [] prog w t) (decodeProg codeA) M hM
        some (spec.eval (cm81Channel (st.stage / 2)), cost)
      else none
    | .lbOracleHandler codeA spec useOuter =>
      let (mW, q) := unpairWord x
      let M := mW.length
      let cost := lbHandlerCost M q.length
      if hle : cost ≤ b + 1 then
        have hM : M ≤ b := by have := lbHandlerCost_ge M q.length; dsimp only [cost] at hle; omega
        have hq : q.length ≤ b := by
          have := lbHandlerCost_ge M q.length; dsimp only [cost] at hle; omega
        let progA := decodeProg codeA
        let stM := lbRunCap (cap := b)
          (fun prog w t ht => evalWPWith emptyOracle [] prog w t) progA M hM
        let stQ := lbRunCap (cap := b)
          (fun prog w t ht => evalWPWith emptyOracle [] prog w t) progA q.length hq
        let u := stM.stage / 2
        if stQ.stage == 2 * u then
          if useOuter then
            match stack with
            | [] => some (O q, cost)
            | (M', h') :: rest =>
              have hrem : b + 1 - cost < b + 1 := by
                have := lbHandlerCost_ge M q.length; dsimp only [cost] at *; omega
              match evalWPWith O rest h' (pairWord (unary M') q) (b + 1 - cost) with
              | some (v, u') => some (v, cost + u')
              | none => none
          else some (false, cost)
        else if stQ.stage < 2 * u && stQ.stage % 2 == 0 &&
            spec.eval (cm81Channel (stQ.stage / 2)) then
          let res := (evalWPWith emptyOracle [] progA q M).map Prod.fst
          some (res.getD false, cost)
        else some (false, cost)
      else none
termination_by b => b
decreasing_by
  all_goals
    try omega
  · have h1 : 1 ≤ 2 ^ (m + 1) + 1 := Nat.succ_pos _
    have hle' : (2 ^ (m + 1) + 1) * (m + x.length + 2) ≤ b + 1 := hle
    nlinarith
  · dsimp only [cost, n] at hle; omega

/-- Top-level step-counted evaluator of `WordProg` with oracle `O` and empty interceptor stack. -/
def evalWP (p : WordProg) (O : Lang) (x : Word) (budget : ℕ) : Option (Bool × ℕ) :=
  evalWPWith O [] p x budget

/-- Step-count invariant of `evalWPWith`: whenever it returns `some (v, u)`, `1 ≤ u ≤ b`. -/
theorem evalWPWith_bounds {O : Lang} {stack : List (ℕ × WordProg)} {p : WordProg}
    {x : Word} {b u : ℕ} {v : Bool} (h : evalWPWith O stack p x b = some (v, u)) :
    1 ≤ u ∧ u ≤ b := by
  induction b using Nat.strongRecOn generalizing O stack p x u v with
  | ind b ih =>
    cases b with
    | zero => simp [evalWPWith] at h
    | succ b =>
      cases p with
      | constB _ | isEmptyP | headBitP =>
        simp [evalWPWith] at h; rcases h with ⟨rfl, rfl⟩; omega
      | lenEvenP =>
        simp only [evalWPWith] at h; split_ifs at h with hle; cases h; omega
      | memListP ws =>
        simp only [evalWPWith] at h; split_ifs at h with hle; cases h; omega
      | notP q =>
        simp only [evalWPWith] at h
        cases hq : evalWPWith O stack q x b with
        | none => simp [hq] at h
        | some r =>
          simp only [hq, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          have hb := ih b (by omega) hq; omega
      | andP p₁ p₂ | orP p₁ p₂ | xorP p₁ p₂ =>
        simp only [evalWPWith] at h
        cases h1 : evalWPWith O stack p₁ x b with
        | none => simp [h1] at h
        | some r₁ =>
          simp only [h1] at h
          cases h2 : evalWPWith O stack p₂ x (b - r₁.2) with
          | none => simp [h2] at h
          | some r₂ =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            have hb1 := ih b (by omega) h1
            have hb2 := ih (b - r₁.2) (by omega) h2; omega
      | iteP c t f =>
        simp only [evalWPWith] at h
        cases h1 : evalWPWith O stack c x b with
        | none => simp [h1] at h
        | some r₁ =>
          simp only [h1] at h
          cases h2 : evalWPWith O stack (if r₁.1 then t else f) x (b - r₁.2) with
          | none => simp [h2] at h
          | some r₂ =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            have hb1 := ih b (by omega) h1
            have hb2 := ih (b - r₁.2) (by omega) h2; omega
      | precompT t q =>
        simp only [evalWPWith] at h
        cases h1 : evalTrans t x b with
        | none => simp [h1] at h
        | some r₁ =>
          simp only [h1] at h
          cases h2 : evalWPWith O stack q r₁.1 (b - r₁.2) with
          | none => simp [h2] at h
          | some r₂ =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            have hb1 := evalTrans_bounds h1
            have hb2 := ih (b - r₁.2) (by omega) h2; omega
      | querySelf =>
        cases stack with
        | nil => simp only [evalWPWith] at h; split_ifs at h with hle; cases h; omega
        | cons mh rest =>
          rcases mh with ⟨M', h'⟩
          simp only [evalWPWith] at h
          cases hq : evalWPWith O rest h' (pairWord (unary M') x) b with
          | none => simp [hq] at h
          | some r =>
            simp only [hq, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            have hb := ih b (by omega) hq; omega
      | withOracle c k q body =>
        simp only [evalWPWith] at h
        cases hq : evalWPWith O ((c * (x.length + 1) ^ k, q) :: stack) body x b with
        | none => simp [hq] at h
        | some r =>
          simp only [hq, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          have hb := ih b (by omega) hq; omega
      | univNPVerifier =>
        simp only [evalWPWith] at h; split_ifs at h with hle hwl <;> cases h <;> omega
      | univNPDecider =>
        simp only [evalWPWith] at h; split_ifs at h with hle; cases h
        have : 1 ≤ 2 ^ ((unpairWord (unpairWord x).2).2.length + 1) + 1 := Nat.succ_pos _
        have : 2 ≤ (unpairWord (unpairWord x).2).2.length + x.length + 2 := by omega
        exact ⟨by nlinarith, hle⟩
      | expDiagP | towerDiagP =>
        simp only [evalWPWith] at h; split_ifs at h with hle
        cases h; exact ⟨Nat.succ_pos _, hle⟩
      | towerMinPairP t₀ t₁ =>
        simp only [evalWPWith] at h
        cases h0 : evalTrans t₀ x b with
        | none => simp [h0] at h
        | some r₀ =>
          simp only [h0] at h
          cases h1 : evalTrans t₁ x (b - r₀.2) with
          | none => simp [h1] at h
          | some r₁ =>
            simp only [h1] at h
            split_ifs at h with hs0 hc0 hs1 hc1 hc2 <;> cases h <;> omega
      | lbGateP codeA spec | lbTopChannelInP codeA _ _ spec =>
        simp only [evalWPWith] at h; split_ifs at h with hle; cases h; unfold lbGateCost at *; omega
      | lbOracleHandler codeA spec useOuter =>
        simp only [evalWPWith] at h
        split_ifs at h with hle htop hout hlt
        · cases stack with
          | nil => cases h; unfold lbHandlerCost at *; omega
          | cons mh rest =>
            cases hq : evalWPWith O rest mh.2 (pairWord (unary mh.1) (unpairWord x).2)
                (b + 1 - lbHandlerCost (unpairWord x).1.length (unpairWord x).2.length) with
            | none => simp [hq] at h
            | some r =>
              simp only [hq, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              have hcost : 10 ≤ lbHandlerCost (unpairWord x).1.length (unpairWord x).2.length := by
                unfold lbHandlerCost; omega
              have hb := ih _ (by omega) hq; omega
        · cases h; unfold lbHandlerCost at *; omega
        · cases h; unfold lbHandlerCost at *; omega
        · cases h; unfold lbHandlerCost at *; omega

/-- Budget monotonicity of `evalWPWith`. -/
theorem evalWPWith_mono {O : Lang} {stack : List (ℕ × WordProg)} {p : WordProg}
    {x : Word} {b₁ b₂ u : ℕ} {v : Bool}
    (h : evalWPWith O stack p x b₁ = some (v, u)) (hle : b₁ ≤ b₂) :
    evalWPWith O stack p x b₂ = some (v, u) := by
  induction b₁ using Nat.strongRecOn generalizing O stack p x b₂ u v with
  | ind b₁ ih =>
    cases b₁ with
    | zero => simp [evalWPWith] at h
    | succ b₁ =>
      cases b₂ with
      | zero => omega
      | succ b₂ =>
        have hle' : b₁ ≤ b₂ := by omega
        cases p with
        | constB _ | isEmptyP | headBitP => simpa [evalWPWith] using h
        | lenEvenP | memListP _ =>
          simp only [evalWPWith] at h ⊢; split_ifs at h with hu; cases h; split_ifs <;> [rfl; omega]
        | notP q =>
          simp only [evalWPWith] at h ⊢
          cases hq : evalWPWith O stack q x b₁ with
          | none => simp [hq] at h
          | some r => simp only [hq] at h; rw [ih b₁ (by omega) hq hle']; exact h
        | andP p₁ p₂ | orP p₁ p₂ | xorP p₁ p₂ =>
          simp only [evalWPWith] at h ⊢
          cases h1 : evalWPWith O stack p₁ x b₁ with
          | none => simp [h1] at h
          | some r₁ =>
            simp only [h1] at h
            cases h2 : evalWPWith O stack p₂ x (b₁ - r₁.2) with
            | none => simp [h2] at h
            | some r₂ =>
              simp only [h2] at h
              simp only [ih b₁ (by omega) h1 hle',
                ih (b₁ - r₁.2) (by omega) h2 (Nat.sub_le_sub_right hle' r₁.2)]
              exact h
        | iteP c t f =>
          simp only [evalWPWith] at h ⊢
          cases h1 : evalWPWith O stack c x b₁ with
          | none => simp [h1] at h
          | some r₁ =>
            simp only [h1] at h
            cases h2 : evalWPWith O stack (if r₁.1 then t else f) x (b₁ - r₁.2) with
            | none => simp [h2] at h
            | some r₂ =>
              simp only [h2] at h
              simp only [ih b₁ (by omega) h1 hle',
                ih (b₁ - r₁.2) (by omega) h2 (Nat.sub_le_sub_right hle' r₁.2)]
              exact h
        | precompT t q =>
          simp only [evalWPWith] at h ⊢
          cases h1 : evalTrans t x b₁ with
          | none => simp [h1] at h
          | some r₁ =>
            simp only [h1] at h
            cases h2 : evalWPWith O stack q r₁.1 (b₁ - r₁.2) with
            | none => simp [h2] at h
            | some r₂ =>
              simp only [h2] at h
              simp only [evalTrans_mono h1 hle',
                ih (b₁ - r₁.2) (by omega) h2 (Nat.sub_le_sub_right hle' r₁.2)]
              exact h
        | querySelf =>
          cases stack with
          | nil =>
            simp only [evalWPWith] at h ⊢; split_ifs at h with hu; cases h; split_ifs <;> [rfl; omega]
          | cons mh rest =>
            rcases mh with ⟨M', h'⟩
            simp only [evalWPWith] at h ⊢
            cases hq : evalWPWith O rest h' (pairWord (unary M') x) b₁ with
            | none => simp [hq] at h
            | some r => simp only [hq] at h; rw [ih b₁ (by omega) hq hle']; exact h
        | withOracle c k q body =>
          simp only [evalWPWith] at h ⊢
          cases hq : evalWPWith O ((c * (x.length + 1) ^ k, q) :: stack) body x b₁ with
          | none => simp [hq] at h
          | some r => simp only [hq] at h; rw [ih b₁ (by omega) hq hle']; exact h
        | univNPVerifier =>
          simp only [evalWPWith] at h ⊢
          split_ifs at h with hu hwl <;>
          · split_ifs <;> first | exact h | omega
        | univNPDecider | expDiagP | towerDiagP =>
          simp only [evalWPWith] at h ⊢; split_ifs at h with hu
          split_ifs <;> first | exact h | omega
        | towerMinPairP t₀ t₁ =>
          simp only [evalWPWith] at h ⊢
          cases h0 : evalTrans t₀ x b₁ with
          | none => simp [h0] at h
          | some r₀ =>
            rcases r₀ with ⟨q₀, u₀⟩
            simp only [h0] at h; rw [evalTrans_mono h0 hle']; dsimp only
            cases h1 : evalTrans t₁ x (b₁ - u₀) with
            | none => simp [h1] at h
            | some r₁ =>
              rcases r₁ with ⟨q₁, u₁⟩
              simp only [h1] at h; rw [evalTrans_mono h1 (Nat.sub_le_sub_right hle' u₀)]; dsimp only
              split_ifs at h with hs0 hc0 hs1 hc1 hc2 <;>
              · split_ifs <;> first | exact h | omega
        | lbGateP codeA spec =>
          simp only [evalWPWith] at h ⊢
          split_ifs at h with hu
          simp only [show lbGateCost x.length ≤ b₂ + 1 by omega, ↓reduceDIte]
          have hge := lbGateCost_ge x.length
          have ha1 := lbRunCap_eq_lbRunWith (cap := b₁) (runFull := fun prog w t =>
            evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
            (decodeProg codeA) x.length (by omega)
          have ha2 := lbRunCap_eq_lbRunWith (cap := b₂) (runFull := fun prog w t =>
            evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
            (decodeProg codeA) x.length (by omega)
          rw [ha1] at h; rw [ha2]; exact h
        | lbTopChannelInP codeA c k spec =>
          simp only [evalWPWith] at h ⊢
          split_ifs at h with hu
          simp only [show lbGateCost (c * (x.length + 1) ^ k) ≤ b₂ + 1 by omega, ↓reduceDIte]
          have hge := lbGateCost_ge (c * (x.length + 1) ^ k)
          have ha1 := lbRunCap_eq_lbRunWith (cap := b₁) (runFull := fun prog w t =>
            evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
            (decodeProg codeA) (c * (x.length + 1) ^ k) (by omega)
          have ha2 := lbRunCap_eq_lbRunWith (cap := b₂) (runFull := fun prog w t =>
            evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
            (decodeProg codeA) (c * (x.length + 1) ^ k) (by omega)
          rw [ha1] at h; rw [ha2]; exact h
        | lbOracleHandler codeA spec useOuter =>
          simp only [evalWPWith] at h ⊢
          split_ifs at h with hu htop hout hlt
          · simp only [show lbHandlerCost (unpairWord x).1.length (unpairWord x).2.length ≤ b₂ + 1
              by omega, ↓reduceDIte]
            have hge := lbHandlerCost_ge (unpairWord x).1.length (unpairWord x).2.length
            have haM1 := lbRunCap_eq_lbRunWith (cap := b₁) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).1.length (by omega)
            have haM2 := lbRunCap_eq_lbRunWith (cap := b₂) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).1.length (by omega)
            have haQ1 := lbRunCap_eq_lbRunWith (cap := b₁) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).2.length (by omega)
            have haQ2 := lbRunCap_eq_lbRunWith (cap := b₂) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).2.length (by omega)
            rw [haM1, haQ1] at htop; rw [haM2, haQ2]; simp only [htop, hout, ↓reduceIte]
            cases stack with
            | nil => exact h
            | cons mh rest =>
              rcases mh with ⟨M', h'⟩
              cases hq : evalWPWith O rest h' (pairWord (unary M') (unpairWord x).2)
                  (b₁ + 1 - lbHandlerCost (unpairWord x).1.length (unpairWord x).2.length) with
              | none => simp [hq] at h
              | some r =>
                simp only [hq] at h; dsimp only
                rw [ih _ (by omega) hq (by omega)]; exact h
          · simp only [show lbHandlerCost (unpairWord x).1.length (unpairWord x).2.length ≤ b₂ + 1
              by omega, ↓reduceDIte]
            have hge := lbHandlerCost_ge (unpairWord x).1.length (unpairWord x).2.length
            have haM1 := lbRunCap_eq_lbRunWith (cap := b₁) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).1.length (by omega)
            have haM2 := lbRunCap_eq_lbRunWith (cap := b₂) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).1.length (by omega)
            have haQ1 := lbRunCap_eq_lbRunWith (cap := b₁) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).2.length (by omega)
            have haQ2 := lbRunCap_eq_lbRunWith (cap := b₂) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).2.length (by omega)
            rw [haM1, haQ1] at htop; rw [haM2, haQ2]; simp only [htop, hout, ↓reduceIte]; exact h
          · simp only [show lbHandlerCost (unpairWord x).1.length (unpairWord x).2.length ≤ b₂ + 1
              by omega, ↓reduceDIte]
            have hge := lbHandlerCost_ge (unpairWord x).1.length (unpairWord x).2.length
            have haM1 := lbRunCap_eq_lbRunWith (cap := b₁) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).1.length (by omega)
            have haM2 := lbRunCap_eq_lbRunWith (cap := b₂) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).1.length (by omega)
            have haQ1 := lbRunCap_eq_lbRunWith (cap := b₁) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).2.length (by omega)
            have haQ2 := lbRunCap_eq_lbRunWith (cap := b₂) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).2.length (by omega)
            rw [haM1, haQ1] at htop hlt; rw [haM2, haQ2]; simp only [htop, hlt, ↓reduceIte]; exact h
          · simp only [show lbHandlerCost (unpairWord x).1.length (unpairWord x).2.length ≤ b₂ + 1
              by omega, ↓reduceDIte]
            have hge := lbHandlerCost_ge (unpairWord x).1.length (unpairWord x).2.length
            have haM1 := lbRunCap_eq_lbRunWith (cap := b₁) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).1.length (by omega)
            have haM2 := lbRunCap_eq_lbRunWith (cap := b₂) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).1.length (by omega)
            have haQ1 := lbRunCap_eq_lbRunWith (cap := b₁) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).2.length (by omega)
            have haQ2 := lbRunCap_eq_lbRunWith (cap := b₂) (runFull := fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
              (decodeProg codeA) (unpairWord x).2.length (by omega)
            rw [haM1, haQ1] at htop hlt; rw [haM2, haQ2]; simp only [htop, hlt, ↓reduceIte]; exact h

/-- Top-level step-bound invariant for `evalWP`. -/
theorem evalWP_bounds {p : WordProg} {O : Lang} {x : Word} {b u : ℕ} {v : Bool}
    (h : evalWP p O x b = some (v, u)) : 1 ≤ u ∧ u ≤ b :=
  evalWPWith_bounds h

/-- Top-level budget monotonicity for `evalWP`. -/
theorem evalWP_mono {p : WordProg} {O : Lang} {x : Word} {b₁ b₂ u : ℕ} {v : Bool}
    (h : evalWP p O x b₁ = some (v, u)) (hle : b₁ ≤ b₂) :
    evalWP p O x b₂ = some (v, u) :=
  evalWPWith_mono h hle

/-- Determinism of `evalWP` across arbitrary budgets. -/
theorem evalWP_det {p : WordProg} {O : Lang} {x : Word} {b₁ b₂ u₁ u₂ : ℕ} {v₁ v₂ : Bool}
    (h₁ : evalWP p O x b₁ = some (v₁, u₁)) (h₂ : evalWP p O x b₂ = some (v₂, u₂)) :
    v₁ = v₂ ∧ u₁ = u₂ := by
  have hm1 := evalWP_mono h₁ (le_max_left b₁ b₂)
  have hm2 := evalWP_mono h₂ (le_max_right b₁ b₂)
  rw [hm1] at hm2; cases hm2; exact ⟨rfl, rfl⟩

/-- Shielding predicate: an interceptor stack contains at least one `OracleFree` handler. -/
def StackShielded (stack : List (ℕ × WordProg)) : Prop :=
  ∃ mh ∈ stack, OracleFree mh.2

/-- Oracle independence for `evalWPWith`: whenever `OracleFree p ∨ StackShielded stack`, the
evaluation result is completely independent of the external oracle `O`. -/
theorem evalWPWith_oracle_indep {O₁ O₂ : Lang} {stack : List (ℕ × WordProg)} {p : WordProg}
    {x : Word} {b : ℕ} (h : OracleFree p ∨ StackShielded stack) :
    evalWPWith O₁ stack p x b = evalWPWith O₂ stack p x b := by
  induction b using Nat.strongRecOn generalizing stack p x with
  | ind b ih =>
    cases b with
    | zero => simp [evalWPWith]
    | succ b =>
      cases p with
      | constB _ | isEmptyP | headBitP | lenEvenP | memListP _
      | univNPVerifier | univNPDecider | expDiagP | towerDiagP | towerMinPairP _ _
      | lbGateP _ _ | lbTopChannelInP _ _ _ _ => simp only [evalWPWith]
      | notP q =>
        simp only [evalWPWith]
        have hq : OracleFree q ∨ StackShielded stack := h.elim Or.inl Or.inr
        rw [ih b (by omega) hq]
      | andP p₁ p₂ | orP p₁ p₂ | xorP p₁ p₂ =>
        simp only [evalWPWith]
        have h1 : OracleFree p₁ ∨ StackShielded stack := h.elim (fun hp => Or.inl hp.1) Or.inr
        have h2 : OracleFree p₂ ∨ StackShielded stack := h.elim (fun hp => Or.inl hp.2) Or.inr
        rw [ih b (by omega) h1]
        cases hr : evalWPWith O₂ stack p₁ x b with
        | none => rfl
        | some r =>
          have hb := evalWPWith_bounds hr
          rcases r with ⟨v, u⟩; dsimp only
          rw [ih (b - u) (by omega) h2]
      | iteP c t f =>
        simp only [evalWPWith]
        have hc : OracleFree c ∨ StackShielded stack := h.elim (fun hp => Or.inl hp.1) Or.inr
        have ht : OracleFree t ∨ StackShielded stack := h.elim (fun hp => Or.inl hp.2.1) Or.inr
        have hf : OracleFree f ∨ StackShielded stack := h.elim (fun hp => Or.inl hp.2.2) Or.inr
        rw [ih b (by omega) hc]
        cases hr : evalWPWith O₂ stack c x b with
        | none => rfl
        | some r =>
          have hb := evalWPWith_bounds hr
          rcases r with ⟨v, u⟩
          cases v
          · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih (b - u) (by omega) hf]
          · simp only [↓reduceIte]; rw [ih (b - u) (by omega) ht]
      | precompT t q =>
        simp only [evalWPWith]
        have hq : OracleFree q ∨ StackShielded stack := h.elim Or.inl Or.inr
        cases ht : evalTrans t x b with
        | none => rfl
        | some r =>
          have hb := evalTrans_bounds ht
          rcases r with ⟨y, u⟩; dsimp only
          rw [ih (b - u) (by omega) hq]
      | querySelf =>
        rcases h with hp | ⟨mh, hmem, hof⟩
        · exact False.elim hp
        · cases stack with
          | nil => simp at hmem
          | cons top rest =>
            rcases top with ⟨M', h'⟩
            simp only [evalWPWith]
            have hnext : OracleFree h' ∨ StackShielded rest := by
              rcases List.mem_cons.mp hmem with rfl | hrest
              · exact Or.inl hof
              · exact Or.inr ⟨mh, hrest, hof⟩
            rw [ih b (by omega) hnext]
      | withOracle c k q body =>
        simp only [evalWPWith]
        have hnext : OracleFree body ∨ StackShielded ((c * (x.length + 1) ^ k, q) :: stack) := by
          rcases h with hq | ⟨mh, hmem, hof⟩
          · exact Or.inr ⟨_, List.mem_cons_self, hq⟩
          · exact Or.inr ⟨mh, List.mem_cons_of_mem _ hmem, hof⟩
        rw [ih b (by omega) hnext]
      | lbOracleHandler codeA spec useOuter =>
        simp only [evalWPWith]
        split_ifs with hle htop hout hlt
        · rcases h with hof | ⟨mh, hmem, hof⟩
          · rw [hof] at hout; cases hout
          · cases stack with
            | nil => simp at hmem
            | cons top rest =>
              rcases top with ⟨M', h'⟩; dsimp only
              have hnext : OracleFree h' ∨ StackShielded rest := by
                rcases List.mem_cons.mp hmem with rfl | hrest
                · exact Or.inl hof
                · exact Or.inr ⟨mh, hrest, hof⟩
              have hge := lbHandlerCost_ge (unpairWord x).1.length (unpairWord x).2.length
              rw [ih (b + 1 - lbHandlerCost (unpairWord x).1.length (unpairWord x).2.length)
                (by omega) hnext]
        · rfl
        · rfl
        · rfl
        · rfl

/-- Oracle independence for `OracleFree` programs under `evalWP`. -/
theorem evalWP_oracleFree_indep {p : WordProg} (hp : OracleFree p) (O₁ O₂ : Lang)
    (x : Word) (b : ℕ) : evalWP p O₁ x b = evalWP p O₂ x b :=
  evalWPWith_oracle_indep (Or.inl hp)

private theorem evalWPWith_lbOracleHandler_eq (O : Lang) (stack : List (ℕ × WordProg))
    (codeA : ℕ) (spec : ChannelSpec) (useOuter : Bool) (x : Word) {B : ℕ}
    (hle : lbHandlerCost (unpairWord x).1.length (unpairWord x).2.length ≤ B) :
    let M := (unpairWord x).1.length
    let q := (unpairWord x).2
    let cost := lbHandlerCost M q.length
    let stM := lbRunWith (fun prog w t => evalWPWith emptyOracle [] prog w t) (decodeProg codeA) M
    let stQ := lbRunWith (fun prog w t => evalWPWith emptyOracle [] prog w t)
      (decodeProg codeA) q.length
    evalWPWith O stack (.lbOracleHandler codeA spec useOuter) x B =
      if stQ.stage == 2 * (stM.stage / 2) then
        if useOuter then
          match stack with
          | [] => some (O q, cost)
          | (M', h') :: rest =>
            match evalWPWith O rest h' (pairWord (unary M') q) (B - cost) with
            | some (v, u') => some (v, cost + u')
            | none => none
        else some (false, cost)
      else if stQ.stage < 2 * (stM.stage / 2) && stQ.stage % 2 == 0 &&
          spec.eval (cm81Channel (stQ.stage / 2)) then
        some (((evalWPWith emptyOracle [] (decodeProg codeA) q M).map Prod.fst).getD false, cost)
      else some (false, cost) := by
  have hge := lbHandlerCost_ge (unpairWord x).1.length (unpairWord x).2.length
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ B)
  have haM := lbRunCap_eq_lbRunWith (cap := k) (runFull := fun prog w t =>
    evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
    (decodeProg codeA) (unpairWord x).1.length (by omega)
  have haQ := lbRunCap_eq_lbRunWith (cap := k) (runFull := fun prog w t =>
    evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
    (decodeProg codeA) (unpairWord x).2.length (by omega)
  simp only [evalWPWith, hle, ↓reduceDIte]
  rw [haM, haQ]

/-- **Master Stack-Composition Soundness Theorem (`evalWPWith_stack_sound`):**
If `evalWPWith B stack body x b = some (ans, used)`, and the handler `h` (with outer oracle `C`
and parameter `M`) computes `B q` in at most `Q` steps for every query `q` of length `≤ bound`
(with `used ≤ bound + 1`), then appending `(M, h)` at the bottom of `stack` reproduces the exact
answer `ans` within `used * (Q + 2)` steps. -/
theorem evalWPWith_stack_sound {B C : Lang} {M Q bound : ℕ} {h : WordProg}
    (hSim : ∀ q : Word, q.length ≤ bound →
      ∃ uq : ℕ, evalWPWith C [] h (pairWord (unary M) q) Q = some (B q, uq))
    {stack : List (ℕ × WordProg)} {body : WordProg} {x : Word} {b used : ℕ} {ans : Bool}
    (heval : evalWPWith B stack body x b = some (ans, used))
    (hub : used ≤ bound + 1) :
    ∃ used' : ℕ, evalWPWith C (stack ++ [(M, h)]) body x (used * (Q + 2)) = some (ans, used') ∧
      used' ≤ used * (Q + 2) := by
  induction b using Nat.strongRecOn generalizing stack body x used ans with
  | ind b ih =>
    cases b with
    | zero => simp [evalWPWith] at heval
    | succ b =>
      have hused_pos : 1 ≤ used := (evalWPWith_bounds heval).1
      cases body with
      | constB v =>
        simp only [evalWPWith, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        refine ⟨1, ?_, by omega⟩
        rw [show 1 * (Q + 2) = (Q + 1) + 1 by omega]; simp [evalWPWith]
      | isEmptyP =>
        simp only [evalWPWith, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        refine ⟨1, ?_, by omega⟩
        rw [show 1 * (Q + 2) = (Q + 1) + 1 by omega]; simp [evalWPWith]
      | headBitP =>
        simp only [evalWPWith, Option.some.injEq, Prod.mk.injEq] at heval
        rcases heval with ⟨rfl, rfl⟩
        refine ⟨1, ?_, by omega⟩
        rw [show 1 * (Q + 2) = (Q + 1) + 1 by omega]; simp [evalWPWith]
      | lenEvenP =>
        simp only [evalWPWith] at heval; split_ifs at heval with hle; cases heval
        refine ⟨x.length + 1, ?_, by nlinarith⟩
        exact evalWPWith_mono (b₁ := x.length + 1) (by simp [evalWPWith]) (by nlinarith)
      | memListP ws =>
        simp only [evalWPWith] at heval; split_ifs at heval with hle; cases heval
        let u := ws.length + x.length + 1
        refine ⟨u, ?_, by dsimp [u]; nlinarith⟩
        exact evalWPWith_mono (b₁ := u)
          (by rw [show u = (ws.length + x.length) + 1 by rfl]; simp [evalWPWith, u])
          (by dsimp [u]; nlinarith)
      | notP q =>
        simp only [evalWPWith] at heval
        cases hq : evalWPWith B stack q x b with
        | none => simp [hq] at heval
        | some r =>
          simp only [hq, Option.some.injEq, Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
          obtain ⟨u', hu', hle'⟩ := ih b (by omega) hq (by omega)
          refine ⟨u' + 1, ?_, by nlinarith⟩
          exact evalWPWith_mono (b₁ := r.2 * (Q + 2) + 1)
            (by simp [evalWPWith, hu']) (by nlinarith)
      | andP p₁ p₂ =>
        simp only [evalWPWith] at heval
        cases h1 : evalWPWith B stack p₁ x b with
        | none => simp [h1] at heval
        | some r₁ =>
          simp only [h1] at heval
          cases h2 : evalWPWith B stack p₂ x (b - r₁.2) with
          | none => simp [h2] at heval
          | some r₂ =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
            obtain ⟨u₁', hu₁', hle₁'⟩ := ih b (by omega) h1 (by omega)
            obtain ⟨u₂', hu₂', hle₂'⟩ := ih (b - r₁.2) (by omega) h2 (by omega)
            let tot := (1 + r₁.2 + r₂.2) * (Q + 2)
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by dsimp [tot]; nlinarith : 1 ≤ tot)
            refine ⟨1 + u₁' + u₂', ?_, by nlinarith⟩
            change evalWPWith C (stack ++ [(M, h)]) (.andP p₁ p₂) x tot = _
            have h1k : r₁.2 * (Q + 2) ≤ k := by dsimp [tot] at hk; nlinarith
            have h2k : u₁' + r₂.2 * (Q + 2) ≤ k := by dsimp [tot] at hk; nlinarith
            rw [hk]; simp only [evalWPWith]
            rw [evalWPWith_mono hu₁' h1k]; dsimp only
            rw [evalWPWith_mono hu₂' (by omega)]
      | orP p₁ p₂ =>
        simp only [evalWPWith] at heval
        cases h1 : evalWPWith B stack p₁ x b with
        | none => simp [h1] at heval
        | some r₁ =>
          simp only [h1] at heval
          cases h2 : evalWPWith B stack p₂ x (b - r₁.2) with
          | none => simp [h2] at heval
          | some r₂ =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
            obtain ⟨u₁', hu₁', hle₁'⟩ := ih b (by omega) h1 (by omega)
            obtain ⟨u₂', hu₂', hle₂'⟩ := ih (b - r₁.2) (by omega) h2 (by omega)
            let tot := (1 + r₁.2 + r₂.2) * (Q + 2)
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by dsimp [tot]; nlinarith : 1 ≤ tot)
            refine ⟨1 + u₁' + u₂', ?_, by nlinarith⟩
            change evalWPWith C (stack ++ [(M, h)]) (.orP p₁ p₂) x tot = _
            have h1k : r₁.2 * (Q + 2) ≤ k := by dsimp [tot] at hk; nlinarith
            have h2k : u₁' + r₂.2 * (Q + 2) ≤ k := by dsimp [tot] at hk; nlinarith
            rw [hk]; simp only [evalWPWith]
            rw [evalWPWith_mono hu₁' h1k]; dsimp only
            rw [evalWPWith_mono hu₂' (by omega)]
      | xorP p₁ p₂ =>
        simp only [evalWPWith] at heval
        cases h1 : evalWPWith B stack p₁ x b with
        | none => simp [h1] at heval
        | some r₁ =>
          simp only [h1] at heval
          cases h2 : evalWPWith B stack p₂ x (b - r₁.2) with
          | none => simp [h2] at heval
          | some r₂ =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
            obtain ⟨u₁', hu₁', hle₁'⟩ := ih b (by omega) h1 (by omega)
            obtain ⟨u₂', hu₂', hle₂'⟩ := ih (b - r₁.2) (by omega) h2 (by omega)
            let tot := (1 + r₁.2 + r₂.2) * (Q + 2)
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by dsimp [tot]; nlinarith : 1 ≤ tot)
            refine ⟨1 + u₁' + u₂', ?_, by nlinarith⟩
            change evalWPWith C (stack ++ [(M, h)]) (.xorP p₁ p₂) x tot = _
            have h1k : r₁.2 * (Q + 2) ≤ k := by dsimp [tot] at hk; nlinarith
            have h2k : u₁' + r₂.2 * (Q + 2) ≤ k := by dsimp [tot] at hk; nlinarith
            rw [hk]; simp only [evalWPWith]
            rw [evalWPWith_mono hu₁' h1k]; dsimp only
            rw [evalWPWith_mono hu₂' (by omega)]
      | iteP c t f =>
        simp only [evalWPWith] at heval
        cases h1 : evalWPWith B stack c x b with
        | none => simp [h1] at heval
        | some r₁ =>
          simp only [h1] at heval
          cases h2 : evalWPWith B stack (if r₁.1 then t else f) x (b - r₁.2) with
          | none => simp [h2] at heval
          | some r₂ =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
            obtain ⟨u₁', hu₁', hle₁'⟩ := ih b (by omega) h1 (by omega)
            obtain ⟨u₂', hu₂', hle₂'⟩ := ih (b - r₁.2) (by omega) h2 (by omega)
            let tot := (1 + r₁.2 + r₂.2) * (Q + 2)
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by dsimp [tot]; nlinarith : 1 ≤ tot)
            refine ⟨1 + u₁' + u₂', ?_, by nlinarith⟩
            change evalWPWith C (stack ++ [(M, h)]) (.iteP c t f) x tot = _
            have h1k : r₁.2 * (Q + 2) ≤ k := by dsimp [tot] at hk; nlinarith
            have h2k : u₁' + r₂.2 * (Q + 2) ≤ k := by dsimp [tot] at hk; nlinarith
            rw [hk]; simp only [evalWPWith]
            rw [evalWPWith_mono hu₁' h1k]; dsimp only
            rw [evalWPWith_mono hu₂' (by omega)]
      | precompT t q =>
        simp only [evalWPWith] at heval
        cases h1 : evalTrans t x b with
        | none => simp [h1] at heval
        | some r₁ =>
          simp only [h1] at heval
          cases h2 : evalWPWith B stack q r₁.1 (b - r₁.2) with
          | none => simp [h2] at heval
          | some r₂ =>
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
            have e1 := evalTrans_exact h1
            obtain ⟨u₂', hu₂', hle₂'⟩ := ih (b - r₁.2) (by omega) h2 (by omega)
            let tot := (1 + r₁.2 + r₂.2) * (Q + 2)
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by dsimp [tot]; nlinarith : 1 ≤ tot)
            refine ⟨1 + r₁.2 + u₂', ?_, by nlinarith⟩
            change evalWPWith C (stack ++ [(M, h)]) (.precompT t q) x tot = _
            have h1k : r₁.2 ≤ k := by dsimp [tot] at hk; nlinarith
            have h2k : r₁.2 + r₂.2 * (Q + 2) ≤ k := by dsimp [tot] at hk; nlinarith
            rw [hk]; simp only [evalWPWith]
            rw [evalTrans_mono e1 h1k]; dsimp only
            rw [evalWPWith_mono hu₂' (by omega)]
      | querySelf =>
        cases stack with
        | nil =>
          simp only [evalWPWith] at heval
          split_ifs at heval with hle; cases heval
          have hxlen : x.length ≤ bound := by omega
          obtain ⟨uq, huq⟩ := hSim x hxlen
          have hqb := evalWPWith_bounds huq
          let tot := (x.length + 1) * (Q + 2)
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by dsimp [tot]; nlinarith : 1 ≤ tot)
          refine ⟨uq + 1, ?_, by nlinarith⟩
          change evalWPWith C [(M, h)] .querySelf x tot = _
          rw [hk]; simp only [evalWPWith]
          rw [evalWPWith_mono huq (by dsimp [tot] at hk; nlinarith)]
        | cons mh rest =>
          rcases mh with ⟨M', h'⟩
          simp only [evalWPWith] at heval
          cases hq : evalWPWith B rest h' (pairWord (unary M') x) b with
          | none => simp [hq] at heval
          | some r =>
            simp only [hq, Option.some.injEq, Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
            obtain ⟨u', hu', hle'⟩ := ih b (by omega) hq (by omega)
            refine ⟨u' + 1, ?_, by nlinarith⟩
            exact evalWPWith_mono (b₁ := r.2 * (Q + 2) + 1)
              (by simp [evalWPWith, hu']) (by nlinarith)
      | withOracle c k q bd =>
        simp only [evalWPWith] at heval
        cases hq : evalWPWith B ((c * (x.length + 1) ^ k, q) :: stack) bd x b with
        | none => simp [hq] at heval
        | some r =>
          simp only [hq, Option.some.injEq, Prod.mk.injEq] at heval; rcases heval with ⟨rfl, rfl⟩
          obtain ⟨u', hu', hle'⟩ := ih b (by omega) hq (by omega)
          refine ⟨u' + 1, ?_, by nlinarith⟩
          have heq : evalWPWith C (stack ++ [(M, h)]) (.withOracle c k q bd) x
              (r.2 * (Q + 2) + 1) = some (r.1, u' + 1) := by
            simp only [evalWPWith]
            simpa only [List.cons_append] using congrArg (fun res => match res with
              | some (v, u) => some (v, u + 1)
              | none => none) hu'
          exact evalWPWith_mono heq (by nlinarith)
      | univNPVerifier =>
        simp only [evalWPWith] at heval
        split_ifs at heval with hle hwl <;> cases heval
        · let cost := (unpairWord (unpairWord (unpairWord x).1).2).2.length + x.length + 2
          refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
          have heq : evalWPWith C (stack ++ [(M, h)]) .univNPVerifier x cost =
              some (((evalWPWith emptyOracle [] (decodeProg (unpairWord (unpairWord x).1).1.length)
                (pairWord (unpairWord (unpairWord (unpairWord x).1).2).1 (unpairWord x).2)
                (unpairWord (unpairWord (unpairWord x).1).2).2.length).map Prod.fst ==
                some true), cost) := by
            rw [show cost = ((unpairWord (unpairWord (unpairWord x).1).2).2.length + x.length + 1)
              + 1 by rfl]
            simp only [evalWPWith, hwl, ↓reduceIte, cost]
            split_ifs <;> first | rfl | omega
          exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
        · let cost := (unpairWord (unpairWord (unpairWord x).1).2).2.length + x.length + 2
          refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
          have heq : evalWPWith C (stack ++ [(M, h)]) .univNPVerifier x cost =
              some (false, cost) := by
            rw [show cost = ((unpairWord (unpairWord (unpairWord x).1).2).2.length + x.length + 1)
              + 1 by rfl]
            simp only [evalWPWith, hwl, ↓reduceIte, cost]
            split_ifs <;> first | rfl | omega
          exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
      | univNPDecider =>
        simp only [evalWPWith] at heval; split_ifs at heval with hle; cases heval
        let cost := (2 ^ ((unpairWord (unpairWord x).2).2.length + 1) + 1) *
          ((unpairWord (unpairWord x).2).2.length + x.length + 2)
        refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
        have hcost_pos : 1 ≤ cost := by
          dsimp [cost]
          have : 1 ≤ 2 ^ ((unpairWord (unpairWord x).2).2.length + 1) + 1 := Nat.succ_pos _
          nlinarith
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hcost_pos
        have heq : evalWPWith C (stack ++ [(M, h)]) .univNPDecider x cost =
            some ((wordsUpTo (unpairWord (unpairWord x).2).2.length).any (fun w =>
              ((evalWPWith emptyOracle [] (decodeProg (unpairWord x).1.length)
                (pairWord (unpairWord (unpairWord x).2).1 w)
                (unpairWord (unpairWord x).2).2.length).map Prod.fst == some true)), cost) := by
          rw [hk]; simp only [evalWPWith]; simp only [← hk, le_refl, ↓reduceDIte, cost]
        exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
      | expDiagP =>
        simp only [evalWPWith] at heval; split_ifs at heval with hle; cases heval
        let cost := 2 ^ x.length + x.length + 2
        refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
        have heq : evalWPWith C (stack ++ [(M, h)]) .expDiagP x cost =
            some (!((evalWPWith emptyOracle [] (decodeProg (Nat.unpair x.length).1) x
              (2 ^ x.length)).map Prod.fst).getD false, cost) := by
          rw [show cost = (2 ^ x.length + x.length + 1) + 1 by rfl]
          simp only [evalWPWith, cost]; split_ifs <;> first | rfl | omega
        exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
      | towerDiagP =>
        simp only [evalWPWith] at heval; split_ifs at heval with hle; cases heval
        let cost := 2 ^ x.length + x.length + 4
        refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
        have heq : evalWPWith C (stack ++ [(M, h)]) .towerDiagP x cost =
            some (!((evalWPWith emptyOracle [] (decodeProg (unpair3 (towerStage x.length)).1)
              (List.replicate (tower (towerStage x.length)) false)
              ((unpair3 (towerStage x.length)).2.1 *
                (tower (towerStage x.length) + 1) ^ (unpair3 (towerStage x.length)).2.2)).map
              Prod.fst).getD false, cost) := by
          rw [show cost = (2 ^ x.length + x.length + 3) + 1 by rfl]
          simp only [evalWPWith, cost]; split_ifs <;> first | rfl | omega
        exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
      | towerMinPairP t₀ t₁ =>
        simp only [evalWPWith] at heval
        cases h0 : evalTrans t₀ x b with
        | none => simp [h0] at heval
        | some r₀ =>
          rcases r₀ with ⟨q₀, u₀⟩
          simp only [h0] at heval
          cases h1 : evalTrans t₁ x (b - u₀) with
          | none => simp [h1] at heval
          | some r₁ =>
            rcases r₁ with ⟨q₁, u₁⟩
            simp only [h1] at heval
            have e0 := evalTrans_exact h0
            have e1 := evalTrans_exact h1
            split_ifs at heval with hs0 hc0 hs1 hc1 hc2 <;> cases heval
            · let cost := 1 + u₀ + u₁ + q₁.length + 2
              refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
              have heq : evalWPWith C (stack ++ [(M, h)]) (.towerMinPairP t₀ t₁) x cost =
                  some (!((evalWPWith emptyOracle [] (decodeProg (unpair3 (towerStage q₀.length)).1)
                    (List.replicate (tower (towerStage q₀.length)) false)
                    ((unpair3 (towerStage q₀.length)).2.1 *
                      (tower (towerStage q₀.length) + 1) ^
                        (unpair3 (towerStage q₀.length)).2.2)).map Prod.fst).getD false,
                    cost) := by
                rw [show cost = (u₀ + u₁ + q₁.length + 2) + 1 by omega]
                simp only [evalWPWith]
                rw [evalTrans_mono e0 (by omega)]; dsimp only
                rw [evalTrans_mono e1 (by omega)]; dsimp only
                simp only [hs0, ↓reduceDIte, show 1 + u₀ + u₁ + q₁.length + 2 ≤
                  u₀ + u₁ + q₁.length + 2 + 1 by omega]
                exact congrArg some (Prod.ext rfl (by omega))
              exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
            · let cost := 1 + u₀ + u₁ + q₀.length + 2
              refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
              have heq : evalWPWith C (stack ++ [(M, h)]) (.towerMinPairP t₀ t₁) x cost =
                  some (((evalWPWith emptyOracle [] (decodeProg (unpair3 (towerStage q₁.length)).1)
                    (List.replicate (tower (towerStage q₁.length)) false)
                    ((unpair3 (towerStage q₁.length)).2.1 *
                      (tower (towerStage q₁.length) + 1) ^
                        (unpair3 (towerStage q₁.length)).2.2)).map Prod.fst).getD false,
                    cost) := by
                rw [show cost = (u₀ + u₁ + q₀.length + 2) + 1 by omega]
                simp only [evalWPWith]
                rw [evalTrans_mono e0 (by omega)]; dsimp only
                rw [evalTrans_mono e1 (by omega)]; dsimp only
                simp only [hs0, hs1, ↓reduceDIte, show 1 + u₀ + u₁ + q₀.length + 2 ≤
                  u₀ + u₁ + q₀.length + 2 + 1 by omega]
                exact congrArg some (Prod.ext rfl (by omega))
              exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
            · let cost := 1 + u₀ + u₁ + 1
              refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
              have heq : evalWPWith C (stack ++ [(M, h)]) (.towerMinPairP t₀ t₁) x cost =
                  some (false, cost) := by
                rw [show cost = (u₀ + u₁ + 1) + 1 by omega]
                simp only [evalWPWith]
                rw [evalTrans_mono e0 (by omega)]; dsimp only
                rw [evalTrans_mono e1 (by omega)]; dsimp only
                simp only [hs0, hs1, ↓reduceDIte, show 1 + u₀ + u₁ + 1 ≤
                  u₀ + u₁ + 1 + 1 by omega, ↓reduceIte]
                exact congrArg some (Prod.ext rfl (by omega))
              exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
      | lbGateP codeA spec =>
        simp only [evalWPWith] at heval; split_ifs at heval with hle; cases heval
        let cost := lbGateCost x.length
        refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
        have hge := lbGateCost_ge x.length
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by dsimp [cost]; omega : 1 ≤ cost)
        have ha1 := lbRunCap_eq_lbRunWith (cap := b) (runFull := fun prog w t =>
          evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
          (decodeProg codeA) x.length (by omega)
        have ha2 := lbRunCap_eq_lbRunWith (cap := k) (runFull := fun prog w t =>
          evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
          (decodeProg codeA) x.length (by dsimp [cost] at hk; omega)
        have heq : evalWPWith C (stack ++ [(M, h)]) (.lbGateP codeA spec) x cost =
            some (((lbRunWith (fun prog w t => evalWPWith emptyOracle [] prog w t)
              (decodeProg codeA) x.length).stage % 2 == 0 &&
              spec.eval (cm81Channel ((lbRunWith (fun prog w t => evalWPWith emptyOracle [] prog w t)
                (decodeProg codeA) x.length).stage / 2))), cost) := by
          rw [hk]; simp only [evalWPWith]; simp only [← hk, le_refl, ↓reduceDIte, cost]; rw [ha2]
        rw [ha1]; exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
      | lbTopChannelInP codeA c k spec =>
        simp only [evalWPWith] at heval; split_ifs at heval with hle; cases heval
        let cost := lbGateCost (c * (x.length + 1) ^ k)
        refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
        have hge := lbGateCost_ge (c * (x.length + 1) ^ k)
        obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (by dsimp [cost]; omega : 1 ≤ cost)
        have ha1 := lbRunCap_eq_lbRunWith (cap := b) (runFull := fun prog w t =>
          evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
          (decodeProg codeA) (c * (x.length + 1) ^ k) (by omega)
        have ha2 := lbRunCap_eq_lbRunWith (cap := k') (runFull := fun prog w t =>
          evalWPWith emptyOracle [] prog w t) (fun _ _ _ _ => rfl)
          (decodeProg codeA) (c * (x.length + 1) ^ k) (by dsimp [cost] at hk'; omega)
        have heq : evalWPWith C (stack ++ [(M, h)]) (.lbTopChannelInP codeA c k spec) x cost =
            some (spec.eval (cm81Channel ((lbRunWith (fun prog w t =>
              evalWPWith emptyOracle [] prog w t) (decodeProg codeA)
                (c * (x.length + 1) ^ k)).stage / 2)), cost) := by
          rw [hk']; simp only [evalWPWith]; simp only [← hk', le_refl, ↓reduceDIte, cost]; rw [ha2]
        rw [ha1]; exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
      | lbOracleHandler codeA spec useOuter =>
        let cost := lbHandlerCost (unpairWord x).1.length (unpairWord x).2.length
        have hge := lbHandlerCost_ge (unpairWord x).1.length (unpairWord x).2.length
        by_cases hle : cost ≤ b + 1
        · rw [evalWPWith_lbOracleHandler_eq B stack codeA spec useOuter x hle] at heval
          split_ifs at heval with htop hout hlt
          · cases stack with
            | nil =>
              cases heval
              have hqlen : (unpairWord x).2.length ≤ bound := by omega
              obtain ⟨uq, huq⟩ := hSim (unpairWord x).2 hqlen
              have hqb := evalWPWith_bounds huq
              have hcost_le : cost ≤ cost * (Q + 2) := by dsimp [cost]; nlinarith
              refine ⟨cost + uq, ?_, by dsimp [cost]; nlinarith⟩
              change evalWPWith C [(M, h)] (.lbOracleHandler codeA spec useOuter) x
                (cost * (Q + 2)) = _
              rw [evalWPWith_lbOracleHandler_eq C [(M, h)] codeA spec useOuter x hcost_le]
              dsimp only; simp only [htop, hout, ↓reduceIte]
              have hrem : cost + Q ≤ cost * (Q + 2) := by dsimp [cost]; nlinarith
              rw [evalWPWith_mono huq (by omega)]
            | cons mh rest =>
              rcases mh with ⟨M', h'⟩
              cases hq : evalWPWith B rest h' (pairWord (unary M') (unpairWord x).2)
                  (b + 1 - cost) with
              | none => simp [hq, cost] at heval
              | some r =>
                simp only [hq, cost, Option.some.injEq, Prod.mk.injEq] at heval
                rcases heval with ⟨rfl, rfl⟩
                obtain ⟨u', hu', hle'⟩ := ih (b + 1 - cost) (by dsimp [cost]; omega) hq (by omega)
                have hcost_le : cost ≤ (cost + r.2) * (Q + 2) := by dsimp [cost]; nlinarith
                refine ⟨cost + u', ?_, by dsimp [cost]; nlinarith⟩
                change evalWPWith C ((M', h') :: (rest ++ [(M, h)]))
                  (.lbOracleHandler codeA spec useOuter) x ((cost + r.2) * (Q + 2)) = _
                rw [evalWPWith_lbOracleHandler_eq C ((M', h') :: (rest ++ [(M, h)]))
                  codeA spec useOuter x hcost_le]
                dsimp only; simp only [htop, hout, ↓reduceIte]
                have hrem : cost + r.2 * (Q + 2) ≤ (cost + r.2) * (Q + 2) := by
                  dsimp [cost]; nlinarith
                rw [evalWPWith_mono hu' (by omega)]
          · cases heval
            refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
            have heq : evalWPWith C (stack ++ [(M, h)]) (.lbOracleHandler codeA spec useOuter)
                x cost = some (false, cost) := by
              rw [evalWPWith_lbOracleHandler_eq C (stack ++ [(M, h)]) codeA spec useOuter x
                (le_refl cost)]
              simp only [htop, hout, Bool.false_eq_true, ↓reduceIte]; rfl
            exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
          · cases heval
            refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
            have heq : evalWPWith C (stack ++ [(M, h)]) (.lbOracleHandler codeA spec useOuter)
                x cost = some (((evalWPWith emptyOracle [] (decodeProg codeA) (unpairWord x).2
                  (unpairWord x).1.length).map Prod.fst).getD false, cost) := by
              rw [evalWPWith_lbOracleHandler_eq C (stack ++ [(M, h)]) codeA spec useOuter x
                (le_refl cost)]
              simp only [htop, hlt, Bool.false_eq_true, ↓reduceIte]; rfl
            exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
          · cases heval
            refine ⟨cost, ?_, by dsimp [cost]; nlinarith⟩
            have heq : evalWPWith C (stack ++ [(M, h)]) (.lbOracleHandler codeA spec useOuter)
                x cost = some (false, cost) := by
              rw [evalWPWith_lbOracleHandler_eq C (stack ++ [(M, h)]) codeA spec useOuter x
                (le_refl cost)]
              simp only [htop, hlt, Bool.false_eq_true, ↓reduceIte]; rfl
            exact evalWPWith_mono heq (by dsimp [cost]; nlinarith)
        · dsimp only [cost] at hle; simp only [evalWPWith, hle, ↓reduceDIte] at heval; cases heval


end PNP.CM81
