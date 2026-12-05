/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orponen–Schöning (1986) Core Model: Clocked Word Programs, Density, and Polynomial Cores

This module establishes the concrete clocked deterministic computation model, polynomial-time
word-function reductions, census density predicates, polynomial complexity cores, and
time-bounded agenda-search primitives for our formalization of:

> Pekka Orponen and Uwe Schöning,
> *"The density and complexity of polynomial cores for intractable sets"*,
> *Information and Control* **70**(1):54–68, July 1986,
> `doi:10.1016/s0019-9958(86)80024-9`.

This formalization complements the core/immunity API in `cslib-frontier@785acc5b`
(`Immune/Core.lean`, `Immune/PolyTimeCore.lean`, `Immune/RecursiveCore.lean`), focusing on
explicit clocked `SubEXP`/`E`/`EXP` recognition bounds, non-sparse `NP`-complete cores under
`P ≠ NP`, and unconditional exponential-density cores for `EXP`-complete sets.

## Contents

1. **Binary Words, Length-Lexicographic Enumeration, and Self-Delimiting Pairing (`Section 1`):**
   - `Word`, `Lang`, `wordsOfLen`, `wordsUpTo`, bijective length-lex encoding
     `wordToNat`/`natToWord`, and self-delimiting pairing `pairWord`/`unpairWord`.
2. **Density Predicates and Growth Bounds (`Section 2`):**
   - `census`, `IsFiniteLang`, `IsInfiniteLang`, `IsSparseDensity`, `IsNonSparse`,
     `IsSuperPolyDense`, `IsExpDense`, integer roots `natRoot`, and exact growth inequalities
     connecting `2 ^ ((log₂(n + 2))² + K)` to `SubEXP` and `E`.
3. **Clocked Polynomial Word Functions and Reductions (`Section 3`):**
   - Concrete finite syntax `WordFn`, exact evaluator `evalFn`, honest step cost `fnCost`,
     polynomial bound theorem `fnCost_poly`, and reductions `PolyManyOneRed`, `PolyOneOneLiRed`,
     `PolyOneOneLiLinRed`.
4. **Clocked Word Programs, Gödel Numbering, and Honest Fuel Semantics (`Section 4`):**
   - Concrete countable syntax `WordProg`, bijective Gödel encoding `encodeWP`/`decodeWP`,
     modular time-bounded execution helpers (`coreSearchExec`, `greedyDiagExec`, `prunedBFSExec`,
     `preimageSearchExec`), and step-counting evaluator `evalSteps`/`evalWP` with exact
     fuel monotonicity (`evalSteps_mono`, `evalWP_mono`).
5. **Complexity Classes and Polynomial Complexity Cores (`Section 5`):**
   - `DecidesIn`, `InDTIME`, `InP`, `InNP`, `InSubEXP`, `InE`, `InEXP`, `InAPT`,
     `ConsistentWith`, `ConsistentInPoly`, `IsPolyCore`, `IsProperPolyCore`, and closure lemmas.
-/

set_option autoImplicit false

namespace PNP.OS86

/-! ## Section 1: Binary Words, Length-Lexicographic Enumeration, and Pairing -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Unary word of `n` `true` bits. -/
def unaryWord (n : Nat) : Word := List.replicate n true

/-- Length of `unaryWord n` is `n`. -/
@[simp] theorem unaryWord_length (n : Nat) : (unaryWord n).length = n :=
  List.length_replicate

/-- Exact list of all binary words of length `n` in lexicographic order. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 =>
    (wordsOfLen n).map (fun w => false :: w) ++ (wordsOfLen n).map (fun w => true :: w)

/-- Number of binary words of length `n` is `2 ^ n`. -/
theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordsOfLen, List.length_append, List.length_map, ih]
    ring

/-- Every word in `wordsOfLen n` has length `n`. -/
theorem mem_wordsOfLen_length {n : Nat} {w : Word} (hw : w ∈ wordsOfLen n) : w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [wordsOfLen, List.mem_singleton] at hw
    subst hw; rfl
  | succ n ih =>
    simp only [wordsOfLen, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih hu]

/-- Membership in `wordsOfLen n` is exact: `w ∈ wordsOfLen n ↔ w.length = n`. -/
theorem mem_wordsOfLen_iff (n : Nat) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  constructor
  · exact mem_wordsOfLen_length
  · intro hlen
    induction n generalizing w with
    | zero =>
      cases w with
      | nil => simp [wordsOfLen]
      | cons _ _ => simp at hlen
    | succ n ih =>
      cases w with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        have hbs := ih bs hlen
        cases b <;> simp [wordsOfLen, hbs]

/-- `wordsOfLen n` has no duplicate entries. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen]
    rw [List.nodup_append]
    refine ⟨List.Pairwise.map (fun w => false :: w) (fun _ _ h ne => h (by injection ne)) ih,
      List.Pairwise.map (fun w => true :: w) (fun _ _ h ne => h (by injection ne)) ih, ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    cases hab

/-- All binary words of length at most `n`, ordered by increasing length. -/
def wordsUpTo : Nat → List Word
  | 0 => wordsOfLen 0
  | n + 1 => wordsUpTo n ++ wordsOfLen (n + 1)

/-- Membership in `wordsUpTo n` is exact: `w ∈ wordsUpTo n ↔ w.length ≤ n`. -/
theorem mem_wordsUpTo_iff (n : Nat) (w : Word) : w ∈ wordsUpTo n ↔ w.length ≤ n := by
  induction n with
  | zero =>
    simp only [wordsUpTo, mem_wordsOfLen_iff, Nat.le_zero]
  | succ n ih =>
    simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]
    omega

/-- `wordsUpTo n` has no duplicate entries. -/
theorem wordsUpTo_nodup (n : Nat) : (wordsUpTo n).Nodup := by
  induction n with
  | zero => exact wordsOfLen_nodup 0
  | succ n ih =>
    simp only [wordsUpTo]
    rw [List.nodup_append]
    refine ⟨ih, wordsOfLen_nodup (n + 1), ?_⟩
    intro a ha b hb hab
    subst hab
    have h1 := (mem_wordsUpTo_iff n a).mp ha
    have h2 := (mem_wordsOfLen_iff (n + 1) a).mp hb
    omega

/-- Exact count of words of length `≤ n`: `(wordsUpTo n).length + 1 = 2 ^ (n + 1)`. -/
theorem wordsUpTo_length_add_one (n : Nat) : (wordsUpTo n).length + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordsUpTo, List.length_append, wordsOfLen_length]
    have h : 2 ^ (n + 2) = 2 ^ (n + 1) + 2 ^ (n + 1) := by ring
    omega

/-- Upper bound `(wordsUpTo n).length ≤ 2 ^ (n + 1)`. -/
theorem wordsUpTo_length_le (n : Nat) : (wordsUpTo n).length ≤ 2 ^ (n + 1) := by
  have h := wordsUpTo_length_add_one n
  omega

/-- Auxiliary rank of a binary word within its fixed length (MSB-first binary value). -/
def wordBitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + wordBitsToNat bs

/-- Rank of a word of length `n` is strictly less than `2 ^ n`. -/
theorem wordBitsToNat_lt (w : Word) : wordBitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordBitsToNat]
  | cons b bs ih =>
    simp only [wordBitsToNat, List.length_cons]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    · simp only [↓reduceIte, one_mul]
      have h : 2 ^ (bs.length + 1) = 2 ^ bs.length + 2 ^ bs.length := by ring
      omega

/-- Bijective length-lexicographic index of a binary word (`"" ↦ 0, "0" ↦ 1, "1" ↦ 2, ...`). -/
def wordToNat (w : Word) : Nat := (2 ^ w.length - 1) + wordBitsToNat w

/-- Decode `n` bits of `r` (MSB-first) into a word of length `n`. -/
def natToWordBits : Nat → Nat → Word
  | 0, _ => []
  | n + 1, r => (r / 2 ^ n % 2 == 1) :: natToWordBits n (r % 2 ^ n)

/-- Length of `natToWordBits n r` is `n`. -/
@[simp] theorem natToWordBits_length (n r : Nat) : (natToWordBits n r).length = n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => simp [natToWordBits, ih]

/-- `wordBitsToNat` is left-inverse to `natToWordBits` for `r < 2 ^ n`. -/
theorem wordBitsToNat_natToWordBits (n r : Nat) (hr : r < 2 ^ n) :
    wordBitsToNat (natToWordBits n r) = r := by
  induction n generalizing r with
  | zero =>
    simp only [Nat.pow_zero] at hr
    simp [natToWordBits, wordBitsToNat]
    omega
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hpos : 0 < 2 ^ n := Nat.pos_of_ne_zero (by positivity)
    have hq_lt : r / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      omega
    have hrem : r % 2 ^ n < 2 ^ n := Nat.mod_lt r hpos
    simp only [natToWordBits, wordBitsToNat, natToWordBits_length, ih (r % 2 ^ n) hrem]
    have hdiv := Nat.div_add_mod r (2 ^ n)
    have hq_cases : ∀ q : Nat, q < 2 → q = 0 ∨ q = 1 := fun q h => by omega
    rcases hq_cases (r / 2 ^ n) hq_lt with hq | hq
    · rw [hq] at hdiv
      simp only [hq, Nat.zero_mod, beq_iff_eq, zero_ne_one, ↓reduceIte, zero_mul, zero_add]
      omega
    · rw [hq] at hdiv
      simp only [hq, Nat.one_mod, beq_self_eq_true, ↓reduceIte, one_mul]
      omega

/-- `natToWordBits` is left-inverse to `wordBitsToNat`. -/
theorem natToWordBits_wordBitsToNat (w : Word) :
    natToWordBits w.length (wordBitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    have hlt := wordBitsToNat_lt bs
    have hpos : 0 < 2 ^ bs.length := Nat.pos_of_ne_zero (by positivity)
    simp only [List.length_cons, wordBitsToNat, natToWordBits]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
      have hd : wordBitsToNat bs / 2 ^ bs.length = 0 := Nat.div_eq_of_lt hlt
      have hm : wordBitsToNat bs % 2 ^ bs.length = wordBitsToNat bs := Nat.mod_eq_of_lt hlt
      simp [hd, hm, ih]
    | true =>
      simp only [↓reduceIte, one_mul]
      have hd : (2 ^ bs.length + wordBitsToNat bs) / 2 ^ bs.length = 1 := by
        rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hlt]
      have hm : (2 ^ bs.length + wordBitsToNat bs) % 2 ^ bs.length = wordBitsToNat bs := by
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
      simp [hd, hm, ih]

/-- Inverse of `wordToNat`: decodes any natural number to its length-lex binary word. -/
def natToWord (k : Nat) : Word :=
  let len := Nat.log 2 (k + 1)
  natToWordBits len (k - (2 ^ len - 1))

/-- Length of `natToWord k` is `Nat.log 2 (k + 1)`. -/
theorem natToWord_length (k : Nat) : (natToWord k).length = Nat.log 2 (k + 1) := by
  simp [natToWord]

/-- `natToWord` is left-inverse to `wordToNat`. -/
theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w := by
  have hlt := wordBitsToNat_lt w
  have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ^ w.length ≤ wordToNat w + 1 := by
    simp only [wordToNat]; omega
  have h2 : wordToNat w + 1 < 2 ^ (w.length + 1) := by
    simp only [wordToNat]
    have hpow : 2 ^ (w.length + 1) = 2 ^ w.length + 2 ^ w.length := by ring
    omega
  have hlog : Nat.log 2 (wordToNat w + 1) = w.length := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr h2)
    · exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h1
  unfold natToWord
  rw [hlog]
  simp only [wordToNat]
  have hsub : 2 ^ w.length - 1 + wordBitsToNat w - (2 ^ w.length - 1) = wordBitsToNat w := by omega
  rw [hsub]
  exact natToWordBits_wordBitsToNat w

/-- `wordToNat` is left-inverse to `natToWord`. -/
theorem wordToNat_natToWord (k : Nat) : wordToNat (natToWord k) = k := by
  set len := Nat.log 2 (k + 1)
  have h1 : 2 ^ len ≤ k + 1 := Nat.pow_log_le_self 2 (by omega)
  have h2 : k + 1 < 2 ^ (len + 1) := Nat.lt_pow_succ_log_self (by omega) (k + 1)
  have hpow : 2 ^ (len + 1) = 2 ^ len + 2 ^ len := by ring
  have hrem : k - (2 ^ len - 1) < 2 ^ len := by omega
  have hge : 2 ^ len - 1 ≤ k := by omega
  change 2 ^ (natToWordBits len (k - (2 ^ len - 1))).length - 1 +
    wordBitsToNat (natToWordBits len (k - (2 ^ len - 1))) = k
  rw [natToWordBits_length, wordBitsToNat_natToWordBits len (k - (2 ^ len - 1)) hrem]
  omega

/-- `wordToNat w` is strictly below `2 ^ (w.length + 1) - 1`. -/
theorem wordToNat_lt_pow (w : Word) : wordToNat w < 2 ^ (w.length + 1) := by
  have hlt := wordBitsToNat_lt w
  have hpow : 2 ^ (w.length + 1) = 2 ^ w.length + 2 ^ w.length := by ring
  simp only [wordToNat]; omega

/-- Shorter words have strictly smaller `wordToNat` indices. -/
theorem wordToNat_lt_of_length_lt {u v : Word} (h : u.length < v.length) :
    wordToNat u < wordToNat v := by
  have h1 := wordToNat_lt_pow u
  have h2 : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by omega) h
  have h3 : 1 ≤ 2 ^ v.length := Nat.one_le_pow _ _ (by omega)
  simp only [wordToNat] at h1 ⊢
  have hlt := wordBitsToNat_lt u
  have hpow : 2 ^ (u.length + 1) = 2 ^ u.length + 2 ^ u.length := by ring
  omega

/-- If `k ≤ wordToNat w`, then `(natToWord k).length ≤ w.length`. -/
theorem natToWord_length_le_of_le {k : Nat} {w : Word} (hk : k ≤ wordToNat w) :
    (natToWord k).length ≤ w.length := by
  by_contra h
  push Not at h
  have hlt := wordToNat_lt_of_length_lt h
  rw [wordToNat_natToWord] at hlt
  omega

/-- Bit-doubling encoder: `false ↦ [false, false]`, `true ↦ [true, true]`. -/
def doubleBits : Word → Word
  | [] => []
  | b :: bs => b :: b :: doubleBits bs

/-- Length of `doubleBits w` is `2 * w.length`. -/
@[simp] theorem doubleBits_length (w : Word) : (doubleBits w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ih]; omega

/-- Self-delimiting binary pairing `pairWord u v := doubleBits u ++ [false, true] ++ v`. -/
def pairWord (u v : Word) : Word := doubleBits u ++ [false, true] ++ v

/-- Length of `pairWord u v` is `2 * u.length + v.length + 2`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + v.length + 2 := by
  simp [pairWord]; omega

/-- Decoder for `pairWord`: scans doubled bits until the unique `[false, true]` delimiter. -/
def unpairWordAux : Word → Word → Option (Word × Word)
  | acc, false :: false :: rest => unpairWordAux (false :: acc) rest
  | acc, true :: true :: rest => unpairWordAux (true :: acc) rest
  | acc, false :: true :: rest => some (acc.reverse, rest)
  | _, _ => none

/-- Exact inverse of `pairWord`. -/
def unpairWord (w : Word) : Option (Word × Word) := unpairWordAux [] w

private theorem unpairWordAux_doubleBits (acc u v : Word) :
    unpairWordAux acc (doubleBits u ++ [false, true] ++ v) = some (acc.reverse ++ u, v) := by
  induction u generalizing acc with
  | nil =>
    simp [doubleBits, unpairWordAux]
  | cons b bs ih =>
    cases b
    · simpa [doubleBits, unpairWordAux, List.append_assoc] using ih (false :: acc)
    · simpa [doubleBits, unpairWordAux, List.append_assoc] using ih (true :: acc)

/-- `unpairWord` is a left inverse of `pairWord`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) : unpairWord (pairWord u v) = some (u, v) := by
  simpa [unpairWord, pairWord] using unpairWordAux_doubleBits [] u v

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_injective {u₁ v₁ u₂ v₂ : Word}
    (h : pairWord u₁ v₁ = pairWord u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have h' := congrArg unpairWord h
  simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at h'
  exact h'

/-- Encodes a natural number as a binary word via `natToWord`. -/
def encodeNatWord (n : Nat) : Word := natToWord n

/-- Decodes a binary word to a natural number via `wordToNat`. -/
def decodeNatWord (w : Word) : Nat := wordToNat w

/-- `decodeNatWord` is left-inverse to `encodeNatWord`. -/
@[simp] theorem decodeNatWord_encodeNatWord (n : Nat) : decodeNatWord (encodeNatWord n) = n :=
  wordToNat_natToWord n

/-- Encodes a 4-tuple of binary words using nested `pairWord`. -/
def pair4Word (a b c d : Word) : Word :=
  pairWord a (pairWord b (pairWord c d))

/-- Decodes a 4-tuple of binary words from `pair4Word`. -/
def unpair4Word (w : Word) : Option (Word × Word × Word × Word) :=
  match unpairWord w with
  | none => none
  | some (a, r1) =>
    match unpairWord r1 with
    | none => none
    | some (b, r2) =>
      match unpairWord r2 with
      | none => none
      | some (c, d) => some (a, b, c, d)

/-- `unpair4Word` is left-inverse to `pair4Word`. -/
@[simp] theorem unpair4Word_pair4Word (a b c d : Word) :
    unpair4Word (pair4Word a b c d) = some (a, b, c, d) := by
  simp [unpair4Word, pair4Word]

/-- Encodes a triple of binary words using nested `pairWord`. -/
def pair3Word (a b c : Word) : Word := pairWord a (pairWord b c)

/-- Decodes a triple of binary words from `pair3Word`. -/
def unpair3Word (w : Word) : Option (Word × Word × Word) :=
  match unpairWord w with
  | none => none
  | some (a, r1) =>
    match unpairWord r1 with
    | none => none
    | some (b, c) => some (a, b, c)

/-- `unpair3Word` is left-inverse to `pair3Word`. -/
@[simp] theorem unpair3Word_pair3Word (a b c : Word) :
    unpair3Word (pair3Word a b c) = some (a, b, c) := by
  simp [unpair3Word, pair3Word]

/-! ## Section 2: Density Predicates and Exact Growth Inequalities -/

/-- Exact census of a language `S` up to length `n`: `|S ∩ {0, 1}^{≤ n}|`. -/
def census (S : Lang) (n : Nat) : Nat := ((wordsUpTo n).filter S).length

/-- Exact census of `S` at exact length `n`: `|S ∩ {0, 1}^n|`. -/
def censusAt (S : Lang) (n : Nat) : Nat := ((wordsOfLen n).filter S).length

/-- Census up to `n` is at least census at `n`. -/
theorem censusAt_le_census (S : Lang) (n : Nat) : censusAt S n ≤ census S n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    simp only [census, censusAt, wordsUpTo, List.filter_append, List.length_append]
    omega

/-- Census is monotonically non-decreasing in `n`. -/
theorem census_mono (S : Lang) {m n : Nat} (h : m ≤ n) : census S m ≤ census S n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    simp only [census, wordsUpTo, List.filter_append, List.length_append] at ih ⊢
    omega

/-- Pointwise subset implies census inequality. -/
theorem census_le_of_subset {S T : Lang} (h : ∀ w, S w = true → T w = true) (n : Nat) :
    census S n ≤ census T n := by
  have hgen : ∀ l : List Word, (l.filter S).length ≤ (l.filter T).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter]
      cases hSx : S x
      · cases T x <;> simp <;> omega
      · have hTx := h x hSx
        simp [hTx]; omega
  exact hgen (wordsUpTo n)

/-- Union bound on census: `census (S ∪ T) n ≤ census S n + census T n`. -/
theorem census_or_le (S T : Lang) (n : Nat) :
    census (fun w => S w || T w) n ≤ census S n + census T n := by
  have hgen : ∀ l : List Word,
      (l.filter (fun w => S w || T w)).length ≤ (l.filter S).length + (l.filter T).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter]
      cases S x <;> cases T x <;> simp <;> omega
  exact hgen (wordsUpTo n)

/-- Every word `w` with `|w| ≤ n` and `S w = true` contributes at least `1` to `census S n`. -/
theorem census_pos_of_mem {S : Lang} {w : Word} {n : Nat} (hw : w.length ≤ n) (hS : S w = true) :
    1 ≤ census S n := by
  have hmem : w ∈ (wordsUpTo n).filter S := List.mem_filter.mpr ⟨(mem_wordsUpTo_iff n w).mpr hw, hS⟩
  exact List.length_pos_of_mem hmem

/-- A language is finite if it rejects all sufficiently long words. -/
def IsFiniteLang (S : Lang) : Prop := ∃ N : Nat, ∀ x : Word, N ≤ x.length → S x = false

/-- A language is infinite if it is not finite. -/
def IsInfiniteLang (S : Lang) : Prop := ¬ IsFiniteLang S

/-- Characterization of `IsInfiniteLang`: arbitrarily long accepted words exist. -/
theorem isInfiniteLang_iff (S : Lang) :
    IsInfiniteLang S ↔ ∀ N : Nat, ∃ x : Word, N ≤ x.length ∧ S x = true := by
  unfold IsInfiniteLang IsFiniteLang
  constructor
  · intro hinf N
    by_contra h
    push Not at h
    apply hinf
    refine ⟨N, fun x hx => ?_⟩
    cases hSx : S x
    · rfl
    · exfalso; exact h x hx hSx
  · intro hall ⟨N, hN⟩
    obtain ⟨x, hx, hSx⟩ := hall N
    rw [hN x hx] at hSx
    exact Bool.noConfusion hSx

/-- A finite language has bounded census: `census S n ≤ 2 ^ (N + 1)`. -/
theorem census_le_of_finite {S : Lang} {N : Nat} (hN : ∀ x, N ≤ x.length → S x = false) (n : Nat) :
    census S n ≤ 2 ^ (N + 1) := by
  have hleN : census S n ≤ census S N := by
    by_cases h : n ≤ N
    · exact census_mono S h
    · have hge : N ≤ n := by omega
      clear h
      induction n, hge using Nat.le_induction with
      | base => exact le_rfl
      | succ m hm ih =>
        have hempty : (wordsOfLen (m + 1)).filter S = [] := by
          rw [List.filter_eq_nil_iff]
          intro w hw
          have hlen := mem_wordsOfLen_length hw
          rw [hN w (by omega)]
          exact Bool.false_ne_true
        simp only [census, wordsUpTo, List.filter_append, hempty, List.append_nil]
        exact ih
  have hlen : census S N ≤ (wordsUpTo N).length := List.length_filter_le S (wordsUpTo N)
  exact le_trans hleN (le_trans hlen (wordsUpTo_length_le N))

/-- If `S` is infinite, then its census is unbounded (`∀ M, ∃ n, M ≤ census S n`). -/
theorem census_unbounded_of_infinite {S : Lang} (hinf : IsInfiniteLang S) (M : Nat) :
    ∃ n : Nat, M ≤ census S n := by
  induction M with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ M ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨x, hx, hSx⟩ := (isInfiniteLang_iff S).mp hinf (n + 1)
    refine ⟨x.length, ?_⟩
    have hpred : n ≤ x.length - 1 := by omega
    have hmon : census S n ≤ census S (x.length - 1) := census_mono S hpred
    have hxlen : x.length = (x.length - 1) + 1 := by omega
    have hmem : x ∈ (wordsOfLen ((x.length - 1) + 1)).filter S :=
      List.mem_filter.mpr ⟨(mem_wordsOfLen_iff _ x).mpr hxlen, hSx⟩
    have hpos : 1 ≤ ((wordsOfLen ((x.length - 1) + 1)).filter S).length :=
      List.length_pos_of_mem hmem
    have hsplit : census S x.length =
        census S (x.length - 1) + ((wordsOfLen ((x.length - 1) + 1)).filter S).length := by
      conv_lhs => rw [hxlen]
      simp [census, wordsUpTo, List.filter_append, List.length_append]
    omega

/-- A language is sparse if its census is polynomially bounded: `∃ d, ∀ n, census S n ≤ (n+2)^d`. -/
def IsSparseDensity (S : Lang) : Prop := ∃ d : Nat, ∀ n : Nat, census S n ≤ (n + 2) ^ d

/-- A language is non-sparse if its census exceeds every polynomial on infinitely many lengths. -/
def IsNonSparse (S : Lang) : Prop := ¬ IsSparseDensity S

/-- Equivalent characterization of `IsNonSparse`. -/
theorem isNonSparse_iff (S : Lang) :
    IsNonSparse S ↔ ∀ d : Nat, ∃ n : Nat, (n + 2) ^ d < census S n := by
  unfold IsNonSparse IsSparseDensity
  push Not
  rfl

/-- A language is super-polynomially dense on all sufficiently large lengths. -/
def IsSuperPolyDense (S : Lang) : Prop :=
  ∀ d : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → (n + 2) ^ d < census S n

/-- A language has exponential density (`≥ 2^{n / c}` on infinitely many lengths). -/
def IsExpDense (S : Lang) : Prop :=
  ∃ c : Nat, 1 ≤ c ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ 2 ^ (n / c) ≤ census S n

/-- Every finite language is sparse. -/
theorem isSparseDensity_of_finite {S : Lang} (hf : IsFiniteLang S) : IsSparseDensity S := by
  obtain ⟨N, hN⟩ := hf
  refine ⟨N + 1, fun n => ?_⟩
  have hc := census_le_of_finite hN n
  have hpow : 2 ^ (N + 1) ≤ (n + 2) ^ (N + 1) := Nat.pow_le_pow_left (by omega) _
  exact le_trans hc hpow

/-- Every non-sparse language is infinite. -/
theorem isInfiniteLang_of_nonSparse {S : Lang} (hns : IsNonSparse S) : IsInfiniteLang S :=
  fun hf => hns (isSparseDensity_of_finite hf)

/-- Every subset of a sparse language is sparse. -/
theorem isSparseDensity_of_subset {S T : Lang} (hsub : ∀ x, S x = true → T x = true)
    (hT : IsSparseDensity T) : IsSparseDensity S := by
  obtain ⟨d, hd⟩ := hT
  exact ⟨d, fun n => le_trans (census_le_of_subset hsub n) (hd n)⟩

/-- The union of two sparse languages is sparse. -/
theorem isSparseDensity_or {S T : Lang} (hS : IsSparseDensity S) (hT : IsSparseDensity T) :
    IsSparseDensity (fun w => S w || T w) := by
  obtain ⟨d₁, hd₁⟩ := hS
  obtain ⟨d₂, hd₂⟩ := hT
  refine ⟨max d₁ d₂ + 1, fun n => ?_⟩
  have h1 : census S n ≤ (n + 2) ^ max d₁ d₂ :=
    le_trans (hd₁ n) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have h2 : census T n ≤ (n + 2) ^ max d₁ d₂ :=
    le_trans (hd₂ n) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hor := census_or_le S T n
  have hpow : 2 * (n + 2) ^ max d₁ d₂ ≤ (n + 2) ^ (max d₁ d₂ + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- Exponential growth dominates every polynomial: `∀ d, ∃ N, ∀ m ≥ N, (m + 2) ^ d < 2 ^ m`. -/
theorem pow_lt_two_pow_eventually (d : Nat) :
    ∃ N : Nat, ∀ m : Nat, N ≤ m → (m + 2) ^ d < 2 ^ m := by
  induction d with
  | zero =>
    refine ⟨1, fun m hm => ?_⟩
    simp only [Nat.pow_zero]
    have h : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  | succ d ih =>
    -- Prove stronger helper via `(m + 2) ≤ 2 ^ (m / 2)` for large `m`, or direct step:
    -- Even simpler: prove `∀ k, ∃ N, ∀ m ≥ N, (m + 2) ^ (d + 1) < 2 ^ m` by checking `m = 2 * k`.
    -- We use `∀ a, (a + 2) ≤ 2 ^ a` and scaling: for `m ≥ 2 * N + 8`, `(m + 2) < 2 ^ (m / (d + 2))`?
    -- Direct elementary induction on `m` using `(m + 3)^D ≤ 2 * (m + 2)^D` once `m + 2 ≥ 2 * D`:
    have hstep : ∀ D M : Nat, (∀ k ≤ D, (M + 2) ^ k < 2 ^ M) →
        2 * (D + 1) ≤ M + 2 →
        ∀ m : Nat, M ≤ m → (m + 2) ^ D < 2 ^ m := by
      intro D M hbase hM m hm
      induction m, hm using Nat.le_induction with
      | base => exact hbase D le_rfl
      | succ m hm ih_m =>
        -- Suffices `(m + 3) ^ D ≤ 2 * (m + 2) ^ D` since `2 * (m + 2) ^ D < 2 * 2 ^ m = 2 ^ (m + 1)`.
        have hratio : (m + 3) ^ D ≤ 2 * (m + 2) ^ D := by
          -- By induction on `k ≤ D`: `(m + 3)^k * (m + 2) ≤ ((m + 2) + k) * (m + 2)^k`?
          -- Even cleaner: `(m + 2) ^ D * (m + 2 - D) ...` or prove for all `k ≤ D`:
          -- `(m + 3) ^ k * (M + 2 - k) ≤ (M + 2) * (m + 2) ^ k`?
          -- Better: prove `∀ k ≤ D, (m + 3) ^ k * (2 * (D + 1) - k) ≤ 2 * (D + 1) * (m + 2) ^ k`!
          have hkey : ∀ k ≤ D,
              (m + 3) ^ k * (2 * (D + 1) - k) ≤ 2 * (D + 1) * (m + 2) ^ k := by
            intro k hk
            induction k with
            | zero => simp
            | succ k ihk =>
              have ih' := ihk (by omega)
              -- Need: `(m + 3)^(k+1) * (2*(D+1) - (k+1)) ≤ 2*(D+1) * (m + 2)^(k+1)`
              -- Note: `(m + 3) * (2*(D+1) - k - 1) ≤ (m + 2) * (2*(D+1) - k)` since `2*(D+1) - k - 1 ≤ m + 2`!
              have hmul : (m + 3) * (2 * (D + 1) - (k + 1)) ≤ (m + 2) * (2 * (D + 1) - k) := by
                have h1 : 2 * (D + 1) - k = (2 * (D + 1) - (k + 1)) + 1 := by omega
                rw [h1]
                have hle : 2 * (D + 1) - (k + 1) ≤ m + 2 := by omega
                nlinarith
              calc (m + 3) ^ (k + 1) * (2 * (D + 1) - (k + 1))
                  = (m + 3) ^ k * ((m + 3) * (2 * (D + 1) - (k + 1))) := by ring
                _ ≤ (m + 3) ^ k * ((m + 2) * (2 * (D + 1) - k)) := Nat.mul_le_mul_left _ hmul
                _ = (m + 2) * ((m + 3) ^ k * (2 * (D + 1) - k)) := by ring
                _ ≤ (m + 2) * (2 * (D + 1) * (m + 2) ^ k) := Nat.mul_le_mul_left _ ih'
                _ = 2 * (D + 1) * (m + 2) ^ (k + 1) := by ring
          have hD := hkey D le_rfl
          have hlow : D + 1 ≤ 2 * (D + 1) - D := by omega
          have hmul2 : (m + 3) ^ D * (D + 1) ≤ 2 * (D + 1) * (m + 2) ^ D :=
            le_trans (Nat.mul_le_mul_left _ hlow) hD
          have hpos : 0 < D + 1 := by omega
          exact Nat.le_of_mul_le_mul_left (by linarith : (D + 1) * (m + 3) ^ D ≤ (D + 1) * (2 * (m + 2) ^ D)) hpos
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        have hadd : m + 1 + 2 = m + 3 := by omega
        rw [hadd]
        omega
    have hquad : ∀ k : Nat, (k + 4) * (k + 1) < 2 ^ (k + 3) := by
      intro k
      induction k with
      | zero => decide
      | succ k ihk =>
        cases k with
        | zero => decide
        | succ k =>
          have hpow : 2 ^ (k + 1 + 1 + 3) = 2 * 2 ^ (k + 1 + 3) := by ring
          nlinarith
    let M := 2 ^ (d + 3)
    refine ⟨M, hstep (d + 1) M (fun k hk => ?_) ?_⟩
    · have hM2 : M + 2 ≤ 2 ^ (d + 4) := by
        have hpow : 2 ^ (d + 4) = 2 * 2 ^ (d + 3) := by ring
        have hge : 2 ≤ 2 ^ (d + 3) := by
          have : 2 ^ 1 ≤ 2 ^ (d + 3) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        change 2 ^ (d + 3) + 2 ≤ 2 ^ (d + 4)
        omega
      have hMpos : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
      have hp1 : (M + 2) ^ k ≤ (M + 2) ^ (d + 1) :=
        Nat.pow_le_pow_right (by omega : 1 ≤ M + 2) hk
      have hp2 : (M + 2) ^ (d + 1) ≤ (2 ^ (d + 4)) ^ (d + 1) := Nat.pow_le_pow_left hM2 _
      have hp3 : (2 ^ (d + 4)) ^ (d + 1) = 2 ^ ((d + 4) * (d + 1)) := (Nat.pow_mul 2 _ _).symm
      have hp4 : 2 ^ ((d + 4) * (d + 1)) < 2 ^ M :=
        Nat.pow_lt_pow_right (by omega) (hquad d)
      omega
    · have hge : 2 * (d + 2) ≤ 2 ^ (d + 3) := by
        have hq := hquad d
        nlinarith
      change 2 * (d + 1 + 1) ≤ 2 ^ (d + 3) + 2
      omega

/-- Every exponentially dense language is non-sparse. -/
theorem isNonSparse_of_expDense {S : Lang} (hexp : IsExpDense S) : IsNonSparse S := by
  rw [isNonSparse_iff]
  obtain ⟨c, hc, hinf⟩ := hexp
  intro d
  -- Need `n` with `(n + 2) ^ d < 2 ^ (n / c)`.
  -- Write `m = n / c`, so `n + 2 ≤ c * (m + 1) + 2 ≤ (c + 2) * (m + 2) ≤ (m + 2) ^ (c + 2)` for `m ≥ c`.
  obtain ⟨M, hM⟩ := pow_lt_two_pow_eventually (d * (c + 2))
  obtain ⟨n, hn, hcen⟩ := hinf (c * max M (c + 2))
  have hm_ge : max M (c + 2) ≤ n / c := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    rw [Nat.mul_comm]
    exact hn
  have hmM : M ≤ n / c := le_trans (le_max_left _ _) hm_ge
  have hmc : c + 2 ≤ n / c := le_trans (le_max_right _ _) hm_ge
  have hn_le : n + 2 ≤ (n / c + 2) ^ (c + 2) := by
    have hdiv := Nat.div_add_mod n c
    have hmod : n % c < c := Nat.mod_lt n (by omega)
    have hlin : n + 2 ≤ (n / c + 2) * (n / c + 2) := by nlinarith
    have hpow2 : (n / c + 2) ^ 2 ≤ (n / c + 2) ^ (c + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hpoly : (n + 2) ^ d ≤ (n / c + 2) ^ (d * (c + 2)) := by
    calc (n + 2) ^ d ≤ ((n / c + 2) ^ (c + 2)) ^ d := Nat.pow_le_pow_left hn_le d
      _ = (n / c + 2) ^ ((c + 2) * d) := (Nat.pow_mul _ _ _).symm
      _ = (n / c + 2) ^ (d * (c + 2)) := by rw [Nat.mul_comm]
  have hlt := hM (n / c) hmM
  exact ⟨n, lt_of_le_of_lt hpoly (lt_of_lt_of_le hlt hcen)⟩

/-- Exact `k`-th integer root `⌊n^{1/k}⌋`, computed by bounded search. -/
def natRootAux (k n : Nat) : Nat → Nat
  | 0 => 0
  | fuel + 1 => if (fuel + 1) ^ k ≤ n then fuel + 1 else natRootAux k n fuel

/-- Exact `k`-th integer root of `n` (returns `0` when `k = 0`). -/
def natRoot (k n : Nat) : Nat :=
  if k = 0 then 0 else natRootAux k n n

private theorem natRootAux_spec (k n fuel : Nat) (hk : 1 ≤ k) :
    (natRootAux k n fuel) ^ k ≤ n ∧ ∀ m ≤ fuel, m ^ k ≤ n → m ≤ natRootAux k n fuel := by
  induction fuel with
  | zero =>
    refine ⟨?_, fun m hm _ => by omega⟩
    simp [natRootAux, Nat.zero_pow (by omega : 0 < k)]
  | succ fuel ih =>
    simp only [natRootAux]
    split_ifs with h
    · exact ⟨h, fun m hm _ => hm⟩
    · refine ⟨ih.1, fun m hm hmk => ?_⟩
      by_cases heq : m = fuel + 1
      · subst heq; exact absurd hmk h
      · exact ih.2 m (by omega) hmk

/-- Lower bound for `natRoot`: `m ^ k ≤ n → m ≤ natRoot k n` when `1 ≤ k`. -/
theorem le_natRoot_of_pow_le {k n m : Nat} (hk : 1 ≤ k) (h : m ^ k ≤ n) :
    m ≤ natRoot k n := by
  have hne : k ≠ 0 := by omega
  simp only [natRoot, hne, ite_false]
  have hm_le : m ≤ n := by
    have h1 : m ^ 1 ≤ m ^ k := by
      cases m with
      | zero => simp [Nat.zero_pow (by omega : 0 < k)]
      | succ m => exact Nat.pow_le_pow_right (by omega) hk
    simpa using le_trans h1 h
  exact (natRootAux_spec k n n hk).2 m hm_le h

/-- Elementary quadratic-vs-exponential bound: `(L + 1) * L ≤ 2 ^ L + 16` for all `L`. -/
theorem mul_succ_le_two_pow_add (L : Nat) : (L + 1) * L ≤ 2 ^ L + 16 := by
  have hbase : ∀ k, 5 ≤ k → (k + 1) * k ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ihk =>
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      have hlin : 2 * (k + 1) ≤ (k + 1) * k := by nlinarith
      nlinarith
  match L with
  | 0 | 1 | 2 | 3 | 4 => decide
  | k + 5 =>
    have h := hbase (k + 5) (by omega)
    omega

/-- Elementary polynomial-log bound: `(L + 1) * (L / 4 + 4) ≤ L ^ 2 + 20` for all `L`. -/
theorem quadLog_exp_bound (L : Nat) : (L + 1) * (L / 4 + 4) ≤ L ^ 2 + 20 := by
  match L with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | k + 8 =>
    have hq : 4 * ((k + 8) / 4) ≤ k + 8 := Nat.mul_div_le (k + 8) 4
    nlinarith

/-- For any fixed `K` and root degree `d ≥ 1`, `(log₂(n+2))^2 + K ≤ natRoot d n` eventually. -/
theorem quadLog_le_natRoot_eventually (d K : Nat) (hd : 1 ≤ d) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → (Nat.log 2 (n + 2)) ^ 2 + K ≤ natRoot d n := by
  -- Suffices `((L^2 + K)) ^ d ≤ n` where `L = Nat.log 2 (n + 2)`.
  -- Since `2^L ≤ n + 2`, for `L ≥ 2` we have `2^(L - 1) ≤ n`.
  -- And `(L^2 + K) ^ d ≤ ((L + K + 2)^2)^d = (L + K + 2)^(2*d)`!
  obtain ⟨M, hM⟩ := pow_lt_two_pow_eventually (2 * d)
  set L0 := max (M + K + 2) (K + 4)
  refine ⟨2 ^ L0, fun n hn => ?_⟩
  set L := Nat.log 2 (n + 2)
  have hL_ge : L0 ≤ L := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  have hpowL : 2 ^ L ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have hL_ge2 : 2 ≤ L := by omega
  have hhalf : 2 ^ (L - 1) ≤ n := by
    have hsplit : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
      have : L = (L - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    have hge2 : 2 ≤ 2 ^ (L - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega
  apply le_natRoot_of_pow_le hd
  have hbase : L ^ 2 + K ≤ ((L - 1) + 2) ^ 2 := by
    have hL1 : (L - 1) + 2 = L + 1 := by omega
    rw [hL1]
    have hK : K ≤ 2 * L := by omega
    nlinarith
  have hpow1 : (L ^ 2 + K) ^ d ≤ (((L - 1) + 2) ^ 2) ^ d := Nat.pow_le_pow_left hbase d
  have hpow2 : (((L - 1) + 2) ^ 2) ^ d = ((L - 1) + 2) ^ (2 * d) := (Nat.pow_mul _ _ _).symm
  have hlt := hM (L - 1) (by omega)
  omega

/-- Consequence: `2 ^ ((log₂(n+2))² + K)` is bounded by `C * 2 ^ (natRoot d n) + C` for all `n`. -/
theorem quadLog_le_subExp (d K : Nat) (hd : 1 ≤ d) :
    ∃ C : Nat, ∀ n : Nat, 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + K) ≤ C * 2 ^ (natRoot d n) + C := by
  obtain ⟨N, hN⟩ := quadLog_le_natRoot_eventually d K hd
  refine ⟨2 ^ ((Nat.log 2 (N + 2)) ^ 2 + K) + 1, fun n => ?_⟩
  by_cases hn : N ≤ n
  · have hle := hN n hn
    have hp : 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + K) ≤ 2 ^ (natRoot d n) :=
      Nat.pow_le_pow_right (by omega) hle
    have h1 : 1 ≤ 2 ^ ((Nat.log 2 (N + 2)) ^ 2 + K) + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have h2 : 1 * 2 ^ (natRoot d n) ≤ (2 ^ ((Nat.log 2 (N + 2)) ^ 2 + K) + 1) * 2 ^ (natRoot d n) :=
      Nat.mul_le_mul_right _ h1
    omega
  · have hlog : Nat.log 2 (n + 2) ≤ Nat.log 2 (N + 2) := Nat.log_mono_right (by omega)
    have hsq : (Nat.log 2 (n + 2)) ^ 2 + K ≤ (Nat.log 2 (N + 2)) ^ 2 + K := by nlinarith
    have hp : 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + K) ≤ 2 ^ ((Nat.log 2 (N + 2)) ^ 2 + K) :=
      Nat.pow_le_pow_right (by omega) hsq
    omega

/-! ## Section 3: Concrete Clocked Polynomial Word Functions and Reductions -/

/-- Concrete countable syntax of polynomial-time deterministic word transformations. -/
inductive WordFn : Type
  | id : WordFn
  | const (w : Word) : WordFn
  | appendBit (b : Bool) (f : WordFn) : WordFn
  | concat (f g : WordFn) : WordFn
  | pair (f g : WordFn) : WordFn
  | fst (f : WordFn) : WordFn
  | snd (f : WordFn) : WordFn
  | unaryPoly (k : Nat) : WordFn
  | unaryLin (c d : Nat) : WordFn
  | comp (f g : WordFn) : WordFn
  deriving DecidableEq, Repr

/-- Exact output word computed by a `WordFn` on input `x`. -/
def evalFn : WordFn → Word → Word
  | .id, x => x
  | .const w, _ => w
  | .appendBit b f, x => evalFn f x ++ [b]
  | .concat f g, x => evalFn f x ++ evalFn g x
  | .pair f g, x => pairWord (evalFn f x) (evalFn g x)
  | .fst f, x => match unpairWord (evalFn f x) with | some (u, _) => u | none => []
  | .snd f, x => match unpairWord (evalFn f x) with | some (_, v) => v | none => []
  | .unaryPoly k, x => unaryWord ((x.length + 2) ^ k)
  | .unaryLin c d, x => unaryWord (c * x.length + d)
  | .comp f g, x => evalFn f (evalFn g x)

/-- Honest step cost charged by evaluating `f : WordFn` on input `x`. -/
def fnCost : WordFn → Word → Nat
  | .id, x => x.length + 1
  | .const w, _ => w.length + 1
  | .appendBit _ f, x => fnCost f x + (evalFn f x).length + 2
  | .concat f g, x => fnCost f x + fnCost g x + (evalFn f x).length + (evalFn g x).length + 1
  | .pair f g, x => fnCost f x + fnCost g x + 2 * (evalFn f x).length + (evalFn g x).length + 3
  | .fst f, x => fnCost f x + (evalFn f x).length + 1
  | .snd f, x => fnCost f x + (evalFn f x).length + 1
  | .unaryPoly k, x => (x.length + 2) ^ k + 1
  | .unaryLin c d, x => c * x.length + d + 1
  | .comp f g, x => fnCost g x + fnCost f (evalFn g x) + 1

/-- Every `WordFn` charges at least `1` step. -/
theorem fnCost_pos (f : WordFn) (x : Word) : 1 ≤ fnCost f x := by
  cases f <;> simp [fnCost]

/-- Output length of `evalFn f x` is bounded by `fnCost f x`. -/
theorem evalFn_length_le_fnCost (f : WordFn) (x : Word) :
    (evalFn f x).length ≤ fnCost f x := by
  induction f generalizing x with
  | id => simp [evalFn, fnCost]
  | const w => simp [evalFn, fnCost]
  | appendBit b f ih => simp [evalFn, fnCost]; omega
  | concat f g ihf ihg => simp [evalFn, fnCost]; omega
  | pair f g ihf ihg => simp [evalFn, fnCost]; omega
  | fst f ih =>
    simp only [evalFn, fnCost]
    have hunp : ∀ u v w, unpairWord w = some (u, v) → u.length ≤ w.length := by
      intro u v w h
      have hgen2 : ∀ n acc rest, rest.length ≤ n → unpairWordAux acc rest = some (u, v) →
          u.length ≤ acc.length + rest.length := by
        intro n
        induction n with
        | zero =>
          intro acc rest hlen h'
          cases rest with
          | nil => simp [unpairWordAux] at h'
          | cons _ _ => simp at hlen
        | succ n ihn =>
          intro acc rest hlen h'
          cases rest with
          | nil => simp [unpairWordAux] at h'
          | cons b1 r1 =>
            cases r1 with
            | nil => simp [unpairWordAux] at h'
            | cons b2 r2 =>
              cases b1 <;> cases b2 <;> simp only [unpairWordAux] at h'
              · have := ihn (false :: acc) r2 (by simp at hlen; omega) h'
                simp at this ⊢; omega
              · injection h' with hpair
                have : u = acc.reverse := (congrArg Prod.fst hpair).symm
                subst this; simp
              · cases h'
              · have := ihn (true :: acc) r2 (by simp at hlen; omega) h'
                simp at this ⊢; omega
      simpa using hgen2 w.length [] w le_rfl h
    cases h : unpairWord (evalFn f x) with
    | none => simp
    | some uv =>
      have := hunp uv.1 uv.2 (evalFn f x) h
      dsimp only
      omega
  | snd f ih =>
    simp only [evalFn, fnCost]
    have hunp : ∀ u v w, unpairWord w = some (u, v) → v.length ≤ w.length := by
      intro u v w h
      have hgen2 : ∀ n acc rest, rest.length ≤ n → unpairWordAux acc rest = some (u, v) →
          v.length ≤ rest.length := by
        intro n
        induction n with
        | zero =>
          intro acc rest hlen h'
          cases rest with
          | nil => simp [unpairWordAux] at h'
          | cons _ _ => simp at hlen
        | succ n ihn =>
          intro acc rest hlen h'
          cases rest with
          | nil => simp [unpairWordAux] at h'
          | cons b1 r1 =>
            cases r1 with
            | nil => simp [unpairWordAux] at h'
            | cons b2 r2 =>
              cases b1 <;> cases b2 <;> simp only [unpairWordAux] at h'
              · have := ihn (false :: acc) r2 (by simp at hlen; omega) h'
                simp; omega
              · injection h' with hpair
                have : v = r2 := (congrArg Prod.snd hpair).symm
                subst this; simp; omega
              · cases h'
              · have := ihn (true :: acc) r2 (by simp at hlen; omega) h'
                simp; omega
      exact hgen2 w.length [] w le_rfl h
    cases h : unpairWord (evalFn f x) with
    | none => simp
    | some uv =>
      have := hunp uv.1 uv.2 (evalFn f x) h
      dsimp only
      omega
  | unaryPoly k => simp [evalFn, fnCost]
  | unaryLin c d => simp [evalFn, fnCost]
  | comp f g ihf ihg =>
    have h1 := ihf (evalFn g x)
    simp only [evalFn, fnCost]
    omega

/-- Every `WordFn` has a polynomial step-cost bound `∃ d, ∀ x, fnCost f x ≤ (x.length + 2) ^ d`. -/
theorem fnCost_poly (f : WordFn) : ∃ d : Nat, ∀ x : Word, fnCost f x ≤ (x.length + 2) ^ d := by
  induction f with
  | id =>
    refine ⟨1, fun x => ?_⟩
    simp [fnCost]
  | const w =>
    refine ⟨w.length + 1, fun x => ?_⟩
    simp only [fnCost]
    have h1 : w.length + 1 ≤ 2 ^ (w.length + 1) := by
      have : ∀ m, m ≤ 2 ^ m := fun m => Nat.le_of_lt (Nat.lt_two_pow_self)
      exact this (w.length + 1)
    exact le_trans h1 (Nat.pow_le_pow_left (by omega) _)
  | appendBit b f ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + 2, fun x => ?_⟩
    have h1 := hd x
    have h2 := evalFn_length_le_fnCost f x
    have hpow : (x.length + 2) ^ (d + 2) = (x.length + 2) ^ d * ((x.length + 2) * (x.length + 2)) := by
      ring
    simp only [fnCost]
    have hge : 1 ≤ (x.length + 2) ^ d := Nat.one_le_pow _ _ (by omega)
    have h4 : 4 ≤ (x.length + 2) * (x.length + 2) := by nlinarith
    nlinarith
  | concat f g ihf ihg =>
    obtain ⟨d1, hd1⟩ := ihf
    obtain ⟨d2, hd2⟩ := ihg
    refine ⟨max d1 d2 + 3, fun x => ?_⟩
    have h1 := le_trans (hd1 x) (Nat.pow_le_pow_right (by omega) (le_max_left d1 d2))
    have h2 := le_trans (hd2 x) (Nat.pow_le_pow_right (by omega) (le_max_right d1 d2))
    have h3 := evalFn_length_le_fnCost f x
    have h4 := evalFn_length_le_fnCost g x
    set D := max d1 d2
    have hge : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
    have hpow : 8 * (x.length + 2) ^ D ≤ (x.length + 2) ^ (D + 3) := by
      have : (x.length + 2) ^ (D + 3) = (x.length + 2) ^ D * (x.length + 2) ^ 3 := by ring
      have h8 : 8 ≤ (x.length + 2) ^ 3 := by
        have : 2 ^ 3 ≤ (x.length + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      nlinarith
    simp only [fnCost]; omega
  | pair f g ihf ihg =>
    obtain ⟨d1, hd1⟩ := ihf
    obtain ⟨d2, hd2⟩ := ihg
    refine ⟨max d1 d2 + 3, fun x => ?_⟩
    have h1 := le_trans (hd1 x) (Nat.pow_le_pow_right (by omega) (le_max_left d1 d2))
    have h2 := le_trans (hd2 x) (Nat.pow_le_pow_right (by omega) (le_max_right d1 d2))
    have h3 := evalFn_length_le_fnCost f x
    have h4 := evalFn_length_le_fnCost g x
    set D := max d1 d2
    have hge : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
    have hpow : 8 * (x.length + 2) ^ D ≤ (x.length + 2) ^ (D + 3) := by
      have : (x.length + 2) ^ (D + 3) = (x.length + 2) ^ D * (x.length + 2) ^ 3 := by ring
      have h8 : 8 ≤ (x.length + 2) ^ 3 := by
        have : 2 ^ 3 ≤ (x.length + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        omega
      nlinarith
    simp only [fnCost]; omega
  | fst f ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + 2, fun x => ?_⟩
    have h1 := hd x
    have h2 := evalFn_length_le_fnCost f x
    have hge : 1 ≤ (x.length + 2) ^ d := Nat.one_le_pow _ _ (by omega)
    have h4 : 4 ≤ (x.length + 2) * (x.length + 2) := by nlinarith
    have hpow : 4 * (x.length + 2) ^ d ≤ (x.length + 2) ^ (d + 2) := by
      have : (x.length + 2) ^ (d + 2) = (x.length + 2) ^ d * ((x.length + 2) * (x.length + 2)) := by
        ring
      nlinarith
    simp only [fnCost]; omega
  | snd f ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨d + 2, fun x => ?_⟩
    have h1 := hd x
    have h2 := evalFn_length_le_fnCost f x
    have hge : 1 ≤ (x.length + 2) ^ d := Nat.one_le_pow _ _ (by omega)
    have h4 : 4 ≤ (x.length + 2) * (x.length + 2) := by nlinarith
    have hpow : 4 * (x.length + 2) ^ d ≤ (x.length + 2) ^ (d + 2) := by
      have : (x.length + 2) ^ (d + 2) = (x.length + 2) ^ d * ((x.length + 2) * (x.length + 2)) := by
        ring
      nlinarith
    simp only [fnCost]; omega
  | unaryPoly k =>
    refine ⟨k + 1, fun x => ?_⟩
    simp only [fnCost]
    have hge : 1 ≤ (x.length + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    have hpow : (x.length + 2) ^ (k + 1) = (x.length + 2) ^ k * (x.length + 2) := by ring
    nlinarith
  | unaryLin c d =>
    refine ⟨c + d + 2, fun x => ?_⟩
    simp only [fnCost]
    have hc : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
    have hd : d + 1 ≤ 2 ^ (d + 1) := Nat.le_of_lt Nat.lt_two_pow_self
    have h1 : c * x.length ≤ (x.length + 2) ^ (c + 1) := by
      calc c * x.length ≤ 2 ^ c * (x.length + 2) := Nat.mul_le_mul hc (by omega)
        _ ≤ (x.length + 2) ^ c * (x.length + 2) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) c)
        _ = (x.length + 2) ^ (c + 1) := by ring
    have h2 : d + 1 ≤ (x.length + 2) ^ (d + 1) := le_trans hd (Nat.pow_le_pow_left (by omega) _)
    have h3 : (x.length + 2) ^ (c + 1) ≤ (x.length + 2) ^ (c + d + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (x.length + 2) ^ (d + 1) ≤ (x.length + 2) ^ (c + d + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow : 2 * (x.length + 2) ^ (c + d + 1) ≤ (x.length + 2) ^ (c + d + 2) := by
      have h2 : 2 ≤ x.length + 2 := by omega
      have hexp : (x.length + 2) ^ (c + d + 2) = (x.length + 2) * (x.length + 2) ^ (c + d + 1) := by
        ring
      rw [hexp]
      exact Nat.mul_le_mul_right ((x.length + 2) ^ (c + d + 1)) h2
    omega
  | comp f g ihf ihg =>
    obtain ⟨df, hdf⟩ := ihf
    obtain ⟨dg, hdg⟩ := ihg
    refine ⟨(dg + 2) * df + dg + 2, fun x => ?_⟩
    have hg := hdg x
    have hlen : (evalFn g x).length ≤ (x.length + 2) ^ dg :=
      le_trans (evalFn_length_le_fnCost g x) hg
    have hf := hdf (evalFn g x)
    have hbase : (evalFn g x).length + 2 ≤ (x.length + 2) ^ (dg + 2) := by
      have hge : 1 ≤ (x.length + 2) ^ dg := Nat.one_le_pow _ _ (by omega)
      have h4 : 4 ≤ (x.length + 2) * (x.length + 2) := by nlinarith
      have hpow : (x.length + 2) ^ (dg + 2) = (x.length + 2) ^ dg * ((x.length + 2) * (x.length + 2)) := by
        ring
      nlinarith
    have hfp : ((evalFn g x).length + 2) ^ df ≤ (x.length + 2) ^ ((dg + 2) * df) := by
      calc ((evalFn g x).length + 2) ^ df
          ≤ ((x.length + 2) ^ (dg + 2)) ^ df := Nat.pow_le_pow_left hbase df
        _ = (x.length + 2) ^ ((dg + 2) * df) := (Nat.pow_mul _ _ _).symm
    let D := (dg + 2) * df + dg
    have hdgD : dg ≤ D := by dsimp [D]; omega
    have hfdD : (dg + 2) * df ≤ D := by dsimp [D]; omega
    have h1 : fnCost g x ≤ (x.length + 2) ^ D :=
      le_trans hg (Nat.pow_le_pow_right (by omega) hdgD)
    have h2 : fnCost f (evalFn g x) ≤ (x.length + 2) ^ D :=
      le_trans hf (le_trans hfp (Nat.pow_le_pow_right (by omega) hfdD))
    have hge : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
    have h4 : 4 ≤ (x.length + 2) * (x.length + 2) := by nlinarith
    have hpow : 4 * (x.length + 2) ^ D ≤ (x.length + 2) ^ (D + 2) := by
      have : (x.length + 2) ^ (D + 2) = (x.length + 2) ^ D * ((x.length + 2) * (x.length + 2)) := by
        ring
      nlinarith
    simp only [fnCost]
    change fnCost g x + fnCost f (evalFn g x) + 1 ≤ (x.length + 2) ^ (D + 2)
    omega

/-- Clean polynomial bound on `fnCost` and output length simultaneously. -/
theorem fnCost_poly_bound (f : WordFn) :
    ∃ d : Nat, ∀ x : Word, fnCost f x ≤ (x.length + 2) ^ d ∧ (evalFn f x).length ≤ (x.length + 2) ^ d := by
  obtain ⟨d, hd⟩ := fnCost_poly f
  exact ⟨d, fun x => ⟨hd x, le_trans (evalFn_length_le_fnCost f x) (hd x)⟩⟩

/-- Polynomial-time many-one reduction `A ≤_m^p B`. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : WordFn, ∀ x : Word, A x = B (evalFn f x)

/-- Polynomial-time 1-1 length-nondecreasing reduction `A ≤_{1-1,li}^p B`. -/
def PolyOneOneLiRed (A B : Lang) : Prop :=
  ∃ f : WordFn, Function.Injective (evalFn f) ∧
    (∀ x : Word, x.length ≤ (evalFn f x).length) ∧
    (∀ x : Word, A x = B (evalFn f x))

/-- Polynomial-time 1-1 length-nondecreasing linear-bounded reduction `A ≤_{1-1,li,lin}^p B`. -/
def PolyOneOneLiLinRed (A B : Lang) : Prop :=
  ∃ (f : WordFn) (c : Nat), 1 ≤ c ∧ Function.Injective (evalFn f) ∧
    (∀ x : Word, x.length ≤ (evalFn f x).length) ∧
    (∀ x : Word, (evalFn f x).length ≤ c * x.length + c) ∧
    (∀ x : Word, A x = B (evalFn f x))

/-- Reflexivity of `PolyManyOneRed`. -/
theorem polyManyOneRed_refl (A : Lang) : PolyManyOneRed A A := ⟨.id, fun _ => rfl⟩

/-- Transitivity of `PolyManyOneRed`. -/
theorem polyManyOneRed_trans {A B C : Lang} (hAB : PolyManyOneRed A B) (hBC : PolyManyOneRed B C) :
    PolyManyOneRed A C := by
  obtain ⟨f, hf⟩ := hAB
  obtain ⟨g, hg⟩ := hBC
  exact ⟨.comp g f, fun x => by rw [hf x, hg (evalFn f x)]; rfl⟩

/-- Every `PolyOneOneLiLinRed` is a `PolyOneOneLiRed`. -/
theorem polyOneOneLiLinRed_to_li {A B : Lang} (h : PolyOneOneLiLinRed A B) :
    PolyOneOneLiRed A B := by
  obtain ⟨f, _, _, hinj, hli, _, hred⟩ := h
  exact ⟨f, hinj, hli, hred⟩

/-- Every `PolyOneOneLiRed` is a `PolyManyOneRed`. -/
theorem polyOneOneLiRed_to_manyOne {A B : Lang} (h : PolyOneOneLiRed A B) :
    PolyManyOneRed A B := by
  obtain ⟨f, _, _, hred⟩ := h
  exact ⟨f, hred⟩

/-! ## Section 4: Clocked Word Programs, Gödel Numbering, and Honest Fuel Semantics -/

/-- Concrete countable syntax of deterministic clocked word programs. -/
inductive WordProg : Type
  | const (b : Bool) : WordProg
  | eqWord (w : Word) : WordProg
  | not (p : WordProg) : WordProg
  | and (p q : WordProg) : WordProg
  | or (p q : WordProg) : WordProg
  | comp (f : WordFn) (p : WordProg) : WordProg
  | clockedTry (p : WordProg) (k : Nat) (fallback : WordProg) : WordProg
  | finitePatch (table : List (Word × Bool)) (cutoff : Nat) (fallback : WordProg) : WordProg
  | univLinear : WordProg
  | univExp : WordProg
  | prunedBFS (f : WordFn) (mB : WordProg) (kB : Nat) : WordProg
  | coreSearch (mA : WordProg) (proper : Bool) (nonSparse : Bool) : WordProg
  | greedyDiagE : WordProg
  | preimageSearch (f : WordFn) (p : WordProg) : WordProg
  deriving DecidableEq, Repr

/-- Encodes a `Bool` as `0` or `1`. -/
def encodeBool (b : Bool) : Nat := if b then 1 else 0

/-- Decodes a `Nat` to `Bool` (`0 ↦ false`, `_ ↦ true`). -/
def decodeBool (n : Nat) : Bool := n != 0

/-- `decodeBool` is left-inverse to `encodeBool`. -/
@[simp] theorem decodeBool_encodeBool (b : Bool) : decodeBool (encodeBool b) = b := by
  cases b <;> rfl

/-- Encodes a `List (Word × Bool)` bijectively into `Nat` via Cantor pairing. -/
def encodeTable : List (Word × Bool) → Nat
  | [] => 0
  | (w, b) :: rest => Nat.pair (Nat.pair (wordToNat w) (encodeBool b)) (encodeTable rest) + 1

/-- Decodes a `Nat` into a `List (Word × Bool)`. -/
def decodeTable : Nat → List (Word × Bool)
  | 0 => []
  | n + 1 =>
    let p := Nat.unpair n
    let wb := Nat.unpair p.1
    (natToWord wb.1, decodeBool wb.2) :: decodeTable p.2
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

/-- `decodeTable` is left-inverse to `encodeTable`. -/
@[simp] theorem decodeTable_encodeTable (t : List (Word × Bool)) :
    decodeTable (encodeTable t) = t := by
  induction t with
  | nil => simp [encodeTable, decodeTable]
  | cons wb rest ih =>
    rcases wb with ⟨w, b⟩
    simp only [encodeTable]
    rw [decodeTable]
    simp [Nat.unpair_pair, natToWord_wordToNat, ih]

/-- Bijective Gödel encoding of `WordFn` into `Nat`. -/
def encodeWF : WordFn → Nat
  | .id => Nat.pair 0 0
  | .const w => Nat.pair 1 (wordToNat w)
  | .appendBit b f => Nat.pair 2 (Nat.pair (encodeBool b) (encodeWF f))
  | .concat f g => Nat.pair 3 (Nat.pair (encodeWF f) (encodeWF g))
  | .pair f g => Nat.pair 4 (Nat.pair (encodeWF f) (encodeWF g))
  | .fst f => Nat.pair 5 (encodeWF f)
  | .snd f => Nat.pair 6 (encodeWF f)
  | .unaryPoly k => Nat.pair 7 k
  | .unaryLin c d => Nat.pair 8 (Nat.pair c d)
  | .comp f g => Nat.pair 9 (Nat.pair (encodeWF f) (encodeWF g))

/-- Gödel decoder for `WordFn`. -/
def decodeWF (n : Nat) : WordFn :=
  let p := Nat.unpair n
  if _h0 : p.1 = 0 then .id
  else if p.1 = 1 then .const (natToWord p.2)
  else if p.1 = 2 then
    let q := Nat.unpair p.2
    .appendBit (decodeBool q.1) (decodeWF q.2)
  else if p.1 = 3 then
    let q := Nat.unpair p.2
    .concat (decodeWF q.1) (decodeWF q.2)
  else if p.1 = 4 then
    let q := Nat.unpair p.2
    .pair (decodeWF q.1) (decodeWF q.2)
  else if p.1 = 5 then .fst (decodeWF p.2)
  else if p.1 = 6 then .snd (decodeWF p.2)
  else if p.1 = 7 then .unaryPoly p.2
  else if p.1 = 8 then
    let q := Nat.unpair p.2
    .unaryLin q.1 q.2
  else if p.1 = 9 then
    let q := Nat.unpair p.2
    .comp (decodeWF q.1) (decodeWF q.2)
  else .id
termination_by n
decreasing_by
  all_goals
    have hlt : (Nat.unpair n).2 < n := by
      have _hpos : 0 < (Nat.unpair n).1 := by
        change 0 < p.1
        omega
      have hstrict : (Nat.unpair n).2 < Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 := by
        simp only [Nat.pair]
        split_ifs <;> nlinarith
      rw [Nat.pair_unpair] at hstrict
      exact hstrict
    have hql := Nat.unpair_left_le (Nat.unpair n).2
    have hqr := Nat.unpair_right_le (Nat.unpair n).2
    omega

/-- `decodeWF` is left-inverse to `encodeWF`. -/
@[simp] theorem decodeWF_encodeWF (f : WordFn) : decodeWF (encodeWF f) = f := by
  induction f with
  | id => unfold encodeWF; rw [decodeWF]; simp [Nat.unpair_pair]
  | const w => unfold encodeWF; rw [decodeWF]; simp [Nat.unpair_pair, natToWord_wordToNat]
  | appendBit b f ih => unfold encodeWF; rw [decodeWF]; simp [Nat.unpair_pair, ih]
  | concat f g ihf ihg => unfold encodeWF; rw [decodeWF]; simp [Nat.unpair_pair, ihf, ihg]
  | pair f g ihf ihg => unfold encodeWF; rw [decodeWF]; simp [Nat.unpair_pair, ihf, ihg]
  | fst f ih => unfold encodeWF; rw [decodeWF]; simp [Nat.unpair_pair, ih]
  | snd f ih => unfold encodeWF; rw [decodeWF]; simp [Nat.unpair_pair, ih]
  | unaryPoly k => unfold encodeWF; rw [decodeWF]; simp [Nat.unpair_pair]
  | unaryLin c d => unfold encodeWF; rw [decodeWF]; simp [Nat.unpair_pair]
  | comp f g ihf ihg => unfold encodeWF; rw [decodeWF]; simp [Nat.unpair_pair, ihf, ihg]

/-- Bijective Gödel encoding of `WordProg` into `Nat`. -/
def encodeWP : WordProg → Nat
  | .const b => Nat.pair 0 (encodeBool b)
  | .eqWord w => Nat.pair 1 (wordToNat w)
  | .not p => Nat.pair 2 (encodeWP p)
  | .and p q => Nat.pair 3 (Nat.pair (encodeWP p) (encodeWP q))
  | .or p q => Nat.pair 4 (Nat.pair (encodeWP p) (encodeWP q))
  | .comp f p => Nat.pair 5 (Nat.pair (encodeWF f) (encodeWP p))
  | .clockedTry p k fb => Nat.pair 6 (Nat.pair (encodeWP p) (Nat.pair k (encodeWP fb)))
  | .finitePatch t c fb => Nat.pair 7 (Nat.pair (encodeTable t) (Nat.pair c (encodeWP fb)))
  | .univLinear => Nat.pair 8 0
  | .univExp => Nat.pair 9 0
  | .prunedBFS f mB kB => Nat.pair 10 (Nat.pair (encodeWF f) (Nat.pair (encodeWP mB) kB))
  | .coreSearch mA pr ns =>
    Nat.pair 11 (Nat.pair (encodeWP mA) (Nat.pair (encodeBool pr) (encodeBool ns)))
  | .greedyDiagE => Nat.pair 12 0
  | .preimageSearch f p => Nat.pair 13 (Nat.pair (encodeWF f) (encodeWP p))

/-- Gödel decoder for `WordProg`. -/
def decodeWP (n : Nat) : WordProg :=
  let p := Nat.unpair n
  if _h0 : p.1 = 0 then .const (decodeBool p.2)
  else if p.1 = 1 then .eqWord (natToWord p.2)
  else if p.1 = 2 then .not (decodeWP p.2)
  else if p.1 = 3 then
    let q := Nat.unpair p.2
    .and (decodeWP q.1) (decodeWP q.2)
  else if p.1 = 4 then
    let q := Nat.unpair p.2
    .or (decodeWP q.1) (decodeWP q.2)
  else if p.1 = 5 then
    let q := Nat.unpair p.2
    .comp (decodeWF q.1) (decodeWP q.2)
  else if p.1 = 6 then
    let q := Nat.unpair p.2
    let r := Nat.unpair q.2
    .clockedTry (decodeWP q.1) r.1 (decodeWP r.2)
  else if p.1 = 7 then
    let q := Nat.unpair p.2
    let r := Nat.unpair q.2
    .finitePatch (decodeTable q.1) r.1 (decodeWP r.2)
  else if p.1 = 8 then .univLinear
  else if p.1 = 9 then .univExp
  else if p.1 = 10 then
    let q := Nat.unpair p.2
    let r := Nat.unpair q.2
    .prunedBFS (decodeWF q.1) (decodeWP r.1) r.2
  else if p.1 = 11 then
    let q := Nat.unpair p.2
    let r := Nat.unpair q.2
    .coreSearch (decodeWP q.1) (decodeBool r.1) (decodeBool r.2)
  else if p.1 = 12 then .greedyDiagE
  else if p.1 = 13 then
    let q := Nat.unpair p.2
    .preimageSearch (decodeWF q.1) (decodeWP q.2)
  else .const false
termination_by n
decreasing_by
  all_goals
    have hlt : (Nat.unpair n).2 < n := by
      have _hpos : 0 < (Nat.unpair n).1 := by
        change 0 < p.1
        omega
      have hstrict : (Nat.unpair n).2 < Nat.pair (Nat.unpair n).1 (Nat.unpair n).2 := by
        simp only [Nat.pair]
        split_ifs <;> nlinarith
      rw [Nat.pair_unpair] at hstrict
      exact hstrict
    have hql := Nat.unpair_left_le (Nat.unpair n).2
    have hqr := Nat.unpair_right_le (Nat.unpair n).2
    have hrl := Nat.unpair_left_le (Nat.unpair (Nat.unpair n).2).2
    have hrr := Nat.unpair_right_le (Nat.unpair (Nat.unpair n).2).2
    omega

/-- `decodeWP` is left-inverse to `encodeWP` for every program `p`. -/
@[simp] theorem decodeWP_encodeWP (p : WordProg) : decodeWP (encodeWP p) = p := by
  induction p with
  | const b => unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair]
  | eqWord w => unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair, natToWord_wordToNat]
  | not p ih => unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair, ih]
  | and p q ihp ihq => unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair, ihp, ihq]
  | or p q ihp ihq => unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair, ihp, ihq]
  | comp f p ih => unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair, ih]
  | clockedTry p k fb ihp ihfb =>
    unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair, ihp, ihfb]
  | finitePatch t c fb ihfb =>
    unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair, ihfb]
  | univLinear => unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair]
  | univExp => unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair]
  | prunedBFS f mB kB ihmB =>
    unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair, ihmB]
  | coreSearch mA pr ns ihmA =>
    unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair, ihmA]
  | greedyDiagE => unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair]
  | preimageSearch f p ih =>
    unfold encodeWP; rw [decodeWP]; simp [Nat.unpair_pair, ih]

/-- Decodes an agenda index `i` into `(program, polyExponent)`. -/
def agendaProg (i : Nat) : WordProg := decodeWP (Nat.unpair i).1

/-- Polynomial clock exponent associated with agenda index `i`. -/
def agendaExp (i : Nat) : Nat := (Nat.unpair i).2

/-- Encodes `(p, k)` into its agenda index `Nat.pair (encodeWP p) k`. -/
def agendaCode (p : WordProg) (k : Nat) : Nat := Nat.pair (encodeWP p) k

/-- `agendaProg (agendaCode p k) = p`. -/
@[simp] theorem agendaProg_agendaCode (p : WordProg) (k : Nat) :
    agendaProg (agendaCode p k) = p := by
  simp [agendaProg, agendaCode, Nat.unpair_pair]

/-- `agendaExp (agendaCode p k) = k`. -/
@[simp] theorem agendaExp_agendaCode (p : WordProg) (k : Nat) :
    agendaExp (agendaCode p k) = k := by
  simp [agendaExp, agendaCode, Nat.unpair_pair]

/-- Agenda exponent never exceeds the agenda index: `agendaExp i ≤ i`. -/
theorem agendaExp_le (i : Nat) : agendaExp i ≤ i := Nat.unpair_right_le i

/-! ### Modular Time-Bounded Execution Helpers -/

/-- Slowly growing agenda cap `b(n) := Nat.log 2 (n + 2) / 4`. -/
def coreCap (n : Nat) : Nat := Nat.log 2 (n + 2) / 4

/-- Slowly growing table-horizon length `s(n)` (`0` for `n ≤ 3`, `log₂(log₂(n+2))` for `n ≥ 4`). -/
def coreHorizon (n : Nat) : Nat :=
  if n ≤ 3 then 0 else Nat.log 2 (Nat.log 2 (n + 2))

/-- Cancellation fuel budget `B(n) := n + 2` for evaluating `M_A` on short witnesses. -/
def coreCancelBudget (n : Nat) : Nat := n + 2

/-- `coreCap` is monotonically non-decreasing. -/
theorem coreCap_mono {m n : Nat} (h : m ≤ n) : coreCap m ≤ coreCap n :=
  Nat.div_le_div_right (Nat.log_mono_right (by omega))

/-- `coreHorizon` is monotonically non-decreasing. -/
theorem coreHorizon_mono {m n : Nat} (h : m ≤ n) : coreHorizon m ≤ coreHorizon n := by
  unfold coreHorizon
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact Nat.zero_le _
  · omega
  · exact Nat.log_mono_right (Nat.log_mono_right (by omega))

/-- `coreCap` is unbounded: `∀ d, ∃ N, ∀ n ≥ N, d ≤ coreCap n`. -/
theorem coreCap_unbounded (d : Nat) : ∃ N : Nat, ∀ n : Nat, N ≤ n → d ≤ coreCap n := by
  refine ⟨2 ^ (4 * d), fun n hn => ?_⟩
  have hlog : 4 * d ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  unfold coreCap
  omega

/-- `coreHorizon` is unbounded: `∀ d, ∃ N, ∀ n ≥ N, d ≤ coreHorizon n`. -/
theorem coreHorizon_unbounded (d : Nat) : ∃ N : Nat, ∀ n : Nat, N ≤ n → d ≤ coreHorizon n := by
  refine ⟨2 ^ (2 ^ d) + 4, fun n hn => ?_⟩
  have h1 : 2 ^ d ≤ Nat.log 2 (n + 2) :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  have h2 : d ≤ Nat.log 2 (Nat.log 2 (n + 2)) :=
    (Nat.le_log_iff_pow_le (by omega) (by
      have : 1 ≤ 2 ^ d := Nat.one_le_pow _ _ (by omega); omega)).mpr h1
  unfold coreHorizon
  have hb : 1 ≤ 2 ^ (2 ^ d) := Nat.one_le_pow _ _ (by omega)
  have hgt : ¬ n ≤ 3 := by omega
  simp [hgt, h2]

/-- `coreHorizon n < n` for all `n ≥ 1`. -/
theorem coreHorizon_lt {n : Nat} (hn : 1 ≤ n) : coreHorizon n < n := by
  unfold coreHorizon
  split_ifs with h
  · omega
  · have h1 : Nat.log 2 (n + 2) ≤ n + 1 := by
      have hlt : Nat.log 2 (n + 2) < n + 2 := Nat.log_lt_self 2 (by omega)
      omega
    have h2 : Nat.log 2 (Nat.log 2 (n + 2)) < n := by
      have hpow : 2 ^ (Nat.log 2 (Nat.log 2 (n + 2))) ≤ Nat.log 2 (n + 2) :=
        Nat.pow_log_le_self 2 (by
          have : 1 ≤ Nat.log 2 (n + 2) := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
          omega)
      have hpow2 : 2 ^ (Nat.log 2 (n + 2)) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
      -- For `n ≥ 4`, `Nat.log 2 (n + 2) < n`!
      have hlogn : Nat.log 2 (n + 2) < n := by
        have hlt : n + 2 < 2 ^ n := by
          have hbase : ∀ k, 4 ≤ k → k + 2 < 2 ^ k := by
            intro k hk
            induction k, hk using Nat.le_induction with
            | base => decide
            | succ k hk ih =>
              have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
              omega
          exact hbase n (by omega)
        exact (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hlt
      exact lt_of_le_of_lt (Nat.log_le_self 2 _) hlogn
    exact h2

/-- Number of words up to `coreHorizon n` is at most `2 * (Nat.log 2 (n + 2)) + 2`. -/
theorem wordsUpTo_coreHorizon_le (n : Nat) :
    (wordsUpTo (coreHorizon n)).length ≤ 2 * Nat.log 2 (n + 2) + 2 := by
  have h1 := wordsUpTo_length_le (coreHorizon n)
  unfold coreHorizon at h1 ⊢
  by_cases h : n ≤ 3
  · simp only [h, ite_true] at h1 ⊢
    omega
  · simp only [h, ite_false] at h1 ⊢
    have hpos : Nat.log 2 (n + 2) ≠ 0 := by
      have : 1 ≤ Nat.log 2 (n + 2) :=
        (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
      omega
    have hpow : 2 ^ (Nat.log 2 (Nat.log 2 (n + 2))) ≤ Nat.log 2 (n + 2) :=
      Nat.pow_log_le_self 2 hpos
    have h2 : 2 ^ (Nat.log 2 (Nat.log 2 (n + 2)) + 1) =
        2 * 2 ^ (Nat.log 2 (Nat.log 2 (n + 2))) := by ring
    omega

/-- Monotone simulator interface passed into modular time-bounded execution helpers. -/
abbrev BoundedSim (cap : Nat) := (q : WordProg) → (y : Word) → (t : Nat) → t ≤ cap → Option (Bool × Nat)

/-- Runs a single clocked simulation of `q` on `y` with clock `c`, charging `c + 1` steps. -/
def runClocked (cap : Nat) (sim : BoundedSim cap) (q : WordProg) (y : Word) (c rem : Nat)
    (hrem : rem ≤ cap) : Option (Option Bool × Nat) :=
  if h : c + 1 ≤ rem then
    match sim q y c (by omega) with
    | none => some (none, c + 1)
    | some (b, _) => some (some b, c + 1)
  else none

/-- Checks whether agenda index `i` is canceled against `mA` on any witness in `ws` at budget `B`. -/
def checkCancelList (cap : Nat) (sim : BoundedSim cap) (mA : WordProg) (i B : Nat) :
    List Word → (rem : Nat) → rem ≤ cap → Option (Bool × Nat)
  | [], rem, _ => if 1 ≤ rem then some (false, 1) else none
  | w :: ws, rem, hrem =>
    match runClocked cap sim mA w B rem hrem with
    | none => none
    | some (oA, s1) =>
      if h1 : s1 ≤ rem then
        let clockI := (w.length + 2) ^ (agendaExp i)
        match runClocked cap sim (agendaProg i) w clockI (rem - s1) (by omega) with
        | none => none
        | some (oI, s2) =>
          if h2 : s1 + s2 + 1 ≤ rem then
            let disagree := match oA, oI with
              | some bA, some bI => bA != bI
              | _, _ => false
            if disagree then some (true, s1 + s2 + 1)
            else
              match checkCancelList cap sim mA i B ws (rem - (s1 + s2 + 1)) (by omega) with
              | none => none
              | some (res, s3) => some (res, s1 + s2 + 1 + s3)
          else none
      else none

/-- Tests whether every uncanceled index in `indices` fails to halt on `x` within its poly clock. -/
def checkAgendaList (cap : Nat) (sim : BoundedSim cap) (mA : WordProg)
    (ws : List Word) (B : Nat) (x : Word) :
    List Nat → (rem : Nat) → rem ≤ cap → Option (Bool × Nat)
  | [], rem, _ => if 1 ≤ rem then some (true, 1) else none
  | i :: is, rem, hrem =>
    match checkCancelList cap sim mA i B ws rem hrem with
    | none => none
    | some (canceled, s1) =>
      if h1 : s1 ≤ rem then
        if canceled then
          match checkAgendaList cap sim mA ws B x is (rem - s1) (by omega) with
          | none => none
          | some (res, s2) => some (res, s1 + s2)
        else
          let clockI := (x.length + 2) ^ (agendaExp i)
          match runClocked cap sim (agendaProg i) x clockI (rem - s1) (by omega) with
          | none => none
          | some (oI, s2) =>
            if h2 : s1 + s2 + 1 ≤ rem then
              match oI with
              | some _ => some (false, s1 + s2 + 1)
              | none =>
                match checkAgendaList cap sim mA ws B x is (rem - (s1 + s2 + 1)) (by omega) with
                | none => none
                | some (res, s3) => some (res, s1 + s2 + 1 + s3)
            else none
      else none

/-- Computes `m(n)` from a list of per-length censuses `cens : List Nat` (`cens[ℓ]` for `ℓ ≤ s(n)`). -/
def computeStage (nonSparse : Bool) (capB : Nat) (cens : List Nat) : Nat :=
  if nonSparse then
    -- Count `d < capB` such that some `ℓ < cens.length` has `(ℓ + 2) ^ d < prefixSum(cens, ℓ)`.
    let prefSums := cens.scanl (· + ·) 0 |>.tail
    ((List.range capB).filter (fun d =>
      (List.range prefSums.length).any (fun l =>
        (l + 2) ^ d < prefSums.getD l 0))).length
  else
    min capB (cens.foldl (· + ·) 0)

/-- Evaluates a single word `y` at stage `m` using `checkAgendaList` (and `mA` if `proper`). -/
def evalCoreSingle (cap : Nat) (sim : BoundedSim cap) (mA : WordProg) (proper : Bool)
    (m : Nat) (y : Word) (rem : Nat) (hrem : rem ≤ cap) : Option (Bool × Nat) :=
  let ws := wordsUpTo (coreHorizon y.length)
  let B := coreCancelBudget y.length
  if proper then
    match sim mA y rem hrem with
    | none => none
    | some (bA, sA) =>
      if hA : sA + 1 ≤ rem then
        if !bA then some (false, sA + 1)
        else
          match checkAgendaList cap sim mA ws B y (List.range m) (rem - (sA + 1)) (by omega) with
          | none => none
          | some (ok, s2) => some (ok, sA + 1 + s2)
      else none
  else
    checkAgendaList cap sim mA ws B y (List.range m) rem hrem

/-- Counts how many words in `ys` pass `evalCoreSingle` at stage `m`. -/
def countCoreLevel (cap : Nat) (sim : BoundedSim cap) (mA : WordProg) (proper : Bool) (m : Nat) :
    List Word → (rem : Nat) → rem ≤ cap → Option (Nat × Nat)
  | [], rem, _ => if 1 ≤ rem then some (0, 1) else none
  | y :: ys, rem, hrem =>
    match evalCoreSingle cap sim mA proper m y rem hrem with
    | none => none
    | some (ok, s1) =>
      if h1 : s1 ≤ rem then
        match countCoreLevel cap sim mA proper m ys (rem - s1) (by omega) with
        | none => none
        | some (cnt, s2) => some ((if ok then cnt + 1 else cnt), s1 + s2)
      else none

/-- Bottom-up table builder computing per-length censuses for `ℓ = 0, 1, ..., limit`. -/
def buildCensusTable (cap : Nat) (sim : BoundedSim cap) (mA : WordProg)
    (proper nonSparse : Bool) :
    Nat → (rem : Nat) → rem ≤ cap → Option (List Nat × Nat)
  | 0, rem, hrem =>
    match countCoreLevel cap sim mA proper 0 (wordsOfLen 0) rem hrem with
    | none => none
    | some (c0, s0) => some ([c0], s0)
  | l + 1, rem, hrem =>
    match buildCensusTable cap sim mA proper nonSparse l rem hrem with
    | none => none
    | some (prevCens, s1) =>
      if h1 : s1 ≤ rem then
        let m := if l + 1 ≤ 3 then 0
          else computeStage nonSparse (coreCap (l + 1)) (prevCens.take (coreHorizon (l + 1) + 1))
        match countCoreLevel cap sim mA proper m (wordsOfLen (l + 1)) (rem - s1) (by omega) with
        | none => none
        | some (cl, s2) => some (prevCens ++ [cl], s1 + s2)
      else none

/-- Full time-bounded core recognition execution for `WordProg.coreSearch`. -/
def coreSearchExec (cap : Nat) (sim : BoundedSim cap) (mA : WordProg)
    (proper nonSparse : Bool) (x : Word) (rem : Nat) (hrem : rem ≤ cap) : Option (Bool × Nat) :=
  if x.length ≤ 3 then
    evalCoreSingle cap sim mA proper 0 x rem hrem
  else
    match buildCensusTable cap sim mA proper nonSparse (coreHorizon x.length) rem hrem with
    | none => none
    | some (cens, s1) =>
      if h1 : s1 ≤ rem then
        let m := computeStage nonSparse (coreCap x.length) cens
        match evalCoreSingle cap sim mA proper m x (rem - s1) (by omega) with
        | none => none
        | some (res, s2) => some (res, s1 + s2)
      else none

/-- Agenda cap for greedy `E`-diagonalization: `b_E(n) := Nat.log 2 (n + 2)`. -/
def greedyCap (n : Nat) : Nat := Nat.log 2 (n + 2)

/-- Finds the smallest uncanceled `i < bound` that halts on `y` within `(|y|+2)^{agendaExp i}`. -/
def greedyFindCancel (cap : Nat) (sim : BoundedSim cap) (canceled : List Nat) (y : Word) :
    List Nat → (rem : Nat) → rem ≤ cap → Option (Option (Nat × Bool) × Nat)
  | [], rem, _ => if 1 ≤ rem then some (none, 1) else none
  | i :: is, rem, hrem =>
    if i ∈ canceled then
      if h1 : 1 ≤ rem then
        match greedyFindCancel cap sim canceled y is (rem - 1) (by omega) with
        | none => none
        | some (res, s) => some (res, s + 1)
      else none
    else
      let clockI := (y.length + 2) ^ (agendaExp i)
      match runClocked cap sim (agendaProg i) y clockI rem hrem with
      | none => none
      | some (oI, s1) =>
        if h1 : s1 ≤ rem then
          match oI with
          | some b => some (some (i, b), s1)
          | none =>
            match greedyFindCancel cap sim canceled y is (rem - s1) (by omega) with
            | none => none
            | some (res, s2) => some (res, s1 + s2)
        else none

/-- Runs greedy `E`-diagonalization from index `0` up to `k` (inclusive), returning `(ans, canceled, steps)`. -/
def greedyDiagLoop (cap : Nat) (sim : BoundedSim cap) :
    Nat → (rem : Nat) → rem ≤ cap → Option ((Bool × List Nat) × Nat)
  | 0, rem, hrem =>
    let y := natToWord 0
    match greedyFindCancel cap sim [] y (List.range (greedyCap y.length)) rem hrem with
    | none => none
    | some (none, s) => some ((true, []), s)
    | some (some (i, b), s) => some ((!b, [i]), s)
  | k + 1, rem, hrem =>
    match greedyDiagLoop cap sim k rem hrem with
    | none => none
    | some ((_, canceled), s1) =>
      if h1 : s1 ≤ rem then
        let y := natToWord (k + 1)
        match greedyFindCancel cap sim canceled y (List.range (greedyCap y.length))
            (rem - s1) (by omega) with
        | none => none
        | some (none, s2) => some ((true, canceled), s1 + s2)
        | some (some (i, b), s2) => some ((!b, i :: canceled), s1 + s2)
      else none

/-- Full execution for `WordProg.greedyDiagE`. -/
def greedyDiagExec (cap : Nat) (sim : BoundedSim cap) (x : Word)
    (rem : Nat) (hrem : rem ≤ cap) : Option (Bool × Nat) :=
  match greedyDiagLoop cap sim (wordToNat x) rem hrem with
  | none => none
  | some ((ans, _), s) => some (ans, s)

/-- Evaluates a frontier of witness prefixes through `f` and `mB`, short-circuiting `true`,
pruning `false`, and deduplicating timed-out prefixes by their `f`-image. -/
def prunedBFSStep (cap : Nat) (sim : BoundedSim cap) (f : WordFn) (mB : WordProg) (kB : Nat)
    (eW xW tW : Word) (seen : List Word) (acc : List Word) :
    List Word → (rem : Nat) → rem ≤ cap → Option (Sum Bool (List Word) × Nat)
  | [], rem, _ => if 1 ≤ rem then some (.inr acc.reverse, 1) else none
  | q :: qs, rem, hrem =>
    let inst := pair4Word eW xW tW q
    let cF := fnCost f inst
    let y := evalFn f inst
    let clockB := (y.length + 2) ^ kB
    if h1 : cF + 1 ≤ rem then
      match runClocked cap sim mB y clockB (rem - (cF + 1)) (by omega) with
      | none => none
      | some (oB, s2) =>
        let dedupCost := seen.length * (y.length + 1) + 1
        if h2 : cF + 1 + s2 + dedupCost ≤ rem then
          let stepCost := cF + 1 + s2 + dedupCost
          match oB with
          | some true => some (.inl true, stepCost)
          | some false =>
            match prunedBFSStep cap sim f mB kB eW xW tW seen acc qs (rem - stepCost) (by omega) with
            | none => none
            | some (res, s3) => some (res, stepCost + s3)
          | none =>
            let seen' := if y ∈ seen then seen else y :: seen
            let acc' := if y ∈ seen then acc else q :: acc
            match prunedBFSStep cap sim f mB kB eW xW tW seen' acc' qs
                (rem - stepCost) (by omega) with
            | none => none
            | some (res, s3) => some (res, stepCost + s3)
        else none
    else none

/-- Expands every prefix `q` in a frontier into `[q ++ [false], q ++ [true]]`. -/
def expandFrontier (qs : List Word) : List Word :=
  qs.flatMap (fun q => [q ++ [false], q ++ [true]])

/-- Leaf verification clock for `prunedBFSLeaves`: quadratic in `xLen + t` so linear unpairing
overhead fits comfortably inside the leaf clock while remaining polynomial in instance length. -/
def leafClock (xLen t : Nat) : Nat := (2 * xLen + 2 * t + 32) ^ 2

/-- Evaluates leaf witnesses `q` at full length `t` by running `decodeWP e` on `pairWord x q`. -/
def prunedBFSLeaves (cap : Nat) (sim : BoundedSim cap) (eProg : WordProg) (xW : Word) (t : Nat) :
    List Word → (rem : Nat) → rem ≤ cap → Option (Bool × Nat)
  | [], rem, _ => if 1 ≤ rem then some (false, 1) else none
  | q :: qs, rem, hrem =>
    let inp := pairWord xW q
    match runClocked cap sim eProg inp (leafClock xW.length t) rem hrem with
    | none => none
    | some (o, s1) =>
      if h1 : s1 ≤ rem then
        if o == some true then some (true, s1)
        else
          match prunedBFSLeaves cap sim eProg xW t qs (rem - s1) (by omega) with
          | none => none
          | some (res, s2) => some (res, s1 + s2)
      else none

/-- Iterates `prunedBFSStep` for `levels` rounds, then evaluates leaves. -/
def prunedBFSLoop (cap : Nat) (sim : BoundedSim cap) (f : WordFn) (mB : WordProg) (kB : Nat)
    (eW xW tW : Word) (t : Nat) :
    Nat → List Word → (rem : Nat) → rem ≤ cap → Option (Bool × Nat)
  | 0, frontier, rem, hrem =>
    prunedBFSLeaves cap sim (decodeWP (decodeNatWord eW)) xW t frontier rem hrem
  | levels + 1, frontier, rem, hrem =>
    let nextCands := expandFrontier frontier
    match prunedBFSStep cap sim f mB kB eW xW tW [] [] nextCands rem hrem with
    | none => none
    | some (.inl b, s1) => some (b, s1)
    | some (.inr nextFront, s1) =>
      if h1 : s1 ≤ rem then
        match prunedBFSLoop cap sim f mB kB eW xW tW t levels nextFront (rem - s1) (by omega) with
        | none => none
        | some (res, s2) => some (res, s1 + s2)
      else none

/-- Full execution for `WordProg.prunedBFS f mB kB` on `UnivNP` instances `⟨e, x, 1^t, p⟩`. -/
def prunedBFSExec (cap : Nat) (sim : BoundedSim cap) (f : WordFn) (mB : WordProg) (kB : Nat)
    (w : Word) (rem : Nat) (hrem : rem ≤ cap) : Option (Bool × Nat) :=
  if h0 : w.length + 1 ≤ rem then
    match unpair4Word w with
    | none => some (false, w.length + 1)
    | some (eW, xW, tW, pW) =>
      if tW != unaryWord tW.length || tW.length < pW.length then
        some (false, w.length + 1)
      else
        let t := tW.length
        let levels := t - pW.length
        match prunedBFSLoop cap sim f mB kB eW xW tW t levels [pW]
            (rem - (w.length + 1)) (by omega) with
        | none => none
        | some (res, s2) => some (res, w.length + 1 + s2)
  else none

/-- Searches `ys` for a preimage `y` with `evalFn f y = x` and tests `p` on `y`. -/
def preimageSearchList (cap : Nat) (sim : BoundedSim cap) (f : WordFn) (p : WordProg) (x : Word) :
    List Word → (rem : Nat) → rem ≤ cap → Option (Bool × Nat)
  | [], rem, _ => if 1 ≤ rem then some (false, 1) else none
  | y :: ys, rem, hrem =>
    let cF := fnCost f y + x.length + 1
    if h1 : cF ≤ rem then
      if evalFn f y == x then
        match sim p y (rem - cF) (by omega) with
        | none => none
        | some (b, s2) =>
          if h2 : cF + s2 ≤ rem then
            if b then some (true, cF + s2)
            else
              match preimageSearchList cap sim f p x ys (rem - (cF + s2)) (by omega) with
              | none => none
              | some (res, s3) => some (res, cF + s2 + s3)
          else none
      else
        match preimageSearchList cap sim f p x ys (rem - cF) (by omega) with
        | none => none
        | some (res, s2) => some (res, cF + s2)
    else none

/-- Table lookup helper for `WordProg.finitePatch`. -/
def lookupTable (x : Word) : List (Word × Bool) → Bool
  | [] => false
  | (w, b) :: rest => if w == x then b else lookupTable x rest

/-- Exact step-counting fuel evaluator for `WordProg`. Every step is charged honestly in `fuel`. -/
def evalSteps : WordProg → Word → Nat → Option (Bool × Nat)
  | _, _, 0 => none
  | p, x, fuel + 1 =>
    let cap := fuel + 1
    let sim : BoundedSim fuel := fun q y t _ => evalSteps q y t
    match p with
    | .const b => some (b, 1)
    | .eqWord w =>
      let c := w.length + x.length + 1
      if c ≤ cap then some (x == w, c) else none
    | .not p =>
      match evalSteps p x fuel with
      | none => none
      | some (b, s) => some (!b, s + 1)
    | .and p q =>
      match evalSteps p x fuel with
      | none => none
      | some (false, s) => some (false, s + 1)
      | some (true, s1) =>
        if s1 ≤ fuel then
          match evalSteps q x (fuel - s1) with
          | none => none
          | some (b2, s2) => some (b2, s1 + s2 + 1)
        else none
    | .or p q =>
      match evalSteps p x fuel with
      | none => none
      | some (true, s) => some (true, s + 1)
      | some (false, s1) =>
        if s1 ≤ fuel then
          match evalSteps q x (fuel - s1) with
          | none => none
          | some (b2, s2) => some (b2, s1 + s2 + 1)
        else none
    | .comp f p =>
      let cF := fnCost f x
      if cF ≤ fuel then
        match evalSteps p (evalFn f x) (fuel - cF) with
        | none => none
        | some (b, s) => some (b, cF + s + 1)
      else none
    | .clockedTry p k fb =>
      let c := (x.length + 2) ^ k
      if c ≤ fuel then
        match evalSteps p x c with
        | some (b, s) => some (b, s + 1)
        | none =>
          match evalSteps fb x (fuel - c) with
          | none => none
          | some (b, s2) => some (b, c + s2 + 1)
      else none
    | .finitePatch tbl cutoff fb =>
      if x.length < cutoff then
        let c := tbl.length * (cutoff + 1) + 1
        if c ≤ cap then some (lookupTable x tbl, c) else none
      else
        match evalSteps fb x fuel with
        | none => none
        | some (b, s) => some (b, s + 1)
    | .univLinear =>
      match unpair3Word x with
      | none =>
        if x.length + 1 ≤ cap then some (false, x.length + 1) else none
      | some (eW, yW, tW) =>
        let t := tW.length
        let overhead := x.length + 1
        if t + overhead ≤ cap ∧ t ≤ fuel then
          match evalSteps (decodeWP (decodeNatWord eW)) yW t with
          | some (true, _) => some (true, t + overhead)
          | _ => some (false, t + overhead)
        else none
    | .univExp =>
      match unpair3Word x with
      | none =>
        if x.length + 1 ≤ cap then some (false, x.length + 1) else none
      | some (eW, yW, tW) =>
        let t := 2 ^ tW.length
        let overhead := x.length + 1
        if t + overhead ≤ cap ∧ t ≤ fuel then
          match evalSteps (decodeWP (decodeNatWord eW)) yW t with
          | some (true, _) => some (true, t + overhead)
          | _ => some (false, t + overhead)
        else none
    | .prunedBFS f mB kB =>
      match prunedBFSExec fuel sim f mB kB x fuel le_rfl with
      | none => none
      | some (b, s) => some (b, s + 1)
    | .coreSearch mA proper nonSparse =>
      match coreSearchExec fuel sim mA proper nonSparse x fuel le_rfl with
      | none => none
      | some (b, s) => some (b, s + 1)
    | .greedyDiagE =>
      match greedyDiagExec fuel sim x fuel le_rfl with
      | none => none
      | some (b, s) => some (b, s + 1)
    | .preimageSearch f p =>
      match preimageSearchList fuel sim f p x (wordsUpTo x.length) fuel le_rfl with
      | none => none
      | some (b, s) => some (b, s + 1)
termination_by _ _ fuel => fuel
decreasing_by
  all_goals omega

/-- Output-only fuel evaluator `evalWP p x fuel : Option Bool`. -/
def evalWP (p : WordProg) (x : Word) (fuel : Nat) : Option Bool :=
  (evalSteps p x fuel).map Prod.fst

/-! ### Step-Budget Bounds and Fuel Monotonicity for All Helpers and `evalSteps` -/

/-- Agreement and monotonicity hypothesis between two bounded simulators up to `cap₁ ≤ cap₂`. -/
def SimMono {cap₁ cap₂ : Nat} (sim₁ : BoundedSim cap₁) (sim₂ : BoundedSim cap₂) : Prop :=
  (∀ q y t (ht : t ≤ cap₁) b s, sim₁ q y t ht = some (b, s) → s ≤ t) ∧
  (∀ q y t₁ t₂ (ht₁ : t₁ ≤ cap₁) (ht₂ : t₂ ≤ cap₂) b s,
    t₁ ≤ t₂ → sim₁ q y t₁ ht₁ = some (b, s) → sim₂ q y t₂ ht₂ = some (b, s)) ∧
  (∀ q y t (ht₁ : t ≤ cap₁) (ht₂ : t ≤ cap₂), sim₁ q y t ht₁ = sim₂ q y t ht₂)

private theorem runClocked_le {cap : Nat} {sim : BoundedSim cap} {q y c rem hrem o s}
    (h : runClocked cap sim q y c rem hrem = some (o, s)) : s ≤ rem := by
  unfold runClocked at h
  by_cases hc : c + 1 ≤ rem
  · simp only [hc, dite_true] at h
    cases hs : sim q y c (by omega) with
    | none => rw [hs] at h; injection h with h'; have := congrArg Prod.snd h'; omega
    | some _ => rw [hs] at h; injection h with h'; have := congrArg Prod.snd h'; omega
  · simp only [hc, dite_false] at h; cases h

private theorem runClocked_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2)
    {q y c r1 r2 hr1 o st} (hr : r1 ≤ r2)
    (h : runClocked c1 s1 q y c r1 hr1 = some (o, st)) (hr2 : r2 ≤ c2 := by omega) :
    runClocked c2 s2 q y c r2 hr2 = some (o, st) := by
  unfold runClocked at h ⊢; try dsimp only at h ⊢
  by_cases h1 : c + 1 ≤ r1
  · have h2 : c + 1 ≤ r2 := by omega
    simp only [h1, dite_true] at h
    simp only [h2, dite_true]
    rw [← hm.2.2 q y c (by omega) (by omega)]
    exact h
  · simp only [h1, dite_false] at h; cases h

private theorem checkCancelList_le {cap : Nat} {sim : BoundedSim cap} {mA i B ws rem hrem b s}
    (h : checkCancelList cap sim mA i B ws rem hrem = some (b, s)) : s ≤ rem := by
  induction ws generalizing rem b s with
  | nil =>
    unfold checkCancelList at h; try dsimp only at h
    split_ifs at h with h1
    · injection h with h'; have := congrArg Prod.snd h'; omega
  | cons w ws ih =>
    unfold checkCancelList at h; try dsimp only at h
    cases hr1 : runClocked cap sim mA w B rem hrem with
    | none => rw [hr1] at h; cases h
    | some p1 =>
      rw [hr1] at h; try dsimp only at h
      split_ifs at h with h1
      · cases hr2 : runClocked cap sim (agendaProg i) w ((w.length + 2) ^ agendaExp i)
            (rem - p1.2) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h; try dsimp only at h
          split_ifs at h with h2 hdis
          · injection h with h'; have := congrArg Prod.snd h'; omega
          · cases hr3 : checkCancelList cap sim mA i B ws (rem - (p1.2 + p2.2 + 1)) (by omega) with
            | none => rw [hr3] at h; cases h
            | some p3 =>
              rw [hr3] at h; injection h with h'
              have hs3 := ih hr3
              have := congrArg Prod.snd h'; omega

private theorem checkCancelList_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {mA i B ws r1 r2 hr1 b st} (hr : r1 ≤ r2)
    (h : checkCancelList c1 s1 mA i B ws r1 hr1 = some (b, st)) (hr2 : r2 ≤ c2 := by omega) :
    checkCancelList c2 s2 mA i B ws r2 hr2 = some (b, st) := by
  induction ws generalizing r1 r2 b st with
  | nil =>
    unfold checkCancelList at h ⊢; try dsimp only at h ⊢
    split_ifs at h with h1
    · have h2 : 1 ≤ r2 := by omega
      simp only [h2, ite_true]; exact h
  | cons w ws ih =>
    unfold checkCancelList at h ⊢; try dsimp only at h ⊢
    cases hr1' : runClocked c1 s1 mA w B r1 hr1 with
    | none => rw [hr1'] at h; cases h
    | some p1 =>
      rw [hr1'] at h
      have hm1 := runClocked_mono hm hr hr1'
      rw [hm1]; try dsimp only at h ⊢
      split_ifs at h with h1
      · have h1' : p1.2 ≤ r2 := by omega
        simp only [h1', dite_true]
        cases hr2' : runClocked c1 s1 (agendaProg i) w ((w.length + 2) ^ agendaExp i)
            (r1 - p1.2) (by omega) with
        | none => rw [hr2'] at h; cases h
        | some p2 =>
          rw [hr2'] at h
          have hm2 := runClocked_mono hm (by omega : r1 - p1.2 ≤ r2 - p1.2) hr2'
          rw [hm2]; try dsimp only at h ⊢
          split_ifs at h with h2 hdis
          · have h2' : p1.2 + p2.2 + 1 ≤ r2 := by omega
            simp only [h2', dite_true, hdis, ite_true]; exact h
          · have h2' : p1.2 + p2.2 + 1 ≤ r2 := by omega
            simp only [h2', dite_true, hdis, Bool.false_eq_true, ↓reduceIte]
            cases hr3' : checkCancelList c1 s1 mA i B ws (r1 - (p1.2 + p2.2 + 1)) (by omega) with
            | none => rw [hr3'] at h; cases h
            | some p3 =>
              rw [hr3'] at h
              have hm3 := ih (by omega : r1 - (p1.2 + p2.2 + 1) ≤ r2 - (p1.2 + p2.2 + 1)) hr3'
              rw [hm3]; exact h

private theorem checkAgendaList_le {cap : Nat} {sim : BoundedSim cap} {mA ws B x is rem hrem b s}
    (h : checkAgendaList cap sim mA ws B x is rem hrem = some (b, s)) : s ≤ rem := by
  induction is generalizing rem b s with
  | nil =>
    unfold checkAgendaList at h; try dsimp only at h
    split_ifs at h with h1
    · injection h with h'; have := congrArg Prod.snd h'; omega
  | cons i is ih =>
    unfold checkAgendaList at h; try dsimp only at h
    cases hc : checkCancelList cap sim mA i B ws rem hrem with
    | none => rw [hc] at h; cases h
    | some p1 =>
      rw [hc] at h; try dsimp only at h
      split_ifs at h with h1 hcan
      · cases hr2 : checkAgendaList cap sim mA ws B x is (rem - p1.2) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h; injection h with h'
          have := ih hr2; have := congrArg Prod.snd h'; omega
      · cases hr2 : runClocked cap sim (agendaProg i) x ((x.length + 2) ^ agendaExp i)
            (rem - p1.2) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h; try dsimp only at h
          split_ifs at h with h2
          · cases hp2 : p2.1 with
            | some _ =>
              rw [hp2] at h; injection h with h'
              have := congrArg Prod.snd h'; omega
            | none =>
              rw [hp2] at h
              cases hr3 : checkAgendaList cap sim mA ws B x is
                  (rem - (p1.2 + p2.2 + 1)) (by omega) with
              | none => rw [hr3] at h; cases h
              | some p3 =>
                rw [hr3] at h; injection h with h'
                have := ih hr3; have := congrArg Prod.snd h'; omega

private theorem checkAgendaList_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {mA ws B x is r1 r2 hr1 b st} (hr : r1 ≤ r2)
    (h : checkAgendaList c1 s1 mA ws B x is r1 hr1 = some (b, st)) (hr2 : r2 ≤ c2 := by omega) :
    checkAgendaList c2 s2 mA ws B x is r2 hr2 = some (b, st) := by
  induction is generalizing r1 r2 b st with
  | nil =>
    unfold checkAgendaList at h ⊢; try dsimp only at h ⊢
    split_ifs at h with h1
    · have h2 : 1 ≤ r2 := by omega
      simp only [h2, ite_true]; exact h
  | cons i is ih =>
    unfold checkAgendaList at h ⊢; try dsimp only at h ⊢
    cases hc : checkCancelList c1 s1 mA i B ws r1 hr1 with
    | none => rw [hc] at h; cases h
    | some p1 =>
      rw [hc] at h
      have hcm := checkCancelList_mono hm hr hc
      rw [hcm]; try dsimp only at h ⊢
      split_ifs at h with h1 hcan
      · have h1' : p1.2 ≤ r2 := by omega
        simp only [h1', dite_true, hcan, ite_true]
        cases hr2 : checkAgendaList c1 s1 mA ws B x is (r1 - p1.2) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h
          have hm2 := ih (by omega : r1 - p1.2 ≤ r2 - p1.2) hr2
          rw [hm2]; exact h
      · have h1' : p1.2 ≤ r2 := by omega
        simp only [h1', dite_true, hcan, Bool.false_eq_true, ↓reduceIte]
        cases hr2 : runClocked c1 s1 (agendaProg i) x ((x.length + 2) ^ agendaExp i)
            (r1 - p1.2) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h
          have hm2 := runClocked_mono hm (by omega : r1 - p1.2 ≤ r2 - p1.2) hr2
          rw [hm2]; try dsimp only at h ⊢
          split_ifs at h with h2
          · have h2' : p1.2 + p2.2 + 1 ≤ r2 := by omega
            simp only [h2', dite_true]
            cases hp2 : p2.1 with
            | some _ => rw [hp2] at h; exact h
            | none =>
              rw [hp2] at h
              cases hr3 : checkAgendaList c1 s1 mA ws B x is
                  (r1 - (p1.2 + p2.2 + 1)) (by omega) with
              | none => rw [hr3] at h; cases h
              | some p3 =>
                rw [hr3] at h
                have hm3 := ih (by omega : r1 - (p1.2 + p2.2 + 1) ≤ r2 - (p1.2 + p2.2 + 1)) hr3
                rw [hm3]; exact h

private theorem evalCoreSingle_le {cap : Nat} {sim : BoundedSim cap}
    {mA proper m y rem hrem b s}
    (h : evalCoreSingle cap sim mA proper m y rem hrem = some (b, s)) : s ≤ rem := by
  unfold evalCoreSingle at h; try dsimp only at h
  by_cases hp : proper = true
  · simp only [hp, ite_true] at h
    cases hs : sim mA y rem hrem with
    | none => rw [hs] at h; cases h
    | some p1 =>
      rw [hs] at h; try dsimp only at h
      split_ifs at h with hA hb
      · injection h with h'; have := congrArg Prod.snd h'; omega
      · cases hr2 : checkAgendaList cap sim mA (wordsUpTo (coreHorizon y.length))
            (coreCancelBudget y.length) y (List.range m) (rem - (p1.2 + 1)) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h; injection h with h'
          have := checkAgendaList_le hr2; have := congrArg Prod.snd h'; omega
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
    exact checkAgendaList_le h

private theorem evalCoreSingle_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {mA proper m y r1 r2 hr1 b st} (hr : r1 ≤ r2)
    (h : evalCoreSingle c1 s1 mA proper m y r1 hr1 = some (b, st)) (hr2 : r2 ≤ c2 := by omega) :
    evalCoreSingle c2 s2 mA proper m y r2 hr2 = some (b, st) := by
  unfold evalCoreSingle at h ⊢; try dsimp only at h ⊢
  by_cases hp : proper = true
  · simp only [hp, ite_true] at h ⊢
    cases hs : s1 mA y r1 hr1 with
    | none => rw [hs] at h; cases h
    | some p1 =>
      rw [hs] at h
      have hs2 := hm.2.1 mA y r1 r2 hr1 hr2 p1.1 p1.2 hr hs
      rw [hs2]; try dsimp only at h ⊢
      split_ifs at h with hA hb
      · have hA' : p1.2 + 1 ≤ r2 := by omega
        simp only [hA', dite_true, hb, ite_true]; exact h
      · have hA' : p1.2 + 1 ≤ r2 := by omega
        simp only [hA', dite_true, hb, Bool.false_eq_true, ↓reduceIte]
        cases hr2' : checkAgendaList c1 s1 mA (wordsUpTo (coreHorizon y.length))
            (coreCancelBudget y.length) y (List.range m) (r1 - (p1.2 + 1)) (by omega) with
        | none => rw [hr2'] at h; cases h
        | some p2 =>
          rw [hr2'] at h
          have hm2 := checkAgendaList_mono hm (by omega : r1 - (p1.2 + 1) ≤ r2 - (p1.2 + 1)) hr2'
          rw [hm2]; exact h
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact checkAgendaList_mono hm hr h

private theorem countCoreLevel_le {cap : Nat} {sim : BoundedSim cap}
    {mA proper m ys rem hrem c s}
    (h : countCoreLevel cap sim mA proper m ys rem hrem = some (c, s)) : s ≤ rem := by
  induction ys generalizing rem c s with
  | nil =>
    unfold countCoreLevel at h; try dsimp only at h
    split_ifs at h with h1
    · injection h with h'; have := congrArg Prod.snd h'; omega
  | cons y ys ih =>
    unfold countCoreLevel at h; try dsimp only at h
    cases hr1 : evalCoreSingle cap sim mA proper m y rem hrem with
    | none => rw [hr1] at h; cases h
    | some p1 =>
      rw [hr1] at h; try dsimp only at h
      by_cases h1 : p1.2 ≤ rem
      · simp only [h1, dite_true] at h
        cases hr2 : countCoreLevel cap sim mA proper m ys (rem - p1.2) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h; injection h with h'
          have := ih hr2; have := congrArg Prod.snd h'; omega
      · simp only [h1, dite_false] at h; cases h

private theorem countCoreLevel_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {mA proper m ys r1 r2 hr1 cnt st} (hr : r1 ≤ r2)
    (h : countCoreLevel c1 s1 mA proper m ys r1 hr1 = some (cnt, st)) (hr2 : r2 ≤ c2 := by omega) :
    countCoreLevel c2 s2 mA proper m ys r2 hr2 = some (cnt, st) := by
  induction ys generalizing r1 r2 cnt st with
  | nil =>
    unfold countCoreLevel at h ⊢; try dsimp only at h ⊢
    split_ifs at h with h1
    · have h2 : 1 ≤ r2 := by omega
      simp only [h2, ite_true]; exact h
  | cons y ys ih =>
    unfold countCoreLevel at h ⊢; try dsimp only at h ⊢
    cases hr1' : evalCoreSingle c1 s1 mA proper m y r1 hr1 with
    | none => rw [hr1'] at h; cases h
    | some p1 =>
      rw [hr1'] at h
      have hm1 := evalCoreSingle_mono hm hr hr1'
      rw [hm1]; try dsimp only at h ⊢
      by_cases h1 : p1.2 ≤ r1
      · simp only [h1, dite_true] at h
        have h1' : p1.2 ≤ r2 := by omega
        simp only [h1', dite_true]
        cases hr2' : countCoreLevel c1 s1 mA proper m ys (r1 - p1.2) (by omega) with
        | none => rw [hr2'] at h; cases h
        | some p2 =>
          rw [hr2'] at h
          have hm2 := ih (by omega : r1 - p1.2 ≤ r2 - p1.2) hr2'
          rw [hm2]; exact h
      · simp only [h1, dite_false] at h; cases h

private theorem buildCensusTable_le {cap : Nat} {sim : BoundedSim cap}
    {mA proper nonSparse lim rem hrem cs s}
    (h : buildCensusTable cap sim mA proper nonSparse lim rem hrem = some (cs, s)) : s ≤ rem := by
  induction lim generalizing rem cs s with
  | zero =>
    unfold buildCensusTable at h; try dsimp only at h
    cases hr0 : countCoreLevel cap sim mA proper 0 (wordsOfLen 0) rem hrem with
    | none => rw [hr0] at h; cases h
    | some p0 =>
      rw [hr0] at h; injection h with h'
      have := countCoreLevel_le hr0; have := congrArg Prod.snd h'; omega
  | succ l ih =>
    unfold buildCensusTable at h; try dsimp only at h
    cases hr1 : buildCensusTable cap sim mA proper nonSparse l rem hrem with
    | none => rw [hr1] at h; cases h
    | some p1 =>
      rw [hr1] at h; try dsimp only at h
      by_cases h1 : p1.2 ≤ rem
      · simp only [h1, dite_true] at h
        cases hr2 : countCoreLevel cap sim mA proper
            (if l + 1 ≤ 3 then 0 else
              computeStage nonSparse (coreCap (l + 1)) (p1.1.take (coreHorizon (l + 1) + 1)))
            (wordsOfLen (l + 1)) (rem - p1.2) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h; injection h with h'
          have := countCoreLevel_le hr2; have := congrArg Prod.snd h'; omega
      · simp only [h1, dite_false] at h; cases h

private theorem buildCensusTable_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {mA proper nonSparse lim r1 r2 hr1 cs st} (hr : r1 ≤ r2)
    (h : buildCensusTable c1 s1 mA proper nonSparse lim r1 hr1 = some (cs, st))
    (hr2 : r2 ≤ c2 := by omega) :
    buildCensusTable c2 s2 mA proper nonSparse lim r2 hr2 = some (cs, st) := by
  induction lim generalizing r1 r2 cs st with
  | zero =>
    unfold buildCensusTable at h ⊢; try dsimp only at h ⊢
    cases hr0 : countCoreLevel c1 s1 mA proper 0 (wordsOfLen 0) r1 hr1 with
    | none => rw [hr0] at h; cases h
    | some p0 =>
      rw [hr0] at h
      have hm0 := countCoreLevel_mono hm hr hr0
      rw [hm0]; exact h
  | succ l ih =>
    unfold buildCensusTable at h ⊢; try dsimp only at h ⊢
    cases hr1' : buildCensusTable c1 s1 mA proper nonSparse l r1 hr1 with
    | none => rw [hr1'] at h; cases h
    | some p1 =>
      rw [hr1'] at h
      have hm1 := ih hr hr1'
      rw [hm1]; try dsimp only at h ⊢
      by_cases h1 : p1.2 ≤ r1
      · simp only [h1, dite_true] at h
        have h1' : p1.2 ≤ r2 := by omega
        simp only [h1', dite_true]
        cases hr2' : countCoreLevel c1 s1 mA proper
            (if l + 1 ≤ 3 then 0 else
              computeStage nonSparse (coreCap (l + 1)) (p1.1.take (coreHorizon (l + 1) + 1)))
            (wordsOfLen (l + 1)) (r1 - p1.2) (by omega) with
        | none => rw [hr2'] at h; cases h
        | some p2 =>
          rw [hr2'] at h
          have hm2 := countCoreLevel_mono hm (by omega : r1 - p1.2 ≤ r2 - p1.2) hr2'
          rw [hm2]; exact h
      · simp only [h1, dite_false] at h; cases h

private theorem coreSearchExec_le {cap : Nat} {sim : BoundedSim cap}
    {mA proper nonSparse x rem hrem b s}
    (h : coreSearchExec cap sim mA proper nonSparse x rem hrem = some (b, s)) : s ≤ rem := by
  unfold coreSearchExec at h; try dsimp only at h
  split_ifs at h with hlen
  · exact evalCoreSingle_le h
  · cases hr1 : buildCensusTable cap sim mA proper nonSparse (coreHorizon x.length) rem hrem with
    | none => rw [hr1] at h; cases h
    | some p1 =>
      rw [hr1] at h; try dsimp only at h
      split_ifs at h with h1
      · cases hr2 : evalCoreSingle cap sim mA proper
            (computeStage nonSparse (coreCap x.length) p1.1) x (rem - p1.2) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h; injection h with h'
          have := evalCoreSingle_le hr2; have := congrArg Prod.snd h'; omega

private theorem coreSearchExec_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {mA proper nonSparse x r1 r2 hr1 b st} (hr : r1 ≤ r2)
    (h : coreSearchExec c1 s1 mA proper nonSparse x r1 hr1 = some (b, st)) (hr2 : r2 ≤ c2 := by omega) :
    coreSearchExec c2 s2 mA proper nonSparse x r2 hr2 = some (b, st) := by
  unfold coreSearchExec at h ⊢; try dsimp only at h ⊢
  by_cases hlen : x.length ≤ 3
  · simp only [hlen, ite_true] at h ⊢
    exact evalCoreSingle_mono hm hr h
  · simp only [hlen, ite_false] at h ⊢
    cases hr1' : buildCensusTable c1 s1 mA proper nonSparse (coreHorizon x.length) r1 hr1 with
    | none => rw [hr1'] at h; cases h
    | some p1 =>
      rw [hr1'] at h
      have hm1 := buildCensusTable_mono hm hr hr1'
      rw [hm1]; try dsimp only at h ⊢
      split_ifs at h with h1
      · have h1' : p1.2 ≤ r2 := by omega
        simp only [h1', dite_true]
        cases hr2' : evalCoreSingle c1 s1 mA proper
            (computeStage nonSparse (coreCap x.length) p1.1) x (r1 - p1.2) (by omega) with
        | none => rw [hr2'] at h; cases h
        | some p2 =>
          rw [hr2'] at h
          have hm2 := evalCoreSingle_mono hm (by omega : r1 - p1.2 ≤ r2 - p1.2) hr2'
          rw [hm2]; exact h

private theorem greedyFindCancel_le {cap : Nat} {sim : BoundedSim cap}
    {canceled y is rem hrem o s}
    (h : greedyFindCancel cap sim canceled y is rem hrem = some (o, s)) : s ≤ rem := by
  induction is generalizing rem o s with
  | nil =>
    unfold greedyFindCancel at h; try dsimp only at h
    split_ifs at h with h1
    · injection h with h'; have := congrArg Prod.snd h'; omega
  | cons i is ih =>
    unfold greedyFindCancel at h; try dsimp only at h
    split_ifs at h with hmem h1
    · cases hr2 : greedyFindCancel cap sim canceled y is (rem - 1) (by omega) with
      | none => rw [hr2] at h; cases h
      | some p2 =>
        rw [hr2] at h; injection h with h'
        have := ih hr2; have := congrArg Prod.snd h'; omega
    · cases hr1 : runClocked cap sim (agendaProg i) y ((y.length + 2) ^ agendaExp i) rem hrem with
      | none => rw [hr1] at h; cases h
      | some p1 =>
        rw [hr1] at h; try dsimp only at h
        split_ifs at h with h1
        · cases hp1 : p1.1 with
          | some _ => rw [hp1] at h; injection h with h'; have := congrArg Prod.snd h'; omega
          | none =>
            rw [hp1] at h
            cases hr2 : greedyFindCancel cap sim canceled y is (rem - p1.2) (by omega) with
            | none => rw [hr2] at h; cases h
            | some p2 =>
              rw [hr2] at h; injection h with h'
              have := ih hr2; have := congrArg Prod.snd h'; omega

private theorem greedyFindCancel_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {canceled y is r1 r2 hr1 o st} (hr : r1 ≤ r2)
    (h : greedyFindCancel c1 s1 canceled y is r1 hr1 = some (o, st)) (hr2 : r2 ≤ c2 := by omega) :
    greedyFindCancel c2 s2 canceled y is r2 hr2 = some (o, st) := by
  induction is generalizing r1 r2 o st with
  | nil =>
    unfold greedyFindCancel at h ⊢; try dsimp only at h ⊢
    split_ifs at h with h1
    · have h2 : 1 ≤ r2 := by omega
      simp only [h2, ite_true]; exact h
  | cons i is ih =>
    unfold greedyFindCancel at h ⊢; try dsimp only at h ⊢
    by_cases hmem : i ∈ canceled
    · simp only [hmem, ite_true] at h ⊢
      split_ifs at h with h1
      · have h1' : 1 ≤ r2 := by omega
        simp only [h1', dite_true]
        cases hr2 : greedyFindCancel c1 s1 canceled y is (r1 - 1) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h
          have hm2 := ih (by omega : r1 - 1 ≤ r2 - 1) hr2
          rw [hm2]; exact h
    · simp only [hmem, ite_false] at h ⊢
      cases hr1' : runClocked c1 s1 (agendaProg i) y ((y.length + 2) ^ agendaExp i) r1 hr1 with
      | none => rw [hr1'] at h; cases h
      | some p1 =>
        rw [hr1'] at h
        have hm1 := runClocked_mono hm hr hr1'
        rw [hm1]; try dsimp only at h ⊢
        split_ifs at h with h1
        · have h1' : p1.2 ≤ r2 := by omega
          simp only [h1', dite_true]
          cases hp1 : p1.1 with
          | some _ => rw [hp1] at h; exact h
          | none =>
            rw [hp1] at h
            cases hr2 : greedyFindCancel c1 s1 canceled y is (r1 - p1.2) (by omega) with
            | none => rw [hr2] at h; cases h
            | some p2 =>
              rw [hr2] at h
              have hm2 := ih (by omega : r1 - p1.2 ≤ r2 - p1.2) hr2
              rw [hm2]; exact h

private theorem greedyDiagLoop_le {cap : Nat} {sim : BoundedSim cap} {k rem hrem res s}
    (h : greedyDiagLoop cap sim k rem hrem = some (res, s)) : s ≤ rem := by
  induction k generalizing rem res s with
  | zero =>
    unfold greedyDiagLoop at h; try dsimp only at h
    cases hr : greedyFindCancel cap sim [] (natToWord 0)
        (List.range (greedyCap (natToWord 0).length)) rem hrem with
    | none => rw [hr] at h; cases h
    | some p =>
      rw [hr] at h; have hle := greedyFindCancel_le hr
      rcases p with ⟨po, ps⟩
      cases po with
      | none => injection h with h'; have := congrArg Prod.snd h'; omega
      | some ib => rcases ib with ⟨i, b⟩; injection h with h'; have := congrArg Prod.snd h'; omega
  | succ k ih =>
    unfold greedyDiagLoop at h; try dsimp only at h
    cases hr1 : greedyDiagLoop cap sim k rem hrem with
    | none => rw [hr1] at h; cases h
    | some p1 =>
      rw [hr1] at h; try dsimp only at h
      split_ifs at h with h1
      · cases hr2 : greedyFindCancel cap sim p1.1.2 (natToWord (k + 1))
            (List.range (greedyCap (natToWord (k + 1)).length)) (rem - p1.2) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h; have hle := greedyFindCancel_le hr2
          rcases p2 with ⟨po, ps⟩
          cases po with
          | none => injection h with h'; have := congrArg Prod.snd h'; omega
          | some ib =>
            rcases ib with ⟨i, b⟩; injection h with h'; have := congrArg Prod.snd h'; omega

private theorem greedyDiagLoop_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {k r1 r2 hr1 res st} (hr : r1 ≤ r2)
    (h : greedyDiagLoop c1 s1 k r1 hr1 = some (res, st)) (hr2 : r2 ≤ c2 := by omega) :
    greedyDiagLoop c2 s2 k r2 hr2 = some (res, st) := by
  induction k generalizing r1 r2 res st with
  | zero =>
    unfold greedyDiagLoop at h ⊢; try dsimp only at h ⊢
    cases hr0 : greedyFindCancel c1 s1 [] (natToWord 0)
        (List.range (greedyCap (natToWord 0).length)) r1 hr1 with
    | none => rw [hr0] at h; cases h
    | some p =>
      rw [hr0] at h
      have hm0 := greedyFindCancel_mono hm hr hr0
      rw [hm0]; exact h
  | succ k ih =>
    unfold greedyDiagLoop at h ⊢; try dsimp only at h ⊢
    cases hr1' : greedyDiagLoop c1 s1 k r1 hr1 with
    | none => rw [hr1'] at h; cases h
    | some p1 =>
      rw [hr1'] at h
      have hm1 := ih hr hr1'
      rw [hm1]; try dsimp only at h ⊢
      split_ifs at h with h1
      · have h1' : p1.2 ≤ r2 := by omega
        simp only [h1', dite_true]
        cases hr2' : greedyFindCancel c1 s1 p1.1.2 (natToWord (k + 1))
            (List.range (greedyCap (natToWord (k + 1)).length)) (r1 - p1.2) (by omega) with
        | none => rw [hr2'] at h; cases h
        | some p2 =>
          rw [hr2'] at h
          have hm2 := greedyFindCancel_mono hm (by omega : r1 - p1.2 ≤ r2 - p1.2) hr2'
          rw [hm2]; exact h

private theorem prunedBFSStep_le {cap : Nat} {sim : BoundedSim cap}
    {f mB kB eW xW tW seen acc qs rem hrem res s}
    (h : prunedBFSStep cap sim f mB kB eW xW tW seen acc qs rem hrem = some (res, s)) : s ≤ rem := by
  induction qs generalizing seen acc rem res s with
  | nil =>
    unfold prunedBFSStep at h; try dsimp only at h
    split_ifs at h with h1
    · injection h with h'; have := congrArg Prod.snd h'; omega
  | cons q qs ih =>
    unfold prunedBFSStep at h; dsimp only at h
    by_cases h1 : fnCost f (pair4Word eW xW tW q) + 1 ≤ rem
    · simp only [h1, dite_true] at h
      cases hr2 : runClocked cap sim mB (evalFn f (pair4Word eW xW tW q))
          (((evalFn f (pair4Word eW xW tW q)).length + 2) ^ kB)
          (rem - (fnCost f (pair4Word eW xW tW q) + 1)) (by omega) with
      | none => rw [hr2] at h; cases h
      | some p2 =>
        rw [hr2] at h; dsimp only at h
        by_cases h2 : fnCost f (pair4Word eW xW tW q) + 1 + p2.2 +
            (seen.length * ((evalFn f (pair4Word eW xW tW q)).length + 1) + 1) ≤ rem
        · simp only [h2, dite_true] at h
          cases hp2 : p2.1 with
          | some b =>
            rw [hp2] at h; try dsimp only at h
            cases b with
            | true => injection h with h'; have := congrArg Prod.snd h'; omega
            | false =>
              cases hr3 : prunedBFSStep cap sim f mB kB eW xW tW seen acc qs
                  (rem - (fnCost f (pair4Word eW xW tW q) + 1 + p2.2 +
                    (seen.length * ((evalFn f (pair4Word eW xW tW q)).length + 1) + 1)))
                  (by omega) with
              | none => rw [hr3] at h; cases h
              | some p3 =>
                rw [hr3] at h; injection h with h'
                have := ih hr3; have := congrArg Prod.snd h'; omega
          | none =>
            rw [hp2] at h; try dsimp only at h
            cases hr3 : prunedBFSStep cap sim f mB kB eW xW tW
                (if evalFn f (pair4Word eW xW tW q) ∈ seen then seen
                 else evalFn f (pair4Word eW xW tW q) :: seen)
                (if evalFn f (pair4Word eW xW tW q) ∈ seen then acc else q :: acc) qs
                (rem - (fnCost f (pair4Word eW xW tW q) + 1 + p2.2 +
                  (seen.length * ((evalFn f (pair4Word eW xW tW q)).length + 1) + 1)))
                (by omega) with
            | none => rw [hr3] at h; cases h
            | some p3 =>
              rw [hr3] at h; injection h with h'
              have := ih hr3; have := congrArg Prod.snd h'; omega
        · simp only [h2, dite_false] at h; cases h
    · simp only [h1, dite_false] at h; cases h

private theorem prunedBFSStep_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {f mB kB eW xW tW seen acc qs r1 r2 hr1 res st} (hr : r1 ≤ r2)
    (h : prunedBFSStep c1 s1 f mB kB eW xW tW seen acc qs r1 hr1 = some (res, st))
    (hr2 : r2 ≤ c2 := by omega) :
    prunedBFSStep c2 s2 f mB kB eW xW tW seen acc qs r2 hr2 = some (res, st) := by
  induction qs generalizing seen acc r1 r2 res st with
  | nil =>
    unfold prunedBFSStep at h ⊢; try dsimp only at h ⊢
    split_ifs at h with h1
    · have h2 : 1 ≤ r2 := by omega
      simp only [h2, ite_true]; exact h
  | cons q qs ih =>
    unfold prunedBFSStep at h ⊢; try dsimp only at h ⊢; try dsimp only at h ⊢
    by_cases h1 : fnCost f (pair4Word eW xW tW q) + 1 ≤ r1
    · simp only [h1, dite_true] at h
      have h1' : fnCost f (pair4Word eW xW tW q) + 1 ≤ r2 := by omega
      simp only [h1', dite_true]
      cases hr2' : runClocked c1 s1 mB (evalFn f (pair4Word eW xW tW q))
          (((evalFn f (pair4Word eW xW tW q)).length + 2) ^ kB)
          (r1 - (fnCost f (pair4Word eW xW tW q) + 1)) (by omega) with
      | none => rw [hr2'] at h; cases h
      | some p2 =>
        rw [hr2'] at h
        have hm2 := runClocked_mono hm
          (by omega : r1 - (fnCost f (pair4Word eW xW tW q) + 1) ≤
            r2 - (fnCost f (pair4Word eW xW tW q) + 1)) hr2'
        rw [hm2]; try dsimp only at h ⊢
        by_cases h2 : fnCost f (pair4Word eW xW tW q) + 1 + p2.2 +
            (seen.length * ((evalFn f (pair4Word eW xW tW q)).length + 1) + 1) ≤ r1
        · simp only [h2, dite_true] at h
          have h2' : fnCost f (pair4Word eW xW tW q) + 1 + p2.2 +
              (seen.length * ((evalFn f (pair4Word eW xW tW q)).length + 1) + 1) ≤ r2 := by omega
          simp only [h2', dite_true]
          let stepC := fnCost f (pair4Word eW xW tW q) + 1 + p2.2 +
            (seen.length * ((evalFn f (pair4Word eW xW tW q)).length + 1) + 1)
          cases hp2 : p2.1 with
          | some b =>
            rw [hp2] at h; try dsimp only at h ⊢
            cases b with
            | true => exact h
            | false =>
              cases hr3 : prunedBFSStep c1 s1 f mB kB eW xW tW seen acc qs (r1 - stepC) (by omega) with
              | none => rw [hr3] at h; cases h
              | some p3 =>
                rw [hr3] at h
                have hm3 := ih (by omega : r1 - stepC ≤ r2 - stepC) hr3
                rw [hm3]; exact h
          | none =>
            rw [hp2] at h; try dsimp only at h ⊢
            cases hr3 : prunedBFSStep c1 s1 f mB kB eW xW tW _ _ qs (r1 - stepC) (by omega) with
            | none => rw [hr3] at h; cases h
            | some p3 =>
              rw [hr3] at h
              have hm3 := ih (by omega : r1 - stepC ≤ r2 - stepC) hr3
              rw [hm3]; exact h
        · simp only [h2, dite_false] at h; cases h
    · simp only [h1, dite_false] at h; cases h

private theorem prunedBFSLeaves_le {cap : Nat} {sim : BoundedSim cap}
    {eProg xW t qs rem hrem b s}
    (h : prunedBFSLeaves cap sim eProg xW t qs rem hrem = some (b, s)) : s ≤ rem := by
  induction qs generalizing rem b s with
  | nil =>
    unfold prunedBFSLeaves at h; try dsimp only at h
    split_ifs at h with h1
    · injection h with h'; have := congrArg Prod.snd h'; omega
  | cons q qs ih =>
    unfold prunedBFSLeaves at h; try dsimp only at h
    cases hr1 : runClocked cap sim eProg (pairWord xW q) (leafClock xW.length t) rem hrem with
    | none => rw [hr1] at h; cases h
    | some p1 =>
      rw [hr1] at h; try dsimp only at h
      split_ifs at h with h1 hacc
      · injection h with h'; have := congrArg Prod.snd h'; omega
      · cases hr2 : prunedBFSLeaves cap sim eProg xW t qs (rem - p1.2) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h; injection h with h'
          have := ih hr2; have := congrArg Prod.snd h'; omega

private theorem prunedBFSLeaves_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {eProg xW t qs r1 r2 hr1 b st} (hr : r1 ≤ r2)
    (h : prunedBFSLeaves c1 s1 eProg xW t qs r1 hr1 = some (b, st)) (hr2 : r2 ≤ c2 := by omega) :
    prunedBFSLeaves c2 s2 eProg xW t qs r2 hr2 = some (b, st) := by
  induction qs generalizing r1 r2 b st with
  | nil =>
    unfold prunedBFSLeaves at h ⊢; try dsimp only at h ⊢
    split_ifs at h with h1
    · have h2 : 1 ≤ r2 := by omega
      simp only [h2, ite_true]; exact h
  | cons q qs ih =>
    unfold prunedBFSLeaves at h ⊢; try dsimp only at h ⊢
    cases hr1' : runClocked c1 s1 eProg (pairWord xW q) (leafClock xW.length t) r1 hr1 with
    | none => rw [hr1'] at h; cases h
    | some p1 =>
      rw [hr1'] at h
      have hm1 := runClocked_mono hm hr hr1'
      rw [hm1]; try dsimp only at h ⊢
      split_ifs at h with h1 hacc
      · have h1' : p1.2 ≤ r2 := by omega
        simp only [h1', dite_true, hacc, ite_true]; exact h
      · have h1' : p1.2 ≤ r2 := by omega
        simp only [h1', dite_true, hacc, Bool.false_eq_true, ↓reduceIte]
        cases hr2' : prunedBFSLeaves c1 s1 eProg xW t qs (r1 - p1.2) (by omega) with
        | none => rw [hr2'] at h; cases h
        | some p2 =>
          rw [hr2'] at h
          have hm2 := ih (by omega : r1 - p1.2 ≤ r2 - p1.2) hr2'
          rw [hm2]; exact h

private theorem prunedBFSLoop_le {cap : Nat} {sim : BoundedSim cap}
    {f mB kB eW xW tW t levels fr rem hrem b s}
    (h : prunedBFSLoop cap sim f mB kB eW xW tW t levels fr rem hrem = some (b, s)) : s ≤ rem := by
  induction levels generalizing fr rem b s with
  | zero => exact prunedBFSLeaves_le h
  | succ lv ih =>
    unfold prunedBFSLoop at h; try dsimp only at h
    cases hr1 : prunedBFSStep cap sim f mB kB eW xW tW [] [] (expandFrontier fr) rem hrem with
    | none => rw [hr1] at h; cases h
    | some p1 =>
      rw [hr1] at h; have hle1 := prunedBFSStep_le hr1
      rcases p1 with ⟨v1, s1⟩
      cases v1 with
      | inl b0 => injection h with h'; have := congrArg Prod.snd h'; omega
      | inr nf =>
        try dsimp only at h
        have h1 : s1 ≤ rem := hle1
        simp only [h1, dite_true] at h
        cases hr2 : prunedBFSLoop cap sim f mB kB eW xW tW t lv nf (rem - s1) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h; injection h with h'
          have := ih hr2; have := congrArg Prod.snd h'; omega

private theorem prunedBFSLoop_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {f mB kB eW xW tW t levels fr r1 r2 hr1 b st} (hr : r1 ≤ r2)
    (h : prunedBFSLoop c1 s1 f mB kB eW xW tW t levels fr r1 hr1 = some (b, st))
    (hr2 : r2 ≤ c2 := by omega) :
    prunedBFSLoop c2 s2 f mB kB eW xW tW t levels fr r2 hr2 = some (b, st) := by
  induction levels generalizing fr r1 r2 b st with
  | zero => exact prunedBFSLeaves_mono hm hr h
  | succ lv ih =>
    unfold prunedBFSLoop at h ⊢; try dsimp only at h ⊢
    cases hr1' : prunedBFSStep c1 s1 f mB kB eW xW tW [] [] (expandFrontier fr) r1 hr1 with
    | none => rw [hr1'] at h; cases h
    | some p1 =>
      rw [hr1'] at h
      have hle1 := prunedBFSStep_le hr1'
      have hm1 := prunedBFSStep_mono hm hr hr1'
      rw [hm1]; try dsimp only at h ⊢
      rcases p1 with ⟨v1, s1'⟩
      cases v1 with
      | inl b0 => exact h
      | inr nf =>
        have h1 : s1' ≤ r1 := hle1
        have h1' : s1' ≤ r2 := by omega
        simp only [h1, dite_true] at h
        simp only [h1', dite_true]
        cases hr2 : prunedBFSLoop c1 s1 f mB kB eW xW tW t lv nf (r1 - s1') (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h
          have hm2 := ih (by omega : r1 - s1' ≤ r2 - s1') hr2
          rw [hm2]; exact h

private theorem prunedBFSExec_le {cap : Nat} {sim : BoundedSim cap}
    {f mB kB w rem hrem b s}
    (h : prunedBFSExec cap sim f mB kB w rem hrem = some (b, s)) : s ≤ rem := by
  unfold prunedBFSExec at h; try dsimp only at h
  split_ifs at h with h0
  · cases hu : unpair4Word w with
    | none => rw [hu] at h; injection h with h'; have := congrArg Prod.snd h'; omega
    | some tup =>
      rw [hu] at h; try dsimp only at h
      split_ifs at h with hbad
      · injection h with h'; have := congrArg Prod.snd h'; omega
      · cases hr2 : prunedBFSLoop cap sim f mB kB tup.1 tup.2.1 tup.2.2.1 tup.2.2.1.length
            (tup.2.2.1.length - tup.2.2.2.length) [tup.2.2.2] (rem - (w.length + 1)) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h; injection h with h'
          have := prunedBFSLoop_le hr2; have := congrArg Prod.snd h'; omega

private theorem prunedBFSExec_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {f mB kB w r1 r2 hr1 b st} (hr : r1 ≤ r2)
    (h : prunedBFSExec c1 s1 f mB kB w r1 hr1 = some (b, st)) (hr2 : r2 ≤ c2 := by omega) :
    prunedBFSExec c2 s2 f mB kB w r2 hr2 = some (b, st) := by
  unfold prunedBFSExec at h ⊢; try dsimp only at h ⊢
  split_ifs at h with h0
  · have h0' : w.length + 1 ≤ r2 := by omega
    simp only [h0', dite_true]
    cases hu : unpair4Word w with
    | none => rw [hu] at h; exact h
    | some tup =>
      rw [hu] at h; try dsimp only at h ⊢
      by_cases hbad : (tup.2.2.1 != unaryWord tup.2.2.1.length ||
          decide (tup.2.2.1.length < tup.2.2.2.length)) = true
      · simp only [hbad, ite_true] at h ⊢; exact h
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hr2 : prunedBFSLoop c1 s1 f mB kB tup.1 tup.2.1 tup.2.2.1 tup.2.2.1.length
            (tup.2.2.1.length - tup.2.2.2.length) [tup.2.2.2] (r1 - (w.length + 1)) (by omega) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rw [hr2] at h
          have hm2 := prunedBFSLoop_mono hm (by omega : r1 - (w.length + 1) ≤ r2 - (w.length + 1)) hr2
          rw [hm2]; exact h

private theorem preimageSearchList_le {cap : Nat} {sim : BoundedSim cap}
    {f p x ys rem hrem b s}
    (h : preimageSearchList cap sim f p x ys rem hrem = some (b, s)) : s ≤ rem := by
  induction ys generalizing rem b s with
  | nil =>
    unfold preimageSearchList at h; try dsimp only at h
    split_ifs at h with h1
    · injection h with h'; have := congrArg Prod.snd h'; omega
  | cons y ys ih =>
    unfold preimageSearchList at h; dsimp only at h; try dsimp only at h
    split_ifs at h with h1 heq
    · cases hs : sim p y (rem - (fnCost f y + x.length + 1)) (by omega) with
      | none => rw [hs] at h; cases h
      | some p2 =>
        rw [hs] at h; try dsimp only at h
        split_ifs at h with h2 hb
        · injection h with h'; have := congrArg Prod.snd h'; omega
        · cases hr3 : preimageSearchList cap sim f p x ys
              (rem - (fnCost f y + x.length + 1 + p2.2)) (by omega) with
          | none => rw [hr3] at h; cases h
          | some p3 =>
            rw [hr3] at h; injection h with h'
            have := ih hr3; have := congrArg Prod.snd h'; omega
    · cases hr2 : preimageSearchList cap sim f p x ys
          (rem - (fnCost f y + x.length + 1)) (by omega) with
      | none => rw [hr2] at h; cases h
      | some p2 =>
        rw [hr2] at h; injection h with h'
        have := ih hr2; have := congrArg Prod.snd h'; omega

private theorem preimageSearchList_mono {c1 c2 : Nat} {s1 : BoundedSim c1} {s2 : BoundedSim c2}
    (hm : SimMono s1 s2) {f p x ys r1 r2 hr1 b st} (hr : r1 ≤ r2)
    (h : preimageSearchList c1 s1 f p x ys r1 hr1 = some (b, st))
    (hr2 : r2 ≤ c2 := by omega) :
    preimageSearchList c2 s2 f p x ys r2 hr2 = some (b, st) := by
  induction ys generalizing r1 r2 b st with
  | nil =>
    unfold preimageSearchList at h ⊢; try dsimp only at h ⊢
    split_ifs at h with h1
    · have h2 : 1 ≤ r2 := by omega
      simp only [h2, ite_true]; exact h
  | cons y ys ih =>
    unfold preimageSearchList at h ⊢; try dsimp only at h ⊢
    split_ifs at h with h1 heq
    · have h1' : fnCost f y + x.length + 1 ≤ r2 := by omega
      simp only [h1', dite_true, heq, ite_true]
      cases hs : s1 p y (r1 - (fnCost f y + x.length + 1)) (by omega) with
      | none => rw [hs] at h; cases h
      | some p2 =>
        rw [hs] at h
        have hs2 := hm.2.1 p y (r1 - (fnCost f y + x.length + 1))
          (r2 - (fnCost f y + x.length + 1)) (by omega) (by omega) p2.1 p2.2 (by omega) hs
        rw [hs2]; try dsimp only at h ⊢
        split_ifs at h with h2 hb
        · have h2' : fnCost f y + x.length + 1 + p2.2 ≤ r2 := by omega
          simp only [h2', dite_true, hb, ite_true]; exact h
        · have h2' : fnCost f y + x.length + 1 + p2.2 ≤ r2 := by omega
          simp only [h2', dite_true, hb, Bool.false_eq_true, ↓reduceIte]
          cases hr3 : preimageSearchList c1 s1 f p x ys
              (r1 - (fnCost f y + x.length + 1 + p2.2)) (by omega) with
          | none => rw [hr3] at h; cases h
          | some p3 =>
            rw [hr3] at h
            have hm3 := ih (by omega :
              r1 - (fnCost f y + x.length + 1 + p2.2) ≤
                r2 - (fnCost f y + x.length + 1 + p2.2)) hr3
            rw [hm3]; exact h
    · have h1' : fnCost f y + x.length + 1 ≤ r2 := by omega
      simp only [h1', dite_true, heq, Bool.false_eq_true, ↓reduceIte]
      cases hr2' : preimageSearchList c1 s1 f p x ys
          (r1 - (fnCost f y + x.length + 1)) (by omega) with
      | none => rw [hr2'] at h; cases h
      | some p2 =>
        rw [hr2'] at h
        have hm2 := ih (by omega :
          r1 - (fnCost f y + x.length + 1) ≤ r2 - (fnCost f y + x.length + 1)) hr2'
        rw [hm2]; exact h

/-- Exact step-bound invariant: `evalSteps p x fuel = some (b, s)` implies `s ≤ fuel`. -/
theorem evalSteps_le_fuel :
    ∀ (fuel : Nat) (p : WordProg) (x : Word) (b : Bool) (s : Nat),
      evalSteps p x fuel = some (b, s) → s ≤ fuel := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro p x b s h
    cases fuel with
    | zero => simp [evalSteps] at h
    | succ fuel =>
      cases p with
      | const b0 =>
        simp only [evalSteps, Option.some.injEq, Prod.mk.injEq] at h; omega
      | eqWord w =>
        simp only [evalSteps] at h; try dsimp only at h
        split_ifs at h with hc
        · injection h with h'; have := congrArg Prod.snd h'; omega
      | not p =>
        simp only [evalSteps] at h; try dsimp only at h
        cases hp : evalSteps p x fuel with
        | none => rw [hp] at h; cases h
        | some p1 =>
          rw [hp] at h; injection h with h'
          have := ih fuel (by omega) p x p1.1 p1.2 hp
          have := congrArg Prod.snd h'; omega
      | and p q =>
        simp only [evalSteps] at h; try dsimp only at h
        cases hp : evalSteps p x fuel with
        | none => rw [hp] at h; cases h
        | some p1 =>
          rw [hp] at h
          rcases p1 with ⟨b1, s1⟩
          have hs1 := ih fuel (by omega) p x b1 s1 hp
          cases b1 with
          | false =>
            injection h with h'; have := congrArg Prod.snd h'; omega
          | true =>
            try dsimp only at h
            simp only [hs1, ite_true] at h
            cases hq : evalSteps q x (fuel - s1) with
            | none => rw [hq] at h; cases h
            | some p2 =>
              rw [hq] at h; injection h with h'
              have hs2 := ih (fuel - s1) (by omega) q x p2.1 p2.2 hq
              have := congrArg Prod.snd h'; omega
      | or p q =>
        simp only [evalSteps] at h; try dsimp only at h
        cases hp : evalSteps p x fuel with
        | none => rw [hp] at h; cases h
        | some p1 =>
          rw [hp] at h
          rcases p1 with ⟨b1, s1⟩
          have hs1 := ih fuel (by omega) p x b1 s1 hp
          cases b1 with
          | true =>
            injection h with h'; have := congrArg Prod.snd h'; omega
          | false =>
            try dsimp only at h
            simp only [hs1, ite_true] at h
            cases hq : evalSteps q x (fuel - s1) with
            | none => rw [hq] at h; cases h
            | some p2 =>
              rw [hq] at h; injection h with h'
              have hs2 := ih (fuel - s1) (by omega) q x p2.1 p2.2 hq
              have := congrArg Prod.snd h'; omega
      | comp f p =>
        simp only [evalSteps] at h; try dsimp only at h
        split_ifs at h with hcf
        · cases hp : evalSteps p (evalFn f x) (fuel - fnCost f x) with
          | none => rw [hp] at h; cases h
          | some p1 =>
            rw [hp] at h; injection h with h'
            have hs1 := ih (fuel - fnCost f x) (by omega) p (evalFn f x) p1.1 p1.2 hp
            have := congrArg Prod.snd h'; omega
      | clockedTry p k fb =>
        simp only [evalSteps] at h; try dsimp only at h
        split_ifs at h with hc
        · cases hp : evalSteps p x ((x.length + 2) ^ k) with
          | some p1 =>
            rw [hp] at h; injection h with h'
            have hs1 := ih ((x.length + 2) ^ k) (by omega) p x p1.1 p1.2 hp
            have := congrArg Prod.snd h'; omega
          | none =>
            rw [hp] at h
            cases hfb : evalSteps fb x (fuel - (x.length + 2) ^ k) with
            | none => rw [hfb] at h; cases h
            | some p2 =>
              rw [hfb] at h; injection h with h'
              have hs2 := ih (fuel - (x.length + 2) ^ k) (by omega) fb x p2.1 p2.2 hfb
              have := congrArg Prod.snd h'; omega
      | finitePatch tbl cutoff fb =>
        simp only [evalSteps] at h; try dsimp only at h
        split_ifs at h with hlen hc
        · injection h with h'; have := congrArg Prod.snd h'; omega
        · cases hfb : evalSteps fb x fuel with
          | none => rw [hfb] at h; cases h
          | some p1 =>
            rw [hfb] at h; injection h with h'
            have hs1 := ih fuel (by omega) fb x p1.1 p1.2 hfb
            have := congrArg Prod.snd h'; omega
      | univLinear =>
        simp only [evalSteps] at h; try dsimp only at h
        cases hu : unpair3Word x with
        | none =>
          rw [hu] at h; split_ifs at h with hc
          · injection h with h'; have := congrArg Prod.snd h'; omega
        | some tup =>
          rw [hu] at h; rcases tup with ⟨eW, yW, tW⟩; try dsimp only at h
          split_ifs at h with hc
          · cases he : evalSteps (decodeWP (decodeNatWord eW)) yW tW.length with
            | none => rw [he] at h; injection h with h'; have := congrArg Prod.snd h'; omega
            | some p1 =>
              rw [he] at h; rcases p1 with ⟨b1, _⟩
              cases b1 <;> (injection h with h'; have := congrArg Prod.snd h'; omega)
      | univExp =>
        simp only [evalSteps] at h; try dsimp only at h
        cases hu : unpair3Word x with
        | none =>
          rw [hu] at h; split_ifs at h with hc
          · injection h with h'; have := congrArg Prod.snd h'; omega
        | some tup =>
          rw [hu] at h; rcases tup with ⟨eW, yW, tW⟩; try dsimp only at h
          split_ifs at h with hc
          · cases he : evalSteps (decodeWP (decodeNatWord eW)) yW (2 ^ tW.length) with
            | none => rw [he] at h; injection h with h'; have := congrArg Prod.snd h'; omega
            | some p1 =>
              rw [he] at h; rcases p1 with ⟨b1, _⟩
              cases b1 <;> (injection h with h'; have := congrArg Prod.snd h'; omega)
      | prunedBFS f mB kB =>
        simp only [evalSteps] at h; try dsimp only at h
        cases hr : prunedBFSExec fuel (fun q y t _ => evalSteps q y t) f mB kB x fuel le_rfl with
        | none => rw [hr] at h; cases h
        | some p1 =>
          rw [hr] at h; injection h with h'
          have := prunedBFSExec_le hr; have := congrArg Prod.snd h'; omega
      | coreSearch mA proper nonSparse =>
        simp only [evalSteps] at h; try dsimp only at h
        cases hr : coreSearchExec fuel (fun q y t _ => evalSteps q y t)
            mA proper nonSparse x fuel le_rfl with
        | none => rw [hr] at h; cases h
        | some p1 =>
          rw [hr] at h; injection h with h'
          have := coreSearchExec_le hr; have := congrArg Prod.snd h'; omega
      | greedyDiagE =>
        simp only [evalSteps] at h; try dsimp only at h
        cases hr : greedyDiagExec fuel (fun q y t _ => evalSteps q y t) x fuel le_rfl with
        | none => rw [hr] at h; cases h
        | some p1 =>
          rw [hr] at h; injection h with h'
          unfold greedyDiagExec at hr
          cases hlp : greedyDiagLoop fuel (fun q y t _ => evalSteps q y t)
              (wordToNat x) fuel le_rfl with
          | none => rw [hlp] at hr; cases hr
          | some p2 =>
            rw [hlp] at hr; injection hr with hr'
            have hle := greedyDiagLoop_le hlp
            have h1 := congrArg Prod.snd hr'
            have h2 := congrArg Prod.snd h'
            omega
      | preimageSearch f p =>
        simp only [evalSteps] at h; try dsimp only at h
        cases hr : preimageSearchList fuel (fun q y t _ => evalSteps q y t)
            f p x (wordsUpTo x.length) fuel le_rfl with
        | none => rw [hr] at h; cases h
        | some p1 =>
          rw [hr] at h; injection h with h'
          have := preimageSearchList_le hr; have := congrArg Prod.snd h'; omega

/-- Exact fuel monotonicity for `evalSteps`: halting answers and step counts never change with more fuel. -/
theorem evalSteps_mono :
    ∀ (t₁ : Nat) (p : WordProg) (x : Word) (t₂ : Nat) (b : Bool) (s : Nat),
      t₁ ≤ t₂ → evalSteps p x t₁ = some (b, s) → evalSteps p x t₂ = some (b, s) := by
  intro t₁
  induction t₁ using Nat.strong_induction_on with
  | h t₁ ih =>
    intro p x t₂ b s hle h
    cases t₁ with
    | zero => simp [evalSteps] at h
    | succ t₁ =>
      cases t₂ with
      | zero => omega
      | succ t₂ =>
        have hsim : SimMono (cap₁ := t₁) (cap₂ := t₂)
            (fun q y t _ => evalSteps q y t) (fun q y t _ => evalSteps q y t) := by
          refine ⟨fun q y t _ b' s' hs => evalSteps_le_fuel t q y b' s' hs,
            fun q y a₁ a₂ ha₁ _ b' s' hab hs => ih a₁ (by omega) q y a₂ b' s' hab hs,
            fun _ _ _ _ _ => rfl⟩
        cases p with
        | const b0 => simp only [evalSteps] at h ⊢; exact h
        | eqWord w =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          split_ifs at h with hc
          · have hc' : w.length + x.length + 1 ≤ t₂ + 1 := by omega
            simp only [hc', ite_true]; exact h
        | not p =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          cases hp : evalSteps p x t₁ with
          | none => rw [hp] at h; cases h
          | some p1 =>
            rw [hp] at h
            rw [ih t₁ (by omega) p x t₂ p1.1 p1.2 (by omega) hp]; exact h
        | and p q =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          cases hp : evalSteps p x t₁ with
          | none => rw [hp] at h; cases h
          | some p1 =>
            rw [hp] at h
            rcases p1 with ⟨b1, s1⟩
            rw [ih t₁ (by omega) p x t₂ b1 s1 (by omega) hp]
            cases b1 with
            | false => exact h
            | true =>
              try dsimp only at h ⊢
              split_ifs at h with h1
              · have h1' : s1 ≤ t₂ := by omega
                simp only [h1', ite_true]
                cases hq : evalSteps q x (t₁ - s1) with
                | none => rw [hq] at h; cases h
                | some p2 =>
                  rw [hq] at h
                  rw [ih (t₁ - s1) (by omega) q x (t₂ - s1) p2.1 p2.2 (by omega) hq]; exact h
        | or p q =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          cases hp : evalSteps p x t₁ with
          | none => rw [hp] at h; cases h
          | some p1 =>
            rw [hp] at h
            rcases p1 with ⟨b1, s1⟩
            rw [ih t₁ (by omega) p x t₂ b1 s1 (by omega) hp]
            cases b1 with
            | true => exact h
            | false =>
              try dsimp only at h ⊢
              split_ifs at h with h1
              · have h1' : s1 ≤ t₂ := by omega
                simp only [h1', ite_true]
                cases hq : evalSteps q x (t₁ - s1) with
                | none => rw [hq] at h; cases h
                | some p2 =>
                  rw [hq] at h
                  rw [ih (t₁ - s1) (by omega) q x (t₂ - s1) p2.1 p2.2 (by omega) hq]; exact h
        | comp f p =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          split_ifs at h with hcf
          · have hcf' : fnCost f x ≤ t₂ := by omega
            simp only [hcf', ite_true]
            cases hp : evalSteps p (evalFn f x) (t₁ - fnCost f x) with
            | none => rw [hp] at h; cases h
            | some p1 =>
              rw [hp] at h
              rw [ih (t₁ - fnCost f x) (by omega) p (evalFn f x) (t₂ - fnCost f x)
                p1.1 p1.2 (by omega) hp]
              exact h
        | clockedTry p k fb =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          split_ifs at h with hc
          · have hc' : (x.length + 2) ^ k ≤ t₂ := by omega
            simp only [hc', ite_true]
            cases hp : evalSteps p x ((x.length + 2) ^ k) with
            | some p1 => rw [hp] at h; exact h
            | none =>
              rw [hp] at h
              cases hfb : evalSteps fb x (t₁ - (x.length + 2) ^ k) with
              | none => rw [hfb] at h; cases h
              | some p2 =>
                rw [hfb] at h
                rw [ih (t₁ - (x.length + 2) ^ k) (by omega) fb x (t₂ - (x.length + 2) ^ k)
                  p2.1 p2.2 (by omega) hfb]
                exact h
        | finitePatch tbl cutoff fb =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          by_cases hlen : x.length < cutoff
          · simp only [hlen, ite_true] at h ⊢
            split_ifs at h with hc
            · have hc' : tbl.length * (cutoff + 1) + 1 ≤ t₂ + 1 := by omega
              simp only [hc', ite_true]; exact h
          · simp only [hlen, ite_false] at h ⊢
            cases hfb : evalSteps fb x t₁ with
            | none => rw [hfb] at h; cases h
            | some p1 =>
              rw [hfb] at h
              rw [ih t₁ (by omega) fb x t₂ p1.1 p1.2 (by omega) hfb]; exact h
        | univLinear =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          cases hu : unpair3Word x with
          | none =>
            rw [hu] at h
            split_ifs at h with hc
            · have hc' : x.length + 1 ≤ t₂ + 1 := by omega
              simp only [hc', ite_true]; exact h
          | some tup =>
            rw [hu] at h; rcases tup with ⟨eW, yW, tW⟩; try dsimp only at h ⊢
            split_ifs at h with hc
            · have hc' : tW.length + (x.length + 1) ≤ t₂ + 1 ∧ tW.length ≤ t₂ := by omega
              simp only [hc']; exact h
        | univExp =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          cases hu : unpair3Word x with
          | none =>
            rw [hu] at h
            split_ifs at h with hc
            · have hc' : x.length + 1 ≤ t₂ + 1 := by omega
              simp only [hc', ite_true]; exact h
          | some tup =>
            rw [hu] at h; rcases tup with ⟨eW, yW, tW⟩; try dsimp only at h ⊢
            split_ifs at h with hc
            · have hc' : 2 ^ tW.length + (x.length + 1) ≤ t₂ + 1 ∧ 2 ^ tW.length ≤ t₂ := by omega
              simp only [hc']; exact h
        | prunedBFS f mB kB =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          cases hr : prunedBFSExec t₁ (fun q y t _ => evalSteps q y t) f mB kB x t₁ le_rfl with
          | none => rw [hr] at h; cases h
          | some p1 =>
            rw [hr] at h
            rw [prunedBFSExec_mono hsim (by omega) hr]; exact h
        | coreSearch mA proper nonSparse =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          cases hr : coreSearchExec t₁ (fun q y t _ => evalSteps q y t)
              mA proper nonSparse x t₁ le_rfl with
          | none => rw [hr] at h; cases h
          | some p1 =>
            rw [hr] at h
            rw [coreSearchExec_mono hsim (by omega) hr]; exact h
        | greedyDiagE =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          unfold greedyDiagExec at h ⊢; try dsimp only at h ⊢
          cases hlp : greedyDiagLoop t₁ (fun q y t _ => evalSteps q y t)
              (wordToNat x) t₁ le_rfl with
          | none => rw [hlp] at h; cases h
          | some p1 =>
            rw [hlp] at h
            rw [greedyDiagLoop_mono hsim (by omega) hlp]; exact h
        | preimageSearch f p =>
          simp only [evalSteps] at h ⊢; try dsimp only at h ⊢
          cases hr : preimageSearchList t₁ (fun q y t _ => evalSteps q y t)
              f p x (wordsUpTo x.length) t₁ le_rfl with
          | none => rw [hr] at h; cases h
          | some p1 =>
            rw [hr] at h
            rw [preimageSearchList_mono hsim (by omega) hr]; exact h

/-- Fuel monotonicity for `evalWP`: once a program outputs `some b`, more fuel preserves `some b`. -/
theorem evalWP_mono {p : WordProg} {x : Word} {t₁ t₂ : Nat} {b : Bool}
    (h : evalWP p x t₁ = some b) (hle : t₁ ≤ t₂) : evalWP p x t₂ = some b := by
  unfold evalWP at h ⊢; try dsimp only at h ⊢
  cases hs : evalSteps p x t₁ with
  | none => rw [hs] at h; cases h
  | some p1 =>
    rw [hs] at h
    rw [evalSteps_mono t₁ p x t₂ p1.1 p1.2 hle hs]
    exact h

/-- Consistency of `evalWP` across any two halting fuels. -/
theorem evalWP_unique {p : WordProg} {x : Word} {t₁ t₂ : Nat} {b₁ b₂ : Bool}
    (h1 : evalWP p x t₁ = some b₁) (h2 : evalWP p x t₂ = some b₂) : b₁ = b₂ := by
  have h1' := evalWP_mono h1 (le_max_left t₁ t₂)
  have h2' := evalWP_mono h2 (le_max_right t₁ t₂)
  rw [h1'] at h2'
  exact Option.some.inj h2'

/-! ## Section 5: Complexity Classes, Polynomial Complexity Cores, and Closure Lemmas -/

/-- Program `p` decides language `A` within deterministic time bound `T`. -/
def DecidesIn (p : WordProg) (T : Nat → Nat) (A : Lang) : Prop :=
  ∀ x : Word, evalWP p x (T x.length) = some (A x)

/-- Deterministic time class `DTIME(T)` in our concrete clocked `WordProg` model. -/
def InDTIME (T : Nat → Nat) (A : Lang) : Prop :=
  ∃ p : WordProg, DecidesIn p T A

/-- Language `A` is decidable by some concrete clocked `WordProg` with some time bound `T`. -/
def IsDecidable (A : Lang) : Prop :=
  ∃ (p : WordProg) (T : Nat → Nat), DecidesIn p T A

/-- Polynomial time `P = ⋃_k DTIME((n+2)^k)`. -/
def InP (A : Lang) : Prop :=
  ∃ k : Nat, InDTIME (fun n => (n + 2) ^ k) A

/-- Nondeterministic polynomial time `NP` via polynomial-time clocked `WordProg` verifiers
with polynomial witness bound `(n + 2) ^ k_w` and polynomial verification time `(n + 2) ^ k_t`. -/
def InNP (A : Lang) : Prop :=
  ∃ (v : WordProg) (k_w k_t : Nat),
    (∀ x w : Word, w.length ≤ (x.length + 2) ^ k_w →
      ∃ b : Bool, evalWP v (pairWord x w) ((x.length + 2) ^ k_t) = some b) ∧
    (∀ x : Word, A x = true ↔
      ∃ w : Word, w.length ≤ (x.length + 2) ^ k_w ∧
        evalWP v (pairWord x w) ((x.length + 2) ^ k_t) = some true)

/-- Subexponential time `SubEXP = ⋂_{r ≥ 0} DTIME(O(2^{n^{1/(r+2)}}))`. -/
def InSubEXP (A : Lang) : Prop :=
  ∀ r : Nat, ∃ C : Nat, InDTIME (fun n => C * 2 ^ (natRoot (r + 2) n) + C) A

/-- Linear exponential time `E = ⋃_c DTIME(2^{c·n + c})`. -/
def InE (A : Lang) : Prop :=
  ∃ c : Nat, InDTIME (fun n => 2 ^ (c * n + c)) A

/-- Exponential time `EXP = ⋃_k DTIME(2^{(n+2)^k})`. -/
def InEXP (A : Lang) : Prop :=
  ∃ k : Nat, InDTIME (fun n => 2 ^ ((n + 2) ^ k)) A

/-- Program `p` is consistent with `A`: whenever `p` halts on `x`, it outputs `A x`. -/
def ConsistentWith (p : WordProg) (A : Lang) : Prop :=
  ∀ (x : Word) (fuel : Nat) (b : Bool), evalWP p x fuel = some b → b = A x

/-- Program `p` is consistent with `A` on all polynomial-clock runs with exponent `k`. -/
def ConsistentInPoly (p : WordProg) (k : Nat) (A : Lang) : Prop :=
  ∀ (x : Word) (b : Bool), evalWP p x ((x.length + 2) ^ k) = some b → b = A x

/-- Every `DecidesIn p T A` program is `ConsistentWith p A`. -/
theorem consistentWith_of_decidesIn {p : WordProg} {T : Nat → Nat} {A : Lang}
    (h : DecidesIn p T A) : ConsistentWith p A :=
  fun x _ _ hb => evalWP_unique hb (h x)

/-- Every `ConsistentWith p A` program is `ConsistentInPoly p k A` for all `k`. -/
theorem consistentInPoly_of_consistentWith {p : WordProg} {A : Lang}
    (h : ConsistentWith p A) (k : Nat) : ConsistentInPoly p k A :=
  fun x b hb => h x ((x.length + 2) ^ k) b hb

/-- Almost Polynomial Time (`APT`, Meyer–Paterson 1979 / Orponen–Schöning 1986):
there exists a polynomial-consistent machine whose polynomial-clock timeout set is sparse. -/
def InAPT (A : Lang) : Prop :=
  ∃ (p : WordProg) (k : Nat), ConsistentInPoly p k A ∧
    IsSparseDensity (fun x => !(evalWP p x ((x.length + 2) ^ k)).isSome)

/-- **Polynomial complexity core** (`IsPolyCore A C`, Orponen–Schöning 1986 Def. 2.1):
`C` is infinite and every `WordProg` consistent with `A` on polynomial-clock runs halts within
`(|x|+2)^k` steps on at most finitely many `x ∈ C`. -/
def IsPolyCore (A C : Lang) : Prop :=
  IsInfiniteLang C ∧
  ∀ (p : WordProg) (k : Nat), ConsistentInPoly p k A →
    IsFiniteLang (fun x => C x && (evalWP p x ((x.length + 2) ^ k)).isSome)

/-- **Proper polynomial complexity core** (`IsProperPolyCore A C`):
`C ⊆ A` and `IsPolyCore A C`. -/
def IsProperPolyCore (A C : Lang) : Prop :=
  (∀ x : Word, C x = true → A x = true) ∧ IsPolyCore A C

/-- Every polynomial core also satisfies the total-decider core condition. -/
theorem isPolyCore_decider_finite {A C : Lang} (hC : IsPolyCore A C)
    {p : WordProg} {T : Nat → Nat} (hp : DecidesIn p T A) (k : Nat) :
    IsFiniteLang (fun x => C x && (evalWP p x ((x.length + 2) ^ k)).isSome) :=
  hC.2 p k (consistentInPoly_of_consistentWith (consistentWith_of_decidesIn hp) k)

/-- `InDTIME` is closed under pointwise larger time bounds. -/
theorem inDTIME_mono {T₁ T₂ : Nat → Nat} {A : Lang} (hT : ∀ n, T₁ n ≤ T₂ n)
    (hA : InDTIME T₁ A) : InDTIME T₂ A := by
  obtain ⟨p, hp⟩ := hA
  exact ⟨p, fun x => evalWP_mono (hp x) (hT x.length)⟩

/-- `InDTIME (2^{(log₂(n+2))² + K})` is contained in `InSubEXP`. -/
theorem inSubEXP_of_quadLog {A : Lang} {K : Nat}
    (h : InDTIME (fun n => 2 ^ ((Nat.log 2 (n + 2)) ^ 2 + K)) A) : InSubEXP A := by
  intro r
  obtain ⟨C, hC⟩ := quadLog_le_subExp (r + 2) K (by omega)
  exact ⟨C, inDTIME_mono hC h⟩

/-- Every `InE` language belongs to `InEXP`. -/
theorem inEXP_of_inE {A : Lang} (h : InE A) : InEXP A := by
  obtain ⟨c, p, hp⟩ := h
  refine ⟨c + 2, p, fun x => evalWP_mono (hp x) ?_⟩
  apply Nat.pow_le_pow_right (by omega)
  have hc : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
  have h1 : c * x.length + c ≤ (c + 1) * (x.length + 2) := by nlinarith
  have h2 : c + 1 ≤ 2 ^ (c + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have h3 : 2 ^ (c + 1) ≤ (x.length + 2) ^ (c + 1) := Nat.pow_le_pow_left (by omega) _
  calc c * x.length + c ≤ (c + 1) * (x.length + 2) := h1
    _ ≤ (x.length + 2) ^ (c + 1) * (x.length + 2) := Nat.mul_le_mul_right _ (le_trans h2 h3)
    _ = (x.length + 2) ^ (c + 2) := by ring

/-- Every `InP` language is in `InAPT`. -/
theorem inAPT_of_inP {A : Lang} (h : InP A) : InAPT A := by
  obtain ⟨k, p, hp⟩ := h
  refine ⟨p, k, fun x b hb => evalWP_unique hb (hp x), ⟨0, fun n => ?_⟩⟩
  have hempty : (wordsUpTo n).filter (fun x => !(evalWP p x ((x.length + 2) ^ k)).isSome) = [] := by
    rw [List.filter_eq_nil_iff]
    intro w _
    rw [hp w]
    simp
  simp only [census, hempty, List.length_nil, Nat.zero_le]

/-- Every `InP` language is in `InSubEXP`. -/
theorem inSubEXP_of_inP {A : Lang} (h : InP A) : InSubEXP A := by
  obtain ⟨k, p, hp⟩ := h
  intro r
  obtain ⟨M, hM⟩ := pow_lt_two_pow_eventually (k * (r + 2))
  let C := (M + 2) ^ (k * (r + 2)) + 1
  refine ⟨C, p, fun x => evalWP_mono (hp x) ?_⟩
  dsimp only
  set m := natRoot (r + 2) x.length
  have hC1 : 1 ≤ C := Nat.succ_le_succ (Nat.zero_le _)
  by_cases hm : M ≤ m
  · have hlt := hM m hm
    have hupper : x.length < (m + 1) ^ (r + 2) := by
      by_contra hge
      push Not at hge
      have := le_natRoot_of_pow_le (by omega : 1 ≤ r + 2) hge
      omega
    have hbase : x.length + 2 ≤ (m + 2) ^ (r + 2) := by
      have h1 : (m + 1) ^ (r + 2) + 1 ≤ (m + 2) ^ (r + 2) := by
        have hltp : (m + 1) ^ (r + 2) < (m + 2) ^ (r + 2) :=
          Nat.pow_lt_pow_left (by omega) (by omega)
        omega
      omega
    have hp1 : (x.length + 2) ^ k ≤ ((m + 2) ^ (r + 2)) ^ k := Nat.pow_le_pow_left hbase k
    have hp2 : ((m + 2) ^ (r + 2)) ^ k = (m + 2) ^ (k * (r + 2)) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    have hle : (x.length + 2) ^ k ≤ 2 ^ m := by omega
    have hmul : 1 * 2 ^ m ≤ C * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hC1
    omega
  · have hm_lt : m < M := by omega
    have hupper : x.length < (m + 1) ^ (r + 2) := by
      by_contra hge
      push Not at hge
      have := le_natRoot_of_pow_le (by omega : 1 ≤ r + 2) hge
      omega
    have hbase : x.length + 2 ≤ (M + 2) ^ (r + 2) := by
      have h1 : (m + 1) ^ (r + 2) + 1 ≤ (M + 2) ^ (r + 2) := by
        have hltp : (m + 1) ^ (r + 2) < (M + 2) ^ (r + 2) :=
          Nat.pow_lt_pow_left (by omega) (by omega)
        omega
      omega
    have hp1 : (x.length + 2) ^ k ≤ ((M + 2) ^ (r + 2)) ^ k := Nat.pow_le_pow_left hbase k
    have hp2 : ((M + 2) ^ (r + 2)) ^ k = (M + 2) ^ (k * (r + 2)) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    have hle : (x.length + 2) ^ k ≤ C := by dsimp [C]; omega
    exact le_trans hle (Nat.le_add_left C (C * 2 ^ m))

/-- `InP` is closed under polynomial-time many-one reductions (`PolyManyOneRed`). -/
theorem inP_of_polyManyOneRed {A B : Lang} (hred : PolyManyOneRed A B) (hB : InP B) : InP A := by
  obtain ⟨f, hf⟩ := hred
  obtain ⟨k, p, hp⟩ := hB
  obtain ⟨df, hdf⟩ := fnCost_poly_bound f
  refine ⟨(df + 2) * k + df + 3, .comp f p, fun x => ?_⟩
  dsimp only
  have h1 := (hdf x).1
  have h2 := (hdf x).2
  have hbase : (evalFn f x).length + 2 ≤ (x.length + 2) ^ (df + 2) := by
    have hge : 1 ≤ (x.length + 2) ^ df := Nat.one_le_pow _ _ (by omega)
    have h4 : 4 ≤ (x.length + 2) * (x.length + 2) := by nlinarith
    have hpow : (x.length + 2) ^ (df + 2) = (x.length + 2) ^ df * ((x.length + 2) * (x.length + 2)) := by
      ring
    nlinarith
  have hpk : ((evalFn f x).length + 2) ^ k ≤ (x.length + 2) ^ ((df + 2) * k) := by
    calc ((evalFn f x).length + 2) ^ k
        ≤ ((x.length + 2) ^ (df + 2)) ^ k := Nat.pow_le_pow_left hbase k
      _ = (x.length + 2) ^ ((df + 2) * k) := (Nat.pow_mul _ _ _).symm
  set D := (df + 2) * k + df
  have hcfD : fnCost f x ≤ (x.length + 2) ^ D :=
    le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
  have hpkD : ((evalFn f x).length + 2) ^ k ≤ (x.length + 2) ^ D :=
    le_trans hpk (Nat.pow_le_pow_right (by omega) (by omega))
  have hge : 1 ≤ (x.length + 2) ^ D := Nat.one_le_pow _ _ (by omega)
  have h8 : 8 ≤ (x.length + 2) ^ 3 := by
    have : 2 ^ 3 ≤ (x.length + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hpow3 : (x.length + 2) ^ (D + 3) = (x.length + 2) ^ D * (x.length + 2) ^ 3 := by ring
  have htotal : fnCost f x + ((evalFn f x).length + 2) ^ k + 1 ≤ (x.length + 2) ^ (D + 3) := by
    nlinarith
  have hpos : 1 ≤ (x.length + 2) ^ (D + 3) := by omega
  set T := (x.length + 2) ^ (D + 3)
  have hT : T = (T - 1) + 1 := by omega
  have hstep : evalWP (.comp f p) x T = some (B (evalFn f x)) := by
    unfold evalWP
    rw [hT]
    simp only [evalSteps]
    have hcf_le : fnCost f x ≤ T - 1 := by omega
    simp only [hcf_le, ite_true]
    have hrem : ((evalFn f x).length + 2) ^ k ≤ T - 1 - fnCost f x := by omega
    have hpm : evalWP p (evalFn f x) (T - 1 - fnCost f x) = some (B (evalFn f x)) :=
      evalWP_mono (hp (evalFn f x)) hrem
    unfold evalWP at hpm
    cases hs : evalSteps p (evalFn f x) (T - 1 - fnCost f x) with
    | none => rw [hs] at hpm; cases hpm
    | some ps =>
      rw [hs] at hpm
      simp only [Option.map_some, Option.some.injEq] at hpm ⊢
      exact hpm
  rw [hf x]
  exact hstep

/-- `InP` is closed under negation, conjunction, and disjunction. -/
theorem inP_not {A : Lang} (hA : InP A) : InP (fun x => !A x) := by
  obtain ⟨k, p, hp⟩ := hA
  refine ⟨k + 1, .not p, fun x => ?_⟩
  dsimp only
  have hge : 1 ≤ (x.length + 2) ^ k := Nat.one_le_pow _ _ (by omega)
  have hpow : (x.length + 2) ^ (k + 1) = (x.length + 2) ^ k * (x.length + 2) := by ring
  set T := (x.length + 2) ^ (k + 1)
  have hTpos : 2 ≤ T := by nlinarith
  have hT : T = (T - 1) + 1 := by omega
  unfold evalWP
  rw [hT]; simp only [evalSteps]
  have hTge : (x.length + 2) ^ k ≤ T - 1 := by
    have h2T : 2 * (x.length + 2) ^ k ≤ T := by nlinarith
    omega
  have hpm : evalWP p x (T - 1) = some (A x) := evalWP_mono (hp x) hTge
  unfold evalWP at hpm
  cases hs : evalSteps p x (T - 1) with
  | none => rw [hs] at hpm; cases hpm
  | some ps =>
    rw [hs] at hpm; simp only [Option.map_some, Option.some.injEq] at hpm ⊢; rw [hpm]

/-- `InP` is closed under pointwise Boolean `&&`. -/
theorem inP_and {A B : Lang} (hA : InP A) (hB : InP B) : InP (fun x => A x && B x) := by
  obtain ⟨k1, p1, hp1⟩ := hA
  obtain ⟨k2, p2, hp2⟩ := hB
  set K := max k1 k2
  refine ⟨K + 2, .and p1 p2, fun x => ?_⟩
  dsimp only
  have h1 : evalWP p1 x ((x.length + 2) ^ K) = some (A x) :=
    evalWP_mono (hp1 x) (Nat.pow_le_pow_right (by omega) (le_max_left k1 k2))
  have h2 : evalWP p2 x ((x.length + 2) ^ K) = some (B x) :=
    evalWP_mono (hp2 x) (Nat.pow_le_pow_right (by omega) (le_max_right k1 k2))
  have hge : 1 ≤ (x.length + 2) ^ K := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ (x.length + 2) * (x.length + 2) := by nlinarith
  have hpow : (x.length + 2) ^ (K + 2) = (x.length + 2) ^ K * ((x.length + 2) * (x.length + 2)) := by
    ring
  set T := (x.length + 2) ^ (K + 2)
  have hTge4 : 4 * (x.length + 2) ^ K ≤ T := by nlinarith
  have hT : T = (T - 1) + 1 := by omega
  unfold evalWP; rw [hT]; simp only [evalSteps]
  have h1' : evalWP p1 x (T - 1) = some (A x) := evalWP_mono h1 (by omega)
  unfold evalWP at h1' h1
  cases hs1 : evalSteps p1 x ((x.length + 2) ^ K) with
  | none => rw [hs1] at h1; cases h1
  | some r1 =>
    rw [hs1] at h1; simp only [Option.map_some, Option.some.injEq] at h1
    have hs1le := evalSteps_le_fuel _ p1 x r1.1 r1.2 hs1
    have hs1' := evalSteps_mono _ p1 x (T - 1) r1.1 r1.2 (by omega) hs1
    rw [hs1']
    cases hrb : r1.1 with
    | false =>
      rw [hrb] at h1; rw [← h1]; simp
    | true =>
      rw [hrb] at h1; rw [← h1]
      have hle1 : r1.2 ≤ T - 1 := by omega
      simp only [hle1, ite_true]
      have h2' : evalWP p2 x (T - 1 - r1.2) = some (B x) := evalWP_mono h2 (by omega)
      unfold evalWP at h2'
      cases hs2 : evalSteps p2 x (T - 1 - r1.2) with
      | none => rw [hs2] at h2'; cases h2'
      | some r2 =>
        rw [hs2] at h2'; simp only [Option.map_some, Option.some.injEq] at h2' ⊢
        simp [h2']

/-- `InP` is closed under pointwise Boolean `||`. -/
theorem inP_or {A B : Lang} (hA : InP A) (hB : InP B) : InP (fun x => A x || B x) := by
  have hnot := inP_not (inP_and (inP_not hA) (inP_not hB))
  convert hnot using 1
  funext x
  cases A x <;> cases B x <;> rfl

/-- Compiles a finite list of words into a concrete `WordProg` deciding list membership. -/
def finiteListWP : List Word → WordProg
  | [] => .const false
  | w :: rest => .or (.eqWord w) (finiteListWP rest)

/-- Exact step-bounded evaluation of `finiteListWP words`: decides `x ∈ words` in linear time. -/
theorem finiteListWP_inP (words : List Word) :
    InP (fun x => decide (x ∈ words)) := by
  induction words with
  | nil =>
    refine ⟨1, .const false, fun x => ?_⟩
    have hpos : (x.length + 2) ^ 1 = (x.length + 1) + 1 := by ring
    dsimp only
    unfold evalWP; rw [hpos]; simp [evalSteps]
  | cons w rest ih =>
    have heq : InP (fun x => x == w) := by
      refine ⟨w.length + 2, .eqWord w, fun x => ?_⟩
      dsimp only
      have hw : w.length + 1 ≤ 2 ^ (w.length + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      have h1 : w.length + 1 ≤ (x.length + 2) ^ (w.length + 1) :=
        le_trans hw (Nat.pow_le_pow_left (by omega) _)
      have hge : 1 ≤ (x.length + 2) ^ (w.length + 1) := Nat.one_le_pow _ _ (by omega)
      have hpow : (x.length + 2) ^ (w.length + 2) =
          (x.length + 2) ^ (w.length + 1) * (x.length + 2) := by ring
      have hcost : w.length + x.length + 1 ≤ (x.length + 2) ^ (w.length + 2) := by nlinarith
      set T := (x.length + 2) ^ (w.length + 2)
      have hT : T = (T - 1) + 1 := by omega
      unfold evalWP; rw [hT]; simp only [evalSteps]
      have hcost' : w.length + x.length + 1 ≤ T - 1 + 1 := by omega
      simp [hcost']
    have hor := inP_or heq ih
    convert hor using 1
    funext x
    by_cases hxw : x = w <;> simp [hxw]

end PNP.OS86
