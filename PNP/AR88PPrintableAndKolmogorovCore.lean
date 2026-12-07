/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `P`-Printable Sets and Time-Bounded Kolmogorov Complexity: Allender–Rubinstein (1988) Core

This module builds a concrete, syntactic clocked word-program model (`WProg`) with prefix-free
program encoding (`encodeProg` / `decodeProg`), a universal clocked evaluator (`runUniv`), and
the complexity classes `P`, `FP`, `UP`, `E = DTIME(2^{O(n)})`, and `UE = UTIME(2^{O(n)})`,
together with structural notions of sparseness, `1`-sparseness, tally sets, `P`-printability,
`P`-rankability, `P`-isomorphism, and time-bounded conditional Kolmogorov complexity
`K^p[O(log n), poly]`.

The main result of this module is **Allender–Rubinstein (1988) Theorem 1 / Characterization 1**
(`ar88_pPrintable_iff_inP_and_logKolm`):

> A language `S` is `P`-printable if and only if `S ∈ P` and every `x ∈ S` has conditional
> polynomial-time Kolmogorov complexity `K^p(x | 1^{|x|}) = O(log |x|)`.

## Literature Reference

- Eric W. Allender & Roy S. Rubinstein (1988), *"`P`-Printable Sets"*,
  *SIAM Journal on Computing* **17**(6):1193–1202 (December 1988), `doi:10.1137/0217075`.
-/

namespace PNP.AR88PPrintableAndKolmogorovCore

/-! ## Section 1: Binary Words, Prefix-Free Pairing, and Binary Naturals -/

/-- A binary string over `{0, 1}` represented as a list of booleans. -/
abbrev Word := List Bool

/-- A decision language over binary words. -/
abbrev Lang := Word → Prop

/-- The unary string `1^n` of length `n`. -/
def unary (n : ℕ) : Word := List.replicate n true

/-- Length of `unary n` equals `n`. -/
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

/-- Unary representation is injective. -/
theorem unary_inj {m n : ℕ} (h : unary m = unary n) : m = n := by
  have := congrArg List.length h
  simpa using this

/-- Every bit of `unary n` is `true`. -/
@[simp] theorem unary_all_id (n : ℕ) : (unary n).all id = true := by
  induction n with
  | zero => rfl
  | succ n _ => simp [unary]

/-- A word whose bits are all `true` is `unary w.length`. -/
theorem eq_unary_of_all_id {w : Word} (h : w.all id = true) : w = unary w.length := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.all_cons, id_eq, Bool.and_eq_true] at h
      rcases h with ⟨hb, hbs⟩
      subst hb
      rw [List.length_cons, unary, List.replicate_succ]
      exact congrArg (List.cons true) (ih hbs)

/-- Canonical word encoding of a boolean (`true ↦ [true]`, `false ↦ []`). -/
def boolWord : Bool → Word
  | true => [true]
  | false => []

/-- `boolWord` is injective. -/
theorem boolWord_inj {b₁ b₂ : Bool} (h : boolWord b₁ = boolWord b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [boolWord] at h ⊢

/-- `boolWord b = [true]` iff `b = true`. -/
@[simp] theorem boolWord_eq_true (b : Bool) : boolWord b = [true] ↔ b = true := by
  cases b <;> simp [boolWord]

/-- `boolWord b = []` iff `b = false`. -/
@[simp] theorem boolWord_eq_nil (b : Bool) : boolWord b = [] ↔ b = false := by
  cases b <;> simp [boolWord]

/-- Length of `boolWord b` is at most `1`. -/
theorem boolWord_length_le (b : Bool) : (boolWord b).length ≤ 1 := by
  cases b <;> simp [boolWord]

/-- Canonical word encoding of an optional word (`none ↦ []`, `some w ↦ true :: w`). -/
def optWord : Option Word → Word
  | none => []
  | some w => true :: w

/-- Prefix-free bit-doubling encoding of a word, terminated by `[true, true]`. -/
def encodeUnaryPrefix : Word → Word
  | [] => [true, true]
  | false :: ws => false :: false :: encodeUnaryPrefix ws
  | true :: ws => false :: true :: encodeUnaryPrefix ws

/-- Exact bit length of `encodeUnaryPrefix w`. -/
@[simp] theorem encodeUnaryPrefix_length (w : Word) :
    (encodeUnaryPrefix w).length = 2 * w.length + 2 := by
  induction w with
  | nil => simp [encodeUnaryPrefix]
  | cons b ws ih =>
      cases b <;> simp [encodeUnaryPrefix, ih] <;> omega

/-- Prefix-free decoder inverse to `encodeUnaryPrefix`. -/
def decodeUnaryPrefix : Word → Option (Word × Word)
  | true :: true :: rest => some ([], rest)
  | false :: false :: rest =>
      match decodeUnaryPrefix rest with
      | some (w, tail) => some (false :: w, tail)
      | none => none
  | false :: true :: rest =>
      match decodeUnaryPrefix rest with
      | some (w, tail) => some (true :: w, tail)
      | none => none
  | _ => none

/-- `decodeUnaryPrefix` recovers `w` and any trailing suffix `rest`. -/
@[simp] theorem decodeUnaryPrefix_append (w rest : Word) :
    decodeUnaryPrefix (encodeUnaryPrefix w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
      cases b <;> simp [encodeUnaryPrefix, decodeUnaryPrefix, ih]

/-- Any successful `decodeUnaryPrefix` consumes at least two bits. -/
theorem decodeUnaryPrefix_length_lt {bits w rest : Word}
    (h : decodeUnaryPrefix bits = some (w, rest)) :
    rest.length + 2 ≤ bits.length ∧ w.length ≤ bits.length := by
  match bits with
  | true :: true :: r =>
      simp only [decodeUnaryPrefix, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | false :: false :: r =>
      simp only [decodeUnaryPrefix] at h
      cases hdec : decodeUnaryPrefix r with
      | none => simp [hdec] at h
      | some p =>
          rw [hdec] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ih := decodeUnaryPrefix_length_lt hdec
          simp only [List.length_cons]
          omega
  | false :: true :: r =>
      simp only [decodeUnaryPrefix] at h
      cases hdec : decodeUnaryPrefix r with
      | none => simp [hdec] at h
      | some p =>
          rw [hdec] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ih := decodeUnaryPrefix_length_lt hdec
          simp only [List.length_cons]
          omega
  | [] => simp [decodeUnaryPrefix] at h
  | [b] => cases b <;> simp [decodeUnaryPrefix] at h
  | true :: false :: r => simp [decodeUnaryPrefix] at h
termination_by bits.length

/-- Self-delimiting pairing of two binary words. -/
def pairWord (a b : Word) : Word := encodeUnaryPrefix a ++ b

/-- Exact length of `pairWord a b`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + 2 + b.length := by
  simp [pairWord]

/-- Inverse of `pairWord`. -/
def unpairWord (w : Word) : Option (Word × Word) := decodeUnaryPrefix w

/-- `unpairWord` is a left inverse of `pairWord`. -/
@[simp] theorem unpairWord_pairWord (a b : Word) :
    unpairWord (pairWord a b) = some (a, b) :=
  decodeUnaryPrefix_append a b

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_inj {a₁ b₁ a₂ b₂ : Word}
    (h : pairWord a₁ b₁ = pairWord a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h1 := congrArg unpairWord h
  simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at h1
  exact h1

/-- Little-endian binary encoding of a natural number without trailing zeros (`0 ↦ []`). -/
def natToBin (n : ℕ) : Word :=
  if h : n = 0 then []
  else (n % 2 == 1) :: natToBin (n / 2)
termination_by n
decreasing_by omega

/-- Little-endian binary decoding to a natural number. -/
def binToNat : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * binToNat bs

/-- `natToBin 0 = []`. -/
@[simp] theorem natToBin_zero : natToBin 0 = [] := by
  rw [natToBin]; simp

/-- Unfolding lemma for `natToBin` on positive arguments. -/
theorem natToBin_pos {n : ℕ} (hn : n ≠ 0) :
    natToBin n = (n % 2 == 1) :: natToBin (n / 2) := by
  rw [natToBin]; simp [hn]

/-- `natToBin 1 = [true]`. -/
theorem natToBin_one : natToBin 1 = [true] := by
  rw [natToBin_pos (by omega)]; simp

/-- `natToBin 2 = [false, true]`. -/
theorem natToBin_two : natToBin 2 = [false, true] := by
  rw [natToBin_pos (by omega)]; simp [natToBin_one]

/-- Length of `natToBin 1` is `1`. -/
@[simp] theorem natToBin_one_length : (natToBin 1).length = 1 := by
  rw [natToBin_one]; rfl

/-- Length of `natToBin 2` is `2`. -/
@[simp] theorem natToBin_two_length : (natToBin 2).length = 2 := by
  rw [natToBin_two]; rfl

/-- `binToNat` is a left inverse of `natToBin`. -/
@[simp] theorem binToNat_natToBin (n : ℕ) : binToNat (natToBin n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hn : n = 0
      · subst hn; simp [binToNat]
      · rw [natToBin_pos hn, binToNat, ih (n / 2) (by omega)]
        rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm] <;> omega

/-- `natToBin` is injective. -/
theorem natToBin_inj {m n : ℕ} (h : natToBin m = natToBin n) : m = n := by
  have := congrArg binToNat h
  simpa using this

/-- Every binary word `w` decodes to a number strictly below `2 ^ w.length`. -/
theorem binToNat_lt_two_pow (w : Word) : binToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [binToNat]
  | cons b bs ih =>
      cases b <;> simp [binToNat, pow_succ] <;> omega

/-- `n < 2 ^ (natToBin n).length`. -/
theorem lt_two_pow_natToBin_length (n : ℕ) : n < 2 ^ (natToBin n).length := by
  simpa using binToNat_lt_two_pow (natToBin n)

/-- Length of `natToBin n` is at most `Nat.log 2 n + 1`. -/
theorem natToBin_length_le (n : ℕ) : (natToBin n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hn : n = 0
      · subst hn; simp
      · by_cases h1 : n = 1
        · subst h1; simp [natToBin_pos]
        · rw [natToBin_pos hn, List.length_cons]
          have hdiv : n / 2 < n := by omega
          have hpos : 0 < n / 2 := by omega
          have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := by
            rw [Nat.log_of_one_lt_of_le (by omega) (by omega)]
          have ih' := ih (n / 2) hdiv
          omega

/-- Length of `natToBin n` is bounded by `n`. -/
theorem natToBin_length_le_self (n : ℕ) : (natToBin n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hn : n = 0
      · subst hn; simp
      · rw [natToBin_pos hn, List.length_cons]
        have := ih (n / 2) (by omega)
        omega

/-- `2 ^ (natToBin n).length ≤ 2 * n + 1` for every natural number `n`. -/
theorem two_pow_natToBin_length_le (n : ℕ) : 2 ^ (natToBin n).length ≤ 2 * n + 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hlen := natToBin_length_le n
    have h1 : 2 ^ (natToBin n).length ≤ 2 ^ (Nat.log 2 n + 1) :=
      Nat.pow_le_pow_right (by omega) hlen
    have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
    rw [pow_succ] at h1
    omega

/-- Monotonicity of `natToBin` length: `m ≤ n → (natToBin m).length ≤ Nat.log 2 (n + 1) + 1`. -/
theorem natToBin_length_le_log_of_le {m n : ℕ} (h : m ≤ n) :
    (natToBin m).length ≤ Nat.log 2 (n + 1) + 1 := by
  calc (natToBin m).length ≤ Nat.log 2 m + 1 := natToBin_length_le m
    _ ≤ Nat.log 2 (n + 1) + 1 := Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1

/-! ## Section 2: Shortlex Bijection (`wordToNat` / `natToWord`) and Encoded Lists -/

/-- Big-endian numeric value of a binary word of fixed length. -/
def lexVal : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + lexVal bs

/-- `lexVal w < 2 ^ w.length`. -/
theorem lexVal_lt (w : Word) : lexVal w < 2 ^ w.length := by
  induction w with
  | nil => simp [lexVal]
  | cons b bs ih =>
      cases b <;> simp [lexVal, pow_succ] <;> omega

/-- Encodes `v < 2^n` as a big-endian `n`-bit binary word. -/
def natToFixedBits : ℕ → ℕ → Word
  | 0, _ => []
  | n + 1, v => (v / 2 ^ n % 2 == 1) :: natToFixedBits n (v % 2 ^ n)

/-- Length of `natToFixedBits n v` is `n`. -/
@[simp] theorem natToFixedBits_length (n v : ℕ) : (natToFixedBits n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [natToFixedBits, ih]

/-- `lexVal` recovers `v` from `natToFixedBits n v` when `v < 2^n`. -/
theorem lexVal_natToFixedBits {n v : ℕ} (hv : v < 2 ^ n) :
    lexVal (natToFixedBits n v) = v := by
  induction n generalizing v with
  | zero =>
      simp only [pow_zero] at hv
      simp [natToFixedBits, lexVal]; omega
  | succ n ih =>
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      have hmod : v % 2 ^ n < 2 ^ n := Nat.mod_lt v hpos
      have hdiv_lt : v / 2 ^ n < 2 := by
        rw [Nat.div_lt_iff_lt_mul hpos]
        simpa [pow_succ, Nat.mul_comm] using hv
      simp only [natToFixedBits, lexVal, natToFixedBits_length, ih hmod]
      have hdm : v = 2 ^ n * (v / 2 ^ n) + v % 2 ^ n := (Nat.div_add_mod v (2 ^ n)).symm
      cases hq : v / 2 ^ n with
      | zero => rw [hq] at hdm; simp; omega
      | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0
          rw [hq] at hdm; simp; omega

/-- `natToFixedBits` recovers `w` from `w.length` and `lexVal w`. -/
theorem natToFixedBits_lexVal (w : Word) : natToFixedBits w.length (lexVal w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      have hlt : lexVal bs < 2 ^ bs.length := lexVal_lt bs
      have hpos : 0 < 2 ^ bs.length := Nat.two_pow_pos bs.length
      simp only [List.length_cons, natToFixedBits, lexVal]
      cases b with
      | false =>
          have hd : lexVal bs / 2 ^ bs.length = 0 := Nat.div_eq_of_lt hlt
          have hm : lexVal bs % 2 ^ bs.length = lexVal bs := Nat.mod_eq_of_lt hlt
          simp [hd, hm, ih]
      | true =>
          have hd : (2 ^ bs.length + lexVal bs) / 2 ^ bs.length = 1 := by
            rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hlt]
          have hm : (2 ^ bs.length + lexVal bs) % 2 ^ bs.length = lexVal bs := by
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
          simp [hd, hm, ih]

/-- Bijective shortlex index of a binary word (`[] ↦ 0, [false] ↦ 1, [true] ↦ 2, ...`). -/
def wordToNat (w : Word) : ℕ := (2 ^ w.length - 1) + lexVal w

/-- Inverse of `wordToNat`, mapping each natural number to its shortlex binary word. -/
def natToWord (k : ℕ) : Word :=
  let len := Nat.log 2 (k + 1)
  natToFixedBits len (k - (2 ^ len - 1))

/-- Lower and upper bounds on `wordToNat w` in terms of `w.length`. -/
theorem wordToNat_bounds (w : Word) :
    2 ^ w.length - 1 ≤ wordToNat w ∧ wordToNat w + 1 < 2 ^ (w.length + 1) := by
  have hlt := lexVal_lt w
  have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  simp only [wordToNat, pow_succ]
  omega

/-- `Nat.log 2 (wordToNat w + 1) = w.length`. -/
theorem log_wordToNat_succ (w : Word) : Nat.log 2 (wordToNat w + 1) = w.length := by
  have ⟨hlo, hhi⟩ := wordToNat_bounds w
  have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) hhi

/-- `natToWord` is a left inverse of `wordToNat`. -/
@[simp] theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w := by
  unfold natToWord
  dsimp only
  rw [log_wordToNat_succ]
  have hsub : wordToNat w - (2 ^ w.length - 1) = lexVal w := by
    unfold wordToNat; omega
  rw [hsub]
  exact natToFixedBits_lexVal w

/-- `wordToNat` is a left inverse of `natToWord`. -/
@[simp] theorem wordToNat_natToWord (k : ℕ) : wordToNat (natToWord k) = k := by
  unfold natToWord wordToNat
  set len := Nat.log 2 (k + 1)
  have hlo : 2 ^ len ≤ k + 1 := Nat.pow_log_le_self 2 (by omega)
  have hhi : k + 1 < 2 ^ (len + 1) := Nat.lt_pow_succ_log_self (by omega) (k + 1)
  have h1 : 1 ≤ 2 ^ len := Nat.one_le_two_pow
  rw [natToFixedBits_length]
  have hlt : k - (2 ^ len - 1) < 2 ^ len := by rw [pow_succ] at hhi; omega
  rw [lexVal_natToFixedBits hlt]
  omega

/-- `wordToNat` is injective. -/
theorem wordToNat_inj {w₁ w₂ : Word} (h : wordToNat w₁ = wordToNat w₂) : w₁ = w₂ := by
  have := congrArg natToWord h
  simpa using this

/-- Length of `natToWord k` is `Nat.log 2 (k + 1)`. -/
@[simp] theorem natToWord_length (k : ℕ) : (natToWord k).length = Nat.log 2 (k + 1) := by
  simp [natToWord]

/-- Words of length `≤ L` correspond exactly to shortlex indices `< 2 ^ (L + 1) - 1`. -/
theorem wordToNat_lt_iff_length_le (w : Word) (L : ℕ) :
    wordToNat w < 2 ^ (L + 1) - 1 ↔ w.length ≤ L := by
  have ⟨hlo, hhi⟩ := wordToNat_bounds w
  have h1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_two_pow
  have h1w : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  constructor
  · intro hlt
    by_contra hgt
    have hge : L + 1 ≤ w.length := by omega
    have hpow : 2 ^ (L + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) hge
    omega
  · intro hle
    have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (L + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hle 1)
    omega

/-- Strict shortlex comparison on binary words. -/
def wordLt (a b : Word) : Bool := decide (wordToNat a < wordToNat b)

/-- Non-strict shortlex comparison on binary words. -/
def wordLe (a b : Word) : Bool := decide (wordToNat a ≤ wordToNat b)

/-- `wordLt` is irreflexive. -/
theorem wordLt_irrefl (a : Word) : wordLt a a = false := by simp [wordLt]

/-- `wordLt` is transitive. -/
theorem wordLt_trans {a b c : Word} (h1 : wordLt a b = true) (h2 : wordLt b c = true) :
    wordLt a c = true := by
  simp only [wordLt, decide_eq_true_eq] at h1 h2 ⊢
  omega

/-- Encodes a list of words via nested self-delimiting pairs. -/
def encodeList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeList ws)

/-- Decodes a word produced by `encodeList` back into a list of words. -/
def decodeList : Word → List Word
  | [] => []
  | bits =>
      match unpairWord bits with
      | some (w, rest) =>
          if _ : rest.length < bits.length then w :: decodeList rest else []
      | none => []
termination_by bits => bits.length

/-- `decodeList` is a left inverse of `encodeList`. -/
@[simp] theorem decodeList_encodeList (L : List Word) : decodeList (encodeList L) = L := by
  induction L with
  | nil => simp [encodeList, decodeList]
  | cons w ws ih =>
      unfold encodeList
      cases hne : pairWord w (encodeList ws) with
      | nil =>
          have hlen := congrArg List.length hne
          simp at hlen
      | cons b bs =>
          have hpair : unpairWord (b :: bs) = some (w, encodeList ws) := by
            rw [← hne, unpairWord_pairWord]
          have hlt : (encodeList ws).length < bs.length + 1 := by
            have hlen := congrArg List.length hne
            simp only [pairWord_length, List.length_cons] at hlen
            omega
          rw [decodeList.eq_def]
          simp [hpair, hlt, ih]

/-- `encodeList L` has length at least `2 * L.length`. -/
theorem two_mul_length_le_encodeList (L : List Word) :
    2 * L.length ≤ (encodeList L).length := by
  induction L with
  | nil => simp [encodeList]
  | cons w ws ih =>
      simp only [encodeList, pairWord_length, List.length_cons]
      omega

/-- Upper bound on `(encodeList L).length` when all elements have length `≤ M`. -/
theorem encodeList_length_le_of_all {L : List Word} {M : ℕ}
    (hM : ∀ w ∈ L, w.length ≤ M) :
    (encodeList L).length ≤ L.length * (2 * M + 2) := by
  induction L with
  | nil => simp [encodeList]
  | cons w ws ih =>
      have hw : w.length ≤ M := hM w (by simp)
      have hws : (encodeList ws).length ≤ ws.length * (2 * M + 2) :=
        ih (fun u hu => hM u (by simp [hu]))
      simp only [encodeList, pairWord_length, List.length_cons]
      nlinarith

/-- Inserts `x` into a strictly `wordLt`-sorted list, deduplicating duplicates. -/
def insertSortedDedup (x : Word) : List Word → List Word
  | [] => [x]
  | y :: ys =>
      if x = y then y :: ys
      else if wordLt x y then x :: y :: ys
      else y :: insertSortedDedup x ys

/-- Membership in `insertSortedDedup x L`. -/
@[simp] theorem mem_insertSortedDedup (x : Word) (L : List Word) (z : Word) :
    z ∈ insertSortedDedup x L ↔ z = x ∨ z ∈ L := by
  induction L with
  | nil => simp [insertSortedDedup]
  | cons y ys ih =>
      unfold insertSortedDedup
      split_ifs with heq hlt
      · subst heq; simp only [List.mem_cons]; tauto
      · simp only [List.mem_cons]
      · simp only [List.mem_cons, ih]; tauto

/-- `insertSortedDedup` preserves strict `wordLt`-sortedness. -/
theorem pairwise_wordLt_insertSortedDedup (x : Word) {L : List Word}
    (hL : L.Pairwise (fun a b => wordLt a b = true)) :
    (insertSortedDedup x L).Pairwise (fun a b => wordLt a b = true) := by
  induction L with
  | nil => simp [insertSortedDedup]
  | cons y ys ih =>
      rw [List.pairwise_cons] at hL
      unfold insertSortedDedup
      split_ifs with heq hlt
      · rw [List.pairwise_cons]; exact hL
      · rw [List.pairwise_cons]
        refine ⟨?_, List.pairwise_cons.mpr hL⟩
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hzy
        · exact hlt
        · exact wordLt_trans hlt (hL.1 z hzy)
      · rw [List.pairwise_cons]
        refine ⟨?_, ih hL.2⟩
        intro z hz
        rw [mem_insertSortedDedup] at hz
        rcases hz with rfl | hzy
        · have hne : wordToNat z ≠ wordToNat y := fun h => heq (wordToNat_inj h)
          simp only [wordLt, decide_eq_true_eq] at hlt ⊢
          omega
        · exact hL.1 z hzy

/-- Any strictly `wordLt`-sorted list is duplicate-free (`Nodup`). -/
theorem nodup_of_pairwise_wordLt {L : List Word}
    (hL : L.Pairwise (fun a b => wordLt a b = true)) : L.Nodup := by
  exact hL.imp (fun {a b} h hab => by subst hab; simp [wordLt_irrefl] at h)

/-- `insertSortedDedup` increases length by at most `1`. -/
theorem insertSortedDedup_length_le (x : Word) (L : List Word) :
    (insertSortedDedup x L).length ≤ L.length + 1 := by
  induction L with
  | nil => simp [insertSortedDedup]
  | cons y ys ih =>
      unfold insertSortedDedup
      split_ifs
      · simp
      · simp
      · simp only [List.length_cons]; omega

/-- Finds the `0`-based index of `x` in `L`, if present. -/
def indexOfWord (x : Word) : List Word → Option ℕ
  | [] => none
  | y :: ys =>
      if x = y then some 0
      else (indexOfWord x ys).map (· + 1)

/-- If `x ∈ L`, `indexOfWord x L = some i` with `L[i]? = some x`. -/
theorem indexOfWord_of_mem {x : Word} {L : List Word} (hx : x ∈ L) :
    ∃ i : ℕ, i < L.length ∧ indexOfWord x L = some i ∧ L[i]? = some x := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
      by_cases hxy : x = y
      · subst hxy
        exact ⟨0, by simp, by simp [indexOfWord], by simp⟩
      · have hmem : x ∈ ys := by
          simp only [List.mem_cons] at hx
          exact hx.resolve_left hxy
        obtain ⟨i, hi, hidx, hget⟩ := ih hmem
        refine ⟨i + 1, by simp; omega, ?_, ?_⟩
        · simp [indexOfWord, hxy, hidx]
        · simpa using hget

/-- If `indexOfWord x L = some i`, then `i < L.length` and `L[i]? = some x`. -/
theorem indexOfWord_some {x : Word} {L : List Word} {i : ℕ}
    (h : indexOfWord x L = some i) : i < L.length ∧ L[i]? = some x := by
  induction L generalizing i with
  | nil => simp [indexOfWord] at h
  | cons y ys ih =>
      unfold indexOfWord at h
      split_ifs at h with hxy
      · subst hxy
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨by simp, by simp⟩
      · cases hrec : indexOfWord x ys with
        | none => simp [hrec] at h
        | some j =>
            rw [hrec] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            obtain ⟨hj, hget⟩ := ih hrec
            exact ⟨by simp; omega, by simpa using hget⟩

/-- If `L` is `Nodup` and `L[i]? = some x`, then `indexOfWord x L = some i`. -/
theorem indexOfWord_eq_of_getElem? {L : List Word} (hnd : L.Nodup) {i : ℕ} {x : Word}
    (hget : L[i]? = some x) : indexOfWord x L = some i := by
  induction L generalizing i with
  | nil => simp at hget
  | cons y ys ih =>
      rw [List.nodup_cons] at hnd
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          simp [indexOfWord]
      | succ j =>
          simp only [List.getElem?_cons_succ] at hget
          have hxys : x ∈ ys := List.mem_of_getElem? hget
          have hxy : x ≠ y := fun heq => hnd.1 (heq ▸ hxys)
          simp [indexOfWord, hxy, ih hnd.2 hget]

/-- If `x ∉ L`, then `indexOfWord x L = none`. -/
theorem indexOfWord_of_not_mem {x : Word} {L : List Word} (hx : x ∉ L) :
    indexOfWord x L = none := by
  induction L with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.mem_cons, not_or] at hx
      simp [indexOfWord, hx.1, ih hx.2]

/-! ## Section 3: Concrete Clocked Word-Program Model (`WProg`) -/

/-- Fixed finite set of linear-time word, binary-arithmetic, and encoded-list primitives. -/
inductive WPrim : Type where
  | fst
  | snd
  | consFalse
  | consTrue
  | tail
  | headBit
  | isNil
  | eqPair
  | appendPair
  | takePair
  | dropPair
  | getBitPair
  | isAllTrue
  | isAllFalse
  | lenUnary
  | lenBin
  | binToUnary
  | replicateFalse
  | natSucc
  | natPred
  | natAdd
  | natSub
  | natMul
  | natDiv2
  | natMod2
  | natLe
  | natLog2
  | natPow
  | natPair
  | natUnpairFst
  | natUnpairSnd
  | wordToNatBin
  | natBinToWord
  | listMem
  | listInsert
  | listFilterLen
  | listNth
  | listIndexOf
  | listLen
  deriving DecidableEq, Repr

/-- Evaluates a `WPrim` operation on a binary word. -/
def evalPrim : WPrim → Word → Word
  | .fst, x => match unpairWord x with | some (a, _) => a | none => []
  | .snd, x => match unpairWord x with | some (_, b) => b | none => []
  | .consFalse, x => false :: x
  | .consTrue, x => true :: x
  | .tail, x => x.tail
  | .headBit, x => match x with | true :: _ => [true] | _ => []
  | .isNil, x => boolWord x.isEmpty
  | .eqPair, x =>
      match unpairWord x with
      | some (a, b) => boolWord (a == b)
      | none => []
  | .appendPair, x =>
      match unpairWord x with
      | some (a, b) => a ++ b
      | none => []
  | .takePair, x =>
      match unpairWord x with
      | some (w, k) => w.take (binToNat k)
      | none => []
  | .dropPair, x =>
      match unpairWord x with
      | some (w, k) => w.drop (binToNat k)
      | none => []
  | .getBitPair, x =>
      match unpairWord x with
      | some (w, j) => boolWord (w[binToNat j]? == some true)
      | none => []
  | .isAllTrue, x => boolWord (x.all id)
  | .isAllFalse, x => boolWord (x.all (!·))
  | .lenUnary, x => unary x.length
  | .lenBin, x => natToBin x.length
  | .binToUnary, x => unary (binToNat x)
  | .replicateFalse, x => List.replicate (binToNat x) false
  | .natSucc, x => natToBin (binToNat x + 1)
  | .natPred, x => natToBin (binToNat x - 1)
  | .natAdd, x =>
      match unpairWord x with
      | some (a, b) => natToBin (binToNat a + binToNat b)
      | none => []
  | .natSub, x =>
      match unpairWord x with
      | some (a, b) => natToBin (binToNat a - binToNat b)
      | none => []
  | .natMul, x =>
      match unpairWord x with
      | some (a, b) => natToBin (binToNat a * binToNat b)
      | none => []
  | .natDiv2, x => natToBin (binToNat x / 2)
  | .natMod2, x => natToBin (binToNat x % 2)
  | .natLe, x =>
      match unpairWord x with
      | some (a, b) => boolWord (decide (binToNat a ≤ binToNat b))
      | none => []
  | .natLog2, x => natToBin (Nat.log 2 (binToNat x))
  | .natPow, x =>
      match unpairWord x with
      | some (a, b) => natToBin (binToNat a ^ binToNat b)
      | none => []
  | .natPair, x =>
      match unpairWord x with
      | some (a, b) => natToBin (Nat.pair (binToNat a) (binToNat b))
      | none => []
  | .natUnpairFst, x => natToBin (Nat.unpair (binToNat x)).1
  | .natUnpairSnd, x => natToBin (Nat.unpair (binToNat x)).2
  | .wordToNatBin, x => natToBin (wordToNat x)
  | .natBinToWord, x => natToWord (binToNat x)
  | .listMem, x =>
      match unpairWord x with
      | some (w, lW) => boolWord (decide (w ∈ decodeList lW))
      | none => []
  | .listInsert, x =>
      match unpairWord x with
      | some (w, lW) => encodeList (insertSortedDedup w (decodeList lW))
      | none => []
  | .listFilterLen, x =>
      match unpairWord x with
      | some (lW, nB) => encodeList ((decodeList lW).filter (fun w => w.length == binToNat nB))
      | none => []
  | .listNth, x =>
      match unpairWord x with
      | some (lW, iB) => optWord ((decodeList lW)[binToNat iB]?)
      | none => []
  | .listIndexOf, x =>
      match unpairWord x with
      | some (w, lW) => optWord ((indexOfWord w (decodeList lW)).map natToBin)
      | none => []
  | .listLen, x => natToBin (decodeList x).length

/-- Numeric tag of a `WPrim` constructor. -/
def primToNat : WPrim → ℕ
  | .fst => 0 | .snd => 1 | .consFalse => 2 | .consTrue => 3 | .tail => 4
  | .headBit => 5 | .isNil => 6 | .eqPair => 7 | .appendPair => 8 | .takePair => 9
  | .dropPair => 10 | .getBitPair => 11 | .isAllTrue => 12 | .isAllFalse => 13
  | .lenUnary => 14 | .lenBin => 15 | .binToUnary => 16 | .replicateFalse => 17
  | .natSucc => 18 | .natPred => 19 | .natAdd => 20 | .natSub => 21 | .natMul => 22
  | .natDiv2 => 23 | .natMod2 => 24 | .natLe => 25 | .natLog2 => 26 | .natPow => 27
  | .natPair => 28 | .natUnpairFst => 29 | .natUnpairSnd => 30
  | .wordToNatBin => 31 | .natBinToWord => 32
  | .listMem => 33 | .listInsert => 34 | .listFilterLen => 35
  | .listNth => 36 | .listIndexOf => 37 | .listLen => 38

/-- Inverse of `primToNat`. -/
def natToPrim : ℕ → Option WPrim
  | 0 => some .fst | 1 => some .snd | 2 => some .consFalse | 3 => some .consTrue
  | 4 => some .tail | 5 => some .headBit | 6 => some .isNil | 7 => some .eqPair
  | 8 => some .appendPair | 9 => some .takePair | 10 => some .dropPair
  | 11 => some .getBitPair | 12 => some .isAllTrue | 13 => some .isAllFalse
  | 14 => some .lenUnary | 15 => some .lenBin | 16 => some .binToUnary
  | 17 => some .replicateFalse | 18 => some .natSucc | 19 => some .natPred
  | 20 => some .natAdd | 21 => some .natSub | 22 => some .natMul | 23 => some .natDiv2
  | 24 => some .natMod2 | 25 => some .natLe | 26 => some .natLog2 | 27 => some .natPow
  | 28 => some .natPair | 29 => some .natUnpairFst | 30 => some .natUnpairSnd
  | 31 => some .wordToNatBin | 32 => some .natBinToWord
  | 33 => some .listMem | 34 => some .listInsert | 35 => some .listFilterLen
  | 36 => some .listNth | 37 => some .listIndexOf | 38 => some .listLen
  | _ => none

/-- `natToPrim` is a left inverse of `primToNat`. -/
@[simp] theorem natToPrim_primToNat (op : WPrim) : natToPrim (primToNat op) = some op := by
  cases op <;> rfl

/-- Concrete syntactic clocked word-program AST (`WProg`). -/
inductive WProg : Type where
  | id
  | const (w : Word)
  | prim (op : WPrim)
  | seq (p₁ p₂ : WProg)
  | pair (p₁ p₂ : WProg)
  | ifNonEmpty (cond thn els : WProg)
  | iter (countExpr body : WProg)
  | sim (progExpr inputExpr budgetExpr : WProg)
  deriving DecidableEq, Repr

/-- Prefix-free bitstring encoding of a `WProg`. -/
def encodeProg : WProg → Word
  | .id => [false, false, false]
  | .const w => [false, false, true] ++ encodeUnaryPrefix w
  | .prim op => [false, true, false] ++ encodeUnaryPrefix (natToBin (primToNat op))
  | .seq p₁ p₂ => [false, true, true] ++ encodeProg p₁ ++ encodeProg p₂
  | .pair p₁ p₂ => [true, false, false] ++ encodeProg p₁ ++ encodeProg p₂
  | .ifNonEmpty c t e =>
      [true, false, true] ++ encodeProg c ++ encodeProg t ++ encodeProg e
  | .iter n b => [true, true, false] ++ encodeProg n ++ encodeProg b
  | .sim p y b =>
      [true, true, true] ++ encodeProg p ++ encodeProg y ++ encodeProg b

/-- Prefix-free decoder for `encodeProg`, returning the decoded `WProg` and remaining bits. -/
def decodeProg : Word → Option (WProg × Word)
  | false :: false :: false :: rest => some (.id, rest)
  | false :: false :: true :: rest =>
      match decodeUnaryPrefix rest with
      | some (w, tail) => some (.const w, tail)
      | none => none
  | false :: true :: false :: rest =>
      match decodeUnaryPrefix rest with
      | some (nb, tail) =>
          match natToPrim (binToNat nb) with
          | some op => some (.prim op, tail)
          | none => none
      | none => none
  | false :: true :: true :: rest =>
      match decodeProg rest with
      | some (p₁, r₁) =>
          if _ : r₁.length < rest.length then
            match decodeProg r₁ with
            | some (p₂, r₂) => some (.seq p₁ p₂, r₂)
            | none => none
          else none
      | none => none
  | true :: false :: false :: rest =>
      match decodeProg rest with
      | some (p₁, r₁) =>
          if _ : r₁.length < rest.length then
            match decodeProg r₁ with
            | some (p₂, r₂) => some (.pair p₁ p₂, r₂)
            | none => none
          else none
      | none => none
  | true :: false :: true :: rest =>
      match decodeProg rest with
      | some (c, r₁) =>
          if _ : r₁.length < rest.length then
            match decodeProg r₁ with
            | some (t, r₂) =>
                if _ : r₂.length < r₁.length then
                  match decodeProg r₂ with
                  | some (e, r₃) => some (.ifNonEmpty c t e, r₃)
                  | none => none
                else none
            | none => none
          else none
      | none => none
  | true :: true :: false :: rest =>
      match decodeProg rest with
      | some (n, r₁) =>
          if _ : r₁.length < rest.length then
            match decodeProg r₁ with
            | some (b, r₂) => some (.iter n b, r₂)
            | none => none
          else none
      | none => none
  | true :: true :: true :: rest =>
      match decodeProg rest with
      | some (p, r₁) =>
          if _ : r₁.length < rest.length then
            match decodeProg r₁ with
            | some (y, r₂) =>
                if _ : r₂.length < r₁.length then
                  match decodeProg r₂ with
                  | some (b, r₃) => some (.sim p y b, r₃)
                  | none => none
                else none
            | none => none
          else none
      | none => none
  | _ => none
termination_by bits => bits.length

/-- Every successful `decodeProg` consumes at least 3 bits. -/
theorem decodeProg_length_lt {bits : Word} {p : WProg} {rest : Word}
    (h : decodeProg bits = some (p, rest)) : rest.length + 3 ≤ bits.length := by
  match bits with
  | false :: false :: false :: r =>
      simp only [decodeProg, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | false :: false :: true :: r =>
      simp only [decodeProg] at h
      cases hd : decodeUnaryPrefix r with
      | none => simp [hd] at h
      | some wp =>
          rw [hd] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hlt := (decodeUnaryPrefix_length_lt hd).1
          simp only [List.length_cons]
          omega
  | false :: true :: false :: r =>
      simp only [decodeProg] at h
      cases hd : decodeUnaryPrefix r with
      | none => simp [hd] at h
      | some wp =>
          rcases wp with ⟨nb, tail⟩
          simp only [hd] at h
          cases hp : natToPrim (binToNat nb) with
          | none => simp [hp] at h
          | some op =>
              simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hlt := (decodeUnaryPrefix_length_lt hd).1
              simp only [List.length_cons]
              omega
  | false :: true :: true :: r =>
      simp only [decodeProg] at h
      cases h1 : decodeProg r with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨q1, r1⟩
          simp only [h1] at h
          split_ifs at h with hlt1
          · cases h2 : decodeProg r1 with
            | none => simp [h2] at h
            | some p2 =>
                rcases p2 with ⟨q2, r2⟩
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have ih1 := decodeProg_length_lt h1
                have ih2 := decodeProg_length_lt h2
                simp only [List.length_cons]
                omega
  | true :: false :: false :: r =>
      simp only [decodeProg] at h
      cases h1 : decodeProg r with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨q1, r1⟩
          simp only [h1] at h
          split_ifs at h with hlt1
          · cases h2 : decodeProg r1 with
            | none => simp [h2] at h
            | some p2 =>
                rcases p2 with ⟨q2, r2⟩
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have ih1 := decodeProg_length_lt h1
                have ih2 := decodeProg_length_lt h2
                simp only [List.length_cons]
                omega
  | true :: false :: true :: r =>
      simp only [decodeProg] at h
      cases h1 : decodeProg r with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨q1, r1⟩
          simp only [h1] at h
          split_ifs at h with hlt1
          · cases h2 : decodeProg r1 with
            | none => simp [h2] at h
            | some p2 =>
                rcases p2 with ⟨q2, r2⟩
                simp only [h2] at h
                split_ifs at h with hlt2
                · cases h3 : decodeProg r2 with
                  | none => simp [h3] at h
                  | some p3 =>
                      rcases p3 with ⟨q3, r3⟩
                      simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      have ih1 := decodeProg_length_lt h1
                      have ih2 := decodeProg_length_lt h2
                      have ih3 := decodeProg_length_lt h3
                      simp only [List.length_cons]
                      omega
  | true :: true :: false :: r =>
      simp only [decodeProg] at h
      cases h1 : decodeProg r with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨q1, r1⟩
          simp only [h1] at h
          split_ifs at h with hlt1
          · cases h2 : decodeProg r1 with
            | none => simp [h2] at h
            | some p2 =>
                rcases p2 with ⟨q2, r2⟩
                simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                have ih1 := decodeProg_length_lt h1
                have ih2 := decodeProg_length_lt h2
                simp only [List.length_cons]
                omega
  | true :: true :: true :: r =>
      simp only [decodeProg] at h
      cases h1 : decodeProg r with
      | none => simp [h1] at h
      | some p1 =>
          rcases p1 with ⟨q1, r1⟩
          simp only [h1] at h
          split_ifs at h with hlt1
          · cases h2 : decodeProg r1 with
            | none => simp [h2] at h
            | some p2 =>
                rcases p2 with ⟨q2, r2⟩
                simp only [h2] at h
                split_ifs at h with hlt2
                · cases h3 : decodeProg r2 with
                  | none => simp [h3] at h
                  | some p3 =>
                      rcases p3 with ⟨q3, r3⟩
                      simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      have ih1 := decodeProg_length_lt h1
                      have ih2 := decodeProg_length_lt h2
                      have ih3 := decodeProg_length_lt h3
                      simp only [List.length_cons]
                      omega
  | [] => simp [decodeProg] at h
  | [b] => cases b <;> simp [decodeProg] at h
  | [b₁, b₂] => cases b₁ <;> cases b₂ <;> simp [decodeProg] at h
termination_by bits.length

/-- Every encoded `WProg` has length at least `3`. -/
theorem encodeProg_length_ge (p : WProg) : 3 ≤ (encodeProg p).length := by
  cases p <;> simp [encodeProg]

/-- Prefix-free round-trip theorem: `decodeProg (encodeProg p ++ rest) = some (p, rest)`. -/
@[simp] theorem decodeProg_encodeProg (p : WProg) (rest : Word) :
    decodeProg (encodeProg p ++ rest) = some (p, rest) := by
  induction p generalizing rest with
  | id => simp [encodeProg, decodeProg]
  | const w =>
      simp only [encodeProg, List.cons_append, List.nil_append, decodeProg,
        decodeUnaryPrefix_append]
  | prim op =>
      simp only [encodeProg, List.cons_append, List.nil_append, decodeProg,
        decodeUnaryPrefix_append, binToNat_natToBin, natToPrim_primToNat]
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [encodeProg, List.append_assoc, List.cons_append, List.nil_append]
      rw [decodeProg, ih₁ (encodeProg p₂ ++ rest)]
      have hlt : (encodeProg p₂ ++ rest).length < (encodeProg p₁ ++ (encodeProg p₂ ++ rest)).length := by
        have := encodeProg_length_ge p₁
        simp only [List.length_append]
        omega
      simp only [hlt, ↓reduceDIte, ih₂ rest]
  | pair p₁ p₂ ih₁ ih₂ =>
      simp only [encodeProg, List.append_assoc, List.cons_append, List.nil_append]
      rw [decodeProg, ih₁ (encodeProg p₂ ++ rest)]
      have hlt : (encodeProg p₂ ++ rest).length < (encodeProg p₁ ++ (encodeProg p₂ ++ rest)).length := by
        have := encodeProg_length_ge p₁
        simp only [List.length_append]
        omega
      simp only [hlt, ↓reduceDIte, ih₂ rest]
  | ifNonEmpty c t e ihc iht ihe =>
      simp only [encodeProg, List.append_assoc, List.cons_append, List.nil_append]
      rw [decodeProg, ihc (encodeProg t ++ (encodeProg e ++ rest))]
      have hlt1 : (encodeProg t ++ (encodeProg e ++ rest)).length <
          (encodeProg c ++ (encodeProg t ++ (encodeProg e ++ rest))).length := by
        have := encodeProg_length_ge c
        simp only [List.length_append]
        omega
      simp only [hlt1, ↓reduceDIte]
      rw [iht (encodeProg e ++ rest)]
      have hlt2 : (encodeProg e ++ rest).length <
          (encodeProg t ++ (encodeProg e ++ rest)).length := by
        have := encodeProg_length_ge t
        simp only [List.length_append]
        omega
      simp only [hlt2, ↓reduceDIte, ihe rest]
  | iter n b ihn ihb =>
      simp only [encodeProg, List.append_assoc, List.cons_append, List.nil_append]
      rw [decodeProg, ihn (encodeProg b ++ rest)]
      have hlt : (encodeProg b ++ rest).length < (encodeProg n ++ (encodeProg b ++ rest)).length := by
        have := encodeProg_length_ge n
        simp only [List.length_append]
        omega
      simp only [hlt, ↓reduceDIte, ihb rest]
  | sim p y b ihp ihy ihb =>
      simp only [encodeProg, List.append_assoc, List.cons_append, List.nil_append]
      rw [decodeProg, ihp (encodeProg y ++ (encodeProg b ++ rest))]
      have hlt1 : (encodeProg y ++ (encodeProg b ++ rest)).length <
          (encodeProg p ++ (encodeProg y ++ (encodeProg b ++ rest))).length := by
        have := encodeProg_length_ge p
        simp only [List.length_append]
        omega
      simp only [hlt1, ↓reduceDIte]
      rw [ihy (encodeProg b ++ rest)]
      have hlt2 : (encodeProg b ++ rest).length <
          (encodeProg y ++ (encodeProg b ++ rest)).length := by
        have := encodeProg_length_ge y
        simp only [List.length_append]
        omega
      simp only [hlt2, ↓reduceDIte, ihb rest]

mutual

/-- Clocked step-counting evaluator for `WProg`: returns `some (output, exactCost)` iff `p`
halts on `x` within `fuel` steps. -/
def evalW : ℕ → WProg → Word → Option (Word × ℕ)
  | 0, _, _ => none
  | _ + 1, .id, x => some (x, 1)
  | fuel' + 1, .const w, _ =>
      let need := w.length + 1
      if need ≤ fuel' + 1 then some (w, need) else none
  | fuel' + 1, .prim op, x =>
      let y := evalPrim op x
      let need := x.length + y.length + 1
      if need ≤ fuel' + 1 then some (y, need) else none
  | fuel' + 1, .seq p₁ p₂, x =>
      match evalW fuel' p₁ x with
      | none => none
      | some (y₁, c₁) =>
          match evalW (fuel' - c₁) p₂ y₁ with
          | none => none
          | some (y₂, c₂) => some (y₂, c₁ + c₂ + 1)
  | fuel' + 1, .pair p₁ p₂, x =>
      match evalW fuel' p₁ x with
      | none => none
      | some (y₁, c₁) =>
          match evalW (fuel' - c₁) p₂ x with
          | none => none
          | some (y₂, c₂) =>
              let res := pairWord y₁ y₂
              let need := c₁ + c₂ + res.length + 1
              if need ≤ fuel' + 1 then some (res, need) else none
  | fuel' + 1, .ifNonEmpty cond thn els, x =>
      match evalW fuel' cond x with
      | none => none
      | some (b, c₁) =>
          let branch := if b.isEmpty then els else thn
          match evalW (fuel' - c₁) branch x with
          | none => none
          | some (y, c₂) => some (y, c₁ + c₂ + 1)
  | fuel' + 1, .iter countExpr body, x =>
      match evalW fuel' countExpr x with
      | none => none
      | some (cntW, c₀) =>
          match iterLoop (fuel' - c₀) (binToNat cntW) body x with
          | none => none
          | some (res, c₁) => some (res, c₀ + c₁ + 1)
  | fuel' + 1, .sim progExpr inputExpr budgetExpr, x =>
      match evalW fuel' progExpr x with
      | none => none
      | some (d, c₁) =>
          match evalW (fuel' - c₁) inputExpr x with
          | none => none
          | some (y, c₂) =>
              match evalW (fuel' - c₁ - c₂) budgetExpr x with
              | none => none
              | some (bW, c₃) =>
                  let bud := binToNat bW
                  let overhead := 2 * d.length + y.length + 3
                  let need := c₁ + c₂ + c₃ + bud + overhead
                  if _ : need ≤ fuel' then
                    let res :=
                      match decodeProg d with
                      | some (q, rest) =>
                          match evalW bud q (pairWord rest y) with
                          | some (w, _) => true :: w
                          | none => []
                      | none => []
                    some (res, need + 1)
                  else none
termination_by fuel _ _ => fuel

/-- Bounded loop helper for `WProg.iter`, decreasing `fuel` strictly on each step. -/
def iterLoop : ℕ → ℕ → WProg → Word → Option (Word × ℕ)
  | 0, _, _, _ => none
  | _ + 1, 0, _, s => some (s, 1)
  | fuel' + 1, k + 1, body, s =>
      match evalW fuel' body s with
      | none => none
      | some (s', c₁) =>
          match iterLoop (fuel' - c₁) k body s' with
          | none => none
          | some (res, c₂) => some (res, c₁ + c₂ + 1)
termination_by fuel _ _ _ => fuel

end

/-- Universal prefix-free clocked evaluator `runUniv d y budget`. -/
def runUniv (d y : Word) (budget : ℕ) : Option Word :=
  match decodeProg d with
  | some (q, rest) => (evalW budget q (pairWord rest y)).map Prod.fst
  | none => none

/-- Combined invariant proved by strong induction on `fuel`:
1. reported cost lies in `[1, fuel]`;
2. exact output length satisfies `y.length ≤ x.length + cost`;
3. evaluation is monotone and returns the identical `(y, cost)` for all `fuel' ≥ fuel`. -/
theorem evalW_and_iterLoop_invariants (fuel : ℕ) :
    (∀ (p : WProg) (x y : Word) (cost : ℕ),
      evalW fuel p x = some (y, cost) →
      1 ≤ cost ∧ cost ≤ fuel ∧ y.length ≤ x.length + cost ∧
      ∀ fuel', fuel ≤ fuel' → evalW fuel' p x = some (y, cost)) ∧
    (∀ (k : ℕ) (body : WProg) (s y : Word) (cost : ℕ),
      iterLoop fuel k body s = some (y, cost) →
      1 ≤ cost ∧ cost ≤ fuel ∧ y.length ≤ s.length + cost ∧
      ∀ fuel', fuel ≤ fuel' → iterLoop fuel' k body s = some (y, cost)) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      cases fuel with
      | zero =>
          constructor
          · intro p x y cost h; simp [evalW] at h
          · intro k body s y cost h; simp [iterLoop] at h
      | succ fuel' =>
          have ihE : ∀ m ≤ fuel', ∀ (p : WProg) (x y : Word) (cost : ℕ),
              evalW m p x = some (y, cost) →
              1 ≤ cost ∧ cost ≤ m ∧ y.length ≤ x.length + cost ∧
              ∀ f', m ≤ f' → evalW f' p x = some (y, cost) :=
            fun m hm => (ih m (by omega)).1
          have ihL : ∀ m ≤ fuel', ∀ (k : ℕ) (body : WProg) (s y : Word) (cost : ℕ),
              iterLoop m k body s = some (y, cost) →
              1 ≤ cost ∧ cost ≤ m ∧ y.length ≤ s.length + cost ∧
              ∀ f', m ≤ f' → iterLoop f' k body s = some (y, cost) :=
            fun m hm => (ih m (by omega)).2
          constructor
          · intro p x y cost h
            cases p with
            | id =>
                simp only [evalW, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                refine ⟨by omega, by omega, by omega, ?_⟩
                intro f' hf'
                cases f' with | zero => omega | succ f'' => simp [evalW]
            | const w =>
                simp only [evalW] at h
                split_ifs at h with hle
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                refine ⟨by omega, hle, by omega, ?_⟩
                intro f' hf'
                cases f' with
                | zero => omega
                | succ f'' =>
                    simp only [evalW]
                    simp [show w.length + 1 ≤ f'' + 1 by omega]
            | prim op =>
                simp only [evalW] at h
                split_ifs at h with hle
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                refine ⟨by omega, hle, by omega, ?_⟩
                intro f' hf'
                cases f' with
                | zero => omega
                | succ f'' =>
                    simp only [evalW]
                    simp [show x.length + (evalPrim op x).length + 1 ≤ f'' + 1 by omega]
            | seq p₁ p₂ =>
                simp only [evalW] at h
                cases h1 : evalW fuel' p₁ x with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨y1, c1⟩
                    simp only [h1] at h
                    cases h2 : evalW (fuel' - c1) p₂ y1 with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨y2, c2⟩
                        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        obtain ⟨h1a, h1b, h1c, h1m⟩ := ihE fuel' (le_refl _) p₁ x y1 c1 h1
                        obtain ⟨h2a, h2b, h2c, h2m⟩ :=
                          ihE (fuel' - c1) (Nat.sub_le _ _) p₂ y1 y2 c2 h2
                        refine ⟨by omega, by omega, by omega, ?_⟩
                        intro f' hf'
                        cases f' with
                        | zero => omega
                        | succ f'' =>
                            simp only [evalW, h1m f'' (by omega), h2m (f'' - c1) (by omega)]
            | pair p₁ p₂ =>
                simp only [evalW] at h
                cases h1 : evalW fuel' p₁ x with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨y1, c1⟩
                    simp only [h1] at h
                    cases h2 : evalW (fuel' - c1) p₂ x with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨y2, c2⟩
                        simp only [h2] at h
                        split_ifs at h with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        obtain ⟨h1a, h1b, h1c, h1m⟩ := ihE fuel' (le_refl _) p₁ x y1 c1 h1
                        obtain ⟨h2a, h2b, h2c, h2m⟩ :=
                          ihE (fuel' - c1) (Nat.sub_le _ _) p₂ x y2 c2 h2
                        refine ⟨by omega, hle, by omega, ?_⟩
                        intro f' hf'
                        cases f' with
                        | zero => omega
                        | succ f'' =>
                            have hm1 := h1m f'' (by omega)
                            have hm2 := h2m (f'' - c1) (by omega)
                            have hle' : c1 + c2 + (pairWord y1 y2).length + 1 ≤ f'' + 1 := by omega
                            simp only [evalW, hm1, hm2, hle', ↓reduceIte]
            | ifNonEmpty cond thn els =>
                simp only [evalW] at h
                cases h1 : evalW fuel' cond x with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨y1, c1⟩
                    simp only [h1] at h
                    cases h2 : evalW (fuel' - c1) (if y1.isEmpty = true then els else thn) x with
                    | none => simp only [h2] at h; cases h
                    | some r2 =>
                        rcases r2 with ⟨y2, c2⟩
                        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        obtain ⟨h1a, h1b, h1c, h1m⟩ := ihE fuel' (le_refl _) cond x y1 c1 h1
                        obtain ⟨h2a, h2b, h2c, h2m⟩ :=
                          ihE (fuel' - c1) (Nat.sub_le _ _) _ x y2 c2 h2
                        refine ⟨by omega, by omega, by omega, ?_⟩
                        intro f' hf'
                        cases f' with
                        | zero => omega
                        | succ f'' =>
                            have hm1 := h1m f'' (by omega)
                            have hm2 := h2m (f'' - c1) (by omega)
                            simp only [evalW, hm1, hm2]
            | iter countExpr body =>
                simp only [evalW] at h
                cases h1 : evalW fuel' countExpr x with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨y1, c1⟩
                    simp only [h1] at h
                    cases h2 : iterLoop (fuel' - c1) (binToNat y1) body x with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨y2, c2⟩
                        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        obtain ⟨h1a, h1b, h1c, h1m⟩ :=
                          ihE fuel' (le_refl _) countExpr x y1 c1 h1
                        obtain ⟨h2a, h2b, h2c, h2m⟩ :=
                          ihL (fuel' - c1) (Nat.sub_le _ _) (binToNat y1) body x y2 c2 h2
                        refine ⟨by omega, by omega, by omega, ?_⟩
                        intro f' hf'
                        cases f' with
                        | zero => omega
                        | succ f'' =>
                            simp only [evalW, h1m f'' (by omega), h2m (f'' - c1) (by omega)]
            | sim pE yE bE =>
                simp only [evalW] at h
                cases h1 : evalW fuel' pE x with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨y1, c1⟩
                    simp only [h1] at h
                    cases h2 : evalW (fuel' - c1) yE x with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨y2, c2⟩
                        simp only [h2] at h
                        cases h3 : evalW (fuel' - c1 - c2) bE x with
                        | none => simp [h3] at h
                        | some r3 =>
                            rcases r3 with ⟨y3, c3⟩
                            simp only [h3] at h
                            split_ifs at h with hle
                            simp only [Option.some.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, rfl⟩
                            obtain ⟨h1a, h1b, h1c, h1m⟩ :=
                              ihE fuel' (le_refl _) pE x y1 c1 h1
                            obtain ⟨h2a, h2b, h2c, h2m⟩ :=
                              ihE (fuel' - c1) (Nat.sub_le _ _) yE x y2 c2 h2
                            obtain ⟨h3a, h3b, h3c, h3m⟩ :=
                              ihE (fuel' - c1 - c2) (by omega) bE x y3 c3 h3
                            have hlen : (match decodeProg y1 with
                                | some (q, rest) =>
                                    match evalW (binToNat y3) q (pairWord rest y2) with
                                    | some (w, _) => true :: w
                                    | none => []
                                | none => []).length ≤
                                x.length + (c1 + c2 + c3 + binToNat y3 +
                                  (2 * y1.length + y2.length + 3) + 1) := by
                              cases hdec : decodeProg y1 with
                              | none => simp
                              | some qr =>
                                  rcases qr with ⟨q, rest⟩
                                  dsimp only
                                  have hrl : rest.length + 3 ≤ y1.length :=
                                    decodeProg_length_lt hdec
                                  cases hev : evalW (binToNat y3) q (pairWord rest y2) with
                                  | none => simp
                                  | some wc =>
                                      rcases wc with ⟨w, cw⟩
                                      dsimp only
                                      have hbud : binToNat y3 ≤ fuel' := by omega
                                      obtain ⟨_, hwb, hwl, _⟩ :=
                                        ihE (binToNat y3) hbud q (pairWord rest y2) w cw hev
                                      simp only [pairWord_length] at hwl
                                      simp only [List.length_cons]
                                      omega
                            refine ⟨by omega, by omega, hlen, ?_⟩
                            intro f' hf'
                            cases f' with
                            | zero => omega
                            | succ f'' =>
                                have hm1 := h1m f'' (by omega)
                                have hm2 := h2m (f'' - c1) (by omega)
                                have hm3 := h3m (f'' - c1 - c2) (by omega)
                                simp only [evalW, hm1, hm2, hm3]
                                simp [show c1 + c2 + c3 + binToNat y3 +
                                  (2 * y1.length + y2.length + 3) ≤ f'' by omega]
          · intro k body s y cost h
            cases k with
            | zero =>
                simp only [iterLoop, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                refine ⟨by omega, by omega, by omega, ?_⟩
                intro f' hf'
                cases f' with | zero => omega | succ f'' => simp [iterLoop]
            | succ k' =>
                simp only [iterLoop] at h
                cases h1 : evalW fuel' body s with
                | none => simp [h1] at h
                | some r1 =>
                    rcases r1 with ⟨y1, c1⟩
                    simp only [h1] at h
                    cases h2 : iterLoop (fuel' - c1) k' body y1 with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨y2, c2⟩
                        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, rfl⟩
                        obtain ⟨h1a, h1b, h1c, h1m⟩ :=
                          ihE fuel' (le_refl _) body s y1 c1 h1
                        obtain ⟨h2a, h2b, h2c, h2m⟩ :=
                          ihL (fuel' - c1) (Nat.sub_le _ _) k' body y1 y2 c2 h2
                        refine ⟨by omega, by omega, by omega, ?_⟩
                        intro f' hf'
                        cases f' with
                        | zero => omega
                        | succ f'' =>
                            simp only [iterLoop, h1m f'' (by omega), h2m (f'' - c1) (by omega)]

/-- Reported cost of `evalW` is bounded by the fuel budget. -/
theorem evalW_cost_le {fuel : ℕ} {p : WProg} {x y : Word} {cost : ℕ}
    (h : evalW fuel p x = some (y, cost)) : cost ≤ fuel :=
  (evalW_and_iterLoop_invariants fuel).1 p x y cost h |>.2.1

/-- Output length of `evalW` is bounded by `x.length + cost`. -/
theorem evalW_output_len_le {fuel : ℕ} {p : WProg} {x y : Word} {cost : ℕ}
    (h : evalW fuel p x = some (y, cost)) : y.length ≤ x.length + cost :=
  (evalW_and_iterLoop_invariants fuel).1 p x y cost h |>.2.2.1

/-- `evalW` is monotone in fuel and yields identical output and cost. -/
theorem evalW_mono {fuel fuel' : ℕ} {p : WProg} {x y : Word} {cost : ℕ}
    (h : evalW fuel p x = some (y, cost)) (hle : fuel ≤ fuel') :
    evalW fuel' p x = some (y, cost) :=
  (evalW_and_iterLoop_invariants fuel).1 p x y cost h |>.2.2.2 fuel' hle

/-- `iterLoop` is monotone in fuel. -/
theorem iterLoop_mono {fuel fuel' k : ℕ} {body : WProg} {s y : Word} {cost : ℕ}
    (h : iterLoop fuel k body s = some (y, cost)) (hle : fuel ≤ fuel') :
    iterLoop fuel' k body s = some (y, cost) :=
  (evalW_and_iterLoop_invariants fuel).2 k body s y cost h |>.2.2.2 fuel' hle

/-- `ComputesIn p x y bound` states that `p` on `x` halts with output `y` within `bound` steps. -/
def ComputesIn (p : WProg) (x y : Word) (bound : ℕ) : Prop :=
  ∃ cost : ℕ, evalW bound p x = some (y, cost)

/-- `ComputesIn` is monotone in the step budget. -/
theorem ComputesIn.mono {p : WProg} {x y : Word} {b₁ b₂ : ℕ}
    (h : ComputesIn p x y b₁) (hle : b₁ ≤ b₂) : ComputesIn p x y b₂ := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, evalW_mono hc hle⟩

/-- `ComputesIn` is deterministic across arbitrary step budgets. -/
theorem ComputesIn.det {p : WProg} {x y₁ y₂ : Word} {b₁ b₂ : ℕ}
    (h₁ : ComputesIn p x y₁ b₁) (h₂ : ComputesIn p x y₂ b₂) : y₁ = y₂ := by
  rcases h₁ with ⟨c₁, hc₁⟩
  rcases h₂ with ⟨c₂, hc₂⟩
  have hm₁ := evalW_mono hc₁ (Nat.le_max_left b₁ b₂)
  have hm₂ := evalW_mono hc₂ (Nat.le_max_right b₁ b₂)
  rw [hm₁] at hm₂
  exact (Prod.mk.inj (Option.some.inj hm₂)).1

/-- Output length bound for `ComputesIn`. -/
theorem ComputesIn.output_len_le {p : WProg} {x y : Word} {b : ℕ}
    (h : ComputesIn p x y b) : y.length ≤ x.length + b := by
  rcases h with ⟨c, hc⟩
  have h1 := evalW_output_len_le hc
  have h2 := evalW_cost_le hc
  omega

/-- `ComputesIn` rule for `WProg.id`. -/
theorem ComputesIn.id {x : Word} {b : ℕ} (hb : 1 ≤ b) : ComputesIn .id x x b := by
  cases b with | zero => omega | succ b' => exact ⟨1, by simp [evalW]⟩

/-- `ComputesIn` rule for `WProg.const`. -/
theorem ComputesIn.const {w x : Word} {b : ℕ} (hb : w.length + 1 ≤ b) :
    ComputesIn (.const w) x w b := by
  cases b with
  | zero => omega
  | succ b' => exact ⟨w.length + 1, by simp [evalW, hb]⟩

/-- `ComputesIn` rule for `WProg.prim`. -/
theorem ComputesIn.prim {op : WPrim} {x : Word} {b : ℕ}
    (hb : x.length + (evalPrim op x).length + 1 ≤ b) :
    ComputesIn (.prim op) x (evalPrim op x) b := by
  cases b with
  | zero => omega
  | succ b' => exact ⟨x.length + (evalPrim op x).length + 1, by simp [evalW, hb]⟩

/-- `ComputesIn` rule for `WProg.seq`. -/
theorem ComputesIn.seq {p₁ p₂ : WProg} {x y₁ y₂ : Word} {b₁ b₂ b : ℕ}
    (h₁ : ComputesIn p₁ x y₁ b₁) (h₂ : ComputesIn p₂ y₁ y₂ b₂) (hb : b₁ + b₂ + 1 ≤ b) :
    ComputesIn (.seq p₁ p₂) x y₂ b := by
  rcases h₁ with ⟨c₁, hc₁⟩
  rcases h₂ with ⟨c₂, hc₂⟩
  have hc₁le := evalW_cost_le hc₁
  cases b with
  | zero => omega
  | succ b' =>
      have hm1 := evalW_mono hc₁ (by omega : b₁ ≤ b')
      have hm2 := evalW_mono hc₂ (by omega : b₂ ≤ b' - c₁)
      exact ⟨c₁ + c₂ + 1, by simp only [evalW, hm1, hm2]⟩

/-- `ComputesIn` rule for `WProg.pair`. -/
theorem ComputesIn.pair {p₁ p₂ : WProg} {x y₁ y₂ : Word} {b₁ b₂ b : ℕ}
    (h₁ : ComputesIn p₁ x y₁ b₁) (h₂ : ComputesIn p₂ x y₂ b₂)
    (hb : b₁ + b₂ + (pairWord y₁ y₂).length + 1 ≤ b) :
    ComputesIn (.pair p₁ p₂) x (pairWord y₁ y₂) b := by
  rcases h₁ with ⟨c₁, hc₁⟩
  rcases h₂ with ⟨c₂, hc₂⟩
  have hc₁le := evalW_cost_le hc₁
  have hc₂le := evalW_cost_le hc₂
  cases b with
  | zero => omega
  | succ b' =>
      have hm1 := evalW_mono hc₁ (by omega : b₁ ≤ b')
      have hm2 := evalW_mono hc₂ (by omega : b₂ ≤ b' - c₁)
      have hle' : c₁ + c₂ + (pairWord y₁ y₂).length + 1 ≤ b' + 1 := by omega
      exact ⟨c₁ + c₂ + (pairWord y₁ y₂).length + 1,
        by simp only [evalW, hm1, hm2, hle', ↓reduceIte]⟩

/-- `ComputesIn` rule for `WProg.ifNonEmpty` when the condition is non-empty. -/
theorem ComputesIn.ifTrue {cond thn els : WProg} {x w y : Word} {bc bt b : ℕ}
    (hc : ComputesIn cond x w bc) (hw : w.isEmpty = false)
    (ht : ComputesIn thn x y bt) (hb : bc + bt + 1 ≤ b) :
    ComputesIn (.ifNonEmpty cond thn els) x y b := by
  rcases hc with ⟨c₁, hc₁⟩
  rcases ht with ⟨c₂, hc₂⟩
  have hc₁le := evalW_cost_le hc₁
  cases b with
  | zero => omega
  | succ b' =>
      have hm1 := evalW_mono hc₁ (by omega : bc ≤ b')
      have hm2 := evalW_mono hc₂ (by omega : bt ≤ b' - c₁)
      exact ⟨c₁ + c₂ + 1, by simp only [evalW, hm1, hw, Bool.false_eq_true, ↓reduceIte, hm2]⟩

/-- `ComputesIn` rule for `WProg.ifNonEmpty` when the condition is empty. -/
theorem ComputesIn.ifFalse {cond thn els : WProg} {x y : Word} {bc be b : ℕ}
    (hc : ComputesIn cond x [] bc)
    (he : ComputesIn els x y be) (hb : bc + be + 1 ≤ b) :
    ComputesIn (.ifNonEmpty cond thn els) x y b := by
  rcases hc with ⟨c₁, hc₁⟩
  rcases he with ⟨c₂, hc₂⟩
  have hc₁le := evalW_cost_le hc₁
  cases b with
  | zero => omega
  | succ b' =>
      have hm1 := evalW_mono hc₁ (by omega : bc ≤ b')
      have hm2 := evalW_mono hc₂ (by omega : be ≤ b' - c₁)
      exact ⟨c₁ + c₂ + 1, by simp only [evalW, hm1, List.isEmpty_nil, ↓reduceIte, hm2]⟩

/-- Step-bound induction lemma for `iterLoop`. -/
theorem iterLoop_computes {body : WProg} {k B : ℕ} {s : ℕ → Word}
    (hstep : ∀ i < k, ComputesIn body (s i) (s (i + 1)) B) :
    ∃ cost : ℕ, iterLoop (k * (B + 1) + 1) k body (s 0) = some (s k, cost) := by
  induction k generalizing s with
  | zero => exact ⟨1, by simp [iterLoop]⟩
  | succ k ih =>
      obtain ⟨c₁, hc₁⟩ := hstep 0 (Nat.zero_lt_succ k)
      have hc₁le := evalW_cost_le hc₁
      obtain ⟨c₂, hc₂⟩ := ih (s := fun i => s (i + 1)) (fun i hi => hstep (i + 1) (by omega))
      have hfuel : (k + 1) * (B + 1) + 1 = (B + (k * (B + 1) + 1)) + 1 := by ring
      rw [hfuel]
      have hm1 := evalW_mono hc₁ (by omega : B ≤ B + (k * (B + 1) + 1))
      have hm2 := iterLoop_mono hc₂
        (by omega : k * (B + 1) + 1 ≤ B + (k * (B + 1) + 1) - c₁)
      exact ⟨c₁ + c₂ + 1, by simp only [iterLoop, hm1, hm2]⟩

/-- `ComputesIn` rule for `WProg.iter`. -/
theorem ComputesIn.iter {cnt body : WProg} {x : Word} {k bc B b : ℕ} {s : ℕ → Word}
    (hs0 : s 0 = x)
    (hcnt : ComputesIn cnt x (natToBin k) bc)
    (hstep : ∀ i < k, ComputesIn body (s i) (s (i + 1)) B)
    (hb : bc + k * (B + 1) + 2 ≤ b) :
    ComputesIn (.iter cnt body) x (s k) b := by
  rcases hcnt with ⟨c₀, hc₀⟩
  have hc₀le := evalW_cost_le hc₀
  obtain ⟨c₁, hc₁⟩ := iterLoop_computes hstep
  rw [hs0] at hc₁
  cases b with
  | zero => omega
  | succ b' =>
      have hm0 := evalW_mono hc₀ (by omega : bc ≤ b')
      have hm1 := iterLoop_mono hc₁ (by omega : k * (B + 1) + 1 ≤ b' - c₀)
      exact ⟨c₀ + c₁ + 1, by simp only [evalW, hm0, binToNat_natToBin, hm1]⟩

/-- `ComputesIn` rule for `WProg.sim`. -/
theorem ComputesIn.sim {pE yE bE : WProg} {x d y : Word} {bud b₁ b₂ b₃ b : ℕ}
    (hp : ComputesIn pE x d b₁) (hy : ComputesIn yE x y b₂)
    (hbud : ComputesIn bE x (natToBin bud) b₃)
    (hb : b₁ + b₂ + b₃ + bud + 2 * d.length + y.length + 4 ≤ b) :
    ComputesIn (.sim pE yE bE) x (optWord (runUniv d y bud)) b := by
  rcases hp with ⟨c₁, hc₁⟩
  rcases hy with ⟨c₂, hc₂⟩
  rcases hbud with ⟨c₃, hc₃⟩
  have hc₁le := evalW_cost_le hc₁
  have hc₂le := evalW_cost_le hc₂
  have hc₃le := evalW_cost_le hc₃
  cases b with
  | zero => omega
  | succ b' =>
      have hm1 := evalW_mono hc₁ (by omega : b₁ ≤ b')
      have hm2 := evalW_mono hc₂ (by omega : b₂ ≤ b' - c₁)
      have hm3 := evalW_mono hc₃ (by omega : b₃ ≤ b' - c₁ - c₂)
      refine ⟨c₁ + c₂ + c₃ + bud + (2 * d.length + y.length + 3) + 1, ?_⟩
      simp only [evalW, hm1, hm2, hm3, binToNat_natToBin]
      have hneed : c₁ + c₂ + c₃ + bud + (2 * d.length + y.length + 3) ≤ b' := by omega
      simp only [hneed, ↓reduceDIte]
      congr 2
      unfold runUniv optWord
      cases decodeProg d with
      | none => rfl
      | some qr =>
          rcases qr with ⟨q, rest⟩
          cases hev : evalW bud q (pairWord rest y) <;> simp [hev]

/-! ## Section 4: Polynomial / Exponential Bounds and Reusable `WProg` Combinators -/

/-- Strictly positive polynomial bound `PolyBound c d n = (c + 1) * (n + 2) ^ d`. -/
def PolyBound (c d n : ℕ) : ℕ := (c + 1) * (n + 2) ^ d

/-- Strictly positive exponential bound `ExpBound c n = 2 ^ ((c + 1) * (n + 1))`. -/
def ExpBound (c n : ℕ) : ℕ := 2 ^ ((c + 1) * (n + 1))

/-- `PolyBound` is positive. -/
theorem polyBound_pos (c d n : ℕ) : 1 ≤ PolyBound c d n := by
  unfold PolyBound
  have h : 1 ≤ (n + 2) ^ d := Nat.one_le_pow d (n + 2) (by omega)
  nlinarith

/-- `PolyBound` is monotone in `n`. -/
theorem polyBound_mono_n {c d m n : ℕ} (h : m ≤ n) : PolyBound c d m ≤ PolyBound c d n := by
  unfold PolyBound
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)

/-- `PolyBound` is monotone in `c` and `d`. -/
theorem polyBound_mono {c₁ c₂ d₁ d₂ n : ℕ} (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂) :
    PolyBound c₁ d₁ n ≤ PolyBound c₂ d₂ n := by
  unfold PolyBound
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) hd)

/-- `n + 2 ≤ PolyBound 0 1 n`. -/
theorem add_two_le_polyBound (n : ℕ) : n + 2 ≤ PolyBound 0 1 n := by
  simp [PolyBound]

/-- Sum of two `PolyBound`s is bounded by a single `PolyBound`. -/
theorem polyBound_add_le (c₁ d₁ c₂ d₂ n : ℕ) :
    PolyBound c₁ d₁ n + PolyBound c₂ d₂ n ≤ PolyBound (c₁ + c₂ + 1) (max d₁ d₂) n := by
  have h1 : PolyBound c₁ d₁ n ≤ (c₁ + 1) * (n + 2) ^ max d₁ d₂ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have h2 : PolyBound c₂ d₂ n ≤ (c₂ + 1) * (n + 2) ^ max d₁ d₂ :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  unfold PolyBound at h1 h2 ⊢
  nlinarith

/-- Product of two `PolyBound`s is bounded by a single `PolyBound`. -/
theorem polyBound_mul_le (c₁ d₁ c₂ d₂ n : ℕ) :
    PolyBound c₁ d₁ n * PolyBound c₂ d₂ n ≤ PolyBound ((c₁ + 1) * (c₂ + 1)) (d₁ + d₂) n := by
  unfold PolyBound
  have hpow : (n + 2) ^ (d₁ + d₂) = (n + 2) ^ d₁ * (n + 2) ^ d₂ := pow_add _ _ _
  rw [hpow]
  have hle : (c₁ + 1) * (c₂ + 1) ≤ (c₁ + 1) * (c₂ + 1) + 1 := by omega
  nlinarith [Nat.one_le_pow d₁ (n + 2) (by omega), Nat.one_le_pow d₂ (n + 2) (by omega)]

/-- Composition of two `PolyBound`s is bounded by a single `PolyBound`. -/
theorem polyBound_comp_le (c₁ d₁ c₂ d₂ n : ℕ) :
    PolyBound c₁ d₁ (PolyBound c₂ d₂ n) ≤
      PolyBound ((c₁ + 1) * (c₂ + 3) ^ d₁) (d₁ * d₂) n := by
  unfold PolyBound
  have hbase : (c₂ + 1) * (n + 2) ^ d₂ + 2 ≤ (c₂ + 3) * (n + 2) ^ d₂ := by
    have h1 : 1 ≤ (n + 2) ^ d₂ := Nat.one_le_pow d₂ (n + 2) (by omega)
    nlinarith
  have hpow : ((c₂ + 1) * (n + 2) ^ d₂ + 2) ^ d₁ ≤ ((c₂ + 3) * (n + 2) ^ d₂) ^ d₁ :=
    Nat.pow_le_pow_left hbase d₁
  rw [mul_pow, ← pow_mul, Nat.mul_comm d₂ d₁] at hpow
  have hle : (c₁ + 1) * (c₂ + 3) ^ d₁ ≤ (c₁ + 1) * (c₂ + 3) ^ d₁ + 1 := by omega
  calc (c₁ + 1) * ((c₂ + 1) * (n + 2) ^ d₂ + 2) ^ d₁
      ≤ (c₁ + 1) * ((c₂ + 3) ^ d₁ * (n + 2) ^ (d₁ * d₂)) := Nat.mul_le_mul_left _ hpow
    _ = ((c₁ + 1) * (c₂ + 3) ^ d₁) * (n + 2) ^ (d₁ * d₂) := by ring
    _ ≤ ((c₁ + 1) * (c₂ + 3) ^ d₁ + 1) * (n + 2) ^ (d₁ * d₂) := Nat.mul_le_mul_right _ hle

/-- `ExpBound` is monotone in `c` and `n`. -/
theorem expBound_mono {c₁ c₂ n₁ n₂ : ℕ} (hc : c₁ ≤ c₂) (hn : n₁ ≤ n₂) :
    ExpBound c₁ n₁ ≤ ExpBound c₂ n₂ := by
  unfold ExpBound
  exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by omega) (by omega))

/-- Every polynomial is eventually (in fact everywhere with a suitable exponent) dominated
by `ExpBound`. -/
theorem polyBound_le_expBound (c d n : ℕ) :
    PolyBound c d n ≤ ExpBound (c + 2 * d + 2) n := by
  unfold PolyBound ExpBound
  have h1 : n + 2 ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => decide
    | succ k ih =>
        rw [pow_succ]
        have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        omega
  have h2 : (n + 2) ^ d ≤ 2 ^ (d * (n + 1)) := by
    calc (n + 2) ^ d ≤ (2 ^ (n + 1)) ^ d := Nat.pow_le_pow_left h1 d
      _ = 2 ^ ((n + 1) * d) := (pow_mul 2 (n + 1) d).symm
      _ = 2 ^ (d * (n + 1)) := by rw [Nat.mul_comm]
  have h3 : c + 1 ≤ 2 ^ (c + 1) := by
    have := Nat.lt_two_pow_self (n := c + 1)
    omega
  have h4 : c + 1 ≤ 2 ^ ((c + 1) * (n + 1)) :=
    le_trans h3 (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
  calc (c + 1) * (n + 2) ^ d
      ≤ 2 ^ ((c + 1) * (n + 1)) * 2 ^ (d * (n + 1)) := Nat.mul_le_mul h4 h2
    _ = 2 ^ ((c + 1) * (n + 1) + d * (n + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ ((c + 2 * d + 2 + 1) * (n + 1)) :=
        Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- Reusable `WProg` that maps `natToBin n` to `natToBin (PolyBound c d n)`. -/
def polyBoundProg (c d : ℕ) : WProg :=
  .seq
    (.pair
      (.const (natToBin (c + 1)))
      (.seq
        (.pair
          (.seq (.pair .id (.const (natToBin 2))) (.prim .natAdd))
          (.const (natToBin d)))
        (.prim .natPow)))
    (.prim .natMul)

/-- Exact correctness and polynomial time bound of `polyBoundProg c d`. -/
theorem polyBoundProg_computes (c d n : ℕ) :
    ComputesIn (polyBoundProg c d) (natToBin n) (natToBin (PolyBound c d n))
      (20 * (natToBin n).length + 20 * (natToBin (PolyBound c d n)).length +
        20 * (natToBin (c + 1)).length + 20 * (natToBin d).length + 80) := by
  have hadd : ComputesIn (.seq (.pair .id (.const (natToBin 2))) (.prim .natAdd))
      (natToBin n) (natToBin (n + 2))
      (5 * (natToBin n).length + 2 * (natToBin (n + 2)).length + 20) := by
    have h1 : ComputesIn (.pair .id (.const (natToBin 2))) (natToBin n)
        (pairWord (natToBin n) (natToBin 2)) (2 * (natToBin n).length + 12) :=
      ComputesIn.pair (ComputesIn.id (b := 1) (le_refl 1))
        (ComputesIn.const (b := 3) (by simp))
        (by simp [pairWord_length]; omega)
    have h2 : ComputesIn (.prim .natAdd) (pairWord (natToBin n) (natToBin 2))
        (natToBin (n + 2))
        (2 * (natToBin n).length + (natToBin (n + 2)).length + 6) := by
      have hp := ComputesIn.prim (op := .natAdd) (x := pairWord (natToBin n) (natToBin 2))
        (b := 2 * (natToBin n).length + (natToBin (n + 2)).length + 6) (by
          simp [evalPrim, pairWord_length]; omega)
      simpa [evalPrim] using hp
    exact ComputesIn.seq h1 h2 (by omega)
  have hpow : ComputesIn
      (.seq (.pair (.seq (.pair .id (.const (natToBin 2))) (.prim .natAdd)) (.const (natToBin d)))
        (.prim .natPow))
      (natToBin n) (natToBin ((n + 2) ^ d))
      (10 * (natToBin n).length + 6 * (natToBin (n + 2)).length +
        4 * (natToBin d).length + 2 * (natToBin ((n + 2) ^ d)).length + 35) := by
    have h1 : ComputesIn
        (.pair (.seq (.pair .id (.const (natToBin 2))) (.prim .natAdd)) (.const (natToBin d)))
        (natToBin n) (pairWord (natToBin (n + 2)) (natToBin d))
        (5 * (natToBin n).length + 4 * (natToBin (n + 2)).length + 2 * (natToBin d).length + 26) :=
      ComputesIn.pair hadd (ComputesIn.const (le_refl _)) (by simp [pairWord_length]; omega)
    have h2 : ComputesIn (.prim .natPow) (pairWord (natToBin (n + 2)) (natToBin d))
        (natToBin ((n + 2) ^ d))
        (2 * (natToBin (n + 2)).length + (natToBin d).length +
          (natToBin ((n + 2) ^ d)).length + 4) := by
      have hp := ComputesIn.prim (op := .natPow) (x := pairWord (natToBin (n + 2)) (natToBin d))
        (b := 2 * (natToBin (n + 2)).length + (natToBin d).length +
          (natToBin ((n + 2) ^ d)).length + 4) (by simp [evalPrim, pairWord_length]; omega)
      simpa [evalPrim] using hp
    exact ComputesIn.seq h1 h2 (by omega)
  have hpair : ComputesIn
      (.pair (.const (natToBin (c + 1)))
        (.seq (.pair (.seq (.pair .id (.const (natToBin 2))) (.prim .natAdd))
          (.const (natToBin d))) (.prim .natPow)))
      (natToBin n) (pairWord (natToBin (c + 1)) (natToBin ((n + 2) ^ d)))
      (10 * (natToBin n).length + 6 * (natToBin (n + 2)).length + 4 * (natToBin d).length +
        3 * (natToBin ((n + 2) ^ d)).length + 3 * (natToBin (c + 1)).length + 42) :=
    ComputesIn.pair (ComputesIn.const (le_refl _)) hpow (by simp [pairWord_length]; omega)
  have hmul : ComputesIn (.prim .natMul)
      (pairWord (natToBin (c + 1)) (natToBin ((n + 2) ^ d)))
      (natToBin (PolyBound c d n))
      (2 * (natToBin (c + 1)).length + (natToBin ((n + 2) ^ d)).length +
        (natToBin (PolyBound c d n)).length + 4) := by
    have hp := ComputesIn.prim (op := .natMul)
      (x := pairWord (natToBin (c + 1)) (natToBin ((n + 2) ^ d)))
      (b := 2 * (natToBin (c + 1)).length + (natToBin ((n + 2) ^ d)).length +
        (natToBin (PolyBound c d n)).length + 4) (by
        simp [evalPrim, pairWord_length, PolyBound]; omega)
    simpa [evalPrim, PolyBound] using hp
  have hlen1 : (natToBin (n + 2)).length ≤ (natToBin n).length + 3 := by
    have h1 := natToBin_length_le (n + 2)
    have h2 : n + 2 ≤ 2 ^ ((natToBin n).length + 2) := by
      have hn := lt_two_pow_natToBin_length n
      have hp : 1 ≤ 2 ^ (natToBin n).length := Nat.one_le_two_pow
      rw [pow_succ, pow_succ]
      omega
    have hlog : Nat.log 2 (n + 2) ≤ (natToBin n).length + 2 := by
      by_contra hgt
      have hge : (natToBin n).length + 3 ≤ Nat.log 2 (n + 2) := by omega
      have hle := Nat.pow_log_le_self 2 (by omega : n + 2 ≠ 0)
      have hpow : 2 ^ ((natToBin n).length + 3) ≤ 2 ^ Nat.log 2 (n + 2) :=
        Nat.pow_le_pow_right (by omega) hge
      rw [pow_succ] at hpow
      omega
    omega
  have hlen2 : (natToBin ((n + 2) ^ d)).length ≤ (natToBin (PolyBound c d n)).length + 1 := by
    have hle : (n + 2) ^ d ≤ PolyBound c d n := by
      unfold PolyBound
      exact Nat.le_mul_of_pos_left _ (by omega)
    have h1 := natToBin_length_le ((n + 2) ^ d)
    have h2 := lt_two_pow_natToBin_length (PolyBound c d n)
    have hlog : Nat.log 2 ((n + 2) ^ d) ≤ (natToBin (PolyBound c d n)).length := by
      by_contra hgt
      have hge : (natToBin (PolyBound c d n)).length + 1 ≤ Nat.log 2 ((n + 2) ^ d) := by omega
      have hp1 := Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.pow_pos (n := d) (by omega : 0 < n + 2)))
      have hp2 : 2 ^ ((natToBin (PolyBound c d n)).length + 1) ≤
          2 ^ Nat.log 2 ((n + 2) ^ d) := Nat.pow_le_pow_right (by omega) hge
      rw [pow_succ] at hp2
      omega
    omega
  exact ComputesIn.seq hpair hmul (by omega)

/-- Convenient linear-in-`n` budget corollary for `polyBoundProg c d`. -/
theorem polyBoundProg_computes_poly (c d n : ℕ) :
    ComputesIn (polyBoundProg c d) (natToBin n) (natToBin (PolyBound c d n))
      (20 * n + 20 * (d * (n + 2) + c + 2) + 20 * (c + 1) + 20 * d + 120) := by
  refine (polyBoundProg_computes c d n).mono ?_
  have h1 : (natToBin n).length ≤ n := natToBin_length_le_self n
  have h2 : (natToBin (c + 1)).length ≤ c + 1 := natToBin_length_le_self (c + 1)
  have h3 : (natToBin d).length ≤ d := natToBin_length_le_self d
  have h4 : (natToBin (PolyBound c d n)).length ≤ d * (n + 2) + c + 2 := by
    have hlog := natToBin_length_le (PolyBound c d n)
    have hlt : PolyBound c d n < 2 ^ (d * (n + 2) + c + 1) := by
      unfold PolyBound
      have ha : c + 1 < 2 ^ (c + 1) := Nat.lt_two_pow_self
      have hb : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
      have hc : (n + 2) ^ d ≤ (2 ^ (n + 2)) ^ d := Nat.pow_le_pow_left (le_of_lt hb) d
      rw [← pow_mul, Nat.mul_comm (n + 2) d] at hc
      calc (c + 1) * (n + 2) ^ d < 2 ^ (c + 1) * 2 ^ (d * (n + 2)) := by
            have hpos : 0 < (n + 2) ^ d := Nat.pow_pos (by omega)
            have h1 : (c + 1) * (n + 2) ^ d < 2 ^ (c + 1) * (n + 2) ^ d :=
              Nat.mul_lt_mul_of_pos_right ha hpos
            have h2 : 2 ^ (c + 1) * (n + 2) ^ d ≤ 2 ^ (c + 1) * 2 ^ (d * (n + 2)) :=
              Nat.mul_le_mul_left _ hc
            exact lt_of_lt_of_le h1 h2
        _ = 2 ^ (d * (n + 2) + c + 1) := by rw [← pow_add]; congr 1; omega
    have hlg : Nat.log 2 (PolyBound c d n) < d * (n + 2) + c + 1 :=
      Nat.log_lt_of_lt_pow (Nat.ne_of_gt (polyBound_pos c d n)) hlt
    omega
  omega

/-- Reusable `WProg` that maps `natToBin n` to `natToBin (ExpBound c n)`. -/
def expBoundProg (c : ℕ) : WProg :=
  .seq
    (.pair
      (.const (natToBin 2))
      (.seq
        (.pair (.const (natToBin (c + 1))) (.prim .natSucc))
        (.prim .natMul)))
    (.prim .natPow)

/-- Exact correctness and runtime bound of `expBoundProg c`. -/
theorem expBoundProg_computes (c n : ℕ) :
    ComputesIn (expBoundProg c) (natToBin n) (natToBin (ExpBound c n))
      (12 * (natToBin n).length + 12 * (c + 1) * (n + 1) + 20 * (c + 1) + 60) := by
  have hsucc : ComputesIn (.prim .natSucc) (natToBin n) (natToBin (n + 1))
      ((natToBin n).length + (natToBin (n + 1)).length + 1) := by
    have hp := ComputesIn.prim (op := .natSucc) (x := natToBin n)
      (b := (natToBin n).length + (natToBin (n + 1)).length + 1) (by simp [evalPrim])
    simpa [evalPrim] using hp
  have hp1 : ComputesIn (.pair (.const (natToBin (c + 1))) (.prim .natSucc))
      (natToBin n) (pairWord (natToBin (c + 1)) (natToBin (n + 1)))
      ((natToBin n).length + 2 * (natToBin (n + 1)).length + 3 * (natToBin (c + 1)).length + 6) :=
    ComputesIn.pair (ComputesIn.const (le_refl _)) hsucc (by simp [pairWord_length]; omega)
  have hmul : ComputesIn (.prim .natMul)
      (pairWord (natToBin (c + 1)) (natToBin (n + 1)))
      (natToBin ((c + 1) * (n + 1)))
      (2 * (natToBin (c + 1)).length + (natToBin (n + 1)).length +
        (natToBin ((c + 1) * (n + 1))).length + 4) := by
    have hp := ComputesIn.prim (op := .natMul)
      (x := pairWord (natToBin (c + 1)) (natToBin (n + 1)))
      (b := 2 * (natToBin (c + 1)).length + (natToBin (n + 1)).length +
        (natToBin ((c + 1) * (n + 1))).length + 4) (by simp [evalPrim, pairWord_length]; omega)
    simpa [evalPrim] using hp
  have hprod : ComputesIn (.seq (.pair (.const (natToBin (c + 1))) (.prim .natSucc)) (.prim .natMul))
      (natToBin n) (natToBin ((c + 1) * (n + 1)))
      ((natToBin n).length + 3 * (natToBin (n + 1)).length + 5 * (natToBin (c + 1)).length +
        (natToBin ((c + 1) * (n + 1))).length + 12) :=
    ComputesIn.seq hp1 hmul (by omega)
  have hp2 : ComputesIn
      (.pair (.const (natToBin 2))
        (.seq (.pair (.const (natToBin (c + 1))) (.prim .natSucc)) (.prim .natMul)))
      (natToBin n) (pairWord (natToBin 2) (natToBin ((c + 1) * (n + 1))))
      ((natToBin n).length + 3 * (natToBin (n + 1)).length + 5 * (natToBin (c + 1)).length +
        2 * (natToBin ((c + 1) * (n + 1))).length + 24) :=
    ComputesIn.pair (ComputesIn.const (b := 3) (by simp)) hprod
      (by simp [pairWord_length]; omega)
  have hpow : ComputesIn (.prim .natPow)
      (pairWord (natToBin 2) (natToBin ((c + 1) * (n + 1))))
      (natToBin (ExpBound c n))
      ((natToBin ((c + 1) * (n + 1))).length + (natToBin (ExpBound c n)).length + 10) := by
    have hp := ComputesIn.prim (op := .natPow)
      (x := pairWord (natToBin 2) (natToBin ((c + 1) * (n + 1))))
      (b := (natToBin ((c + 1) * (n + 1))).length + (natToBin (ExpBound c n)).length + 10) (by
        simp [evalPrim, pairWord_length, ExpBound]; omega)
    simpa [evalPrim, ExpBound] using hp
  have hlen1 : (natToBin (n + 1)).length ≤ (natToBin n).length + 2 := by
    have h1 := natToBin_length_le (n + 1)
    have hn := lt_two_pow_natToBin_length n
    have hlog : Nat.log 2 (n + 1) ≤ (natToBin n).length + 1 := by
      by_contra hgt
      have hge : (natToBin n).length + 2 ≤ Nat.log 2 (n + 1) := by omega
      have hp1 := Nat.pow_log_le_self 2 (by omega : n + 1 ≠ 0)
      have hp2 : 2 ^ ((natToBin n).length + 2) ≤ 2 ^ Nat.log 2 (n + 1) :=
        Nat.pow_le_pow_right (by omega) hge
      rw [pow_succ, pow_succ] at hp2
      have := Nat.one_le_two_pow (n := (natToBin n).length)
      omega
    omega
  have hlen2 : (natToBin (c + 1)).length ≤ c + 1 := natToBin_length_le_self (c + 1)
  have hlen3 : (natToBin ((c + 1) * (n + 1))).length ≤ (c + 1) * (n + 1) :=
    natToBin_length_le_self _
  have hlen4 : (natToBin (ExpBound c n)).length ≤ (c + 1) * (n + 1) + 1 := by
    unfold ExpBound
    have := natToBin_length_le (2 ^ ((c + 1) * (n + 1)))
    rw [Nat.log_pow (by omega)] at this
    exact this
  exact ComputesIn.seq hp2 hpow (by nlinarith)

/-! ## Section 5: Complexity Classes, Sparseness, `P`-Printability, and `K^p[O(log n), poly]` -/

/-- Polynomial-time decidable languages (`P`) over concrete `WProg`. -/
def InP (S : Lang) : Prop :=
  ∃ (p : WProg) (c d : ℕ), ∀ x : Word,
    ∃ b : Bool, ComputesIn p x (boolWord b) (PolyBound c d x.length) ∧ (b = true ↔ S x)

/-- Polynomial-time computable total functions (`FP`) over concrete `WProg`. -/
def InFP (f : Word → Word) : Prop :=
  ∃ (p : WProg) (c d : ℕ), ∀ x : Word, ComputesIn p x (f x) (PolyBound c d x.length)

/-- Unambiguous polynomial time (`UP`): at most one accepting witness per input. -/
def InUP (S : Lang) : Prop :=
  ∃ (V : WProg) (c d cw dw : ℕ),
    (∀ x w : Word, w.length ≤ PolyBound cw dw x.length →
      ∃ b : Bool, ComputesIn V (pairWord x w) (boolWord b) (PolyBound c d x.length)) ∧
    (∀ x : Word, S x ↔
      ∃ w : Word, w.length ≤ PolyBound cw dw x.length ∧
        ComputesIn V (pairWord x w) [true] (PolyBound c d x.length)) ∧
    (∀ x w₁ w₂ : Word,
      w₁.length ≤ PolyBound cw dw x.length → w₂.length ≤ PolyBound cw dw x.length →
      ComputesIn V (pairWord x w₁) [true] (PolyBound c d x.length) →
      ComputesIn V (pairWord x w₂) [true] (PolyBound c d x.length) →
      w₁ = w₂)

/-- Linear-exponential deterministic time `E = DTIME(2^{O(n)})` over `WProg`. -/
def InE (S : Lang) : Prop :=
  ∃ (p : WProg) (c : ℕ), ∀ x : Word,
    ∃ b : Bool, ComputesIn p x (boolWord b) (ExpBound c x.length) ∧ (b = true ↔ S x)

/-- Unambiguous linear-exponential time `UE = UTIME(2^{O(n)})` over `WProg`. -/
def InUE (S : Lang) : Prop :=
  ∃ (V : WProg) (c cw : ℕ),
    (∀ x w : Word, w.length ≤ ExpBound cw x.length →
      ∃ b : Bool, ComputesIn V (pairWord x w) (boolWord b) (ExpBound c x.length)) ∧
    (∀ x : Word, S x ↔
      ∃ w : Word, w.length ≤ ExpBound cw x.length ∧
        ComputesIn V (pairWord x w) [true] (ExpBound c x.length)) ∧
    (∀ x w₁ w₂ : Word,
      w₁.length ≤ ExpBound cw x.length → w₂.length ≤ ExpBound cw x.length →
      ComputesIn V (pairWord x w₁) [true] (ExpBound c x.length) →
      ComputesIn V (pairWord x w₂) [true] (ExpBound c x.length) →
      w₁ = w₂)

/-- A language is sparse if every length slice `S^{=n}` is covered by a list of
polynomially many words. -/
def IsSparse (S : Lang) : Prop :=
  ∃ (c d : ℕ), ∀ n : ℕ, ∃ L : List Word,
    L.length ≤ PolyBound c d n ∧ ∀ w : Word, w.length = n → S w → w ∈ L

/-- A language is `1`-sparse if every length slice `S^{=n}` contains at most one word. -/
def IsOneSparse (S : Lang) : Prop :=
  ∀ n : ℕ, ∀ x y : Word, x.length = n → y.length = n → S x → S y → x = y

/-- A language is a tally set if every member is of the form `1^n`. -/
def IsTally (S : Lang) : Prop :=
  ∀ x : Word, S x → ∃ n : ℕ, x = unary n

/-- Every tally set is `1`-sparse. -/
theorem isOneSparse_of_isTally {S : Lang} (hT : IsTally S) : IsOneSparse S := by
  intro n x y hx hy hSx hSy
  obtain ⟨m₁, rfl⟩ := hT x hSx
  obtain ⟨m₂, rfl⟩ := hT y hSy
  simp only [unary_length] at hx hy
  rw [hx, hy]

/-- Every `1`-sparse set is sparse. -/
theorem isSparse_of_isOneSparse {S : Lang} (h1 : IsOneSparse S) : IsSparse S := by
  refine ⟨0, 0, fun n => ?_⟩
  by_cases hex : ∃ w : Word, w.length = n ∧ S w
  · rcases hex with ⟨w, hwl, hSw⟩
    refine ⟨[w], by simp [PolyBound], fun u hul hSu => ?_⟩
    simp [h1 n u w hul hwl hSu hSw]
  · refine ⟨[], by simp [PolyBound], fun u hul hSu => ?_⟩
    exact False.elim (hex ⟨u, hul, hSu⟩)

/-- Canonical `P`-printability specification: on `1^n`, a `WProg` prints the strictly
shortlex-sorted, duplicate-free encoded list of `{w ∈ S | |w| ≤ n}` in polynomial time. -/
def IsPPrintable (S : Lang) : Prop :=
  ∃ (p : WProg) (c d : ℕ), ∀ n : ℕ, ∃ L : List Word,
    L.Pairwise (fun a b => wordLt a b = true) ∧
    (∀ w : Word, w ∈ L ↔ w.length ≤ n ∧ S w) ∧
    ComputesIn p (unary n) (encodeList L) (PolyBound c d n)

/-- `P`-rankability: a polynomial-time `WProg` computes the exact count of `w ∈ S` with
`wordLe w x`. -/
def IsPRankable (S : Lang) : Prop :=
  ∃ (p : WProg) (c d : ℕ), ∀ x : Word, ∃ r : ℕ,
    (∃ L : List Word, L.Nodup ∧ L.length = r ∧
      (∀ w : Word, w ∈ L ↔ wordToNat w ≤ wordToNat x ∧ S w)) ∧
    ComputesIn p x (natToBin r) (PolyBound c d x.length)

/-- Polynomial-time isomorphism (`P`-isomorphism): `FP` bijection with `FP` inverse
preserving language membership. -/
def PIsomorphic (S T : Lang) : Prop :=
  ∃ (φ ψ : Word → Word),
    InFP φ ∧ InFP ψ ∧
    (∀ x : Word, ψ (φ x) = x) ∧
    (∀ y : Word, φ (ψ y) = y) ∧
    (∀ x : Word, S x ↔ T (φ x))

/-- Time-bounded conditional Kolmogorov complexity bound `K^p[c log(n+2) + c, T]`:
every `x ∈ S` has a description `d` of length `≤ c * log₂(|x| + 2) + c` from which
`runUniv d (1^{|x|}) (T |x|)` outputs `x`. -/
def KPolyLe (T : ℕ → ℕ) (c : ℕ) (S : Lang) : Prop :=
  ∀ x : Word, S x →
    ∃ d : Word, d.length ≤ c * Nat.log 2 (x.length + 2) + c ∧
      runUniv d (unary x.length) (T x.length) = some x

/-- `S` has logarithmic-length, polynomial-time conditional Kolmogorov complexity
`K^p[O(log n), poly]`. -/
def HasLogPolyKolmogorov (S : Lang) : Prop :=
  ∃ (c cT dT : ℕ), KPolyLe (PolyBound cT dT) c S

/-! ## Section 6: Flagship Theorem 1 (`IsPPrintable S ↔ InP S ∧ HasLogPolyKolmogorov S`) -/

/-- Every `P`-printable language is sparse. -/
theorem pPrintable_implies_isSparse {S : Lang} (hP : IsPPrintable S) : IsSparse S := by
  rcases hP with ⟨p, c, d, hp⟩
  refine ⟨c + 1, d + 1, fun n => ?_⟩
  obtain ⟨L, _, hmem, hcomp⟩ := hp n
  have hlen : (encodeList L).length ≤ n + PolyBound c d n := by
    simpa [unary_length] using hcomp.output_len_le
  have h2L := two_mul_length_le_encodeList L
  refine ⟨L, ?_, fun w hwl hSw => (hmem w).2 ⟨by omega, hSw⟩⟩
  have hn : n ≤ PolyBound 0 1 n := by simp [PolyBound]
  have hsum : n + PolyBound c d n ≤ PolyBound (c + 1) (d + 1) n := by
    unfold PolyBound
    have hpow : (n + 2) ^ d ≤ (n + 2) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow1 : n + 2 ≤ (n + 2) ^ (d + 1) := by
      have : (n + 2) ^ 1 ≤ (n + 2) ^ (d + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    nlinarith
  omega

/-- Every `P`-printable language lies in `P`. -/
theorem pPrintable_implies_inP {S : Lang} (hP : IsPPrintable S) : InP S := by
  rcases hP with ⟨p, c, d, hp⟩
  let dec : WProg :=
    .seq (.pair .id (.seq (.prim .lenUnary) p)) (.prim .listMem)
  refine ⟨dec, 6 * c + 12, d + 1, fun x => ?_⟩
  obtain ⟨L, _, hmem, hcomp⟩ := hp x.length
  have hdec : ComputesIn dec x (boolWord (decide (x ∈ L)))
      (PolyBound (6 * c + 12) (d + 1) x.length) := by
    have h1 : ComputesIn (.prim .lenUnary) x (unary x.length) (2 * x.length + 1) := by
      have h := ComputesIn.prim (op := .lenUnary) (x := x) (b := 2 * x.length + 1) (by
        simp [evalPrim]; omega)
      simpa [evalPrim] using h
    have h2 : ComputesIn (.seq (.prim .lenUnary) p) x (encodeList L)
        (2 * x.length + PolyBound c d x.length + 2) :=
      ComputesIn.seq h1 hcomp (by omega)
    have hlen : (encodeList L).length ≤ x.length + PolyBound c d x.length := by
      simpa [unary_length] using hcomp.output_len_le
    have h3 : ComputesIn (.pair .id (.seq (.prim .lenUnary) p)) x
        (pairWord x (encodeList L))
        (5 * x.length + 2 * PolyBound c d x.length + 6) :=
      ComputesIn.pair (ComputesIn.id (b := 1) (le_refl 1)) h2 (by simp [pairWord_length]; omega)
    have h4 : ComputesIn (.prim .listMem) (pairWord x (encodeList L))
        (boolWord (decide (x ∈ L)))
        (3 * x.length + PolyBound c d x.length + 5) := by
      have h := ComputesIn.prim (op := .listMem) (x := pairWord x (encodeList L))
        (b := 3 * x.length + PolyBound c d x.length + 5) (by
          have hb := boolWord_length_le (decide (x ∈ L))
          simp [evalPrim, pairWord_length]; omega)
      simpa [evalPrim] using h
    refine ComputesIn.seq h3 h4 ?_
    unfold PolyBound
    have hpow : (x.length + 2) ^ d ≤ (x.length + 2) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow1 : x.length + 2 ≤ (x.length + 2) ^ (d + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (by omega : 1 ≤ d + 1)
    nlinarith
  refine ⟨decide (x ∈ L), hdec, ?_⟩
  simp [hmem]

/-- Helper program used in `pPrintable_implies_hasLogPolyKolmogorov`:
given `pairWord (natToBin i) (unary n)`, runs printer `p` on `unary n` and returns the
`i`-th element of the printed list. -/
def indexDecompProg (p : WProg) : WProg :=
  .seq
    (.seq (.pair (.seq (.prim .snd) p) (.prim .fst)) (.prim .listNth))
    (.prim .tail)

/-- Forward direction of Allender–Rubinstein Theorem 1:
every `P`-printable language has `K^p[O(log n), poly]` complexity. -/
theorem pPrintable_implies_hasLogPolyKolmogorov {S : Lang} (hP : IsPPrintable S) :
    HasLogPolyKolmogorov S := by
  rcases hP with ⟨p, c, d, hp⟩
  let q : WProg := indexDecompProg p
  let cK : ℕ := (encodeProg q).length + c + d + 4
  refine ⟨cK, 20 * c + 40, d + 2, fun x hSx => ?_⟩
  obtain ⟨L, _, hmem, hcomp⟩ := hp x.length
  have hxL : x ∈ L := (hmem x).2 ⟨le_refl _, hSx⟩
  obtain ⟨i, hiL, _, hget⟩ := indexOfWord_of_mem hxL
  have hlenL : (encodeList L).length ≤ x.length + PolyBound c d x.length := by
    simpa [unary_length] using hcomp.output_len_le
  have h2L := two_mul_length_le_encodeList L
  have hi_bound : i ≤ (c + 2) * (x.length + 2) ^ (d + 1) := by
    have h1 : x.length + 2 ≤ (x.length + 2) ^ (d + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (by omega : 1 ≤ d + 1)
    have h2 : (x.length + 2) ^ d ≤ (x.length + 2) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    unfold PolyBound at hlenL
    nlinarith
  let dWord : Word := encodeProg q ++ natToBin i
  have hd_len : dWord.length ≤ cK * Nat.log 2 (x.length + 2) + cK := by
    have hib : (natToBin i).length ≤ Nat.log 2 i + 1 := natToBin_length_le i
    have hlog_pow : i < 2 ^ ((d + 1) * (Nat.log 2 (x.length + 2) + 1) + (c + 2)) := by
      have hxlt : x.length + 2 < 2 ^ (Nat.log 2 (x.length + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by omega) (x.length + 2)
      have hpow : (x.length + 2) ^ (d + 1) ≤ (2 ^ (Nat.log 2 (x.length + 2) + 1)) ^ (d + 1) :=
        Nat.pow_le_pow_left (le_of_lt hxlt) (d + 1)
      rw [← pow_mul, Nat.mul_comm _ (d + 1)] at hpow
      have hc2 : c + 2 < 2 ^ (c + 2) := Nat.lt_two_pow_self
      calc i ≤ (c + 2) * (x.length + 2) ^ (d + 1) := hi_bound
        _ < 2 ^ (c + 2) * 2 ^ ((d + 1) * (Nat.log 2 (x.length + 2) + 1)) := by
            have hpos : 0 < (x.length + 2) ^ (d + 1) := Nat.pow_pos (by omega)
            have hlt1 : (c + 2) * (x.length + 2) ^ (d + 1) <
                2 ^ (c + 2) * (x.length + 2) ^ (d + 1) :=
              Nat.mul_lt_mul_of_pos_right hc2 hpos
            have hle2 : 2 ^ (c + 2) * (x.length + 2) ^ (d + 1) ≤
                2 ^ (c + 2) * 2 ^ ((d + 1) * (Nat.log 2 (x.length + 2) + 1)) :=
              Nat.mul_le_mul_left _ hpow
            exact lt_of_lt_of_le hlt1 hle2
        _ = 2 ^ ((d + 1) * (Nat.log 2 (x.length + 2) + 1) + (c + 2)) := by
            rw [← pow_add, Nat.add_comm]
    have hlogi : Nat.log 2 i ≤ (d + 1) * (Nat.log 2 (x.length + 2) + 1) + (c + 2) := by
      by_cases hi0 : i = 0
      · subst hi0; simp
      · exact le_of_lt (Nat.log_lt_of_lt_pow hi0 hlog_pow)
    simp only [dWord, List.length_append, cK]
    nlinarith
  have hrun : ComputesIn q (pairWord (natToBin i) (unary x.length)) x
      (PolyBound (20 * c + 40) (d + 2) x.length) := by
    set inp := pairWord (natToBin i) (unary x.length)
    have hni_le : (natToBin i).length ≤ x.length + PolyBound c d x.length := by
      have := natToBin_length_le_self i
      omega
    have hinp_len : inp.length = 2 * (natToBin i).length + 2 + x.length := by
      simp [inp, pairWord_length]
    have h1 : ComputesIn (.prim .snd) inp (unary x.length) (inp.length + x.length + 1) := by
      have h := ComputesIn.prim (op := .snd) (x := inp) (b := inp.length + x.length + 1) (by
        simp [inp, evalPrim])
      simpa [inp, evalPrim] using h
    have h2 : ComputesIn (.seq (.prim .snd) p) inp (encodeList L)
        (inp.length + x.length + PolyBound c d x.length + 2) :=
      ComputesIn.seq h1 hcomp (by omega)
    have h3 : ComputesIn (.prim .fst) inp (natToBin i) (inp.length + (natToBin i).length + 1) := by
      have h := ComputesIn.prim (op := .fst) (x := inp)
        (b := inp.length + (natToBin i).length + 1) (by simp [inp, evalPrim])
      simpa [inp, evalPrim] using h
    have h4 : ComputesIn (.pair (.seq (.prim .snd) p) (.prim .fst)) inp
        (pairWord (encodeList L) (natToBin i))
        (2 * inp.length + x.length + 2 * (natToBin i).length +
          3 * PolyBound c d x.length + 2 * x.length + 6) :=
      ComputesIn.pair h2 h3 (by simp [pairWord_length]; omega)
    have h5 : ComputesIn (.prim .listNth) (pairWord (encodeList L) (natToBin i))
        (true :: x)
        (2 * (encodeList L).length + (natToBin i).length + x.length + 4) := by
      have h := ComputesIn.prim (op := .listNth) (x := pairWord (encodeList L) (natToBin i))
        (b := 2 * (encodeList L).length + (natToBin i).length + x.length + 4) (by
          simp [evalPrim, pairWord_length, hget, optWord]; omega)
      simpa [evalPrim, hget, optWord] using h
    have h6 : ComputesIn (.seq (.pair (.seq (.prim .snd) p) (.prim .fst)) (.prim .listNth))
        inp (true :: x)
        (2 * inp.length + 4 * x.length + 3 * (natToBin i).length +
          2 * (encodeList L).length + 3 * PolyBound c d x.length + 11) :=
      ComputesIn.seq h4 h5 (by omega)
    have h7 : ComputesIn (.prim .tail) (true :: x) x (2 * x.length + 2) := by
      have h := ComputesIn.prim (op := .tail) (x := true :: x) (b := 2 * x.length + 2) (by
        simp [evalPrim]; omega)
      simpa [evalPrim] using h
    refine ComputesIn.seq h6 h7 ?_
    unfold PolyBound at hlenL hni_le ⊢
    have hpow1 : (x.length + 2) ^ d ≤ (x.length + 2) ^ (d + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow2 : x.length + 2 ≤ (x.length + 2) ^ (d + 2) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < x.length + 2) (by omega : 1 ≤ d + 2)
    have h1 : 1 ≤ (x.length + 2) ^ (d + 2) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  refine ⟨dWord, hd_len, ?_⟩
  rcases hrun with ⟨cost, hcost⟩
  simp [runUniv, dWord, hcost]

/-- Inner loop step program for the Kolmogorov-to-`P`-printer construction.
State layout: `pairWord (pairWord (natToBin idx) (encodeList acc)) (pairWord (natToBin k) (natToBin bud))`.
At each step it decodes `d = natToWord idx`, simulates `runUniv d (unary k) bud`, checks
`w.length = k` and `pS w = [true]`, inserts `w` into `acc` if valid, and increments `idx`. -/
def kolmInnerStep (pS : WProg) : WProg :=
  let getIdx : WProg := .seq (.prim .fst) (.prim .fst)
  let getAcc : WProg := .seq (.prim .fst) (.prim .snd)
  let getK : WProg := .seq (.prim .snd) (.prim .fst)
  let getBud : WProg := .seq (.prim .snd) (.prim .snd)
  let getD : WProg := .seq getIdx (.prim .natBinToWord)
  let getUk : WProg := .seq getK (.prim .binToUnary)
  let simRes : WProg := .sim getD getUk getBud
  let candW : WProg := .seq simRes (.prim .tail)
  let lenOk : WProg := .seq (.pair (.seq candW (.prim .lenBin)) getK) (.prim .eqPair)
  let memOk : WProg := .seq candW pS
  let newAcc : WProg :=
    .ifNonEmpty simRes
      (.ifNonEmpty lenOk
        (.ifNonEmpty memOk
          (.seq (.pair candW getAcc) (.prim .listInsert))
          getAcc)
        getAcc)
      getAcc
  .pair (.pair (.seq getIdx (.prim .natSucc)) newAcc) (.prim .snd)

/-- Pure mathematical specification of one step of `kolmInnerStep`. -/
def kolmStepAcc (S : Lang) [DecidablePred S] (k bud idx : ℕ) (acc : List Word) : List Word :=
  match runUniv (natToWord idx) (unary k) bud with
  | some w =>
      if w.length = k ∧ S w then insertSortedDedup w acc else acc
  | none => acc

/-- Correctness and exact polynomial step bound for one iteration of `kolmInnerStep`. -/
theorem kolmInnerStep_computes
    {S : Lang} [DecidablePred S] {pS : WProg} {cS dS : ℕ}
    (hpS : ∀ w : Word, ∃ b : Bool,
      ComputesIn pS w (boolWord b) (PolyBound cS dS w.length) ∧ (b = true ↔ S w))
    {k bud idx maxIdx accLen : ℕ} {acc : List Word}
    (hidx : idx ≤ maxIdx)
    (haccLen : acc.length ≤ accLen)
    (haccW : ∀ w ∈ acc, w.length ≤ k) :
    let st := pairWord (pairWord (natToBin idx) (encodeList acc))
      (pairWord (natToBin k) (natToBin bud))
    let st' := pairWord (pairWord (natToBin (idx + 1))
      (encodeList (kolmStepAcc S k bud idx acc)))
      (pairWord (natToBin k) (natToBin bud))
    ComputesIn (kolmInnerStep pS) st st'
      (400 * (maxIdx + 1) + 200 * (accLen + 1) * (2 * k + 2) +
        220 * (k + 1) + 120 * bud + 8 * PolyBound cS dS k + 900) := by
  intro st st'
  set Eacc := encodeList acc
  set Eacc' := encodeList (kolmStepAcc S k bud idx acc)
  have hEacc : Eacc.length ≤ accLen * (2 * k + 2) := by
    calc Eacc.length ≤ acc.length * (2 * k + 2) := encodeList_length_le_of_all haccW
      _ ≤ accLen * (2 * k + 2) := Nat.mul_le_mul_right _ haccLen
  have hEacc' : Eacc'.length ≤ (accLen + 1) * (2 * k + 2) := by
    unfold Eacc' kolmStepAcc
    cases hr : runUniv (natToWord idx) (unary k) bud with
    | none =>
        have : Eacc.length ≤ (accLen + 1) * (2 * k + 2) := by nlinarith
        exact this
    | some w =>
        dsimp only
        split_ifs with hcond
        · have h1 : ∀ u ∈ insertSortedDedup w acc, u.length ≤ k := by
            intro u hu
            rw [mem_insertSortedDedup] at hu
            rcases hu with rfl | hu'
            · omega
            · exact haccW u hu'
          have h2 := encodeList_length_le_of_all h1
          have h3 := insertSortedDedup_length_le w acc
          have h4 : (insertSortedDedup w acc).length ≤ accLen + 1 := by omega
          exact le_trans h2 (Nat.mul_le_mul_right _ h4)
        · have : Eacc.length ≤ (accLen + 1) * (2 * k + 2) := by nlinarith
          exact this
  have hni : (natToBin idx).length ≤ maxIdx := le_trans (natToBin_length_le_self idx) hidx
  have hni1 : (natToBin (idx + 1)).length ≤ maxIdx + 1 :=
    le_trans (natToBin_length_le_self (idx + 1)) (by omega)
  have hnk : (natToBin k).length ≤ k := natToBin_length_le_self k
  have hnb : (natToBin bud).length ≤ bud := natToBin_length_le_self bud
  have hst_len : st.length ≤ 4 * maxIdx + 2 * (accLen * (2 * k + 2)) + 2 * k + bud + 8 := by
    have hEacc'0 : (encodeList acc).length ≤ accLen * (2 * k + 2) := hEacc
    simp only [st, pairWord_length]
    omega
  -- Helper extraction bounds
  have hFst : ComputesIn (.prim .fst) st (pairWord (natToBin idx) Eacc)
      (2 * st.length + 1) := by
    have h := ComputesIn.prim (op := .fst) (x := st) (b := 2 * st.length + 1) (by
      simp [st, evalPrim, pairWord_length]; omega)
    simpa [st, Eacc, evalPrim] using h
  have hSnd : ComputesIn (.prim .snd) st (pairWord (natToBin k) (natToBin bud))
      (2 * st.length + 1) := by
    have h := ComputesIn.prim (op := .snd) (x := st) (b := 2 * st.length + 1) (by
      simp [st, evalPrim, pairWord_length]; omega)
    simpa [st, evalPrim] using h
  have hIdx : ComputesIn (.seq (.prim .fst) (.prim .fst)) st (natToBin idx)
      (4 * st.length + 3) := by
    have h := ComputesIn.prim (op := .fst) (x := pairWord (natToBin idx) Eacc)
      (b := 2 * st.length + 1) (by simp [st, Eacc, evalPrim, pairWord_length]; omega)
    exact ComputesIn.seq hFst (by simpa [evalPrim] using h) (by omega)
  have hAcc : ComputesIn (.seq (.prim .fst) (.prim .snd)) st Eacc
      (4 * st.length + 3) := by
    have h := ComputesIn.prim (op := .snd) (x := pairWord (natToBin idx) Eacc)
      (b := 2 * st.length + 1) (by simp [st, Eacc, evalPrim, pairWord_length]; omega)
    exact ComputesIn.seq hFst (by simpa [evalPrim] using h) (by omega)
  have hK : ComputesIn (.seq (.prim .snd) (.prim .fst)) st (natToBin k)
      (4 * st.length + 3) := by
    have h := ComputesIn.prim (op := .fst) (x := pairWord (natToBin k) (natToBin bud))
      (b := 2 * st.length + 1) (by simp [st, evalPrim, pairWord_length]; omega)
    exact ComputesIn.seq hSnd (by simpa [evalPrim] using h) (by omega)
  have hBud : ComputesIn (.seq (.prim .snd) (.prim .snd)) st (natToBin bud)
      (4 * st.length + 3) := by
    have h := ComputesIn.prim (op := .snd) (x := pairWord (natToBin k) (natToBin bud))
      (b := 2 * st.length + 1) (by simp [st, evalPrim, pairWord_length]; omega)
    exact ComputesIn.seq hSnd (by simpa [evalPrim] using h) (by omega)
  have hD_len : (natToWord idx).length ≤ maxIdx := by
    rw [natToWord_length]
    calc Nat.log 2 (idx + 1) ≤ idx := by
          have := Nat.pow_log_le_self 2 (by omega : idx + 1 ≠ 0)
          have hlt : Nat.log 2 (idx + 1) < 2 ^ Nat.log 2 (idx + 1) := Nat.lt_two_pow_self
          omega
      _ ≤ maxIdx := hidx
  have hD : ComputesIn (.seq (.seq (.prim .fst) (.prim .fst)) (.prim .natBinToWord)) st
      (natToWord idx) (4 * st.length + 2 * maxIdx + 5) := by
    have h := ComputesIn.prim (op := .natBinToWord) (x := natToBin idx)
      (b := 2 * maxIdx + 1) (by simp only [evalPrim, binToNat_natToBin]; omega)
    exact ComputesIn.seq hIdx (by simpa [evalPrim] using h) (by omega)
  have hUk : ComputesIn (.seq (.seq (.prim .snd) (.prim .fst)) (.prim .binToUnary)) st
      (unary k) (4 * st.length + 2 * k + 5) := by
    have h := ComputesIn.prim (op := .binToUnary) (x := natToBin k)
      (b := 2 * k + 1) (by simp only [evalPrim, binToNat_natToBin, unary_length]; omega)
    exact ComputesIn.seq hK (by simpa [evalPrim] using h) (by omega)
  set simP : WProg := .sim (.seq (.seq (.prim .fst) (.prim .fst)) (.prim .natBinToWord))
    (.seq (.seq (.prim .snd) (.prim .fst)) (.prim .binToUnary))
    (.seq (.prim .snd) (.prim .snd))
  set rU := runUniv (natToWord idx) (unary k) bud
  have hSim : ComputesIn simP st (optWord rU)
      (12 * st.length + 4 * maxIdx + 3 * k + bud + 20) :=
    ComputesIn.sim hD hUk hBud (by simp only [unary_length]; omega)
  have hNewAcc : ComputesIn
      (.ifNonEmpty simP
        (.ifNonEmpty (.seq (.pair (.seq (.seq simP (.prim .tail)) (.prim .lenBin))
            (.seq (.prim .snd) (.prim .fst))) (.prim .eqPair))
          (.ifNonEmpty (.seq (.seq simP (.prim .tail)) pS)
            (.seq (.pair (.seq simP (.prim .tail)) (.seq (.prim .fst) (.prim .snd)))
              (.prim .listInsert))
            (.seq (.prim .fst) (.prim .snd)))
          (.seq (.prim .fst) (.prim .snd)))
        (.seq (.prim .fst) (.prim .snd)))
      st Eacc'
      (72 * st.length + 56 * maxIdx + 40 * k + 28 * bud +
        2 * Eacc'.length + 2 * PolyBound cS dS k + 190) := by
    cases hrU : rU with
    | none =>
        have hE : Eacc' = Eacc := by simp [Eacc', Eacc, kolmStepAcc, rU, hrU]
        rw [hE]
        exact ComputesIn.ifFalse (by simpa [hrU, optWord] using hSim) hAcc (by omega)
    | some w =>
        have hw_len : w.length ≤ 2 * maxIdx + k + bud + 2 := by
          simp only [rU, runUniv] at hrU
          cases hdec : decodeProg (natToWord idx) with
          | none => simp [hdec] at hrU
          | some qr =>
              rcases qr with ⟨q, rest⟩
              simp only [hdec] at hrU
              cases hev : evalW bud q (pairWord rest (unary k)) with
              | none => simp [hev] at hrU
              | some wc =>
                  rcases wc with ⟨w0, cw0⟩
                  simp only [hev, Option.map_some, Option.some.injEq] at hrU
                  subst hrU
                  have h1 := evalW_output_len_le hev
                  have h2 := evalW_cost_le hev
                  have h3 := decodeProg_length_lt hdec
                  simp only [pairWord_length, unary_length] at h1
                  omega
        have hCand : ComputesIn (.seq simP (.prim .tail)) st w
            (12 * st.length + 8 * maxIdx + 5 * k + 3 * bud + 28) := by
          have ht := ComputesIn.prim (op := .tail) (x := true :: w)
            (b := 2 * w.length + 2) (by simp [evalPrim]; omega)
          exact ComputesIn.seq (by simpa [hrU, optWord] using hSim)
            (by simpa [evalPrim] using ht) (by omega)
        have hLenEq : ComputesIn
            (.seq (.pair (.seq (.seq simP (.prim .tail)) (.prim .lenBin))
                (.seq (.prim .snd) (.prim .fst))) (.prim .eqPair))
            st (boolWord (decide (w.length = k)))
            (16 * st.length + 20 * maxIdx + 14 * k + 10 * bud + 60) := by
          have hlb := ComputesIn.prim (op := .lenBin) (x := w)
            (b := 2 * w.length + 1) (by
              have := natToBin_length_le_self w.length
              simp [evalPrim]; omega)
          have h1 := ComputesIn.seq hCand (by simpa [evalPrim] using hlb)
            (b := 12 * st.length + 12 * maxIdx + 7 * k + 5 * bud + 34) (by omega)
          have h2 := ComputesIn.pair h1 hK
            (b := 16 * st.length + 16 * maxIdx + 10 * k + 7 * bud + 44) (by
              have := natToBin_length_le_self w.length
              simp [pairWord_length]; omega)
          have h3 := ComputesIn.prim (op := .eqPair) (x := pairWord (natToBin w.length) (natToBin k))
            (b := 2 * w.length + k + 5) (by
              have := natToBin_length_le_self w.length
              have hb := boolWord_length_le (natToBin w.length == natToBin k)
              simp [evalPrim, pairWord_length]; omega)
          have heq_b : (natToBin w.length == natToBin k) = decide (w.length = k) := by
            by_cases hwk : w.length = k
            · simp [hwk]
            · have hne : natToBin w.length ≠ natToBin k := fun h => hwk (natToBin_inj h)
              simp [hwk, hne]
          rw [← heq_b]
          exact ComputesIn.seq h2 (by simpa [evalPrim] using h3) (by omega)
        refine ComputesIn.ifTrue (by simpa [hrU, optWord] using hSim) (by rfl)
          (bt := 56 * st.length + 50 * maxIdx + 36 * k + 26 * bud +
            2 * Eacc'.length + 2 * PolyBound cS dS k + 160) ?_ (by omega)
        by_cases hwk : w.length = k
        · refine ComputesIn.ifTrue (by simpa [hwk, boolWord] using hLenEq) (by rfl)
            (bt := 36 * st.length + 28 * maxIdx + 20 * k + 15 * bud +
              2 * Eacc'.length + 2 * PolyBound cS dS k + 92) ?_ (by omega)
          obtain ⟨b, hbComp, hbIff⟩ := hpS w
          rw [hwk] at hbComp
          have hMem : ComputesIn (.seq (.seq simP (.prim .tail)) pS) st (boolWord b)
              (12 * st.length + 8 * maxIdx + 5 * k + 3 * bud + PolyBound cS dS k + 30) :=
            ComputesIn.seq hCand hbComp (by omega)
          cases b with
          | true =>
              have hSw : S w := hbIff.mp rfl
              have hE : Eacc' = encodeList (insertSortedDedup w acc) := by
                simp [Eacc', kolmStepAcc, rU, hrU, hwk, hSw]
              have hElen : (encodeList (insertSortedDedup w acc)).length = Eacc'.length := by
                rw [← hE]
              rw [hE]
              refine ComputesIn.ifTrue (by simpa [boolWord] using hMem) (by rfl)
                (bt := 22 * st.length + 18 * maxIdx + 12 * k + 10 * bud +
                  2 * Eacc'.length + 58) ?_ (by omega)
              have hEacc_le : Eacc.length ≤ st.length := by
                simp only [st, Eacc, pairWord_length]; omega
              have hP := ComputesIn.pair hCand hAcc
                (b := 17 * st.length + 12 * maxIdx + 7 * k + 5 * bud + 40) (by
                  simp only [pairWord_length]; omega)
              have hIns := ComputesIn.prim (op := .listInsert) (x := pairWord w Eacc)
                (b := 2 * w.length + 2 + Eacc.length + Eacc'.length + 1) (by
                  simp [evalPrim, pairWord_length, Eacc, hElen])
              refine ComputesIn.seq hP
                (b₂ := 2 * w.length + 2 + Eacc.length + Eacc'.length + 1) ?_ (by omega)
              simpa [evalPrim, Eacc] using hIns
          | false =>
              have hnSw : ¬ S w := by intro h; exact Bool.false_ne_true (hbIff.mpr h)
              have hE : Eacc' = Eacc := by
                simp [Eacc', Eacc, kolmStepAcc, rU, hrU, hwk, hnSw]
              rw [hE]
              exact ComputesIn.ifFalse (by simpa [boolWord] using hMem) hAcc (by omega)
        · have hE : Eacc' = Eacc := by
            simp [Eacc', Eacc, kolmStepAcc, rU, hrU, hwk]
          rw [hE]
          exact ComputesIn.ifFalse (by simpa [hwk, boolWord] using hLenEq) hAcc (by omega)
  have hNextIdx : ComputesIn (.seq (.seq (.prim .fst) (.prim .fst)) (.prim .natSucc))
      st (natToBin (idx + 1)) (4 * st.length + 2 * maxIdx + 6) := by
    have h := ComputesIn.prim (op := .natSucc) (x := natToBin idx)
      (b := 2 * maxIdx + 2) (by simp [evalPrim]; omega)
    exact ComputesIn.seq hIdx (by simpa [evalPrim] using h) (by omega)
  have hLeft : ComputesIn (.pair (.seq (.seq (.prim .fst) (.prim .fst)) (.prim .natSucc)) _)
      st (pairWord (natToBin (idx + 1)) Eacc')
      (76 * st.length + 60 * maxIdx + 40 * k + 28 * bud +
        3 * Eacc'.length + 2 * PolyBound cS dS k + 205) :=
    ComputesIn.pair hNextIdx hNewAcc (by simp [pairWord_length]; omega)
  exact ComputesIn.pair hLeft hSnd (by
    have hst' : st.length ≤ 4 * maxIdx + 2 * (accLen * (2 * k + 2)) + 2 * k + bud + 8 := hst_len
    have hmul1 : accLen * (2 * k + 2) ≤ (accLen + 1) * (2 * k + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have hmul2 : (accLen + 1) * (2 * k + 2) = accLen * (2 * k + 2) + (2 * k + 2) := by ring
    simp only [pairWord_length]
    nlinarith)

/-- Outer loop step program for the Kolmogorov-to-`P`-printer construction.
State layout: `pairWord (pairWord (natToBin k) (encodeList acc)) (natToBin n)`.
Runs `kolmInnerStep` over all `2 ^ (cK * log₂(n + 2) + cK + 1)` short descriptions `d` for
target length `k`, then increments `k`. -/
def kolmOuterStep (pS : WProg) (cK cT dT : ℕ) : WProg :=
  let getK : WProg := .seq (.prim .fst) (.prim .fst)
  let getAcc : WProg := .seq (.prim .fst) (.prim .snd)
  let getN : WProg := .prim .snd
  -- numDesc = 2 ^ (cK * log₂(n + 2) + cK + 1)
  let logN2 : WProg := .seq (.seq (.pair getN (.const (natToBin 2))) (.prim .natAdd)) (.prim .natLog2)
  let expExpr : WProg :=
    .seq (.pair (.seq (.pair (.const (natToBin cK)) logN2) (.prim .natMul))
      (.const (natToBin (cK + 1)))) (.prim .natAdd)
  let numDesc : WProg := .seq (.pair (.const (natToBin 2)) expExpr) (.prim .natPow)
  let budK : WProg := .seq getK (polyBoundProg cT dT)
  let initInner : WProg :=
    .pair (.pair (.const (natToBin 0)) getAcc) (.pair getK budK)
  let runInner : WProg :=
    .seq initInner (.iter (.seq (.const (natToBin 0)) (.const (natToBin 0))) (kolmInnerStep pS))
  -- Cleaner: carry `numDesc` in a pair before `iter`, or compute count from `n` inside `initInner`!
  let _ := (numDesc, runInner)
  let initWithN : WProg :=
    .pair
      (.pair (.pair (.const (natToBin 0)) getAcc) (.pair getK budK))
      getN
  -- Count expression on `initWithN` reads `n` from `.prim .snd`:
  let cntOnInit : WProg :=
    .seq
      (.pair (.const (natToBin 2))
        (.seq (.pair
          (.seq (.pair (.const (natToBin cK))
            (.seq (.seq (.pair (.prim .snd) (.const (natToBin 2))) (.prim .natAdd))
              (.prim .natLog2))) (.prim .natMul))
          (.const (natToBin (cK + 1)))) (.prim .natAdd)))
      (.prim .natPow)
  let stepWithN : WProg :=
    .pair (.seq (.prim .fst) (kolmInnerStep pS)) (.prim .snd)
  let afterInner : WProg := .seq initWithN (.iter cntOnInit stepWithN)
  let newAcc : WProg := .seq (.seq (.seq afterInner (.prim .fst)) (.prim .fst)) (.prim .snd)
  .pair (.pair (.seq getK (.prim .natSucc)) newAcc) getN

/-- Complete Kolmogorov-to-`P`-printer `WProg` on input `unary n`. -/
def kolmPrinter (pS : WProg) (cK cT dT : ℕ) : WProg :=
  let init : WProg :=
    .pair (.pair (.const (natToBin 0)) (.const (encodeList []))) (.prim .lenBin)
  let cnt : WProg := .seq (.prim .snd) (.prim .natSucc)
  .seq (.seq init (.iter cnt (kolmOuterStep pS cK cT dT)))
    (.seq (.prim .fst) (.prim .snd))

/-- Number of candidate descriptions enumerated at length `n`: `2 ^ (cK * log₂(n + 2) + cK + 1)`. -/
def kolmDescCount (cK n : ℕ) : ℕ := 2 ^ (cK * Nat.log 2 (n + 2) + cK + 1)

/-- `kolmDescCount cK n` is bounded by a polynomial in `n`. -/
theorem kolmDescCount_le_poly (cK n : ℕ) :
    kolmDescCount cK n ≤ 2 ^ (cK + 1) * (n + 2) ^ cK := by
  unfold kolmDescCount
  have h1 : 2 ^ Nat.log 2 (n + 2) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ (cK * Nat.log 2 (n + 2)) ≤ (n + 2) ^ cK := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h1 cK
  calc 2 ^ (cK * Nat.log 2 (n + 2) + cK + 1)
      = 2 ^ (cK * Nat.log 2 (n + 2)) * 2 ^ (cK + 1) := by
          rw [← pow_add]; congr 1
    _ = 2 ^ (cK + 1) * 2 ^ (cK * Nat.log 2 (n + 2)) := Nat.mul_comm _ _
    _ ≤ 2 ^ (cK + 1) * (n + 2) ^ cK := Nat.mul_le_mul_left _ h2

/-- Pure specification of running the inner loop for `m` steps at length `k`. -/
def kolmInnerRun (S : Lang) [DecidablePred S] (k bud : ℕ) : ℕ → List Word → List Word
  | 0, acc => acc
  | m + 1, acc => kolmStepAcc S k bud m (kolmInnerRun S k bud m acc)

/-- `kolmInnerRun` preserves strict `wordLt`-sortedness. -/
theorem kolmInnerRun_pairwise (S : Lang) [DecidablePred S] (k bud m : ℕ) {acc : List Word}
    (h : acc.Pairwise (fun a b => wordLt a b = true)) :
    (kolmInnerRun S k bud m acc).Pairwise (fun a b => wordLt a b = true) := by
  induction m with
  | zero => exact h
  | succ m ih =>
      unfold kolmInnerRun kolmStepAcc
      cases runUniv (natToWord m) (unary k) bud with
      | none => exact ih
      | some w =>
          dsimp only
          split_ifs
          · exact pairwise_wordLt_insertSortedDedup w ih
          · exact ih

/-- Length bound of `kolmInnerRun`. -/
theorem kolmInnerRun_length_le (S : Lang) [DecidablePred S] (k bud m : ℕ) (acc : List Word) :
    (kolmInnerRun S k bud m acc).length ≤ acc.length + m := by
  induction m with
  | zero => simp [kolmInnerRun]
  | succ m ih =>
      unfold kolmInnerRun kolmStepAcc
      cases runUniv (natToWord m) (unary k) bud with
      | none => dsimp only; omega
      | some w =>
          dsimp only
          split_ifs
          · have := insertSortedDedup_length_le w (kolmInnerRun S k bud m acc)
            omega
          · omega

/-- Exact membership specification of `kolmInnerRun`. -/
theorem mem_kolmInnerRun (S : Lang) [DecidablePred S] (k bud m : ℕ) (acc : List Word) (z : Word) :
    z ∈ kolmInnerRun S k bud m acc ↔
      z ∈ acc ∨ (z.length = k ∧ S z ∧ ∃ i < m, runUniv (natToWord i) (unary k) bud = some z) := by
  induction m with
  | zero => simp [kolmInnerRun]
  | succ m ih =>
      unfold kolmInnerRun kolmStepAcc
      cases hr : runUniv (natToWord m) (unary k) bud with
      | none =>
          dsimp only
          rw [ih]
          constructor
          · rintro (h | ⟨hl, hs, i, hi, hir⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hl, hs, i, by omega, hir⟩
          · rintro (h | ⟨hl, hs, i, hi, hir⟩)
            · exact Or.inl h
            · have hne : i ≠ m := by intro heq; subst heq; simp [hr] at hir
              exact Or.inr ⟨hl, hs, i, by omega, hir⟩
      | some w =>
          dsimp only
          split_ifs with hcond
          · rw [mem_insertSortedDedup, ih]
            constructor
            · rintro (rfl | h | ⟨hl, hs, i, hi, hir⟩)
              · exact Or.inr ⟨hcond.1, hcond.2, m, by omega, hr⟩
              · exact Or.inl h
              · exact Or.inr ⟨hl, hs, i, by omega, hir⟩
            · rintro (h | ⟨hl, hs, i, hi, hir⟩)
              · exact Or.inr (Or.inl h)
              · by_cases him : i = m
                · subst him
                  rw [hr] at hir
                  exact Or.inl (Option.some.inj hir).symm
                · exact Or.inr (Or.inr ⟨hl, hs, i, by omega, hir⟩)
          · rw [ih]
            constructor
            · rintro (h | ⟨hl, hs, i, hi, hir⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hl, hs, i, by omega, hir⟩
            · rintro (h | ⟨hl, hs, i, hi, hir⟩)
              · exact Or.inl h
              · by_cases him : i = m
                · subst him
                  rw [hr] at hir
                  have hzw : w = z := Option.some.inj hir
                  subst hzw
                  exact False.elim (hcond ⟨hl, hs⟩)
                · exact Or.inr ⟨hl, hs, i, by omega, hir⟩

/-- Pure specification of the outer loop across lengths `0 .. j - 1`. -/
def kolmOuterRun (S : Lang) [DecidablePred S] (cK cT dT n : ℕ) : ℕ → List Word
  | 0 => []
  | j + 1 => kolmInnerRun S j (PolyBound cT dT j) (kolmDescCount cK n) (kolmOuterRun S cK cT dT n j)

/-- `kolmOuterRun` produces a strictly `wordLt`-sorted list. -/
theorem kolmOuterRun_pairwise (S : Lang) [DecidablePred S] (cK cT dT n j : ℕ) :
    (kolmOuterRun S cK cT dT n j).Pairwise (fun a b => wordLt a b = true) := by
  induction j with
  | zero => simp [kolmOuterRun]
  | succ j ih => exact kolmInnerRun_pairwise S j (PolyBound cT dT j) (kolmDescCount cK n) ih

/-- Length bound of `kolmOuterRun`. -/
theorem kolmOuterRun_length_le (S : Lang) [DecidablePred S] (cK cT dT n j : ℕ) :
    (kolmOuterRun S cK cT dT n j).length ≤ j * kolmDescCount cK n := by
  induction j with
  | zero => simp [kolmOuterRun]
  | succ j ih =>
      have h := kolmInnerRun_length_le S j (PolyBound cT dT j) (kolmDescCount cK n)
        (kolmOuterRun S cK cT dT n j)
      simp only [kolmOuterRun]
      nlinarith

/-- Every word emitted by `kolmOuterRun S cK cT dT n j` has length `< j` and lies in `S`. -/
theorem mem_kolmOuterRun_iff (S : Lang) [DecidablePred S] {cK cT dT : ℕ}
    (hK : KPolyLe (PolyBound cT dT) cK S) {n j : ℕ} (hjn : j ≤ n + 1) (z : Word) :
    z ∈ kolmOuterRun S cK cT dT n j ↔ z.length < j ∧ S z := by
  induction j with
  | zero => simp [kolmOuterRun]
  | succ j ih =>
      unfold kolmOuterRun
      rw [mem_kolmInnerRun, ih (by omega)]
      constructor
      · rintro (⟨hlt, hs⟩ | ⟨heq, hs, _⟩)
        · exact ⟨by omega, hs⟩
        · exact ⟨by omega, hs⟩
      · rintro ⟨hlt, hs⟩
        by_cases hlt' : z.length < j
        · exact Or.inl ⟨hlt', hs⟩
        · have heq : z.length = j := by omega
          right
          refine ⟨heq, hs, ?_⟩
          obtain ⟨d, hdlen, hdrun⟩ := hK z hs
          refine ⟨wordToNat d, ?_, by simpa [heq] using hdrun⟩
          have hlog_mono : Nat.log 2 (z.length + 2) ≤ Nat.log 2 (n + 2) :=
            Nat.log_mono_right (by omega)
          have hdlen' : d.length ≤ cK * Nat.log 2 (n + 2) + cK := by
            have := Nat.mul_le_mul_left cK hlog_mono
            omega
          have hlt2 := (wordToNat_lt_iff_length_le d (cK * Nat.log 2 (n + 2) + cK)).2 hdlen'
          unfold kolmDescCount
          have h1 : 1 ≤ 2 ^ (cK * Nat.log 2 (n + 2) + cK + 1) := Nat.one_le_two_pow
          omega

/-- Helper: `cntOnInit` inside `kolmOuterStep` computes `natToBin (kolmDescCount cK n)`. -/
private theorem kolmCnt_computes (cK n : ℕ) (leftW : Word) :
    let initW := pairWord leftW (natToBin n)
    let cntOnInit : WProg :=
      .seq
        (.pair (.const (natToBin 2))
          (.seq (.pair
            (.seq (.pair (.const (natToBin cK))
              (.seq (.seq (.pair (.prim .snd) (.const (natToBin 2))) (.prim .natAdd))
                (.prim .natLog2))) (.prim .natMul))
            (.const (natToBin (cK + 1)))) (.prim .natAdd)))
        (.prim .natPow)
    ComputesIn cntOnInit initW (natToBin (kolmDescCount cK n))
      (4 * initW.length + 40 * ((cK + 1) * (n + 2)) + 120) := by
  intro initW cntOnInit
  have hnn : (natToBin n).length ≤ n := natToBin_length_le_self n
  have hSnd : ComputesIn (.prim .snd) initW (natToBin n) (initW.length + n + 1) := by
    have h := ComputesIn.prim (op := .snd) (x := initW) (b := initW.length + n + 1) (by
      simp [initW, evalPrim]; omega)
    simpa [initW, evalPrim] using h
  have hN2 : ComputesIn (.seq (.pair (.prim .snd) (.const (natToBin 2))) (.prim .natAdd))
      initW (natToBin (n + 2)) (initW.length + 7 * n + 22) := by
    have h1 := ComputesIn.pair hSnd (ComputesIn.const (w := natToBin 2) (b := 3) (by simp))
      (b := initW.length + 3 * n + 10) (by simp [pairWord_length]; omega)
    have h2 := ComputesIn.prim (op := .natAdd) (x := pairWord (natToBin n) (natToBin 2))
      (b := 2 * n + (n + 2) + 8) (by
        have := natToBin_length_le_self (n + 2)
        simp [evalPrim, pairWord_length]; omega)
    exact ComputesIn.seq h1 (by simpa [evalPrim] using h2) (by omega)
  have hLog : ComputesIn
      (.seq (.seq (.pair (.prim .snd) (.const (natToBin 2))) (.prim .natAdd)) (.prim .natLog2))
      initW (natToBin (Nat.log 2 (n + 2))) (initW.length + 9 * n + 30) := by
    have h1 := ComputesIn.prim (op := .natLog2) (x := natToBin (n + 2))
      (b := 2 * (n + 2) + 1) (by
        have h1 := natToBin_length_le_self (n + 2)
        have h2 := natToBin_length_le_self (Nat.log 2 (n + 2))
        have h3 : Nat.log 2 (n + 2) ≤ n + 2 := Nat.log_le_self 2 (n + 2)
        simp [evalPrim]; omega)
    exact ComputesIn.seq hN2 (by simpa [evalPrim] using h1) (by omega)
  set lg := Nat.log 2 (n + 2)
  have hlg_le1 : lg ≤ n + 1 := by
    have hlt : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
    have := Nat.log_lt_of_lt_pow (by omega : n + 2 ≠ 0) hlt
    omega
  have hlg_le : lg ≤ n + 2 := by omega
  have hMul : ComputesIn
      (.seq (.pair (.const (natToBin cK))
        (.seq (.seq (.pair (.prim .snd) (.const (natToBin 2))) (.prim .natAdd)) (.prim .natLog2)))
        (.prim .natMul))
      initW (natToBin (cK * lg))
      (initW.length + 12 * n + 8 * cK + cK * (n + 2) + 50) := by
    have h1 := ComputesIn.pair (ComputesIn.const (w := natToBin cK) (le_refl _)) hLog
      (b := initW.length + 10 * n + 4 * cK + 36) (by
        have hc := natToBin_length_le_self cK
        have hl := natToBin_length_le_self lg
        simp [pairWord_length]; omega)
    have h2 := ComputesIn.prim (op := .natMul) (x := pairWord (natToBin cK) (natToBin lg))
      (b := 2 * cK + lg + cK * lg + 4) (by
        have hc := natToBin_length_le_self cK
        have hl := natToBin_length_le_self lg
        have hm := natToBin_length_le_self (cK * lg)
        simp [evalPrim, pairWord_length]; omega)
    refine ComputesIn.seq h1 (by simpa [evalPrim] using h2) ?_
    have : cK * lg ≤ cK * (n + 2) := Nat.mul_le_mul_left cK hlg_le
    omega
  set expV := cK * lg + (cK + 1)
  set P := (cK + 1) * (n + 2)
  have hcm : cK * lg ≤ P := by
    have h1 : cK * lg ≤ cK * (n + 2) := Nat.mul_le_mul_left cK hlg_le
    have h2 : cK * (n + 2) ≤ (cK + 1) * (n + 2) := Nat.mul_le_mul_right _ (by omega)
    exact le_trans h1 h2
  have hexp_le : expV ≤ P := by
    have h1 : cK * lg ≤ cK * (n + 1) := Nat.mul_le_mul_left cK hlg_le1
    have h2 : cK * (n + 1) + cK + 1 ≤ (cK + 1) * (n + 2) := by nlinarith
    simp only [expV, P]
    omega
  have hAdd : ComputesIn
      (.seq (.pair
        (.seq (.pair (.const (natToBin cK))
          (.seq (.seq (.pair (.prim .snd) (.const (natToBin 2))) (.prim .natAdd))
            (.prim .natLog2))) (.prim .natMul))
        (.const (natToBin (cK + 1)))) (.prim .natAdd))
      initW (natToBin expV)
      (initW.length + 12 * n + 14 * cK + 6 * P + 72) := by
    have h1 := ComputesIn.pair hMul (ComputesIn.const (w := natToBin (cK + 1)) (le_refl _))
      (b := initW.length + 12 * n + 10 * cK + 3 * P + 60) (by
        have hc1 := natToBin_length_le_self (cK + 1)
        have hm := natToBin_length_le_self (cK * lg)
        have hcn : cK * (n + 2) ≤ P := Nat.mul_le_mul_right _ (by omega)
        simp [pairWord_length]; omega)
    have h2 := ComputesIn.prim (op := .natAdd) (x := pairWord (natToBin (cK * lg)) (natToBin (cK + 1)))
      (b := 2 * (cK * lg) + (cK + 1) + expV + 4) (by
        have hm := natToBin_length_le_self (cK * lg)
        have hc1 := natToBin_length_le_self (cK + 1)
        have he : (natToBin (cK * lg + (cK + 1))).length ≤ expV := natToBin_length_le_self expV
        simp only [evalPrim, unpairWord_pairWord, binToNat_natToBin, pairWord_length]
        omega)
    exact ComputesIn.seq h1 (by simpa [evalPrim] using h2) (by omega)
  have hPowLen : (natToBin (kolmDescCount cK n)).length ≤ expV + 1 := by
    have heq : kolmDescCount cK n = 2 ^ expV := by unfold kolmDescCount; congr 1
    rw [heq]
    have := natToBin_length_le (2 ^ expV)
    rw [Nat.log_pow (by omega)] at this
    exact this
  have hPair2 := ComputesIn.pair (ComputesIn.const (w := natToBin 2) (b := 3) (by simp)) hAdd
    (b := initW.length + 12 * n + 14 * cK + 7 * P + 84) (by
      have he := natToBin_length_le_self expV
      simp [pairWord_length]; omega)
  have hPow := ComputesIn.prim (op := .natPow) (x := pairWord (natToBin 2) (natToBin expV))
    (b := 2 * expV + 12) (by
      have he := natToBin_length_le_self expV
      have heq : 2 ^ expV = kolmDescCount cK n := by unfold kolmDescCount; congr 1
      simp only [evalPrim, unpairWord_pairWord, binToNat_natToBin, heq, pairWord_length,
        natToBin_two_length]
      omega)
  have hPow' : ComputesIn (.prim .natPow) (pairWord (natToBin 2) (natToBin expV))
      (natToBin (kolmDescCount cK n)) (2 * expV + 12) := by
    have heq : 2 ^ expV = kolmDescCount cK n := by unfold kolmDescCount; congr 1
    simpa [evalPrim, heq] using hPow
  have hn_le : n ≤ P := by
    have : n + 2 ≤ (cK + 1) * (n + 2) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hcK_le : cK ≤ P := by
    have : cK + 1 ≤ (cK + 1) * (n + 2) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hPeq : 40 * ((cK + 1) * (n + 2)) = 40 * P := rfl
  rw [hPeq]
  exact ComputesIn.seq hPair2 hPow' (by omega)

/-- Polynomial upper-bound arithmetic helper for `inP_and_hasLogPolyKolmogorov_implies_pPrintable`. -/
private theorem kolm_total_poly_bound (cK cT dT cS dS n : ℕ) :
    let M := kolmDescCount cK n
    let budMax := PolyBound cT dT n
    let accMax := (n + 1) * M
    let EMax := accMax * (2 * n + 2)
    let innerStepB :=
      400 * (M + 1) + 200 * (EMax + 2 * n + 2) +
        220 * (n + 1) + 120 * budMax + 8 * PolyBound cS dS n + 900
    let outerStepB :=
      M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 300) +
        200 * EMax + 160 * ((cK + 1) * (n + 2)) +
        80 * (dT * (n + 2) + cT + 2) + 160 * budMax + 200 * n + 900
    let D := 2 * cK + dT + dS + 6
    let C := 2 ^ (2 * cK + 4) * (4000 * ((cT + 2) * (cS + 2) * (cK + 2) * (dT + 2)) + 8000)
    8 * n + 44 + (n + 1) * (outerStepB + 1) + (4 * (5 * n + 2 * EMax + 12) + 3) + 1 ≤
      PolyBound C D n := by
  intro M budMax accMax EMax innerStepB outerStepB D C
  have hM_poly : M ≤ 2 ^ (cK + 1) * (n + 2) ^ cK := kolmDescCount_le_poly cK n
  have hM_pos : 1 ≤ M := Nat.two_pow_pos _
  set B := 2 ^ (2 * cK + 4) * (n + 2) ^ (D - 1)
  have hpow : ∀ a, a ≤ D - 1 → (n + 2) ^ a ≤ (n + 2) ^ (D - 1) :=
    fun a ha => Nat.pow_le_pow_right (by omega) ha
  have h2pow : ∀ a, a ≤ 2 * cK + 4 → 2 ^ a ≤ 2 ^ (2 * cK + 4) :=
    fun a ha => Nat.pow_le_pow_right (by omega) ha
  have h1_pow : 1 ≤ (n + 2) ^ (D - 1) := Nat.one_le_pow _ _ (by omega)
  have h1_2 : 1 ≤ 2 ^ (2 * cK + 4) := Nat.one_le_two_pow
  have hB_pos : 1 ≤ B := Nat.mul_pos h1_2 h1_pow
  have hn2_B : n + 2 ≤ B := by
    have h1 : n + 2 ≤ (n + 2) ^ (D - 1) := by simpa using hpow 1 (by omega)
    exact le_trans h1 (Nat.le_mul_of_pos_left _ h1_2)
  have hM_B : M ≤ B := by
    calc M ≤ 2 ^ (cK + 1) * (n + 2) ^ cK := hM_poly
      _ ≤ 2 ^ (2 * cK + 4) * (n + 2) ^ (D - 1) :=
          Nat.mul_le_mul (h2pow _ (by omega)) (hpow _ (by omega))
  have hM2_B : M * M ≤ B := by
    calc M * M ≤ (2 ^ (cK + 1) * (n + 2) ^ cK) * (2 ^ (cK + 1) * (n + 2) ^ cK) :=
          Nat.mul_le_mul hM_poly hM_poly
      _ = 2 ^ (2 * cK + 2) * (n + 2) ^ (2 * cK) := by
          have ha : 2 ^ (cK + 1) * 2 ^ (cK + 1) = 2 ^ (2 * cK + 2) := by
            rw [← pow_add]; congr 1; omega
          have hb : (n + 2) ^ cK * (n + 2) ^ cK = (n + 2) ^ (2 * cK) := by
            rw [← pow_add]; congr 1; omega
          calc _ = (2 ^ (cK + 1) * 2 ^ (cK + 1)) * ((n + 2) ^ cK * (n + 2) ^ cK) := by ring
            _ = _ := by rw [ha, hb]
      _ ≤ B := Nat.mul_le_mul (h2pow _ (by omega)) (hpow _ (by omega))
  have hMn_B : M * (n + 2) ≤ B := by
    calc M * (n + 2) ≤ (2 ^ (cK + 1) * (n + 2) ^ cK) * (n + 2) :=
          Nat.mul_le_mul_right _ hM_poly
      _ = 2 ^ (cK + 1) * (n + 2) ^ (cK + 1) := by rw [pow_succ]; ring
      _ ≤ B := Nat.mul_le_mul (h2pow _ (by omega)) (hpow _ (by omega))
  have hMEMax_B : M * EMax ≤ B := by
    have hq : (n + 1) * (2 * n + 2) ≤ 2 * (n + 2) ^ 2 := by nlinarith
    have hE : M * EMax = (M * M) * ((n + 1) * (2 * n + 2)) := by
      simp only [EMax, accMax]; ring
    rw [hE]
    calc (M * M) * ((n + 1) * (2 * n + 2))
        ≤ (2 ^ (2 * cK + 2) * (n + 2) ^ (2 * cK)) * (2 * (n + 2) ^ 2) := by
            have hM2' : M * M ≤ 2 ^ (2 * cK + 2) * (n + 2) ^ (2 * cK) := by
              calc M * M ≤ (2 ^ (cK + 1) * (n + 2) ^ cK) * (2 ^ (cK + 1) * (n + 2) ^ cK) :=
                    Nat.mul_le_mul hM_poly hM_poly
                _ = 2 ^ (2 * cK + 2) * (n + 2) ^ (2 * cK) := by
                    have ha : 2 ^ (cK + 1) * 2 ^ (cK + 1) = 2 ^ (2 * cK + 2) := by
                      rw [← pow_add]; congr 1; omega
                    have hb : (n + 2) ^ cK * (n + 2) ^ cK = (n + 2) ^ (2 * cK) := by
                      rw [← pow_add]; congr 1; omega
                    calc _ = (2 ^ (cK + 1) * 2 ^ (cK + 1)) * ((n + 2) ^ cK * (n + 2) ^ cK) := by ring
                      _ = _ := by rw [ha, hb]
            exact Nat.mul_le_mul hM2' hq
      _ = 2 ^ (2 * cK + 3) * (n + 2) ^ (2 * cK + 2) := by
          rw [pow_succ 2 (2 * cK + 2), pow_add (n + 2) (2 * cK) 2]; ring
      _ ≤ B := Nat.mul_le_mul (h2pow _ (by omega)) (hpow _ (by omega))
  have hEMax_B : EMax ≤ B := le_trans (Nat.le_mul_of_pos_left _ hM_pos) hMEMax_B
  have hMbud_B : M * budMax ≤ (cT + 1) * B := by
    unfold budMax PolyBound
    calc M * ((cT + 1) * (n + 2) ^ dT)
        ≤ (2 ^ (cK + 1) * (n + 2) ^ cK) * ((cT + 1) * (n + 2) ^ dT) :=
          Nat.mul_le_mul_right _ hM_poly
      _ = (cT + 1) * (2 ^ (cK + 1) * (n + 2) ^ (cK + dT)) := by rw [pow_add]; ring
      _ ≤ (cT + 1) * B :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (h2pow _ (by omega)) (hpow _ (by omega)))
  have hbud_B : budMax ≤ (cT + 1) * B := le_trans (Nat.le_mul_of_pos_left _ hM_pos) hMbud_B
  have hMpS_B : M * PolyBound cS dS n ≤ (cS + 1) * B := by
    unfold PolyBound
    calc M * ((cS + 1) * (n + 2) ^ dS)
        ≤ (2 ^ (cK + 1) * (n + 2) ^ cK) * ((cS + 1) * (n + 2) ^ dS) :=
          Nat.mul_le_mul_right _ hM_poly
      _ = (cS + 1) * (2 ^ (cK + 1) * (n + 2) ^ (cK + dS)) := by rw [pow_add]; ring
      _ ≤ (cS + 1) * B :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (h2pow _ (by omega)) (hpow _ (by omega)))
  set K := (cT + 2) * (cS + 2) * (cK + 2) * (dT + 2)
  have hK1 : cT + 1 ≤ K := by
    have hpos : 1 ≤ (cS + 2) * (cK + 2) * (dT + 2) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    calc cT + 1 ≤ cT + 2 := by omega
      _ ≤ (cT + 2) * ((cS + 2) * (cK + 2) * (dT + 2)) := Nat.le_mul_of_pos_right _ hpos
      _ = K := by simp only [K]; ring
  have hK2 : cS + 1 ≤ K := by
    have hpos : 1 ≤ (cT + 2) * (cK + 2) * (dT + 2) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    calc cS + 1 ≤ cS + 2 := by omega
      _ ≤ (cS + 2) * ((cT + 2) * (cK + 2) * (dT + 2)) := Nat.le_mul_of_pos_right _ hpos
      _ = K := by simp only [K]; ring
  have hK3 : cK + 1 ≤ K := by
    have hpos : 1 ≤ (cT + 2) * (cS + 2) * (dT + 2) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    calc cK + 1 ≤ cK + 2 := by omega
      _ ≤ (cK + 2) * ((cT + 2) * (cS + 2) * (dT + 2)) := Nat.le_mul_of_pos_right _ hpos
      _ = K := by simp only [K]; ring
  have hK4 : dT + cT + 2 ≤ K := by
    have h1 : dT + cT + 2 ≤ (cT + 2) * (dT + 2) := by nlinarith
    have h2 : 1 ≤ (cS + 2) * (cK + 2) := Nat.mul_pos (by omega) (by omega)
    calc dT + cT + 2 ≤ (cT + 2) * (dT + 2) := h1
      _ ≤ (cT + 2) * (dT + 2) * ((cS + 2) * (cK + 2)) := Nat.le_mul_of_pos_right _ h2
      _ = K := by simp only [K]; ring
  have hKB1 : M * budMax ≤ K * B := le_trans hMbud_B (Nat.mul_le_mul_right B hK1)
  have hKB2 : budMax ≤ K * B := le_trans hbud_B (Nat.mul_le_mul_right B hK1)
  have hKB3 : M * PolyBound cS dS n ≤ K * B := le_trans hMpS_B (Nat.mul_le_mul_right B hK2)
  have hKB4 : (cK + 1) * (n + 2) ≤ K * B := Nat.mul_le_mul hK3 hn2_B
  have hKB5 : dT * (n + 2) + cT + 2 ≤ K * B := by
    have h1 : dT * (n + 2) + cT + 2 ≤ (dT + cT + 2) * (n + 2) := by nlinarith
    exact le_trans h1 (Nat.mul_le_mul hK4 hn2_B)
  have hM2n2 : M * (2 * n + 2) ≤ 2 * B := by
    have : M * (2 * n + 2) ≤ 2 * (M * (n + 2)) := by
      have : 2 * n + 2 ≤ 2 * (n + 2) := by omega
      calc M * (2 * n + 2) ≤ M * (2 * (n + 2)) := Nat.mul_le_mul_left M this
        _ = 2 * (M * (n + 2)) := by ring
    omega
  have hMn1 : M * (n + 1) ≤ B := le_trans (Nat.mul_le_mul_left M (by omega)) hMn_B
  have hMn0 : M * n ≤ B := le_trans (Nat.mul_le_mul_left M (by omega)) hMn_B
  have hInnerM : M * innerStepB ≤ 2700 * B + 128 * (K * B) := by
    have hexp : M * innerStepB =
        (400 * (M * M) + 400 * M + 200 * (M * EMax) + 200 * (M * (2 * n + 2)) +
          220 * (M * (n + 1)) + 900 * M) +
        (120 * (M * budMax) + 8 * (M * PolyBound cS dS n)) := by
      simp only [innerStepB]; ring
    have ha : 400 * (M * M) + 400 * M + 200 * (M * EMax) + 200 * (M * (2 * n + 2)) +
        220 * (M * (n + 1)) + 900 * M ≤ 2700 * B := by omega
    have hb : 120 * (M * budMax) + 8 * (M * PolyBound cS dS n) ≤ 128 * (K * B) := by omega
    rw [hexp]; exact Nat.add_le_add ha hb
  have hOuterLe : outerStepB + 1 ≤ (3500 * K + 6000) * B := by
    have hexp : outerStepB + 1 =
        M * innerStepB +
        (60 * (M * EMax) + 60 * (M * M) + 60 * (M * n) + 300 * M + 200 * EMax +
          200 * n + 901) +
        (60 * (M * budMax) + 160 * ((cK + 1) * (n + 2)) + 80 * (dT * (n + 2) + cT + 2) +
          160 * budMax) := by
      simp only [outerStepB]; ring
    have ha : 60 * (M * EMax) + 60 * (M * M) + 60 * (M * n) + 300 * M + 200 * EMax +
        200 * n + 901 ≤ 2000 * B := by omega
    have hb : 60 * (M * budMax) + 160 * ((cK + 1) * (n + 2)) + 80 * (dT * (n + 2) + cT + 2) +
        160 * budMax ≤ 460 * (K * B) := by omega
    have hc : (2700 * B + 128 * (K * B)) + 2000 * B + 460 * (K * B) ≤
        3500 * (K * B) + 6000 * B := by omega
    have hmul : (3500 * K + 6000) * B = 3500 * (K * B) + 6000 * B := by ring
    rw [hexp, hmul]
    exact le_trans (Nat.add_le_add (Nat.add_le_add hInnerM ha) hb) hc
  have hBD : (n + 2) * B = 2 ^ (2 * cK + 4) * (n + 2) ^ D := by
    have hD1 : D = (D - 1) + 1 := by omega
    simp only [B]
    conv_rhs => rw [hD1, pow_succ]
    ring
  have hStep1 : (n + 1) * (outerStepB + 1) ≤ (3500 * K + 6000) * ((n + 2) * B) := by
    calc (n + 1) * (outerStepB + 1)
        ≤ (n + 2) * ((3500 * K + 6000) * B) := Nat.mul_le_mul (by omega) hOuterLe
      _ = (3500 * K + 6000) * ((n + 2) * B) := by ring
  have hTail : 8 * n + 44 + (4 * (5 * n + 2 * EMax + 12) + 3) + 1 ≤ 200 * ((n + 2) * B) := by
    have hB_nB : B ≤ (n + 2) * B := Nat.le_mul_of_pos_left B (by omega)
    omega
  have hSum : (3500 * K + 6000) * ((n + 2) * B) + 200 * ((n + 2) * B) ≤ PolyBound C D n := by
    rw [hBD]
    unfold PolyBound
    have hCge : (3500 * K + 6200) * 2 ^ (2 * cK + 4) ≤ C + 1 := by
      have h1 : 3500 * K + 6200 ≤ 4000 * K + 8000 := by omega
      have h2 : (3500 * K + 6200) * 2 ^ (2 * cK + 4) ≤ (4000 * K + 8000) * 2 ^ (2 * cK + 4) :=
        Nat.mul_le_mul_right _ h1
      have h3 : (4000 * K + 8000) * 2 ^ (2 * cK + 4) = C := Nat.mul_comm _ _
      exact le_trans (h3 ▸ h2) (Nat.le_succ C)
    calc (3500 * K + 6000) * (2 ^ (2 * cK + 4) * (n + 2) ^ D) +
          200 * (2 ^ (2 * cK + 4) * (n + 2) ^ D)
        = ((3500 * K + 6200) * 2 ^ (2 * cK + 4)) * (n + 2) ^ D := by ring
      _ ≤ (C + 1) * (n + 2) ^ D := Nat.mul_le_mul_right _ hCge
  have hReord : 8 * n + 44 + (n + 1) * (outerStepB + 1) +
      (4 * (5 * n + 2 * EMax + 12) + 3) + 1 =
      (n + 1) * (outerStepB + 1) + (8 * n + 44 + (4 * (5 * n + 2 * EMax + 12) + 3) + 1) := by
    ring
  rw [hReord]
  exact le_trans (Nat.add_le_add hStep1 hTail) hSum

/-- Reverse direction of Allender–Rubinstein Theorem 1:
if `S ∈ P` and `HasLogPolyKolmogorov S`, then `IsPPrintable S`. -/
theorem inP_and_hasLogPolyKolmogorov_implies_pPrintable {S : Lang}
    (hInP : InP S) (hKolm : HasLogPolyKolmogorov S) : IsPPrintable S := by
  classical
  rcases hInP with ⟨pS, cS, dS, hpS⟩
  rcases hKolm with ⟨cK, cT, dT, hK⟩
  let P : WProg := kolmPrinter pS cK cT dT
  let D : ℕ := 2 * cK + dT + dS + 6
  let C : ℕ :=
    2 ^ (2 * cK + 4) * (4000 * ((cT + 2) * (cS + 2) * (cK + 2) * (dT + 2)) + 8000)
  refine ⟨P, C, D, fun n => ?_⟩
  let L := kolmOuterRun S cK cT dT n (n + 1)
  refine ⟨L, kolmOuterRun_pairwise S cK cT dT n (n + 1), ?_, ?_⟩
  · intro w
    rw [mem_kolmOuterRun_iff S hK (le_refl _)]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
  · set M := kolmDescCount cK n
    have hM_pos : 1 ≤ M := Nat.two_pow_pos _
    set budMax := PolyBound cT dT n
    set accMax := (n + 1) * M
    set EMax := accMax * (2 * n + 2)
    set innerStepB : ℕ :=
      400 * (M + 1) + 200 * (EMax + 2 * n + 2) +
        220 * (n + 1) + 120 * budMax + 8 * PolyBound cS dS n + 900
    set outerStepB : ℕ :=
      M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 300) +
        200 * EMax + 160 * ((cK + 1) * (n + 2)) +
        80 * (dT * (n + 2) + cT + 2) + 160 * budMax + 200 * n + 900
    have hOuterStep : ∀ k < n + 1,
        let s_k := pairWord (pairWord (natToBin k) (encodeList (kolmOuterRun S cK cT dT n k)))
          (natToBin n)
        let s_k1 := pairWord
          (pairWord (natToBin (k + 1)) (encodeList (kolmOuterRun S cK cT dT n (k + 1))))
          (natToBin n)
        ComputesIn (kolmOuterStep pS cK cT dT) s_k s_k1 outerStepB := by
      intro k hk
      set acc := kolmOuterRun S cK cT dT n k
      set acc' := kolmOuterRun S cK cT dT n (k + 1)
      set bud := PolyBound cT dT k
      have hbud_le : bud ≤ budMax := polyBound_mono_n (by omega)
      have hacc_len : acc.length ≤ k * M := kolmOuterRun_length_le S cK cT dT n k
      have hacc_all : ∀ w ∈ acc, w.length ≤ k := by
        intro w hw
        have := (mem_kolmOuterRun_iff S hK (by omega) w).1 hw
        omega
      have hEacc_le : (encodeList acc).length ≤ EMax := by
        have hlen_le : acc.length ≤ accMax :=
          le_trans hacc_len (Nat.mul_le_mul_right M (by omega))
        calc (encodeList acc).length ≤ acc.length * (2 * k + 2) :=
              encodeList_length_le_of_all hacc_all
          _ ≤ EMax := Nat.mul_le_mul hlen_le (by omega)
      have hacc'_len : acc'.length ≤ (k + 1) * M := kolmOuterRun_length_le S cK cT dT n (k + 1)
      have hacc'_all : ∀ w ∈ acc', w.length ≤ n := by
        intro w hw
        have := (mem_kolmOuterRun_iff S hK (by omega) w).1 hw
        omega
      have hEacc'_le : (encodeList acc').length ≤ EMax := by
        have hlen_le : acc'.length ≤ accMax :=
          le_trans hacc'_len (Nat.mul_le_mul_right M (by omega))
        calc (encodeList acc').length ≤ acc'.length * (2 * n + 2) :=
              encodeList_length_le_of_all hacc'_all
          _ ≤ EMax := Nat.mul_le_mul hlen_le (le_refl _)
      set sk := pairWord (pairWord (natToBin k) (encodeList acc)) (natToBin n)
      have hnk : (natToBin k).length ≤ n := le_trans (natToBin_length_le_self k) (by omega)
      have hnn : (natToBin n).length ≤ n := natToBin_length_le_self n
      have hnb : (natToBin bud).length ≤ budMax :=
        le_trans (natToBin_length_le_self bud) hbud_le
      have hsk_len : sk.length ≤ 5 * n + 2 * EMax + 8 := by
        simp only [sk, pairWord_length]; omega
      have hFst : ComputesIn (.prim .fst) sk (pairWord (natToBin k) (encodeList acc))
          (2 * sk.length + 1) := by
        have h := ComputesIn.prim (op := .fst) (x := sk) (b := 2 * sk.length + 1) (by
          simp [sk, evalPrim, pairWord_length]; omega)
        simpa [sk, evalPrim] using h
      have hGetK : ComputesIn (.seq (.prim .fst) (.prim .fst)) sk (natToBin k)
          (4 * sk.length + 3) := by
        have h := ComputesIn.prim (op := .fst) (x := pairWord (natToBin k) (encodeList acc))
          (b := 2 * sk.length + 1) (by simp [sk, evalPrim, pairWord_length]; omega)
        exact ComputesIn.seq hFst (by simpa [evalPrim] using h) (by omega)
      have hGetAcc : ComputesIn (.seq (.prim .fst) (.prim .snd)) sk (encodeList acc)
          (4 * sk.length + 3) := by
        have h := ComputesIn.prim (op := .snd) (x := pairWord (natToBin k) (encodeList acc))
          (b := 2 * sk.length + 1) (by simp [sk, evalPrim, pairWord_length]; omega)
        exact ComputesIn.seq hFst (by simpa [evalPrim] using h) (by omega)
      have hGetN : ComputesIn (.prim .snd) sk (natToBin n) (2 * sk.length + 1) := by
        have h := ComputesIn.prim (op := .snd) (x := sk) (b := 2 * sk.length + 1) (by
          simp [sk, evalPrim, pairWord_length]; omega)
        simpa [sk, evalPrim] using h
      have hBudK : ComputesIn (.seq (.seq (.prim .fst) (.prim .fst)) (polyBoundProg cT dT)) sk
          (natToBin bud)
          (4 * sk.length + 20 * n + 20 * (dT * (n + 2) + cT + 2) + 20 * (cT + 1) + 20 * dT + 125) :=
        ComputesIn.seq hGetK ((polyBoundProg_computes_poly cT dT k).mono
          (b₂ := 20 * n + 20 * (dT * (n + 2) + cT + 2) + 20 * (cT + 1) + 20 * dT + 120) (by
            have : dT * (k + 2) ≤ dT * (n + 2) := Nat.mul_le_mul_left dT (by omega)
            omega)) (by omega)
      set inner0 := pairWord (pairWord (natToBin 0) (encodeList acc))
        (pairWord (natToBin k) (natToBin bud))
      set initW := pairWord inner0 (natToBin n)
      have hInit0L : ComputesIn (.pair (.const (natToBin 0)) (.seq (.prim .fst) (.prim .snd))) sk
          (pairWord (natToBin 0) (encodeList acc))
          (4 * sk.length + (encodeList acc).length + 7) :=
        ComputesIn.pair (ComputesIn.const (b := 1) (by simp)) hGetAcc
          (by simp [pairWord_length]; omega)
      have hInit0R : ComputesIn
          (.pair (.seq (.prim .fst) (.prim .fst))
            (.seq (.seq (.prim .fst) (.prim .fst)) (polyBoundProg cT dT))) sk
          (pairWord (natToBin k) (natToBin bud))
          (8 * sk.length + 22 * n + budMax + 20 * (dT * (n + 2) + cT + 2) +
            20 * (cT + 1) + 20 * dT + 132) :=
        ComputesIn.pair hGetK hBudK (by simp [pairWord_length]; omega)
      have hInner0_len : inner0.length ≤ 2 * EMax + 2 * n + budMax + 8 := by
        simp only [inner0, pairWord_length, natToBin_zero, List.length_nil]
        omega
      have hInitW_len : initW.length ≤ 4 * EMax + 5 * n + 2 * budMax + 18 := by
        simp only [initW, pairWord_length]; omega
      have hInit0 : ComputesIn
          (.pair (.pair (.const (natToBin 0)) (.seq (.prim .fst) (.prim .snd)))
            (.pair (.seq (.prim .fst) (.prim .fst))
              (.seq (.seq (.prim .fst) (.prim .fst)) (polyBoundProg cT dT))))
          sk inner0
          (12 * sk.length + 3 * (encodeList acc).length + 24 * n + 2 * budMax +
            20 * (dT * (n + 2) + cT + 2) + 20 * (cT + 1) + 20 * dT + 152) :=
        ComputesIn.pair hInit0L hInit0R (by simp [pairWord_length]; omega)
      have hInitW : ComputesIn
          (.pair
            (.pair (.pair (.const (natToBin 0)) (.seq (.prim .fst) (.prim .snd)))
              (.pair (.seq (.prim .fst) (.prim .fst))
                (.seq (.seq (.prim .fst) (.prim .fst)) (polyBoundProg cT dT))))
            (.prim .snd))
          sk initW
          (14 * sk.length + 3 * (encodeList acc).length + 25 * n + 2 * budMax +
            initW.length + 20 * (dT * (n + 2) + cT + 2) + 20 * (cT + 1) + 20 * dT + 156) :=
        ComputesIn.pair hInit0 hGetN (by
          have : (pairWord inner0 (natToBin n)).length = initW.length := rfl
          omega)
      let stSeq : ℕ → Word := fun i =>
        pairWord
          (pairWord (pairWord (natToBin i) (encodeList (kolmInnerRun S k bud i acc)))
            (pairWord (natToBin k) (natToBin bud)))
          (natToBin n)
      have hInnerLoop : ∀ i < M,
          ComputesIn (.pair (.seq (.prim .fst) (kolmInnerStep pS)) (.prim .snd))
            (stSeq i) (stSeq (i + 1))
            (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 200) := by
        intro i hi
        set accI := kolmInnerRun S k bud i acc
        have haccI_len : accI.length ≤ accMax := by
          have h1 := kolmInnerRun_length_le S k bud i acc
          have h2 : k * M + i ≤ (n + 1) * M := by
            have ha : k * M + M = (k + 1) * M := by ring
            have hb : (k + 1) * M ≤ (n + 1) * M := Nat.mul_le_mul_right M (by omega)
            omega
          exact le_trans h1 (by omega)
        have haccI_all : ∀ w ∈ accI, w.length ≤ k := by
          intro w hw
          rw [mem_kolmInnerRun] at hw
          rcases hw with hw' | ⟨hwk, _, _⟩
          · exact hacc_all w hw'
          · omega
        have haccI1_len : (kolmStepAcc S k bud i accI).length ≤ accMax := by
          have h1 := kolmInnerRun_length_le S k bud (i + 1) acc
          have h2 : k * M + (i + 1) ≤ (n + 1) * M := by
            have ha : k * M + M = (k + 1) * M := by ring
            have hb : (k + 1) * M ≤ (n + 1) * M := Nat.mul_le_mul_right M (by omega)
            omega
          simpa [kolmInnerRun, accI] using
            (show (kolmInnerRun S k bud (i + 1) acc).length ≤ accMax by omega)
        have haccI1_all : ∀ w ∈ kolmStepAcc S k bud i accI, w.length ≤ k := by
          intro w hw
          have hw' : w ∈ kolmInnerRun S k bud (i + 1) acc := hw
          rw [mem_kolmInnerRun] at hw'
          rcases hw' with h1 | ⟨h2, _, _⟩
          · exact hacc_all w h1
          · omega
        have hE1 : (encodeList accI).length ≤ EMax :=
          le_trans (encodeList_length_le_of_all haccI_all) (Nat.mul_le_mul haccI_len (by omega))
        have hE2 : (encodeList (kolmStepAcc S k bud i accI)).length ≤ EMax :=
          le_trans (encodeList_length_le_of_all haccI1_all) (Nat.mul_le_mul haccI1_len (by omega))
        have hni : (natToBin i).length ≤ M := le_trans (natToBin_length_le_self i) (by omega)
        have hni1 : (natToBin (i + 1)).length ≤ M := le_trans (natToBin_length_le_self (i + 1)) (by omega)
        have hstI_len : (stSeq i).length ≤ 8 * M + 4 * EMax + 5 * n + 2 * budMax + 20 := by
          simp only [stSeq, pairWord_length]
          have : (encodeList (kolmInnerRun S k bud i acc)).length ≤ EMax := hE1
          omega
        have hstI1_len : (stSeq (i + 1)).length ≤ 8 * M + 4 * EMax + 5 * n + 2 * budMax + 20 := by
          simp only [stSeq, kolmInnerRun, pairWord_length]
          have : (encodeList (kolmStepAcc S k bud i (kolmInnerRun S k bud i acc))).length ≤ EMax := hE2
          omega
        have hF1 : ComputesIn (.prim .fst) (stSeq i)
            (pairWord (pairWord (natToBin i) (encodeList accI)) (pairWord (natToBin k) (natToBin bud)))
            (2 * (stSeq i).length + 1) := by
          have h := ComputesIn.prim (op := .fst) (x := stSeq i) (b := 2 * (stSeq i).length + 1) (by
            simp [stSeq, evalPrim, pairWord_length]; omega)
          simpa [stSeq, accI, evalPrim] using h
        have hS1 : ComputesIn (.prim .snd) (stSeq i) (natToBin n)
            (2 * (stSeq i).length + 1) := by
          have h := ComputesIn.prim (op := .snd) (x := stSeq i) (b := 2 * (stSeq i).length + 1) (by
            simp [stSeq, evalPrim, pairWord_length]; omega)
          simpa [stSeq, evalPrim] using h
        have hStep : ComputesIn (kolmInnerStep pS)
            (pairWord (pairWord (natToBin i) (encodeList accI)) (pairWord (natToBin k) (natToBin bud)))
            (pairWord (pairWord (natToBin (i + 1)) (encodeList (kolmStepAcc S k bud i accI)))
              (pairWord (natToBin k) (natToBin bud)))
            innerStepB :=
          ComputesIn.mono
            (kolmInnerStep_computes hpS (maxIdx := M) (accLen := accMax)
              (le_of_lt hi) haccI_len haccI_all)
            (by
              have hpc : PolyBound cS dS k ≤ PolyBound cS dS n := polyBound_mono_n (by omega)
              have hmul_le : (accMax + 1) * (2 * k + 2) ≤ EMax + 2 * n + 2 := by
                have h1 : (accMax + 1) * (2 * k + 2) ≤ (accMax + 1) * (2 * n + 2) :=
                  Nat.mul_le_mul_left _ (by omega)
                have h2 : (accMax + 1) * (2 * n + 2) = EMax + (2 * n + 2) := by
                  simp only [EMax]; ring
                omega
              have h200 : 200 * ((accMax + 1) * (2 * k + 2)) ≤ 200 * (EMax + 2 * n + 2) :=
                Nat.mul_le_mul_left 200 hmul_le
              have h200' : 200 * (accMax + 1) * (2 * k + 2) = 200 * ((accMax + 1) * (2 * k + 2)) := by
                ring
              simp only [innerStepB]
              omega)
        have hL := ComputesIn.seq hF1 hStep (b := 2 * (stSeq i).length + innerStepB + 2) (by omega)
        exact ComputesIn.pair hL hS1 (by
          simp only [stSeq, kolmInnerRun] at hstI_len hstI1_len ⊢
          omega)
      have hIter := ComputesIn.iter (s := stSeq) rfl (kolmCnt_computes cK n inner0)
        hInnerLoop (b := 4 * initW.length + 40 * ((cK + 1) * (n + 2)) + 120 +
          M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 200 + 1) + 2)
        (le_refl _)
      have hAfter := ComputesIn.seq hInitW hIter
        (b := 14 * sk.length + 3 * (encodeList acc).length + 25 * n + 2 * budMax +
          5 * initW.length + 20 * (dT * (n + 2) + cT + 2) + 20 * (cT + 1) + 20 * dT +
          40 * ((cK + 1) * (n + 2)) +
          M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 200 + 1) + 280)
        (by omega)
      have hstM_len : (stSeq M).length ≤ 8 * M + 4 * EMax + 5 * n + 2 * budMax + 20 := by
        have hMlen := natToBin_length_le_self M
        simp only [stSeq, pairWord_length]
        change 2 * (2 * (2 * (natToBin M).length + 2 + (encodeList acc').length) + 2 +
          (2 * (natToBin k).length + 2 + (natToBin bud).length)) + 2 + (natToBin n).length ≤ _
        omega
      have hEx1 : ComputesIn (.prim .fst) (stSeq M)
          (pairWord (pairWord (natToBin M) (encodeList acc')) (pairWord (natToBin k) (natToBin bud)))
          (2 * (stSeq M).length + 1) := by
        have h := ComputesIn.prim (op := .fst) (x := stSeq M) (b := 2 * (stSeq M).length + 1) (by
          simp [stSeq, evalPrim, pairWord_length]; omega)
        simpa [stSeq, evalPrim, acc', kolmOuterRun] using h
      have hstM_eq : stSeq M =
          pairWord (pairWord (pairWord (natToBin M) (encodeList acc'))
            (pairWord (natToBin k) (natToBin bud))) (natToBin n) := rfl
      have hEx2 : ComputesIn (.prim .fst)
          (pairWord (pairWord (natToBin M) (encodeList acc')) (pairWord (natToBin k) (natToBin bud)))
          (pairWord (natToBin M) (encodeList acc')) (2 * (stSeq M).length + 1) := by
        have hsub : (pairWord (pairWord (natToBin M) (encodeList acc'))
            (pairWord (natToBin k) (natToBin bud))).length ≤ (stSeq M).length := by
          rw [hstM_eq]; simp only [pairWord_length]; omega
        have hsub2 : (pairWord (natToBin M) (encodeList acc')).length ≤ (stSeq M).length := by
          rw [hstM_eq]; simp only [pairWord_length]; omega
        have h := ComputesIn.prim (op := .fst)
          (x := pairWord (pairWord (natToBin M) (encodeList acc')) (pairWord (natToBin k) (natToBin bud)))
          (b := 2 * (stSeq M).length + 1) (by simp only [evalPrim, unpairWord_pairWord]; omega)
        simpa [evalPrim] using h
      have hEx3 : ComputesIn (.prim .snd) (pairWord (natToBin M) (encodeList acc'))
          (encodeList acc') (2 * (stSeq M).length + 1) := by
        have hsub2 : (pairWord (natToBin M) (encodeList acc')).length ≤ (stSeq M).length := by
          rw [hstM_eq]; simp only [pairWord_length]; omega
        have hsub3 : (encodeList acc').length ≤ (stSeq M).length := by
          rw [hstM_eq]; simp only [pairWord_length]; omega
        have h := ComputesIn.prim (op := .snd) (x := pairWord (natToBin M) (encodeList acc'))
          (b := 2 * (stSeq M).length + 1) (by simp only [evalPrim, unpairWord_pairWord]; omega)
        simpa [evalPrim] using h
      have hA1 := ComputesIn.seq hAfter hEx1
        (b := 14 * sk.length + 3 * (encodeList acc).length + 25 * n + 2 * budMax +
          5 * initW.length + 2 * (stSeq M).length + 20 * (dT * (n + 2) + cT + 2) +
          20 * (cT + 1) + 20 * dT + 40 * ((cK + 1) * (n + 2)) +
          M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 200 + 1) + 283)
        (by omega)
      have hA2 := ComputesIn.seq hA1 hEx2
        (b := 14 * sk.length + 3 * (encodeList acc).length + 25 * n + 2 * budMax +
          5 * initW.length + 4 * (stSeq M).length + 20 * (dT * (n + 2) + cT + 2) +
          20 * (cT + 1) + 20 * dT + 40 * ((cK + 1) * (n + 2)) +
          M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 200 + 1) + 286)
        (by omega)
      have hNewAcc := ComputesIn.seq hA2 hEx3
        (b := 14 * sk.length + 3 * (encodeList acc).length + 25 * n + 2 * budMax +
          5 * initW.length + 6 * (stSeq M).length + 20 * (dT * (n + 2) + cT + 2) +
          20 * (cT + 1) + 20 * dT + 40 * ((cK + 1) * (n + 2)) +
          M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 200 + 1) + 290)
        (by omega)
      have hNextK : ComputesIn (.seq (.seq (.prim .fst) (.prim .fst)) (.prim .natSucc)) sk
          (natToBin (k + 1)) (4 * sk.length + 2 * n + 6) := by
        have h := ComputesIn.prim (op := .natSucc) (x := natToBin k) (b := 2 * n + 2) (by
          have := natToBin_length_le_self (k + 1)
          simp [evalPrim]; omega)
        exact ComputesIn.seq hGetK (by simpa [evalPrim] using h) (by omega)
      have hnk1 : (natToBin (k + 1)).length ≤ n + 1 :=
        le_trans (natToBin_length_le_self (k + 1)) (by omega)
      have hPairL := ComputesIn.pair hNextK hNewAcc
        (b := 18 * sk.length + 3 * (encodeList acc).length + (encodeList acc').length +
          29 * n + 2 * budMax + 5 * initW.length + 6 * (stSeq M).length +
          20 * (dT * (n + 2) + cT + 2) + 20 * (cT + 1) + 20 * dT + 40 * ((cK + 1) * (n + 2)) +
          M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 200 + 1) + 305)
        (by simp [pairWord_length]; omega)
      refine ComputesIn.pair hPairL hGetN ?_
      have hdT_le : dT ≤ dT * (n + 2) := Nat.le_mul_of_pos_right dT (by omega)
      have hM_mul : M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 200 + 1) + 50 * M ≤
          M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 300) := by
        have h1 : M * 201 + 50 * M ≤ M * 300 := by omega
        have h2 : M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 200 + 1) + 50 * M =
            M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n) + (M * 201 + 50 * M) := by
          ring
        have h3 : M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n + 300) =
            M * (innerStepB + 60 * EMax + 60 * M + 60 * budMax + 60 * n) + M * 300 := by
          ring
        omega
      simp only [outerStepB, pairWord_length]
      omega
    set initOuter := pairWord (pairWord (natToBin 0) (encodeList [])) (natToBin n)
    have hInitOuter : ComputesIn
        (.pair (.pair (.const (natToBin 0)) (.const (encodeList []))) (.prim .lenBin))
        (unary n) initOuter (4 * n + 20) := by
      have hL := ComputesIn.pair (x := unary n) (ComputesIn.const (w := natToBin 0) (b := 1) (by simp))
        (ComputesIn.const (w := encodeList []) (b := 1) (by simp [encodeList]))
        (b := 5) (by simp [pairWord_length, encodeList])
      have hR : ComputesIn (.prim .lenBin) (unary n) (natToBin n) (2 * n + 1) := by
        have h := ComputesIn.prim (op := .lenBin) (x := unary n) (b := 2 * n + 1) (by
          have := natToBin_length_le_self n
          simp [evalPrim, unary_length]; omega)
        simpa [evalPrim, unary_length] using h
      exact ComputesIn.pair hL hR (by
        have := natToBin_length_le_self n
        simp [pairWord_length, encodeList]; omega)
    have hOuterCnt : ComputesIn (.seq (.prim .snd) (.prim .natSucc)) initOuter (natToBin (n + 1))
        (4 * n + 20) := by
      have hnn := natToBin_length_le_self n
      have hnn1 := natToBin_length_le_self (n + 1)
      have h1 : ComputesIn (.prim .snd) initOuter (natToBin n) (2 * n + 10) := by
        have h := ComputesIn.prim (op := .snd) (x := initOuter) (b := 2 * n + 10) (by
          simp [initOuter, evalPrim, pairWord_length, encodeList]; omega)
        simpa [initOuter, evalPrim] using h
      have h2 : ComputesIn (.prim .natSucc) (natToBin n) (natToBin (n + 1)) (2 * n + 2) := by
        have h := ComputesIn.prim (op := .natSucc) (x := natToBin n) (b := 2 * n + 2) (by
          simp [evalPrim]; omega)
        simpa [evalPrim] using h
      exact ComputesIn.seq h1 h2 (by omega)
    let outerSeq : ℕ → Word := fun k =>
      pairWord (pairWord (natToBin k) (encodeList (kolmOuterRun S cK cT dT n k))) (natToBin n)
    have hOuterIter : ComputesIn (.iter (.seq (.prim .snd) (.prim .natSucc))
        (kolmOuterStep pS cK cT dT)) initOuter (outerSeq (n + 1))
        (4 * n + 20 + (n + 1) * (outerStepB + 1) + 2) :=
      ComputesIn.iter (s := outerSeq) rfl hOuterCnt hOuterStep (by omega)
    have hFullIter := ComputesIn.seq hInitOuter hOuterIter
      (b := 8 * n + 44 + (n + 1) * (outerStepB + 1)) (by omega)
    have hL_all : ∀ w ∈ L, w.length ≤ n := by
      intro w hw
      have := (mem_kolmOuterRun_iff S hK (le_refl _) w).1 hw
      omega
    have hEL_le : (encodeList L).length ≤ EMax := by
      have hlen := kolmOuterRun_length_le S cK cT dT n (n + 1)
      exact le_trans (encodeList_length_le_of_all hL_all) (Nat.mul_le_mul hlen (le_refl _))
    have hFinLen : (outerSeq (n + 1)).length ≤ 5 * n + 2 * EMax + 12 := by
      have h1 := natToBin_length_le_self (n + 1)
      have h2 := natToBin_length_le_self n
      simp only [outerSeq, pairWord_length]
      change 2 * (2 * (natToBin (n + 1)).length + 2 + (encodeList L).length) + 2 + (natToBin n).length ≤ _
      omega
    have hExt1 : ComputesIn (.prim .fst) (outerSeq (n + 1))
        (pairWord (natToBin (n + 1)) (encodeList L)) (2 * (outerSeq (n + 1)).length + 1) := by
      have h := ComputesIn.prim (op := .fst) (x := outerSeq (n + 1))
        (b := 2 * (outerSeq (n + 1)).length + 1) (by
          simp [outerSeq, evalPrim, pairWord_length]; omega)
      simpa [outerSeq, L, evalPrim] using h
    have hExt2 : ComputesIn (.prim .snd) (pairWord (natToBin (n + 1)) (encodeList L))
        (encodeList L) (2 * (outerSeq (n + 1)).length + 1) := by
      have h := ComputesIn.prim (op := .snd) (x := pairWord (natToBin (n + 1)) (encodeList L))
        (b := 2 * (outerSeq (n + 1)).length + 1) (by
          simp [outerSeq, L, evalPrim, pairWord_length]; omega)
      simpa [evalPrim] using h
    have hExt := ComputesIn.seq hExt1 hExt2 (b := 4 * (outerSeq (n + 1)).length + 3) (by omega)
    refine ComputesIn.seq hFullIter hExt ?_
    have hTot : 8 * n + 44 + (n + 1) * (outerStepB + 1) +
        (4 * (5 * n + 2 * EMax + 12) + 3) + 1 ≤ PolyBound C D n :=
      kolm_total_poly_bound cK cT dT cS dS n
    omega

/-- **Flagship Theorem 1 (Allender & Rubinstein 1988, Theorem 1):**
A language `S` is `P`-printable if and only if `S ∈ P` and `S` has logarithmic-length,
polynomial-time conditional Kolmogorov complexity `K^p[O(log n), poly]`. -/
theorem ar88_pPrintable_iff_inP_and_logKolm (S : Lang) :
    IsPPrintable S ↔ InP S ∧ HasLogPolyKolmogorov S :=
  ⟨fun hP => ⟨pPrintable_implies_inP hP, pPrintable_implies_hasLogPolyKolmogorov hP⟩,
   fun ⟨hInP, hKolm⟩ => inP_and_hasLogPolyKolmogorov_implies_pPrintable hInP hKolm⟩

end PNP.AR88PPrintableAndKolmogorovCore
