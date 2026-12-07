/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Relativized Exponential Classes and Unconditional Time-Hierarchy Floors (BFFT 2001, Core 1)

This module establishes the concrete clocked relativized complexity-class foundation for the
formalization of Harry Buhrman, Stephen Fenner, Lance Fortnow, and Leen Torenvliet (2001),
*"Two Oracles That Force a Big Crunch"*, *Computational Complexity* **10**(1):22–32
(`doi:10.1007/s00037-001-8190-2`).

## Main Components

1. **Self-Delimiting Word Coding & Big-Endian Bit Vectors (`Section 1`):**
   Provides self-delimiting unary/pair encodings (`unary`, `pairNatWord`, `pairWord`),
   big-endian fixed-width binary conversions (`natToBitsBE`, `bitsBEToNat`) aligning
   lexicographic bit-vector order with natural-number `<`, exact finite enumerations
   (`allWordsOfLen`, `allWordsUpTo`), and transcript serialization (`encodeTranscript`).

2. **Concrete Countable Charged Oracle Machine (`OracleProg`, `Section 2–3`):**
   Defines a finite-syntax, bijectively enumerable oracle program language `OracleProg`
   with explicit `encodeProg`/`decodeProg` round-trip (`decodeProg_encodeProg`) and charged
   oracle-query semantics (`evalProg`): every oracle query `q` requires `q.length + 1 ≤ fuel`,
   yielding exact query-count (`evalProg_queries_length_le`), query-length
   (`evalProg_query_word_length_lt`), and query-footprint locality (`evalProg_congr`) laws
   by pure structural recursion on `fuel`.

3. **Relativized Complexity Classes & Closure Laws (`Section 4`):**
   Defines `InPRel O`, `InUPRel O`, `InNPRel O`, `InCoNPRel O`, `InPNPRel O`
   (`Δ_2^{P, O}`, deterministic polynomial-time machines querying an `NP^O` oracle),
   `InEXPRel O`, and `InNEXPRel O`, proving the full inclusion chain
   `P^O ⊆ UP^O ⊆ NP^O ⊆ P^{NP^O} ⊆ EXP^O ⊆ NEXP^O`, complementation closure of `P^O`,
   `P^{NP^O}`, and `EXP^O`, and the collapse lemma `NP^O = co-NP^O → P^{NP^O} = NP^O`.

4. **Unconditional Relativized Time-Hierarchy Floors (`Section 5`):**
   Proves for **every** oracle `O`:
   - `bfft01_P_strict_subset_EXP_all_oracles`: `P^O ⊊ EXP^O` by direct clocked diagonalization.
   - `bfft01_NP_strict_subset_NEXP_all_oracles`: `NP^O ⊊ NEXP^O` by Žák's (1983) relativized
     delayed diagonalization over disjoint intervals `[zakStart idx, zakEnd idx]`.
   - Sharpness corollaries: any collapse `NEXP^O = P^{NP^O}` forces `NP^O ≠ co-NP^O` and
     `P^O ⊊ NP^O ⊊ P^{NP^O}`, and any collapse `EXP^O = NP^O` forces `NP^O = co-NP^O` and
     `P^O ⊊ NP^O`.
-/

namespace PNP.BFFT01RelativizedExpAndHierarchyBoundsCore

/-- Local non-deprecated positive `if`-reduction lemma. -/
private theorem ite_pos {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : p) :
    (if p then a else b) = a := by
  split_ifs; rfl

/-- Local non-deprecated negative `if`-reduction lemma. -/
private theorem ite_neg {p : Prop} [Decidable p] {α : Sort*} {a b : α} (h : ¬p) :
    (if p then a else b) = b := by
  split_ifs; rfl

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, and Big-Endian Bit Vectors -/

/-- Binary words over `{false, true}` used for inputs, witnesses, and oracle queries. -/
abbrev Word := List Bool

/-- Unary prefix `1^n 0` of length `n + 1`. -/
def unary (n : Nat) : Word :=
  List.replicate n true ++ [false]

/-- Exact length of `unary n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parse a leading unary prefix `1^n 0`, returning `some (n, rest)`. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_unary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [unary, List.replicate_succ, List.cons_append, parseUnary] at ih ⊢
    rw [ih]
    rfl

/-- Soundness of `parseUnary`: any word parsing to `(n, rest)` equals `unary n ++ rest`. -/
theorem parseUnary_sound : ∀ (w : Word) (n : Nat) (rest : Word),
    parseUnary w = some (n, rest) → w = unary n ++ rest
  | [], _, _, h => by cases h
  | false :: rs, n, rest, h => by
    simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | true :: rs, n, rest, h => by
    simp only [parseUnary] at h
    cases hp : parseUnary rs with
    | none => simp [hp] at h
    | some p =>
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have ih := parseUnary_sound rs p.1 p.2 hp
      simp [unary, List.replicate_succ, ih]

/-- Self-delimiting pairing of a natural number and a word: `unary e ++ x`. -/
def pairNatWord (e : Nat) (x : Word) : Word :=
  unary e ++ x

/-- Inverse of `pairNatWord`. -/
def unpairNatWord (z : Word) : Option (Nat × Word) :=
  parseUnary z

/-- Exact length of `pairNatWord e x`. -/
@[simp] theorem pairNatWord_length (e : Nat) (x : Word) :
    (pairNatWord e x).length = e + 1 + x.length := by
  simp [pairNatWord, Nat.add_assoc]

/-- Round-trip law for `pairNatWord` and `unpairNatWord`. -/
@[simp] theorem unpairNatWord_pairNatWord (e : Nat) (x : Word) :
    unpairNatWord (pairNatWord e x) = some (e, x) :=
  parseUnary_unary_append e x

/-- Injectivity of `pairNatWord` in both coordinates. -/
theorem pairNatWord_injective {e₁ e₂ : Nat} {x₁ x₂ : Word}
    (h : pairNatWord e₁ x₁ = pairNatWord e₂ x₂) : e₁ = e₂ ∧ x₁ = x₂ := by
  have h' := congrArg unpairNatWord h
  simpa using h'

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word :=
  unary x.length ++ x ++ y

/-- Inverse of `pairWord`. -/
def unpairWord (z : Word) : Option (Word × Word) :=
  match parseUnary z with
  | none => none
  | some (n, rest) =>
    if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- Exact length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp [pairWord]
  omega

/-- Round-trip law for `pairWord` and `unpairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord
  rw [List.append_assoc, parseUnary_unary_append]
  simp

/-- Soundness of `unpairWord`: `unpairWord z = some (x, y)` implies `z = pairWord x y`. -/
theorem unpairWord_sound {z x y : Word} (h : unpairWord z = some (x, y)) :
    z = pairWord x y := by
  unfold unpairWord at h
  cases hp : parseUnary z with
  | none => simp [hp] at h
  | some p =>
    simp only [hp] at h
    split_ifs at h with hle
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hlen : (p.2.take p.1).length = p.1 := by simp [Nat.min_eq_left hle]
      rw [parseUnary_sound z p.1 p.2 hp, pairWord, hlen, List.append_assoc, List.take_append_drop]

/-- Injectivity of `pairWord` in both coordinates. -/
theorem pairWord_injective {x₁ y₁ x₂ y₂ : Word}
    (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h' := congrArg unpairWord h
  simpa using h'

/-- Big-endian fixed-width `len`-bit binary encoding of `n` (MSB first, LSB last). -/
def natToBitsBE : Nat → Nat → Word
  | 0, _ => []
  | len + 1, n => natToBitsBE len (n / 2) ++ [n % 2 == 1]

/-- Big-endian binary decoding of a word into a natural number. -/
def bitsBEToNat : Word → Nat :=
  List.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

/-- Exact length of `natToBitsBE len n`. -/
@[simp] theorem natToBitsBE_length (len n : Nat) :
    (natToBitsBE len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ k ih => simp [natToBitsBE, ih]

/-- Helper foldl shift law for `bitsBEToNat`. -/
private theorem foldl_bits_shift (w : Word) (acc : Nat) :
    List.foldl (fun a b => 2 * a + if b then 1 else 0) acc w =
      acc * 2 ^ w.length + bitsBEToNat w := by
  induction w generalizing acc with
  | nil => simp [bitsBEToNat]
  | cons b ws ih =>
    simp only [List.foldl_cons, List.length_cons, bitsBEToNat] at ih ⊢
    rw [ih (2 * acc + if b then 1 else 0), ih (2 * 0 + if b then 1 else 0)]
    have hpow : 2 ^ (ws.length + 1) = 2 * 2 ^ ws.length := by ring
    rw [hpow]
    cases b <;> simp <;> ring

/-- Append decomposition of `bitsBEToNat`. -/
theorem bitsBEToNat_append (p v : Word) :
    bitsBEToNat (p ++ v) = bitsBEToNat p * 2 ^ v.length + bitsBEToNat v := by
  unfold bitsBEToNat
  rw [List.foldl_append]
  exact foldl_bits_shift v (bitsBEToNat p)

/-- Single-bit evaluation of `bitsBEToNat`. -/
@[simp] theorem bitsBEToNat_singleton (b : Bool) :
    bitsBEToNat [b] = if b then 1 else 0 := by
  cases b <;> rfl

/-- Empty-word evaluation of `bitsBEToNat`. -/
@[simp] theorem bitsBEToNat_nil : bitsBEToNat [] = 0 := rfl

/-- Strict upper bound `bitsBEToNat w < 2 ^ w.length`. -/
theorem bitsBEToNat_lt (w : Word) : bitsBEToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b ws ih =>
    have hcons : b :: ws = [b] ++ ws := rfl
    rw [hcons, bitsBEToNat_append, bitsBEToNat_singleton]
    simp only [List.length_append, List.length_singleton]
    have hpow : 2 ^ (1 + ws.length) = 2 * 2 ^ ws.length := by
      rw [Nat.add_comm, Nat.pow_succ]; ring
    rw [hpow]
    cases b <;> simp <;> omega

/-- Round-trip `bitsBEToNat (natToBitsBE len n) = n` for all `n < 2 ^ len`. -/
theorem bitsBEToNat_natToBitsBE (len n : Nat) (h : n < 2 ^ len) :
    bitsBEToNat (natToBitsBE len n) = n := by
  induction len generalizing n with
  | zero =>
    simp at h
    simp [natToBitsBE, h]
  | succ k ih =>
    simp only [natToBitsBE]
    rw [bitsBEToNat_append, bitsBEToNat_singleton]
    have hlt : n / 2 < 2 ^ k := by
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      omega
    rw [ih (n / 2) hlt]
    simp only [List.length_singleton, Nat.pow_one]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with hm | hm <;> simp [hm] <;> omega

/-- Inverse round-trip `natToBitsBE w.length (bitsBEToNat w) = w`. -/
theorem natToBitsBE_bitsBEToNat (w : Word) :
    natToBitsBE w.length (bitsBEToNat w) = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton ws b ih =>
    rw [List.length_append, List.length_singleton, bitsBEToNat_append, bitsBEToNat_singleton]
    simp only [List.length_singleton, Nat.pow_one, natToBitsBE]
    cases b with
    | false =>
      simp [ih]
    | true =>
      have hdiv : (bitsBEToNat ws * 2 + 1) / 2 = bitsBEToNat ws := by omega
      have hmod : (bitsBEToNat ws * 2 + 1) % 2 = 1 := by omega
      simp [hdiv, hmod, ih]

/-- Last bit of `natToBitsBE (len + 1) n` equals `n % 2 == 1`. -/
theorem natToBitsBE_getLast (len n : Nat) :
    (natToBitsBE (len + 1) n).getLast? = some (n % 2 == 1) := by
  simp [natToBitsBE]

/-- Last bit of a non-empty word equals the parity of `bitsBEToNat`. -/
theorem getLast_eq_parity (w : Word) (hne : w ≠ []) :
    w.getLast? = some (bitsBEToNat w % 2 == 1) := by
  induction w using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton ws b _ =>
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b []),
      List.getLast?_singleton, bitsBEToNat_append, bitsBEToNat_singleton, List.length_singleton,
      Nat.pow_one]
    cases b <;> simp

/-- Prefix-interval characterization: `u` of length `L` extends `p` iff its big-endian integer
lies in `[bitsBEToNat p * 2^(L - p.length), (bitsBEToNat p + 1) * 2^(L - p.length))`. -/
theorem prefix_iff_bitsBEToNat_range {L : Nat} {p u : Word}
    (hu : u.length = L) (hp : p.length ≤ L) :
    (∃ v : Word, v.length = L - p.length ∧ u = p ++ v) ↔
      bitsBEToNat p * 2 ^ (L - p.length) ≤ bitsBEToNat u ∧
      bitsBEToNat u < (bitsBEToNat p + 1) * 2 ^ (L - p.length) := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [bitsBEToNat_append, hv]
    have hlt := bitsBEToNat_lt v
    rw [hv] at hlt
    constructor
    · omega
    · rw [Nat.add_mul, Nat.one_mul]
      omega
  · rintro ⟨hlo, hhi⟩
    refine ⟨u.drop p.length, by simp [hu], ?_⟩
    have htake_len : (u.take p.length).length = p.length := by simp [hu, Nat.min_eq_left hp]
    have hdrop_len : (u.drop p.length).length = L - p.length := by simp [hu]
    have hsplit : u = u.take p.length ++ u.drop p.length := (List.take_append_drop _ _).symm
    have hval : bitsBEToNat u =
        bitsBEToNat (u.take p.length) * 2 ^ (L - p.length) + bitsBEToNat (u.drop p.length) := by
      conv_lhs => rw [hsplit]
      rw [bitsBEToNat_append, hdrop_len]
    have hdrop_lt : bitsBEToNat (u.drop p.length) < 2 ^ (L - p.length) := by
      rw [← hdrop_len]; exact bitsBEToNat_lt _
    have hpow_pos : 0 < 2 ^ (L - p.length) := Nat.two_pow_pos _
    have heq_nat : bitsBEToNat (u.take p.length) = bitsBEToNat p := by
      have hhi' : bitsBEToNat u < bitsBEToNat p * 2 ^ (L - p.length) + 2 ^ (L - p.length) := by
        simpa [Nat.add_mul] using hhi
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have : (bitsBEToNat (u.take p.length) + 1) * 2 ^ (L - p.length) ≤
            bitsBEToNat p * 2 ^ (L - p.length) := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · have : (bitsBEToNat p + 1) * 2 ^ (L - p.length) ≤
            bitsBEToNat (u.take p.length) * 2 ^ (L - p.length) := Nat.mul_le_mul_right _ hgt
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
    have htake_eq : u.take p.length = p := by
      have h1 := natToBitsBE_bitsBEToNat (u.take p.length)
      have h2 := natToBitsBE_bitsBEToNat p
      rw [htake_len, heq_nat] at h1
      exact h1.symm.trans h2
    conv_lhs => rw [hsplit, htake_eq]

/-- Exact enumeration of all `2 ^ len` binary words of length `len`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | len + 1 =>
    let prev := allWordsOfLen len
    prev.map (false :: ·) ++ prev.map (true :: ·)

/-- Exact cardinality of `allWordsOfLen len`. -/
@[simp] theorem allWordsOfLen_length (len : Nat) :
    (allWordsOfLen len).length = 2 ^ len := by
  induction len with
  | zero => rfl
  | succ k ih =>
    simp [allWordsOfLen, ih, Nat.pow_succ]
    omega

/-- Membership characterization for `allWordsOfLen len`. -/
theorem mem_allWordsOfLen {len : Nat} {w : Word} :
    w ∈ allWordsOfLen len ↔ w.length = len := by
  induction len generalizing w with
  | zero =>
    simp [allWordsOfLen]
  | succ k ih =>
    cases w with
    | nil =>
      simp [allWordsOfLen]
    | cons b ws =>
      cases b <;> simp [allWordsOfLen, ih]

/-- `allWordsOfLen len` has no duplicate words. -/
theorem allWordsOfLen_nodup (len : Nat) : (allWordsOfLen len).Nodup := by
  induction len with
  | zero => simp [allWordsOfLen]
  | succ k ih =>
    simp only [allWordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hb
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    simp

/-- Exact enumeration of all binary words of length at most `maxLen`. -/
def allWordsUpTo : Nat → List Word
  | 0 => allWordsOfLen 0
  | n + 1 => allWordsUpTo n ++ allWordsOfLen (n + 1)

/-- Membership characterization for `allWordsUpTo maxLen`. -/
theorem mem_allWordsUpTo {maxLen : Nat} {w : Word} :
    w ∈ allWordsUpTo maxLen ↔ w.length ≤ maxLen := by
  induction maxLen with
  | zero =>
    simp [allWordsUpTo, mem_allWordsOfLen]
  | succ n ih =>
    simp only [allWordsUpTo, List.mem_append, ih, mem_allWordsOfLen]
    omega

/-- Exact length bound `(allWordsUpTo maxLen).length < 2 ^ (maxLen + 1)`. -/
theorem allWordsUpTo_length_lt (maxLen : Nat) :
    (allWordsUpTo maxLen).length < 2 ^ (maxLen + 1) := by
  induction maxLen with
  | zero => decide
  | succ n ih =>
    simp only [allWordsUpTo, List.length_append, allWordsOfLen_length]
    have hpow : 2 ^ (n + 1 + 1) = 2 ^ (n + 1) + 2 ^ (n + 1) := by
      rw [Nat.pow_succ]; omega
    omega

/-- Encode a list of natural numbers into `Nat` via Cantor pairing. -/
def encodeNatList : List Nat → Nat
  | [] => 0
  | a :: as => Nat.pair a (encodeNatList as) + 1

/-- Decode a natural number back into `List Nat`. -/
def decodeNatList (n : Nat) : List Nat :=
  if h : n = 0 then []
  else
    let p := Nat.unpair (n - 1)
    have hlt : p.2 < n := by
      have hle : p.2 ≤ n - 1 := Nat.unpair_right_le (n - 1)
      omega
    p.1 :: decodeNatList p.2
termination_by n

/-- Round-trip law for `encodeNatList` and `decodeNatList`. -/
@[simp] theorem decodeNatList_encodeNatList (xs : List Nat) :
    decodeNatList (encodeNatList xs) = xs := by
  induction xs with
  | nil => rw [encodeNatList, decodeNatList]; simp
  | cons a as ih =>
    rw [encodeNatList, decodeNatList]
    simp [Nat.unpair_pair, ih]

/-- Encode a `Word` into `Nat`. -/
def encodeWord (w : Word) : Nat :=
  encodeNatList (w.map fun b => if b then 1 else 0)

/-- Decode a `Nat` into a `Word`. -/
def decodeWord (n : Nat) : Word :=
  (decodeNatList n).map fun k => k != 0

/-- Round-trip law for `encodeWord` and `decodeWord`. -/
@[simp] theorem decodeWord_encodeWord (w : Word) :
    decodeWord (encodeWord w) = w := by
  unfold decodeWord encodeWord
  rw [decodeNatList_encodeNatList, List.map_map]
  have hid : ((fun k => (k != 0)) ∘ (fun b => if b then 1 else 0)) = id := by
    funext b; cases b <;> rfl
  simp [hid]

/-- Serialize a finite oracle-answer transcript `List (Word × Bool × Word)` into a `Word`. -/
def encodeTranscript : List (Word × Bool × Word) → Word
  | [] => [false]
  | (q, ans, wit) :: rest =>
    true :: ans :: pairWord q (pairWord wit (encodeTranscript rest))

/-- Deserialize a `Word` into a finite oracle-answer transcript. -/
def decodeTranscript : Word → Option (List (Word × Bool × Word))
  | [false] => some []
  | true :: ans :: rest =>
    match unpairWord rest with
    | none => none
    | some (q, rest₁) =>
      match unpairWord rest₁ with
      | none => none
      | some (wit, rest₂) =>
        if _h : rest₂.length < rest.length + 2 then
          (decodeTranscript rest₂).map fun tl => (q, ans, wit) :: tl
        else none
  | _ => none
termination_by w => w.length
decreasing_by
  simp_wf
  omega

/-- Round-trip law for `encodeTranscript` and `decodeTranscript`. -/
@[simp] theorem decodeTranscript_encodeTranscript (tbl : List (Word × Bool × Word)) :
    decodeTranscript (encodeTranscript tbl) = some tbl := by
  induction tbl with
  | nil => rw [encodeTranscript, decodeTranscript]
  | cons hd tl ih =>
    rcases hd with ⟨q, ans, wit⟩
    rw [encodeTranscript, decodeTranscript]
    simp only [unpairWord_pairWord]
    have hlt : (encodeTranscript tl).length <
        (pairWord q (pairWord wit (encodeTranscript tl))).length + 2 := by
      simp [pairWord_length]
      omega
    simp only [hlt, ↓reduceDIte, ih]
    rfl

/-- Length upper bound for `encodeTranscript tbl` when every entry has `|q| ≤ qMax`, `|wit| ≤ wMax`. -/
theorem encodeTranscript_length_le (tbl : List (Word × Bool × Word)) (qMax wMax : Nat)
    (hq : ∀ e ∈ tbl, e.1.length ≤ qMax) (hw : ∀ e ∈ tbl, e.2.2.length ≤ wMax) :
    (encodeTranscript tbl).length ≤ tbl.length * (2 * qMax + 2 * wMax + 4) + 1 := by
  induction tbl with
  | nil => simp [encodeTranscript]
  | cons hd tl ih =>
    rcases hd with ⟨q, ans, wit⟩
    have hq0 : q.length ≤ qMax := hq (q, ans, wit) (by simp)
    have hw0 : wit.length ≤ wMax := hw (q, ans, wit) (by simp)
    have iht := ih (fun e he => hq e (by simp [he])) (fun e he => hw e (by simp [he]))
    simp only [encodeTranscript, List.length_cons, pairWord_length]
    have hmul : (tl.length + 1) * (2 * qMax + 2 * wMax + 4) =
        tl.length * (2 * qMax + 2 * wMax + 4) + (2 * qMax + 2 * wMax + 4) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ## Section 2: Clock Bounds, Padded Instances, and Shared Coding Formats -/

/-- Canonical polynomial resource bound `c * (n + 1)^k + 1` (always positive). -/
def polyBound (c k n : Nat) : Nat :=
  c * (n + 1) ^ k + 1

/-- Canonical exponential resource bound `2 ^ (c * (n + 1)^k + 2)`. -/
def expBound (c k n : Nat) : Nat :=
  2 ^ (c * (n + 1) ^ k + 2)

/-- `polyBound` is monotone in `n`. -/
theorem polyBound_mono {c k n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    polyBound c k n₁ ≤ polyBound c k n₂ := by
  unfold polyBound
  have hp : (n₁ + 1) ^ k ≤ (n₂ + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have hm : c * (n₁ + 1) ^ k ≤ c * (n₂ + 1) ^ k := Nat.mul_le_mul_left c hp
  omega

/-- `expBound` is monotone in `n`. -/
theorem expBound_mono {c k n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    expBound c k n₁ ≤ expBound c k n₂ := by
  unfold expBound
  have hp : (n₁ + 1) ^ k ≤ (n₂ + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have hm : c * (n₁ + 1) ^ k ≤ c * (n₂ + 1) ^ k := Nat.mul_le_mul_left c hp
  exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Padded universal machine instance `pairNatWord code (pairWord x (1^m))`. -/
def padInstance (code : Nat) (x : Word) (m : Nat) : Word :=
  pairNatWord code (pairWord x (List.replicate m true))

/-- Unpack a padded universal machine instance into `(code, x, padLen)`. -/
def unpadInstance (z : Word) : Option (Nat × Word × Nat) :=
  match unpairNatWord z with
  | none => none
  | some (code, rest) =>
    match unpairWord rest with
    | none => none
    | some (x, pad) => some (code, x, pad.length)

/-- Round-trip law for `padInstance` and `unpadInstance`. -/
@[simp] theorem unpadInstance_padInstance (code : Nat) (x : Word) (m : Nat) :
    unpadInstance (padInstance code x m) = some (code, x, m) := by
  simp [unpadInstance, padInstance]

/-- Exact length of `padInstance code x m`. -/
@[simp] theorem padInstance_length (code : Nat) (x : Word) (m : Nat) :
    (padInstance code x m).length = code + 2 * x.length + m + 2 := by
  simp [padInstance, pairNatWord_length, pairWord_length]
  omega

/-- Key bit-length `2m^2 + 8m + 10` for the First Big Crunch `max_lex` coding block. -/
def codeALen (m : Nat) : Nat :=
  2 * m * m + 8 * m + 10

/-- Oracle-query wire format for First Big Crunch coding entries `(1, z, u)`. -/
def encodeCodeA (z u : Word) : Word :=
  true :: pairWord z u

/-- Injectivity of `encodeCodeA`. -/
theorem encodeCodeA_injective {z₁ u₁ z₂ u₂ : Word}
    (h : encodeCodeA z₁ u₁ = encodeCodeA z₂ u₂) : z₁ = z₂ ∧ u₁ = u₂ := by
  simp only [encodeCodeA, List.cons.injEq, true_and] at h
  exact pairWord_injective h

/-- Length of `encodeCodeA z u`. -/
@[simp] theorem encodeCodeA_length (z u : Word) :
    (encodeCodeA z u).length = 2 * z.length + u.length + 2 := by
  simp [encodeCodeA, pairWord_length]

/-- Key bit-length `3m + 4` for the Second Big Crunch hidden-key coding block. -/
def keyBLen (m : Nat) : Nat :=
  3 * m + 4

/-- Oracle-query wire format for Second Big Crunch coding entries `(1, b, z, k)`. -/
def encodeCodeB (z k : Word) (b : Bool) : Word :=
  true :: b :: pairWord z k

/-- Injectivity of `encodeCodeB`. -/
theorem encodeCodeB_injective {z₁ k₁ z₂ k₂ : Word} {b₁ b₂ : Bool}
    (h : encodeCodeB z₁ k₁ b₁ = encodeCodeB z₂ k₂ b₂) : z₁ = z₂ ∧ k₁ = k₂ ∧ b₁ = b₂ := by
  simp only [encodeCodeB, List.cons.injEq, true_and] at h
  rcases h with ⟨hb, hp⟩
  rcases pairWord_injective hp with ⟨hz, hk⟩
  exact ⟨hz, hk, hb⟩

/-- Length of `encodeCodeB z k b`. -/
@[simp] theorem encodeCodeB_length (z k : Word) (b : Bool) :
    (encodeCodeB z k b).length = 2 * z.length + k.length + 3 := by
  simp [encodeCodeB, pairWord_length]

/-- Oracle-query wire format for Second Big Crunch diagonalization entries `(0, 1^n, y)`. -/
def encodeDiagB (n : Nat) (y : Word) : Word :=
  false :: pairWord (List.replicate n true) y

/-- Injectivity of `encodeDiagB`. -/
theorem encodeDiagB_injective {n₁ n₂ : Nat} {y₁ y₂ : Word}
    (h : encodeDiagB n₁ y₁ = encodeDiagB n₂ y₂) : n₁ = n₂ ∧ y₁ = y₂ := by
  simp only [encodeDiagB, List.cons.injEq, true_and] at h
  rcases pairWord_injective h with ⟨hn, hy⟩
  have hlen := congrArg List.length hn
  simp at hlen
  exact ⟨hlen, hy⟩

/-- Disjointness of Second Big Crunch coding entries and diagonalization entries. -/
theorem encodeCodeB_ne_encodeDiagB (z k y : Word) (b : Bool) (n : Nat) :
    encodeCodeB z k b ≠ encodeDiagB n y := by
  simp [encodeCodeB, encodeDiagB]

/-! ## Section 3: Concrete Countable Charged Oracle Machine (`OracleProg`) -/

/-- Polynomial time and witness-length bounds `(c_t, k_t, c_w, k_w)` for an `NP` verifier. -/
structure NPBound where
  -- Multiplicative constant for verifier time bound.
  c_t : Nat
  -- Polynomial exponent for verifier time bound.
  k_t : Nat
  -- Multiplicative constant for witness length bound.
  c_w : Nat
  -- Polynomial exponent for witness length bound.
  k_w : Nat
  deriving DecidableEq, Repr

/-- Encode an `NPBound` into `Nat`. -/
def encodeNPBound (b : NPBound) : Nat :=
  Nat.pair b.c_t (Nat.pair b.k_t (Nat.pair b.c_w b.k_w))

/-- Decode a `Nat` into an `NPBound`. -/
def decodeNPBound (n : Nat) : NPBound :=
  let p1 := Nat.unpair n
  let p2 := Nat.unpair p1.2
  let p3 := Nat.unpair p2.2
  ⟨p1.1, p2.1, p3.1, p3.2⟩

/-- Round-trip law for `NPBound` coding. -/
@[simp] theorem decodeNPBound_encodeNPBound (b : NPBound) :
    decodeNPBound (encodeNPBound b) = b := by
  cases b; simp [decodeNPBound, encodeNPBound, Nat.unpair_pair]

/-- Padded `NEXP` universal instance carrying `(code, c_t, k_t, c_w, k_w, x)` with padding
`max (polyBound c_t k_t |x|) (polyBound c_w k_w |x|)`. -/
def padNEXPInstance (code c_t k_t c_w k_w : Nat) (x : Word) : Word :=
  padInstance (Nat.pair code (encodeNPBound ⟨c_t, k_t, c_w, k_w⟩)) x
    (max (polyBound c_t k_t x.length) (polyBound c_w k_w x.length))

/-- Padded `EXP` universal instance carrying `(code, c_t, k_t, x)` with padding
`polyBound c_t k_t |x|`. -/
def padEXPInstance (code c_t k_t : Nat) (x : Word) : Word :=
  padInstance (Nat.pair code (Nat.pair c_t k_t)) x (polyBound c_t k_t x.length)

/-- Concrete finite-syntax clocked oracle program AST supporting deterministic,
nondeterministic, adaptive `P^{NP}`, universal diagonalization, Žák delayed diagonalization,
and oracle-free DFA execution. -/
inductive OracleProg where
  -- Output a constant Boolean value without querying the oracle.
  | constB (b : Bool)
  -- Negate the Boolean output of subprogram `p`.
  | notP (p : OracleProg)
  -- Run `p` with the witness tape cleared to `[]`.
  | maskWitness (p : OracleProg)
  -- Query the oracle directly on input `x`.
  | querySingle
  -- `NP^A` prefix-extension verifier checking `|p| + |w| = codeALen |z|` and `O (encodeCodeA z (p ++ w))`.
  | checkPrefixCode
  -- `P^{NP^A}` adaptive `max_lex` binary-search decoder on padded `NEXP` instance `(code, c_t, k_t, c_w, k_w)`.
  | padAndMaxLex (code c_t k_t c_w k_w : Nat)
  -- `UP^B` / `co-UP^B` hidden-key verifier on padded `EXP` instance `(code, c_t, k_t)` for truth bit `targetBit`.
  | padAndKeyCheck (code c_t k_t : Nat) (targetBit : Bool)
  -- `UP^B` unary diagonalization verifier checking `x = 1^n`, `|w| = n`, and `O (encodeDiagB n w)`.
  | diagUnaryCheck
  -- Deterministic `EXP^O` simulation of `P^{NP^O}` machine `p_M` querying `NP^O` verifier `p_K`.
  | simWithNPOracle (p_M p_K : OracleProg) (c_M k_M c_t k_t c_w k_w : Nat)
  -- `NP^O` transcript verifier simulating `P^{NP^O}` when both `K` and `¬K` lie in `NP^O`.
  | verifyOracleTranscript (p_M p_yes p_no : OracleProg) (c_M k_M : Nat) (bYes bNo : NPBound)
  -- Clocked universal deterministic diagonalizer separating `P^O ⊊ EXP^O`.
  | detTimeDiag
  -- Žák (1983) relativized delayed diagonalizer separating `NP^O ⊊ NEXP^O`.
  | zakNTimeDiag
  -- Oracle-free finite-state DFA interpreter over `{false, true}`.
  | runDFA (numStates init : Nat) (acc : List Bool) (stepF stepT : List Nat)
  deriving DecidableEq, Repr

/-- Encode a 6-tuple of natural numbers into `Nat`. -/
def encodeNat6 (a b c d e f : Nat) : Nat :=
  Nat.pair a (Nat.pair b (Nat.pair c (Nat.pair d (Nat.pair e f))))

/-- Bijective encoding of `OracleProg` into `Nat`. -/
def encodeProg : OracleProg → Nat
  | .constB false => 0
  | .constB true => 1
  | .notP p => 13 * (encodeProg p + 1) + 2
  | .maskWitness p => 13 * (encodeProg p + 1) + 3
  | .querySingle => 4
  | .checkPrefixCode => 5
  | .padAndMaxLex code c_t k_t c_w k_w =>
    13 * (encodeNat6 code c_t k_t c_w k_w 0 + 1) + 6
  | .padAndKeyCheck code c_t k_t tb =>
    13 * (encodeNat6 code c_t k_t (if tb then 1 else 0) 0 0 + 1) + 7
  | .diagUnaryCheck => 8
  | .simWithNPOracle p_M p_K c_M k_M c_t k_t c_w k_w =>
    13 * (Nat.pair (Nat.pair (encodeProg p_M) (encodeProg p_K))
      (encodeNat6 c_M k_M c_t k_t c_w k_w) + 1) + 9
  | .verifyOracleTranscript p_M p_yes p_no c_M k_M bYes bNo =>
    13 * (Nat.pair (Nat.pair (encodeProg p_M) (Nat.pair (encodeProg p_yes) (encodeProg p_no)))
      (encodeNat6 c_M k_M (encodeNPBound bYes) (encodeNPBound bNo) 0 0) + 1) + 10
  | .detTimeDiag => 11
  | .zakNTimeDiag => 12
  | .runDFA ns init acc sF sT =>
    13 * (encodeNat6 ns init (encodeWord acc) (encodeNatList sF) (encodeNatList sT) 0 + 1) + 0

/-- Total decoding from `Nat` back to `OracleProg`. -/
def decodeProg (n : Nat) : OracleProg :=
  if h0 : n = 0 then .constB false
  else if h1 : n = 1 then .constB true
  else if h4 : n = 4 then .querySingle
  else if h5 : n = 5 then .checkPrefixCode
  else if h8 : n = 8 then .diagUnaryCheck
  else if h11 : n = 11 then .detTimeDiag
  else if h12 : n = 12 then .zakNTimeDiag
  else
    let q := n / 13
    let r := n % 13
    if hq : q = 0 then .constB false
    else
      let payload := q - 1
      have hpay : payload < n := by omega
      match r with
      | 0 =>
        let p1 := Nat.unpair payload
        let p2 := Nat.unpair p1.2
        let p3 := Nat.unpair p2.2
        let p4 := Nat.unpair p3.2
        let p5 := Nat.unpair p4.2
        .runDFA p1.1 p2.1 (decodeWord p3.1) (decodeNatList p4.1) (decodeNatList p5.1)
      | 2 =>
        .notP (decodeProg payload)
      | 3 =>
        .maskWitness (decodeProg payload)
      | 6 =>
        let p1 := Nat.unpair payload
        let p2 := Nat.unpair p1.2
        let p3 := Nat.unpair p2.2
        let p4 := Nat.unpair p3.2
        let p5 := Nat.unpair p4.2
        .padAndMaxLex p1.1 p2.1 p3.1 p4.1 p5.1
      | 7 =>
        let p1 := Nat.unpair payload
        let p2 := Nat.unpair p1.2
        let p3 := Nat.unpair p2.2
        let p4 := Nat.unpair p3.2
        .padAndKeyCheck p1.1 p2.1 p3.1 (p4.1 != 0)
      | 9 =>
        let outer := Nat.unpair payload
        let progs := Nat.unpair outer.1
        let p1 := Nat.unpair outer.2
        let p2 := Nat.unpair p1.2
        let p3 := Nat.unpair p2.2
        let p4 := Nat.unpair p3.2
        let p5 := Nat.unpair p4.2
        have hM : progs.1 < n :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.unpair_left_le outer.1) (Nat.unpair_left_le payload)) hpay
        have hK : progs.2 < n :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.unpair_right_le outer.1) (Nat.unpair_left_le payload)) hpay
        .simWithNPOracle (decodeProg progs.1) (decodeProg progs.2) p1.1 p2.1 p3.1 p4.1 p5.1 p5.2
      | 10 =>
        let outer := Nat.unpair payload
        let progs := Nat.unpair outer.1
        let sub := Nat.unpair progs.2
        let p1 := Nat.unpair outer.2
        let p2 := Nat.unpair p1.2
        let p3 := Nat.unpair p2.2
        let p4 := Nat.unpair p3.2
        let p5 := Nat.unpair p4.2
        have hM : progs.1 < n :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.unpair_left_le outer.1) (Nat.unpair_left_le payload)) hpay
        have hy : sub.1 < n :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.unpair_left_le progs.2)
            (Nat.unpair_right_le outer.1)) (Nat.unpair_left_le payload)) hpay
        have hn : sub.2 < n :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_trans (Nat.unpair_right_le progs.2)
            (Nat.unpair_right_le outer.1)) (Nat.unpair_left_le payload)) hpay
        .verifyOracleTranscript (decodeProg progs.1) (decodeProg sub.1) (decodeProg sub.2)
          p1.1 p2.1 (decodeNPBound p3.1) (decodeNPBound p4.1)
      | _ => .constB false
termination_by n

/-- Exact round-trip law `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg (p : OracleProg) :
    decodeProg (encodeProg p) = p := by
  have htag : ∀ pl t : Nat, t ≤ 12 →
      (13 * (pl + 1) + t) / 13 = pl + 1 ∧ (13 * (pl + 1) + t) % 13 = t ∧
      ∀ k ≤ 12, 13 * (pl + 1) + t ≠ k := fun pl t ht => ⟨by omega, by omega, fun k hk => by omega⟩
  induction p with
  | constB b => cases b <;> (rw [encodeProg, decodeProg]; simp)
  | notP p ih =>
    rw [encodeProg, decodeProg]
    obtain ⟨hd, hm, hn⟩ := htag (encodeProg p) 2 (by omega)
    simp [hn 1 (by omega), hn 4 (by omega), hn 5 (by omega),
      hn 8 (by omega), hn 11 (by omega), hn 12 (by omega), hd, hm, ih]
  | maskWitness p ih =>
    rw [encodeProg, decodeProg]
    obtain ⟨hd, hm, hn⟩ := htag (encodeProg p) 3 (by omega)
    simp [hn 1 (by omega), hn 4 (by omega), hn 5 (by omega),
      hn 8 (by omega), hn 11 (by omega), hn 12 (by omega), hd, hm, ih]
  | querySingle => rw [encodeProg, decodeProg]; simp
  | checkPrefixCode => rw [encodeProg, decodeProg]; simp
  | padAndMaxLex code c_t k_t c_w k_w =>
    rw [encodeProg, decodeProg]
    generalize hpl : encodeNat6 code c_t k_t c_w k_w 0 = pl
    obtain ⟨hd, hm, hn⟩ := htag pl 6 (by omega)
    simp only [hn 0 (by omega), hn 1 (by omega), hn 4 (by omega), hn 5 (by omega),
      hn 8 (by omega), hn 11 (by omega), hn 12 (by omega), ↓reduceDIte, hd, hm,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.add_sub_cancel]
    subst hpl; simp [encodeNat6, Nat.unpair_pair]
  | padAndKeyCheck code c_t k_t tb =>
    rw [encodeProg, decodeProg]
    generalize hpl : encodeNat6 code c_t k_t (if tb then 1 else 0) 0 0 = pl
    obtain ⟨hd, hm, hn⟩ := htag pl 7 (by omega)
    simp only [hn 0 (by omega), hn 1 (by omega), hn 4 (by omega), hn 5 (by omega),
      hn 8 (by omega), hn 11 (by omega), hn 12 (by omega), ↓reduceDIte, hd, hm,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.add_sub_cancel]
    subst hpl; cases tb <;> simp [encodeNat6, Nat.unpair_pair]
  | diagUnaryCheck => rw [encodeProg, decodeProg]; simp
  | simWithNPOracle p_M p_K c_M k_M c_t k_t c_w k_w ihM ihK =>
    rw [encodeProg, decodeProg]
    generalize hpl : Nat.pair (Nat.pair (encodeProg p_M) (encodeProg p_K))
      (encodeNat6 c_M k_M c_t k_t c_w k_w) = pl
    obtain ⟨hd, hm, hn⟩ := htag pl 9 (by omega)
    simp only [hn 0 (by omega), hn 1 (by omega), hn 4 (by omega), hn 5 (by omega),
      hn 8 (by omega), hn 11 (by omega), hn 12 (by omega), ↓reduceDIte, hd, hm,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.add_sub_cancel]
    subst hpl; simp [encodeNat6, Nat.unpair_pair, ihM, ihK]
  | verifyOracleTranscript p_M p_yes p_no c_M k_M bYes bNo ihM ihy ihn =>
    rw [encodeProg, decodeProg]
    generalize hpl : Nat.pair (Nat.pair (encodeProg p_M) (Nat.pair (encodeProg p_yes) (encodeProg p_no)))
      (encodeNat6 c_M k_M (encodeNPBound bYes) (encodeNPBound bNo) 0 0) = pl
    obtain ⟨hd, hm, hn⟩ := htag pl 10 (by omega)
    simp only [hn 0 (by omega), hn 1 (by omega), hn 4 (by omega), hn 5 (by omega),
      hn 8 (by omega), hn 11 (by omega), hn 12 (by omega), ↓reduceDIte, hd, hm,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.add_sub_cancel]
    subst hpl; simp [encodeNat6, Nat.unpair_pair, ihM, ihy, ihn]
  | detTimeDiag => rw [encodeProg, decodeProg]; simp
  | zakNTimeDiag => rw [encodeProg, decodeProg]; simp
  | runDFA ns init acc sF sT =>
    rw [encodeProg, decodeProg]
    generalize hpl : encodeNat6 ns init (encodeWord acc) (encodeNatList sF) (encodeNatList sT) 0 = pl
    obtain ⟨hd, hm, hn⟩ := htag pl 0 (by omega)
    simp only [hn 0 (by omega), hn 1 (by omega), hn 4 (by omega), hn 5 (by omega),
      hn 8 (by omega), hn 11 (by omega), hn 12 (by omega), ↓reduceDIte, hd, hm,
      Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, Nat.add_sub_cancel]
    subst hpl; simp [encodeNat6, Nat.unpair_pair]

/-! ### Žák Interval Partition for Relativized `NP^O ⊊ NEXP^O` -/

/-- Unpack an `NP` verifier index `idx` into `(e, c_t, k_t, c_w, k_w)`. -/
def unpackNPIdx (idx : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let p1 := Nat.unpair idx
  let p2 := Nat.unpair p1.2
  let p3 := Nat.unpair p2.2
  let p4 := Nat.unpair p3.2
  (p1.1, p2.1, p3.1, p4.1, p4.2)

/-- Pack an `NP` verifier tuple `(e, c_t, k_t, c_w, k_w)` into a single natural index. -/
def packNPIdx (e c_t k_t c_w k_w : Nat) : Nat :=
  Nat.pair e (Nat.pair c_t (Nat.pair k_t (Nat.pair c_w k_w)))

/-- Round-trip law for `packNPIdx` and `unpackNPIdx`. -/
@[simp] theorem unpackNPIdx_packNPIdx (e c_t k_t c_w k_w : Nat) :
    unpackNPIdx (packNPIdx e c_t k_t c_w k_w) = (e, c_t, k_t, c_w, k_w) := by
  simp [unpackNPIdx, packNPIdx, Nat.unpair_pair]

/-- Elementary quadratic domination: `(q + 1) ^ 2 ≤ 2 ^ q` for all `q ≥ 6`. -/
theorem sq_succ_le_two_pow (q : Nat) (hq : 6 ≤ q) : (q + 1) ^ 2 ≤ 2 ^ q := by
  induction q with
  | zero => omega
  | succ m ih =>
    by_cases hm : 6 ≤ m
    · have ihm := ih hm
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
      rw [hpow]
      have hsq : (m + 1 + 1) ^ 2 ≤ 2 * (m + 1) ^ 2 := by
        nlinarith
      omega
    · have hm5 : m = 5 := by omega
      subst hm5
      decide

/-- Elementary exponential domination: `a ≤ 2 ^ a` for all `a : Nat`. -/
theorem id_le_two_pow (a : Nat) : a ≤ 2 ^ a := by
  induction a with
  | zero => decide
  | succ m ih =>
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega

/-- Explicit computable domination threshold above which `polyBound c k n ≤ 2 ^ n`. -/
def polyDomThresh (c k : Nat) : Nat :=
  (k + 1) * (c + k + 7)

/-- For all `n ≥ polyDomThresh c k`, `polyBound c k n ≤ 2 ^ n`. -/
theorem polyBound_le_two_pow (c k n : Nat) (hn : polyDomThresh c k ≤ n) :
    polyBound c k n ≤ 2 ^ n := by
  unfold polyDomThresh at hn
  set q := n / (k + 1)
  have hkpos : 0 < k + 1 := Nat.succ_pos k
  have hq_ge : c + k + 7 ≤ q := by
    have hmul : (c + k + 7) * (k + 1) ≤ n := by rw [Nat.mul_comm]; exact hn
    exact (Nat.le_div_iff_mul_le hkpos).mpr hmul
  have hq6 : 6 ≤ q := by omega
  have hdiv_lt : n < (q + 1) * (k + 1) := by
    have hmod := Nat.mod_lt n hkpos
    have hdm : (k + 1) * q + n % (k + 1) = n := Nat.div_add_mod n (k + 1)
    have hmul : (q + 1) * (k + 1) = (k + 1) * q + (k + 1) := by ring
    omega
  have hn1_le : n + 1 ≤ 2 ^ q := by
    have h1 : n + 1 ≤ (q + 1) * (k + 1) := by omega
    have h2 : (q + 1) * (k + 1) ≤ (q + 1) * (q + 1) :=
      Nat.mul_le_mul_left (q + 1) (by omega)
    have h3 : (q + 1) * (q + 1) = (q + 1) ^ 2 := by ring
    have h4 : (q + 1) ^ 2 ≤ 2 ^ q := sq_succ_le_two_pow q hq6
    omega
  have hpowk : (n + 1) ^ k ≤ 2 ^ (q * k) := by
    calc (n + 1) ^ k ≤ (2 ^ q) ^ k := Nat.pow_le_pow_left hn1_le k
      _ = 2 ^ (q * k) := (Nat.pow_mul 2 q k).symm
  have hc1 : c + 1 ≤ 2 ^ q := by
    have h1 : c + 1 ≤ q := by omega
    exact le_trans h1 (id_le_two_pow q)
  have hprod : polyBound c k n ≤ 2 ^ q * 2 ^ (q * k) := by
    unfold polyBound
    have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
    have hstep1 : c * (n + 1) ^ k + 1 ≤ (c + 1) * (n + 1) ^ k := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hstep2 : (c + 1) * (n + 1) ^ k ≤ 2 ^ q * 2 ^ (q * k) :=
      Nat.mul_le_mul hc1 hpowk
    omega
  have hqmul : q + q * k ≤ n := by
    have hdm : (k + 1) * q + n % (k + 1) = n := Nat.div_add_mod n (k + 1)
    have hmul : (k + 1) * q = q + q * k := by ring
    omega
  calc polyBound c k n ≤ 2 ^ q * 2 ^ (q * k) := hprod
    _ = 2 ^ (q + q * k) := (Nat.pow_add 2 q (q * k)).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hqmul

/-- Boundary length `zakEndOf idx a` for Žák interval `idx` starting at `a`. -/
def zakEndOf (idx a : Nat) : Nat :=
  let (_, c_t, k_t, c_w, k_w) := unpackNPIdx idx
  a + polyBound c_w k_w a + polyBound c_t k_t a + 8

/-- Start length `zakStart idx` of the `idx`-th disjoint Žák diagonalization interval. -/
def zakStart : Nat → Nat
  | 0 =>
    let (_, c_t, k_t, c_w, k_w) := unpackNPIdx 0
    max (polyDomThresh c_t k_t) (polyDomThresh c_w k_w) + 2
  | idx + 1 =>
    let (_, c_t, k_t, c_w, k_w) := unpackNPIdx (idx + 1)
    let prevEnd := zakEndOf idx (zakStart idx)
    max (prevEnd + 2) (max (polyDomThresh c_t k_t) (polyDomThresh c_w k_w) + 2)

/-- End length `zakEnd idx` of the `idx`-th Žák diagonalization interval. -/
def zakEnd (idx : Nat) : Nat :=
  zakEndOf idx (zakStart idx)

/-- Every Žák interval is strictly non-empty: `zakStart idx < zakEnd idx`. -/
theorem zakStart_lt_zakEnd (idx : Nat) : zakStart idx < zakEnd idx := by
  unfold zakEnd zakEndOf
  simp only
  omega

/-- Consecutive Žák intervals are strictly separated: `zakEnd idx + 2 ≤ zakStart (idx + 1)`. -/
theorem zakEnd_lt_zakStart_succ (idx : Nat) : zakEnd idx + 2 ≤ zakStart (idx + 1) := by
  simp only [zakEnd, zakStart]
  exact le_max_left _ _

/-- `zakStart` is strictly increasing. -/
theorem zakStart_strictMono : StrictMono zakStart := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have h1 := zakStart_lt_zakEnd i
  have h2 := zakEnd_lt_zakStart_succ i
  omega

/-- `zakStart idx ≥ idx`. -/
theorem id_le_zakStart (idx : Nat) : idx ≤ zakStart idx :=
  zakStart_strictMono.id_le idx

/-- Every `idx` satisfies the polynomial domination thresholds starting at `zakStart idx`. -/
theorem zakStart_ge_thresh (idx : Nat) :
    let (_, c_t, k_t, c_w, k_w) := unpackNPIdx idx
    polyDomThresh c_t k_t ≤ zakStart idx ∧ polyDomThresh c_w k_w ≤ zakStart idx := by
  cases idx with
  | zero =>
    simp only [zakStart]
    constructor <;> omega
  | succ i =>
    simp only [zakStart]
    constructor <;> omega

/-- Find the unique Žák interval `idx ≤ n` containing `n`, if any. -/
def findZakBlock (n : Nat) : Option Nat :=
  (List.range (n + 1)).find? fun idx => decide (zakStart idx ≤ n ∧ n ≤ zakEnd idx)

/-- `findZakBlock n` returns `some idx` whenever `zakStart idx ≤ n ≤ zakEnd idx`. -/
theorem findZakBlock_eq_some {idx n : Nat} (h1 : zakStart idx ≤ n) (h2 : n ≤ zakEnd idx) :
    findZakBlock n = some idx := by
  unfold findZakBlock
  have hmem : idx ∈ List.range (n + 1) := by
    rw [List.mem_range]
    have hle := id_le_zakStart idx
    omega
  have hpred : (decide (zakStart idx ≤ n ∧ n ≤ zakEnd idx)) = true := by
    simp [h1, h2]
  cases hf : (List.range (n + 1)).find?
      (fun j => decide (zakStart j ≤ n ∧ n ≤ zakEnd j)) with
  | none =>
    have hnone := List.find?_eq_none.mp hf idx hmem
    simp [hpred] at hnone
  | some j =>
    have hj := List.find?_some hf
    simp only [decide_eq_true_eq] at hj
    have heq : j = idx := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hle : zakEnd j + 2 ≤ zakStart idx := by
          have hstep := zakEnd_lt_zakStart_succ j
          have hmono : zakStart (j + 1) ≤ zakStart idx :=
            zakStart_strictMono.monotone (Nat.succ_le_of_lt hlt)
          omega
        omega
      · have hle : zakEnd idx + 2 ≤ zakStart j := by
          have hstep := zakEnd_lt_zakStart_succ idx
          have hmono : zakStart (idx + 1) ≤ zakStart j :=
            zakStart_strictMono.monotone (Nat.succ_le_of_lt hgt)
          omega
        omega
    rw [heq]

/-! ## Section 4: Charged Evaluation Semantics and Query-Footprint Locality -/

/-- Execute a single charged oracle query `q`: succeeds iff `q.length + 1 ≤ fuel`, logging `q`. -/
def chargedQuery (O : Word → Bool) (q : Word) (fuel : Nat) : Option Bool × List Word :=
  if q.length + 1 ≤ fuel then (some (O q), [q]) else (none, [])

/-- Exact query-count bound for `chargedQuery`. -/
theorem chargedQuery_len (O : Word → Bool) (q : Word) (fuel : Nat) :
    (chargedQuery O q fuel).2.length ≤ fuel := by
  unfold chargedQuery
  split_ifs with h
  · simp; omega
  · simp

/-- Exact query-length bound for `chargedQuery`. -/
theorem chargedQuery_word_lt (O : Word → Bool) (q : Word) (fuel : Nat) :
    ∀ u ∈ (chargedQuery O q fuel).2, u.length < fuel := by
  unfold chargedQuery
  split_ifs with h
  · intro u hu; simp at hu; subst hu; omega
  · intro u hu; simp at hu

/-- Query-footprint locality for `chargedQuery`. -/
theorem chargedQuery_congr {O₁ O₂ : Word → Bool} {q : Word} {fuel : Nat}
    (h : ∀ u ∈ (chargedQuery O₁ q fuel).2, O₁ u = O₂ u) :
    chargedQuery O₁ q fuel = chargedQuery O₂ q fuel := by
  unfold chargedQuery at h ⊢
  split_ifs at h ⊢ with hle
  · have hq := h q (by simp)
    simp [hq]
  · rfl

/-- Greedy adaptive `max_lex` binary-search loop over `steps` remaining bits, accumulating
queries with charged fuel deduction. -/
def maxLexLoop (O : Word → Bool) (z pfx : Word) : Nat → Nat → Option Word × List Word
  | 0, _ => (some pfx, [])
  | steps + 1, fuel =>
    let q := pairWord z (pfx ++ [true])
    if q.length + 1 ≤ fuel then
      let ans := O q
      let rest := maxLexLoop O z (pfx ++ [ans]) steps (fuel - (q.length + 1))
      (rest.1, q :: rest.2)
    else
      (none, [])

/-- Query-count bound for `maxLexLoop`. -/
theorem maxLexLoop_len (O : Word → Bool) (z pfx : Word) (steps fuel : Nat) :
    (maxLexLoop O z pfx steps fuel).2.length ≤ fuel := by
  induction steps generalizing pfx fuel with
  | zero => simp [maxLexLoop]
  | succ s ih =>
    simp only [maxLexLoop]
    split_ifs with h
    · have ihs := ih (pfx ++ [O (pairWord z (pfx ++ [true]))]) (fuel - ((pairWord z (pfx ++ [true])).length + 1))
      simp only [List.length_cons]
      omega
    · simp

/-- Query-word-length bound for `maxLexLoop`. -/
theorem maxLexLoop_word_lt (O : Word → Bool) (z pfx : Word) (steps fuel : Nat) :
    ∀ q ∈ (maxLexLoop O z pfx steps fuel).2, q.length < fuel := by
  induction steps generalizing pfx fuel with
  | zero => intro q hq; simp [maxLexLoop] at hq
  | succ s ih =>
    simp only [maxLexLoop]
    split_ifs with h
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hmem
      · omega
      · have ihs := ih (pfx ++ [O (pairWord z (pfx ++ [true]))])
          (fuel - ((pairWord z (pfx ++ [true])).length + 1)) q hmem
        omega
    · intro q hq; simp at hq

/-- Query-footprint locality for `maxLexLoop`. -/
theorem maxLexLoop_congr {O₁ O₂ : Word → Bool} {z pfx : Word} {steps fuel : Nat}
    (h : ∀ q ∈ (maxLexLoop O₁ z pfx steps fuel).2, O₁ q = O₂ q) :
    maxLexLoop O₁ z pfx steps fuel = maxLexLoop O₂ z pfx steps fuel := by
  induction steps generalizing pfx fuel with
  | zero => rfl
  | succ s ih =>
    simp only [maxLexLoop] at h ⊢
    by_cases hle : (pairWord z (pfx ++ [true])).length + 1 ≤ fuel
    · simp only [hle, ↓reduceIte] at h ⊢
      have hq0 : O₁ (pairWord z (pfx ++ [true])) = O₂ (pairWord z (pfx ++ [true])) :=
        h _ (by simp)
      have hrest := ih (pfx := pfx ++ [O₁ (pairWord z (pfx ++ [true]))])
        (fuel := fuel - ((pairWord z (pfx ++ [true])).length + 1))
        (fun q hq => h q (List.mem_cons_of_mem _ hq))
      rw [hrest, hq0]
    · simp only [hle, ↓reduceIte]

/-- Step a finite-state DFA represented by `(acc, stepF, stepT)` across `x`. -/
def runDFALoop (stepF stepT : List Nat) : Nat → Word → Nat
  | st, [] => st
  | st, false :: xs => runDFALoop stepF stepT (stepF.getD st 0) xs
  | st, true :: xs => runDFALoop stepF stepT (stepT.getD st 0) xs

/-- Helper: exhaustive witness check over a finite list `ws`, collecting all queries with
fuel cap `subFuel` per witness and remaining query budget `rem`. -/
def evalAnyWitness (evalStep : Word → Nat → Option Bool × List Word)
    (subFuel : Nat) : List Word → Nat → Option Bool × List Word
  | [], _ => (some false, [])
  | w :: ws, rem =>
    if subFuel ≤ rem then
      let r := evalStep w subFuel
      let tl := evalAnyWitness evalStep subFuel ws (rem - subFuel)
      let res := tl.1.map fun b2 => (r.1 == some true) || b2
      (res, r.2 ++ tl.2)
    else
      (none, [])

/-- Query-count bound for `evalAnyWitness`. -/
theorem evalAnyWitness_len {evalStep : Word → Nat → Option Bool × List Word}
    (hlen : ∀ w f, (evalStep w f).2.length ≤ f) (subFuel : Nat) (ws : List Word) (rem : Nat) :
    (evalAnyWitness evalStep subFuel ws rem).2.length ≤ rem := by
  induction ws generalizing rem with
  | nil => simp [evalAnyWitness]
  | cons w ws ih =>
    simp only [evalAnyWitness]
    split_ifs with h
    · have h1 := hlen w subFuel
      have h2 := ih (rem - subFuel)
      simp only [List.length_append]
      omega
    · simp

/-- Query-word-length bound for `evalAnyWitness`. -/
theorem evalAnyWitness_word_lt {evalStep : Word → Nat → Option Bool × List Word}
    (hword : ∀ w f, ∀ q ∈ (evalStep w f).2, q.length < f) (subFuel : Nat) (ws : List Word) (rem : Nat) :
    ∀ q ∈ (evalAnyWitness evalStep subFuel ws rem).2, q.length < rem := by
  induction ws generalizing rem with
  | nil => intro q hq; simp [evalAnyWitness] at hq
  | cons w ws ih =>
    simp only [evalAnyWitness]
    split_ifs with h
    · intro q hq
      simp only [List.mem_append] at hq
      rcases hq with h1 | h2
      · have := hword w subFuel q h1; omega
      · have := ih (rem - subFuel) q h2; omega
    · intro q hq; simp at hq

/-- Exact query-footprint congruence for `evalAnyWitness`. -/
theorem evalAnyWitness_congr_queries {O₁ O₂ : Word → Bool}
    {e₁ e₂ : Word → Nat → Option Bool × List Word}
    (hstep : ∀ w f, (∀ q ∈ (e₁ w f).2, O₁ q = O₂ q) → e₁ w f = e₂ w f)
    (subFuel : Nat) (ws : List Word) (rem : Nat)
    (hall : ∀ q ∈ (evalAnyWitness e₁ subFuel ws rem).2, O₁ q = O₂ q) :
    evalAnyWitness e₁ subFuel ws rem = evalAnyWitness e₂ subFuel ws rem := by
  induction ws generalizing rem with
  | nil => rfl
  | cons w ws ih =>
    simp only [evalAnyWitness] at hall ⊢
    by_cases h : subFuel ≤ rem
    · simp only [h, ↓reduceIte] at hall ⊢
      have h1 : e₁ w subFuel = e₂ w subFuel :=
        hstep w subFuel (fun q hq => hall q (List.mem_append_left _ hq))
      have h2 := ih (rem - subFuel) (fun q hq => hall q (List.mem_append_right _ hq))
      rw [h1, h2]
    · simp only [h, ↓reduceIte]

/-- Exact disjunction evaluation of `evalAnyWitness` when budget suffices (`ws.length * subFuel ≤ rem`). -/
theorem evalAnyWitness_eq_some {evalStep : Word → Nat → Option Bool × List Word}
    (subFuel : Nat) (ws : List Word) (rem : Nat)
    (hbud : ws.length * subFuel ≤ rem) :
    (evalAnyWitness evalStep subFuel ws rem).1 =
      some (ws.any fun w => (evalStep w subFuel).1 == some true) := by
  induction ws generalizing rem with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.length_cons] at hbud
    have hmul : (ws.length + 1) * subFuel = ws.length * subFuel + subFuel := by
      rw [Nat.add_mul, Nat.one_mul]
    have hle : subFuel ≤ rem := by omega
    have hrem : ws.length * subFuel ≤ rem - subFuel := by omega
    simp only [evalAnyWitness, hle, ↓reduceIte]
    have iht := ih (rem - subFuel) hrem
    rw [iht]
    simp

/-- Helper: time bound selected from `(bYes, bNo)` for answer polarity `ans`. -/
def entryTimeBound (bYes bNo : NPBound) (ans : Bool) (len : Nat) : Nat :=
  if ans then polyBound bYes.c_t bYes.k_t len else polyBound bNo.c_t bNo.k_t len

/-- Helper: witness bound selected from `(bYes, bNo)` for answer polarity `ans`. -/
def entryWitBound (bYes bNo : NPBound) (ans : Bool) (len : Nat) : Nat :=
  if ans then polyBound bYes.c_w bYes.k_w len else polyBound bNo.c_w bNo.k_w len

/-- Helper: verify every `(q, ans, wit)` entry in a transcript against `(p_yes, p_no)`. -/
def verifyTranscriptEntries (evalYes evalNo : Word → Word → Nat → Option Bool × List Word)
    (bYes bNo : NPBound) :
    List (Word × Bool × Word) → Nat → Option Bool × List Word
  | [], _ => (some true, [])
  | (q, ans, wit) :: rest, rem =>
    let t := entryTimeBound bYes bNo ans q.length
    let wlim := entryWitBound bYes bNo ans q.length
    if t ≤ rem then
      let r := if ans then evalYes q wit t else evalNo q wit t
      let tl := verifyTranscriptEntries evalYes evalNo bYes bNo rest (rem - t)
      let ok := decide (wit.length ≤ wlim) && (r.1 == some true)
      let res := tl.1.map fun b2 => ok && b2
      (res, r.2 ++ tl.2)
    else
      (none, [])

/-- Query-count bound for `verifyTranscriptEntries`. -/
theorem verifyTranscriptEntries_len
    {evalYes evalNo : Word → Word → Nat → Option Bool × List Word}
    (hy : ∀ q w f, (evalYes q w f).2.length ≤ f)
    (hn : ∀ q w f, (evalNo q w f).2.length ≤ f)
    (bYes bNo : NPBound) (tbl : List (Word × Bool × Word)) (rem : Nat) :
    (verifyTranscriptEntries evalYes evalNo bYes bNo tbl rem).2.length ≤ rem := by
  induction tbl generalizing rem with
  | nil => simp [verifyTranscriptEntries]
  | cons hd tl ih =>
    rcases hd with ⟨q, ans, wit⟩
    simp only [verifyTranscriptEntries]
    by_cases h : entryTimeBound bYes bNo ans q.length ≤ rem
    · simp only [h, ↓reduceIte]
      have h1 : (if ans then evalYes q wit (entryTimeBound bYes bNo ans q.length)
          else evalNo q wit (entryTimeBound bYes bNo ans q.length)).2.length ≤
            entryTimeBound bYes bNo ans q.length := by
        cases ans <;> simp [hy, hn]
      have h2 := ih (rem - entryTimeBound bYes bNo ans q.length)
      simp only [List.length_append]
      omega
    · simp [h]

/-- Query-word-length bound for `verifyTranscriptEntries`. -/
theorem verifyTranscriptEntries_word_lt
    {evalYes evalNo : Word → Word → Nat → Option Bool × List Word}
    (hy : ∀ q w f, ∀ u ∈ (evalYes q w f).2, u.length < f)
    (hn : ∀ q w f, ∀ u ∈ (evalNo q w f).2, u.length < f)
    (bYes bNo : NPBound) (tbl : List (Word × Bool × Word)) (rem : Nat) :
    ∀ u ∈ (verifyTranscriptEntries evalYes evalNo bYes bNo tbl rem).2, u.length < rem := by
  induction tbl generalizing rem with
  | nil => intro u hu; simp [verifyTranscriptEntries] at hu
  | cons hd tl ih =>
    rcases hd with ⟨q, ans, wit⟩
    simp only [verifyTranscriptEntries]
    by_cases h : entryTimeBound bYes bNo ans q.length ≤ rem
    · simp only [h, ↓reduceIte]
      intro u hu
      simp only [List.mem_append] at hu
      rcases hu with h1 | h2
      · have hlt : u.length < entryTimeBound bYes bNo ans q.length := by
          cases ans
          · exact hn q wit _ u h1
          · exact hy q wit _ u h1
        omega
      · have := ih (rem - entryTimeBound bYes bNo ans q.length) u h2
        omega
    · intro u hu; simp [h] at hu

/-- Exact query-footprint congruence for `verifyTranscriptEntries`. -/
theorem verifyTranscriptEntries_congr_queries {O₁ O₂ : Word → Bool}
    {ey₁ ey₂ en₁ en₂ : Word → Word → Nat → Option Bool × List Word}
    (hy : ∀ q w f, (∀ u ∈ (ey₁ q w f).2, O₁ u = O₂ u) → ey₁ q w f = ey₂ q w f)
    (hn : ∀ q w f, (∀ u ∈ (en₁ q w f).2, O₁ u = O₂ u) → en₁ q w f = en₂ q w f)
    (bYes bNo : NPBound) (tbl : List (Word × Bool × Word)) (rem : Nat)
    (hall : ∀ u ∈ (verifyTranscriptEntries ey₁ en₁ bYes bNo tbl rem).2, O₁ u = O₂ u) :
    verifyTranscriptEntries ey₁ en₁ bYes bNo tbl rem =
      verifyTranscriptEntries ey₂ en₂ bYes bNo tbl rem := by
  induction tbl generalizing rem with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q, ans, wit⟩
    simp only [verifyTranscriptEntries] at hall ⊢
    by_cases h : entryTimeBound bYes bNo ans q.length ≤ rem
    · simp only [h, ↓reduceIte] at hall ⊢
      have h1 : (if ans then ey₁ q wit (entryTimeBound bYes bNo ans q.length)
          else en₁ q wit (entryTimeBound bYes bNo ans q.length)) =
        (if ans then ey₂ q wit (entryTimeBound bYes bNo ans q.length)
          else en₂ q wit (entryTimeBound bYes bNo ans q.length)) := by
        cases ans
        · exact hn q wit _ (fun u hu => hall u (List.mem_append_left _ hu))
        · exact hy q wit _ (fun u hu => hall u (List.mem_append_left _ hu))
      have h2 := ih (rem - entryTimeBound bYes bNo ans q.length)
        (fun u hu => hall u (List.mem_append_right _ hu))
      rw [h1, h2]
    · simp only [h, ↓reduceIte]

/-- Helper: simulate a finite list of `NP^O` queries `qs` exhaustively, collecting all `O`-queries
within budget `rem`. -/
def evalNPQueryList (evalK : Word → Word → Nat → Option Bool × List Word)
    (c_t k_t c_w k_w : Nat) : List Word → Nat → Option (List (Word × Bool)) × List Word
  | [], _ => (some [], [])
  | q :: qs, rem =>
    let t := polyBound c_t k_t q.length
    let wlim := polyBound c_w k_w q.length
    let ws := allWordsUpTo wlim
    let need := ws.length * t
    if need ≤ rem then
      let r := evalAnyWitness (fun w f => evalK q w f) t ws need
      let tl := evalNPQueryList evalK c_t k_t c_w k_w qs (rem - need)
      let res :=
        match r.1, tl.1 with
        | some b, some rest => some ((q, b) :: rest)
        | _, _ => none
      (res, r.2 ++ tl.2)
    else
      (none, [])

/-- Query-count bound for `evalNPQueryList`. -/
theorem evalNPQueryList_len {evalK : Word → Word → Nat → Option Bool × List Word}
    (hlen : ∀ q w f, (evalK q w f).2.length ≤ f)
    (c_t k_t c_w k_w : Nat) (qs : List Word) (rem : Nat) :
    (evalNPQueryList evalK c_t k_t c_w k_w qs rem).2.length ≤ rem := by
  induction qs generalizing rem with
  | nil => simp [evalNPQueryList]
  | cons q qs ih =>
    simp only [evalNPQueryList]
    split_ifs with h
    · have h1 := evalAnyWitness_len (evalStep := fun w f => evalK q w f)
        (fun w f => hlen q w f) (polyBound c_t k_t q.length)
        (allWordsUpTo (polyBound c_w k_w q.length))
        ((allWordsUpTo (polyBound c_w k_w q.length)).length * polyBound c_t k_t q.length)
      have h2 := ih (rem - (allWordsUpTo (polyBound c_w k_w q.length)).length * polyBound c_t k_t q.length)
      simp only [List.length_append]
      omega
    · simp

/-- Query-word-length bound for `evalNPQueryList`. -/
theorem evalNPQueryList_word_lt {evalK : Word → Word → Nat → Option Bool × List Word}
    (hword : ∀ q w f, ∀ u ∈ (evalK q w f).2, u.length < f)
    (c_t k_t c_w k_w : Nat) (qs : List Word) (rem : Nat) :
    ∀ u ∈ (evalNPQueryList evalK c_t k_t c_w k_w qs rem).2, u.length < rem := by
  induction qs generalizing rem with
  | nil => intro u hu; simp [evalNPQueryList] at hu
  | cons q qs ih =>
    simp only [evalNPQueryList]
    split_ifs with h
    · intro u hu
      simp only [List.mem_append] at hu
      rcases hu with h1 | h2
      · have := evalAnyWitness_word_lt (evalStep := fun w f => evalK q w f)
          (fun w f => hword q w f) (polyBound c_t k_t q.length)
          (allWordsUpTo (polyBound c_w k_w q.length))
          ((allWordsUpTo (polyBound c_w k_w q.length)).length * polyBound c_t k_t q.length) u h1
        omega
      · have := ih _ u h2
        omega
    · intro u hu; simp at hu

/-- Lookup a query in a witness transcript `List (Word × Bool × Word)`. -/
def lookupTranscript (tbl : List (Word × Bool × Word)) (q : Word) : Bool :=
  match tbl.find? (fun p => p.1 == q) with
  | some p => p.2.1
  | none => false

/-- Charged operational semantics `evalProg O p x w fuel = (result, queries)` by pure structural
recursion on `fuel`. Every issued oracle query `q` consumes at least `q.length + 1` units of fuel. -/
def evalProg (O : Word → Bool) (p : OracleProg) (x w : Word) : Nat → Option Bool × List Word
  | 0 => (none, [])
  | fuel' + 1 =>
    match p with
    | .constB b => (some b, [])
    | .notP q =>
      let r := evalProg O q x w fuel'
      (r.1.map (! ·), r.2)
    | .maskWitness q =>
      if w = [] then evalProg O q x [] fuel' else (some false, [])
    | .querySingle =>
      chargedQuery O x fuel'
    | .checkPrefixCode =>
      match unpairWord x with
      | none => (some false, [])
      | some (z, pfx) =>
        if pfx.length + w.length = codeALen z.length then
          chargedQuery O (encodeCodeA z (pfx ++ w)) fuel'
        else
          (some false, [])
    | .padAndMaxLex code c_t k_t c_w k_w =>
      let z := padNEXPInstance code c_t k_t c_w k_w x
      let q0 := pairWord z []
      if q0.length + 1 ≤ fuel' then
        if O q0 then
          let L := codeALen z.length
          let loop := maxLexLoop O z [] L (fuel' - (q0.length + 1))
          (loop.1.map (fun res => res.getLast? == some true), q0 :: loop.2)
        else
          (some false, [q0])
      else
        (none, [])
    | .padAndKeyCheck code c_t k_t targetBit =>
      let z := padEXPInstance code c_t k_t x
      if w.length = keyBLen z.length then
        chargedQuery O (encodeCodeB z w targetBit) fuel'
      else
        (some false, [])
    | .diagUnaryCheck =>
      if x = List.replicate x.length true ∧ w.length = x.length then
        chargedQuery O (encodeDiagB x.length w) fuel'
      else
        (some false, [])
    | .simWithNPOracle p_M p_K c_M k_M c_t k_t c_w k_w =>
      let tM := polyBound c_M k_M x.length
      if tM ≤ fuel' then
        -- Compute the NP oracle answer deterministically on queries of length `< tM`
        -- by checking all witnesses up to `polyBound c_w k_w q.length`.
        let maxKFuel := polyBound c_t k_t tM
        let maxKWit := polyBound c_w k_w tM
        let perQueryNeed := (allWordsUpTo maxKWit).length * maxKFuel
        if tM * perQueryNeed ≤ fuel' ∧ maxKFuel ≤ fuel' then
          let kOracle : Word → Bool := fun q =>
            if q.length < tM then
              let tq := polyBound c_t k_t q.length
              let wq := polyBound c_w k_w q.length
              (allWordsUpTo wq).any fun wit =>
                (evalProg O p_K q wit (min tq fuel')).1 == some true
            else false
          let runM := evalProg kOracle p_M x [] (min tM fuel')
          -- Collect all `O`-queries made while evaluating `kOracle` on `runM.2`.
          let simQs := evalNPQueryList (fun q wit f => evalProg O p_K q wit (min f fuel'))
            c_t k_t c_w k_w runM.2 fuel'
          (runM.1, simQs.2)
        else
          (none, [])
      else
        (none, [])
    | .verifyOracleTranscript p_M p_yes p_no c_M k_M bYes bNo =>
      let tM := polyBound c_M k_M x.length
      if tM ≤ fuel' then
        match decodeTranscript w with
        | none => (some false, [])
        | some tbl =>
          let vres := verifyTranscriptEntries
            (fun q wit f => evalProg O p_yes q wit (min f fuel'))
            (fun q wit f => evalProg O p_no q wit (min f fuel'))
            bYes bNo tbl fuel'
          match vres.1 with
          | none => (none, vres.2)
          | some false => (some false, vres.2)
          | some true =>
            let runM := evalProg (lookupTranscript tbl) p_M x [] (min tM fuel')
            let allCovered := runM.2.all fun q => (tbl.find? fun e => e.1 == q).isSome
            if allCovered then
              (runM.1, vres.2)
            else
              (some false, vres.2)
      else
        (none, [])
    | .detTimeDiag =>
      match unpairNatWord x with
      | none => (some false, [])
      | some (idx, _) =>
        let p1 := Nat.unpair idx
        let p2 := Nat.unpair p1.2
        let t := polyBound p2.1 p2.2 x.length
        if t ≤ 2 ^ x.length then
          if t ≤ fuel' then
            let r := evalProg O (decodeProg p1.1) x [] (min t fuel')
            (some (match r.1 with | some b => !b | none => true), r.2)
          else
            (none, [])
        else
          (some false, [])
    | .zakNTimeDiag =>
      let n := x.length
      if x = List.replicate n true then
        match findZakBlock n with
        | none => (some false, [])
        | some idx =>
          let (e, c_t, k_t, c_w, k_w) := unpackNPIdx idx
          let a := zakStart idx
          let b := zakEnd idx
          if n < b then
            let t := polyBound c_t k_t (n + 1)
            let wlim := polyBound c_w k_w (n + 1)
            if w.length ≤ wlim then
              if t ≤ fuel' then
                evalProg O (decodeProg e) (List.replicate (n + 1) true) w (min t fuel')
              else
                (none, [])
            else
              (some false, [])
          else
            let t := polyBound c_t k_t a
            let wlim := polyBound c_w k_w a
            let ws := allWordsUpTo wlim
            if t ≤ fuel' ∧ ws.length * t ≤ fuel' then
              let r := evalAnyWitness (fun wit f =>
                evalProg O (decodeProg e) (List.replicate a true) wit (min f fuel')) t ws fuel'
              (r.1.map (! ·), r.2)
            else
              (none, [])
      else
        (some false, [])
    | .runDFA _ init acc stepF stepT =>
      let st := runDFALoop stepF stepT init x
      (some (acc.getD st false), [])
termination_by fuel => fuel
decreasing_by all_goals omega

/-- Universal query-count bound: `evalProg O p x w fuel` issues at most `fuel` oracle queries. -/
theorem evalProg_queries_length_le (O : Word → Bool) (p : OracleProg) (x w : Word) (fuel : Nat) :
    (evalProg O p x w fuel).2.length ≤ fuel := by
  induction fuel using Nat.strongRecOn generalizing O p x w with
  | ind n ih =>
    cases n with
    | zero => simp [evalProg]
    | succ f =>
      cases p with
      | constB b => simp [evalProg]
      | notP q => simp only [evalProg]; exact le_trans (ih f (Nat.lt_succ_self f) O q x w) (Nat.le_succ f)
      | maskWitness q =>
        simp only [evalProg]; split_ifs
        · exact le_trans (ih f (Nat.lt_succ_self f) O q x []) (Nat.le_succ f)
        · simp
      | querySingle => simp only [evalProg]; exact le_trans (chargedQuery_len O x f) (Nat.le_succ f)
      | checkPrefixCode =>
        rw [evalProg]; cases hu : unpairWord x with
        | none => simp
        | some zp => dsimp only; split_ifs <;> [exact le_trans (chargedQuery_len O _ f) (Nat.le_succ f); simp]
      | padAndMaxLex code c_t k_t c_w k_w =>
        rw [evalProg]; dsimp only; split_ifs with h1 h2
        · simp only [List.length_cons]
          have hloop := maxLexLoop_len O (padNEXPInstance code c_t k_t c_w k_w x) []
            (codeALen (padNEXPInstance code c_t k_t c_w k_w x).length)
            (f - ((pairWord (padNEXPInstance code c_t k_t c_w k_w x) []).length + 1))
          omega
        · simp
        · simp
      | padAndKeyCheck code c_t k_t tb =>
        rw [evalProg]; split_ifs <;> [exact le_trans (chargedQuery_len O _ f) (Nat.le_succ f); simp]
      | diagUnaryCheck =>
        rw [evalProg]; split_ifs <;> [exact le_trans (chargedQuery_len O _ f) (Nat.le_succ f); simp]
      | simWithNPOracle p_M p_K c_M k_M c_t k_t c_w k_w =>
        rw [evalProg]; dsimp only; split_ifs
        · refine le_trans (evalNPQueryList_len
            (evalK := fun q wit fl => evalProg O p_K q wit (min fl f))
            (fun q wit fl => le_trans (ih (min fl f) (by omega) O p_K q wit) (Nat.min_le_left fl f))
            c_t k_t c_w k_w _ f) (Nat.le_succ f)
        · simp
        · simp
      | verifyOracleTranscript p_M p_yes p_no c_M k_M bYes bNo =>
        rw [evalProg]; dsimp only; split_ifs
        · cases hd : decodeTranscript w with
          | none => simp
          | some tbl =>
            dsimp only
            have hvle : (verifyTranscriptEntries
                (fun q wit fl => evalProg O p_yes q wit (min fl f))
                (fun q wit fl => evalProg O p_no q wit (min fl f))
                bYes bNo tbl f).2.length ≤ f :=
              verifyTranscriptEntries_len
                (fun q wit fl => le_trans (ih (min fl f) (by omega) O p_yes q wit) (Nat.min_le_left fl f))
                (fun q wit fl => le_trans (ih (min fl f) (by omega) O p_no q wit) (Nat.min_le_left fl f))
                bYes bNo tbl f
            cases hv : (verifyTranscriptEntries
                (fun q wit fl => evalProg O p_yes q wit (min fl f))
                (fun q wit fl => evalProg O p_no q wit (min fl f))
                bYes bNo tbl f).1 with
            | none => exact le_trans hvle (Nat.le_succ f)
            | some b =>
              cases b with
              | false => exact le_trans hvle (Nat.le_succ f)
              | true => dsimp only; split_ifs <;> exact le_trans hvle (Nat.le_succ f)
        · simp
      | detTimeDiag =>
        rw [evalProg]; cases hu : unpairNatWord x with
        | none => simp
        | some pr =>
          dsimp only; split_ifs <;> [exact le_trans (ih _ (by omega) O _ x []) (by omega); simp; simp]
      | zakNTimeDiag =>
        rw [evalProg]; dsimp only; split_ifs with h1
        · cases hf : findZakBlock x.length with
          | none => simp
          | some idx =>
            dsimp only; rcases hup : unpackNPIdx idx with ⟨e, c_t, k_t, c_w, k_w⟩
            split_ifs
            · exact le_trans (ih _ (by omega) O _ _ w) (by omega)
            · simp
            · simp
            · refine le_trans (evalAnyWitness_len
                (evalStep := fun wit fl =>
                  evalProg O (decodeProg e) (List.replicate (zakStart idx) true) wit (min fl f))
                (fun wit fl => le_trans (ih (min fl f) (by omega) O _ _ wit) (Nat.min_le_left fl f))
                _ _ f) (Nat.le_succ f)
            · simp
        · simp
      | runDFA _ _ _ _ _ => simp [evalProg]

/-- Universal query-length bound: every query issued by `evalProg O p x w fuel` has length
strictly less than `fuel`. -/
theorem evalProg_query_word_length_lt (O : Word → Bool) (p : OracleProg) (x w : Word)
    (fuel : Nat) : ∀ q ∈ (evalProg O p x w fuel).2, q.length < fuel := by
  induction fuel using Nat.strongRecOn generalizing O p x w with
  | ind n ih =>
    cases n with
    | zero => intro q hq; rw [evalProg] at hq; cases hq
    | succ f =>
      cases p with
      | constB b => intro q hq; rw [evalProg] at hq; cases hq
      | notP p' =>
        intro q hq; rw [evalProg] at hq
        exact Nat.lt_succ_of_lt (ih f (Nat.lt_succ_self f) O p' x w q hq)
      | maskWitness p' =>
        intro q hq; rw [evalProg] at hq; split_ifs at hq
        · exact Nat.lt_succ_of_lt (ih f (Nat.lt_succ_self f) O p' x [] q hq)
        · cases hq
      | querySingle =>
        intro q hq; rw [evalProg] at hq; exact Nat.lt_succ_of_lt (chargedQuery_word_lt O x f q hq)
      | checkPrefixCode =>
        intro q hq; rw [evalProg] at hq; cases hu : unpairWord x with
        | none => simp only [hu] at hq; cases hq
        | some zp =>
          simp only [hu] at hq; split_ifs at hq
          · exact Nat.lt_succ_of_lt (chargedQuery_word_lt O _ f q hq)
          · cases hq
      | padAndMaxLex code c_t k_t c_w k_w =>
        intro q hq; rw [evalProg] at hq; dsimp only at hq; split_ifs at hq with h1 h2
        · simp only [List.mem_cons] at hq; rcases hq with rfl | hmem
          · omega
          · have hlt := maxLexLoop_word_lt O _ [] _ _ q hmem; omega
        · simp only [List.mem_singleton] at hq; subst hq; omega
        · cases hq
      | padAndKeyCheck code c_t k_t tb =>
        intro q hq; rw [evalProg] at hq; split_ifs at hq
        · exact Nat.lt_succ_of_lt (chargedQuery_word_lt O _ f q hq)
        · cases hq
      | diagUnaryCheck =>
        intro q hq; rw [evalProg] at hq; split_ifs at hq
        · exact Nat.lt_succ_of_lt (chargedQuery_word_lt O _ f q hq)
        · cases hq
      | simWithNPOracle p_M p_K c_M k_M c_t k_t c_w k_w =>
        intro q hq; rw [evalProg] at hq; dsimp only at hq; split_ifs at hq
        · have hlt := evalNPQueryList_word_lt
            (evalK := fun u wit fl => evalProg O p_K u wit (min fl f))
            (fun u wit fl v hv =>
              Nat.lt_of_lt_of_le (ih (min fl f) (by omega) O p_K u wit v hv) (Nat.min_le_left fl f))
            c_t k_t c_w k_w _ f q hq
          omega
        · cases hq
        · cases hq
      | verifyOracleTranscript p_M p_yes p_no c_M k_M bYes bNo =>
        intro q hq; rw [evalProg] at hq; dsimp only at hq; split_ifs at hq
        · cases hd : decodeTranscript w with
          | none => simp only [hd] at hq; cases hq
          | some tbl =>
            simp only [hd] at hq
            have hvlt : ∀ v ∈ (verifyTranscriptEntries
                (fun u wit fl => evalProg O p_yes u wit (min fl f))
                (fun u wit fl => evalProg O p_no u wit (min fl f))
                bYes bNo tbl f).2, v.length < f :=
              verifyTranscriptEntries_word_lt
                (fun u wit fl v hv =>
                  Nat.lt_of_lt_of_le (ih (min fl f) (by omega) O p_yes u wit v hv) (Nat.min_le_left fl f))
                (fun u wit fl v hv =>
                  Nat.lt_of_lt_of_le (ih (min fl f) (by omega) O p_no u wit v hv) (Nat.min_le_left fl f))
                bYes bNo tbl f
            cases hv : (verifyTranscriptEntries
                (fun u wit fl => evalProg O p_yes u wit (min fl f))
                (fun u wit fl => evalProg O p_no u wit (min fl f))
                bYes bNo tbl f).1 with
            | none => simp only [hv] at hq; exact Nat.lt_succ_of_lt (hvlt q hq)
            | some b =>
              cases b with
              | false => simp only [hv] at hq; exact Nat.lt_succ_of_lt (hvlt q hq)
              | true => simp only [hv] at hq; split_ifs at hq <;> exact Nat.lt_succ_of_lt (hvlt q hq)
        · cases hq
      | detTimeDiag =>
        intro q hq; rw [evalProg] at hq; cases hu : unpairNatWord x with
        | none => simp only [hu] at hq; cases hq
        | some pr =>
          simp only [hu] at hq; split_ifs at hq
          · exact Nat.lt_of_lt_of_le (ih _ (by omega) O _ x [] q hq) (by omega)
          · cases hq
          · cases hq
      | zakNTimeDiag =>
        intro q hq
        rw [evalProg] at hq
        dsimp only at hq
        by_cases h1 : x = List.replicate x.length true
        · rw [ite_pos h1] at hq
          cases hf : findZakBlock x.length with
          | none => simp only [hf] at hq; cases hq
          | some idx =>
            simp only [hf] at hq
            rcases hup : unpackNPIdx idx with ⟨e, c_t, k_t, c_w, k_w⟩
            simp only [hup] at hq
            by_cases hnb : x.length < zakEnd idx
            · rw [ite_pos hnb] at hq
              by_cases hw : w.length ≤ polyBound c_w k_w (x.length + 1)
              · rw [ite_pos hw] at hq
                by_cases ht : polyBound c_t k_t (x.length + 1) ≤ f
                · rw [ite_pos ht] at hq
                  exact Nat.lt_of_lt_of_le (ih _ (by omega) O _ _ w q hq) (by omega)
                · rw [ite_neg ht] at hq; cases hq
              · rw [ite_neg hw] at hq; cases hq
            · rw [ite_neg hnb] at hq
              by_cases hbud : polyBound c_t k_t (zakStart idx) ≤ f ∧
                  (allWordsUpTo (polyBound c_w k_w (zakStart idx))).length *
                    polyBound c_t k_t (zakStart idx) ≤ f
              · rw [ite_pos hbud] at hq
                have hlt := evalAnyWitness_word_lt
                  (evalStep := fun wit fl =>
                    evalProg O (decodeProg e) (List.replicate (zakStart idx) true) wit (min fl f))
                  (fun wit fl v hv =>
                    Nat.lt_of_lt_of_le (ih (min fl f) (by omega) O _ _ wit v hv)
                      (Nat.min_le_left fl f))
                  _ _ f q hq
                omega
              · rw [ite_neg hbud] at hq; cases hq
        · rw [ite_neg h1] at hq; cases hq
      | runDFA _ _ _ _ _ => intro q hq; rw [evalProg] at hq; cases hq

/-- Helper: `allWordsUpTo` length is monotone in `maxLen`. -/
theorem allWordsUpTo_length_mono {a b : Nat} (h : a ≤ b) :
    (allWordsUpTo a).length ≤ (allWordsUpTo b).length := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl _
  | succ k ih =>
    by_cases hak : a ≤ k
    · have := ih hak
      simp only [allWordsUpTo, List.length_append]
      omega
    · have ha : a = k + 1 := by omega
      subst ha; exact Nat.le_refl _

/-- Helper: when budget suffices, every query of every witness in `evalAnyWitness` is logged. -/
theorem evalAnyWitness_mem_of_mem {evalStep : Word → Nat → Option Bool × List Word}
    {subFuel : Nat} {ws : List Word} {rem : Nat}
    (hbud : ws.length * subFuel ≤ rem)
    {w : Word} (hw : w ∈ ws) {u : Word} (hu : u ∈ (evalStep w subFuel).2) :
    u ∈ (evalAnyWitness evalStep subFuel ws rem).2 := by
  induction ws generalizing rem with
  | nil => cases hw
  | cons a tl ih =>
    simp only [List.length_cons] at hbud
    have hmul : (tl.length + 1) * subFuel = tl.length * subFuel + subFuel := by
      rw [Nat.add_mul, Nat.one_mul]
    have hle : subFuel ≤ rem := by omega
    have hrem : tl.length * subFuel ≤ rem - subFuel := by omega
    simp only [evalAnyWitness, hle, ↓reduceIte, List.mem_append]
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hmem
    · exact Or.inl hu
    · exact Or.inr (ih hrem hmem)

/-- Helper: when per-query budget suffices across `qs`, every `O`-query made while evaluating
any `q ∈ qs` and any witness `wit ∈ allWordsUpTo (polyBound c_w k_w q.length)` is logged in
`evalNPQueryList`. -/
theorem evalNPQueryList_mem_of_mem {evalK : Word → Word → Nat → Option Bool × List Word}
    {c_t k_t c_w k_w perQ : Nat} {qs : List Word} {rem : Nat}
    (hper : ∀ q ∈ qs,
      (allWordsUpTo (polyBound c_w k_w q.length)).length * polyBound c_t k_t q.length ≤ perQ)
    (hbud : qs.length * perQ ≤ rem)
    {q : Word} (hq : q ∈ qs)
    {wit : Word} (hwit : wit ∈ allWordsUpTo (polyBound c_w k_w q.length))
    {u : Word} (hu : u ∈ (evalK q wit (polyBound c_t k_t q.length)).2) :
    u ∈ (evalNPQueryList evalK c_t k_t c_w k_w qs rem).2 := by
  induction qs generalizing rem with
  | nil => cases hq
  | cons a tl ih =>
    simp only [List.length_cons] at hbud
    have hmul : (tl.length + 1) * perQ = tl.length * perQ + perQ := by
      rw [Nat.add_mul, Nat.one_mul]
    have ha_need : (allWordsUpTo (polyBound c_w k_w a.length)).length * polyBound c_t k_t a.length ≤ perQ :=
      hper a (by simp)
    have hle : (allWordsUpTo (polyBound c_w k_w a.length)).length * polyBound c_t k_t a.length ≤ rem := by
      omega
    have hrem : tl.length * perQ ≤
        rem - (allWordsUpTo (polyBound c_w k_w a.length)).length * polyBound c_t k_t a.length := by
      omega
    simp only [evalNPQueryList, hle, ↓reduceIte, List.mem_append]
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hmem
    · exact Or.inl (evalAnyWitness_mem_of_mem (Nat.le_refl _) hwit hu)
    · exact Or.inr (ih (fun x hx => hper x (by simp [hx])) hrem hmem)

/-- Helper: query-footprint congruence for `evalNPQueryList`. -/
theorem evalNPQueryList_congr_queries {O₁ O₂ : Word → Bool}
    {ek₁ ek₂ : Word → Word → Nat → Option Bool × List Word}
    (hstep : ∀ q wit f, (∀ u ∈ (ek₁ q wit f).2, O₁ u = O₂ u) → ek₁ q wit f = ek₂ q wit f)
    (c_t k_t c_w k_w : Nat) (qs : List Word) (rem : Nat)
    (hall : ∀ u ∈ (evalNPQueryList ek₁ c_t k_t c_w k_w qs rem).2, O₁ u = O₂ u) :
    evalNPQueryList ek₁ c_t k_t c_w k_w qs rem = evalNPQueryList ek₂ c_t k_t c_w k_w qs rem := by
  induction qs generalizing rem with
  | nil => rfl
  | cons a tl ih =>
    simp only [evalNPQueryList] at hall ⊢
    by_cases h : (allWordsUpTo (polyBound c_w k_w a.length)).length * polyBound c_t k_t a.length ≤ rem
    · simp only [h, ↓reduceIte] at hall ⊢
      have h1 := evalAnyWitness_congr_queries (O₁ := O₁) (O₂ := O₂)
        (fun wit f hq => hstep a wit f hq)
        (polyBound c_t k_t a.length) (allWordsUpTo (polyBound c_w k_w a.length))
        ((allWordsUpTo (polyBound c_w k_w a.length)).length * polyBound c_t k_t a.length)
        (fun u hu => hall u (List.mem_append_left _ hu))
      have h2 := ih _ (fun u hu => hall u (List.mem_append_right _ hu))
      rw [h1, h2]
    · simp only [h, ↓reduceIte]

/-- Universal query-footprint locality: if `O₁` and `O₂` agree on every query issued during
`evalProg O₁ p x w fuel`, then `evalProg O₁ p x w fuel = evalProg O₂ p x w fuel`. -/
theorem evalProg_congr {O₁ O₂ : Word → Bool} {p : OracleProg} {x w : Word} {fuel : Nat}
    (h : ∀ q ∈ (evalProg O₁ p x w fuel).2, O₁ q = O₂ q) :
    evalProg O₁ p x w fuel = evalProg O₂ p x w fuel := by
  induction fuel using Nat.strongRecOn generalizing O₁ O₂ p x w with
  | ind n ih =>
    cases n with
    | zero => rw [evalProg, evalProg]
    | succ f =>
      cases p with
      | constB b => rw [evalProg, evalProg]
      | notP p' =>
        rw [evalProg] at h ⊢
        rw [evalProg]
        dsimp only at h ⊢
        rw [ih f (Nat.lt_succ_self f) h]
      | maskWitness p' =>
        rw [evalProg] at h ⊢
        rw [evalProg]
        by_cases hw : w = []
        · simp only [hw, ↓reduceIte] at h ⊢
          exact ih f (Nat.lt_succ_self f) h
        · simp only [hw, ↓reduceIte]
      | querySingle =>
        rw [evalProg] at h ⊢
        rw [evalProg]
        exact chargedQuery_congr h
      | checkPrefixCode =>
        rw [evalProg] at h ⊢
        rw [evalProg]
        cases hu : unpairWord x with
        | none => rfl
        | some zp =>
          simp only [hu] at h ⊢
          by_cases hlen : zp.2.length + w.length = codeALen zp.1.length
          · simp only [hlen, ↓reduceIte] at h ⊢
            exact chargedQuery_congr h
          · simp only [hlen, ↓reduceIte]
      | padAndMaxLex code c_t k_t c_w k_w =>
        rw [evalProg] at h ⊢
        rw [evalProg]
        dsimp only at h ⊢
        set z := padNEXPInstance code c_t k_t c_w k_w x
        set q0 := pairWord z []
        by_cases h1 : q0.length + 1 ≤ f
        · simp only [h1, ↓reduceIte] at h ⊢
          by_cases hq0 : O₁ q0 = true
          · simp only [hq0, ↓reduceIte] at h ⊢
            have hq0eq : O₁ q0 = O₂ q0 := h q0 (List.mem_cons_self ..)
            have hq02 : O₂ q0 = true := hq0eq ▸ hq0
            simp only [hq02, ↓reduceIte]
            have hloop : maxLexLoop O₁ z [] (codeALen z.length) (f - (q0.length + 1)) =
                maxLexLoop O₂ z [] (codeALen z.length) (f - (q0.length + 1)) :=
              maxLexLoop_congr (fun q hq => h q (List.mem_cons_of_mem _ hq))
            rw [hloop]
          · have hq0f : O₁ q0 = false := Bool.eq_false_iff.mpr hq0
            simp only [hq0f, Bool.false_eq_true, ↓reduceIte] at h ⊢
            have hq0eq : O₁ q0 = O₂ q0 := h q0 (List.mem_cons_self ..)
            have hq02 : O₂ q0 = false := hq0eq ▸ hq0f
            simp only [hq02, Bool.false_eq_true, ↓reduceIte]
        · simp only [h1, ↓reduceIte]
      | padAndKeyCheck code c_t k_t tb =>
        rw [evalProg] at h ⊢
        rw [evalProg]
        by_cases hw : w.length = keyBLen (padEXPInstance code c_t k_t x).length
        · simp only [hw, ↓reduceIte] at h ⊢
          exact chargedQuery_congr h
        · simp only [hw, ↓reduceIte]
      | diagUnaryCheck =>
        rw [evalProg] at h ⊢
        rw [evalProg]
        by_cases hw : x = List.replicate x.length true ∧ w.length = x.length
        · simp only [ite_pos hw] at h ⊢
          exact chargedQuery_congr h
        · simp only [ite_neg hw]
      | simWithNPOracle p_M p_K c_M k_M c_t k_t c_w k_w =>
        rw [evalProg] at h ⊢
        rw [evalProg]
        dsimp only at h ⊢
        set tM := polyBound c_M k_M x.length
        set maxKFuel := polyBound c_t k_t tM
        set maxKWit := polyBound c_w k_w tM
        set perQueryNeed := (allWordsUpTo maxKWit).length * maxKFuel
        by_cases htM : tM ≤ f
        · simp only [ite_pos htM] at h ⊢
          by_cases hbud : tM * perQueryNeed ≤ f ∧ maxKFuel ≤ f
          · simp only [ite_pos hbud] at h ⊢
            simp only [Nat.min_eq_left htM] at h ⊢
            rcases hbud with ⟨hbud1, _⟩
            set kOracle₁ : Word → Bool := fun q =>
              if q.length < tM then
                (allWordsUpTo (polyBound c_w k_w q.length)).any fun wit =>
                  (evalProg O₁ p_K q wit (min (polyBound c_t k_t q.length) f)).1 == some true
              else false
            set kOracle₂ : Word → Bool := fun q =>
              if q.length < tM then
                (allWordsUpTo (polyBound c_w k_w q.length)).any fun wit =>
                  (evalProg O₂ p_K q wit (min (polyBound c_t k_t q.length) f)).1 == some true
              else false
            set runM₁ := evalProg kOracle₁ p_M x [] tM
            have hlenM : runM₁.2.length ≤ tM := evalProg_queries_length_le kOracle₁ p_M x [] tM
            have hqltM : ∀ q ∈ runM₁.2, q.length < tM :=
              evalProg_query_word_length_lt kOracle₁ p_M x [] tM
            have hper : ∀ q ∈ runM₁.2,
                (allWordsUpTo (polyBound c_w k_w q.length)).length * polyBound c_t k_t q.length ≤
                  perQueryNeed := by
              intro q hq
              have hlt := hqltM q hq
              exact Nat.mul_le_mul
                (allWordsUpTo_length_mono (polyBound_mono (Nat.le_of_lt hlt)))
                (polyBound_mono (Nat.le_of_lt hlt))
            have hbudM : runM₁.2.length * perQueryNeed ≤ f :=
              le_trans (Nat.mul_le_mul_right perQueryNeed hlenM) hbud1
            have hkEq' : ∀ q ∈ runM₁.2, kOracle₁ q = kOracle₂ q := by
              intro q hq
              have hlt := hqltM q hq
              simp only [kOracle₁, kOracle₂, hlt, ↓reduceIte]
              refine Bool.eq_iff_iff.mpr ?_
              simp only [List.any_eq_true]
              constructor <;> rintro ⟨wit, hwit, hacc⟩ <;> refine ⟨wit, hwit, ?_⟩
              · have hsub : evalProg O₁ p_K q wit (min (polyBound c_t k_t q.length) f) =
                    evalProg O₂ p_K q wit (min (polyBound c_t k_t q.length) f) := by
                  apply ih (min (polyBound c_t k_t q.length) f) (by omega)
                  intro u hu
                  exact h u (evalNPQueryList_mem_of_mem
                    (evalK := fun q' w' fl => evalProg O₁ p_K q' w' (min fl f))
                    hper hbudM hq hwit hu)
                rwa [← hsub]
              · have hsub : evalProg O₁ p_K q wit (min (polyBound c_t k_t q.length) f) =
                    evalProg O₂ p_K q wit (min (polyBound c_t k_t q.length) f) := by
                  apply ih (min (polyBound c_t k_t q.length) f) (by omega)
                  intro u hu
                  exact h u (evalNPQueryList_mem_of_mem
                    (evalK := fun q' w' fl => evalProg O₁ p_K q' w' (min fl f))
                    hper hbudM hq hwit hu)
                rwa [hsub]
            have hrunM : runM₁ = evalProg kOracle₂ p_M x [] tM :=
              ih tM (by omega) hkEq'
            have hsimQs : evalNPQueryList (fun q wit fl => evalProg O₁ p_K q wit (min fl f))
                  c_t k_t c_w k_w runM₁.2 f =
                evalNPQueryList (fun q wit fl => evalProg O₂ p_K q wit (min fl f))
                  c_t k_t c_w k_w runM₁.2 f :=
              evalNPQueryList_congr_queries (O₁ := O₁) (O₂ := O₂)
                (fun q wit fl hu => ih (min fl f) (by omega) hu)
                c_t k_t c_w k_w runM₁.2 f h
            rw [← hrunM, hsimQs]
          · simp only [hbud, ↓reduceIte]
        · simp only [htM, ↓reduceIte]
      | verifyOracleTranscript p_M p_yes p_no c_M k_M bYes bNo =>
        rw [evalProg] at h ⊢
        rw [evalProg]
        dsimp only at h ⊢
        by_cases htM : polyBound c_M k_M x.length ≤ f
        · simp only [htM, ↓reduceIte] at h ⊢
          cases hd : decodeTranscript w with
          | none => rfl
          | some tbl =>
            simp only [hd] at h ⊢
            have hv : verifyTranscriptEntries
                  (fun q wit fl => evalProg O₁ p_yes q wit (min fl f))
                  (fun q wit fl => evalProg O₁ p_no q wit (min fl f))
                  bYes bNo tbl f =
                verifyTranscriptEntries
                  (fun q wit fl => evalProg O₂ p_yes q wit (min fl f))
                  (fun q wit fl => evalProg O₂ p_no q wit (min fl f))
                  bYes bNo tbl f := by
              refine verifyTranscriptEntries_congr_queries (O₁ := O₁) (O₂ := O₂)
                (fun q wit fl hu => ih (min fl f) (by omega) hu)
                (fun q wit fl hu => ih (min fl f) (by omega) hu)
                bYes bNo tbl f ?_
              intro u hu
              have hq_snd : (match (verifyTranscriptEntries
                    (fun q wit fl => evalProg O₁ p_yes q wit (min fl f))
                    (fun q wit fl => evalProg O₁ p_no q wit (min fl f))
                    bYes bNo tbl f).1 with
                  | none => (none, (verifyTranscriptEntries
                      (fun q wit fl => evalProg O₁ p_yes q wit (min fl f))
                      (fun q wit fl => evalProg O₁ p_no q wit (min fl f))
                      bYes bNo tbl f).2)
                  | some false => (some false, (verifyTranscriptEntries
                      (fun q wit fl => evalProg O₁ p_yes q wit (min fl f))
                      (fun q wit fl => evalProg O₁ p_no q wit (min fl f))
                      bYes bNo tbl f).2)
                  | some true =>
                    if (evalProg (lookupTranscript tbl) p_M x [] (min (polyBound c_M k_M x.length) f)).2.all
                        (fun q => (tbl.find? fun (e : Word × Bool × Word) => e.1 == q).isSome) then
                      ((evalProg (lookupTranscript tbl) p_M x [] (min (polyBound c_M k_M x.length) f)).1,
                       (verifyTranscriptEntries
                          (fun q wit fl => evalProg O₁ p_yes q wit (min fl f))
                          (fun q wit fl => evalProg O₁ p_no q wit (min fl f))
                          bYes bNo tbl f).2)
                    else
                      (some false, (verifyTranscriptEntries
                          (fun q wit fl => evalProg O₁ p_yes q wit (min fl f))
                          (fun q wit fl => evalProg O₁ p_no q wit (min fl f))
                          bYes bNo tbl f).2)).2 =
                  (verifyTranscriptEntries
                    (fun q wit fl => evalProg O₁ p_yes q wit (min fl f))
                    (fun q wit fl => evalProg O₁ p_no q wit (min fl f))
                    bYes bNo tbl f).2 := by
                cases (verifyTranscriptEntries
                    (fun q wit fl => evalProg O₁ p_yes q wit (min fl f))
                    (fun q wit fl => evalProg O₁ p_no q wit (min fl f))
                    bYes bNo tbl f).1 with
                | none => rfl
                | some b => cases b with
                  | false => rfl
                  | true => split_ifs <;> rfl
              exact h u (hq_snd.symm ▸ hu)
            rw [hv]
        · simp only [htM, ↓reduceIte]
      | detTimeDiag =>
        rw [evalProg] at h ⊢
        rw [evalProg]
        cases hu : unpairNatWord x with
        | none => rfl
        | some pr =>
          simp only [hu] at h ⊢
          by_cases h2 : polyBound (Nat.unpair pr.1.unpair.2).1 (Nat.unpair pr.1.unpair.2).2 x.length ≤ 2 ^ x.length
          · simp only [h2, ↓reduceIte] at h ⊢
            by_cases hle : polyBound (Nat.unpair pr.1.unpair.2).1 (Nat.unpair pr.1.unpair.2).2 x.length ≤ f
            · simp only [hle, ↓reduceIte] at h ⊢
              rw [ih (min _ f) (by omega) h]
            · simp only [hle, ↓reduceIte]
          · simp only [h2, ↓reduceIte]
      | zakNTimeDiag =>
        rw [evalProg] at h ⊢
        rw [evalProg]
        dsimp only at h ⊢
        by_cases h1 : x = List.replicate x.length true
        · simp only [ite_pos h1] at h ⊢
          cases hf : findZakBlock x.length with
          | none => rfl
          | some idx =>
            simp only [hf] at h ⊢
            rcases hup : unpackNPIdx idx with ⟨e, c_t, k_t, c_w, k_w⟩
            simp only [hup] at h ⊢
            by_cases hnb : x.length < zakEnd idx
            · simp only [ite_pos hnb] at h ⊢
              by_cases hw : w.length ≤ polyBound c_w k_w (x.length + 1)
              · simp only [ite_pos hw] at h ⊢
                by_cases ht : polyBound c_t k_t (x.length + 1) ≤ f
                · simp only [ite_pos ht] at h ⊢
                  exact ih (min _ f) (by omega) h
                · simp only [ite_neg ht]
              · simp only [ite_neg hw]
            · simp only [ite_neg hnb] at h ⊢
              by_cases hbud : polyBound c_t k_t (zakStart idx) ≤ f ∧
                  (allWordsUpTo (polyBound c_w k_w (zakStart idx))).length *
                    polyBound c_t k_t (zakStart idx) ≤ f
              · simp only [ite_pos hbud] at h ⊢
                have heq := evalAnyWitness_congr_queries (O₁ := O₁) (O₂ := O₂)
                  (fun wit fl hu => ih (min fl f) (by omega) hu)
                  _ _ f h
                rw [heq]
              · simp only [ite_neg hbud]
        · simp only [ite_neg h1]
      | runDFA _ _ _ _ _ => rw [evalProg, evalProg]

/-- Length-bounded corollary of `evalProg_congr`: agreeing on all words of length `< fuel`
implies identical `evalProg` outcome and query trace. -/
theorem evalProg_congr_lt {O₁ O₂ : Word → Bool} {p : OracleProg} {x w : Word} {fuel : Nat}
    (h : ∀ q, q.length < fuel → O₁ q = O₂ q) :
    evalProg O₁ p x w fuel = evalProg O₂ p x w fuel :=
  evalProg_congr fun q hq => h q (evalProg_query_word_length_lt O₁ p x w fuel q hq)

/-! ## Section 5: Relativized Complexity Classes and Inclusion / Closure Theorems -/

/-- Relativized polynomial time `P^O`. -/
def InPRel (O L : Word → Bool) : Prop :=
  ∃ (p : OracleProg) (c k : Nat), ∀ x : Word,
    (evalProg O p x [] (polyBound c k x.length)).1 = some (L x)

/-- Relativized nondeterministic polynomial time `NP^O`. -/
def InNPRel (O L : Word → Bool) : Prop :=
  ∃ (p : OracleProg) (c_t k_t c_w k_w : Nat), ∀ x : Word,
    L x = true ↔ ∃ w : Word,
      w.length ≤ polyBound c_w k_w x.length ∧
      (evalProg O p x w (polyBound c_t k_t x.length)).1 = some true

/-- Relativized unambiguous nondeterministic polynomial time `UP^O`. -/
def InUPRel (O L : Word → Bool) : Prop :=
  ∃ (p : OracleProg) (c_t k_t c_w k_w : Nat), ∀ x : Word,
    (L x = true ↔ ∃ w : Word,
      w.length ≤ polyBound c_w k_w x.length ∧
      (evalProg O p x w (polyBound c_t k_t x.length)).1 = some true) ∧
    (∀ w₁ w₂ : Word,
      w₁.length ≤ polyBound c_w k_w x.length →
      w₂.length ≤ polyBound c_w k_w x.length →
      (evalProg O p x w₁ (polyBound c_t k_t x.length)).1 = some true →
      (evalProg O p x w₂ (polyBound c_t k_t x.length)).1 = some true →
      w₁ = w₂)

/-- Relativized co-nondeterministic polynomial time `co-NP^O`. -/
def InCoNPRel (O L : Word → Bool) : Prop :=
  InNPRel O (fun x => !L x)

/-- Relativized `Δ_2^{P, O} = P^{NP^O}`: deterministic polynomial-time machines making adaptive
queries to an `NP^O` oracle language. -/
def InPNPRel (O L : Word → Bool) : Prop :=
  ∃ K : Word → Bool, InNPRel O K ∧ InPRel K L

/-- Relativized deterministic exponential time `EXP^O`. -/
def InEXPRel (O L : Word → Bool) : Prop :=
  ∃ (p : OracleProg) (c k : Nat), ∀ x : Word,
    (evalProg O p x [] (expBound c k x.length)).1 = some (L x)

/-- Relativized nondeterministic exponential time `NEXP^O`. -/
def InNEXPRel (O L : Word → Bool) : Prop :=
  ∃ (p : OracleProg) (c_t k_t c_w k_w : Nat), ∀ x : Word,
    L x = true ↔ ∃ w : Word,
      w.length ≤ expBound c_w k_w x.length ∧
      (evalProg O p x w (expBound c_t k_t x.length)).1 = some true

/-- Every `UP^O` language lies in `NP^O`. -/
theorem inUPRel_subset_inNPRel {O L : Word → Bool} (h : InUPRel O L) : InNPRel O L := by
  rcases h with ⟨p, c_t, k_t, c_w, k_w, hp⟩
  exact ⟨p, c_t, k_t, c_w, k_w, fun x => (hp x).1⟩

/-- Helper: `polyBound c k n + 1 ≤ polyBound (c + 1) k n`. -/
theorem polyBound_succ_le (c k n : Nat) :
    polyBound c k n + 1 ≤ polyBound (c + 1) k n := by
  unfold polyBound
  have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Helper: `polyBound c k n` is dominated by `expBound c k n`. -/
theorem polyBound_le_expBound (c k n : Nat) :
    polyBound c k n ≤ expBound c k n := by
  unfold polyBound expBound
  have h1 := id_le_two_pow (c * (n + 1) ^ k)
  have hpow : 2 ^ (c * (n + 1) ^ k + 2) = 4 * 2 ^ (c * (n + 1) ^ k) := by
    rw [Nat.pow_add]; norm_num; ring
  have hpos : 1 ≤ 2 ^ (c * (n + 1) ^ k) := Nat.one_le_two_pow
  omega

/-- Helper: `evalProg` of `notP`. -/
theorem evalProg_notP (O : Word → Bool) (p : OracleProg) (x w : Word) (f : Nat) :
    (evalProg O (.notP p) x w (f + 1)).1 = (evalProg O p x w f).1.map (! ·) := by
  rw [evalProg]

/-- Helper: `evalProg` of `maskWitness` enforces `w = []`. -/
theorem evalProg_maskWitness (O : Word → Bool) (p : OracleProg) (x w : Word) (f : Nat) :
    (evalProg O (.maskWitness p) x w (f + 1)).1 =
      if w = [] then (evalProg O p x [] f).1 else some false := by
  rw [evalProg]
  split_ifs <;> rfl

/-- `polyBound` is always positive. -/
theorem polyBound_pos (c k n : Nat) : 0 < polyBound c k n := by
  unfold polyBound; omega

/-- Helper: `expBound c k n + 1 ≤ expBound (c + 1) k n`. -/
theorem expBound_succ_le (c k n : Nat) :
    expBound c k n + 1 ≤ expBound (c + 1) k n := by
  unfold expBound
  have hpos : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
  have hle : c * (n + 1) ^ k + 2 + 1 ≤ (c + 1) * (n + 1) ^ k + 2 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h1 : 2 ^ (c * (n + 1) ^ k + 2) + 1 ≤ 2 ^ (c * (n + 1) ^ k + 2 + 1) := by
    have hpow : 2 ^ (c * (n + 1) ^ k + 2 + 1) = 2 ^ (c * (n + 1) ^ k + 2) * 2 := Nat.pow_succ _ _
    have hp : 1 ≤ 2 ^ (c * (n + 1) ^ k + 2) := Nat.one_le_two_pow
    omega
  exact le_trans h1 (Nat.pow_le_pow_right (by omega) hle)

/-- Helper: `maxLexLoop` output is monotone in `fuel`. -/
theorem maxLexLoop_mono {O : Word → Bool} {z pfx res : Word} {steps f₁ f₂ : Nat}
    (h1 : (maxLexLoop O z pfx steps f₁).1 = some res) (hle : f₁ ≤ f₂) :
    (maxLexLoop O z pfx steps f₂).1 = some res := by
  induction steps generalizing pfx f₁ f₂ with
  | zero => simpa [maxLexLoop] using h1
  | succ s ih =>
    simp only [maxLexLoop] at h1 ⊢
    by_cases hq : (pairWord z (pfx ++ [true])).length + 1 ≤ f₁
    · simp only [hq, ↓reduceIte] at h1
      have hq2 : (pairWord z (pfx ++ [true])).length + 1 ≤ f₂ := by omega
      simp only [hq2, ↓reduceIte]
      exact ih h1 (by omega)
    · simp only [hq, ↓reduceIte] at h1; cases h1

/-- Helper: `verifyTranscriptEntries` with `min fl f` is monotone in `f` once it succeeds. -/
theorem verifyTranscriptEntries_mono
    {ey en : Word → Word → Nat → Option Bool × List Word}
    {bYes bNo : NPBound} {tbl : List (Word × Bool × Word)} {f₁ f₂ rem₁ rem₂ : Nat} {b : Bool}
    (hrem₁ : rem₁ ≤ f₁) (hrem : rem₁ ≤ rem₂) (hrem₂ : rem₂ ≤ f₂)
    (h1 : (verifyTranscriptEntries
      (fun q wit fl => ey q wit (min fl f₁))
      (fun q wit fl => en q wit (min fl f₁))
      bYes bNo tbl rem₁).1 = some b) :
    (verifyTranscriptEntries
      (fun q wit fl => ey q wit (min fl f₂))
      (fun q wit fl => en q wit (min fl f₂))
      bYes bNo tbl rem₂).1 = some b := by
  induction tbl generalizing rem₁ rem₂ b with
  | nil => simpa [verifyTranscriptEntries] using h1
  | cons hd tl ih =>
    rcases hd with ⟨q, ans, wit⟩
    simp only [verifyTranscriptEntries] at h1 ⊢
    by_cases ht1 : entryTimeBound bYes bNo ans q.length ≤ rem₁
    · simp only [ht1, ↓reduceIte] at h1
      have ht2 : entryTimeBound bYes bNo ans q.length ≤ rem₂ := by omega
      simp only [ht2, ↓reduceIte]
      have hmin1 : min (entryTimeBound bYes bNo ans q.length) f₁ =
          entryTimeBound bYes bNo ans q.length := Nat.min_eq_left (by omega)
      have hmin2 : min (entryTimeBound bYes bNo ans q.length) f₂ =
          entryTimeBound bYes bNo ans q.length := Nat.min_eq_left (by omega)
      rw [hmin1] at h1
      rw [hmin2]
      cases htl : (verifyTranscriptEntries
          (fun q wit fl => ey q wit (min fl f₁))
          (fun q wit fl => en q wit (min fl f₁))
          bYes bNo tl (rem₁ - entryTimeBound bYes bNo ans q.length)).1 with
      | none => simp [htl] at h1
      | some b2 =>
        rw [htl] at h1
        have htl2 := ih (Nat.le_trans (Nat.sub_le _ _) hrem₁) (Nat.sub_le_sub_right hrem _)
          (Nat.le_trans (Nat.sub_le _ _) hrem₂) htl
        rw [htl2]
        exact h1
    · simp only [ht1, ↓reduceIte] at h1; cases h1

/-- Universal fuel monotonicity: once `(evalProg O p x w f₁).1 = some b`, increasing fuel
to any `f₂ ≥ f₁` preserves `(evalProg O p x w f₂).1 = some b`. -/
theorem evalProg_mono {O : Word → Bool} {p : OracleProg} {x w : Word} {f₁ f₂ : Nat} {b : Bool}
    (h1 : (evalProg O p x w f₁).1 = some b) (hle : f₁ ≤ f₂) :
    (evalProg O p x w f₂).1 = some b := by
  induction f₁ using Nat.strongRecOn generalizing p x w f₂ b with
  | ind n ih =>
    cases n with
    | zero => rw [evalProg] at h1; cases h1
    | succ k₁ =>
      cases f₂ with
      | zero => omega
      | succ k₂ =>
        have hk : k₁ ≤ k₂ := by omega
        cases p with
        | constB c => rw [evalProg] at h1 ⊢; exact h1
        | notP p' =>
          rw [evalProg] at h1 ⊢
          dsimp only at h1 ⊢
          cases hr : (evalProg O p' x w k₁).1 with
          | none => simp [hr] at h1
          | some b' =>
            rw [hr] at h1
            have hr2 := ih k₁ (Nat.lt_succ_self k₁) hr hk
            rw [hr2]; exact h1
        | maskWitness p' =>
          rw [evalProg] at h1 ⊢
          by_cases hw : w = []
          · rw [ite_pos hw] at h1 ⊢
            exact ih k₁ (Nat.lt_succ_self k₁) h1 hk
          · rw [ite_neg hw] at h1 ⊢; exact h1
        | querySingle =>
          rw [evalProg] at h1 ⊢
          simp only [chargedQuery] at h1 ⊢
          by_cases hq : x.length + 1 ≤ k₁
          · rw [ite_pos hq] at h1
            have hq2 : x.length + 1 ≤ k₂ := by omega
            rw [ite_pos hq2]; exact h1
          · rw [ite_neg hq] at h1; cases h1
        | checkPrefixCode =>
          rw [evalProg] at h1 ⊢
          cases hu : unpairWord x with
          | none => simp only [hu] at h1; exact h1
          | some zp =>
            simp only [hu] at h1
            dsimp only at h1 ⊢
            by_cases hlen : zp.2.length + w.length = codeALen zp.1.length
            · rw [ite_pos hlen] at h1 ⊢
              simp only [chargedQuery] at h1 ⊢
              by_cases hq : (encodeCodeA zp.1 (zp.2 ++ w)).length + 1 ≤ k₁
              · rw [ite_pos hq] at h1
                have hq2 : (encodeCodeA zp.1 (zp.2 ++ w)).length + 1 ≤ k₂ := by omega
                rw [ite_pos hq2]; exact h1
              · rw [ite_neg hq] at h1; cases h1
            · rw [ite_neg hlen] at h1 ⊢; exact h1
        | padAndMaxLex code c_t k_t c_w k_w =>
          rw [evalProg] at h1 ⊢
          dsimp only at h1 ⊢
          set z := padNEXPInstance code c_t k_t c_w k_w x
          set q0 := pairWord z []
          by_cases hq1 : q0.length + 1 ≤ k₁
          · rw [ite_pos hq1] at h1
            have hq2 : q0.length + 1 ≤ k₂ := by omega
            rw [ite_pos hq2]
            by_cases hO : O q0 = true
            · rw [ite_pos hO] at h1 ⊢
              cases hl : (maxLexLoop O z [] (codeALen z.length) (k₁ - (q0.length + 1))).1 with
              | none => simp [hl] at h1
              | some res =>
                rw [hl] at h1
                have hl2 := maxLexLoop_mono hl (Nat.sub_le_sub_right hk _)
                rw [hl2]; exact h1
            · rw [ite_neg hO] at h1 ⊢; exact h1
          · rw [ite_neg hq1] at h1; cases h1
        | padAndKeyCheck code c_t k_t tb =>
          rw [evalProg] at h1 ⊢
          by_cases hw : w.length = keyBLen (padEXPInstance code c_t k_t x).length
          · rw [ite_pos hw] at h1 ⊢
            simp only [chargedQuery] at h1 ⊢
            by_cases hq : (encodeCodeB (padEXPInstance code c_t k_t x) w tb).length + 1 ≤ k₁
            · rw [ite_pos hq] at h1
              have hq2 : (encodeCodeB (padEXPInstance code c_t k_t x) w tb).length + 1 ≤ k₂ := by
                omega
              rw [ite_pos hq2]; exact h1
            · rw [ite_neg hq] at h1; cases h1
          · rw [ite_neg hw] at h1 ⊢; exact h1
        | diagUnaryCheck =>
          rw [evalProg] at h1 ⊢
          by_cases hw : x = List.replicate x.length true ∧ w.length = x.length
          · rw [ite_pos hw] at h1 ⊢
            simp only [chargedQuery] at h1 ⊢
            by_cases hq : (encodeDiagB x.length w).length + 1 ≤ k₁
            · rw [ite_pos hq] at h1
              have hq2 : (encodeDiagB x.length w).length + 1 ≤ k₂ := by omega
              rw [ite_pos hq2]; exact h1
            · rw [ite_neg hq] at h1; cases h1
          · rw [ite_neg hw] at h1 ⊢; exact h1
        | simWithNPOracle p_M p_K c_M k_M c_t k_t c_w k_w =>
          rw [evalProg] at h1 ⊢
          dsimp only at h1 ⊢
          by_cases htM : polyBound c_M k_M x.length ≤ k₁
          · rw [ite_pos htM] at h1
            have htM2 : polyBound c_M k_M x.length ≤ k₂ := by omega
            rw [ite_pos htM2]
            by_cases hbud : polyBound c_M k_M x.length *
                ((allWordsUpTo (polyBound c_w k_w (polyBound c_M k_M x.length))).length *
                  polyBound c_t k_t (polyBound c_M k_M x.length)) ≤ k₁ ∧
                polyBound c_t k_t (polyBound c_M k_M x.length) ≤ k₁
            · rw [ite_pos hbud, Nat.min_eq_left htM] at h1
              have hbud2 : polyBound c_M k_M x.length *
                  ((allWordsUpTo (polyBound c_w k_w (polyBound c_M k_M x.length))).length *
                    polyBound c_t k_t (polyBound c_M k_M x.length)) ≤ k₂ ∧
                  polyBound c_t k_t (polyBound c_M k_M x.length) ≤ k₂ := ⟨by omega, by omega⟩
              rw [ite_pos hbud2, Nat.min_eq_left htM2]
              have hkor :
                  (fun q : Word => if q.length < polyBound c_M k_M x.length then
                    (allWordsUpTo (polyBound c_w k_w q.length)).any fun wit =>
                      (evalProg O p_K q wit (min (polyBound c_t k_t q.length) k₁)).1 == some true
                  else false) =
                  (fun q : Word => if q.length < polyBound c_M k_M x.length then
                    (allWordsUpTo (polyBound c_w k_w q.length)).any fun wit =>
                      (evalProg O p_K q wit (min (polyBound c_t k_t q.length) k₂)).1 == some true
                  else false) := by
                funext q
                by_cases hlt : q.length < polyBound c_M k_M x.length
                · rw [ite_pos hlt, ite_pos hlt]
                  have hle_q : polyBound c_t k_t q.length ≤ polyBound c_t k_t (polyBound c_M k_M x.length) :=
                    polyBound_mono (Nat.le_of_lt hlt)
                  have hm1 : min (polyBound c_t k_t q.length) k₁ = polyBound c_t k_t q.length :=
                    Nat.min_eq_left (by omega)
                  have hm2 : min (polyBound c_t k_t q.length) k₂ = polyBound c_t k_t q.length :=
                    Nat.min_eq_left (by omega)
                  simp only [hm1, hm2]
                · rw [ite_neg hlt, ite_neg hlt]
              rw [← hkor]
              exact h1
            · rw [ite_neg hbud] at h1; cases h1
          · rw [ite_neg htM] at h1; cases h1
        | verifyOracleTranscript p_M p_yes p_no c_M k_M bYes bNo =>
          rw [evalProg] at h1 ⊢
          dsimp only at h1 ⊢
          by_cases htM : polyBound c_M k_M x.length ≤ k₁
          · rw [ite_pos htM, Nat.min_eq_left htM] at h1
            have htM2 : polyBound c_M k_M x.length ≤ k₂ := by omega
            rw [ite_pos htM2, Nat.min_eq_left htM2]
            cases hd : decodeTranscript w with
            | none => simp only [hd] at h1; exact h1
            | some tbl =>
              simp only [hd] at h1
              dsimp only at h1 ⊢
              cases hv : (verifyTranscriptEntries
                  (fun q wit fl => evalProg O p_yes q wit (min fl k₁))
                  (fun q wit fl => evalProg O p_no q wit (min fl k₁))
                  bYes bNo tbl k₁).1 with
              | none => simp [hv] at h1
              | some bv =>
                rw [hv] at h1
                have hv2 := verifyTranscriptEntries_mono (Nat.le_refl k₁) hk (Nat.le_refl k₂) hv
                rw [hv2]
                cases bv with
                | false => exact h1
                | true =>
                  dsimp only at h1 ⊢
                  split_ifs at h1 ⊢ <;> exact h1
          · rw [ite_neg htM] at h1; cases h1
        | detTimeDiag =>
          rw [evalProg] at h1 ⊢
          cases hu : unpairNatWord x with
          | none => simp only [hu] at h1; exact h1
          | some pr =>
            simp only [hu] at h1
            dsimp only at h1 ⊢
            by_cases h2p : polyBound (Nat.unpair pr.1.unpair.2).1 (Nat.unpair pr.1.unpair.2).2 x.length ≤ 2 ^ x.length
            · rw [ite_pos h2p] at h1 ⊢
              by_cases ht1 : polyBound (Nat.unpair pr.1.unpair.2).1 (Nat.unpair pr.1.unpair.2).2 x.length ≤ k₁
              · rw [ite_pos ht1, Nat.min_eq_left ht1] at h1
                have ht2 : polyBound (Nat.unpair pr.1.unpair.2).1 (Nat.unpair pr.1.unpair.2).2 x.length ≤ k₂ := by omega
                rw [ite_pos ht2, Nat.min_eq_left ht2]
                exact h1
              · rw [ite_neg ht1] at h1; cases h1
            · rw [ite_neg h2p] at h1 ⊢; exact h1
        | zakNTimeDiag =>
          rw [evalProg] at h1 ⊢
          dsimp only at h1 ⊢
          by_cases hx : x = List.replicate x.length true
          · rw [ite_pos hx] at h1 ⊢
            cases hf : findZakBlock x.length with
            | none => simp only [hf] at h1; exact h1
            | some idx =>
              simp only [hf] at h1
              rcases hup : unpackNPIdx idx with ⟨e, c_t, k_t, c_w, k_w⟩
              simp only [hup] at h1 ⊢
              by_cases hnb : x.length < zakEnd idx
              · rw [ite_pos hnb] at h1 ⊢
                by_cases hw : w.length ≤ polyBound c_w k_w (x.length + 1)
                · rw [ite_pos hw] at h1 ⊢
                  by_cases ht1 : polyBound c_t k_t (x.length + 1) ≤ k₁
                  · rw [ite_pos ht1, Nat.min_eq_left ht1] at h1
                    have ht2 : polyBound c_t k_t (x.length + 1) ≤ k₂ := by omega
                    rw [ite_pos ht2, Nat.min_eq_left ht2]
                    exact h1
                  · rw [ite_neg ht1] at h1; cases h1
                · rw [ite_neg hw] at h1 ⊢; exact h1
              · rw [ite_neg hnb] at h1 ⊢
                by_cases ht2 : polyBound c_t k_t (zakStart idx) ≤ k₁ ∧
                    (allWordsUpTo (polyBound c_w k_w (zakStart idx))).length *
                      polyBound c_t k_t (zakStart idx) ≤ k₁
                · rw [ite_pos ht2] at h1
                  have ha2' : polyBound c_t k_t (zakStart idx) ≤ k₂ ∧
                      (allWordsUpTo (polyBound c_w k_w (zakStart idx))).length *
                        polyBound c_t k_t (zakStart idx) ≤ k₂ := ⟨by omega, by omega⟩
                  rw [ite_pos ha2']
                  have hmin1 : min (polyBound c_t k_t (zakStart idx)) k₁ =
                      polyBound c_t k_t (zakStart idx) := Nat.min_eq_left ht2.1
                  have hmin2 : min (polyBound c_t k_t (zakStart idx)) k₂ =
                      polyBound c_t k_t (zakStart idx) := Nat.min_eq_left ha2'.1
                  rw [evalAnyWitness_eq_some _ _ _ ht2.2] at h1
                  rw [evalAnyWitness_eq_some _ _ _ ha2'.2]
                  simpa only [hmin1, hmin2] using h1
                · rw [ite_neg ht2] at h1; cases h1
          · rw [ite_neg hx] at h1 ⊢; exact h1
        | runDFA _ _ _ _ _ => rw [evalProg] at h1 ⊢; exact h1

/-- `P^O` is closed under complement. -/
theorem inPRel_compl {O L : Word → Bool} (h : InPRel O L) :
    InPRel O (fun x => !L x) := by
  rcases h with ⟨p, c, k, hp⟩
  refine ⟨.notP p, c + 1, k, fun x => ?_⟩
  have h1 : (evalProg O (.notP p) x [] (polyBound c k x.length + 1)).1 = some (!L x) := by
    simp [evalProg, hp x]
  exact evalProg_mono h1 (polyBound_succ_le c k x.length)

/-- `EXP^O` is closed under complement. -/
theorem inEXPRel_compl {O L : Word → Bool} (h : InEXPRel O L) :
    InEXPRel O (fun x => !L x) := by
  rcases h with ⟨p, c, k, hp⟩
  refine ⟨.notP p, c + 1, k, fun x => ?_⟩
  have h1 : (evalProg O (.notP p) x [] (expBound c k x.length + 1)).1 = some (!L x) := by
    simp [evalProg, hp x]
  exact evalProg_mono h1 (expBound_succ_le c k x.length)

/-- `P^{NP^O}` is closed under complement. -/
theorem inPNPRel_compl {O L : Word → Bool} (h : InPNPRel O L) :
    InPNPRel O (fun x => !L x) := by
  rcases h with ⟨K, hK, hL⟩
  exact ⟨K, hK, inPRel_compl hL⟩

/-- Every `P^O` language lies in `UP^O` (witnessed uniquely by the empty witness `[]`). -/
theorem inPRel_subset_inUPRel {O L : Word → Bool} (h : InPRel O L) : InUPRel O L := by
  rcases h with ⟨p, c, k, hp⟩
  refine ⟨.maskWitness p, c + 1, k, 0, 0, fun x => ⟨?_, ?_⟩⟩
  · constructor
    · intro hL
      refine ⟨[], by simp [polyBound], ?_⟩
      have h1 : (evalProg O (.maskWitness p) x [] (polyBound c k x.length + 1)).1 = some true := by
        simp [evalProg, hp x, hL]
      exact evalProg_mono h1 (polyBound_succ_le c k x.length)
    · rintro ⟨w, _, hw⟩
      have hpos : 0 < polyBound (c + 1) k x.length := polyBound_pos (c + 1) k x.length
      cases hw' : w with
      | nil =>
        subst hw'
        have h1 : (evalProg O (.maskWitness p) x [] (polyBound c k x.length + 1)).1 = some (L x) := by
          simp [evalProg, hp x]
        have h2 := evalProg_mono h1 (polyBound_succ_le c k x.length)
        rw [hw] at h2
        exact (Option.some.inj h2).symm
      | cons b bs =>
        subst hw'
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hm, evalProg_maskWitness] at hw
        simp at hw
  · intro w₁ w₂ _ _ hw₁ hw₂
    have hpos : 0 < polyBound (c + 1) k x.length := polyBound_pos (c + 1) k x.length
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm, evalProg_maskWitness] at hw₁ hw₂
    by_cases h1 : w₁ = [] <;> by_cases h2 : w₂ = []
    · rw [h1, h2]
    · simp [h2] at hw₂
    · simp [h1] at hw₁
    · simp [h1] at hw₁

/-- Every `P^O` language lies in `NP^O`. -/
theorem inPRel_subset_inNPRel {O L : Word → Bool} (h : InPRel O L) : InNPRel O L :=
  inUPRel_subset_inNPRel (inPRel_subset_inUPRel h)

/-- Every `P^O` language lies in `co-NP^O`. -/
theorem inPRel_subset_inCoNPRel {O L : Word → Bool} (h : InPRel O L) : InCoNPRel O L :=
  inPRel_subset_inNPRel (inPRel_compl h)

/-- Every oracle `O` belongs to `P^O` via `OracleProg.querySingle`. -/
theorem oracle_inPRel (O : Word → Bool) : InPRel O O := by
  refine ⟨.querySingle, 2, 1, fun x => ?_⟩
  have h1 : (evalProg O .querySingle x [] (x.length + 1 + 1)).1 = some (O x) := by
    rw [evalProg]; simp [chargedQuery]
  exact evalProg_mono h1 (by unfold polyBound; simp only [Nat.pow_one]; omega)

/-- Every `NP^O` language lies in `P^{NP^O}`. -/
theorem inNPRel_subset_inPNPRel {O L : Word → Bool} (h : InNPRel O L) : InPNPRel O L :=
  ⟨L, h, oracle_inPRel L⟩

/-- Every `co-NP^O` language lies in `P^{NP^O}`. -/
theorem inCoNPRel_subset_inPNPRel {O L : Word → Bool} (h : InCoNPRel O L) : InPNPRel O L := by
  refine ⟨fun x => !L x, h, ?_⟩
  have hq := inPRel_compl (oracle_inPRel (fun x => !L x))
  have heq : (fun x => !!L x) = L := by funext x; simp
  rwa [heq] at hq

/-- Every `P^O` language lies in `EXP^O`. -/
theorem inPRel_subset_inEXPRel {O L : Word → Bool} (h : InPRel O L) : InEXPRel O L := by
  rcases h with ⟨p, c, k, hp⟩
  exact ⟨p, c, k, fun x => evalProg_mono (hp x) (polyBound_le_expBound c k x.length)⟩

/-- Every `EXP^O` language lies in `NEXP^O`. -/
theorem inEXPRel_subset_inNEXPRel {O L : Word → Bool} (h : InEXPRel O L) : InNEXPRel O L := by
  rcases h with ⟨p, c, k, hp⟩
  refine ⟨.maskWitness p, c + 1, k, 0, 0, fun x => ?_⟩
  constructor
  · intro hL
    refine ⟨[], by simp [expBound], ?_⟩
    have h1 : (evalProg O (.maskWitness p) x [] (expBound c k x.length + 1)).1 = some true := by
      simp [evalProg, hp x, hL]
    exact evalProg_mono h1 (expBound_succ_le c k x.length)
  · rintro ⟨w, _, hw⟩
    have hpos : 0 < expBound (c + 1) k x.length := by unfold expBound; exact Nat.two_pow_pos _
    cases hw' : w with
    | nil =>
      subst hw'
      have h1 : (evalProg O (.maskWitness p) x [] (expBound c k x.length + 1)).1 = some (L x) := by
        simp [evalProg, hp x]
      have h2 := evalProg_mono h1 (expBound_succ_le c k x.length)
      rw [hw] at h2
      exact (Option.some.inj h2).symm
    | cons b bs =>
      subst hw'
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      rw [hm, evalProg_maskWitness] at hw
      simp at hw

/-- Helper: polynomial composition bound `(a * (n + 1)^k + 2)^d ≤ C * (n + 1)^(k * d)`. -/
theorem polyBound_comp_le (c₁ k₁ c₂ k₂ n : Nat) :
    polyBound c₂ k₂ (polyBound c₁ k₁ n) ≤
      polyBound (c₂ * (c₁ + 2) ^ k₂) (k₁ * k₂) n := by
  unfold polyBound
  have hpos : 1 ≤ (n + 1) ^ k₁ := Nat.one_le_pow k₁ (n + 1) (Nat.succ_pos n)
  have h1 : c₁ * (n + 1) ^ k₁ + 1 + 1 ≤ (c₁ + 2) * (n + 1) ^ k₁ := by
    rw [Nat.add_mul]
    omega
  have h2 : (c₁ * (n + 1) ^ k₁ + 1 + 1) ^ k₂ ≤ ((c₁ + 2) * (n + 1) ^ k₁) ^ k₂ :=
    Nat.pow_le_pow_left h1 k₂
  rw [Nat.mul_pow, ← Nat.pow_mul] at h2
  have h3 : c₂ * (c₁ * (n + 1) ^ k₁ + 1 + 1) ^ k₂ ≤
      c₂ * ((c₁ + 2) ^ k₂ * (n + 1) ^ (k₁ * k₂)) := Nat.mul_le_mul_left c₂ h2
  rw [← Nat.mul_assoc] at h3
  omega

/-- Helper: product of two `polyBound`s is bounded by a single `polyBound`. -/
theorem polyBound_mul_le (c₁ k₁ c₂ k₂ n : Nat) :
    polyBound c₁ k₁ n * polyBound c₂ k₂ n ≤
      polyBound ((c₁ + 1) * (c₂ + 1)) (k₁ + k₂) n := by
  unfold polyBound
  have h1 : c₁ * (n + 1) ^ k₁ + 1 ≤ (c₁ + 1) * (n + 1) ^ k₁ := by
    have hp : 1 ≤ (n + 1) ^ k₁ := Nat.one_le_pow k₁ (n + 1) (Nat.succ_pos n)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2 : c₂ * (n + 1) ^ k₂ + 1 ≤ (c₂ + 1) * (n + 1) ^ k₂ := by
    have hp : 1 ≤ (n + 1) ^ k₂ := Nat.one_le_pow k₂ (n + 1) (Nat.succ_pos n)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h3 := Nat.mul_le_mul h1 h2
  have h4 : (c₁ + 1) * (n + 1) ^ k₁ * ((c₂ + 1) * (n + 1) ^ k₂) =
      (c₁ + 1) * (c₂ + 1) * (n + 1) ^ (k₁ + k₂) := by
    rw [Nat.pow_add]; ring
  omega

/-- Every `P^{NP^O}` language lies in `EXP^O` via `OracleProg.simWithNPOracle`. -/
theorem inPNPRel_subset_inEXPRel {O L : Word → Bool} (h : InPNPRel O L) : InEXPRel O L := by
  rcases h with ⟨K, ⟨p_K, c_t, k_t, c_w, k_w, hK⟩, ⟨p_M, c_M, k_M, hM⟩⟩
  let C_w := c_w * (c_M + 2) ^ k_w
  let K_w := k_M * k_w
  let C_t := c_t * (c_M + 2) ^ k_t
  let K_t := k_M * k_t
  let C_exp := c_M + C_w + C_t + 6
  let K_exp := max (max k_M K_w) K_t
  refine ⟨.simWithNPOracle p_M p_K c_M k_M c_t k_t c_w k_w, C_exp, K_exp, fun x => ?_⟩
  set n := x.length
  set tM := polyBound c_M k_M n
  set maxKFuel := polyBound c_t k_t tM
  set maxKWit := polyBound c_w k_w tM
  set perQ := (allWordsUpTo maxKWit).length * maxKFuel
  have hE_pos : 0 < expBound C_exp K_exp n := by unfold expBound; exact Nat.two_pow_pos _
  set f := expBound C_exp K_exp n - 1
  have hf_succ : expBound C_exp K_exp n = f + 1 := by omega
  have htM_le : tM ≤ (c_M + 1) * (n + 1) ^ K_exp := by
    unfold tM polyBound
    have hp1 : (n + 1) ^ k_M ≤ (n + 1) ^ K_exp :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hp2 : 1 ≤ (n + 1) ^ K_exp := Nat.one_le_pow K_exp (n + 1) (Nat.succ_pos n)
    have hm : c_M * (n + 1) ^ k_M ≤ c_M * (n + 1) ^ K_exp := Nat.mul_le_mul_left c_M hp1
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hmaxW_le : maxKWit ≤ (C_w + 1) * (n + 1) ^ K_exp := by
    have hc : maxKWit ≤ polyBound C_w K_w n := polyBound_comp_le c_M k_M c_w k_w n
    unfold polyBound at hc
    have hp1 : (n + 1) ^ K_w ≤ (n + 1) ^ K_exp :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hp2 : 1 ≤ (n + 1) ^ K_exp := Nat.one_le_pow K_exp (n + 1) (Nat.succ_pos n)
    have hm : C_w * (n + 1) ^ K_w ≤ C_w * (n + 1) ^ K_exp := Nat.mul_le_mul_left C_w hp1
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hmaxT_le : maxKFuel ≤ (C_t + 1) * (n + 1) ^ K_exp := by
    have hc : maxKFuel ≤ polyBound C_t K_t n := polyBound_comp_le c_M k_M c_t k_t n
    unfold polyBound at hc
    have hp1 : (n + 1) ^ K_t ≤ (n + 1) ^ K_exp :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
    have hp2 : 1 ≤ (n + 1) ^ K_exp := Nat.one_le_pow K_exp (n + 1) (Nat.succ_pos n)
    have hm : C_t * (n + 1) ^ K_t ≤ C_t * (n + 1) ^ K_exp := Nat.mul_le_mul_left C_t hp1
    rw [Nat.add_mul, Nat.one_mul]; omega
  have htM_pow : tM ≤ 2 ^ ((c_M + 1) * (n + 1) ^ K_exp) :=
    le_trans htM_le (id_le_two_pow _)
  have hmaxT_pow : maxKFuel ≤ 2 ^ ((C_t + 1) * (n + 1) ^ K_exp) :=
    le_trans hmaxT_le (id_le_two_pow _)
  have hall_pow : (allWordsUpTo maxKWit).length ≤ 2 ^ ((C_w + 1) * (n + 1) ^ K_exp + 1) := by
    have hlt := allWordsUpTo_length_lt maxKWit
    have hp := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (Nat.add_le_add_right hmaxW_le 1)
    omega
  have hprod_le : tM * perQ ≤ 2 ^ (C_exp * (n + 1) ^ K_exp + 1) := by
    have h1 : tM * ((allWordsUpTo maxKWit).length * maxKFuel) ≤
        2 ^ ((c_M + 1) * (n + 1) ^ K_exp) *
          (2 ^ ((C_w + 1) * (n + 1) ^ K_exp + 1) * 2 ^ ((C_t + 1) * (n + 1) ^ K_exp)) :=
      Nat.mul_le_mul htM_pow (Nat.mul_le_mul hall_pow hmaxT_pow)
    rw [← Nat.pow_add, ← Nat.pow_add] at h1
    have hexp : (c_M + 1) * (n + 1) ^ K_exp + ((C_w + 1) * (n + 1) ^ K_exp + 1 +
        (C_t + 1) * (n + 1) ^ K_exp) ≤ C_exp * (n + 1) ^ K_exp + 1 := by
      have hp : 1 ≤ (n + 1) ^ K_exp := Nat.one_le_pow K_exp (n + 1) (Nat.succ_pos n)
      have hsum : (c_M + 1) * (n + 1) ^ K_exp + (C_w + 1) * (n + 1) ^ K_exp +
          (C_t + 1) * (n + 1) ^ K_exp = (c_M + C_w + C_t + 3) * (n + 1) ^ K_exp := by ring
      have hleC : (c_M + C_w + C_t + 3) * (n + 1) ^ K_exp ≤ C_exp * (n + 1) ^ K_exp :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    exact le_trans h1 (Nat.pow_le_pow_right (by omega) hexp)
  have hf_ge : 2 ^ (C_exp * (n + 1) ^ K_exp + 1) ≤ f := by
    unfold f expBound
    have hpow : 2 ^ (C_exp * (n + 1) ^ K_exp + 2) = 2 * 2 ^ (C_exp * (n + 1) ^ K_exp + 1) := by
      rw [Nat.pow_succ]; ring
    have hpos : 1 ≤ 2 ^ (C_exp * (n + 1) ^ K_exp + 1) := Nat.one_le_two_pow
    omega
  have htM_f : tM ≤ f := by
    have h1 : 1 ≤ (allWordsUpTo maxKWit).length := by
      have hmem : [] ∈ allWordsUpTo maxKWit := mem_allWordsUpTo.mpr (Nat.zero_le _)
      exact List.length_pos_of_mem hmem
    have h2 : 1 ≤ maxKFuel := polyBound_pos c_t k_t tM
    have h3 : 1 ≤ perQ := Nat.mul_pos h1 h2
    have h4 : tM ≤ tM * perQ := Nat.le_mul_of_pos_right tM h3
    omega
  have hmaxT_f : maxKFuel ≤ f := by
    have h1 : 1 ≤ (allWordsUpTo maxKWit).length := by
      have hmem : [] ∈ allWordsUpTo maxKWit := mem_allWordsUpTo.mpr (Nat.zero_le _)
      exact List.length_pos_of_mem hmem
    have h2 : 1 ≤ tM := polyBound_pos c_M k_M n
    have h3 : maxKFuel ≤ perQ := Nat.le_mul_of_pos_left maxKFuel h1
    have h4 : perQ ≤ tM * perQ := Nat.le_mul_of_pos_left perQ h2
    omega
  have hbud_f : tM * perQ ≤ f ∧ maxKFuel ≤ f := ⟨le_trans hprod_le hf_ge, hmaxT_f⟩
  rw [hf_succ, evalProg]
  dsimp only
  rw [ite_pos htM_f, ite_pos hbud_f, Nat.min_eq_left htM_f]
  set kOracle : Word → Bool := fun q =>
    if q.length < tM then
      (allWordsUpTo (polyBound c_w k_w q.length)).any fun wit =>
        (evalProg O p_K q wit (min (polyBound c_t k_t q.length) f)).1 == some true
    else false
  have hagree : ∀ q ∈ (evalProg K p_M x [] tM).2, K q = kOracle q := by
    intro q hq
    have hlt : q.length < tM := evalProg_query_word_length_lt K p_M x [] tM q hq
    have htq_le : polyBound c_t k_t q.length ≤ f :=
      le_trans (polyBound_mono (Nat.le_of_lt hlt)) hmaxT_f
    simp only [kOracle, hlt, ↓reduceIte, Nat.min_eq_left htq_le]
    refine Bool.eq_iff_iff.mpr ?_
    rw [hK q]
    simp only [List.any_eq_true, beq_iff_eq, mem_allWordsUpTo]
  have hrun := evalProg_congr hagree
  dsimp only
  rw [← hrun]
  exact hM x

/-- Every `NP^O` language lies in `NEXP^O`. -/
theorem inNPRel_subset_inNEXPRel {O L : Word → Bool} (h : InNPRel O L) : InNEXPRel O L :=
  inEXPRel_subset_inNEXPRel (inPNPRel_subset_inEXPRel (inNPRel_subset_inPNPRel h))

/-- Helper: `verifyTranscriptEntries` returns `some true` iff every entry is valid. -/
theorem verifyTranscriptEntries_eq_some_true_iff
    {ey en : Word → Word → Nat → Option Bool × List Word}
    {bYes bNo : NPBound} {tbl : List (Word × Bool × Word)} {rem : Nat}
    (hrem : (tbl.map fun e => entryTimeBound bYes bNo e.2.1 e.1.length).sum ≤ rem) :
    (verifyTranscriptEntries ey en bYes bNo tbl rem).1 = some true ↔
      ∀ e ∈ tbl,
        e.2.2.length ≤ entryWitBound bYes bNo e.2.1 e.1.length ∧
        (if e.2.1 then ey e.1 e.2.2 (entryTimeBound bYes bNo e.2.1 e.1.length)
         else en e.1 e.2.2 (entryTimeBound bYes bNo e.2.1 e.1.length)).1 = some true := by
  induction tbl generalizing rem with
  | nil => simp [verifyTranscriptEntries]
  | cons hd tl ih =>
    rcases hd with ⟨q, ans, wit⟩
    simp only [List.map_cons, List.sum_cons] at hrem
    have ht : entryTimeBound bYes bNo ans q.length ≤ rem := by omega
    have htl : (tl.map fun e => entryTimeBound bYes bNo e.2.1 e.1.length).sum ≤
        rem - entryTimeBound bYes bNo ans q.length := by omega
    simp only [verifyTranscriptEntries, ht, ↓reduceIte]
    have ihe := ih htl
    cases htl_res : (verifyTranscriptEntries ey en bYes bNo tl
        (rem - entryTimeBound bYes bNo ans q.length)).1 with
    | none =>
      have : ¬ ∀ e ∈ tl, e.2.2.length ≤ entryWitBound bYes bNo e.2.1 e.1.length ∧
          (if e.2.1 then ey e.1 e.2.2 (entryTimeBound bYes bNo e.2.1 e.1.length)
           else en e.1 e.2.2 (entryTimeBound bYes bNo e.2.1 e.1.length)).1 = some true := by
        intro hall
        have := ihe.mpr hall
        rw [htl_res] at this
        cases this
      simp only [Option.map_none, reduceCtorEq, false_iff]
      intro hall
      exact this (fun e he => hall e (by simp [he]))
    | some b2 =>
      rw [htl_res] at ihe
      simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      constructor
      · rintro ⟨⟨hw, hacc⟩, hb2⟩ e he
        simp only [List.mem_cons] at he
        rcases he with rfl | hmem
        · exact ⟨hw, hacc⟩
        · exact ihe.mp (congrArg some hb2) e hmem
      · intro hall
        have h0 := hall (q, ans, wit) (by simp)
        have hrest : some b2 = some true := ihe.mpr (fun e he => hall e (by simp [he]))
        exact ⟨h0, Option.some.inj hrest⟩

/-- Helper: every element of a `List Nat` is at most its `sum`. -/
private theorem list_nat_le_sum_of_mem {a : Nat} {xs : List Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons b tl ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Soundness of `verifyTranscriptEntries`: whenever it returns `some true`, every entry in `tbl`
has a valid witness accepted by `ey` (if `ans = true`) or `en` (if `ans = false`). -/
theorem verifyTranscriptEntries_sound
    {ey en : Word → Word → Nat → Option Bool × List Word}
    {bYes bNo : NPBound} {tbl : List (Word × Bool × Word)} {rem : Nat}
    (h : (verifyTranscriptEntries ey en bYes bNo tbl rem).1 = some true) :
    ∀ e ∈ tbl,
      entryTimeBound bYes bNo e.2.1 e.1.length ≤ rem ∧
      e.2.2.length ≤ entryWitBound bYes bNo e.2.1 e.1.length ∧
      (if e.2.1 then ey e.1 e.2.2 (entryTimeBound bYes bNo e.2.1 e.1.length)
       else en e.1 e.2.2 (entryTimeBound bYes bNo e.2.1 e.1.length)).1 = some true := by
  induction tbl generalizing rem with
  | nil => intro e he; cases he
  | cons hd tl ih =>
    rcases hd with ⟨q, ans, wit⟩
    simp only [verifyTranscriptEntries] at h
    by_cases ht : entryTimeBound bYes bNo ans q.length ≤ rem
    · rw [ite_pos ht] at h
      cases htl : (verifyTranscriptEntries ey en bYes bNo tl
          (rem - entryTimeBound bYes bNo ans q.length)).1 with
      | none => simp [htl] at h
      | some b2 =>
        rw [htl] at h
        simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq,
          beq_iff_eq] at h
        rcases h with ⟨⟨hw, hacc⟩, rfl⟩
        intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | hmem
        · exact ⟨ht, hw, hacc⟩
        · have hsub := ih htl e hmem
          exact ⟨by omega, hsub.2.1, hsub.2.2⟩
    · rw [ite_neg ht] at h; cases h

/-- Crucial collapse lemma for all oracles `O`: if `NP^O = co-NP^O`, then `P^{NP^O} = NP^O`.
Used in File 2 to deduce `NP^A ≠ co-NP^A` immediately from `NEXP^A = P^{NP^A}` and `NP^A ⊊ NEXP^A`. -/
theorem inNPRel_eq_inCoNPRel_imp_inPNPRel_eq_inNPRel {O : Word → Bool}
    (hEq : InNPRel O = InCoNPRel O) :
    InPNPRel O = InNPRel O := by
  funext L
  apply propext
  refine ⟨?_, inNPRel_subset_inPNPRel⟩
  rintro ⟨K, hK_np, ⟨p_M, c_M, k_M, hM⟩⟩
  have hK_conp : InCoNPRel O K := by
    have := congrFun hEq K
    exact this.mp hK_np
  rcases hK_np with ⟨p_yes, cy_t, ky_t, cy_w, ky_w, hyes⟩
  rcases hK_conp with ⟨p_no, cn_t, kn_t, cn_w, kn_w, hno⟩
  let bYes : NPBound := ⟨cy_t, ky_t, cy_w, ky_w⟩
  let bNo : NPBound := ⟨cn_t, kn_t, cn_w, kn_w⟩
  let c_t := cy_t + cn_t
  let k_t := max ky_t kn_t
  let c_w := cy_w + cn_w
  let k_w := max ky_w kn_w
  have hentry_t_le : ∀ ans m, entryTimeBound bYes bNo ans m ≤ polyBound c_t k_t m := fun ans m => by
    cases ans with
    | true =>
      change polyBound cy_t ky_t m ≤ polyBound c_t k_t m
      unfold polyBound
      have hp : (m + 1) ^ ky_t ≤ (m + 1) ^ k_t := Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left _ _)
      have hm : cy_t * (m + 1) ^ ky_t ≤ c_t * (m + 1) ^ k_t :=
        Nat.mul_le_mul (Nat.le_add_right cy_t cn_t) hp
      omega
    | false =>
      change polyBound cn_t kn_t m ≤ polyBound c_t k_t m
      unfold polyBound
      have hp : (m + 1) ^ kn_t ≤ (m + 1) ^ k_t := Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_right _ _)
      have hm : cn_t * (m + 1) ^ kn_t ≤ c_t * (m + 1) ^ k_t :=
        Nat.mul_le_mul (Nat.le_add_left cn_t cy_t) hp
      omega
  have hentry_w_le : ∀ ans m, entryWitBound bYes bNo ans m ≤ polyBound c_w k_w m := fun ans m => by
    cases ans with
    | true =>
      change polyBound cy_w ky_w m ≤ polyBound c_w k_w m
      unfold polyBound
      have hp : (m + 1) ^ ky_w ≤ (m + 1) ^ k_w := Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_left _ _)
      have hm : cy_w * (m + 1) ^ ky_w ≤ c_w * (m + 1) ^ k_w :=
        Nat.mul_le_mul (Nat.le_add_right cy_w cn_w) hp
      omega
    | false =>
      change polyBound cn_w kn_w m ≤ polyBound c_w k_w m
      unfold polyBound
      have hp : (m + 1) ^ kn_w ≤ (m + 1) ^ k_w := Nat.pow_le_pow_right (Nat.succ_pos m) (le_max_right _ _)
      have hm : cn_w * (m + 1) ^ kn_w ≤ c_w * (m + 1) ^ k_w :=
        Nat.mul_le_mul (Nat.le_add_left cn_w cy_w) hp
      omega
  let C_t1 := c_t * (c_M + 2) ^ k_t
  let K_t1 := k_M * k_t
  let C_w1 := c_w * (c_M + 2) ^ k_w
  let K_w1 := k_M * k_w
  let C_tot_t := (c_M + 1) * (C_t1 + 1) + c_M + 4
  let K_tot_t := k_M + K_t1
  let C_tot_w := (c_M + 1) * (2 * (c_M + 1) + 2 * (C_w1 + 1) + 6) + 2
  let K_tot_w := k_M + max k_M K_w1
  refine ⟨.verifyOracleTranscript p_M p_yes p_no c_M k_M bYes bNo,
    C_tot_t, K_tot_t, C_tot_w, K_tot_w, fun x => ?_⟩
  set n := x.length
  set tM := polyBound c_M k_M n
  set fuelTot := polyBound C_tot_t K_tot_t n
  have hfuel_pos : 0 < fuelTot := polyBound_pos C_tot_t K_tot_t n
  set f := fuelTot - 1
  have hf_succ : fuelTot = f + 1 := by omega
  have htM_le_f : tM ≤ f := by
    unfold f fuelTot tM polyBound
    have hp : (n + 1) ^ k_M ≤ (n + 1) ^ K_tot_t :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_right _ _)
    have hp1 : 1 ≤ (n + 1) ^ K_tot_t := Nat.one_le_pow K_tot_t (n + 1) (Nat.succ_pos n)
    have hm : c_M * (n + 1) ^ k_M ≤ c_M * (n + 1) ^ K_tot_t := Nat.mul_le_mul_left c_M hp
    have hmul : C_tot_t * (n + 1) ^ K_tot_t =
        ((c_M + 1) * (C_t1 + 1) + c_M + 4) * (n + 1) ^ K_tot_t := rfl
    rw [hmul, Nat.add_mul, Nat.add_mul]
    omega
  constructor
  · intro hL
    let qs := (evalProg K p_M x [] tM).2
    have hqs_len : qs.length ≤ tM := evalProg_queries_length_le K p_M x [] tM
    have hqs_word : ∀ q ∈ qs, q.length < tM := evalProg_query_word_length_lt K p_M x [] tM
    have hwit_exists : ∀ q : Word, ∃ wit : Word,
        wit.length ≤ entryWitBound bYes bNo (K q) q.length ∧
        (if K q then evalProg O p_yes q wit (entryTimeBound bYes bNo (K q) q.length)
         else evalProg O p_no q wit (entryTimeBound bYes bNo (K q) q.length)).1 = some true := by
      intro q
      cases hKq : K q with
      | true =>
        obtain ⟨wit, hwl, hacc⟩ := (hyes q).mp hKq
        exact ⟨wit, hwl, hacc⟩
      | false =>
        have hnot : (!K q) = true := by simp [hKq]
        obtain ⟨wit, hwl, hacc⟩ := (hno q).mp hnot
        exact ⟨wit, hwl, hacc⟩
    choose witFn hwit_spec using hwit_exists
    let tbl : List (Word × Bool × Word) := qs.map fun q => (q, K q, witFn q)
    let w := encodeTranscript tbl
    have htbl_len : tbl.length ≤ tM := by simpa [tbl] using hqs_len
    have hw_len : w.length ≤ polyBound C_tot_w K_tot_w n := by
      have hqMax : ∀ e ∈ tbl, e.1.length ≤ tM := by
        intro e he
        simp only [tbl, List.mem_map] at he
        rcases he with ⟨q, hq, rfl⟩
        exact Nat.le_of_lt (hqs_word q hq)
      have hwMax : ∀ e ∈ tbl, e.2.2.length ≤ polyBound C_w1 K_w1 n := by
        intro e he
        simp only [tbl, List.mem_map] at he
        rcases he with ⟨q, hq, rfl⟩
        exact le_trans (le_trans (hwit_spec q).1 (hentry_w_le (K q) q.length))
          (le_trans (polyBound_mono (Nat.le_of_lt (hqs_word q hq))) (polyBound_comp_le c_M k_M c_w k_w n))
      have hlen_enc := encodeTranscript_length_le tbl tM (polyBound C_w1 K_w1 n) hqMax hwMax
      have h1 : tM ≤ (c_M + 1) * (n + 1) ^ max k_M K_w1 := by
        unfold tM polyBound
        have hp : (n + 1) ^ k_M ≤ (n + 1) ^ max k_M K_w1 :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
        have hp1 : 1 ≤ (n + 1) ^ max k_M K_w1 := Nat.one_le_pow _ (n + 1) (Nat.succ_pos n)
        have hm := Nat.mul_le_mul_left c_M hp
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : polyBound C_w1 K_w1 n ≤ (C_w1 + 1) * (n + 1) ^ max k_M K_w1 := by
        unfold polyBound
        have hp : (n + 1) ^ K_w1 ≤ (n + 1) ^ max k_M K_w1 :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
        have hp1 : 1 ≤ (n + 1) ^ max k_M K_w1 := Nat.one_le_pow _ (n + 1) (Nat.succ_pos n)
        have hm := Nat.mul_le_mul_left C_w1 hp
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h3 : 2 * tM + 2 * polyBound C_w1 K_w1 n + 4 ≤
          (2 * (c_M + 1) + 2 * (C_w1 + 1) + 6) * (n + 1) ^ max k_M K_w1 := by
        have hp1 : 1 ≤ (n + 1) ^ max k_M K_w1 := Nat.one_le_pow _ (n + 1) (Nat.succ_pos n)
        have hmul : (2 * (c_M + 1) + 2 * (C_w1 + 1) + 6) * (n + 1) ^ max k_M K_w1 =
            2 * ((c_M + 1) * (n + 1) ^ max k_M K_w1) +
            2 * ((C_w1 + 1) * (n + 1) ^ max k_M K_w1) + 6 * (n + 1) ^ max k_M K_w1 := by ring
        omega
      have htM_b : tM ≤ (c_M + 1) * (n + 1) ^ k_M := by
        unfold tM polyBound
        have hp1 : 1 ≤ (n + 1) ^ k_M := Nat.one_le_pow _ (n + 1) (Nat.succ_pos n)
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hprod : tbl.length * (2 * tM + 2 * polyBound C_w1 K_w1 n + 4) ≤
          (c_M + 1) * (2 * (c_M + 1) + 2 * (C_w1 + 1) + 6) * (n + 1) ^ K_tot_w := by
        have hm := Nat.mul_le_mul (le_trans htbl_len htM_b) h3
        have hpow : (c_M + 1) * (n + 1) ^ k_M *
            ((2 * (c_M + 1) + 2 * (C_w1 + 1) + 6) * (n + 1) ^ max k_M K_w1) =
            (c_M + 1) * (2 * (c_M + 1) + 2 * (C_w1 + 1) + 6) * (n + 1) ^ K_tot_w := by
          unfold K_tot_w; rw [Nat.pow_add]; ring
        rwa [hpow] at hm
      unfold polyBound C_tot_w
      have hp1 : 1 ≤ (n + 1) ^ K_tot_w := Nat.one_le_pow _ (n + 1) (Nat.succ_pos n)
      have hadd : ((c_M + 1) * (2 * (c_M + 1) + 2 * (C_w1 + 1) + 6) + 2) * (n + 1) ^ K_tot_w =
          (c_M + 1) * (2 * (c_M + 1) + 2 * (C_w1 + 1) + 6) * (n + 1) ^ K_tot_w +
            2 * (n + 1) ^ K_tot_w := Nat.add_mul _ _ _
      exact le_trans hlen_enc (by omega)
    refine ⟨w, hw_len, ?_⟩
    rw [hf_succ, evalProg]
    dsimp only
    rw [ite_pos htM_le_f, Nat.min_eq_left htM_le_f]
    simp only [w, decodeTranscript_encodeTranscript]
    have hsum_le : (tbl.map fun e => entryTimeBound bYes bNo e.2.1 e.1.length).sum ≤ f := by
      have heach : ∀ e ∈ tbl, entryTimeBound bYes bNo e.2.1 e.1.length ≤ polyBound C_t1 K_t1 n := by
        intro e he
        simp only [tbl, List.mem_map] at he
        rcases he with ⟨q, hq, rfl⟩
        exact le_trans (hentry_t_le (K q) q.length)
          (le_trans (polyBound_mono (Nat.le_of_lt (hqs_word q hq))) (polyBound_comp_le c_M k_M c_t k_t n))
      have hsum_bd : (tbl.map fun e => entryTimeBound bYes bNo e.2.1 e.1.length).sum ≤
          tbl.length * polyBound C_t1 K_t1 n := by
        have hgen : ∀ (L : List (Word × Bool × Word)),
            (∀ e ∈ L, entryTimeBound bYes bNo e.2.1 e.1.length ≤ polyBound C_t1 K_t1 n) →
            (L.map fun e => entryTimeBound bYes bNo e.2.1 e.1.length).sum ≤
              L.length * polyBound C_t1 K_t1 n := by
          intro L
          induction L with
          | nil => intro _; simp
          | cons a tl ih =>
            intro hL'
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h0 := hL' a (List.mem_cons_self ..)
            have h1 := ih (fun e he => hL' e (List.mem_cons_of_mem _ he))
            rw [Nat.add_mul, Nat.one_mul]
            omega
        exact hgen tbl heach
      have hprod : tbl.length * polyBound C_t1 K_t1 n ≤
          polyBound ((c_M + 1) * (C_t1 + 1)) (k_M + K_t1) n :=
        le_trans (Nat.mul_le_mul_right _ htbl_len) (polyBound_mul_le c_M k_M C_t1 K_t1 n)
      have hle_f : polyBound ((c_M + 1) * (C_t1 + 1)) (k_M + K_t1) n ≤ f := by
        unfold f fuelTot polyBound C_tot_t K_tot_t
        have hp1 : 1 ≤ (n + 1) ^ (k_M + K_t1) := Nat.one_le_pow _ (n + 1) (Nat.succ_pos n)
        have hmul : ((c_M + 1) * (C_t1 + 1) + c_M + 4) * (n + 1) ^ (k_M + K_t1) =
            (c_M + 1) * (C_t1 + 1) * (n + 1) ^ (k_M + K_t1) + (c_M + 4) * (n + 1) ^ (k_M + K_t1) := by
          ring
        have hge : 4 ≤ (c_M + 4) * (n + 1) ^ (k_M + K_t1) :=
          Nat.le_trans (by omega : 4 ≤ c_M + 4) (Nat.le_mul_of_pos_right _ hp1)
        omega
      exact le_trans hsum_bd (le_trans hprod hle_f)
    have hvt : (verifyTranscriptEntries
        (fun q wit fl => evalProg O p_yes q wit (min fl f))
        (fun q wit fl => evalProg O p_no q wit (min fl f))
        bYes bNo tbl f).1 = some true := by
      rw [verifyTranscriptEntries_eq_some_true_iff hsum_le]
      intro e he
      simp only [tbl, List.mem_map] at he
      rcases he with ⟨q, hq, rfl⟩
      have hq_t : entryTimeBound bYes bNo (K q) q.length ≤ f := by
        have hmem_sum : entryTimeBound bYes bNo (K q) q.length ≤
            (tbl.map fun e => entryTimeBound bYes bNo e.2.1 e.1.length).sum :=
          list_nat_le_sum_of_mem (List.mem_map.mpr ⟨(q, K q, witFn q),
            List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩)
        omega
      refine ⟨(hwit_spec q).1, ?_⟩
      simp only [Nat.min_eq_left hq_t]
      exact (hwit_spec q).2
    rw [hvt]
    have hlookup : ∀ q ∈ qs, K q = lookupTranscript tbl q := by
      intro q hq
      unfold lookupTranscript
      have hmem : (q, K q, witFn q) ∈ tbl := List.mem_map.mpr ⟨q, hq, rfl⟩
      cases hfnd : tbl.find? (fun p => p.1 == q) with
      | none =>
        have hnone := List.find?_eq_none.mp hfnd (q, K q, witFn q) hmem
        simp at hnone
      | some e =>
        have he_mem := List.mem_of_find?_eq_some hfnd
        have he_eq := List.find?_some hfnd
        simp only [beq_iff_eq] at he_eq
        simp only [tbl, List.mem_map] at he_mem
        rcases he_mem with ⟨q', _, rfl⟩
        simp only at he_eq
        subst he_eq
        rfl
    have hrun := evalProg_congr hlookup
    have hcov : ((evalProg (lookupTranscript tbl) p_M x [] tM).2.all
        fun q => (tbl.find? fun e => e.1 == q).isSome) = true := by
      rw [← hrun, List.all_eq_true]
      intro q hq
      have hmem : (q, K q, witFn q) ∈ tbl := List.mem_map.mpr ⟨q, hq, rfl⟩
      cases hfnd : tbl.find? (fun e => e.1 == q) with
      | none =>
        have hnone := List.find?_eq_none.mp hfnd (q, K q, witFn q) hmem
        simp at hnone
      | some _ => rfl
    dsimp only
    rw [ite_pos hcov]
    dsimp only
    rw [← hrun, hM x, hL]
  · rintro ⟨w, _, hacc⟩
    rw [hf_succ, evalProg] at hacc
    dsimp only at hacc
    rw [ite_pos htM_le_f, Nat.min_eq_left htM_le_f] at hacc
    cases hd : decodeTranscript w with
    | none => simp only [hd] at hacc; simp at hacc
    | some tbl =>
      simp only [hd] at hacc
      cases hv : (verifyTranscriptEntries
          (fun q wit fl => evalProg O p_yes q wit (min fl f))
          (fun q wit fl => evalProg O p_no q wit (min fl f))
          bYes bNo tbl f).1 with
      | none => simp only [hv] at hacc; cases hacc
      | some bv =>
        cases bv with
        | false => simp only [hv] at hacc; simp at hacc
        | true =>
          simp only [hv] at hacc
          by_cases hcov : ((evalProg (lookupTranscript tbl) p_M x [] tM).2.all
              fun q => (tbl.find? fun e => e.1 == q).isSome) = true
          · rw [ite_pos hcov] at hacc
            have hsound := verifyTranscriptEntries_sound hv
            have hagree : ∀ q ∈ (evalProg (lookupTranscript tbl) p_M x [] tM).2,
                lookupTranscript tbl q = K q := by
              intro q hq
              rw [List.all_eq_true] at hcov
              have his := hcov q hq
              unfold lookupTranscript
              cases hfnd : tbl.find? (fun e => e.1 == q) with
              | none => simp [hfnd] at his
              | some e =>
                have he_mem := List.mem_of_find?_eq_some hfnd
                have he_eq := List.find?_some hfnd
                simp only [beq_iff_eq] at he_eq
                rcases e with ⟨q', ans, wit⟩
                simp only at he_eq
                subst he_eq
                obtain ⟨hle_f, hw_le, hcheck⟩ := hsound (q', ans, wit) he_mem
                simp only [Nat.min_eq_left hle_f] at hcheck
                cases ans with
                | true =>
                  have hKq : K q' = true := (hyes q').mpr ⟨wit, hw_le, hcheck⟩
                  exact hKq.symm
                | false =>
                  have hnotK : (!K q') = true := (hno q').mpr ⟨wit, hw_le, hcheck⟩
                  have hKq : K q' = false := by cases h : K q' <;> simp [h] at hnotK ⊢
                  exact hKq.symm
            have hrun := evalProg_congr hagree
            dsimp only at hacc
            rw [hrun, hM x] at hacc
            exact Option.some.inj hacc
          · rw [ite_neg hcov] at hacc; simp at hacc

/-! ## Section 6: Unconditional Relativized Time-Hierarchy Floors (`P^O ⊊ EXP^O`, `NP^O ⊊ NEXP^O`) -/

/-- Clocked universal diagonal language separating `P^O` from `EXP^O` for arbitrary oracle `O`. -/
def diagEXP (O : Word → Bool) (x : Word) : Bool :=
  match unpairNatWord x with
  | none => false
  | some (idx, _) =>
    let p1 := Nat.unpair idx
    let p2 := Nat.unpair p1.2
    let t := polyBound p2.1 p2.2 x.length
    if t ≤ 2 ^ x.length then
      match (evalProg O (decodeProg p1.1) x [] t).1 with
      | some b => !b
      | none => true
    else
      false

/-- `diagEXP O` lies in `InEXPRel O` for every oracle `O`. -/
theorem diagEXP_inEXPRel (O : Word → Bool) : InEXPRel O (diagEXP O) := by
  refine ⟨.detTimeDiag, 1, 1, fun x => ?_⟩
  set f := expBound 1 1 x.length - 1
  have hpos : 0 < expBound 1 1 x.length := by unfold expBound; exact Nat.two_pow_pos _
  have hf_succ : expBound 1 1 x.length = f + 1 := by omega
  have h2le : 2 ^ x.length ≤ f := by
    unfold f expBound
    have hexp : 1 * (x.length + 1) ^ 1 + 2 = x.length + 3 := by simp
    rw [hexp]
    have hpow : 2 ^ (x.length + 3) = 8 * 2 ^ x.length := by rw [Nat.pow_add]; ring
    have hp : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
    omega
  rw [hf_succ, evalProg]
  unfold diagEXP
  cases hu : unpairNatWord x with
  | none => rfl
  | some pr =>
    dsimp only
    by_cases h1 : polyBound (Nat.unpair pr.1.unpair.2).1 (Nat.unpair pr.1.unpair.2).2 x.length ≤ 2 ^ x.length
    · rw [ite_pos h1, ite_pos h1]
      have h2 : polyBound (Nat.unpair pr.1.unpair.2).1 (Nat.unpair pr.1.unpair.2).2 x.length ≤ f :=
        le_trans h1 h2le
      rw [ite_pos h2, Nat.min_eq_left h2]
    · rw [ite_neg h1, ite_neg h1]

/-- `diagEXP O` cannot belong to `InPRel O` for any oracle `O`. -/
theorem diagEXP_not_inPRel (O : Word → Bool) : ¬ InPRel O (diagEXP O) := by
  rintro ⟨p, c, k, hp⟩
  let idx := Nat.pair (encodeProg p) (Nat.pair c k)
  let n := polyDomThresh c k
  let x := pairNatWord idx (List.replicate n false)
  have hx_len : polyDomThresh c k ≤ x.length := by
    simp [x, pairNatWord_length]; omega
  have ht_le : polyBound c k x.length ≤ 2 ^ x.length :=
    polyBound_le_two_pow c k x.length hx_len
  have hdiag : diagEXP O x = !diagEXP O x := by
    have hrun := hp x
    conv_lhs => unfold diagEXP
    simp only [x, unpairNatWord_pairNatWord, idx, Nat.unpair_pair, decodeProg_encodeProg]
    rw [ite_pos ht_le]
    change (match (evalProg O p x [] (polyBound c k x.length)).1 with
      | some b => !b | none => true) = !diagEXP O x
    rw [hrun]
  cases hb : diagEXP O x <;> simp [hb] at hdiag

/-- **Unconditional Relativized Deterministic Time Hierarchy Floor (`P^O ⊊ EXP^O`):**
For every oracle `O`, `InPRel O ⊆ InEXPRel O` and `InPRel O ≠ InEXPRel O`. -/
theorem bfft01_P_strict_subset_EXP_all_oracles (O : Word → Bool) :
    (∀ L, InPRel O L → InEXPRel O L) ∧
    (∃ L, InEXPRel O L ∧ ¬ InPRel O L) ∧
    InPRel O ≠ InEXPRel O := by
  refine ⟨fun _ h => inPRel_subset_inEXPRel h, ⟨diagEXP O, diagEXP_inEXPRel O, diagEXP_not_inPRel O⟩, ?_⟩
  intro hEq
  have hP : InPRel O (diagEXP O) := (congrFun hEq (diagEXP O)).mpr (diagEXP_inEXPRel O)
  exact diagEXP_not_inPRel O hP

/-- Žák (1983) relativized delayed-diagonalization language separating `NP^O` from `NEXP^O`. -/
def zakLang (O : Word → Bool) (x : Word) : Bool :=
  let n := x.length
  if x = List.replicate n true then
    match findZakBlock n with
    | none => false
    | some idx =>
      let (e, c_t, k_t, c_w, k_w) := unpackNPIdx idx
      let a := zakStart idx
      let b := zakEnd idx
      if n < b then
        (allWordsUpTo (polyBound c_w k_w (n + 1))).any fun w =>
          (evalProg O (decodeProg e) (List.replicate (n + 1) true) w
            (polyBound c_t k_t (n + 1))).1 == some true
      else
        !(allWordsUpTo (polyBound c_w k_w a)).any fun wit =>
          (evalProg O (decodeProg e) (List.replicate a true) wit
            (polyBound c_t k_t a)).1 == some true
  else
    false

/-- `zakLang O` lies in `InNEXPRel O` for every oracle `O`. -/
theorem zakLang_inNEXPRel (O : Word → Bool) : InNEXPRel O (zakLang O) := by
  refine ⟨.zakNTimeDiag, 2, 1, 2, 1, fun x => ?_⟩
  set n := x.length
  set fuelE := expBound 2 1 n
  have hf_pos : 0 < fuelE := by unfold fuelE expBound; exact Nat.two_pow_pos _
  set f := fuelE - 1
  have hf_succ : fuelE = f + 1 := by omega
  have hf_ge : 2 ^ (2 * n + 3) ≤ f := by
    unfold f fuelE expBound
    have hexp : 2 * (n + 1) ^ 1 + 2 = 2 * n + 4 := by simp; omega
    rw [hexp]
    have hpow : 2 ^ (2 * n + 4) = 2 * 2 ^ (2 * n + 3) := by rw [Nat.pow_succ]; ring
    have hp : 1 ≤ 2 ^ (2 * n + 3) := Nat.one_le_two_pow
    omega
  have hwE_ge : 2 ^ (n + 1) ≤ expBound 2 1 n := by
    unfold expBound
    have hexp : n + 1 ≤ 2 * (n + 1) ^ 1 + 2 := by simp; omega
    exact Nat.pow_le_pow_right (by omega) hexp
  unfold zakLang
  dsimp only
  by_cases hx : x = List.replicate n true
  · rw [ite_pos hx]
    cases hfb : findZakBlock n with
    | none =>
      have hfb' : findZakBlock x.length = none := hfb
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _ hacc
      rw [hf_succ, evalProg] at hacc
      dsimp only at hacc
      rw [ite_pos hx, hfb'] at hacc
      cases hacc
    | some idx =>
      have hfb' : findZakBlock x.length = some idx := hfb
      have hblock : zakStart idx ≤ n ∧ n ≤ zakEnd idx := by
        have hmem := List.find?_some hfb
        simpa [decide_eq_true_eq] using hmem
      have hth := zakStart_ge_thresh idx
      rcases hup : unpackNPIdx idx with ⟨e, c_t, k_t, c_w, k_w⟩
      simp only [hup] at hth ⊢
      by_cases hnb : n < zakEnd idx
      · rw [ite_pos hnb]
        simp only [List.any_eq_true, beq_iff_eq, mem_allWordsUpTo]
        have ht_le : polyBound c_t k_t (n + 1) ≤ 2 ^ (n + 1) :=
          polyBound_le_two_pow c_t k_t (n + 1) (by omega)
        have hw_le : polyBound c_w k_w (n + 1) ≤ 2 ^ (n + 1) :=
          polyBound_le_two_pow c_w k_w (n + 1) (by omega)
        have ht_f : polyBound c_t k_t (n + 1) ≤ f := by
          have hpow : 2 ^ (n + 1) ≤ 2 ^ (2 * n + 3) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        constructor
        · rintro ⟨w, hwl, hacc⟩
          refine ⟨w, Nat.le_trans hwl (Nat.le_trans hw_le hwE_ge), ?_⟩
          rw [hf_succ, evalProg]
          dsimp only
          rw [ite_pos hx, hfb']
          dsimp only
          rw [hup]
          dsimp only
          rw [ite_pos hnb, ite_pos hwl, ite_pos ht_f, Nat.min_eq_left ht_f]
          exact hacc
        · rintro ⟨w, _, hacc⟩
          rw [hf_succ, evalProg] at hacc
          dsimp only at hacc
          rw [ite_pos hx, hfb'] at hacc
          dsimp only at hacc
          rw [hup] at hacc
          dsimp only at hacc
          rw [ite_pos hnb] at hacc
          by_cases hwl : w.length ≤ polyBound c_w k_w (n + 1)
          · rw [ite_pos hwl, ite_pos ht_f, Nat.min_eq_left ht_f] at hacc
            exact ⟨w, hwl, hacc⟩
          · rw [ite_neg hwl] at hacc; cases hacc
      · rw [ite_neg hnb]
        have hn_eq : n = zakEnd idx := by omega
        have hws_lt : (allWordsUpTo (polyBound c_w k_w (zakStart idx))).length <
            2 ^ (polyBound c_w k_w (zakStart idx) + 1) := allWordsUpTo_length_lt _
        have hta_pow : polyBound c_t k_t (zakStart idx) ≤ 2 ^ (polyBound c_t k_t (zakStart idx)) :=
          id_le_two_pow _
        have hprod_le : (allWordsUpTo (polyBound c_w k_w (zakStart idx))).length *
            polyBound c_t k_t (zakStart idx) ≤ f := by
          have h1 : (allWordsUpTo (polyBound c_w k_w (zakStart idx))).length *
              polyBound c_t k_t (zakStart idx) ≤
              2 ^ (polyBound c_w k_w (zakStart idx) + 1) * 2 ^ (polyBound c_t k_t (zakStart idx)) :=
            Nat.mul_le_mul (Nat.le_of_lt hws_lt) hta_pow
          rw [← Nat.pow_add] at h1
          have hend : zakEnd idx = zakStart idx + polyBound c_w k_w (zakStart idx) +
              polyBound c_t k_t (zakStart idx) + 8 := by
            simp [zakEnd, zakEndOf, hup]
          have hexp : polyBound c_w k_w (zakStart idx) + 1 + polyBound c_t k_t (zakStart idx) ≤
              2 * n + 3 := by omega
          exact le_trans (le_trans h1 (Nat.pow_le_pow_right (by omega) hexp)) hf_ge
        have hta_f : polyBound c_t k_t (zakStart idx) ≤ f := by
          have hmem0 : ([] : Word) ∈ allWordsUpTo (polyBound c_w k_w (zakStart idx)) :=
            mem_allWordsUpTo.mpr (Nat.zero_le _)
          have hlen1 : 1 ≤ (allWordsUpTo (polyBound c_w k_w (zakStart idx))).length :=
            List.length_pos_of_mem hmem0
          have h1 : polyBound c_t k_t (zakStart idx) ≤
              (allWordsUpTo (polyBound c_w k_w (zakStart idx))).length *
                polyBound c_t k_t (zakStart idx) :=
            Nat.le_mul_of_pos_left _ hlen1
          omega
        have hcond : polyBound c_t k_t (zakStart idx) ≤ f ∧
            (allWordsUpTo (polyBound c_w k_w (zakStart idx))).length *
              polyBound c_t k_t (zakStart idx) ≤ f := ⟨hta_f, hprod_le⟩
        have heval : ∀ w : Word,
            (evalProg O .zakNTimeDiag x w fuelE).1 =
              some (!(allWordsUpTo (polyBound c_w k_w (zakStart idx))).any fun wit =>
                (evalProg O (decodeProg e) (List.replicate (zakStart idx) true) wit
                  (polyBound c_t k_t (zakStart idx))).1 == some true) := by
          intro w
          rw [hf_succ, evalProg]
          dsimp only
          rw [ite_pos hx, hfb']
          dsimp only
          rw [hup]
          dsimp only
          rw [ite_neg hnb, ite_pos hcond]
          dsimp only
          rw [evalAnyWitness_eq_some _ _ _ hprod_le]
          simp only [Option.map_some, Nat.min_eq_left hta_f]
        constructor
        · intro htrue
          refine ⟨[], by simp, ?_⟩
          rw [heval [], htrue]
        · rintro ⟨w, _, hacc⟩
          rw [heval w] at hacc
          exact Option.some.inj hacc
  · rw [ite_neg hx]
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro w _ hacc
    rw [hf_succ, evalProg] at hacc
    dsimp only at hacc
    rw [ite_neg hx] at hacc
    cases hacc

/-- `zakLang O` cannot belong to `InNPRel O` for any oracle `O` (Žák delayed diagonalization). -/
theorem zakLang_not_inNPRel (O : Word → Bool) : ¬ InNPRel O (zakLang O) := by
  rintro ⟨p, c_t, k_t, c_w, k_w, hp⟩
  let idx := packNPIdx (encodeProg p) c_t k_t c_w k_w
  set a := zakStart idx
  set b := zakEnd idx
  have hab : a < b := zakStart_lt_zakEnd idx
  have hup : unpackNPIdx idx = (encodeProg p, c_t, k_t, c_w, k_w) := unpackNPIdx_packNPIdx ..
  have hshift : ∀ n, a ≤ n → n < b →
      zakLang O (List.replicate n true) = zakLang O (List.replicate (n + 1) true) := by
    intro n h1 h2
    have hfb : findZakBlock n = some idx := findZakBlock_eq_some h1 (Nat.le_of_lt h2)
    apply Bool.eq_iff_iff.mpr
    rw [hp (List.replicate (n + 1) true)]
    unfold zakLang
    dsimp only
    rw [List.length_replicate, ite_pos rfl, hfb]
    dsimp only
    rw [hup]
    dsimp only
    rw [ite_pos h2, decodeProg_encodeProg, List.any_eq_true]
    simp only [beq_iff_eq, mem_allWordsUpTo, List.length_replicate]
  have hchain : ∀ d, a + d ≤ b →
      zakLang O (List.replicate a true) = zakLang O (List.replicate (a + d) true) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [ih (by omega)]
      exact hshift (a + d) (by omega) (by omega)
  have heq_ab : zakLang O (List.replicate a true) = zakLang O (List.replicate b true) := by
    have h := hchain (b - a) (by omega)
    rwa [show a + (b - a) = b by omega] at h
  have hflip : zakLang O (List.replicate b true) = !(zakLang O (List.replicate a true)) := by
    have hfb : findZakBlock b = some idx := findZakBlock_eq_some (Nat.le_of_lt hab) (Nat.le_refl b)
    have hnb : ¬ (b < b) := Nat.lt_irrefl b
    have hza : zakLang O (List.replicate a true) = true ↔
        (allWordsUpTo (polyBound c_w k_w a)).any (fun wit =>
          (evalProg O p (List.replicate a true) wit (polyBound c_t k_t a)).1 == some true) = true := by
      rw [hp (List.replicate a true)]
      simp only [List.any_eq_true, beq_iff_eq, mem_allWordsUpTo, List.length_replicate]
    conv_lhs => unfold zakLang
    dsimp only
    rw [List.length_replicate, ite_pos rfl, hfb]
    dsimp only
    rw [hup]
    dsimp only
    rw [ite_neg hnb, decodeProg_encodeProg]
    exact congrArg (! ·) (Bool.eq_iff_iff.mpr hza.symm)
  rw [hflip] at heq_ab
  cases hb : zakLang O (List.replicate a true) <;> simp [hb] at heq_ab

/-- **Unconditional Relativized Nondeterministic Time Hierarchy Floor (`NP^O ⊊ NEXP^O`):**
For every oracle `O`, `InNPRel O ⊆ InNEXPRel O` and `InNPRel O ≠ InNEXPRel O`. -/
theorem bfft01_NP_strict_subset_NEXP_all_oracles (O : Word → Bool) :
    (∀ L, InNPRel O L → InNEXPRel O L) ∧
    (∃ L, InNEXPRel O L ∧ ¬ InNPRel O L) ∧
    InNPRel O ≠ InNEXPRel O := by
  refine ⟨fun _ h => inNPRel_subset_inNEXPRel h, ⟨zakLang O, zakLang_inNEXPRel O, zakLang_not_inNPRel O⟩, ?_⟩
  intro hEq
  have hNP : InNPRel O (zakLang O) := (congrFun hEq (zakLang O)).mpr (zakLang_inNEXPRel O)
  exact zakLang_not_inNPRel O hNP

/-- **Sharpness Corollary 1 (First Big Crunch Floor):** For every oracle `O`, if
`NEXP^O = P^{NP^O}`, then automatically `NP^O ≠ co-NP^O`, `P^O ≠ NP^O`, and `NP^O ≠ P^{NP^O}`. -/
theorem bfft01_NEXP_eq_PNP_implies_NP_strict_subset_PNP (O : Word → Bool)
    (hEq : InNEXPRel O = InPNPRel O) :
    InNPRel O ≠ InCoNPRel O ∧ InPRel O ≠ InNPRel O ∧ InNPRel O ≠ InPNPRel O := by
  have hnp_ne_nexp : InNPRel O ≠ InNEXPRel O := (bfft01_NP_strict_subset_NEXP_all_oracles O).2.2
  have hnp_ne_pnp : InNPRel O ≠ InPNPRel O := by
    intro h; exact hnp_ne_nexp (h.trans hEq.symm)
  have hnp_ne_conp : InNPRel O ≠ InCoNPRel O := by
    intro h
    have hpnp := inNPRel_eq_inCoNPRel_imp_inPNPRel_eq_inNPRel h
    exact hnp_ne_pnp hpnp.symm
  have hp_ne_np : InPRel O ≠ InNPRel O := by
    intro h
    apply hnp_ne_conp
    funext L
    apply propext
    constructor
    · intro hL
      have hPL : InPRel O L := (congrFun h L).mpr hL
      exact inPRel_subset_inCoNPRel hPL
    · intro hL
      have hPnot : InPRel O (fun x => !L x) := (congrFun h (fun x => !L x)).mpr hL
      have hPL := inPRel_compl hPnot
      have heq : (fun x => !!L x) = L := by funext x; simp
      rw [heq] at hPL
      exact inPRel_subset_inNPRel hPL
  exact ⟨hnp_ne_conp, hp_ne_np, hnp_ne_pnp⟩

/-- **Sharpness Corollary 2 (Second Big Crunch Floor):** For every oracle `O`, if
`EXP^O = NP^O`, then automatically `NP^O = co-NP^O` and `P^O ≠ NP^O`. -/
theorem bfft01_EXP_eq_NP_implies_P_strict_subset_NP (O : Word → Bool)
    (hEq : InEXPRel O = InNPRel O) :
    InNPRel O = InCoNPRel O ∧ InPRel O ≠ InNPRel O := by
  have hp_ne_exp : InPRel O ≠ InEXPRel O := (bfft01_P_strict_subset_EXP_all_oracles O).2.2
  have hp_ne_np : InPRel O ≠ InNPRel O := by
    intro h; exact hp_ne_exp (h.trans hEq.symm)
  have hnp_eq_conp : InNPRel O = InCoNPRel O := by
    funext L
    apply propext
    constructor
    · intro hL
      have hE : InEXPRel O L := (congrFun hEq L).mpr hL
      have hEc : InEXPRel O (fun x => !L x) := inEXPRel_compl hE
      exact (congrFun hEq (fun x => !L x)).mp hEc
    · intro hL
      have hEc : InEXPRel O (fun x => !L x) := (congrFun hEq (fun x => !L x)).mpr hL
      have hE := inEXPRel_compl hEc
      have heq : (fun x => !!L x) = L := by funext x; simp
      rw [heq] at hE
      exact (congrFun hEq L).mp hE
  exact ⟨hnp_eq_conp, hp_ne_np⟩

end PNP.BFFT01RelativizedExpAndHierarchyBoundsCore
