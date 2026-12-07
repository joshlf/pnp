/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beigel (1991): Clocked Oracle Query Model, Boolean Cube Alternation, and Census Binary Search

This module builds the foundational computational model and combinatorial machinery for
Richard Beigel, *"Bounded Queries to SAT and the Boolean Hierarchy"*, *Theoretical Computer
Science* **84**(2):199–223 (1991), `doi:10.1016/0304-3975(91)90160-4`.

## Main Components

1. **Binary words, self-delimiting encodings, and heap tree prefixes (Section 1).**
   Binary words `Word := List Bool`, total Boolean languages `Lang := Word → Bool`,
   oracles `Oracle := Word → Bool`, self-delimiting pairing `pairWord`/`unpairWord`,
   canonical LSB-first binary natural encodings `natToBits`/`natOfBits`, MSB-first decoding
   `bitsMSBToNat`, heap-indexed binary query-tree prefixes `heapPrefix`, self-delimiting
   word lists `encodeWordList`/`decodeWordList`, and pointwise Boolean-vector order `bitVecLe`
   and `bitVecLt`.
2. **Explicit polynomial bounds and clocked syntactic oracle programs (Section 2).**
   Explicit polynomials `PolyBound`, a computable exponential-dominates-polynomial threshold
   `polyBeatPow2`, and a concrete countable Cobham-style syntactic oracle program algebra
   `OracleProg` with exact execution `OracleProg.eval`, explicit step cost `OracleProg.cost`,
   recorded oracle queries `OracleProg.touchedQueries`, oracle stripping `OracleProg.stripOracle`,
   a universal polynomial clock and query-length bound (`OracleProg.exists_poly_bound`), and
   oracle-agreement invariance (`OracleProg.eval_congr_oracle`).
3. **Relativized complexity classes and the Boolean hierarchy (Section 3).**
   Relativized classes `InP A`, base polynomial time `InPBase`, `InNP A`, bounded adaptive
   queries `InPAdaptiveNP A k` (`P^{NP^A[k]}`), bounded parallel queries `InPParallelNP A m`
   (`P^{NP^A_{||}[m]}`), logarithmic adaptive queries `InPAdaptiveLogNP A`
   (`P^{NP^A[O(log n)]}`), polynomial parallel queries `InPParallelPolyNP A` (`P^{NP^A_{||}}`),
   and the Boolean hierarchy `InBH A m` / `InCoBH A m` with equivalence between arbitrary
   right-nested differences, monotone decreasing chains, and Hausdorff alternating operations.
4. **Boolean cube maximum chain alternation and exact parity (Section 4).**
   Computable maximum alternation depth `maxChainAlt E v` over the Boolean cube `{0, 1}^m`,
   proving `maxChainAlt_le_weight`, `maxChainAlt_mono`, the exact parity identity
   `maxChainAlt_parity_eq_eval` (`E v = xor (E 0^m) (maxChainAlt E v % 2 == 1)`), and exact
   equivalence with strictly increasing alternating chains (`le_maxChainAlt_iff_exists_chain`).
5. **Engine 1 — Census binary search (Section 5).**
   The `NP^A` census language `censusLang`, its explicit polynomial-time verifier
   `censusVerifier` (`censusLang_inNP`), exact `k`-step MSB binary search
   (`binSearch_recovers_exact`), and `beigel91_parallel_to_adaptive_census` showing that
   symmetric / census-determined `m`-parallel-query reductions to `NP^A` (`m ≤ 2^k - 1`)
   are decided in `k` adaptive queries to `NP^A`.

## Scope Notes

- `OracleProg` is a concrete syntactic polynomial-time oracle function algebra whose loop
  and list constructors carry explicit polynomial iteration and state-length clamps.
  Equivalence with multitape oracle Turing machines is not mechanized; all complexity
  classes (`InP`, `InNP`, `InPAdaptiveNP`, `InPParallelNP`, `InPAdaptiveLogNP`,
  `InPParallelPolyNP`, `InBH`) are stated natively over `OracleProg`.
- In `InPAdaptiveNP A k`, `InPParallelNP A m`, `InPAdaptiveLogNP A`, and `InPParallelPolyNP A`,
  the base deterministic polynomial-time reduction is evaluated on `emptyOracle` (no direct
  uncounted queries to `A`), while the `NP^A` oracle verifier has full polynomial-time
  access to `A`. Consequently `InPAdaptiveNP A 0 = InPBase` (`P`) and `InP A ⊆ InNP A ⊆
  InPAdaptiveNP A 1`.
-/

set_option autoImplicit false

namespace PNP.Beigel91

/-! ## Section 1: Binary Words, Self-Delimiting Encodings, and Heap Tree Prefixes -/

/-- Binary words over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang : Type := Word → Bool

/-- An oracle is a total Boolean predicate on binary words. -/
abbrev Oracle : Type := Word → Bool

/-- Fixed-length binary vectors of length `m`. -/
abbrev BinVec (m : Nat) : Type := Fin m → Bool

/-- The everywhere-false oracle used for base deterministic polynomial time. -/
def emptyOracle : Oracle := fun _ => false

/-- Extracts the leading Boolean of a word, defaulting to `false` on the empty word. -/
def headBool (w : Word) : Bool := w.headD false

/-- Unary encoding of a natural number `n` as `n` copies of `true` terminated by `false`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Exact bit-length of `unary n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parses a leading `unary n` prefix, returning `some (n, rest)` when well-formed. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- Round-trip law: `parseUnary` recovers `n` and `rest` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_unary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change (parseUnary (unary k ++ rest)).map (fun p => (p.1 + 1, p.2)) = some (k + 1, rest)
    rw [ih]
    rfl

/-- Soundness of `parseUnary`: any word parsing to `some (n, rest)` equals `unary n ++ rest`. -/
theorem parseUnary_sound : ∀ (xs : Word) (n : Nat) (rest : Word),
    parseUnary xs = some (n, rest) → xs = unary n ++ rest
  | [], _, _, h => by simp [parseUnary] at h
  | false :: xs, n, rest, h => by
    simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | true :: xs, n, rest, h => by
    simp only [parseUnary, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨k, r⟩, hk, hEq⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    have ih := parseUnary_sound xs k r hk
    simp only [ih, unary, List.replicate_succ, List.cons_append]

/-- Self-delimiting pairing of two binary words as `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Exact bit-length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp only [pairWord, List.length_append, unary_length]
  omega

/-- Parses a self-delimiting pair `pairWord x y` back into `some (x, y)`. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  (parseUnary xs).bind fun p =>
    if p.1 ≤ p.2.length then some (p.2.take p.1, p.2.drop p.1) else none

/-- Round-trip law: `unpairWord` inverts `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  simp [unpairWord, pairWord, List.append_assoc]

/-- `pairWord` is injective in both coordinates. -/
theorem pairWord_injective {x₁ y₁ x₂ y₂ : Word}
    (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hu := congrArg unpairWord h
  simpa only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] using hu

/-- First projection of a self-delimiting pair, defaulting to `[]` if malformed. -/
def fstWord (xs : Word) : Word :=
  match unpairWord xs with
  | some (x, _) => x
  | none => []

/-- Second projection of a self-delimiting pair, defaulting to `[]` if malformed. -/
def sndWord (xs : Word) : Word :=
  match unpairWord xs with
  | some (_, y) => y
  | none => []

/-- Left inverse law for `fstWord`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by
  simp [fstWord]

/-- Left inverse law for `sndWord`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by
  simp [sndWord]

/-- Length bound for `fstWord`. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord unpairWord
  cases hp : parseUnary xs with
  | none => simp
  | some p =>
    rcases p with ⟨n, rest⟩
    have hxs := parseUnary_sound xs n rest hp
    simp only [Option.bind_some]
    split_ifs with hle
    · rw [hxs]
      simp only [List.length_take, List.length_append, unary_length]
      omega
    · simp

/-- Length bound for `sndWord`. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord unpairWord
  cases hp : parseUnary xs with
  | none => simp
  | some p =>
    rcases p with ⟨n, rest⟩
    have hxs := parseUnary_sound xs n rest hp
    simp only [Option.bind_some]
    split_ifs with hle
    · rw [hxs]
      simp only [List.length_drop, List.length_append, unary_length]
      omega
    · simp

/-- Canonical LSB-first binary encoding of a natural number (`0 ↦ []`). -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)

/-- LSB-first binary decoding of a word to a natural number. -/
def natOfBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- Round-trip law: `natOfBits` inverts `natToBits`. -/
@[simp] theorem natOfBits_natToBits (n : Nat) : natOfBits (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [natToBits, natOfBits]
    | succ k =>
      rw [natToBits, natOfBits]
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      rw [ih _ hlt]
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- `natToBits` is injective. -/
theorem natToBits_injective {a b : Nat} (h : natToBits a = natToBits b) : a = b := by
  have := congrArg natOfBits h
  simpa only [natOfBits_natToBits] using this

/-- Linear length bound for `natToBits`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [natToBits]
    | succ k =>
      rw [natToBits, List.length_cons]
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      have := ih _ hlt
      omega

/-- Exact upper bound `natOfBits w < 2 ^ w.length`. -/
theorem natOfBits_lt_two_pow (w : Word) : natOfBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfBits]
  | cons b bs ih =>
    simp only [natOfBits, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- MSB-first binary decoding of a word to a natural number. -/
def bitsMSBToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + bitsMSBToNat bs

/-- Append law for `bitsMSBToNat`. -/
theorem bitsMSBToNat_append (u v : Word) :
    bitsMSBToNat (u ++ v) = bitsMSBToNat u * 2 ^ v.length + bitsMSBToNat v := by
  induction u with
  | nil => simp [bitsMSBToNat]
  | cons b bs ih =>
    simp only [List.cons_append, bitsMSBToNat, List.length_append, ih]
    cases b
    · simp
    · simp only [↓reduceIte, Nat.pow_add]; ring

/-- Single-bit append law for `bitsMSBToNat`. -/
@[simp] theorem bitsMSBToNat_append_singleton (u : Word) (b : Bool) :
    bitsMSBToNat (u ++ [b]) = 2 * bitsMSBToNat u + (if b then 1 else 0) := by
  rw [bitsMSBToNat_append]
  simp [bitsMSBToNat]
  omega

/-- All-false words decode to `0` under `bitsMSBToNat`. -/
@[simp] theorem bitsMSBToNat_replicate_false (k : Nat) :
    bitsMSBToNat (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsMSBToNat, ih]

/-- Parity of `bitsMSBToNat` on a nonempty word is given by its last bit. -/
theorem bitsMSBToNat_mod_two (u : Word) (b : Bool) :
    bitsMSBToNat (u ++ [b]) % 2 = if b then 1 else 0 := by
  rw [bitsMSBToNat_append_singleton]
  cases b <;> simp

/-- Exact upper bound `bitsMSBToNat w < 2 ^ w.length`. -/
theorem bitsMSBToNat_lt_two_pow (w : Word) : bitsMSBToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsMSBToNat]
  | cons b bs ih =>
    simp only [bitsMSBToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Binary-tree prefix corresponding to 0-based heap index `idx` (obtained by reversing
`natToBits (idx + 1)` and dropping the leading `true` bit). -/
def heapPrefix (idx : Nat) : Word :=
  ((natToBits (idx + 1)).reverse).tail

/-- Root heap index `0` has the empty prefix `[]`. -/
@[simp] theorem heapPrefix_zero : heapPrefix 0 = [] := by
  simp [heapPrefix, natToBits]

private theorem natToBits_double_succ (m : Nat) (hm : 1 ≤ m) :
    natToBits (2 * m) = false :: natToBits m := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  rw [hk, natToBits]
  have hmod : (k + 1) % 2 = 0 := by omega
  have hdiv : (k + 1) / 2 = m := by omega
  simp [hmod, hdiv]

private theorem natToBits_double_add_one (m : Nat) :
    natToBits (2 * m + 1) = true :: natToBits m := by
  rw [natToBits]
  have hmod : (2 * m + 1) % 2 = 1 := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [hmod, hdiv]

private theorem tail_append_of_nonempty {α : Type} :
    ∀ {xs : List α} (ys : List α), xs ≠ [] → (xs ++ ys).tail = xs.tail ++ ys
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => rfl

private theorem natToBits_reverse_nonempty (n : Nat) : (natToBits (n + 1)).reverse ≠ [] := by
  rw [natToBits]
  simp

/-- Left child recurrence for `heapPrefix`: `heapPrefix (2 * idx + 1) = heapPrefix idx ++ [false]`. -/
theorem heapPrefix_left (idx : Nat) :
    heapPrefix (2 * idx + 1) = heapPrefix idx ++ [false] := by
  unfold heapPrefix
  have h2 : 2 * idx + 1 + 1 = 2 * (idx + 1) := by omega
  rw [h2, natToBits_double_succ (idx + 1) (Nat.succ_pos idx), List.reverse_cons]
  exact tail_append_of_nonempty [false] (natToBits_reverse_nonempty idx)

/-- Right child recurrence for `heapPrefix`: `heapPrefix (2 * idx + 2) = heapPrefix idx ++ [true]`. -/
theorem heapPrefix_right (idx : Nat) :
    heapPrefix (2 * idx + 2) = heapPrefix idx ++ [true] := by
  unfold heapPrefix
  have h2 : 2 * idx + 2 + 1 = 2 * (idx + 1) + 1 := by omega
  rw [h2, natToBits_double_add_one (idx + 1), List.reverse_cons]
  exact tail_append_of_nonempty [true] (natToBits_reverse_nonempty idx)

/-- Length bound for `heapPrefix idx`. -/
theorem heapPrefix_length_le (idx : Nat) : (heapPrefix idx).length ≤ idx := by
  unfold heapPrefix
  have h1 : (natToBits (idx + 1)).length ≤ idx + 1 := natToBits_length_le (idx + 1)
  have h2 : (natToBits (idx + 1)).reverse.length = (natToBits (idx + 1)).length := List.length_reverse
  rw [List.length_tail, h2]
  omega

/-- Self-delimiting encoding of a list of binary words. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => true :: pairWord w (encodeWordList ws)

/-- Decoding a self-delimiting word list, bounded structurally by word length. -/
def decodeWordListAux : Nat → Word → List Word
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, false :: _ => []
  | fuel + 1, true :: rest =>
    match unpairWord rest with
    | some (w, tail) => w :: decodeWordListAux fuel tail
    | none => []

/-- Self-delimiting decoder for `encodeWordList`. -/
def decodeWordList (xs : Word) : List Word := decodeWordListAux xs.length xs

private theorem decodeWordListAux_encode (ws : List Word) :
    ∀ fuel, (encodeWordList ws).length ≤ fuel → decodeWordListAux fuel (encodeWordList ws) = ws := by
  induction ws with
  | nil =>
    intro fuel _
    cases fuel <;> rfl
  | cons w rest ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [encodeWordList] at hfuel
    | succ f =>
      simp only [encodeWordList, decodeWordListAux, unpairWord_pairWord]
      congr 1
      apply ih
      simp only [encodeWordList, List.length_cons, pairWord_length] at hfuel
      omega

/-- Round-trip law: `decodeWordList` inverts `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws :=
  decodeWordListAux_encode ws (encodeWordList ws).length (le_refl _)

/-- Element-wise length bound for words decoded from `decodeWordList`. -/
theorem decodeWordListAux_mem_length_le :
    ∀ fuel (xs w : Word), w ∈ decodeWordListAux fuel xs → w.length ≤ xs.length
  | 0, _, _, h => by simp [decodeWordListAux] at h
  | fuel + 1, [], _, h => by simp [decodeWordListAux] at h
  | fuel + 1, false :: _, _, h => by simp [decodeWordListAux] at h
  | fuel + 1, true :: rest, w, h => by
    simp only [decodeWordListAux] at h
    cases hu : unpairWord rest with
    | none => simp [hu] at h
    | some p =>
      rcases p with ⟨hd, tl⟩
      simp only [hu, List.mem_cons] at h
      have hrest : rest = pairWord hd tl := by
        unfold unpairWord at hu
        cases hp : parseUnary rest with
        | none => simp [hp] at hu
        | some q =>
          rcases q with ⟨n, r⟩
          simp only [hp, Option.bind_some] at hu
          split_ifs at hu with hle
          · rcases Prod.mk.inj (Option.some.inj hu) with ⟨rfl, rfl⟩
            have h1 := parseUnary_sound rest n r hp
            have h2 : (r.take n).length = n := by simp [Nat.min_eq_left hle]
            rw [h1, pairWord, h2, List.append_assoc, List.take_append_drop]
      rcases h with rfl | hmem
      · rw [hrest]; simp only [List.length_cons, pairWord_length]; omega
      · have ih := decodeWordListAux_mem_length_le fuel tl w hmem
        rw [hrest]; simp only [List.length_cons, pairWord_length]; omega

/-- Any word in `decodeWordList xs` has length at most `xs.length`. -/
theorem decodeWordList_mem_length_le {xs w : Word} (h : w ∈ decodeWordList xs) :
    w.length ≤ xs.length :=
  decodeWordListAux_mem_length_le xs.length xs w h

/-- Decoded list length is bounded by the encoded word length. -/
theorem decodeWordListAux_length_le :
    ∀ fuel (xs : Word), (decodeWordListAux fuel xs).length ≤ xs.length
  | 0, _ => by simp [decodeWordListAux]
  | fuel + 1, [] => by simp [decodeWordListAux]
  | fuel + 1, false :: _ => by simp [decodeWordListAux]
  | fuel + 1, true :: rest => by
    simp only [decodeWordListAux]
    cases hu : unpairWord rest with
    | none => simp
    | some p =>
      rcases p with ⟨hd, tl⟩
      have hrest : rest = pairWord hd tl := by
        unfold unpairWord at hu
        cases hp : parseUnary rest with
        | none => simp [hp] at hu
        | some q =>
          rcases q with ⟨n, r⟩
          simp only [hp, Option.bind_some] at hu
          split_ifs at hu with hle
          · rcases Prod.mk.inj (Option.some.inj hu) with ⟨rfl, rfl⟩
            have h1 := parseUnary_sound rest n r hp
            have h2 : (r.take n).length = n := by simp [Nat.min_eq_left hle]
            rw [h1, pairWord, h2, List.append_assoc, List.take_append_drop]
      have ih := decodeWordListAux_length_le fuel tl
      rw [hrest]
      simp only [List.length_cons, pairWord_length]
      omega

/-- The number of elements in `decodeWordList xs` is at most `xs.length`. -/
theorem decodeWordList_length_le (xs : Word) : (decodeWordList xs).length ≤ xs.length :=
  decodeWordListAux_length_le xs.length xs

/-- Length bound for `encodeWordList ws` given an element length bound `L`. -/
theorem encodeWordList_length_le (ws : List Word) (L : Nat)
    (hL : ∀ w ∈ ws, w.length ≤ L) :
    (encodeWordList ws).length ≤ ws.length * (2 * L + 2) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w rest ih =>
    have hw : w.length ≤ L := hL w (List.mem_cons_self ..)
    have hr : ∀ u ∈ rest, u.length ≤ L := fun u hu => hL u (List.mem_cons_of_mem w hu)
    have h1 := ih hr
    simp only [encodeWordList, List.length_cons, pairWord_length]
    nlinarith

/-- Pointwise Boolean order on equal-length words (returning `false` if lengths differ). -/
def bitVecLeBool : Word → Word → Bool
  | [], [] => true
  | a :: as, b :: bs => (!a || b) && bitVecLeBool as bs
  | _, _ => false

/-- Strict pointwise Boolean order on equal-length words (`u ≤ v ∧ u ≠ v`). -/
def bitVecLtBool (u v : Word) : Bool :=
  bitVecLeBool u v && (u != v)

/-- Characterization of `bitVecLeBool` via length equality and pointwise implication. -/
theorem bitVecLeBool_iff : ∀ (u v : Word),
    bitVecLeBool u v = true ↔
      u.length = v.length ∧ ∀ (i : Nat), u.getD i false = true → v.getD i false = true
  | [], [] => by simp [bitVecLeBool]
  | _ :: _, [] => by simp [bitVecLeBool]
  | [], _ :: _ => by simp [bitVecLeBool]
  | a :: as, b :: bs => by
    simp only [bitVecLeBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.length_cons, Nat.succ.injEq]
    rw [bitVecLeBool_iff as bs]
    constructor
    · rintro ⟨hab, hlen, hrest⟩
      refine ⟨hlen, fun i hi => ?_⟩
      cases i with
      | zero =>
        simp only [List.getD_cons_zero] at hi ⊢
        rcases hab with ha | hb
        · rw [ha] at hi; exact absurd hi (by decide)
        · exact hb
      | succ k =>
        simp only [List.getD_cons_succ] at hi ⊢
        exact hrest k hi
    · rintro ⟨hlen, hall⟩
      refine ⟨?_, hlen, fun k hk => hall (k + 1) hk⟩
      cases a with
      | false => left; rfl
      | true => right; exact hall 0 rfl

/-- Characterization of `bitVecLtBool`. -/
theorem bitVecLtBool_iff (u v : Word) :
    bitVecLtBool u v = true ↔
      u.length = v.length ∧ u ≠ v ∧
        ∀ (i : Nat), u.getD i false = true → v.getD i false = true := by
  simp only [bitVecLtBool, Bool.and_eq_true, bne_iff_ne, bitVecLeBool_iff]
  tauto

/-- Convert a fixed-length vector `v : BinVec m` to a `Word` of length `m`. -/
def binVecToWord {m : Nat} (v : BinVec m) : Word := List.ofFn v

/-- Length of `binVecToWord v`. -/
@[simp] theorem binVecToWord_length {m : Nat} (v : BinVec m) : (binVecToWord v).length = m := by
  simp [binVecToWord]

/-- Indexing into `binVecToWord v`. -/
theorem binVecToWord_getD {m : Nat} (v : BinVec m) (i : Nat) (hi : i < m) :
    (binVecToWord v).getD i false = v ⟨i, hi⟩ := by
  simp [binVecToWord, List.getD_eq_getElem?_getD, hi]

/-- Convert a `Word` to a `BinVec m` by reading positions `0 .. m - 1` (default `false`). -/
def wordToBinVec (m : Nat) (w : Word) : BinVec m := fun i => w.getD i.val false

/-- Round-trip law: `wordToBinVec m (binVecToWord v) = v`. -/
@[simp] theorem wordToBinVec_binVecToWord {m : Nat} (v : BinVec m) :
    wordToBinVec m (binVecToWord v) = v := by
  funext i
  exact binVecToWord_getD v i.val i.isLt

/-- Round-trip law: `binVecToWord (wordToBinVec w.length w) = w`. -/
theorem binVecToWord_wordToBinVec {m : Nat} {w : Word} (hw : w.length = m) :
    binVecToWord (wordToBinVec m w) = w := by
  apply List.ext_getElem
  · simp [hw]
  · intro i h1 h2
    simp only [binVecToWord, List.getElem_ofFn, wordToBinVec, List.getD_eq_getElem?_getD]
    have hlt : i < w.length := by omega
    simp [List.getElem?_eq_getElem hlt]

/-- Pointwise order on `BinVec m` matches `bitVecLeBool` on `binVecToWord`. -/
theorem bitVecLeBool_binVecToWord {m : Nat} (u v : BinVec m) :
    bitVecLeBool (binVecToWord u) (binVecToWord v) = true ↔ ∀ i : Fin m, u i = true → v i = true := by
  rw [bitVecLeBool_iff]
  constructor
  · rintro ⟨_, hall⟩ i hi
    have h := hall i.val (by rw [binVecToWord_getD u i.val i.isLt]; exact hi)
    rwa [binVecToWord_getD v i.val i.isLt] at h
  · intro h
    refine ⟨by simp, fun i hi => ?_⟩
    by_cases hlt : i < m
    · rw [binVecToWord_getD v i hlt]
      rw [binVecToWord_getD u i hlt] at hi
      exact h ⟨i, hlt⟩ hi
    · have hge : (binVecToWord u).length ≤ i := by simp; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hi

/-- Strict pointwise order on `BinVec m` matches `bitVecLtBool` on `binVecToWord`. -/
theorem bitVecLtBool_binVecToWord {m : Nat} (u v : BinVec m) :
    bitVecLtBool (binVecToWord u) (binVecToWord v) = true ↔
      (∀ i : Fin m, u i = true → v i = true) ∧ u ≠ v := by
  rw [bitVecLtBool_iff]
  constructor
  · rintro ⟨_, hne, hall⟩
    refine ⟨fun i hi => ?_, fun heq => hne (congrArg binVecToWord heq)⟩
    have h := hall i.val (by rw [binVecToWord_getD u i.val i.isLt]; exact hi)
    rwa [binVecToWord_getD v i.val i.isLt] at h
  · rintro ⟨hle, hne⟩
    refine ⟨by simp, fun heq => hne ?_, fun i hi => ?_⟩
    · have h1 := congrArg (wordToBinVec m) heq
      simpa only [wordToBinVec_binVecToWord] using h1
    · by_cases hlt : i < m
      · rw [binVecToWord_getD v i hlt]
        rw [binVecToWord_getD u i hlt] at hi
        exact hle ⟨i, hlt⟩ hi
      · have hge : (binVecToWord u).length ≤ i := by simp; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge] at hi

/-! ## Section 2: Explicit Polynomial Bounds and Clocked Syntactic Oracle Programs -/

/-- Explicit polynomial upper bound `coeff * (n + 1) ^ deg + const` with non-negative coefficients
(`coeff`: leading multiplier, `deg`: exponent degree, `const`: additive constant). -/
structure PolyBound where
  coeff : Nat
  deg : Nat
  const : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg + p.const

/-- Constant polynomial bound `c`. -/
def PolyBound.ofConst (c : Nat) : PolyBound := ⟨0, 0, c⟩

/-- Linear polynomial bound `a * (n + 1) + b`. -/
def PolyBound.linear (a b : Nat) : PolyBound := ⟨a, 1, b⟩

/-- Pointwise sum upper bound of two polynomials. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg, p.const + q.const⟩

/-- Pointwise product upper bound of two polynomials. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨(p.coeff + p.const) * (q.coeff + q.const), p.deg + q.deg, 0⟩

/-- Composition upper bound `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + q.const + 1) ^ p.deg, p.deg * q.deg, p.const⟩

/-- Monotonicity of `PolyBound.eval`. -/
theorem PolyBound.eval_mono (p : PolyBound) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  unfold PolyBound.eval
  have h1 : (a + 1) ^ p.deg ≤ (b + 1) ^ p.deg := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.deg
  have h2 : p.coeff * (a + 1) ^ p.deg ≤ p.coeff * (b + 1) ^ p.deg := Nat.mul_le_mul_left p.coeff h1
  omega

/-- Evaluation of `PolyBound.ofConst`. -/
@[simp] theorem PolyBound.eval_ofConst (c n : Nat) : (PolyBound.ofConst c).eval n = c := by
  simp [PolyBound.ofConst, PolyBound.eval]

/-- Evaluation of `PolyBound.linear`. -/
@[simp] theorem PolyBound.eval_linear (a b n : Nat) :
    (PolyBound.linear a b).eval n = a * (n + 1) + b := by
  simp [PolyBound.linear, PolyBound.eval]

/-- `PolyBound.add` upper-bounds the sum of two polynomial bounds. -/
theorem PolyBound.add_eval_ge (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.eval PolyBound.add
  dsimp only
  have hp : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have hq : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
  have h1 := Nat.mul_le_mul_left p.coeff hp
  have h2 := Nat.mul_le_mul_left q.coeff hq
  rw [Nat.add_mul]
  omega

/-- `PolyBound.mul` upper-bounds the product of two polynomial bounds. -/
theorem PolyBound.mul_eval_ge (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n ≤ (p.mul q).eval n := by
  unfold PolyBound.eval PolyBound.mul
  have h1p : 1 ≤ (n + 1) ^ p.deg := Nat.one_le_pow p.deg (n + 1) (Nat.succ_pos n)
  have h1q : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow q.deg (n + 1) (Nat.succ_pos n)
  have hp : p.coeff * (n + 1) ^ p.deg + p.const ≤ (p.coeff + p.const) * (n + 1) ^ p.deg := by
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_left p.const h1p
    omega
  have hq : q.coeff * (n + 1) ^ q.deg + q.const ≤ (q.coeff + q.const) * (n + 1) ^ q.deg := by
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_left q.const h1q
    omega
  calc
    (p.coeff * (n + 1) ^ p.deg + p.const) * (q.coeff * (n + 1) ^ q.deg + q.const)
        ≤ ((p.coeff + p.const) * (n + 1) ^ p.deg) * ((q.coeff + q.const) * (n + 1) ^ q.deg) :=
          Nat.mul_le_mul hp hq
    _ = (p.coeff + p.const) * (q.coeff + q.const) * (n + 1) ^ (p.deg + q.deg) + 0 := by
          rw [Nat.pow_add]; ring

/-- `PolyBound.comp` upper-bounds `p.eval (q.eval n)`. -/
theorem PolyBound.comp_eval_ge (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.eval PolyBound.comp
  dsimp only
  have h1q : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow q.deg (n + 1) (Nat.succ_pos n)
  have hq : q.coeff * (n + 1) ^ q.deg + q.const + 1 ≤
      (q.coeff + q.const + 1) * (n + 1) ^ q.deg := by
    have := Nat.mul_le_mul_left (q.const + 1) h1q
    nlinarith
  have hpow : (q.coeff * (n + 1) ^ q.deg + q.const + 1) ^ p.deg ≤
      ((q.coeff + q.const + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left hq p.deg
  rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm q.deg p.deg] at hpow
  have hmul := Nat.mul_le_mul_left p.coeff hpow
  rw [← Nat.mul_assoc] at hmul
  omega

/-- Elementary polynomial-step doubling inequality: `(a + 1) ^ k * (a - k) ≤ a ^ (k + 1)` for `k ≤ a`. -/
private theorem succ_pow_mul_sub_le : ∀ (k a : Nat), k ≤ a → (a + 1) ^ k * (a - k) ≤ a ^ (k + 1)
  | 0, a, _ => by simp
  | k + 1, a, hka => by
    have hk : k ≤ a := by omega
    have ih := succ_pow_mul_sub_le k a hk
    have hstep : (a + 1) * (a - (k + 1)) ≤ a * (a - k) := by
      have h1 : a - k = a - (k + 1) + 1 := by omega
      have h2 : a - (k + 1) ≤ a := Nat.sub_le a (k + 1)
      rw [h1]
      nlinarith
    calc
      (a + 1) ^ (k + 1) * (a - (k + 1))
          = (a + 1) ^ k * ((a + 1) * (a - (k + 1))) := by rw [Nat.pow_succ]; ring
      _ ≤ (a + 1) ^ k * (a * (a - k)) := Nat.mul_le_mul_left _ hstep
      _ = a * ((a + 1) ^ k * (a - k)) := by ring
      _ ≤ a * a ^ (k + 1) := Nat.mul_le_mul_left a ih
      _ = a ^ (k + 2) := by rw [Nat.pow_succ]; ring

/-- For `2 * k ≤ a`, incrementing the base at most doubles the `k`-th power. -/
private theorem succ_pow_le_two_mul_pow (k a : Nat) (h : 2 * k ≤ a) :
    (a + 1) ^ k ≤ 2 * a ^ k := by
  by_cases ha : a = 0
  · subst ha
    have hk : k = 0 := by omega
    subst hk
    simp
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha
    have hka : k ≤ a := by omega
    have h1 := succ_pow_mul_sub_le k a hka
    have h2 : a ≤ 2 * (a - k) := by omega
    have h3 : a * (a + 1) ^ k ≤ a * (2 * a ^ k) := by
      calc
        a * (a + 1) ^ k ≤ (2 * (a - k)) * (a + 1) ^ k := Nat.mul_le_mul_right _ h2
        _ = 2 * ((a + 1) ^ k * (a - k)) := by ring
        _ ≤ 2 * a ^ (k + 1) := Nat.mul_le_mul_left 2 h1
        _ = a * (2 * a ^ k) := by rw [Nat.pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left h3 hpos

/-- For `t ≥ 5`, `t ^ 2 < 2 ^ t`. -/
private theorem sq_lt_two_pow (t : Nat) (ht : 5 ≤ t) : t ^ 2 < 2 ^ t := by
  induction t with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 5
    · have : k = 4 := by omega
      subst this
      decide
    · have hk5 : 5 ≤ k := by omega
      have hih := ih hk5
      have hstep : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
      omega

/-- Explicit computable threshold above which `2 ^ n` strictly dominates `c * (n + 1) ^ d`. -/
def polyBeatPow2 (c d : Nat) : Nat := 2 ^ (c + d + 5) - 1

/-- For every `n ≥ polyBeatPow2 c d`, `c * (n + 1) ^ d < 2 ^ n`. -/
theorem mul_pow_lt_two_pow_of_ge (c d n : Nat) (hn : polyBeatPow2 c d ≤ n) :
    c * (n + 1) ^ d < 2 ^ n := by
  let t := c + d + 5
  have ht5 : 5 ≤ t := by omega
  have h2t_pos : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
  have hbase : c * ((2 ^ t - 1) + 1) ^ d < 2 ^ (2 ^ t - 1) := by
    have hsub : (2 ^ t - 1) + 1 = 2 ^ t := Nat.sub_add_cancel h2t_pos
    rw [hsub]
    have hc_lt : c < 2 ^ t := lt_trans (by omega : c < t) Nat.lt_two_pow_self
    have hprod : c * (2 ^ t) ^ d < 2 ^ t * (2 ^ t) ^ d :=
      Nat.mul_lt_mul_of_pos_right hc_lt (Nat.pos_of_ne_zero (by positivity))
    have hpow_eq : 2 ^ t * (2 ^ t) ^ d = 2 ^ (t * (d + 1)) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      ring
    have hexp : t * (d + 1) ≤ 2 ^ t - 1 := by
      have hsq : t ^ 2 < 2 ^ t := sq_lt_two_pow t ht5
      have hle : t * (d + 1) ≤ t ^ 2 := by
        rw [Nat.pow_two]
        exact Nat.mul_le_mul_left t (by omega)
      omega
    exact lt_of_lt_of_le (hpow_eq ▸ hprod) (Nat.pow_le_pow_right (by decide) hexp)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => simpa [polyBeatPow2, t] using hbase
  | succ m ih =>
    have hih := ih (by omega)
    let a := polyBeatPow2 c d + m + 1
    have ha : 2 * d ≤ a := by
      have hsq : t ^ 2 < 2 ^ t := sq_lt_two_pow t ht5
      have hd_le_t : d ≤ t := by dsimp [t]; omega
      have h2d : 2 * d ≤ t ^ 2 := by
        rw [Nat.pow_two]
        calc
          2 * d ≤ t * d := Nat.mul_le_mul_right d (by omega)
          _ ≤ t * t := Nat.mul_le_mul_left t hd_le_t
      have hpow_le : 2 ^ t ≤ a := by
        dsimp [a, polyBeatPow2, t]
        have hpos : 1 ≤ 2 ^ (c + d + 5) := Nat.one_le_pow _ 2 (by decide)
        omega
      omega
    have hstep := succ_pow_le_two_mul_pow d a ha
    have hmul : c * (a + 1) ^ d ≤ 2 * (c * a ^ d) := by
      calc
        c * (a + 1) ^ d ≤ c * (2 * a ^ d) := Nat.mul_le_mul_left c hstep
        _ = 2 * (c * a ^ d) := by ring
    have heq1 : polyBeatPow2 c d + (m + 1) + 1 = a + 1 := by dsimp [a]; omega
    have heq2 : polyBeatPow2 c d + (m + 1) = (polyBeatPow2 c d + m) + 1 := by omega
    rw [heq1, heq2, Nat.pow_succ]
    change c * (a + 1) ^ d < 2 ^ (polyBeatPow2 c d + m) * 2
    have hih' : c * a ^ d < 2 ^ (polyBeatPow2 c d + m) := hih
    omega

/-- Explicit computable threshold above which `2 ^ n` strictly dominates `m * p.eval n`. -/
def polyBoundBeatPow2 (m : Nat) (p : PolyBound) : Nat :=
  polyBeatPow2 (m * (p.coeff + p.const) + 1) p.deg

/-- For every `n ≥ polyBoundBeatPow2 m p`, `m * p.eval n < 2 ^ n`. -/
theorem mul_polyBound_lt_two_pow (m : Nat) (p : PolyBound) (n : Nat)
    (hn : polyBoundBeatPow2 m p ≤ n) : m * p.eval n < 2 ^ n := by
  have h1 := mul_pow_lt_two_pow_of_ge (m * (p.coeff + p.const) + 1) p.deg n hn
  have hpow : 1 ≤ (n + 1) ^ p.deg := Nat.one_le_pow p.deg (n + 1) (Nat.succ_pos n)
  have hp : p.eval n ≤ (p.coeff + p.const) * (n + 1) ^ p.deg := by
    unfold PolyBound.eval
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_left p.const hpow
    omega
  have hmp : m * p.eval n ≤ (m * (p.coeff + p.const) + 1) * (n + 1) ^ p.deg := by
    calc
      m * p.eval n ≤ m * ((p.coeff + p.const) * (n + 1) ^ p.deg) := Nat.mul_le_mul_left m hp
      _ = (m * (p.coeff + p.const)) * (n + 1) ^ p.deg := by ring
      _ ≤ (m * (p.coeff + p.const) + 1) * (n + 1) ^ p.deg :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
  omega

/-- Concrete unary primitive operations over binary words. -/
inductive UnaryOp : Type
  | notBool
  | wordLen
  | log2Len
  | fst
  | snd
  | listLen
  | popcount
  | heapPrefix
  | incNat
  | decNat
  | bitsMSBToNat
  | lastBool
  | tail
  | rev
  | repFalseOfLen
  deriving DecidableEq, Repr

/-- If `n < 2 ^ k`, then its canonical binary encoding `natToBits n` has length at most `k`. -/
theorem natToBits_length_le_of_lt_two_pow :
    ∀ n k, n < 2 ^ k → (natToBits n).length ≤ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hnk
    cases n with
    | zero => simp [natToBits]
    | succ m =>
      cases k with
      | zero => simp at hnk
      | succ j =>
        rw [natToBits, List.length_cons]
        have hdiv : (m + 1) / 2 < 2 ^ j := by rw [Nat.pow_succ] at hnk; omega
        have hlt' : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        exact Nat.succ_le_succ (ih _ hlt' j hdiv)

/-- Semantics of unary word primitives. -/
def UnaryOp.eval : UnaryOp → Word → Word
  | .notBool, w => [!headBool w]
  | .wordLen, w => natToBits w.length
  | .log2Len, w => natToBits (Nat.log 2 (w.length + 1))
  | .fst, w => fstWord w
  | .snd, w => sndWord w
  | .listLen, w => natToBits (decodeWordList w).length
  | .popcount, w => natToBits (w.count true)
  | .heapPrefix, w => PNP.Beigel91.heapPrefix (natOfBits w)
  | .incNat, w => natToBits (natOfBits w + 1)
  | .decNat, w => natToBits (natOfBits w - 1)
  | .bitsMSBToNat, w => natToBits (PNP.Beigel91.bitsMSBToNat w)
  | .lastBool, w => [w.getLastD false]
  | .tail, w => w.tail
  | .rev, w => w.reverse
  | .repFalseOfLen, w => List.replicate w.length false

/-- Linear length bound for every `UnaryOp`. -/
theorem UnaryOp.eval_length_le (op : UnaryOp) (w : Word) :
    (op.eval w).length ≤ w.length + 1 := by
  cases op with
  | notBool => simp [UnaryOp.eval]
  | wordLen =>
    simp only [UnaryOp.eval]
    exact le_trans (natToBits_length_le w.length) (Nat.le_succ _)
  | log2Len =>
    simp only [UnaryOp.eval]
    have h1 := natToBits_length_le (Nat.log 2 (w.length + 1))
    have h2 : Nat.log 2 (w.length + 1) ≤ w.length + 1 := Nat.log_le_self 2 (w.length + 1)
    omega
  | fst => exact le_trans (fstWord_length_le w) (Nat.le_succ _)
  | snd => exact le_trans (sndWord_length_le w) (Nat.le_succ _)
  | listLen =>
    simp only [UnaryOp.eval]
    have h1 := natToBits_length_le (decodeWordList w).length
    have h2 := decodeWordList_length_le w
    omega
  | popcount =>
    simp only [UnaryOp.eval]
    have h1 := natToBits_length_le (w.count true)
    have h2 : w.count true ≤ w.length := List.count_le_length
    omega
  | heapPrefix =>
    simp only [UnaryOp.eval, PNP.Beigel91.heapPrefix]
    have hlt : natOfBits w < 2 ^ w.length := natOfBits_lt_two_pow w
    have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_pow w.length 2 (by decide)
    have hlen := natToBits_length_le_of_lt_two_pow (natOfBits w + 1) (w.length + 1)
      (by rw [Nat.pow_succ]; omega)
    rw [List.length_tail, List.length_reverse]
    omega
  | incNat =>
    simp only [UnaryOp.eval]
    have hlt := natOfBits_lt_two_pow w
    have h1 : 1 ≤ 2 ^ w.length := Nat.one_le_pow w.length 2 (by decide)
    exact natToBits_length_le_of_lt_two_pow (natOfBits w + 1) (w.length + 1)
      (by rw [Nat.pow_succ]; omega)
  | decNat =>
    simp only [UnaryOp.eval]
    have hlt := natOfBits_lt_two_pow w
    exact le_trans (natToBits_length_le_of_lt_two_pow (natOfBits w - 1) w.length (by omega))
      (Nat.le_succ _)
  | bitsMSBToNat =>
    simp only [UnaryOp.eval]
    exact le_trans (natToBits_length_le_of_lt_two_pow _ _ (bitsMSBToNat_lt_two_pow w))
      (Nat.le_succ _)
  | lastBool => simp [UnaryOp.eval]
  | tail => simp only [UnaryOp.eval, List.length_tail]; omega
  | rev => simp [UnaryOp.eval]
  | repFalseOfLen => simp [UnaryOp.eval]

/-- Concrete binary primitive operations over binary words. -/
inductive BinaryOp : Type
  | pair
  | append
  | eqWord
  | andBool
  | orBool
  | xorBool
  | bitVecLt
  | listNth
  | getBit
  | addNat
  | subNat
  | mulNat
  | ltNat
  | leNat
  | takeWord
  deriving DecidableEq, Repr

/-- Semantics of binary word primitives. -/
def BinaryOp.eval : BinaryOp → Word → Word → Word
  | .pair, a, b => pairWord a b
  | .append, a, b => a ++ b
  | .eqWord, a, b => [a == b]
  | .andBool, a, b => [headBool a && headBool b]
  | .orBool, a, b => [headBool a || headBool b]
  | .xorBool, a, b => [xor (headBool a) (headBool b)]
  | .bitVecLt, a, b => [bitVecLtBool a b]
  | .listNth, a, b => (decodeWordList a).getD (natOfBits b) []
  | .getBit, a, b => [a.getD (natOfBits b) false]
  | .addNat, a, b => natToBits (natOfBits a + natOfBits b)
  | .subNat, a, b => natToBits (natOfBits a - natOfBits b)
  | .mulNat, a, b => natToBits (natOfBits a * natOfBits b)
  | .ltNat, a, b => [decide (natOfBits a < natOfBits b)]
  | .leNat, a, b => [decide (natOfBits a ≤ natOfBits b)]
  | .takeWord, a, b => a.take (natOfBits b)

/-- Linear length bound for every `BinaryOp`. -/
theorem BinaryOp.eval_length_le (op : BinaryOp) (a b : Word) :
    (op.eval a b).length ≤ 2 * a.length + b.length + 1 := by
  cases op with
  | pair => simp [BinaryOp.eval]
  | append => simp [BinaryOp.eval]; omega
  | eqWord => simp [BinaryOp.eval]
  | andBool => simp [BinaryOp.eval]
  | orBool => simp [BinaryOp.eval]
  | xorBool => simp [BinaryOp.eval]
  | bitVecLt => simp [BinaryOp.eval]
  | listNth =>
    simp only [BinaryOp.eval, List.getD_eq_getElem?_getD]
    cases h : (decodeWordList a)[natOfBits b]? with
    | none => simp
    | some w =>
      have hmem : w ∈ decodeWordList a := List.mem_of_getElem? h
      have hle := decodeWordList_mem_length_le hmem
      simp; omega
  | getBit => simp [BinaryOp.eval]
  | addNat =>
    simp only [BinaryOp.eval]
    have ha := natOfBits_lt_two_pow a
    have hb := natOfBits_lt_two_pow b
    have hsum : natOfBits a + natOfBits b < 2 ^ (a.length + b.length + 1) := by
      have h1 : 2 ^ a.length ≤ 2 ^ (a.length + b.length) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
      have h2 : 2 ^ b.length ≤ 2 ^ (a.length + b.length) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
      rw [Nat.pow_succ]
      omega
    have hlen := natToBits_length_le_of_lt_two_pow _ _ hsum
    omega
  | subNat =>
    simp only [BinaryOp.eval]
    have ha := natOfBits_lt_two_pow a
    have hlen := natToBits_length_le_of_lt_two_pow (natOfBits a - natOfBits b) a.length (by omega)
    omega
  | mulNat =>
    simp only [BinaryOp.eval]
    have ha := natOfBits_lt_two_pow a
    have hb := natOfBits_lt_two_pow b
    have hmul : natOfBits a * natOfBits b < 2 ^ (a.length + b.length) := by
      rw [Nat.pow_add]
      have h1 : natOfBits a * natOfBits b < 2 ^ a.length * (natOfBits b + 1) := by
        calc
          natOfBits a * natOfBits b ≤ natOfBits a * (natOfBits b + 1) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
          _ < 2 ^ a.length * (natOfBits b + 1) :=
            Nat.mul_lt_mul_of_pos_right ha (Nat.succ_pos _)
      have h2 : 2 ^ a.length * (natOfBits b + 1) ≤ 2 ^ a.length * 2 ^ b.length :=
        Nat.mul_le_mul_left _ hb
      omega
    have hlen := natToBits_length_le_of_lt_two_pow _ _ hmul
    omega
  | ltNat => simp [BinaryOp.eval]
  | leNat => simp [BinaryOp.eval]
  | takeWord =>
    simp only [BinaryOp.eval, List.length_take]
    omega

/-- Concrete Cobham-style syntactic polynomial-time oracle programs.
Every loop, list-construction, and word-replication construct carries an explicit syntactic
`PolyBound` clamp, guaranteeing uniform oracle-independent polynomial time, output length,
and oracle-query length bounds. -/
inductive OracleProg : Type
  | input
  | constWord (w : Word)
  | polyEval (p : PolyBound)
  | unOp (op : UnaryOp) (p : OracleProg)
  | binOp (op : BinaryOp) (p q : OracleProg)
  | comp (f g : OracleProg)
  | ite (c t e : OracleProg)
  | query (sub : OracleProg)
  | pow2Sub1 (bound : PolyBound) (kProg : OracleProg)
  | repFalse (bound : PolyBound) (nProg : OracleProg)
  | mkList (bound : PolyBound) (countP elemP : OracleProg)
  | allRange (bound : PolyBound) (countP predP : OracleProg)
  | iter (stepBound lenBound : PolyBound) (stepsP initP stepP : OracleProg)
  deriving DecidableEq, Repr

/-- Helper executing clamped bounded iteration for `OracleProg.iter`. -/
def iterAux (stepFn : Nat → Word → Word) (maxLen : Nat) : Nat → Word → Word
  | 0, s => s.take maxLen
  | n + 1, s => (stepFn n (iterAux stepFn maxLen n s)).take maxLen

/-- Output length of `iterAux` is always at most `maxLen`. -/
theorem iterAux_length_le (stepFn : Nat → Word → Word) (maxLen : Nat) (n : Nat) (s : Word) :
    (iterAux stepFn maxLen n s).length ≤ maxLen := by
  cases n <;> simp [iterAux]

/-- Operational semantics of `OracleProg` relative to an oracle `A`. -/
def OracleProg.eval : OracleProg → Oracle → Word → Word
  | .input, _, x => x
  | .constWord w, _, _ => w
  | .polyEval p, _, x => natToBits (p.eval x.length)
  | .unOp op p, A, x => op.eval (p.eval A x)
  | .binOp op p q, A, x => op.eval (p.eval A x) (q.eval A x)
  | .comp f g, A, x => f.eval A (g.eval A x)
  | .ite c t e, A, x => if headBool (c.eval A x) then t.eval A x else e.eval A x
  | .query sub, A, x => [A (sub.eval A x)]
  | .pow2Sub1 bound kP, A, x =>
    natToBits (min (2 ^ natOfBits (kP.eval A x) - 1) (bound.eval x.length))
  | .repFalse bound nP, A, x =>
    List.replicate (min (natOfBits (nP.eval A x)) (bound.eval x.length)) false
  | .mkList bound countP elemP, A, x =>
    let m := min (natOfBits (countP.eval A x)) (bound.eval x.length)
    encodeWordList ((List.range m).map fun i => elemP.eval A (pairWord x (natToBits i)))
  | .allRange bound countP predP, A, x =>
    let m := min (natOfBits (countP.eval A x)) (bound.eval x.length)
    [(List.range m).all fun i => headBool (predP.eval A (pairWord x (natToBits i)))]
  | .iter stepB lenB stepsP initP stepP, A, x =>
    let nSteps := min (natOfBits (stepsP.eval A x)) (stepB.eval x.length)
    let maxLen := lenB.eval x.length
    iterAux (fun i s => stepP.eval A (pairWord x (pairWord (natToBits i) s)))
      maxLen nSteps (initP.eval A x)

/-- Boolean decision output of an `OracleProg`. -/
def OracleProg.evalBool (p : OracleProg) (A : Oracle) (x : Word) : Bool :=
  headBool (p.eval A x)

/-- Replaces every oracle query with the constant `[false]`, yielding an oracle-free program
whose behavior on every oracle `A` matches `p.eval emptyOracle`. -/
def OracleProg.stripOracle : OracleProg → OracleProg
  | .input => .input
  | .constWord w => .constWord w
  | .polyEval p => .polyEval p
  | .unOp op p => .unOp op p.stripOracle
  | .binOp op p q => .binOp op p.stripOracle q.stripOracle
  | .comp f g => .comp f.stripOracle g.stripOracle
  | .ite c t e => .ite c.stripOracle t.stripOracle e.stripOracle
  | .query _ => .constWord [false]
  | .pow2Sub1 b kP => .pow2Sub1 b kP.stripOracle
  | .repFalse b nP => .repFalse b nP.stripOracle
  | .mkList b cP eP => .mkList b cP.stripOracle eP.stripOracle
  | .allRange b cP pP => .allRange b cP.stripOracle pP.stripOracle
  | .iter sb lb sP iP stP => .iter sb lb sP.stripOracle iP.stripOracle stP.stripOracle

private theorem iterAux_congr {f g : Nat → Word → Word} {maxLen : Nat}
    (h : ∀ i s, f i s = g i s) (n : Nat) (s : Word) :
    iterAux f maxLen n s = iterAux g maxLen n s := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [iterAux, ih, h]

/-- `p.stripOracle` evaluates identically on any oracle `A` to `p` on `emptyOracle`. -/
@[simp] theorem OracleProg.eval_stripOracle (p : OracleProg) (A : Oracle) :
    ∀ x, p.stripOracle.eval A x = p.eval emptyOracle x := by
  induction p with
  | input => intro x; rfl
  | constWord w => intro x; rfl
  | polyEval p => intro x; rfl
  | unOp op p ih => intro x; simp [OracleProg.stripOracle, OracleProg.eval, ih]
  | binOp op p q ihp ihq => intro x; simp [OracleProg.stripOracle, OracleProg.eval, ihp, ihq]
  | comp f g ihf ihg => intro x; simp [OracleProg.stripOracle, OracleProg.eval, ihf, ihg]
  | ite c t e ihc iht ihe => intro x; simp [OracleProg.stripOracle, OracleProg.eval, ihc, iht, ihe]
  | query sub _ => intro x; rfl
  | pow2Sub1 b kP ih => intro x; simp [OracleProg.stripOracle, OracleProg.eval, ih]
  | repFalse b nP ih => intro x; simp [OracleProg.stripOracle, OracleProg.eval, ih]
  | mkList b cP eP ihc ihe =>
    intro x
    simp only [OracleProg.stripOracle, OracleProg.eval, ihc]
    congr 1
    apply List.map_congr_left
    intro i _
    exact ihe _
  | allRange b cP pP ihc ihp =>
    intro x
    simp only [OracleProg.stripOracle, OracleProg.eval, ihc]
    have hall : ∀ (xs : List Nat),
        (xs.all fun i => headBool (pP.stripOracle.eval A (pairWord x (natToBits i)))) =
        (xs.all fun i => headBool (pP.eval emptyOracle (pairWord x (natToBits i)))) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a rest ih => simp [ihp]
    rw [hall]
  | iter sb lb sP iP stP ihs ihi ihst =>
    intro x
    simp only [OracleProg.stripOracle, OracleProg.eval, ihs, ihi]
    exact iterAux_congr (fun i s => ihst _) _ _

/-- `stripOracle` preserves `evalBool` relative to `emptyOracle`. -/
@[simp] theorem OracleProg.evalBool_stripOracle (p : OracleProg) (A : Oracle) (x : Word) :
    p.stripOracle.evalBool A x = p.evalBool emptyOracle x := by
  simp [OracleProg.evalBool]

/-- Explicit step cost model charging every word operation, oracle query, and iteration step. -/
def OracleProg.cost : OracleProg → Oracle → Word → Nat
  | .input, _, x => x.length + 1
  | .constWord w, _, _ => w.length + 1
  | .polyEval p, _, x => p.eval x.length + 1
  | .unOp _ p, A, x => p.cost A x + (p.eval A x).length + 1
  | .binOp _ p q, A, x => p.cost A x + q.cost A x + (p.eval A x).length + (q.eval A x).length + 1
  | .comp f g, A, x => g.cost A x + f.cost A (g.eval A x) + 1
  | .ite c t e, A, x =>
    c.cost A x + (if headBool (c.eval A x) then t.cost A x else e.cost A x) + 1
  | .query sub, A, x => sub.cost A x + (sub.eval A x).length + 1
  | .pow2Sub1 bound kP, A, x => kP.cost A x + bound.eval x.length + 1
  | .repFalse bound nP, A, x => nP.cost A x + bound.eval x.length + 1
  | .mkList bound countP elemP, A, x =>
    let m := min (natOfBits (countP.eval A x)) (bound.eval x.length)
    countP.cost A x +
      ((List.range m).map fun i =>
        elemP.cost A (pairWord x (natToBits i)) +
          2 * (elemP.eval A (pairWord x (natToBits i))).length + 2).sum + 1
  | .allRange bound countP predP, A, x =>
    let m := min (natOfBits (countP.eval A x)) (bound.eval x.length)
    countP.cost A x +
      ((List.range m).map fun i => predP.cost A (pairWord x (natToBits i)) + 1).sum + 1
  | .iter stepB lenB stepsP initP stepP, A, x =>
    let nSteps := min (natOfBits (stepsP.eval A x)) (stepB.eval x.length)
    let maxLen := lenB.eval x.length
    let stepFn := fun i s => stepP.eval A (pairWord x (pairWord (natToBits i) s))
    stepsP.cost A x + initP.cost A x +
      ((List.range nSteps).map fun i =>
        let s := iterAux stepFn maxLen i (initP.eval A x)
        stepP.cost A (pairWord x (pairWord (natToBits i) s)) + maxLen + 1).sum + 1

/-- Exact list of oracle queries issued during execution of `p` on `(A, x)`. -/
def OracleProg.touchedQueries : OracleProg → Oracle → Word → List Word
  | .input, _, _ => []
  | .constWord _, _, _ => []
  | .polyEval _, _, _ => []
  | .unOp _ p, A, x => p.touchedQueries A x
  | .binOp _ p q, A, x => p.touchedQueries A x ++ q.touchedQueries A x
  | .comp f g, A, x => g.touchedQueries A x ++ f.touchedQueries A (g.eval A x)
  | .ite c t e, A, x =>
    c.touchedQueries A x ++ (if headBool (c.eval A x) then t.touchedQueries A x else e.touchedQueries A x)
  | .query sub, A, x => sub.eval A x :: sub.touchedQueries A x
  | .pow2Sub1 _ kP, A, x => kP.touchedQueries A x
  | .repFalse _ nP, A, x => nP.touchedQueries A x
  | .mkList bound countP elemP, A, x =>
    let m := min (natOfBits (countP.eval A x)) (bound.eval x.length)
    countP.touchedQueries A x ++
      (List.range m).flatMap fun i => elemP.touchedQueries A (pairWord x (natToBits i))
  | .allRange bound countP predP, A, x =>
    let m := min (natOfBits (countP.eval A x)) (bound.eval x.length)
    countP.touchedQueries A x ++
      (List.range m).flatMap fun i => predP.touchedQueries A (pairWord x (natToBits i))
  | .iter stepB lenB stepsP initP stepP, A, x =>
    let nSteps := min (natOfBits (stepsP.eval A x)) (stepB.eval x.length)
    let maxLen := lenB.eval x.length
    let stepFn := fun i s => stepP.eval A (pairWord x (pairWord (natToBits i) s))
    stepsP.touchedQueries A x ++ initP.touchedQueries A x ++
      (List.range nSteps).flatMap fun i =>
        let s := iterAux stepFn maxLen i (initP.eval A x)
        stepP.touchedQueries A (pairWord x (pairWord (natToBits i) s))

/-- `stripOracle` issues zero oracle queries on every input and oracle. -/
@[simp] theorem OracleProg.touchedQueries_stripOracle (p : OracleProg) (A : Oracle) :
    ∀ x, p.stripOracle.touchedQueries A x = [] := by
  induction p with
  | input => intro _; rfl
  | constWord _ => intro _; rfl
  | polyEval _ => intro _; rfl
  | unOp _ p ih => intro x; exact ih x
  | binOp _ p q ihp ihq => intro x; simp [OracleProg.stripOracle, OracleProg.touchedQueries, ihp, ihq]
  | comp f g ihf ihg => intro x; simp [OracleProg.stripOracle, OracleProg.touchedQueries, ihf, ihg]
  | ite c t e ihc iht ihe =>
    intro x; simp only [OracleProg.stripOracle, OracleProg.touchedQueries, ihc]
    split_ifs <;> simp [iht, ihe]
  | query _ _ => intro _; rfl
  | pow2Sub1 _ _ ih => intro x; exact ih x
  | repFalse _ _ ih => intro x; exact ih x
  | mkList _ cP eP ihc ihe =>
    intro x
    simp [OracleProg.stripOracle, OracleProg.touchedQueries, ihc, ihe]
  | allRange _ cP pP ihc ihp =>
    intro x
    simp [OracleProg.stripOracle, OracleProg.touchedQueries, ihc, ihp]
  | iter _ _ sP iP stP ihs ihi ihst =>
    intro x
    simp [OracleProg.stripOracle, OracleProg.touchedQueries, ihs, ihi, ihst]

private theorem sum_map_le_of_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    omega

private theorem sum_map_const_bound {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ a ∈ xs, f a ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    omega

private theorem length_flatMap_le_sum_map {α β : Type} (xs : List α) (f : α → List β) :
    (xs.flatMap f).length = (xs.map fun a => (f a).length).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [List.flatMap_cons, ih]

/-- The number of oracle queries issued during execution is bounded by the step cost. -/
theorem OracleProg.touchedQueries_length_le_cost (p : OracleProg) (A : Oracle) :
    ∀ x, (p.touchedQueries A x).length ≤ p.cost A x := by
  induction p with
  | input => intro _; simp [OracleProg.touchedQueries, OracleProg.cost]
  | constWord _ => intro _; simp [OracleProg.touchedQueries, OracleProg.cost]
  | polyEval _ => intro _; simp [OracleProg.touchedQueries, OracleProg.cost]
  | unOp _ p ih =>
    intro x; simp only [OracleProg.touchedQueries, OracleProg.cost]; have := ih x; omega
  | binOp _ p q ihp ihq =>
    intro x
    simp only [OracleProg.touchedQueries, OracleProg.cost, List.length_append]
    have hp := ihp x; have hq := ihq x; omega
  | comp f g ihf ihg =>
    intro x
    simp only [OracleProg.touchedQueries, OracleProg.cost, List.length_append]
    have hg := ihg x; have hf := ihf (g.eval A x); omega
  | ite c t e ihc iht ihe =>
    intro x
    simp only [OracleProg.touchedQueries, OracleProg.cost, List.length_append]
    have hc := ihc x
    split_ifs
    · have ht := iht x; omega
    · have he := ihe x; omega
  | query sub ih =>
    intro x
    simp only [OracleProg.touchedQueries, OracleProg.cost, List.length_cons]
    have := ih x; omega
  | pow2Sub1 _ kP ih =>
    intro x; simp only [OracleProg.touchedQueries, OracleProg.cost]; have := ih x; omega
  | repFalse _ nP ih =>
    intro x; simp only [OracleProg.touchedQueries, OracleProg.cost]; have := ih x; omega
  | mkList b cP eP ihc ihe =>
    intro x
    simp only [OracleProg.touchedQueries, OracleProg.cost, List.length_append,
      length_flatMap_le_sum_map]
    have hc := ihc x
    have hs := sum_map_le_of_le (List.range (min (natOfBits (cP.eval A x)) (b.eval x.length)))
      (fun i => (eP.touchedQueries A (pairWord x (natToBits i))).length)
      (fun i => eP.cost A (pairWord x (natToBits i)) +
        2 * (eP.eval A (pairWord x (natToBits i))).length + 2)
      (fun i _ => by have := ihe (pairWord x (natToBits i)); omega)
    omega
  | allRange b cP pP ihc ihp =>
    intro x
    simp only [OracleProg.touchedQueries, OracleProg.cost, List.length_append,
      length_flatMap_le_sum_map]
    have hc := ihc x
    have hs := sum_map_le_of_le (List.range (min (natOfBits (cP.eval A x)) (b.eval x.length)))
      (fun i => (pP.touchedQueries A (pairWord x (natToBits i))).length)
      (fun i => pP.cost A (pairWord x (natToBits i)) + 1)
      (fun i _ => by have := ihp (pairWord x (natToBits i)); omega)
    omega
  | iter sb lb sP iP stP ihs ihi ihst =>
    intro x
    simp only [OracleProg.touchedQueries, OracleProg.cost, List.length_append,
      length_flatMap_le_sum_map]
    have hs1 := ihs x; have hi1 := ihi x
    have hsum := sum_map_le_of_le (List.range (min (natOfBits (sP.eval A x)) (sb.eval x.length)))
      (fun i => (stP.touchedQueries A (pairWord x (pairWord (natToBits i)
        (iterAux (fun j s => stP.eval A (pairWord x (pairWord (natToBits j) s)))
          (lb.eval x.length) i (iP.eval A x))))).length)
      (fun i => stP.cost A (pairWord x (pairWord (natToBits i)
        (iterAux (fun j s => stP.eval A (pairWord x (pairWord (natToBits j) s)))
          (lb.eval x.length) i (iP.eval A x)))) + lb.eval x.length + 1)
      (fun i _ => by
        have := ihst (pairWord x (pairWord (natToBits i)
          (iterAux (fun j s => stP.eval A (pairWord x (pairWord (natToBits j) s)))
            (lb.eval x.length) i (iP.eval A x))))
        omega)
    omega

/-- Syntactic uniform polynomial upper bound on output length, step cost, query count, and
maximum oracle-query length for every `OracleProg`. -/
def OracleProg.polyBound : OracleProg → PolyBound
  | .input => PolyBound.linear 1 0
  | .constWord w => PolyBound.ofConst (w.length + 1)
  | .polyEval p => p.add (PolyBound.ofConst 1)
  | .unOp _ p => (p.polyBound.add p.polyBound).add (PolyBound.ofConst 1)
  | .binOp _ p q =>
    ((p.polyBound.add p.polyBound).add (p.polyBound.add q.polyBound)).add
      (q.polyBound.add (PolyBound.ofConst 1))
  | .comp f g => (g.polyBound.add (f.polyBound.comp g.polyBound)).add (PolyBound.ofConst 1)
  | .ite c t e =>
    (c.polyBound.add (t.polyBound.add e.polyBound)).add (PolyBound.ofConst 1)
  | .query sub => (sub.polyBound.add sub.polyBound).add (PolyBound.ofConst 1)
  | .pow2Sub1 b kP => (kP.polyBound.add b).add (PolyBound.ofConst 1)
  | .repFalse b nP => (nP.polyBound.add b).add (PolyBound.ofConst 1)
  | .mkList b cP eP =>
    let argB := (PolyBound.linear 2 1).add b
    let bodyB := eP.polyBound.comp argB
    let perItem := (bodyB.add (bodyB.add bodyB)).add (PolyBound.ofConst 2)
    (cP.polyBound.add (b.mul perItem)).add (PolyBound.ofConst 1)
  | .allRange b cP pP =>
    let argB := (PolyBound.linear 2 1).add b
    let bodyB := (pP.polyBound.comp argB).add (PolyBound.ofConst 1)
    (cP.polyBound.add (b.mul bodyB)).add (PolyBound.ofConst 1)
  | .iter sb lb sP iP stP =>
    let argB := (PolyBound.linear 2 2).add ((sb.add sb).add lb)
    let bodyB := ((stP.polyBound.comp argB).add lb).add (PolyBound.ofConst 1)
    ((sP.polyBound.add iP.polyBound).add (sb.mul bodyB)).add (lb.add (PolyBound.ofConst 1))

/-- **Universal Polynomial Clock & Query-Length Theorem (`OracleProg.polyBound_spec`):**
For every program `p`, oracle `A`, and input `x`, `p.polyBound.eval x.length` uniformly bounds:
(1) output length, (2) step cost, (3) oracle query count, and (4) length of every query touched. -/
theorem OracleProg.polyBound_spec (p : OracleProg) (A : Oracle) :
    ∀ x,
      (p.eval A x).length ≤ p.polyBound.eval x.length ∧
      p.cost A x ≤ p.polyBound.eval x.length ∧
      (∀ q ∈ p.touchedQueries A x, q.length ≤ p.polyBound.eval x.length) := by
  induction p with
  | input =>
    intro x
    simp [OracleProg.eval, OracleProg.cost, OracleProg.touchedQueries, OracleProg.polyBound]
  | constWord w =>
    intro x
    simp [OracleProg.eval, OracleProg.cost, OracleProg.touchedQueries, OracleProg.polyBound]
  | polyEval p =>
    intro x
    have hadd := PolyBound.add_eval_ge p (PolyBound.ofConst 1) x.length
    simp only [PolyBound.eval_ofConst] at hadd
    have hlen := natToBits_length_le (p.eval x.length)
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.touchedQueries, OracleProg.polyBound,
      List.not_mem_nil, false_implies, implies_true, and_true]
    omega
  | unOp op p ih =>
    intro x
    rcases ih x with ⟨hlen, hcost, hq⟩
    have h1 := PolyBound.add_eval_ge (p.polyBound.add p.polyBound) (PolyBound.ofConst 1) x.length
    have h2 := PolyBound.add_eval_ge p.polyBound p.polyBound x.length
    simp only [PolyBound.eval_ofConst] at h1
    have uop := op.eval_length_le (p.eval A x)
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.touchedQueries, OracleProg.polyBound]
    refine ⟨by omega, by omega, fun q hqm => le_trans (hq q hqm) (by omega)⟩
  | binOp op p q ihp ihq =>
    intro x
    rcases ihp x with ⟨hlenp, hcostp, hqp⟩
    rcases ihq x with ⟨hlenq, hcostq, hqq⟩
    have h1 := PolyBound.add_eval_ge
      ((p.polyBound.add p.polyBound).add (p.polyBound.add q.polyBound))
      (q.polyBound.add (PolyBound.ofConst 1)) x.length
    have h2 := PolyBound.add_eval_ge (p.polyBound.add p.polyBound) (p.polyBound.add q.polyBound) x.length
    have h3 := PolyBound.add_eval_ge p.polyBound p.polyBound x.length
    have h4 := PolyBound.add_eval_ge p.polyBound q.polyBound x.length
    have h5 := PolyBound.add_eval_ge q.polyBound (PolyBound.ofConst 1) x.length
    simp only [PolyBound.eval_ofConst] at h5
    have bop := op.eval_length_le (p.eval A x) (q.eval A x)
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.touchedQueries, OracleProg.polyBound,
      List.mem_append]
    refine ⟨by omega, by omega, fun u hu => ?_⟩
    rcases hu with hup | huq
    · exact le_trans (hqp u hup) (by omega)
    · exact le_trans (hqq u huq) (by omega)
  | comp f g ihf ihg =>
    intro x
    rcases ihg x with ⟨hleng, hcostg, hqg⟩
    rcases ihf (g.eval A x) with ⟨hlenf, hcostf, hqf⟩
    have hmono := f.polyBound.eval_mono hleng
    have hcomp := PolyBound.comp_eval_ge f.polyBound g.polyBound x.length
    have h1 := PolyBound.add_eval_ge (g.polyBound.add (f.polyBound.comp g.polyBound))
      (PolyBound.ofConst 1) x.length
    have h2 := PolyBound.add_eval_ge g.polyBound (f.polyBound.comp g.polyBound) x.length
    simp only [PolyBound.eval_ofConst] at h1
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.touchedQueries, OracleProg.polyBound,
      List.mem_append]
    refine ⟨by omega, by omega, fun u hu => ?_⟩
    rcases hu with hug | huf
    · exact le_trans (hqg u hug) (by omega)
    · exact le_trans (hqf u huf) (by omega)
  | ite c t e ihc iht ihe =>
    intro x
    rcases ihc x with ⟨_, hcostc, hqc⟩
    rcases iht x with ⟨hlent, hcostt, hqt⟩
    rcases ihe x with ⟨hlene, hcoste, hqe⟩
    have h1 := PolyBound.add_eval_ge (c.polyBound.add (t.polyBound.add e.polyBound))
      (PolyBound.ofConst 1) x.length
    have h2 := PolyBound.add_eval_ge c.polyBound (t.polyBound.add e.polyBound) x.length
    have h3 := PolyBound.add_eval_ge t.polyBound e.polyBound x.length
    simp only [PolyBound.eval_ofConst] at h1
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.touchedQueries, OracleProg.polyBound]
    split_ifs
    · refine ⟨by omega, by omega, fun u hu => ?_⟩
      simp only [List.mem_append] at hu
      rcases hu with huc | hut
      · exact le_trans (hqc u huc) (by omega)
      · exact le_trans (hqt u hut) (by omega)
    · refine ⟨by omega, by omega, fun u hu => ?_⟩
      simp only [List.mem_append] at hu
      rcases hu with huc | hue
      · exact le_trans (hqc u huc) (by omega)
      · exact le_trans (hqe u hue) (by omega)
  | query sub ih =>
    intro x
    rcases ih x with ⟨hlen, hcost, hq⟩
    have h1 := PolyBound.add_eval_ge (sub.polyBound.add sub.polyBound) (PolyBound.ofConst 1) x.length
    have h2 := PolyBound.add_eval_ge sub.polyBound sub.polyBound x.length
    simp only [PolyBound.eval_ofConst] at h1
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.touchedQueries, OracleProg.polyBound,
      List.length_singleton, List.mem_cons]
    refine ⟨by omega, by omega, fun u hu => ?_⟩
    rcases hu with rfl | hum
    · omega
    · exact le_trans (hq u hum) (by omega)
  | pow2Sub1 b kP ih =>
    intro x
    rcases ih x with ⟨_, hcost, hq⟩
    have h1 := PolyBound.add_eval_ge (kP.polyBound.add b) (PolyBound.ofConst 1) x.length
    have h2 := PolyBound.add_eval_ge kP.polyBound b x.length
    simp only [PolyBound.eval_ofConst] at h1
    have hlen : (natToBits (min (2 ^ natOfBits (kP.eval A x) - 1) (b.eval x.length))).length ≤
        b.eval x.length :=
      le_trans (natToBits_length_le _) (Nat.min_le_right _ _)
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.touchedQueries, OracleProg.polyBound]
    exact ⟨by omega, by omega, fun u hu => le_trans (hq u hu) (by omega)⟩
  | repFalse b nP ih =>
    intro x
    rcases ih x with ⟨_, hcost, hq⟩
    have h1 := PolyBound.add_eval_ge (nP.polyBound.add b) (PolyBound.ofConst 1) x.length
    have h2 := PolyBound.add_eval_ge nP.polyBound b x.length
    simp only [PolyBound.eval_ofConst] at h1
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.touchedQueries, OracleProg.polyBound,
      List.length_replicate]
    have hmin := Nat.min_le_right (natOfBits (nP.eval A x)) (b.eval x.length)
    exact ⟨by omega, by omega, fun u hu => le_trans (hq u hu) (by omega)⟩
  | mkList b cP eP ihc ihe =>
    intro x
    rcases ihc x with ⟨_, hcostc, hqc⟩
    let m := min (natOfBits (cP.eval A x)) (b.eval x.length)
    have hm : m ≤ b.eval x.length := Nat.min_le_right _ _
    let argB := (PolyBound.linear 2 1).add b
    let bodyB := eP.polyBound.comp argB
    let perItem := (bodyB.add (bodyB.add bodyB)).add (PolyBound.ofConst 2)
    have harg : ∀ i < m, (pairWord x (natToBits i)).length ≤ argB.eval x.length := by
      intro i hi
      have h1 := PolyBound.add_eval_ge (PolyBound.linear 2 1) b x.length
      simp only [PolyBound.eval_linear] at h1
      have h2 := natToBits_length_le i
      simp only [pairWord_length]
      dsimp only [argB]
      omega
    have hbody : ∀ i < m,
        (eP.eval A (pairWord x (natToBits i))).length ≤ bodyB.eval x.length ∧
        eP.cost A (pairWord x (natToBits i)) ≤ bodyB.eval x.length ∧
        ∀ q ∈ eP.touchedQueries A (pairWord x (natToBits i)), q.length ≤ bodyB.eval x.length := by
      intro i hi
      rcases ihe (pairWord x (natToBits i)) with ⟨hl, hc, hqi⟩
      have hmo := eP.polyBound.eval_mono (harg i hi)
      have hcp := PolyBound.comp_eval_ge eP.polyBound argB x.length
      exact ⟨le_trans hl (le_trans hmo hcp), le_trans hc (le_trans hmo hcp),
        fun q hqm => le_trans (hqi q hqm) (le_trans hmo hcp)⟩
    have hper : 3 * bodyB.eval x.length + 2 ≤ perItem.eval x.length := by
      have h1 := PolyBound.add_eval_ge (bodyB.add (bodyB.add bodyB)) (PolyBound.ofConst 2) x.length
      have h2 := PolyBound.add_eval_ge bodyB (bodyB.add bodyB) x.length
      have h3 := PolyBound.add_eval_ge bodyB bodyB x.length
      simp only [PolyBound.eval_ofConst] at h1
      dsimp only [perItem]
      omega
    have htot : cP.polyBound.eval x.length + b.eval x.length * perItem.eval x.length + 1 ≤
        (OracleProg.mkList b cP eP).polyBound.eval x.length := by
      change cP.polyBound.eval x.length + b.eval x.length * perItem.eval x.length + 1 ≤
        ((cP.polyBound.add (b.mul perItem)).add (PolyBound.ofConst 1)).eval x.length
      have h1 := PolyBound.add_eval_ge (cP.polyBound.add (b.mul perItem)) (PolyBound.ofConst 1) x.length
      have h2 := PolyBound.add_eval_ge cP.polyBound (b.mul perItem) x.length
      have h3 := PolyBound.mul_eval_ge b perItem x.length
      simp only [PolyBound.eval_ofConst] at h1
      omega
    have hlen : (encodeWordList ((List.range m).map fun i => eP.eval A (pairWord x (natToBits i)))).length ≤
        (OracleProg.mkList b cP eP).polyBound.eval x.length := by
      have h1 := encodeWordList_length_le
        ((List.range m).map fun i => eP.eval A (pairWord x (natToBits i)))
        (bodyB.eval x.length) (by
          intro w hw
          simp only [List.mem_map, List.mem_range] at hw
          rcases hw with ⟨i, hi, rfl⟩
          exact (hbody i hi).1)
      simp only [List.length_map, List.length_range] at h1
      have h2 : m * (2 * bodyB.eval x.length + 2) ≤ b.eval x.length * perItem.eval x.length :=
        Nat.mul_le_mul hm (by omega)
      omega
    have hcost : (OracleProg.mkList b cP eP).cost A x ≤
        (OracleProg.mkList b cP eP).polyBound.eval x.length := by
      change cP.cost A x +
        ((List.range m).map fun i =>
          eP.cost A (pairWord x (natToBits i)) +
            2 * (eP.eval A (pairWord x (natToBits i))).length + 2).sum + 1 ≤ _
      have hsum := sum_map_const_bound (List.range m)
        (fun i => eP.cost A (pairWord x (natToBits i)) +
          2 * (eP.eval A (pairWord x (natToBits i))).length + 2)
        (perItem.eval x.length)
        (fun i hi => by
          rw [List.mem_range] at hi
          have hb := hbody i hi
          omega)
      simp only [List.length_range] at hsum
      have hmul : m * perItem.eval x.length ≤ b.eval x.length * perItem.eval x.length :=
        Nat.mul_le_mul_right _ hm
      omega
    refine ⟨hlen, hcost, fun q hqm => ?_⟩
    simp only [OracleProg.touchedQueries, List.mem_append, List.mem_flatMap, List.mem_range] at hqm
    rcases hqm with hqc' | ⟨i, hi, hqe'⟩
    · exact le_trans (hqc q hqc') (by omega)
    · have hb := (hbody i hi).2.2 q hqe'
      have hb_pos : 1 ≤ b.eval x.length := by omega
      have hle : bodyB.eval x.length ≤ b.eval x.length * perItem.eval x.length := by
        calc
          bodyB.eval x.length ≤ 1 * perItem.eval x.length := by omega
          _ ≤ b.eval x.length * perItem.eval x.length := Nat.mul_le_mul_right _ hb_pos
      omega
  | allRange b cP pP ihc ihp =>
    intro x
    rcases ihc x with ⟨_, hcostc, hqc⟩
    let m := min (natOfBits (cP.eval A x)) (b.eval x.length)
    have hm : m ≤ b.eval x.length := Nat.min_le_right _ _
    let argB := (PolyBound.linear 2 1).add b
    let bodyB := (pP.polyBound.comp argB).add (PolyBound.ofConst 1)
    have harg : ∀ i < m, (pairWord x (natToBits i)).length ≤ argB.eval x.length := by
      intro i hi
      have h1 := PolyBound.add_eval_ge (PolyBound.linear 2 1) b x.length
      simp only [PolyBound.eval_linear] at h1
      have h2 := natToBits_length_le i
      simp only [pairWord_length]
      dsimp only [argB]
      omega
    have hbody : ∀ i < m,
        pP.cost A (pairWord x (natToBits i)) + 1 ≤ bodyB.eval x.length ∧
        ∀ q ∈ pP.touchedQueries A (pairWord x (natToBits i)), q.length ≤ bodyB.eval x.length := by
      intro i hi
      rcases ihp (pairWord x (natToBits i)) with ⟨_, hc, hqi⟩
      have hmo := pP.polyBound.eval_mono (harg i hi)
      have hcp := PolyBound.comp_eval_ge pP.polyBound argB x.length
      have hadd := PolyBound.add_eval_ge (pP.polyBound.comp argB) (PolyBound.ofConst 1) x.length
      simp only [PolyBound.eval_ofConst] at hadd
      dsimp only [bodyB]
      exact ⟨by omega, fun q hqm => le_trans (hqi q hqm) (by omega)⟩
    have htot : cP.polyBound.eval x.length + b.eval x.length * bodyB.eval x.length + 1 ≤
        (OracleProg.allRange b cP pP).polyBound.eval x.length := by
      change cP.polyBound.eval x.length + b.eval x.length * bodyB.eval x.length + 1 ≤
        ((cP.polyBound.add (b.mul bodyB)).add (PolyBound.ofConst 1)).eval x.length
      have h1 := PolyBound.add_eval_ge (cP.polyBound.add (b.mul bodyB)) (PolyBound.ofConst 1) x.length
      have h2 := PolyBound.add_eval_ge cP.polyBound (b.mul bodyB) x.length
      have h3 := PolyBound.mul_eval_ge b bodyB x.length
      simp only [PolyBound.eval_ofConst] at h1
      omega
    have hcost : (OracleProg.allRange b cP pP).cost A x ≤
        (OracleProg.allRange b cP pP).polyBound.eval x.length := by
      change cP.cost A x +
        ((List.range m).map fun i => pP.cost A (pairWord x (natToBits i)) + 1).sum + 1 ≤ _
      have hsum := sum_map_const_bound (List.range m)
        (fun i => pP.cost A (pairWord x (natToBits i)) + 1)
        (bodyB.eval x.length)
        (fun i hi => (hbody i (List.mem_range.mp hi)).1)
      simp only [List.length_range] at hsum
      have hmul := Nat.mul_le_mul_right (bodyB.eval x.length) hm
      omega
    refine ⟨by simp [OracleProg.eval]; omega, hcost, fun q hqm => ?_⟩
    simp only [OracleProg.touchedQueries, List.mem_append, List.mem_flatMap, List.mem_range] at hqm
    rcases hqm with hqc' | ⟨i, hi, hqp'⟩
    · exact le_trans (hqc q hqc') (by omega)
    · have hb := (hbody i hi).2 q hqp'
      have hb_pos : 1 ≤ b.eval x.length := by omega
      have hle : bodyB.eval x.length ≤ b.eval x.length * bodyB.eval x.length := by
        calc
          bodyB.eval x.length = 1 * bodyB.eval x.length := by omega
          _ ≤ b.eval x.length * bodyB.eval x.length := Nat.mul_le_mul_right _ hb_pos
      omega
  | iter sb lb sP iP stP ihs ihi ihst =>
    intro x
    rcases ihs x with ⟨_, hcosts, hqs⟩
    rcases ihi x with ⟨_, hcosti, hqi⟩
    let nSteps := min (natOfBits (sP.eval A x)) (sb.eval x.length)
    have hn : nSteps ≤ sb.eval x.length := Nat.min_le_right _ _
    let maxLen := lb.eval x.length
    let stepFn := fun i s => stP.eval A (pairWord x (pairWord (natToBits i) s))
    let argB := (PolyBound.linear 2 2).add ((sb.add sb).add lb)
    let bodyB := ((stP.polyBound.comp argB).add lb).add (PolyBound.ofConst 1)
    have harg : ∀ i < nSteps,
        (pairWord x (pairWord (natToBits i) (iterAux stepFn maxLen i (iP.eval A x)))).length ≤
          argB.eval x.length := by
      intro i hi
      have h1 := PolyBound.add_eval_ge (PolyBound.linear 2 2) ((sb.add sb).add lb) x.length
      have h2 := PolyBound.add_eval_ge (sb.add sb) lb x.length
      have h3 := PolyBound.add_eval_ge sb sb x.length
      simp only [PolyBound.eval_linear] at h1
      have hi_len := natToBits_length_le i
      have hs_len := iterAux_length_le stepFn maxLen i (iP.eval A x)
      simp only [pairWord_length]
      dsimp only [argB, maxLen] at *
      omega
    have hbody : ∀ i < nSteps,
        stP.cost A (pairWord x (pairWord (natToBits i) (iterAux stepFn maxLen i (iP.eval A x)))) +
            maxLen + 1 ≤ bodyB.eval x.length ∧
        ∀ q ∈ stP.touchedQueries A
            (pairWord x (pairWord (natToBits i) (iterAux stepFn maxLen i (iP.eval A x)))),
          q.length ≤ bodyB.eval x.length := by
      intro i hi
      rcases ihst (pairWord x (pairWord (natToBits i) (iterAux stepFn maxLen i (iP.eval A x)))) with
        ⟨_, hc, hqst⟩
      have hmo := stP.polyBound.eval_mono (harg i hi)
      have hcp := PolyBound.comp_eval_ge stP.polyBound argB x.length
      have hadd1 := PolyBound.add_eval_ge ((stP.polyBound.comp argB).add lb) (PolyBound.ofConst 1) x.length
      have hadd2 := PolyBound.add_eval_ge (stP.polyBound.comp argB) lb x.length
      simp only [PolyBound.eval_ofConst] at hadd1
      dsimp only [bodyB, maxLen] at *
      exact ⟨by omega, fun q hqm => le_trans (hqst q hqm) (by omega)⟩
    have htot : sP.polyBound.eval x.length + iP.polyBound.eval x.length +
        sb.eval x.length * bodyB.eval x.length + maxLen + 1 ≤
        (OracleProg.iter sb lb sP iP stP).polyBound.eval x.length := by
      change sP.polyBound.eval x.length + iP.polyBound.eval x.length +
          sb.eval x.length * bodyB.eval x.length + lb.eval x.length + 1 ≤
        (((sP.polyBound.add iP.polyBound).add (sb.mul bodyB)).add (lb.add (PolyBound.ofConst 1))).eval x.length
      have h1 := PolyBound.add_eval_ge ((sP.polyBound.add iP.polyBound).add (sb.mul bodyB))
        (lb.add (PolyBound.ofConst 1)) x.length
      have h2 := PolyBound.add_eval_ge (sP.polyBound.add iP.polyBound) (sb.mul bodyB) x.length
      have h3 := PolyBound.add_eval_ge sP.polyBound iP.polyBound x.length
      have h4 := PolyBound.mul_eval_ge sb bodyB x.length
      have h5 := PolyBound.add_eval_ge lb (PolyBound.ofConst 1) x.length
      simp only [PolyBound.eval_ofConst] at h5
      omega
    have hlen : ((OracleProg.iter sb lb sP iP stP).eval A x).length ≤
        (OracleProg.iter sb lb sP iP stP).polyBound.eval x.length := by
      change (iterAux stepFn maxLen nSteps (iP.eval A x)).length ≤ _
      have h1 := iterAux_length_le stepFn maxLen nSteps (iP.eval A x)
      omega
    have hcost : (OracleProg.iter sb lb sP iP stP).cost A x ≤
        (OracleProg.iter sb lb sP iP stP).polyBound.eval x.length := by
      change sP.cost A x + iP.cost A x +
        ((List.range nSteps).map fun i =>
          stP.cost A (pairWord x (pairWord (natToBits i)
            (iterAux stepFn maxLen i (iP.eval A x)))) + maxLen + 1).sum + 1 ≤ _
      have hsum := sum_map_const_bound (List.range nSteps)
        (fun i => stP.cost A (pairWord x (pairWord (natToBits i)
          (iterAux stepFn maxLen i (iP.eval A x)))) + maxLen + 1)
        (bodyB.eval x.length)
        (fun i hi => (hbody i (List.mem_range.mp hi)).1)
      simp only [List.length_range] at hsum
      have hmul := Nat.mul_le_mul_right (bodyB.eval x.length) hn
      omega
    refine ⟨hlen, hcost, fun q hqm => ?_⟩
    simp only [OracleProg.touchedQueries, List.mem_append, List.mem_flatMap, List.mem_range] at hqm
    rcases hqm with (hqs' | hqi') | ⟨i, hi, hqst'⟩
    · exact le_trans (hqs q hqs') (by omega)
    · exact le_trans (hqi q hqi') (by omega)
    · have hb := (hbody i hi).2 q hqst'
      have hsb_pos : 1 ≤ sb.eval x.length := by omega
      have hle : bodyB.eval x.length ≤ sb.eval x.length * bodyB.eval x.length := by
        calc
          bodyB.eval x.length = 1 * bodyB.eval x.length := by omega
          _ ≤ sb.eval x.length * bodyB.eval x.length := Nat.mul_le_mul_right _ hsb_pos
      omega

/-- Corollary: `OracleProg.eval` output length is uniformly bounded by `p.polyBound`. -/
theorem OracleProg.eval_length_le (p : OracleProg) (A : Oracle) (x : Word) :
    (p.eval A x).length ≤ p.polyBound.eval x.length :=
  (p.polyBound_spec A x).1

/-- Corollary: `OracleProg.cost` is uniformly bounded by `p.polyBound`. -/
theorem OracleProg.cost_le (p : OracleProg) (A : Oracle) (x : Word) :
    p.cost A x ≤ p.polyBound.eval x.length :=
  (p.polyBound_spec A x).2.1

/-- Corollary: number of queries touched is uniformly bounded by `p.polyBound`. -/
theorem OracleProg.touchedQueries_length_le (p : OracleProg) (A : Oracle) (x : Word) :
    (p.touchedQueries A x).length ≤ p.polyBound.eval x.length :=
  le_trans (p.touchedQueries_length_le_cost A x) (p.cost_le A x)

/-- Corollary: every query touched has length at most `p.polyBound.eval x.length`. -/
theorem OracleProg.touchedQueries_mem_length_le (p : OracleProg) (A : Oracle) (x : Word) :
    ∀ q ∈ p.touchedQueries A x, q.length ≤ p.polyBound.eval x.length :=
  (p.polyBound_spec A x).2.2

/-- **Oracle-Agreement Invariance (`OracleProg.eval_congr_oracle`):**
If two oracles `A` and `B` agree on all strings queried during `p`'s execution on `(A, x)`,
then `p` produces the exact same output and query trace under `B` as under `A`. -/
theorem OracleProg.eval_congr_oracle (p : OracleProg) (A B : Oracle) :
    ∀ x, (∀ q ∈ p.touchedQueries A x, B q = A q) →
      p.eval B x = p.eval A x ∧ p.touchedQueries B x = p.touchedQueries A x := by
  induction p with
  | input => intro _ _; exact ⟨rfl, rfl⟩
  | constWord _ => intro _ _; exact ⟨rfl, rfl⟩
  | polyEval _ => intro _ _; exact ⟨rfl, rfl⟩
  | unOp op p ih =>
    intro x h
    rcases ih x h with ⟨he, hq⟩
    exact ⟨by simp [OracleProg.eval, he], hq⟩
  | binOp op p q ihp ihq =>
    intro x h
    have hp := ihp x (fun u hu => h u (List.mem_append_left _ hu))
    have hq := ihq x (fun u hu => h u (List.mem_append_right _ hu))
    exact ⟨by simp [OracleProg.eval, hp.1, hq.1],
      by simp [OracleProg.touchedQueries, hp.2, hq.2]⟩
  | comp f g ihf ihg =>
    intro x h
    have hg := ihg x (fun u hu => h u (List.mem_append_left _ hu))
    have hf := ihf (g.eval A x) (fun u hu => h u (List.mem_append_right _ hu))
    exact ⟨by simp [OracleProg.eval, hg.1, hf.1],
      by simp [OracleProg.touchedQueries, hg.1, hg.2, hf.2]⟩
  | ite c t e ihc iht ihe =>
    intro x h
    have hc := ihc x (fun u hu => h u (List.mem_append_left _ hu))
    simp only [OracleProg.eval, OracleProg.touchedQueries, hc.1, hc.2]
    split_ifs with hcond
    · have ht := iht x (fun u hu => by
        apply h u
        simp [OracleProg.touchedQueries, hcond, hu])
      exact ⟨ht.1, by rw [ht.2]⟩
    · have he := ihe x (fun u hu => by
        apply h u
        simp [OracleProg.touchedQueries, hcond, hu])
      exact ⟨he.1, by rw [he.2]⟩
  | query sub ih =>
    intro x h
    have hsub := ih x (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have htop : B (sub.eval A x) = A (sub.eval A x) := h _ (List.mem_cons_self ..)
    exact ⟨by simp [OracleProg.eval, hsub.1, htop],
      by simp [OracleProg.touchedQueries, hsub.1, hsub.2]⟩
  | pow2Sub1 b kP ih =>
    intro x h
    rcases ih x h with ⟨he, hq⟩
    exact ⟨by simp [OracleProg.eval, he], hq⟩
  | repFalse b nP ih =>
    intro x h
    rcases ih x h with ⟨he, hq⟩
    exact ⟨by simp [OracleProg.eval, he], hq⟩
  | mkList b cP eP ihc ihe =>
    intro x h
    have hc := ihc x (fun u hu => h u (List.mem_append_left _ hu))
    have hitem : ∀ i ∈ List.range (min (natOfBits (cP.eval A x)) (b.eval x.length)),
        eP.eval B (pairWord x (natToBits i)) = eP.eval A (pairWord x (natToBits i)) ∧
        eP.touchedQueries B (pairWord x (natToBits i)) =
          eP.touchedQueries A (pairWord x (natToBits i)) := by
      intro i hi
      apply ihe
      intro u hu
      apply h u
      simp only [OracleProg.touchedQueries, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨i, hi, hu⟩
    constructor
    · simp only [OracleProg.eval, hc.1]
      congr 1
      apply List.map_congr_left
      intro i hi
      exact (hitem i hi).1
    · simp only [OracleProg.touchedQueries, hc.1, hc.2]
      congr 1
      apply List.flatMap_congr
      intro i hi
      exact (hitem i hi).2
  | allRange b cP pP ihc ihp =>
    intro x h
    have hc := ihc x (fun u hu => h u (List.mem_append_left _ hu))
    have hitem : ∀ i ∈ List.range (min (natOfBits (cP.eval A x)) (b.eval x.length)),
        pP.eval B (pairWord x (natToBits i)) = pP.eval A (pairWord x (natToBits i)) ∧
        pP.touchedQueries B (pairWord x (natToBits i)) =
          pP.touchedQueries A (pairWord x (natToBits i)) := by
      intro i hi
      apply ihp
      intro u hu
      apply h u
      simp only [OracleProg.touchedQueries, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨i, hi, hu⟩
    constructor
    · simp only [OracleProg.eval, hc.1]
      have hall : ∀ (xs : List Nat),
          (∀ i ∈ xs, pP.eval B (pairWord x (natToBits i)) = pP.eval A (pairWord x (natToBits i))) →
          (xs.all fun i => headBool (pP.eval B (pairWord x (natToBits i)))) =
          (xs.all fun i => headBool (pP.eval A (pairWord x (natToBits i)))) := by
        intro xs
        induction xs with
        | nil => intro _; rfl
        | cons a rest ih =>
          intro hxs
          simp [hxs a (List.mem_cons_self ..), ih (fun b hb => hxs b (List.mem_cons_of_mem a hb))]
      rw [hall _ (fun i hi => (hitem i hi).1)]
    · simp only [OracleProg.touchedQueries, hc.1, hc.2]
      congr 1
      apply List.flatMap_congr
      intro i hi
      exact (hitem i hi).2
  | iter sb lb sP iP stP ihs ihi ihst =>
    intro x h
    have hs := ihs x (fun u hu => h u (List.mem_append_left _ (List.mem_append_left _ hu)))
    have hi := ihi x (fun u hu => h u (List.mem_append_left _ (List.mem_append_right _ hu)))
    set nSteps := min (natOfBits (sP.eval A x)) (sb.eval x.length)
    set maxLen := lb.eval x.length
    set stepA := fun i s => stP.eval A (pairWord x (pairWord (natToBits i) s))
    set stepB := fun i s => stP.eval B (pairWord x (pairWord (natToBits i) s))
    have hloop : ∀ k ≤ nSteps,
        iterAux stepB maxLen k (iP.eval B x) = iterAux stepA maxLen k (iP.eval A x) ∧
        ∀ j < k,
          stP.touchedQueries B (pairWord x (pairWord (natToBits j) (iterAux stepB maxLen j (iP.eval B x)))) =
          stP.touchedQueries A (pairWord x (pairWord (natToBits j) (iterAux stepA maxLen j (iP.eval A x)))) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨by simp [iterAux, hi.1], fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
      | succ j ih =>
        intro hjle
        rcases ih (Nat.le_of_succ_le hjle) with ⟨hstate, hprev⟩
        have hjlt : j < nSteps := hjle
        have hstep := ihst (pairWord x (pairWord (natToBits j) (iterAux stepA maxLen j (iP.eval A x))))
          (fun u hu => by
            apply h u
            simp only [OracleProg.touchedQueries, List.mem_append, List.mem_flatMap, List.mem_range]
            exact Or.inr ⟨j, hjlt, hu⟩)
        refine ⟨?_, ?_⟩
        · simp only [iterAux, hstate, stepB, stepA, hstep.1]
        · intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
          · exact hprev r hlt
          · rw [hstate]; exact hstep.2
    rcases hloop nSteps (le_refl _) with ⟨hfinal, hqstep⟩
    constructor
    · simp only [OracleProg.eval, hs.1]
      exact hfinal
    · simp only [OracleProg.touchedQueries, hs.1, hs.2, hi.2]
      congr 1
      apply List.flatMap_congr
      intro j hj
      exact hqstep j (List.mem_range.mp hj)

/-- Length-horizon oracle invariance: if `A` and `B` agree on all strings up to
`p.polyBound.eval x.length`, then `p.eval B x = p.eval A x`. -/
theorem OracleProg.eval_congr_short (p : OracleProg) (A B : Oracle) (x : Word)
    (h : ∀ q, q.length ≤ p.polyBound.eval x.length → B q = A q) :
    p.eval B x = p.eval A x :=
  (p.eval_congr_oracle A B x (fun q hq => h q (p.touchedQueries_mem_length_le A x q hq))).1

/-- Constant Boolean program returning `[b]`. -/
def progConstBool (b : Bool) : OracleProg := .constWord [b]

/-- Constant natural number program returning `natToBits n`. -/
def progConstNat (n : Nat) : OracleProg := .constWord (natToBits n)

/-- Negates the Boolean output of `p`. -/
def progNot (p : OracleProg) : OracleProg := .unOp .notBool p

/-- Conjunction of two Boolean programs. -/
def progAnd (p q : OracleProg) : OracleProg := .binOp .andBool p q

/-- Disjunction of two Boolean programs. -/
def progOr (p q : OracleProg) : OracleProg := .binOp .orBool p q

/-- Exclusive-or of two Boolean programs. -/
def progXor (p q : OracleProg) : OracleProg := .binOp .xorBool p q

/-- Evaluates `progConstBool`. -/
@[simp] theorem evalBool_progConstBool (b : Bool) (A : Oracle) (x : Word) :
    (progConstBool b).evalBool A x = b := rfl

/-- Evaluates `progNot`. -/
@[simp] theorem evalBool_progNot (p : OracleProg) (A : Oracle) (x : Word) :
    (progNot p).evalBool A x = !p.evalBool A x := rfl

/-- Evaluates `progAnd`. -/
@[simp] theorem evalBool_progAnd (p q : OracleProg) (A : Oracle) (x : Word) :
    (progAnd p q).evalBool A x = (p.evalBool A x && q.evalBool A x) := rfl

/-- Evaluates `progOr`. -/
@[simp] theorem evalBool_progOr (p q : OracleProg) (A : Oracle) (x : Word) :
    (progOr p q).evalBool A x = (p.evalBool A x || q.evalBool A x) := rfl

/-- Evaluates `progXor`. -/
@[simp] theorem evalBool_progXor (p q : OracleProg) (A : Oracle) (x : Word) :
    (progXor p q).evalBool A x = xor (p.evalBool A x) (q.evalBool A x) := rfl


/-! ## Section 3: Relativized Complexity Classes, Query Machines, and Boolean Hierarchy -/

/-- Base deterministic polynomial time (`P`, evaluated on `emptyOracle`). -/
def InPBase (L : Lang) : Prop :=
  ∃ p : OracleProg, ∀ x, p.evalBool emptyOracle x = L x

/-- Relativized deterministic polynomial time (`P^A`). -/
def InP (A : Oracle) (L : Lang) : Prop :=
  ∃ p : OracleProg, ∀ x, p.evalBool A x = L x

/-- Relativized nondeterministic polynomial time (`NP^A`). -/
def InNP (A : Oracle) (L : Lang) : Prop :=
  ∃ (V : OracleProg) (wb : PolyBound),
    ∀ x, L x = true ↔ ∃ w : Word, w.length ≤ wb.eval x.length ∧ V.evalBool A (pairWord x w) = true

/-- Base polynomial time embeds into `P^A` for every oracle `A` via `stripOracle`. -/
theorem inPBase_subset_inP (A : Oracle) {L : Lang} (h : InPBase L) : InP A L := by
  rcases h with ⟨p, hp⟩
  exact ⟨p.stripOracle, fun x => by rw [p.evalBool_stripOracle, hp]⟩

/-- `P^A` embeds into `NP^A` using the empty witness. -/
theorem inP_subset_inNP (A : Oracle) {L : Lang} (h : InP A L) : InNP A L := by
  rcases h with ⟨p, hp⟩
  refine ⟨.comp p (.unOp .fst .input), PolyBound.ofConst 0, fun x => ?_⟩
  simp only [OracleProg.evalBool, OracleProg.eval, UnaryOp.eval, fstWord_pairWord,
    PolyBound.eval_ofConst]
  change L x = true ↔ ∃ w : Word, w.length ≤ 0 ∧ p.evalBool A x = true
  rw [hp x]
  exact ⟨fun hx => ⟨[], le_refl 0, hx⟩, fun ⟨_, _, hx⟩ => hx⟩

/-- `InNP A` is closed under polynomial-time many-one reductions (`P` reductions). -/
theorem inNP_of_manyOne {A : Oracle} {L₁ L₂ : Lang} (hL₂ : InNP A L₂)
    (f : OracleProg) (hf : ∀ x, L₁ x = L₂ (f.eval emptyOracle x)) : InNP A L₁ := by
  rcases hL₂ with ⟨V, wb, hV⟩
  let xP : OracleProg := .unOp .fst .input
  let wP : OracleProg := .unOp .snd .input
  let fxP : OracleProg := .comp f.stripOracle xP
  let lenOk : OracleProg := .binOp .leNat (.unOp .wordLen wP) (.comp (.polyEval wb) fxP)
  let V' : OracleProg := progAnd lenOk (.comp V (.binOp .pair fxP wP))
  refine ⟨V', wb.comp f.polyBound, fun x => ?_⟩
  rw [hf x, hV (f.eval emptyOracle x)]
  constructor
  · rintro ⟨w, hw, hacc⟩
    refine ⟨w, le_trans hw (le_trans (wb.eval_mono (f.eval_length_le emptyOracle x))
      (PolyBound.comp_eval_ge wb f.polyBound x.length)), ?_⟩
    simp only [V', lenOk, fxP, xP, wP, progAnd, OracleProg.evalBool, OracleProg.eval,
      UnaryOp.eval, BinaryOp.eval, OracleProg.eval_stripOracle, fstWord_pairWord,
      sndWord_pairWord, natOfBits_natToBits, headBool, List.headD_cons, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨hw, hacc⟩
  · rintro ⟨w, _, hacc⟩
    simp only [V', lenOk, fxP, xP, wP, progAnd, OracleProg.evalBool, OracleProg.eval,
      UnaryOp.eval, BinaryOp.eval, OracleProg.eval_stripOracle, fstWord_pairWord,
      sndWord_pairWord, natOfBits_natToBits, headBool, List.headD_cons, Bool.and_eq_true,
      decide_eq_true_eq] at hacc
    exact ⟨w, hacc.1, hacc.2⟩

/-- An adaptive bounded-query machine making sequential oracle queries determined by
`(x, history)` in deterministic polynomial time (`queryProg` computes the next query from
`pairWord x history`; `outProg` computes the final decision bit from `pairWord x history`). -/
structure AdaptiveQueryMachine where
  queryProg : OracleProg
  outProg : OracleProg
  deriving DecidableEq, Repr

/-- Executes `steps` adaptive oracle queries of `M` against oracle `O` on input `x`,
returning the length-`steps` answer history word. -/
def AdaptiveQueryMachine.runHist (M : AdaptiveQueryMachine) (O : Oracle) (x : Word) : Nat → Word
  | 0 => []
  | j + 1 =>
    let h := M.runHist O x j
    h ++ [O (M.queryProg.eval emptyOracle (pairWord x h))]

/-- Exact length of `M.runHist O x steps`. -/
@[simp] theorem AdaptiveQueryMachine.runHist_length (M : AdaptiveQueryMachine) (O : Oracle)
    (x : Word) (steps : Nat) : (M.runHist O x steps).length = steps := by
  induction steps with
  | zero => rfl
  | succ j ih => simp [AdaptiveQueryMachine.runHist, ih]

/-- Prefix law for `M.runHist`: taking the first `j` bits of a longer history gives `runHist j`. -/
theorem AdaptiveQueryMachine.runHist_take (M : AdaptiveQueryMachine) (O : Oracle) (x : Word) :
    ∀ {j k : Nat}, j ≤ k → (M.runHist O x k).take j = M.runHist O x j
  | j, 0, h => by
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj; rfl
  | j, k + 1, h => by
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · simp
    · have hjle : j ≤ k := Nat.le_of_lt_succ hlt
      simp only [AdaptiveQueryMachine.runHist]
      rw [List.take_append_of_le_length (by rw [M.runHist_length]; exact hjle)]
      exact M.runHist_take O x hjle

/-- Final Boolean output of `M` after `steps` adaptive queries to `O` on input `x`. -/
def AdaptiveQueryMachine.eval (M : AdaptiveQueryMachine) (O : Oracle) (x : Word) (steps : Nat) :
    Bool :=
  M.outProg.evalBool emptyOracle (pairWord x (M.runHist O x steps))

/-- Compiles an `AdaptiveQueryMachine` with polynomial step bound `stepB` into a single
clocked `OracleProg` that issues at most `stepB.eval x.length` oracle queries. -/
def AdaptiveQueryMachine.toOracleProg (M : AdaptiveQueryMachine) (stepB : PolyBound)
    (stepsP : OracleProg) : OracleProg :=
  let stepBody : OracleProg :=
    let xP : OracleProg := .unOp .fst .input
    let histP : OracleProg := .unOp .snd (.unOp .snd .input)
    let qP : OracleProg := .comp M.queryProg.stripOracle (.binOp .pair xP histP)
    .binOp .append histP (.query qP)
  let histLoop : OracleProg :=
    .iter stepB stepB stepsP.stripOracle (.constWord []) stepBody
  .comp M.outProg.stripOracle (.binOp .pair .input histLoop)

/-- `M.toOracleProg` computes the exact same Boolean output as `M.eval` whenever
`stepsP` computes `steps ≤ stepB.eval x.length`. -/
theorem AdaptiveQueryMachine.toOracleProg_evalBool (M : AdaptiveQueryMachine) (stepB : PolyBound)
    (stepsP : OracleProg) (O : Oracle) (x : Word)
    (hsteps : natOfBits (stepsP.eval emptyOracle x) ≤ stepB.eval x.length) :
    (M.toOracleProg stepB stepsP).evalBool O x =
      M.eval O x (natOfBits (stepsP.eval emptyOracle x)) := by
  let n := natOfBits (stepsP.eval emptyOracle x)
  let stepBody : OracleProg :=
    .binOp .append (.unOp .snd (.unOp .snd .input))
      (.query (.comp M.queryProg.stripOracle
        (.binOp .pair (.unOp .fst .input) (.unOp .snd (.unOp .snd .input)))))
  have hloop : ∀ j ≤ n,
      iterAux (fun i s => stepBody.eval O (pairWord x (pairWord (natToBits i) s)))
        (stepB.eval x.length) j [] = M.runHist O x j := by
    intro j
    induction j with
    | zero => intro _; simp [iterAux, AdaptiveQueryMachine.runHist]
    | succ r ih =>
      intro hr
      have hprev := ih (Nat.le_of_succ_le hr)
      simp only [iterAux, hprev]
      have hstep : stepBody.eval O (pairWord x (pairWord (natToBits r) (M.runHist O x r))) =
          M.runHist O x r ++ [O (M.queryProg.eval emptyOracle (pairWord x (M.runHist O x r)))] := by
        simp [stepBody, OracleProg.eval, UnaryOp.eval, BinaryOp.eval]
      rw [hstep]
      have hlen : (M.runHist O x r ++
          [O (M.queryProg.eval emptyOracle (pairWord x (M.runHist O x r)))]).length ≤
          stepB.eval x.length := by
        simp only [List.length_append, M.runHist_length, List.length_singleton]
        omega
      rw [List.take_of_length_le hlen]
      rfl
  have hmin : min n (stepB.eval x.length) = n := Nat.min_eq_left hsteps
  unfold AdaptiveQueryMachine.toOracleProg AdaptiveQueryMachine.eval
  dsimp only
  simp only [OracleProg.evalBool, OracleProg.eval, OracleProg.eval_stripOracle, BinaryOp.eval]
  have hcongr :
      iterAux
        (fun i s =>
          UnaryOp.snd.eval (UnaryOp.snd.eval (pairWord x (pairWord (natToBits i) s))) ++
            [O (M.queryProg.eval emptyOracle
              (pairWord (UnaryOp.fst.eval (pairWord x (pairWord (natToBits i) s)))
                (UnaryOp.snd.eval (UnaryOp.snd.eval (pairWord x (pairWord (natToBits i) s))))))])
        (stepB.eval x.length) (min n (stepB.eval x.length)) [] =
      iterAux (fun i s => stepBody.eval O (pairWord x (pairWord (natToBits i) s)))
        (stepB.eval x.length) (min n (stepB.eval x.length)) [] := by
    apply iterAux_congr
    intro i s
    simp [stepBody, OracleProg.eval, UnaryOp.eval, BinaryOp.eval]
  change headBool (M.outProg.eval emptyOracle (pairWord x _)) =
    headBool (M.outProg.eval emptyOracle (pairWord x (M.runHist O x n)))
  rw [hcongr, hmin, hloop n (le_refl n)]

/-- `M.toOracleProg` touches at most `min steps (stepB.eval x.length)` oracle queries. -/
theorem AdaptiveQueryMachine.toOracleProg_queries_le (M : AdaptiveQueryMachine)
    (stepB : PolyBound) (stepsP : OracleProg) (O : Oracle) (x : Word) :
    ((M.toOracleProg stepB stepsP).touchedQueries O x).length ≤
      min (natOfBits (stepsP.eval emptyOracle x)) (stepB.eval x.length) := by
  simp only [AdaptiveQueryMachine.toOracleProg, OracleProg.touchedQueries,
    OracleProg.touchedQueries_stripOracle, OracleProg.eval_stripOracle,
    List.nil_append, List.append_nil, length_flatMap_le_sum_map]
  calc
    (List.map _ (List.range (min (natOfBits (stepsP.eval emptyOracle x)) (stepB.eval x.length)))).sum
        ≤ (List.range (min (natOfBits (stepsP.eval emptyOracle x)) (stepB.eval x.length))).length * 1 := by
          apply sum_map_const_bound
          intro i _
          simp
    _ = min (natOfBits (stepsP.eval emptyOracle x)) (stepB.eval x.length) := by simp

/-- Relativized class `P^{NP^A[k]}`: languages decided by a deterministic polynomial-time
adaptive machine making at most `k` queries to some `NP^A` oracle. -/
def InPAdaptiveNP (A : Oracle) (k : Nat) (L : Lang) : Prop :=
  ∃ (O : Lang) (M : AdaptiveQueryMachine), InNP A O ∧ ∀ x, M.eval O x k = L x

/-- Relativized class `P^{NP^A[O(log n)]}`: languages decided by an adaptive machine making
`c * Nat.log 2 (x.length + 1) + d` queries to some `NP^A` oracle. -/
def InPAdaptiveLogNP (A : Oracle) (L : Lang) : Prop :=
  ∃ (c d : Nat) (O : Lang) (M : AdaptiveQueryMachine),
    InNP A O ∧ ∀ x, M.eval O x (c * Nat.log 2 (x.length + 1) + d) = L x

/-- A parallel (nonadaptive / truth-table) query machine generating a polynomial list of
oracle queries (`queryGen`, oracle-free) and evaluating a polynomial-time truth-table
predicate (`evalProg`, oracle-free) on `pairWord x answers`. -/
structure ParallelQueryMachine where
  queryGen : OracleProg
  evalProg : OracleProg
  deriving DecidableEq, Repr

/-- Decoded list of parallel queries issued by `M` on input `x`. -/
def ParallelQueryMachine.queries (M : ParallelQueryMachine) (x : Word) : List Word :=
  decodeWordList (M.queryGen.eval emptyOracle x)

/-- Parallel answer bit-vector obtained by evaluating oracle `O` on `M.queries x`. -/
def ParallelQueryMachine.answerVec (M : ParallelQueryMachine) (O : Oracle) (x : Word) : Word :=
  (M.queries x).map O

/-- Exact length of `M.answerVec O x`. -/
@[simp] theorem ParallelQueryMachine.answerVec_length (M : ParallelQueryMachine) (O : Oracle)
    (x : Word) : (M.answerVec O x).length = (M.queries x).length := by
  simp [ParallelQueryMachine.answerVec]

/-- Final Boolean output of `M` against oracle `O` on input `x`. -/
def ParallelQueryMachine.eval (M : ParallelQueryMachine) (O : Oracle) (x : Word) : Bool :=
  M.evalProg.evalBool emptyOracle (pairWord x (M.answerVec O x))

/-- Every `ParallelQueryMachine` automatically has a polynomial upper bound on its number
of parallel queries. -/
theorem ParallelQueryMachine.queries_length_le_poly (M : ParallelQueryMachine) (x : Word) :
    (M.queries x).length ≤ M.queryGen.polyBound.eval x.length :=
  le_trans (decodeWordList_length_le _) (M.queryGen.eval_length_le emptyOracle x)

/-- Relativized class `P^{NP^A_{||}[m]}`: languages decided by a polynomial-time parallel
query machine making at most `m` nonadaptive queries to some `NP^A` oracle. -/
def InPParallelNP (A : Oracle) (m : Nat) (L : Lang) : Prop :=
  ∃ (O : Lang) (M : ParallelQueryMachine),
    InNP A O ∧ (∀ x, (M.queries x).length ≤ m) ∧ ∀ x, M.eval O x = L x

/-- Relativized class `P^{NP^A_{||}}` (`P^{NP^A_{tt}}`): languages decided by a
polynomial-time parallel query machine making polynomially many queries to `NP^A`. -/
def InPParallelPolyNP (A : Oracle) (L : Lang) : Prop :=
  ∃ (O : Lang) (M : ParallelQueryMachine), InNP A O ∧ ∀ x, M.eval O x = L x

/-- Alternating right-nested difference operator defining the Boolean hierarchy:
`bhEval [] = false`, `bhEval (b :: bs) = b && !(bhEval bs)`. -/
def bhEval : List Bool → Bool
  | [] => false
  | b :: bs => b && !(bhEval bs)

/-- Relativized `m`-th level of the Boolean hierarchy `BH_m(NP^A)` over `NP^A`, defined
as right-nested differences `L_0 \ (L_1 \ … \ L_{m-1})` of `m` languages in `NP^A`. -/
def InBH (A : Oracle) (m : Nat) (L : Lang) : Prop :=
  ∃ Ls : Fin m → Lang, (∀ i, InNP A (Ls i)) ∧
    ∀ x, L x = bhEval (List.ofFn fun i => Ls i x)

/-- Complement of the `m`-th level of the Boolean hierarchy (`co-BH_m(NP^A)`). -/
def InCoBH (A : Oracle) (m : Nat) (L : Lang) : Prop :=
  InBH A m (fun x => !L x)

/-- `InPAdaptiveNP A k` is monotone in `k`. -/
theorem inPAdaptiveNP_mono {A : Oracle} {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {L : Lang}
    (h : InPAdaptiveNP A k₁ L) : InPAdaptiveNP A k₂ L := by
  rcases h with ⟨O, M, hO, hM⟩
  let M' : AdaptiveQueryMachine :=
    { queryProg := M.queryProg
      outProg := .comp M.outProg (.binOp .pair (.unOp .fst .input)
        (.binOp .takeWord (.unOp .snd .input) (progConstNat k₁))) }
  refine ⟨O, M', hO, fun x => ?_⟩
  have hrun : ∀ t, M'.runHist O x t = M.runHist O x t := by
    intro t
    induction t with
    | zero => rfl
    | succ r ih => simp [AdaptiveQueryMachine.runHist, M', ih]
  unfold AdaptiveQueryMachine.eval
  rw [hrun k₂]
  simp only [M', OracleProg.evalBool, OracleProg.eval, UnaryOp.eval, BinaryOp.eval,
    progConstNat, fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits]
  rw [M.runHist_take O x hk]
  exact hM x

/-- `InPParallelNP A m` is monotone in `m`. -/
theorem inPParallelNP_mono {A : Oracle} {m₁ m₂ : Nat} (hm : m₁ ≤ m₂) {L : Lang}
    (h : InPParallelNP A m₁ L) : InPParallelNP A m₂ L := by
  rcases h with ⟨O, M, hO, hlen, hM⟩
  exact ⟨O, M, hO, fun x => le_trans (hlen x) hm, hM⟩

/-- Every constant-query adaptive class embeds into `P^{NP^A[O(log n)]}`. -/
theorem inPAdaptiveNP_subset_log {A : Oracle} (k : Nat) {L : Lang}
    (h : InPAdaptiveNP A k L) : InPAdaptiveLogNP A L := by
  rcases h with ⟨O, M, hO, hM⟩
  exact ⟨0, k, O, M, hO, fun x => by simpa using hM x⟩

/-- Every constant-query parallel class embeds into `P^{NP^A_{||}}`. -/
theorem inPParallelNP_subset_poly {A : Oracle} (m : Nat) {L : Lang}
    (h : InPParallelNP A m L) : InPParallelPolyNP A L := by
  rcases h with ⟨O, M, hO, _, hM⟩
  exact ⟨O, M, hO, hM⟩

/-- `P^{NP^A[0]} = P` (`InPBase`): zero adaptive queries collapse to base polynomial time. -/
theorem inPAdaptiveNP_zero_iff (A : Oracle) (L : Lang) :
    InPAdaptiveNP A 0 L ↔ InPBase L := by
  constructor
  · rintro ⟨O, M, _, hM⟩
    refine ⟨.comp M.outProg (.binOp .pair .input (.constWord [])), fun x => ?_⟩
    simpa [OracleProg.evalBool, OracleProg.eval, BinaryOp.eval,
      AdaptiveQueryMachine.eval, AdaptiveQueryMachine.runHist] using hM x
  · rintro ⟨p, hp⟩
    refine ⟨fun _ => false, ⟨.constWord [], .comp p (.unOp .fst .input)⟩, ?_, fun x => ?_⟩
    · exact inP_subset_inNP A ⟨progConstBool false, fun _ => rfl⟩
    · simpa [AdaptiveQueryMachine.eval, AdaptiveQueryMachine.runHist,
        OracleProg.evalBool, OracleProg.eval, UnaryOp.eval] using hp x

/-- `P^{NP^A_{||}[0]} = P` (`InPBase`): zero parallel queries collapse to base polynomial time. -/
theorem inPParallelNP_zero_iff (A : Oracle) (L : Lang) :
    InPParallelNP A 0 L ↔ InPBase L := by
  constructor
  · rintro ⟨O, M, _, hlen, hM⟩
    refine ⟨.comp M.evalProg (.binOp .pair .input (.constWord [])), fun x => ?_⟩
    have hq0 : M.queries x = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlen x))
    have ha0 : M.answerVec O x = [] := by simp [ParallelQueryMachine.answerVec, hq0]
    simpa [OracleProg.evalBool, OracleProg.eval, BinaryOp.eval,
      ParallelQueryMachine.eval, ha0] using hM x
  · rintro ⟨p, hp⟩
    refine ⟨fun _ => false, ⟨.constWord [], .comp p (.unOp .fst .input)⟩, ?_,
      fun _ => by simp [ParallelQueryMachine.queries, OracleProg.eval, decodeWordList, decodeWordListAux],
      fun x => ?_⟩
    · exact inP_subset_inNP A ⟨progConstBool false, fun _ => rfl⟩
    · simpa [ParallelQueryMachine.eval, OracleProg.evalBool, OracleProg.eval, UnaryOp.eval] using hp x

/-- Closure of `InPAdaptiveNP A k` under complement. -/
theorem inPAdaptiveNP_compl {A : Oracle} {k : Nat} {L : Lang}
    (h : InPAdaptiveNP A k L) : InPAdaptiveNP A k (fun x => !L x) := by
  rcases h with ⟨O, M, hO, hM⟩
  exact ⟨O, ⟨M.queryProg, progNot M.outProg⟩, hO, fun x => by
    simp only [AdaptiveQueryMachine.eval, evalBool_progNot]
    have hrun : ∀ t, (AdaptiveQueryMachine.mk M.queryProg (progNot M.outProg)).runHist O x t =
        M.runHist O x t := by
      intro t; induction t with | zero => rfl | succ r ih => simp [AdaptiveQueryMachine.runHist, ih]
    rw [hrun k]
    exact congrArg (!·) (hM x)⟩

/-- Closure of `InPParallelNP A m` under complement. -/
theorem inPParallelNP_compl {A : Oracle} {m : Nat} {L : Lang}
    (h : InPParallelNP A m L) : InPParallelNP A m (fun x => !L x) := by
  rcases h with ⟨O, M, hO, hlen, hM⟩
  exact ⟨O, ⟨M.queryGen, progNot M.evalProg⟩, hO, hlen, fun x => by
    simp only [ParallelQueryMachine.eval, evalBool_progNot]
    exact congrArg (!·) (hM x)⟩

/-- Closure of `InNP A` under binary intersection (`L₁ ∧ L₂`). -/
theorem inNP_and {A : Oracle} {L₁ L₂ : Lang} (h₁ : InNP A L₁) (h₂ : InNP A L₂) :
    InNP A (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨V₁, wb₁, hV₁⟩
  rcases h₂ with ⟨V₂, wb₂, hV₂⟩
  let xP : OracleProg := .unOp .fst .input
  let wP : OracleProg := .unOp .snd .input
  let w1P : OracleProg := .unOp .fst wP
  let w2P : OracleProg := .unOp .snd wP
  let len1Ok : OracleProg := .binOp .leNat (.unOp .wordLen w1P) (.comp (.polyEval wb₁) xP)
  let len2Ok : OracleProg := .binOp .leNat (.unOp .wordLen w2P) (.comp (.polyEval wb₂) xP)
  let V : OracleProg :=
    progAnd (progAnd len1Ok len2Ok)
      (progAnd (.comp V₁ (.binOp .pair xP w1P)) (.comp V₂ (.binOp .pair xP w2P)))
  let wb : PolyBound := ((wb₁.add wb₁).add wb₂).add (PolyBound.ofConst 1)
  refine ⟨V, wb, fun x => ?_⟩
  simp only [Bool.and_eq_true, hV₁ x, hV₂ x]
  constructor
  · rintro ⟨⟨w₁, hw₁, hacc₁⟩, ⟨w₂, hw₂, hacc₂⟩⟩
    refine ⟨pairWord w₁ w₂, ?_, ?_⟩
    · have ha1 := PolyBound.add_eval_ge ((wb₁.add wb₁).add wb₂) (PolyBound.ofConst 1) x.length
      have ha2 := PolyBound.add_eval_ge (wb₁.add wb₁) wb₂ x.length
      have ha3 := PolyBound.add_eval_ge wb₁ wb₁ x.length
      simp only [PolyBound.eval_ofConst] at ha1
      simp only [pairWord_length]
      dsimp only [wb]; omega
    · simp only [V, xP, wP, w1P, w2P, len1Ok, len2Ok, progAnd, OracleProg.evalBool,
        OracleProg.eval, UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord,
        natOfBits_natToBits, headBool, List.headD_cons, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hw₁, hw₂⟩, hacc₁, hacc₂⟩
  · rintro ⟨w, _, hacc⟩
    simp only [V, xP, wP, w1P, w2P, len1Ok, len2Ok, progAnd, OracleProg.evalBool,
      OracleProg.eval, UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord,
      natOfBits_natToBits, headBool, List.headD_cons, Bool.and_eq_true, decide_eq_true_eq] at hacc
    rcases hacc with ⟨⟨hw₁, hw₂⟩, hacc₁, hacc₂⟩
    exact ⟨⟨fstWord w, hw₁, hacc₁⟩, ⟨sndWord w, hw₂, hacc₂⟩⟩

/-- Closure of `InNP A` under binary union (`L₁ ∨ L₂`). -/
theorem inNP_or {A : Oracle} {L₁ L₂ : Lang} (h₁ : InNP A L₁) (h₂ : InNP A L₂) :
    InNP A (fun x => L₁ x || L₂ x) := by
  rcases h₁ with ⟨V₁, wb₁, hV₁⟩
  rcases h₂ with ⟨V₂, wb₂, hV₂⟩
  let xP : OracleProg := .unOp .fst .input
  let wP : OracleProg := .unOp .snd .input
  let tagP : OracleProg := .unOp .fst wP
  let bodyP : OracleProg := .unOp .snd wP
  let len1Ok : OracleProg := .binOp .leNat (.unOp .wordLen bodyP) (.comp (.polyEval wb₁) xP)
  let len2Ok : OracleProg := .binOp .leNat (.unOp .wordLen bodyP) (.comp (.polyEval wb₂) xP)
  let V : OracleProg :=
    .ite tagP
      (progAnd len2Ok (.comp V₂ (.binOp .pair xP bodyP)))
      (progAnd len1Ok (.comp V₁ (.binOp .pair xP bodyP)))
  let wb : PolyBound := (wb₁.add wb₂).add (PolyBound.ofConst 3)
  refine ⟨V, wb, fun x => ?_⟩
  simp only [Bool.or_eq_true, hV₁ x, hV₂ x]
  constructor
  · intro h
    rcases h with ⟨w₁, hw₁, hacc₁⟩ | ⟨w₂, hw₂, hacc₂⟩
    · refine ⟨pairWord [false] w₁, ?_, ?_⟩
      · have h1 := PolyBound.add_eval_ge (wb₁.add wb₂) (PolyBound.ofConst 3) x.length
        have h2 := PolyBound.add_eval_ge wb₁ wb₂ x.length
        simp only [PolyBound.eval_ofConst] at h1
        simp only [pairWord_length, List.length_singleton]; dsimp only [wb]; omega
      · simp only [V, xP, wP, tagP, bodyP, len1Ok, progAnd, OracleProg.evalBool, OracleProg.eval,
          UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord, headBool,
          List.headD_cons, Bool.false_eq_true, ↓reduceIte, natOfBits_natToBits,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hw₁, hacc₁⟩
    · refine ⟨pairWord [true] w₂, ?_, ?_⟩
      · have h1 := PolyBound.add_eval_ge (wb₁.add wb₂) (PolyBound.ofConst 3) x.length
        have h2 := PolyBound.add_eval_ge wb₁ wb₂ x.length
        simp only [PolyBound.eval_ofConst] at h1
        simp only [pairWord_length, List.length_singleton]; dsimp only [wb]; omega
      · simp only [V, xP, wP, tagP, bodyP, len2Ok, progAnd, OracleProg.evalBool, OracleProg.eval,
          UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord, headBool,
          List.headD_cons, ↓reduceIte, natOfBits_natToBits,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hw₂, hacc₂⟩
  · rintro ⟨w, _, hacc⟩
    simp only [V, xP, wP, tagP, bodyP, len1Ok, len2Ok, progAnd, OracleProg.evalBool, OracleProg.eval,
      UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits] at hacc
    split_ifs at hacc with htag
    · simp only [headBool, List.headD_cons, Bool.and_eq_true, decide_eq_true_eq] at hacc
      exact Or.inr ⟨sndWord w, hacc.1, hacc.2⟩
    · simp only [headBool, List.headD_cons, Bool.and_eq_true, decide_eq_true_eq] at hacc
      exact Or.inl ⟨sndWord w, hacc.1, hacc.2⟩

/-- Tagged finite disjoint union of `m` languages `Ls : Fin m → Lang`, decoding
`pairWord (natToBits i) x` to `Ls i x` (and `false` if `i ≥ m`). -/
def taggedUnion {m : Nat} (Ls : Fin m → Lang) (w : Word) : Bool :=
  let i := natOfBits (fstWord w)
  if hi : i < m then Ls ⟨i, hi⟩ (sndWord w) else false

/-- `InNP A` is closed under finite tagged disjoint unions (`Fin m → Lang`). -/
theorem inNP_taggedUnion {A : Oracle} :
    ∀ {m : Nat} (Ls : Fin m → Lang), (∀ i, InNP A (Ls i)) → InNP A (taggedUnion Ls)
  | 0, Ls, _ => by
    have heq : taggedUnion Ls = fun _ => false := by
      funext w; simp [taggedUnion]
    rw [heq]
    exact inP_subset_inNP A ⟨progConstBool false, fun _ => rfl⟩
  | m + 1, Ls, hLs => by
    have h0 := hLs 0
    have hrest := inNP_taggedUnion (fun i : Fin m => Ls i.succ) (fun i => hLs i.succ)
    rcases h0 with ⟨V₀, wb₀, hV₀⟩
    rcases hrest with ⟨V₁, wb₁, hV₁⟩
    let inpP : OracleProg := .unOp .fst .input
    let wP : OracleProg := .unOp .snd .input
    let idxP : OracleProg := .unOp .fst inpP
    let xP : OracleProg := .unOp .snd inpP
    let isZero : OracleProg := .binOp .leNat idxP (.constWord [])
    let decInp : OracleProg := .binOp .pair (.unOp .decNat idxP) xP
    let len0Ok : OracleProg := .binOp .leNat (.unOp .wordLen wP) (.comp (.polyEval wb₀) xP)
    let len1Ok : OracleProg := .binOp .leNat (.unOp .wordLen wP) (.comp (.polyEval wb₁) decInp)
    let V : OracleProg :=
      .ite isZero
        (progAnd len0Ok (.comp V₀ (.binOp .pair xP wP)))
        (progAnd len1Ok (.comp V₁ (.binOp .pair decInp wP)))
    let argB : PolyBound := (PolyBound.linear 3 2)
    let wb : PolyBound := wb₀.add (wb₁.comp argB)
    refine ⟨V, wb, fun z => ?_⟩
    have hdec_len : (pairWord (natToBits (natOfBits (fstWord z) - 1)) (sndWord z)).length ≤
        argB.eval z.length := by
      have h1 := fstWord_length_le z
      have h2 := sndWord_length_le z
      have h3 : (natToBits (natOfBits (fstWord z) - 1)).length ≤ (fstWord z).length :=
        natToBits_length_le_of_lt_two_pow _ _ (by have := natOfBits_lt_two_pow (fstWord z); omega)
      simp only [pairWord_length, argB, PolyBound.eval_linear]
      omega
    have hwb0 : wb₀.eval (sndWord z).length ≤ wb.eval z.length := by
      have h1 := wb₀.eval_mono (sndWord_length_le z)
      have h2 := PolyBound.add_eval_ge wb₀ (wb₁.comp argB) z.length
      dsimp only [wb]; omega
    have hwb1 : wb₁.eval (pairWord (natToBits (natOfBits (fstWord z) - 1)) (sndWord z)).length ≤
        wb.eval z.length := by
      have h1 := wb₁.eval_mono hdec_len
      have h2 := PolyBound.comp_eval_ge wb₁ argB z.length
      have h3 := PolyBound.add_eval_ge wb₀ (wb₁.comp argB) z.length
      dsimp only [wb]; omega
    by_cases hi0 : natOfBits (fstWord z) = 0
    · have htag : taggedUnion Ls z = Ls 0 (sndWord z) := by
        simp [taggedUnion, hi0]
      rw [htag, hV₀ (sndWord z)]
      constructor
      · rintro ⟨w, hw, hacc⟩
        refine ⟨w, le_trans hw hwb0, ?_⟩
        simp only [V, inpP, wP, idxP, xP, isZero, len0Ok, progAnd, OracleProg.evalBool, OracleProg.eval,
          UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord, hi0, natOfBits,
          le_refl, decide_true, headBool, List.headD_cons, ↓reduceIte, natOfBits_natToBits,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hw, hacc⟩
      · rintro ⟨w, _, hacc⟩
        simp only [V, inpP, wP, idxP, xP, isZero, len0Ok, progAnd, OracleProg.evalBool, OracleProg.eval,
          UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord, hi0, natOfBits,
          le_refl, decide_true, headBool, List.headD_cons, ↓reduceIte, natOfBits_natToBits,
          Bool.and_eq_true, decide_eq_true_eq] at hacc
        exact ⟨w, hacc.1, hacc.2⟩
    · have hpos : 0 < natOfBits (fstWord z) := Nat.pos_of_ne_zero hi0
      have hnotle : ¬ (natOfBits (fstWord z) ≤ 0) := by omega
      have htag : taggedUnion Ls z =
          taggedUnion (fun i : Fin m => Ls i.succ)
            (pairWord (natToBits (natOfBits (fstWord z) - 1)) (sndWord z)) := by
        simp only [taggedUnion, fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits]
        by_cases hlt : natOfBits (fstWord z) < m + 1
        · have hlt' : natOfBits (fstWord z) - 1 < m := by omega
          simp only [hlt, hlt', ↓reduceDIte]
          congr 1
          exact Fin.ext (by simp; omega)
        · have hlt' : ¬ (natOfBits (fstWord z) - 1 < m) := by omega
          simp [hlt, hlt']
      rw [htag, hV₁ (pairWord (natToBits (natOfBits (fstWord z) - 1)) (sndWord z))]
      constructor
      · rintro ⟨w, hw, hacc⟩
        refine ⟨w, le_trans hw hwb1, ?_⟩
        simp only [V, inpP, wP, idxP, xP, isZero, decInp, len1Ok, progAnd, OracleProg.evalBool,
          OracleProg.eval, UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord,
          natOfBits, hnotle, decide_false, headBool, List.headD_cons, Bool.false_eq_true,
          ↓reduceIte, natOfBits_natToBits, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hw, hacc⟩
      · rintro ⟨w, _, hacc⟩
        simp only [V, inpP, wP, idxP, xP, isZero, decInp, len1Ok, progAnd, OracleProg.evalBool,
          OracleProg.eval, UnaryOp.eval, BinaryOp.eval, fstWord_pairWord, sndWord_pairWord,
          natOfBits, hnotle, decide_false, headBool, List.headD_cons, Bool.false_eq_true,
          ↓reduceIte, natOfBits_natToBits, Bool.and_eq_true, decide_eq_true_eq] at hacc
        exact ⟨w, hacc.1, hacc.2⟩

/-! ## Section 4: Boolean Cube Maximum Chain Alternation and Exact Parity -/

/-- Pointwise partial order on `BinVec m`: `u ≤ v` iff every `true` coordinate of `u` is
also `true` in `v`. -/
def vecLe {m : Nat} (u v : BinVec m) : Prop :=
  ∀ i : Fin m, u i = true → v i = true

/-- Strict pointwise order on `BinVec m`: `u < v` iff `u ≤ v` and `u ≠ v`. -/
def vecLt {m : Nat} (u v : BinVec m) : Prop :=
  vecLe u v ∧ u ≠ v

/-- Decidability of `vecLe`. -/
instance {m : Nat} (u v : BinVec m) : Decidable (vecLe u v) :=
  inferInstanceAs (Decidable (∀ i : Fin m, u i = true → v i = true))

/-- Decidability of `vecLt`. -/
instance {m : Nat} (u v : BinVec m) : Decidable (vecLt u v) :=
  inferInstanceAs (Decidable (vecLe u v ∧ u ≠ v))

/-- The all-false bottom vector `0^m` of `{0, 1}^m`. -/
def zeroVec (m : Nat) : BinVec m := fun _ => false

/-- Hamming weight of `v : BinVec m`: number of coordinates equal to `true`. -/
def vecWeight {m : Nat} (v : BinVec m) : Nat :=
  (Finset.univ.filter fun i : Fin m => v i = true).card

/-- Hamming weight is always at most `m`. -/
theorem vecWeight_le {m : Nat} (v : BinVec m) : vecWeight v ≤ m := by
  unfold vecWeight
  calc
    (Finset.univ.filter fun i : Fin m => v i = true).card ≤ Finset.univ.card :=
      Finset.card_filter_le _ _
    _ = m := by simp

/-- Monotonicity of Hamming weight with respect to `vecLe`. -/
theorem vecWeight_mono {m : Nat} {u v : BinVec m} (h : vecLe u v) :
    vecWeight u ≤ vecWeight v := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h i hi

/-- Strict monotonicity of Hamming weight with respect to `vecLt`. -/
theorem vecWeight_strict_mono {m : Nat} {u v : BinVec m} (h : vecLt u v) :
    vecWeight u < vecWeight v := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h.1 i hi, fun heq => h.2 ?_⟩
  funext i
  have hi : (i ∈ Finset.univ.filter fun j : Fin m => u j = true) ↔
      (i ∈ Finset.univ.filter fun j : Fin m => v j = true) := by rw [heq]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  cases hu : u i <;> cases hv : v i <;> simp_all

/-- Reflexivity of `vecLe`. -/
theorem vecLe_refl {m : Nat} (v : BinVec m) : vecLe v v := fun _ h => h

/-- Transitivity of `vecLe`. -/
theorem vecLe_trans {m : Nat} {u v w : BinVec m} (h1 : vecLe u v) (h2 : vecLe v w) :
    vecLe u w := fun i hi => h2 i (h1 i hi)

/-- `zeroVec m` is the bottom element of `vecLe`. -/
theorem zeroVec_le {m : Nat} (v : BinVec m) : vecLe (zeroVec m) v := fun _ h => by
  simp [zeroVec] at h

/-- Existence of a strictly increasing alternating chain of `r` color flips
`0^m = c 0 < c 1 < … < c r ≤ v` with `E (c j) ≠ E (c (j + 1))`. -/
def HasAltChain {m : Nat} (E : BinVec m → Bool) (v : BinVec m) (r : Nat) : Prop :=
  ∃ c : Fin (r + 1) → BinVec m,
    c 0 = zeroVec m ∧
    vecLe (c (Fin.last r)) v ∧
    ∀ j : Fin r, vecLt (c j.castSucc) (c j.succ) ∧ E (c j.castSucc) ≠ E (c j.succ)

/-- Every vector has a trivial 0-flip alternating chain starting at `0^m`. -/
theorem hasAltChain_zero {m : Nat} (E : BinVec m → Bool) (v : BinVec m) :
    HasAltChain E v 0 :=
  ⟨fun _ => zeroVec m, rfl, zeroVec_le v, fun j => Fin.elim0 j⟩

/-- Any alternating chain up to `v` has at most `vecWeight v` flips. -/
theorem hasAltChain_le_weight {m : Nat} {E : BinVec m → Bool} {v : BinVec m} {r : Nat}
    (h : HasAltChain E v r) : r ≤ vecWeight v := by
  rcases h with ⟨c, _, hlast, hstep⟩
  have hwt : ∀ j : Nat, (hj : j ≤ r) → j ≤ vecWeight (c ⟨j, Nat.lt_succ_of_le hj⟩) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hkr
      have hklt : k < r := hkr
      have h1 := ih (Nat.le_of_lt hklt)
      have h2 := vecWeight_strict_mono (hstep ⟨k, hklt⟩).1
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  exact le_trans (hwt r (le_refl r)) (vecWeight_mono hlast)

/-- Downward monotonicity of `HasAltChain` in the flip count `r`. -/
theorem hasAltChain_mono_r {m : Nat} {E : BinVec m → Bool} {v : BinVec m} {r₁ r₂ : Nat}
    (hr : r₁ ≤ r₂) (h : HasAltChain E v r₂) : HasAltChain E v r₁ := by
  rcases h with ⟨c, hc0, hlast, hstep⟩
  have hchain_le : ∀ a b : Fin (r₂ + 1), a ≤ b → vecLe (c a) (c b) := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this; exact vecLe_refl _
    | succ t ih =>
      have hlt : a.val + t < r₂ := by omega
      have hprev := ih ⟨a.val + t, by omega⟩ (by simp [Fin.le_def]) (by rfl)
      have h1 := (hstep ⟨a.val + t, hlt⟩).1.1
      have hb : (⟨a.val + t, hlt⟩ : Fin r₂).succ = b := Fin.ext (by simp; omega)
      rw [← hb]
      exact vecLe_trans hprev h1
  refine ⟨fun i => c ⟨i.val, by omega⟩, hc0, ?_, fun j => hstep ⟨j.val, by omega⟩⟩
  exact vecLe_trans (hchain_le ⟨r₁, by omega⟩ (Fin.last r₂) (by simp [Fin.le_def]; omega)) hlast

/-- Upward monotonicity of `HasAltChain` in the endpoint vector `v`. -/
theorem hasAltChain_mono_v {m : Nat} {E : BinVec m → Bool} {u v : BinVec m} {r : Nat}
    (huv : vecLe u v) (h : HasAltChain E u r) : HasAltChain E v r := by
  rcases h with ⟨c, hc0, hlast, hstep⟩
  exact ⟨c, hc0, vecLe_trans hlast huv, hstep⟩

/-- Computable maximum number of color flips along a strictly increasing chain ending at `v`,
via direct dynamic programming over the finite Boolean cube `{0, 1}^m` (strictly decreasing in
`vecWeight v` so well-founded and executable with `decide`). -/
def maxChainAltAux {m : Nat} (E : BinVec m → Bool) : Nat → BinVec m → Nat
  | 0, _ => 0
  | fuel + 1, v =>
    let preds := Finset.univ.filter fun u : BinVec m => vecLt u v
    preds.sup fun u => maxChainAltAux E fuel u + if E u != E v then 1 else 0

/-- Computable maximum chain-alternation depth `alt(v)` of `E : BinVec m → Bool` at `v`. -/
def maxChainAlt {m : Nat} (E : BinVec m → Bool) (v : BinVec m) : Nat :=
  maxChainAltAux E m v

private theorem maxChainAltAux_le_weight {m : Nat} (E : BinVec m → Bool) :
    ∀ fuel (v : BinVec m), maxChainAltAux E fuel v ≤ vecWeight v
  | 0, _ => Nat.zero_le _
  | fuel + 1, v => by
    simp only [maxChainAltAux, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    intro u huv
    have h1 := maxChainAltAux_le_weight E fuel u
    have h2 := vecWeight_strict_mono huv
    split_ifs <;> omega

/-- `maxChainAlt E v` is at most the Hamming weight of `v`. -/
theorem maxChainAlt_le_weight {m : Nat} (E : BinVec m → Bool) (v : BinVec m) :
    maxChainAlt E v ≤ vecWeight v :=
  maxChainAltAux_le_weight E m v

/-- `maxChainAlt E v ≤ m` for every `v ∈ {0, 1}^m`. -/
theorem maxChainAlt_le {m : Nat} (E : BinVec m → Bool) (v : BinVec m) :
    maxChainAlt E v ≤ m :=
  le_trans (maxChainAlt_le_weight E v) (vecWeight_le v)

private theorem maxChainAltAux_fuel_indep {m : Nat} (E : BinVec m → Bool) :
    ∀ fuel₁ fuel₂ (v : BinVec m), vecWeight v ≤ fuel₁ → vecWeight v ≤ fuel₂ →
      maxChainAltAux E fuel₁ v = maxChainAltAux E fuel₂ v
  | 0, 0, _, _, _ => rfl
  | 0, fuel₂ + 1, v, h1, _ => by
    have hwt0 : vecWeight v = 0 := Nat.eq_zero_of_le_zero h1
    simp only [maxChainAltAux]
    symm
    apply Nat.eq_zero_of_le_zero
    simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    intro u huv
    have := vecWeight_strict_mono huv
    omega
  | fuel₁ + 1, 0, v, _, h2 => by
    have hwt0 : vecWeight v = 0 := Nat.eq_zero_of_le_zero h2
    simp only [maxChainAltAux]
    apply Nat.eq_zero_of_le_zero
    simp only [Finset.sup_le_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    intro u huv
    have := vecWeight_strict_mono huv
    omega
  | fuel₁ + 1, fuel₂ + 1, v, h1, h2 => by
    simp only [maxChainAltAux]
    apply Finset.sup_congr rfl
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hw : vecWeight u < vecWeight v := vecWeight_strict_mono hu
    rw [maxChainAltAux_fuel_indep E fuel₁ fuel₂ u (by omega) (by omega)]

/-- Exact DP recurrence for `maxChainAlt E v`. -/
theorem maxChainAlt_eq_sup {m : Nat} (E : BinVec m → Bool) (v : BinVec m) :
    maxChainAlt E v =
      (Finset.univ.filter fun u : BinVec m => vecLt u v).sup fun u =>
        maxChainAlt E u + if E u != E v then 1 else 0 := by
  have h1 : maxChainAlt E v = maxChainAltAux E (m + 1) v :=
    maxChainAltAux_fuel_indep E m (m + 1) v (vecWeight_le v) (le_trans (vecWeight_le v) (Nat.le_succ _))
  rw [h1, maxChainAltAux]
  rfl

/-- Strict-order transition inequality for `maxChainAlt`. -/
theorem maxChainAlt_step_le {m : Nat} (E : BinVec m → Bool) {u v : BinVec m} (h : vecLt u v) :
    maxChainAlt E u + (if E u != E v then 1 else 0) ≤ maxChainAlt E v := by
  conv_rhs => rw [maxChainAlt_eq_sup]
  exact Finset.le_sup (f := fun w => maxChainAlt E w + if E w != E v then 1 else 0)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- Monotonicity of `maxChainAlt` with respect to `vecLe`. -/
theorem maxChainAlt_mono {m : Nat} (E : BinVec m → Bool) {u v : BinVec m} (h : vecLe u v) :
    maxChainAlt E u ≤ maxChainAlt E v := by
  by_cases heq : u = v
  · subst heq; exact le_refl _
  · have hstep := maxChainAlt_step_le E ⟨h, heq⟩
    omega

/-- **Exact Parity Identity (`maxChainAlt_parity_eq_eval`):**
For every truth table `E : BinVec m → Bool` and every `v ∈ {0, 1}^m`,
`E v = xor (E (zeroVec m)) (maxChainAlt E v % 2 == 1)`. -/
theorem maxChainAlt_parity_eq_eval {m : Nat} (E : BinVec m → Bool) :
    ∀ v : BinVec m, E v = xor (E (zeroVec m)) (maxChainAlt E v % 2 == 1) := by
  have haux : ∀ k (v : BinVec m), vecWeight v ≤ k →
      E v = xor (E (zeroVec m)) (maxChainAlt E v % 2 == 1) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have hv0 : v = zeroVec m := by
        funext i
        cases hvi : v i with
        | false => rfl
        | true =>
          have hpos : 0 < vecWeight v := Finset.card_pos.mpr ⟨i, by simp [hvi]⟩
          omega
      subst hv0
      have halt0 : maxChainAlt E (zeroVec m) = 0 := by
        have hle := maxChainAlt_le_weight E (zeroVec m)
        omega
      simp [halt0]
    | succ k ih =>
      intro v hv
      by_cases hv0 : v = zeroVec m
      · subst hv0
        have hwt0 : vecWeight (zeroVec m) = 0 := by
          simp [vecWeight, zeroVec]
        have halt0 : maxChainAlt E (zeroVec m) = 0 := by
          have hle := maxChainAlt_le_weight E (zeroVec m)
          omega
        simp [halt0]
      · have hne : (Finset.univ.filter fun u : BinVec m => vecLt u v).Nonempty :=
          ⟨zeroVec m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, zeroVec_le v, Ne.symm hv0⟩⟩
        obtain ⟨u, hu_mem, hu_max⟩ :=
          Finset.exists_mem_eq_sup _ hne (fun u => maxChainAlt E u + if E u != E v then 1 else 0)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
        have hw_u : vecWeight u ≤ k := by
          have := vecWeight_strict_mono hu_mem
          omega
        have ihu := ih u hw_u
        have hmax : maxChainAlt E v = maxChainAlt E u + if E u != E v then 1 else 0 := by
          rw [maxChainAlt_eq_sup, hu_max]
        rw [hmax]
        have hsucc_par : ∀ n : Nat, ((n + 1) % 2 == 1) = !(n % 2 == 1) := by
          intro n
          rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
          · simp [Nat.add_mod, h0]
          · simp [Nat.add_mod, h1]
        cases hEu : E u <;> cases hEv : E v <;> rw [hEu] at ihu
        · simp [← ihu]
        · simp only [Bool.false_bne, ↓reduceIte, hsucc_par]
          cases h0 : E (zeroVec m) <;> cases hm : (maxChainAlt E u % 2 == 1) <;>
            rw [h0, hm] at ihu <;> simp at ihu ⊢
        · simp only [Bool.true_bne, Bool.not_false, ↓reduceIte, hsucc_par]
          cases h0 : E (zeroVec m) <;> cases hm : (maxChainAlt E u % 2 == 1) <;>
            rw [h0, hm] at ihu <;> simp at ihu ⊢
        · simp [← ihu]
  intro v
  exact haux m v (vecWeight_le v)

/-- Every `r ≤ maxChainAlt E v` is witnessed by an explicit strictly increasing alternating
chain `0^m = c 0 < c 1 < … < c r ≤ v`. -/
theorem hasAltChain_of_le_maxChainAlt {m : Nat} (E : BinVec m → Bool) :
    ∀ v : BinVec m, HasAltChain E v (maxChainAlt E v) := by
  have haux : ∀ k (v : BinVec m), vecWeight v ≤ k → HasAltChain E v (maxChainAlt E v) := by
    intro k
    induction k with
    | zero =>
      intro v hv
      have h0 : maxChainAlt E v = 0 := Nat.eq_zero_of_le_zero (le_trans (maxChainAlt_le_weight E v) hv)
      rw [h0]
      exact hasAltChain_zero E v
    | succ k ih =>
      intro v hv
      by_cases hv0 : v = zeroVec m
      · subst hv0
        have hwt0 : vecWeight (zeroVec m) = 0 := by simp [vecWeight, zeroVec]
        have h0 : maxChainAlt E (zeroVec m) = 0 :=
          Nat.eq_zero_of_le_zero (le_trans (maxChainAlt_le_weight E (zeroVec m)) (by omega))
        rw [h0]
        exact hasAltChain_zero E (zeroVec m)
      · have hne : (Finset.univ.filter fun u : BinVec m => vecLt u v).Nonempty :=
          ⟨zeroVec m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, zeroVec_le v, Ne.symm hv0⟩⟩
        obtain ⟨u, hu_mem, hu_max⟩ :=
          Finset.exists_mem_eq_sup _ hne (fun u => maxChainAlt E u + if E u != E v then 1 else 0)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu_mem
        have hw_u : vecWeight u ≤ k := by have := vecWeight_strict_mono hu_mem; omega
        have hmax : maxChainAlt E v = maxChainAlt E u + if E u != E v then 1 else 0 := by
          rw [maxChainAlt_eq_sup, hu_max]
        rcases ih u hw_u with ⟨c, hc0, hclast, hcstep⟩
        rw [hmax]
        by_cases hdiff : E u = E v
        · simp only [hdiff, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ⟨c, hc0, vecLe_trans hclast hu_mem.1, hcstep⟩
        · have hbne : (E u != E v) = true := bne_iff_ne.mpr hdiff
          simp only [hbne, ↓reduceIte]
          -- Note: `E (c (last)) = E u` by parity identity on `u`!
          have hpar_c : ∀ j : Nat, (hj : j ≤ maxChainAlt E u) →
              E (c ⟨j, Nat.lt_succ_of_le hj⟩) = xor (E (zeroVec m)) (j % 2 == 1) := by
            intro j
            induction j with
            | zero => intro _; simp [hc0]
            | succ t iht =>
              intro ht
              have hprev := iht (Nat.le_of_lt ht)
              have hne_t := (hcstep ⟨t, ht⟩).2
              have hmod : ((t + 1) % 2 == 1) = !(t % 2 == 1) := by
                rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
                · simp [Nat.add_mod, h0]
                · simp [Nat.add_mod, h1]
              rw [hmod]
              cases h0 : E (zeroVec m) <;> cases h1 : (t % 2 == 1) <;>
                cases h2 : E (c ⟨t, by omega⟩) <;> cases h3 : E (c ⟨t + 1, by omega⟩) <;>
                simp_all
          have hElast : E (c (Fin.last (maxChainAlt E u))) = E u := by
            rw [maxChainAlt_parity_eq_eval E u]
            exact hpar_c (maxChainAlt E u) (le_refl _)
          let r := maxChainAlt E u
          let c' : Fin (r + 1 + 1) → BinVec m := fun i =>
            if hi : i.val ≤ r then c ⟨i.val, Nat.lt_succ_of_le hi⟩ else v
          refine ⟨c', by simp [c', hc0], ?_, fun j => ?_⟩
          · have hlast_eq : c' (Fin.last (r + 1)) = v := by
              simp only [c', Fin.val_last]
              split_ifs with hle
              · omega
              · rfl
            rw [hlast_eq]
            exact vecLe_refl v
          by_cases hj : j.val < r
          · have h1 : c' j.castSucc = c ⟨j.val, by omega⟩ := by
              simp [c', Nat.le_of_lt hj]
            have h2 : c' j.succ = c ⟨j.val + 1, by omega⟩ := by
              simp [c', Nat.succ_le_of_lt hj]
            rw [h1, h2]
            exact hcstep ⟨j.val, hj⟩
          · have hjeq : j.val = r := by omega
            have h1 : c' j.castSucc = c (Fin.last r) := by
              simp [c', hjeq, Fin.last]
            have h2 : c' j.succ = v := by
              simp [c', hjeq]
            rw [h1, h2]
            have hle_v : vecLe (c (Fin.last r)) v := vecLe_trans hclast hu_mem.1
            have hne_E : E (c (Fin.last r)) ≠ E v := by rw [hElast]; exact hdiff
            exact ⟨⟨hle_v, fun heq => hne_E (congrArg E heq)⟩, hne_E⟩
  intro v
  exact haux m v (vecWeight_le v)

/-- Conversely, every alternating chain of `r` flips below `v` certifies `r ≤ maxChainAlt E v`. -/
theorem le_maxChainAlt_of_hasAltChain {m : Nat} {E : BinVec m → Bool} {v : BinVec m} {r : Nat}
    (h : HasAltChain E v r) : r ≤ maxChainAlt E v := by
  rcases h with ⟨c, _, hlast, hstep⟩
  have haux : ∀ j : Nat, (hj : j ≤ r) → j ≤ maxChainAlt E (c ⟨j, Nat.lt_succ_of_le hj⟩) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ t ih =>
      intro ht
      have h1 := ih (Nat.le_of_lt ht)
      have hs := hstep ⟨t, ht⟩
      have hstep_le := maxChainAlt_step_le E hs.1
      have hbne : (E (c ⟨t, by omega⟩) != E (c ⟨t + 1, by omega⟩)) = true :=
        bne_iff_ne.mpr hs.2
      simp only [Fin.castSucc_mk, Fin.succ_mk, hbne, ↓reduceIte] at hstep_le
      omega
  exact le_trans (haux r (le_refl r)) (maxChainAlt_mono E hlast)

/-- **Exact Chain Characterization (`le_maxChainAlt_iff_hasAltChain`):**
`r ≤ maxChainAlt E v` if and only if there exists a strictly increasing `r`-flip alternating
chain from `0^m` to some vector `≤ v`. -/
theorem le_maxChainAlt_iff_hasAltChain {m : Nat} (E : BinVec m → Bool) (v : BinVec m) (r : Nat) :
    r ≤ maxChainAlt E v ↔ HasAltChain E v r :=
  ⟨fun hr => hasAltChain_mono_r hr (hasAltChain_of_le_maxChainAlt E v),
   le_maxChainAlt_of_hasAltChain⟩

/-! ## Section 5: MSB Binary Search and Engine 1 (Census Binary Search) -/

/-- Exact `k`-step MSB binary search history on a monotone threshold oracle `P : Nat → Bool`. -/
def msbSearchHist (k : Nat) (P : Nat → Bool) : Nat → Word
  | 0 => []
  | j + 1 =>
    let h := msbSearchHist k P j
    h ++ [P (bitsMSBToNat (h ++ [true] ++ List.replicate (k - 1 - j) false))]

/-- Exact length of `msbSearchHist k P j`. -/
@[simp] theorem msbSearchHist_length (k : Nat) (P : Nat → Bool) (j : Nat) :
    (msbSearchHist k P j).length = j := by
  induction j with
  | zero => rfl
  | succ r ih => simp [msbSearchHist, ih]

/-- **Exact `k`-Step MSB Binary Search Recovery (`msbSearch_recovers_exact`):**
For every `r < 2 ^ k`, querying `P t := decide (t ≤ r)` for `k` MSB binary-search steps
recovers `r` identically (`bitsMSBToNat (msbSearchHist k P k) = r`). -/
theorem msbSearch_recovers_exact (k r : Nat) (hr : r < 2 ^ k) :
    bitsMSBToNat (msbSearchHist k (fun t => decide (t ≤ r)) k) = r := by
  have hinv : ∀ j ≤ k,
      bitsMSBToNat (msbSearchHist k (fun t => decide (t ≤ r)) j) * 2 ^ (k - j) ≤ r ∧
      r < (bitsMSBToNat (msbSearchHist k (fun t => decide (t ≤ r)) j) + 1) * 2 ^ (k - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [msbSearchHist, bitsMSBToNat, hr]
    | succ t ih =>
      intro ht
      rcases ih (Nat.le_of_succ_le ht) with ⟨hlo, hhi⟩
      set h := msbSearchHist k (fun t => decide (t ≤ r)) t
      set v := bitsMSBToNat h
      set rem := k - (t + 1)
      have hrem : k - 1 - t = rem := by omega
      have hpow : 2 ^ (k - t) = 2 * 2 ^ rem := by
        have : k - t = rem + 1 := by omega
        rw [this, Nat.pow_succ]; ring
      have hmid : bitsMSBToNat (h ++ [true] ++ List.replicate (k - 1 - t) false) =
          (2 * v + 1) * 2 ^ rem := by
        rw [hrem, bitsMSBToNat_append, bitsMSBToNat_append_singleton,
          bitsMSBToNat_replicate_false, List.length_replicate]
        dsimp only [v]
        simp
      simp only [msbSearchHist]
      rw [hmid]
      by_cases hcmp : (2 * v + 1) * 2 ^ rem ≤ r
      · simp only [hcmp, decide_true, bitsMSBToNat_append_singleton, ↓reduceIte]
        change (2 * v + 1) * 2 ^ rem ≤ r ∧ r < (2 * v + 1 + 1) * 2 ^ rem
        rw [hpow] at hhi
        exact ⟨hcmp, by nlinarith⟩
      · simp only [hcmp, decide_false, bitsMSBToNat_append_singleton, Bool.false_eq_true,
          ↓reduceIte, Nat.add_zero]
        change (2 * v) * 2 ^ rem ≤ r ∧ r < (2 * v + 1) * 2 ^ rem
        rw [hpow] at hlo
        exact ⟨by nlinarith, by omega⟩
  have hfinal := hinv k (le_refl k)
  simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hfinal
  omega

/-- Census language for a parallel query generator `Q` and oracle `O`: on input
`pairWord x (natToBits c)`, accepts iff at least `c` queries in `Q(x)` belong to `O`. -/
def censusLang (Q : OracleProg) (O : Lang) (w : Word) : Bool :=
  decide (natOfBits (sndWord w) ≤ ((decodeWordList (Q.eval emptyOracle (fstWord w))).map O).count true)

/-- **Engine 1a (`censusLang_inNP`):** For every `O ∈ NP^A` and query generator `Q`, the
monotone census predicate `censusLang Q O` belongs to `NP^A`. -/
theorem censusLang_inNP {A : Oracle} (Q : OracleProg) {O : Lang} (hO : InNP A O) :
    InNP A (censusLang Q O) := by
  rcases hO with ⟨V, wb, hV⟩
  let qB : PolyBound := Q.polyBound
  let wbQ : PolyBound := wb.comp qB
  let witListB : PolyBound :=
    qB.mul ((wbQ.add wbQ).add (PolyBound.ofConst 2))
  let totalWB : PolyBound := ((qB.add qB).add witListB).add (PolyBound.ofConst 1)
  -- Verifier on `pairWord (pairWord x cBits) (pairWord mask witsEnc)`:
  let inpP : OracleProg := .unOp .fst .input
  let xP : OracleProg := .unOp .fst inpP
  let cP : OracleProg := .unOp .snd inpP
  let witP : OracleProg := .unOp .snd .input
  let maskP : OracleProg := .unOp .fst witP
  let witsP : OracleProg := .unOp .snd witP
  let qsP : OracleProg := .comp Q.stripOracle xP
  let mP : OracleProg := .unOp .listLen qsP
  let lenMaskOk : OracleProg := .binOp .eqWord (.unOp .wordLen maskP) mP
  let countOk : OracleProg := .binOp .leNat cP (.unOp .popcount maskP)
  -- Inside `allRange` on `pairWord z (natToBits i)` where `z = pairWord (pairWord x cBits) (pairWord mask witsEnc)`:
  let zP : OracleProg := .unOp .fst .input
  let iP : OracleProg := .unOp .snd .input
  let zxP : OracleProg := .unOp .fst (.unOp .fst zP)
  let zMaskP : OracleProg := .unOp .fst (.unOp .snd zP)
  let zWitsP : OracleProg := .unOp .snd (.unOp .snd zP)
  let qiP : OracleProg := .binOp .listNth (.comp Q.stripOracle zxP) iP
  let wiP : OracleProg := .binOp .listNth zWitsP iP
  let bitI : OracleProg := .binOp .getBit zMaskP iP
  let wiLenOk : OracleProg := .binOp .leNat (.unOp .wordLen wiP) (.comp (.polyEval wb) qiP)
  let itemOk : OracleProg :=
    .ite bitI (progAnd wiLenOk (.comp V (.binOp .pair qiP wiP))) (progConstBool true)
  let allOk : OracleProg := .allRange qB mP itemOk
  let Vc : OracleProg := progAnd (progAnd lenMaskOk countOk) allOk
  refine ⟨Vc, totalWB, fun z => ?_⟩
  let x := fstWord z
  let c := natOfBits (sndWord z)
  let qs := decodeWordList (Q.eval emptyOracle x)
  have hqs_len : qs.length ≤ qB.eval x.length :=
    le_trans (decodeWordList_length_le _) (Q.eval_length_le emptyOracle x)
  have hqB_z : qs.length ≤ qB.eval z.length :=
    le_trans hqs_len (qB.eval_mono (fstWord_length_le z))
  have hmin_all : ∀ w : Word, min qs.length (qB.eval (pairWord z w).length) = qs.length := by
    intro w
    apply Nat.min_eq_left
    exact le_trans hqB_z (qB.eval_mono (by simp [pairWord_length]; omega))
  simp only [censusLang, decide_eq_true_eq]
  constructor
  · intro hc
    -- Construct witness list for all YES queries in `qs`
    have hex : ∀ i : Fin qs.length,
        ∃ wi : Word, wi.length ≤ wbQ.eval z.length ∧
          (O (qs[i.val]) = true → wi.length ≤ wb.eval (qs[i.val]).length ∧
            V.evalBool A (pairWord (qs[i.val]) wi) = true) := by
      intro i
      by_cases hOi : O (qs[i.val]) = true
      · obtain ⟨wi, hwi_len, hwi_acc⟩ := (hV (qs[i.val])).mp hOi
        have hqi_len : (qs[i.val]).length ≤ qB.eval z.length := by
          have h1 := decodeWordList_mem_length_le (List.getElem_mem i.isLt)
          have h2 := Q.eval_length_le emptyOracle x
          have h3 := qB.eval_mono (fstWord_length_le z)
          exact le_trans h1 (le_trans h2 h3)
        have hwi_wbQ : wi.length ≤ wbQ.eval z.length :=
          le_trans hwi_len (le_trans (wb.eval_mono hqi_len) (PolyBound.comp_eval_ge wb qB z.length))
        exact ⟨wi, hwi_wbQ, fun _ => ⟨hwi_len, hwi_acc⟩⟩
      · exact ⟨[], Nat.zero_le _, fun h => absurd h hOi⟩
    choose wFn hwFn using hex
    let mask := qs.map O
    let wits := List.ofFn wFn
    refine ⟨pairWord mask (encodeWordList wits), ?_, ?_⟩
    · have hwits_len : (encodeWordList wits).length ≤ witListB.eval z.length := by
        have h1 := encodeWordList_length_le wits (wbQ.eval z.length) (by
          intro w hw
          simp only [wits, List.mem_ofFn] at hw
          rcases hw with ⟨i, rfl⟩
          exact (hwFn i).1)
        simp only [wits, List.length_ofFn] at h1
        have h2 := PolyBound.mul_eval_ge qB ((wbQ.add wbQ).add (PolyBound.ofConst 2)) z.length
        have h3 := PolyBound.add_eval_ge (wbQ.add wbQ) (PolyBound.ofConst 2) z.length
        have h4 := PolyBound.add_eval_ge wbQ wbQ z.length
        simp only [PolyBound.eval_ofConst] at h3
        have hmul : qs.length * (2 * wbQ.eval z.length + 2) ≤
            qB.eval z.length * ((wbQ.add wbQ).add (PolyBound.ofConst 2)).eval z.length :=
          Nat.mul_le_mul hqB_z (by omega)
        exact le_trans h1 (le_trans hmul h2)
      have hmask_len : mask.length ≤ qB.eval z.length := by simp [mask]; exact hqB_z
      have ha1 := PolyBound.add_eval_ge ((qB.add qB).add witListB) (PolyBound.ofConst 1) z.length
      have ha2 := PolyBound.add_eval_ge (qB.add qB) witListB z.length
      have ha3 := PolyBound.add_eval_ge qB qB z.length
      simp only [PolyBound.eval_ofConst] at ha1
      simp only [pairWord_length]; dsimp only [totalWB]; omega
    · simp only [Vc, lenMaskOk, countOk, allOk, inpP, xP, cP, witP, maskP, qsP, mP,
        progAnd, OracleProg.evalBool, OracleProg.eval, UnaryOp.eval, BinaryOp.eval,
        OracleProg.eval_stripOracle, fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits,
        headBool, List.headD_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      have hmlen : mask.length = qs.length := by simp [mask]
      have hmin' := hmin_all (pairWord mask (encodeWordList wits))
      refine ⟨⟨by rw [hmlen], hc⟩, ?_⟩
      rw [hmin', List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      simp only [itemOk, bitI, wiLenOk, qiP, wiP, zP, iP, zxP, zMaskP, zWitsP, progAnd,
        OracleProg.eval, UnaryOp.eval, BinaryOp.eval, OracleProg.eval_stripOracle,
        fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits, decodeWordList_encodeWordList]
      have hbit : mask.getD i false = O qs[i] := by
        simp [mask, List.getD_eq_getElem?_getD, hi]
      have hqi : (decodeWordList (Q.eval emptyOracle (fstWord z))).getD i [] = qs[i] := by
        simp [qs, x, List.getD_eq_getElem?_getD, hi]
      have hwi : wits.getD i [] = wFn ⟨i, hi⟩ := by simp [wits, List.getD_eq_getElem?_getD, hi]
      rw [hbit]
      by_cases hOi : O qs[i] = true
      · simp only [hOi, headBool, List.headD_cons, ↓reduceIte, hqi, hwi,
          Bool.and_eq_true, decide_eq_true_eq]
        exact (hwFn ⟨i, hi⟩).2 hOi
      · simp [hOi, headBool, progConstBool, OracleProg.eval]
  · rintro ⟨w, _, hacc⟩
    simp only [Vc, lenMaskOk, countOk, allOk, inpP, xP, cP, witP, maskP, qsP, mP,
      progAnd, OracleProg.evalBool, OracleProg.eval, UnaryOp.eval, BinaryOp.eval,
      OracleProg.eval_stripOracle, fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits,
      headBool, List.headD_cons, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hacc
    rcases hacc with ⟨⟨hlen_eq, hcnt⟩, hall⟩
    have hmask_len : (fstWord w).length = qs.length := natToBits_injective hlen_eq
    have hmin_w : min qs.length (qB.eval (pairWord z w).length) = qs.length := by
      apply Nat.min_eq_left
      exact le_trans hqB_z (qB.eval_mono (by simp [pairWord_length]; omega))
    rw [hmin_w, List.all_eq_true] at hall
    -- Every `true` bit in `fstWord w` certifies `O qs[i] = true`, hence `count true ≤ (qs.map O).count true`!
    have hle_cnt : ∀ (u v : Word), u.length = v.length →
        (∀ i < u.length, u.getD i false = true → v.getD i false = true) →
        u.count true ≤ v.count true := by
      intro u
      induction u with
      | nil => intro v _ _; simp
      | cons a as ih =>
        intro v hv hpoint
        cases v with
        | nil => simp at hv
        | cons b bs =>
          simp only [List.length_cons, Nat.succ.injEq] at hv
          have hsub := ih bs hv (fun k hk h => hpoint (k + 1) (Nat.succ_lt_succ hk) h)
          have h0 : a = true → b = true := hpoint 0 (Nat.succ_pos _)
          cases a <;> cases b
          · simp [hsub]
          · simp; omega
          · exact absurd (h0 rfl) (by decide)
          · simp; omega
    have hpoint : ∀ i < (fstWord w).length,
        (fstWord w).getD i false = true → (qs.map O).getD i false = true := by
      intro i hi hbi
      have hiq : i < qs.length := by omega
      have hitem := hall i (List.mem_range.mpr hiq)
      simp only [itemOk, bitI, wiLenOk, qiP, wiP, zP, iP, zxP, zMaskP, zWitsP, progAnd,
        OracleProg.eval, UnaryOp.eval, BinaryOp.eval, OracleProg.eval_stripOracle,
        fstWord_pairWord, sndWord_pairWord, natOfBits_natToBits, hbi, headBool,
        List.headD_cons, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hitem
      have hqi : qs.getD i [] = qs[i] := by simp [List.getD_eq_getElem?_getD, hiq]
      rw [hqi] at hitem
      have hOi : O qs[i] = true := (hV qs[i]).mpr ⟨(decodeWordList (sndWord w)).getD i [], hitem.1, hitem.2⟩
      simp [List.getD_eq_getElem?_getD, hiq, hOi]
    exact le_trans hcnt (hle_cnt (fstWord w) (qs.map O) (by simp [hmask_len]) hpoint)

/-- **Engine 1b (`beigel91_parallel_to_adaptive_census`):**
If a parallel query machine `M` issues at most `2 ^ k - 1` queries to `O ∈ NP^A` and its
output depends only on the census count `((M.queries x).map O).count true` via a base
polynomial-time evaluator `symEval`, then `L` is decided in `k` adaptive queries to `NP^A`. -/
theorem beigel91_parallel_to_adaptive_census {A : Oracle} {k : Nat} {L : Lang}
    (O : Lang) (hO : InNP A O) (Q symEval : OracleProg)
    (hlen : ∀ x, (decodeWordList (Q.eval emptyOracle x)).length ≤ 2 ^ k - 1)
    (hL : ∀ x, symEval.evalBool emptyOracle
      (pairWord x (natToBits (((decodeWordList (Q.eval emptyOracle x)).map O).count true))) = L x) :
    InPAdaptiveNP A k L := by
  let xP : OracleProg := .unOp .fst .input
  let hP : OracleProg := .unOp .snd .input
  let remP : OracleProg := .binOp .subNat (progConstNat (k - 1)) (.unOp .wordLen hP)
  let candWord : OracleProg :=
    .binOp .append (.binOp .append hP (.constWord [true]))
      (.repFalse (PolyBound.ofConst k) remP)
  let qProg : OracleProg := .binOp .pair xP (.unOp .bitsMSBToNat candWord)
  let outProg : OracleProg := .comp symEval (.binOp .pair xP (.unOp .bitsMSBToNat hP))
  refine ⟨censusLang Q O, ⟨qProg, outProg⟩, censusLang_inNP Q hO, fun x => ?_⟩
  let r := ((decodeWordList (Q.eval emptyOracle x)).map O).count true
  have hr_lt : r < 2 ^ k := by
    have h1 : r ≤ (decodeWordList (Q.eval emptyOracle x)).length := by
      have hc := List.count_le_length (l := (decodeWordList (Q.eval emptyOracle x)).map O)
        (a := true)
      simpa [List.length_map] using hc
    have h2 := hlen x
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    omega
  have hhist : ∀ j ≤ k,
      (AdaptiveQueryMachine.mk qProg outProg).runHist (censusLang Q O) x j =
        msbSearchHist k (fun t => decide (t ≤ r)) j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hprev := ih (Nat.le_of_succ_le ht)
      simp only [AdaptiveQueryMachine.runHist, msbSearchHist, hprev]
      congr 1
      have hlen_t : (msbSearchHist k (fun t => decide (t ≤ r)) t).length = t :=
        msbSearchHist_length k _ t
      have hmin : min (k - 1 - t) k = k - 1 - t := Nat.min_eq_left (by omega)
      simp only [qProg, candWord, remP, xP, hP, progConstNat, OracleProg.eval, UnaryOp.eval,
        BinaryOp.eval, fstWord_pairWord, sndWord_pairWord, hlen_t, natOfBits_natToBits,
        PolyBound.eval_ofConst, hmin, censusLang]
      rfl
  simp only [AdaptiveQueryMachine.eval, hhist k (le_refl k), outProg, xP, hP,
    OracleProg.evalBool, OracleProg.eval, UnaryOp.eval, BinaryOp.eval,
    fstWord_pairWord, sndWord_pairWord, msbSearch_recovers_exact k r hr_lt]
  exact hL x

end PNP.Beigel91
