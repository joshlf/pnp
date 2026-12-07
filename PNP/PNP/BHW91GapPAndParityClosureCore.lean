/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Concrete Clocked `P`, `NP`, `PP`, and `GapP`, Zero-Free Normalization, and Product Closure

This module establishes the concrete clocked polynomial-time foundation, probabilistic counting
classes (`PP` and `GapP`), zero-free gap normalization, and polynomial-length product closure for
the formalization of Richard Beigel, Lane A. Hemachandra, and Gerd Wechsung, *"Probabilistic
polynomial time is closed under parity reductions"*, *Information Processing Letters*
**37**(2):91–94 (1991), `doi:10.1016/0020-0190(91)90140-d`.

## Main Components

1. **Structured Bit-Tree Values (`Val`) and Concrete Clocked Transducers (`ClockedProg`):**
   - `Val` represents finite binary-tree values (`nil`, `bit b`, `pair a b`) with structural size
     `Val.size`, linear embeddings for binary words (`Word := List Bool`), unary natural numbers,
     lists, and a prefix-free binary codec (`encodeVal` / `decodeVal`).
   - `ClockedProg` provides a concrete 12-constructor step-counted deterministic transducer syntax
     together with a syntactic purity predicate `ClockedProg.isPure` (`true` iff no `oracleQuery`
     occurs anywhere in the AST). Every constructor charges explicit operational fuel in
     `execFuel`, yielding fuel monotonicity, determinism, step-budget soundness, oracle
     independence on pure programs, the automatic linear output-size bound `y.size ≤ x.size + s`,
     and a direct non-vacuity separation (`no_clockedProg_exp_output`).
   - `PolyClocked pureOnly O` packages a `ClockedProg` with explicit polynomial bounds `(c, d)` and
     a compositional combinator library covering Booleans, bounded-accumulator folds, unary
     arithmetic, polynomial evaluation, ceiling base-2 logarithms, and bit-word slicing.
2. **Concrete Base Classes (`InP`, `InNP`, `InCoNP`, `PolyReduces`):**
   - Defined uniformly for both pure (`pureOnly = true`) and relativized (`pureOnly = false`)
     machines over fixed-length witness bitstrings `allWords (r(x))`.
3. **Probabilistic Polynomial Time (`InPP`) and `GapP` (`InGapP`):**
   - `InPP` uses the standard fair-coin strict-majority threshold `2 * #acc > 2 ^ r(x)` over all
     `2 ^ r(x)` witness strings.
   - `InGapP` uses concrete 3-outcome (`accept` / `reject` / `inactive`) `PolyClocked` verifiers
     with exact integer gap `gap(G, x) = #acc(G, x) - #rej(G, x)`.
4. **Zero-Free Gap Normalization (`inPP_iff_nonzero_gapP`):**
   - Proves `InPP A ↔ ∃ g, InGapP g ∧ ∀ x, g x ≠ 0 ∧ (A x = true ↔ 0 < g x)` via the exact
     always-odd gap `4 * #acc(M, x) - 2 ^ (r(x) + 1) - 1` (forward) and a 1-bit 50/50 split of
     inactive paths (converse).
5. **Exact Polynomial-Length Product Closure of `GapP` (`gapP_poly_prod_closure`):**
   - Given `h ∈ InGapP` and a `PolyClocked` query-list generator `Q(x) = [q₁, ..., qₘ]`, builds a
     single concrete `GapMachine` running `m` sequential witness blocks and combining signs via
     parity/multiplication, proving `gap_N(x) = ∏_{i=1}^m h(q_i)` and its negated counterpart
     `gap_N'(x) = -∏_{i=1}^m h(q_i)`.
6. **Basic `PP` Closures:**
   - Proves `InP ⊆ InNP ⊆ InPP`, `InCoNP ⊆ InPP`, `InPP` closure under complement (`inPP_compl`),
     closure under `≤_m^p` (`inPP_of_polyReduces`), and tagged disjoint union (`inPP_taggedUnion`),
     both unrelativized and relativized to any oracle `O`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BHW91GapPAndParityClosureCore

/-! ## Section 1: Polynomial Arithmetic Helpers -/

/-- Monotonicity of `N ^ d` in the exponent when `1 ≤ N`. -/
theorem pow_le_pow_of_le {N d₁ d₂ : ℕ} (hN : 1 ≤ N) (hd : d₁ ≤ d₂) :
    N ^ d₁ ≤ N ^ d₂ :=
  Nat.pow_le_pow_right hN hd

/-- Sum of two monomials in `N ≥ 1` is bounded by a single monomial. -/
theorem poly_add_le {N c₁ d₁ c₂ d₂ : ℕ} (hN : 1 ≤ N) :
    c₁ * N ^ d₁ + c₂ * N ^ d₂ ≤ (c₁ + c₂) * N ^ max d₁ d₂ := by
  have h1 : c₁ * N ^ d₁ ≤ c₁ * N ^ max d₁ d₂ :=
    Nat.mul_le_mul_left c₁ (pow_le_pow_of_le hN (le_max_left d₁ d₂))
  have h2 : c₂ * N ^ d₂ ≤ c₂ * N ^ max d₁ d₂ :=
    Nat.mul_le_mul_left c₂ (pow_le_pow_of_le hN (le_max_right d₁ d₂))
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

/-- Product of two monomials in `N`. -/
theorem poly_mul_eq (N c₁ d₁ c₂ d₂ : ℕ) :
    (c₁ * N ^ d₁) * (c₂ * N ^ d₂) = (c₁ * c₂) * N ^ (d₁ + d₂) := by
  rw [Nat.pow_add]
  ring

/-- Composition bound: `(c * N ^ d + k) ^ e ≤ (c + k) ^ e * N ^ (d * e)` for `1 ≤ N`. -/
theorem poly_comp_pow_le {N c d k e : ℕ} (hN : 1 ≤ N) :
    (c * N ^ d + k) ^ e ≤ (c + k) ^ e * N ^ (d * e) := by
  have hpow : 1 ≤ N ^ d := Nat.one_le_pow d N hN
  have hk : k ≤ k * N ^ d := Nat.le_mul_of_pos_right k (by omega)
  have hbase : c * N ^ d + k ≤ (c + k) * N ^ d := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left hk _
  calc
    (c * N ^ d + k) ^ e ≤ ((c + k) * N ^ d) ^ e := Nat.pow_le_pow_left hbase e
    _ = (c + k) ^ e * (N ^ d) ^ e := Nat.mul_pow (c + k) (N ^ d) e
    _ = (c + k) ^ e * N ^ (d * e) := by rw [← Nat.pow_mul]

/-- Linear bound inside a degree-1 monomial: `a * N + b ≤ (a + b) * N ^ 1` for `1 ≤ N`. -/
theorem linear_le_poly1 {N a b : ℕ} (hN : 1 ≤ N) :
    a * N + b ≤ (a + b) * N ^ 1 := by
  have hb : b ≤ b * N := Nat.le_mul_of_pos_right b (by omega)
  simp only [pow_one, Nat.add_mul]
  omega

/-- Upper bound `2 ^ Nat.clog 2 n ≤ 2 * n` for `1 ≤ n`. -/
theorem pow2_clog_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  by_cases h1 : n = 1
  · subst h1; decide
  · have hgt : 1 < n := by omega
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hgt
    have hprev : 2 ^ (Nat.clog 2 n - 1) < n :=
      Nat.pow_pred_clog_lt_self (b := 2) (by decide) hgt
    have heq : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
    rw [heq, Nat.pow_succ]
    omega

/-- Quadratic-vs-exponential separation: `(t + 2) ^ 2 < 2 ^ t` for all `t ≥ 7`. -/
theorem sq_add_two_lt_two_pow : ∀ t : ℕ, 7 ≤ t → (t + 2) ^ 2 < 2 ^ t := by
  intro t ht
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 7 := ⟨t - 7, by omega⟩
  induction k with
  | zero => decide
  | succ m ih =>
    have h1 : (m + 9) ^ 2 < 2 ^ (m + 7) := by
      simpa only [show m + 7 + 2 = m + 9 by omega] using ih (by omega)
    have h2 : 2 * (m + 9) + 1 < (m + 9) ^ 2 := by nlinarith
    have h3 : (m + 1 + 7 + 2) ^ 2 = (m + 9) ^ 2 + (2 * (m + 9) + 1) := by ring
    have h4 : 2 ^ (m + 1 + 7) = 2 * 2 ^ (m + 7) := by
      have : m + 1 + 7 = (m + 7) + 1 := by omega
      rw [this, Nat.pow_succ]; ring
    omega

/-- Exponential eventually dominates every polynomial: `∀ C d, ∃ n, C * (n + 1) ^ d < 2 ^ n`. -/
theorem exists_pow_lt_two_pow (C d : ℕ) : ∃ n : ℕ, C * (n + 1) ^ d < 2 ^ n := by
  let k := C + d + 7
  refine ⟨2 ^ k, ?_⟩
  have hC : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
  have hbase : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsucc : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
    omega
  have hpow : (2 ^ k + 1) ^ d ≤ 2 ^ ((k + 1) * d) := by
    calc (2 ^ k + 1) ^ d
        ≤ (2 ^ (k + 1)) ^ d := Nat.pow_le_pow_left hbase d
      _ = 2 ^ ((k + 1) * d) := by rw [← Nat.pow_mul]
  have hprod : C * (2 ^ k + 1) ^ d ≤ 2 ^ (C + (k + 1) * d) := by
    calc C * (2 ^ k + 1) ^ d
        ≤ 2 ^ C * 2 ^ ((k + 1) * d) := Nat.mul_le_mul hC hpow
      _ = 2 ^ (C + (k + 1) * d) := (Nat.pow_add 2 C ((k + 1) * d)).symm
  have hexp : C + (k + 1) * d < 2 ^ k := by
    have hsq : (k + 2) ^ 2 < 2 ^ k := sq_add_two_lt_two_pow k (by omega)
    have hle : C + (k + 1) * d ≤ (k + 2) ^ 2 := by
      have hk1 : C ≤ k := by omega
      have hk2 : d ≤ k := by omega
      nlinarith
    omega
  have hstrict : 2 ^ (C + (k + 1) * d) < 2 ^ (2 ^ k) :=
    Nat.pow_lt_pow_right (by decide) hexp
  exact lt_of_le_of_lt hprod hstrict

/-! ## Section 2: Structured Bit-Tree Values (`Val`), Canonical Encodings, and Bit Codec -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Concrete finite binary-tree value manipulated by `ClockedProg` machines. Binary words, unary
natural numbers, lists, and pairs all embed into `Val` with linear structural size. -/
inductive Val : Type
  -- Empty atom / list terminator / unary zero.
  | nil : Val
  -- Single Boolean bit atom.
  | bit : Bool → Val
  -- Ordered pair / list cons cell.
  | pair : Val → Val → Val
  deriving DecidableEq, Repr

namespace Val

/-- Structural size (number of tree nodes) of a `Val`. Always `≥ 1`. -/
def size : Val → ℕ
  | .nil => 1
  | .bit _ => 1
  | .pair a b => a.size + b.size + 1

/-- Every `Val` has positive structural size. -/
theorem size_pos (v : Val) : 1 ≤ v.size := by
  cases v <;> simp [size]

/-- First projection of a `Val` (`nil` on non-pairs). -/
def fst : Val → Val
  | .pair a _ => a
  | _ => .nil

/-- Second projection of a `Val` (`nil` on non-pairs). -/
def snd : Val → Val
  | .pair _ b => b
  | _ => .nil

/-- Boolean interpretation of a `Val`: `.bit true` is `true`, and all other values are `false`. -/
def toBool : Val → Bool
  | .bit true => true
  | _ => false

/-- Pair discriminator on `Val`. -/
def isPair : Val → Bool
  | .pair _ _ => true
  | _ => false

/-- Size of `v.fst` is at most `v.size`. -/
theorem fst_size_le (v : Val) : v.fst.size ≤ v.size := by
  cases v with
  | nil => simp [fst, size]
  | bit _ => simp [fst, size]
  | pair a b => simp [fst, size]; omega

/-- Size of `v.snd` is at most `v.size`. -/
theorem snd_size_le (v : Val) : v.snd.size ≤ v.size := by
  cases v with
  | nil => simp [snd, size]
  | bit _ => simp [snd, size]
  | pair a b => simp [snd, size]; omega

/-- Projection law for `fst` on pairs. -/
@[simp] theorem fst_pair (a b : Val) : (Val.pair a b).fst = a := rfl

/-- Projection law for `snd` on pairs. -/
@[simp] theorem snd_pair (a b : Val) : (Val.pair a b).snd = b := rfl

/-- Boolean round-trip for `.bit b`. -/
@[simp] theorem toBool_bit (b : Bool) : (Val.bit b).toBool = b := by
  cases b <;> rfl

/-- `Val.nil` evaluates to `false`. -/
@[simp] theorem toBool_nil : Val.nil.toBool = false := rfl

end Val

/-- Encode a natural number in unary as a right-nested `Val` list of `nil`s. -/
def natToVal : ℕ → Val
  | 0 => .nil
  | n + 1 => .pair .nil (natToVal n)

/-- Decode a unary `Val` back to `ℕ` by counting right-nested pairs. -/
def valToNat : Val → ℕ
  | .pair _ t => valToNat t + 1
  | _ => 0

/-- Round-trip law: `valToNat (natToVal n) = n`. -/
@[simp] theorem valToNat_natToVal (n : ℕ) : valToNat (natToVal n) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [natToVal, valToNat, ih]

/-- Exact structural size of `natToVal n`: `2 * n + 1`. -/
@[simp] theorem natToVal_size (n : ℕ) : (natToVal n).size = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [natToVal, Val.size, ih]; omega

/-- `valToNat v` is strictly less than `v.size`. -/
theorem valToNat_lt_size : ∀ v : Val, valToNat v < v.size
  | .nil => by simp [valToNat, Val.size]
  | .bit _ => by simp [valToNat, Val.size]
  | .pair a b => by
    have ha := a.size_pos
    have hb := valToNat_lt_size b
    simp [valToNat, Val.size]
    omega

/-- Encode a `List Val` as a right-nested `Val` pair chain terminated by `nil`. -/
def listToVal : List Val → Val
  | [] => .nil
  | h :: t => .pair h (listToVal t)

/-- Decode a right-nested `Val` pair chain back to `List Val`. -/
def valToList : Val → List Val
  | .pair h t => h :: valToList t
  | _ => []

/-- Round-trip law: `valToList (listToVal xs) = xs`. -/
@[simp] theorem valToList_listToVal (xs : List Val) : valToList (listToVal xs) = xs := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp [listToVal, valToList, ih]

/-- `valToList` length matches `valToNat`. -/
theorem valToList_length (v : Val) : (valToList v).length = valToNat v := by
  induction v with
  | nil => rfl
  | bit _ => rfl
  | pair a b _ ihb => simp [valToList, valToNat, ihb]

/-- Every element in `valToList v` has size strictly less than `v.size`. -/
theorem mem_valToList_size_lt {v elem : Val} (h : elem ∈ valToList v) : elem.size < v.size := by
  induction v with
  | nil => simp [valToList] at h
  | bit _ => simp [valToList] at h
  | pair a b _ ihb =>
    simp only [valToList, List.mem_cons] at h
    rcases h with rfl | ht
    · have hb := b.size_pos; simp [Val.size]; omega
    · have ha := a.size_pos; have hlt := ihb ht; simp [Val.size]; omega

/-- Structural size bound for `listToVal xs` when all elements have size `≤ B`. -/
theorem listToVal_size_le_of_all {xs : List Val} {B : ℕ} (hB : ∀ v ∈ xs, v.size ≤ B) :
    (listToVal xs).size ≤ xs.length * (B + 1) + 1 := by
  induction xs with
  | nil => simp [listToVal, Val.size]
  | cons h t ih =>
    have hh : h.size ≤ B := hB h (List.mem_cons_self ..)
    have ht : (listToVal t).size ≤ t.length * (B + 1) + 1 :=
      ih (fun v hv => hB v (List.mem_cons_of_mem h hv))
    simp only [listToVal, Val.size, List.length_cons, Nat.succ_mul]
    omega

/-- Length of `valToList v` is strictly less than `v.size`. -/
theorem valToList_length_lt_size (v : Val) : (valToList v).length < v.size := by
  rw [valToList_length]
  exact valToNat_lt_size v

/-- Encode a binary word `Word` as a `Val` list of `Val.bit` atoms. -/
def wordToVal (w : Word) : Val :=
  listToVal (w.map Val.bit)

/-- Decode a `Val` list of bits back to a `Word`. -/
def valToWord (v : Val) : Word :=
  (valToList v).map Val.toBool

/-- Round-trip law: `valToWord (wordToVal w) = w`. -/
@[simp] theorem valToWord_wordToVal (w : Word) : valToWord (wordToVal w) = w := by
  unfold valToWord wordToVal
  rw [valToList_listToVal, List.map_map]
  have h : (Val.toBool ∘ Val.bit) = id := by
    funext b; cases b <;> rfl
  simp [h]

/-- Exact structural size of `wordToVal w`: `2 * w.length + 1`. -/
@[simp] theorem wordToVal_size (w : Word) : (wordToVal w).size = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp only [wordToVal, List.map_cons, listToVal, Val.size, List.length_cons] at ih ⊢
    omega

/-- Prefix-free binary encoding of an arbitrary `Val` into `Word`. -/
def encodeVal : Val → Word
  | .nil => [false, false]
  | .bit false => [false, true, false]
  | .bit true => [false, true, true]
  | .pair a b => true :: (encodeVal a ++ encodeVal b)

/-- Fuel-bounded prefix-free decoder for `encodeVal`. -/
def decodeValAux : ℕ → Word → Option (Val × Word)
  | 0, _ => none
  | _ + 1, false :: false :: rest => some (.nil, rest)
  | _ + 1, false :: true :: b :: rest => some (.bit b, rest)
  | fuel + 1, true :: rest =>
    match decodeValAux fuel rest with
    | some (a, rest₁) =>
      match decodeValAux fuel rest₁ with
      | some (b, rest₂) => some (.pair a b, rest₂)
      | none => none
    | none => none
  | _ + 1, _ => none

/-- Linear upper bound on encoded bit length: `(encodeVal v).length ≤ 3 * v.size`. -/
theorem encodeVal_length_le : ∀ v : Val, (encodeVal v).length ≤ 3 * v.size
  | .nil => by decide
  | .bit false => by decide
  | .bit true => by decide
  | .pair a b => by
    have ha := encodeVal_length_le a
    have hb := encodeVal_length_le b
    simp [encodeVal, Val.size]
    omega

/-- Lower bound on encoded bit length: `v.size ≤ (encodeVal v).length`. -/
theorem size_le_encodeVal_length : ∀ v : Val, v.size ≤ (encodeVal v).length
  | .nil => by decide
  | .bit false => by decide
  | .bit true => by decide
  | .pair a b => by
    have ha := size_le_encodeVal_length a
    have hb := size_le_encodeVal_length b
    simp [encodeVal, Val.size]
    omega

/-- Prefix-free decoding inverts `encodeVal` whenever `fuel ≥ v.size`. -/
theorem decodeValAux_encodeVal (v : Val) :
    ∀ (rest : Word) (fuel : ℕ), v.size ≤ fuel →
      decodeValAux fuel (encodeVal v ++ rest) = some (v, rest) := by
  induction v with
  | nil =>
    intro rest fuel hf
    cases fuel with
    | zero => simp [Val.size] at hf
    | succ _ => rfl
  | bit b =>
    intro rest fuel hf
    cases fuel with
    | zero => simp [Val.size] at hf
    | succ _ => cases b <;> rfl
  | pair a b iha ihb =>
    intro rest fuel hf
    cases fuel with
    | zero => simp [Val.size] at hf
    | succ f =>
      simp only [Val.size] at hf
      have ha : a.size ≤ f := by have := b.size_pos; omega
      have hb : b.size ≤ f := by have := a.size_pos; omega
      simp only [encodeVal, List.cons_append, List.append_assoc, decodeValAux]
      rw [iha (encodeVal b ++ rest) f ha]
      dsimp only
      rw [ihb rest f hb]

/-- Top-level total decoder for `encodeVal`. -/
def decodeVal (w : Word) : Option Val :=
  match decodeValAux w.length w with
  | some (v, []) => some v
  | _ => none

/-- Round-trip law: `decodeVal (encodeVal v) = some v`. -/
theorem decodeVal_encodeVal (v : Val) : decodeVal (encodeVal v) = some v := by
  unfold decodeVal
  have h := decodeValAux_encodeVal v [] (encodeVal v).length (size_le_encodeVal_length v)
  rw [List.append_nil] at h
  rw [h]

/-! ## Section 3: Concrete Clocked Polynomial-Time Transducers (`ClockedProg`) -/

/-- Concrete deterministic clocked transducer syntax over `Val`. Pure programs satisfy
`ClockedProg.isPure = true` (zero `oracleQuery` nodes); relativized programs may invoke
`oracleQuery` to query an oracle predicate `O : Val → Bool` in one step. -/
inductive ClockedProg : Type
  -- Identity: returns input `x` (cost `1`).
  | id : ClockedProg
  -- Constant value `v` (cost `v.size`).
  | const : Val → ClockedProg
  -- First projection `x.fst` (cost `1`).
  | fst : ClockedProg
  -- Second projection `x.snd` (cost `1`).
  | snd : ClockedProg
  -- Pair construction `Val.pair (p x) (q x)` (charges both subcalls plus `x.size + 1`).
  | mkPair : ClockedProg → ClockedProg → ClockedProg
  -- Sequential composition `p (q x)`.
  | comp : ClockedProg → ClockedProg → ClockedProg
  -- Conditional branch: `if (c x).toBool then t x else e x`.
  | cond : ClockedProg → ClockedProg → ClockedProg → ClockedProg
  -- Structural equality test `Val.bit (p x == q x)`.
  | eqVal : ClockedProg → ClockedProg → ClockedProg
  -- Pair discriminator `Val.bit x.isPair` (cost `1`).
  | isPair : ClockedProg
  -- Input structural size scanner `natToVal x.size` (cost `2 * x.size + 1`).
  | sizeUnary : ClockedProg
  -- Left-to-right list fold over `x.fst` with read-only environment `x.snd`:
  -- initializes `acc ← init x.snd`, then for each list element `h` updates
  -- `acc ← step (Val.pair h (Val.pair acc x.snd))`.
  | foldList : ClockedProg → ClockedProg → ClockedProg
  -- Single-step oracle query `Val.bit (O x)`.
  | oracleQuery : ClockedProg

/-- Syntactic purity check: `true` iff no `oracleQuery` instruction appears in the AST. -/
def ClockedProg.isPure : ClockedProg → Bool
  | .id => true
  | .const _ => true
  | .fst => true
  | .snd => true
  | .mkPair p q => p.isPure && q.isPure
  | .comp p q => p.isPure && q.isPure
  | .cond c t e => c.isPure && t.isPure && e.isPure
  | .eqVal p q => p.isPure && q.isPure
  | .isPair => true
  | .sizeUnary => true
  | .foldList init step => init.isPure && step.isPure
  | .oracleQuery => false

/-- Helper loop executing `foldList` over a `Val` list `xs` with environment `env` and accumulator
`acc`, charging `step` plus `env.size + 2` per element. -/
def execFoldList (evalStep : Val → ℕ → Option (Val × ℕ)) (env : Val) :
    Val → Val → ℕ → Option (Val × ℕ)
  | .pair h t, acc, fuel =>
    match evalStep (.pair h (.pair acc env)) fuel with
    | none => none
    | some (acc', s₁) =>
      let overhead := env.size + 2
      if s₁ + overhead ≤ fuel then
        match execFoldList evalStep env t acc' (fuel - (s₁ + overhead)) with
        | none => none
        | some (y, s₂) => some (y, s₁ + overhead + s₂)
      else
        none
  | _, acc, fuel =>
    if 1 ≤ fuel then some (acc, 1) else none

/-- Concrete step-counted operational semantics for `ClockedProg` with oracle `O`. Returns
`some (output, stepsUsed)` iff execution finishes within `fuel` steps. -/
def execFuel (O : Val → Bool) : ClockedProg → Val → ℕ → Option (Val × ℕ)
  | .id, x, fuel =>
    if 1 ≤ fuel then some (x, 1) else none
  | .const v, _, fuel =>
    if v.size ≤ fuel then some (v, v.size) else none
  | .fst, x, fuel =>
    if 1 ≤ fuel then some (x.fst, 1) else none
  | .snd, x, fuel =>
    if 1 ≤ fuel then some (x.snd, 1) else none
  | .mkPair p q, x, fuel =>
    match execFuel O p x fuel with
    | none => none
    | some (y₁, s₁) =>
      match execFuel O q x (fuel - s₁) with
      | none => none
      | some (y₂, s₂) =>
        let cost := s₁ + s₂ + x.size + 1
        if cost ≤ fuel then some (.pair y₁ y₂, cost) else none
  | .comp p q, x, fuel =>
    match execFuel O q x fuel with
    | none => none
    | some (y₁, s₁) =>
      if s₁ + 1 ≤ fuel then
        match execFuel O p y₁ (fuel - (s₁ + 1)) with
        | none => none
        | some (y₂, s₂) => some (y₂, s₁ + 1 + s₂)
      else
        none
  | .cond c t e, x, fuel =>
    match execFuel O c x fuel with
    | none => none
    | some (yc, sc) =>
      if sc + 1 ≤ fuel then
        if yc.toBool then
          match execFuel O t x (fuel - (sc + 1)) with
          | none => none
          | some (yb, sb) => some (yb, sc + 1 + sb)
        else
          match execFuel O e x (fuel - (sc + 1)) with
          | none => none
          | some (yb, sb) => some (yb, sc + 1 + sb)
      else
        none
  | .eqVal p q, x, fuel =>
    match execFuel O p x fuel with
    | none => none
    | some (y₁, s₁) =>
      match execFuel O q x (fuel - s₁) with
      | none => none
      | some (y₂, s₂) =>
        let cost := s₁ + s₂ + 1
        if cost ≤ fuel then some (.bit (decide (y₁ = y₂)), cost) else none
  | .isPair, x, fuel =>
    if 1 ≤ fuel then some (.bit x.isPair, 1) else none
  | .sizeUnary, x, fuel =>
    let cost := 2 * x.size + 1
    if cost ≤ fuel then some (natToVal x.size, cost) else none
  | .foldList init step, x, fuel =>
    match execFuel O init x.snd fuel with
    | none => none
    | some (acc₀, s₀) =>
      let initOverhead := x.snd.size + 1
      if s₀ + initOverhead ≤ fuel then
        match execFoldList (execFuel O step) x.snd x.fst acc₀ (fuel - (s₀ + initOverhead)) with
        | none => none
        | some (y, s₁) => some (y, s₀ + initOverhead + s₁)
      else
        none
  | .oracleQuery, x, fuel =>
    if 1 ≤ fuel then some (.bit (O x), 1) else none

/-- Congruence for `execFoldList` when step evaluators agree. -/
theorem execFoldList_congr {f₁ f₂ : Val → ℕ → Option (Val × ℕ)} (hf : ∀ v k, f₁ v k = f₂ v k)
    (env xs acc : Val) (fuel : ℕ) :
    execFoldList f₁ env xs acc fuel = execFoldList f₂ env xs acc fuel := by
  induction xs generalizing acc fuel with
  | nil => rfl
  | bit _ => rfl
  | pair h t _ iht =>
    simp only [execFoldList, hf]
    cases f₂ (.pair h (.pair acc env)) fuel with
    | none => rfl
    | some r =>
      rcases r with ⟨acc', s₁⟩
      dsimp only
      split_ifs
      · rw [iht]
      · rfl

/-- Pure (`p.isPure = true`) execution is completely independent of the oracle parameter `O`. -/
theorem execFuel_pure_indep {p : ClockedProg} (hp : p.isPure = true)
    (O₁ O₂ : Val → Bool) (x : Val) (fuel : ℕ) :
    execFuel O₁ p x fuel = execFuel O₂ p x fuel := by
  induction p generalizing x fuel with
  | id => rfl
  | const _ => rfl
  | fst => rfl
  | snd => rfl
  | mkPair p q ihp ihq =>
    simp only [ClockedProg.isPure, Bool.and_eq_true] at hp
    simp only [execFuel, ihp hp.1, ihq hp.2]
  | comp p q ihp ihq =>
    simp only [ClockedProg.isPure, Bool.and_eq_true] at hp
    simp only [execFuel, ihq hp.2]
    cases execFuel O₂ q x fuel with
    | none => rfl
    | some r =>
      rcases r with ⟨y₁, s₁⟩
      dsimp only
      split_ifs
      · rw [ihp hp.1]
      · rfl
  | cond c t e ihc iht ihe =>
    simp only [ClockedProg.isPure, Bool.and_eq_true] at hp
    simp only [execFuel, ihc hp.1.1]
    cases execFuel O₂ c x fuel with
    | none => rfl
    | some r =>
      rcases r with ⟨yc, sc⟩
      dsimp only
      split_ifs
      · rw [iht hp.1.2]
      · rw [ihe hp.2]
      · rfl
  | eqVal p q ihp ihq =>
    simp only [ClockedProg.isPure, Bool.and_eq_true] at hp
    simp only [execFuel, ihp hp.1, ihq hp.2]
  | isPair => rfl
  | sizeUnary => rfl
  | foldList init step ihinit ihstep =>
    simp only [ClockedProg.isPure, Bool.and_eq_true] at hp
    simp only [execFuel, ihinit hp.1]
    cases execFuel O₂ init x.snd fuel with
    | none => rfl
    | some r =>
      rcases r with ⟨acc₀, s₀⟩
      dsimp only
      split_ifs
      · rw [execFoldList_congr (fun v k => ihstep hp.2 v k)]
      · rfl
  | oracleQuery => simp [ClockedProg.isPure] at hp

/-- Step-budget soundness for `execFoldList`. -/
theorem execFoldList_steps_le {f : Val → ℕ → Option (Val × ℕ)}
    (env xs acc : Val) (fuel : ℕ) {y : Val} {s : ℕ}
    (h : execFoldList f env xs acc fuel = some (y, s)) : s ≤ fuel := by
  induction xs generalizing acc fuel y s with
  | nil =>
    simp only [execFoldList] at h
    split_ifs at h with h1
    cases h; exact h1
  | bit _ =>
    simp only [execFoldList] at h
    split_ifs at h with h1
    cases h; exact h1
  | pair hd tl _ iht =>
    simp only [execFoldList] at h
    cases hf : f (.pair hd (.pair acc env)) fuel with
    | none => simp [hf] at h
    | some r =>
      rcases r with ⟨acc', s₁⟩
      simp only [hf] at h
      split_ifs at h with hle
      cases hrec : execFoldList f env tl acc' (fuel - (s₁ + (env.size + 2))) with
      | none => simp [hrec] at h
      | some r₂ =>
        rcases r₂ with ⟨y₂, s₂⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have hs₂ := iht acc' (fuel - (s₁ + (env.size + 2))) hrec
        omega

/-- Step-budget soundness: reported step count never exceeds supplied fuel. -/
theorem execFuel_steps_le {O : Val → Bool} {p : ClockedProg}
    {x y : Val} {fuel s : ℕ} (h : execFuel O p x fuel = some (y, s)) : s ≤ fuel := by
  induction p generalizing x y fuel s with
  | id | const _ | fst | snd | isPair | sizeUnary | oracleQuery =>
    simp only [execFuel] at h; split_ifs at h with h1; cases h; exact h1
  | mkPair p q _ _ =>
    simp only [execFuel] at h
    cases hp : execFuel O p x fuel with
    | none => simp [hp] at h
    | some r₁ =>
      rcases r₁ with ⟨y₁, s₁⟩; simp only [hp] at h
      cases hq : execFuel O q x (fuel - s₁) with
      | none => simp [hq] at h
      | some r₂ => rcases r₂ with ⟨y₂, s₂⟩; simp only [hq] at h; split_ifs at h with hle; cases h; exact hle
  | comp p q ihp _ =>
    simp only [execFuel] at h
    cases hq : execFuel O q x fuel with
    | none => simp [hq] at h
    | some r₁ =>
      rcases r₁ with ⟨y₁, s₁⟩; simp only [hq] at h; split_ifs at h with hle
      cases hp : execFuel O p y₁ (fuel - (s₁ + 1)) with
      | none => simp [hp] at h
      | some r₂ =>
        rcases r₂ with ⟨y₂, s₂⟩; simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; have := ihp hp; omega
  | cond c t e _ iht ihe =>
    simp only [execFuel] at h
    cases hc : execFuel O c x fuel with
    | none => simp [hc] at h
    | some rc =>
      rcases rc with ⟨yc, sc⟩; simp only [hc] at h; split_ifs at h with hle hyc
      · cases ht : execFuel O t x (fuel - (sc + 1)) with
        | none => simp [ht] at h
        | some rt =>
          rcases rt with ⟨yt, st⟩; simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; have := iht ht; omega
      · cases he : execFuel O e x (fuel - (sc + 1)) with
        | none => simp [he] at h
        | some re =>
          rcases re with ⟨ye, se⟩; simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩; have := ihe he; omega
  | eqVal p q _ _ =>
    simp only [execFuel] at h
    cases hp : execFuel O p x fuel with
    | none => simp [hp] at h
    | some r₁ =>
      rcases r₁ with ⟨y₁, s₁⟩; simp only [hp] at h
      cases hq : execFuel O q x (fuel - s₁) with
      | none => simp [hq] at h
      | some r₂ => rcases r₂ with ⟨y₂, s₂⟩; simp only [hq] at h; split_ifs at h with hle; cases h; exact hle
  | foldList init step _ _ =>
    simp only [execFuel] at h
    cases hi : execFuel O init x.snd fuel with
    | none => simp [hi] at h
    | some r₀ =>
      rcases r₀ with ⟨acc₀, s₀⟩; simp only [hi] at h; split_ifs at h with hle
      cases hfl : execFoldList (execFuel O step) x.snd x.fst acc₀
          (fuel - (s₀ + (x.snd.size + 1))) with
      | none => simp [hfl] at h
      | some r₁ =>
        rcases r₁ with ⟨y₁, s₁⟩; simp only [hfl, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩; have := execFoldList_steps_le x.snd x.fst acc₀ _ hfl; omega

/-- Fuel monotonicity for `execFoldList`. -/
theorem execFoldList_mono {f : Val → ℕ → Option (Val × ℕ)}
    (hf : ∀ v f₁ f₂ r, f₁ ≤ f₂ → f v f₁ = some r → f v f₂ = some r)
    (env xs acc : Val) {f₁ f₂ : ℕ} {r : Val × ℕ}
    (hle : f₁ ≤ f₂) (h : execFoldList f env xs acc f₁ = some r) :
    execFoldList f env xs acc f₂ = some r := by
  induction xs generalizing acc f₁ f₂ r with
  | nil =>
    simp only [execFoldList] at h ⊢
    split_ifs at h with h1
    have h2 : 1 ≤ f₂ := by omega
    simpa [h2] using h
  | bit _ =>
    simp only [execFoldList] at h ⊢
    split_ifs at h with h1
    have h2 : 1 ≤ f₂ := by omega
    simpa [h2] using h
  | pair hd tl _ iht =>
    simp only [execFoldList] at h ⊢
    cases hs : f (.pair hd (.pair acc env)) f₁ with
    | none => simp [hs] at h
    | some r₁ =>
      rcases r₁ with ⟨acc', s₁⟩
      rw [hf _ f₁ f₂ _ hle hs]
      simp only [hs] at h
      split_ifs at h with hcut
      have hcut₂ : s₁ + (env.size + 2) ≤ f₂ := by omega
      simp only [hcut₂, ↓reduceIte]
      cases hrec : execFoldList f env tl acc' (f₁ - (s₁ + (env.size + 2))) with
      | none => simp [hrec] at h
      | some r₂ =>
        have hrec₂ := iht acc'
          (by omega : f₁ - (s₁ + (env.size + 2)) ≤ f₂ - (s₁ + (env.size + 2))) hrec
        rw [hrec₂]
        simpa [hrec] using h

/-- Fuel monotonicity: increasing fuel preserves both output value and step count. -/
theorem execFuel_mono {O : Val → Bool} {p : ClockedProg}
    {x : Val} {f₁ f₂ : ℕ} {r : Val × ℕ}
    (hle : f₁ ≤ f₂) (h : execFuel O p x f₁ = some r) :
    execFuel O p x f₂ = some r := by
  induction p generalizing x f₁ f₂ r with
  | id | fst | snd | isPair | oracleQuery =>
    simp only [execFuel] at h ⊢; split_ifs at h with h1; simpa [show 1 ≤ f₂ by omega] using h
  | const v =>
    simp only [execFuel] at h ⊢; split_ifs at h with h1; simpa [show v.size ≤ f₂ by omega] using h
  | sizeUnary =>
    simp only [execFuel] at h ⊢
    split_ifs at h with h1; simpa [show 2 * x.size + 1 ≤ f₂ by omega] using h
  | mkPair p q ihp ihq =>
    simp only [execFuel] at h ⊢
    cases hp : execFuel O p x f₁ with
    | none => simp [hp] at h
    | some r₁ =>
      rcases r₁ with ⟨y₁, s₁⟩; rw [ihp hle hp]; dsimp only; simp only [hp] at h
      cases hq : execFuel O q x (f₁ - s₁) with
      | none => simp [hq] at h
      | some r₂ =>
        rcases r₂ with ⟨y₂, s₂⟩; rw [ihq (by omega) hq]; dsimp only; simp only [hq] at h
        split_ifs at h with hcost; simpa [show s₁ + s₂ + x.size + 1 ≤ f₂ by omega] using h
  | comp p q ihp ihq =>
    simp only [execFuel] at h ⊢
    cases hq : execFuel O q x f₁ with
    | none => simp [hq] at h
    | some r₁ =>
      rcases r₁ with ⟨y₁, s₁⟩; rw [ihq hle hq]; simp only [hq] at h; split_ifs at h with hcut
      have hcut₂ : s₁ + 1 ≤ f₂ := by omega
      simp only [hcut₂, ↓reduceIte]
      cases hp : execFuel O p y₁ (f₁ - (s₁ + 1)) with
      | none => simp [hp] at h
      | some r₂ => rw [ihp (by omega) hp]; simpa [hp] using h
  | cond c t e ihc iht ihe =>
    simp only [execFuel] at h ⊢
    cases hc : execFuel O c x f₁ with
    | none => simp [hc] at h
    | some rc =>
      rcases rc with ⟨yc, sc⟩; rw [ihc hle hc]; simp only [hc] at h; split_ifs at h with hcut hyc
      · have hcut₂ : sc + 1 ≤ f₂ := by omega
        simp only [hcut₂, hyc, ↓reduceIte]
        cases ht : execFuel O t x (f₁ - (sc + 1)) with
        | none => simp [ht] at h
        | some rt => rw [iht (by omega) ht]; simpa [ht] using h
      · have hcut₂ : sc + 1 ≤ f₂ := by omega
        simp only [hcut₂, hyc, ↓reduceIte]
        cases he : execFuel O e x (f₁ - (sc + 1)) with
        | none => simp [he] at h
        | some re => rw [ihe (by omega) he]; simpa [he] using h
  | eqVal p q ihp ihq =>
    simp only [execFuel] at h ⊢
    cases hp : execFuel O p x f₁ with
    | none => simp [hp] at h
    | some r₁ =>
      rcases r₁ with ⟨y₁, s₁⟩; rw [ihp hle hp]; dsimp only; simp only [hp] at h
      cases hq : execFuel O q x (f₁ - s₁) with
      | none => simp [hq] at h
      | some r₂ =>
        rcases r₂ with ⟨y₂, s₂⟩; rw [ihq (by omega) hq]; dsimp only; simp only [hq] at h
        split_ifs at h with hcost; simpa [show s₁ + s₂ + 1 ≤ f₂ by omega] using h
  | foldList init step ihinit ihstep =>
    simp only [execFuel] at h ⊢
    cases hi : execFuel O init x.snd f₁ with
    | none => simp [hi] at h
    | some r₀ =>
      rcases r₀ with ⟨acc₀, s₀⟩; rw [ihinit hle hi]; simp only [hi] at h; split_ifs at h with hcut
      have hcut₂ : s₀ + (x.snd.size + 1) ≤ f₂ := by omega
      simp only [hcut₂, ↓reduceIte]
      cases hfl : execFoldList (execFuel O step) x.snd x.fst acc₀
          (f₁ - (s₀ + (x.snd.size + 1))) with
      | none => simp [hfl] at h
      | some r₁ =>
        have hfl₂ := execFoldList_mono (f := execFuel O step)
          (fun v a b r hab hr => ihstep hab hr) x.snd x.fst acc₀
          (show f₁ - (s₀ + (x.snd.size + 1)) ≤ f₂ - (s₀ + (x.snd.size + 1)) by omega) hfl
        rw [hfl₂]; simpa [hfl] using h

/-- Determinism of `execFuel`: any two halting fuel budgets produce the exact same `(y, s)`. -/
theorem execFuel_det {O : Val → Bool} {p : ClockedProg}
    {x : Val} {f₁ f₂ : ℕ} {r₁ r₂ : Val × ℕ}
    (h₁ : execFuel O p x f₁ = some r₁) (h₂ : execFuel O p x f₂ = some r₂) :
    r₁ = r₂ := by
  have hm₁ := execFuel_mono (le_max_left f₁ f₂) h₁
  have hm₂ := execFuel_mono (le_max_right f₁ f₂) h₂
  rw [hm₁] at hm₂
  exact Option.some.inj hm₂

/-- Automatic output-size bound for `execFoldList`. -/
theorem execFoldList_size_le {f : Val → ℕ → Option (Val × ℕ)}
    (hf : ∀ v fuel y s, f v fuel = some (y, s) → y.size ≤ v.size + s)
    (env xs acc : Val) (fuel : ℕ) {y : Val} {s : ℕ}
    (h : execFoldList f env xs acc fuel = some (y, s)) :
    y.size ≤ xs.size + acc.size + env.size + s := by
  induction xs generalizing acc fuel y s with
  | nil =>
    simp only [execFoldList] at h
    split_ifs at h with h1
    cases h; omega
  | bit _ =>
    simp only [execFoldList] at h
    split_ifs at h with h1
    cases h; omega
  | pair hd tl _ iht =>
    simp only [execFoldList] at h
    cases hs : f (.pair hd (.pair acc env)) fuel with
    | none => simp [hs] at h
    | some r₁ =>
      rcases r₁ with ⟨acc', s₁⟩
      simp only [hs] at h
      split_ifs at h with hle
      cases hrec : execFoldList f env tl acc' (fuel - (s₁ + (env.size + 2))) with
      | none => simp [hrec] at h
      | some r₂ =>
        rcases r₂ with ⟨y₂, s₂⟩
        simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hstep := hf _ _ _ _ hs
        have htail := iht acc' _ hrec
        simp only [Val.size] at hstep ⊢
        omega

/-- Automatic output-size bound: output structural size never exceeds `x.size + steps`. -/
theorem execFuel_size_le {O : Val → Bool} {p : ClockedProg}
    {x y : Val} {fuel s : ℕ} (h : execFuel O p x fuel = some (y, s)) :
    y.size ≤ x.size + s := by
  induction p generalizing x y fuel s with
  | id | const _ => simp only [execFuel] at h; split_ifs at h; cases h; omega
  | fst => simp only [execFuel] at h; split_ifs at h; cases h; have := x.fst_size_le; omega
  | snd => simp only [execFuel] at h; split_ifs at h; cases h; have := x.snd_size_le; omega
  | isPair | oracleQuery => simp only [execFuel] at h; split_ifs at h; cases h; simp [Val.size]
  | sizeUnary => simp only [execFuel] at h; split_ifs at h; cases h; simp [natToVal_size]
  | mkPair p q ihp ihq =>
    simp only [execFuel] at h
    cases hp : execFuel O p x fuel with
    | none => simp [hp] at h
    | some r₁ =>
      rcases r₁ with ⟨y₁, s₁⟩; simp only [hp] at h
      cases hq : execFuel O q x (fuel - s₁) with
      | none => simp [hq] at h
      | some r₂ =>
        rcases r₂ with ⟨y₂, s₂⟩; simp only [hq] at h; split_ifs at h; cases h
        have := ihp hp; have := ihq hq; simp only [Val.size]; omega
  | comp p q ihp ihq =>
    simp only [execFuel] at h
    cases hq : execFuel O q x fuel with
    | none => simp [hq] at h
    | some r₁ =>
      rcases r₁ with ⟨y₁, s₁⟩; simp only [hq] at h; split_ifs at h
      cases hp : execFuel O p y₁ (fuel - (s₁ + 1)) with
      | none => simp [hp] at h
      | some r₂ =>
        rcases r₂ with ⟨y₂, s₂⟩; simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; have := ihq hq; have := ihp hp; omega
  | cond c t e _ iht ihe =>
    simp only [execFuel] at h
    cases hc : execFuel O c x fuel with
    | none => simp [hc] at h
    | some rc =>
      rcases rc with ⟨yc, sc⟩; simp only [hc] at h; split_ifs at h with hcut hyc
      · cases ht : execFuel O t x (fuel - (sc + 1)) with
        | none => simp [ht] at h
        | some rt =>
          rcases rt with ⟨yt, st⟩; simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; have := iht ht; omega
      · cases he : execFuel O e x (fuel - (sc + 1)) with
        | none => simp [he] at h
        | some re =>
          rcases re with ⟨ye, se⟩; simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; have := ihe he; omega
  | eqVal p q _ _ =>
    simp only [execFuel] at h
    cases hp : execFuel O p x fuel with
    | none => simp [hp] at h
    | some r₁ =>
      rcases r₁ with ⟨y₁, s₁⟩; simp only [hp] at h
      cases hq : execFuel O q x (fuel - s₁) with
      | none => simp [hq] at h
      | some r₂ =>
        rcases r₂ with ⟨y₂, s₂⟩; simp only [hq] at h; split_ifs at h; cases h; simp [Val.size]; omega
  | foldList init step ihinit ihstep =>
    simp only [execFuel] at h
    cases hi : execFuel O init x.snd fuel with
    | none => simp [hi] at h
    | some r₀ =>
      rcases r₀ with ⟨acc₀, s₀⟩; simp only [hi] at h; split_ifs at h
      cases hfl : execFoldList (execFuel O step) x.snd x.fst acc₀
          (fuel - (s₀ + (x.snd.size + 1))) with
      | none => simp [hfl] at h
      | some r₁ =>
        rcases r₁ with ⟨y₁, s₁⟩; simp only [hfl, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have h0 := ihinit hi
        have h1 := execFoldList_size_le (fun v fl y' s' hv => ihstep hv) x.snd x.fst acc₀ _ hfl
        cases x with
        | nil | bit _ | pair _ _ => simp [Val.fst, Val.snd, Val.size] at h0 h1 ⊢; omega

/-- Concrete polynomial-time clocked transducer over `Val`: bundles a syntactic `ClockedProg`
with a propositional polynomial runtime certificate `∃ c d, ∀ x, ...`. Storing `(c, d)` inside
`Prop` prevents exponential constant-expression blowup during deep combinator nesting while
preserving full operational step-counted soundness. -/
structure PolyClocked (pureOnly : Bool) (O : Val → Bool) where
  -- Underlying concrete transducer program.
  prog : ClockedProg
  -- Syntactic purity witness when `pureOnly = true`.
  pure_ok : pureOnly = true → prog.isPure = true
  -- Polynomial step-budget halting certificate.
  halts : ∃ c d : ℕ, ∀ x : Val, ∃ y s, execFuel O prog x (c * (x.size + 1) ^ d) = some (y, s)

/-- Unrelativized polynomial-time clocked transducer (`pureOnly = true`, zero oracle access). -/
abbrev PurePoly := PolyClocked true (fun _ => false)

namespace PolyClocked

/-- Pointwise halting extraction for a `PolyClocked` transducer. -/
theorem halts_each {po : Bool} {O : Val → Bool} (P : PolyClocked po O) (x : Val) :
    ∃ y f s, execFuel O P.prog x f = some (y, s) := by
  obtain ⟨c, d, h⟩ := P.halts
  obtain ⟨y, s, hy⟩ := h x
  exact ⟨y, c * (x.size + 1) ^ d, s, hy⟩

/-- Total semantic evaluation of a `PolyClocked` transducer. -/
noncomputable def eval {po : Bool} {O : Val → Bool} (P : PolyClocked po O) (x : Val) : Val :=
  Classical.choose (P.halts_each x)

/-- Boolean decision output of a `PolyClocked` transducer. -/
noncomputable def evalBool {po : Bool} {O : Val → Bool} (P : PolyClocked po O) (x : Val) : Bool :=
  (P.eval x).toBool

/-- Operational halting specification linking `P.eval x` to `execFuel`. -/
theorem eval_spec {po : Bool} {O : Val → Bool} (P : PolyClocked po O) (x : Val) :
    ∃ f s, s ≤ f ∧ execFuel O P.prog x f = some (P.eval x, s) := by
  obtain ⟨f, s, h⟩ := Classical.choose_spec (P.halts_each x)
  exact ⟨f, s, execFuel_steps_le h, h⟩

/-- Exact output agreement whenever `execFuel` halts at any fuel `f`. -/
theorem eval_eq_of_execFuel {po : Bool} {O : Val → Bool} (P : PolyClocked po O) {x y : Val}
    {f s : ℕ} (h : execFuel O P.prog x f = some (y, s)) : P.eval x = y := by
  obtain ⟨_, _, _, h'⟩ := P.eval_spec x
  exact (Prod.mk.inj (execFuel_det h' h)).1

/-- Uniform polynomial halting specification linking `P.eval` to `execFuel`. -/
theorem eval_halts_poly {po : Bool} {O : Val → Bool} (P : PolyClocked po O) :
    ∃ c d : ℕ, ∀ x : Val, ∃ s, s ≤ c * (x.size + 1) ^ d ∧
      execFuel O P.prog x (c * (x.size + 1) ^ d) = some (P.eval x, s) := by
  obtain ⟨c, d, h⟩ := P.halts
  refine ⟨c, d, fun x => ?_⟩
  obtain ⟨y, s, hy⟩ := h x
  have heq : P.eval x = y := P.eval_eq_of_execFuel hy
  rw [heq]
  exact ⟨s, execFuel_steps_le hy, hy⟩

/-- Polynomial output-size bound implied automatically by `execFuel_size_le`. -/
theorem eval_size_le {po : Bool} {O : Val → Bool} (P : PolyClocked po O) :
    ∃ c d : ℕ, ∀ x : Val, (P.eval x).size ≤ c * (x.size + 1) ^ d := by
  obtain ⟨c, d, h⟩ := P.eval_halts_poly
  refine ⟨c + 1, max d 1, fun x => ?_⟩
  obtain ⟨s, hs, hex⟩ := h x
  have hsz := execFuel_size_le hex
  have hN : 1 ≤ x.size + 1 := by omega
  have h1 : x.size ≤ 1 * (x.size + 1) ^ 1 := by simp
  have h2 := poly_add_le (N := x.size + 1) (c₁ := c) (d₁ := d) (c₂ := 1) (d₂ := 1) hN
  omega

/-- Embed a pure `PurePoly` into a relativized `PolyClocked false O` for any oracle `O`. -/
def embedPure (O : Val → Bool) (P : PurePoly) : PolyClocked false O where
  prog := P.prog
  pure_ok h := by cases h
  halts := by
    obtain ⟨c, d, h⟩ := P.halts
    refine ⟨c, d, fun x => ?_⟩
    obtain ⟨y, s, hy⟩ := h x
    exact ⟨y, s, by rw [execFuel_pure_indep (P.pure_ok rfl) O (fun _ => false)]; exact hy⟩

/-- Embedding a pure program preserves `eval`. -/
@[simp] theorem embedPure_eval (O : Val → Bool) (P : PurePoly) (x : Val) :
    (P.embedPure O).eval x = P.eval x := by
  obtain ⟨f, s, _, h⟩ := P.eval_spec x
  have h' : execFuel O P.prog x f = some (P.eval x, s) := by
    rw [execFuel_pure_indep (P.pure_ok rfl) O (fun _ => false)]; exact h
  exact (P.embedPure O).eval_eq_of_execFuel h'

/-- Non-vacuity separation: no `PolyClocked` transducer can output `2 ^ n` unary bits on `natToVal n`
for all `n`. -/
theorem no_clockedProg_exp_output {po : Bool} {O : Val → Bool} (P : PolyClocked po O) :
    ¬ ∀ n : ℕ, P.eval (natToVal n) = natToVal (2 ^ n) := by
  intro hall
  obtain ⟨c, d, hpoly⟩ := P.eval_size_le
  obtain ⟨n, hn⟩ := exists_pow_lt_two_pow (c * 2 ^ d) d
  have hsz := hpoly (natToVal n)
  rw [hall n, natToVal_size, natToVal_size] at hsz
  have hbase : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  rw [hbase, Nat.mul_pow] at hsz
  have hbound : c * (2 ^ d * (n + 1) ^ d) = (c * 2 ^ d) * (n + 1) ^ d := by ring
  omega

/-! ### Section 3b: Compositional `PolyClocked` Combinator Library -/

/-- Identity transducer in `PolyClocked`. -/
def id {po : Bool} {O : Val → Bool} : PolyClocked po O where
  prog := .id
  pure_ok _ := rfl
  halts := ⟨1, 0, fun x => ⟨x, 1, by simp [execFuel]⟩⟩

/-- Evaluation law for `PolyClocked.id`. -/
@[simp] theorem id_eval {po : Bool} {O : Val → Bool} (x : Val) :
    (PolyClocked.id (po := po) (O := O)).eval x = x :=
  (PolyClocked.id (po := po) (O := O)).eval_eq_of_execFuel (f := 1) (s := 1) (by simp [id, execFuel])

/-- Constant transducer in `PolyClocked`. -/
def const {po : Bool} {O : Val → Bool} (v : Val) : PolyClocked po O where
  prog := .const v
  pure_ok _ := rfl
  halts := ⟨v.size, 0, fun _ => ⟨v, v.size, by simp [execFuel]⟩⟩

/-- Evaluation law for `PolyClocked.const`. -/
@[simp] theorem const_eval {po : Bool} {O : Val → Bool} (v x : Val) :
    (PolyClocked.const (po := po) (O := O) v).eval x = v :=
  (PolyClocked.const (po := po) (O := O) v).eval_eq_of_execFuel (f := v.size) (s := v.size)
    (by simp [const, execFuel])

/-- First projection transducer in `PolyClocked`. -/
def fst {po : Bool} {O : Val → Bool} : PolyClocked po O where
  prog := .fst
  pure_ok _ := rfl
  halts := ⟨1, 0, fun x => ⟨x.fst, 1, by simp [execFuel]⟩⟩

/-- Evaluation law for `PolyClocked.fst`. -/
@[simp] theorem fst_eval {po : Bool} {O : Val → Bool} (x : Val) :
    (PolyClocked.fst (po := po) (O := O)).eval x = x.fst :=
  (PolyClocked.fst (po := po) (O := O)).eval_eq_of_execFuel (f := 1) (s := 1) (by simp [fst, execFuel])

/-- Second projection transducer in `PolyClocked`. -/
def snd {po : Bool} {O : Val → Bool} : PolyClocked po O where
  prog := .snd
  pure_ok _ := rfl
  halts := ⟨1, 0, fun x => ⟨x.snd, 1, by simp [execFuel]⟩⟩

/-- Evaluation law for `PolyClocked.snd`. -/
@[simp] theorem snd_eval {po : Bool} {O : Val → Bool} (x : Val) :
    (PolyClocked.snd (po := po) (O := O)).eval x = x.snd :=
  (PolyClocked.snd (po := po) (O := O)).eval_eq_of_execFuel (f := 1) (s := 1) (by simp [snd, execFuel])

/-- Pair discriminator transducer in `PolyClocked`. -/
def isPair {po : Bool} {O : Val → Bool} : PolyClocked po O where
  prog := .isPair
  pure_ok _ := rfl
  halts := ⟨1, 0, fun x => ⟨.bit x.isPair, 1, by simp [execFuel]⟩⟩

/-- Evaluation law for `PolyClocked.isPair`. -/
@[simp] theorem isPair_eval {po : Bool} {O : Val → Bool} (x : Val) :
    (PolyClocked.isPair (po := po) (O := O)).eval x = .bit x.isPair :=
  (PolyClocked.isPair (po := po) (O := O)).eval_eq_of_execFuel (f := 1) (s := 1)
    (by simp [isPair, execFuel])

/-- Unary structural size scanner `x ↦ natToVal x.size` in `PolyClocked`. -/
def sizeUnary {po : Bool} {O : Val → Bool} : PolyClocked po O where
  prog := .sizeUnary
  pure_ok _ := rfl
  halts := ⟨2, 1, fun x => ⟨natToVal x.size, 2 * x.size + 1, by
    simp only [execFuel, pow_one]
    have h : 2 * x.size + 1 ≤ 2 * (x.size + 1) := by omega
    simp [h]⟩⟩

/-- Evaluation law for `PolyClocked.sizeUnary`. -/
@[simp] theorem sizeUnary_eval {po : Bool} {O : Val → Bool} (x : Val) :
    (PolyClocked.sizeUnary (po := po) (O := O)).eval x = natToVal x.size :=
  (PolyClocked.sizeUnary (po := po) (O := O)).eval_eq_of_execFuel
    (f := 2 * x.size + 1) (s := 2 * x.size + 1) (by simp [sizeUnary, execFuel])

/-- Oracle query transducer in `PolyClocked false O`. -/
def oracleQuery (O : Val → Bool) : PolyClocked false O where
  prog := .oracleQuery
  pure_ok h := by cases h
  halts := ⟨1, 0, fun x => ⟨.bit (O x), 1, by simp [execFuel]⟩⟩

/-- Evaluation law for `PolyClocked.oracleQuery`. -/
@[simp] theorem oracleQuery_eval (O : Val → Bool) (x : Val) :
    (PolyClocked.oracleQuery O).eval x = .bit (O x) :=
  (PolyClocked.oracleQuery O).eval_eq_of_execFuel (f := 1) (s := 1)
    (by simp [oracleQuery, execFuel])

/-- Pair constructor combinator in `PolyClocked`. -/
def mkPair {po : Bool} {O : Val → Bool} (P Q : PolyClocked po O) : PolyClocked po O where
  prog := .mkPair P.prog Q.prog
  pure_ok h := by simp [ClockedProg.isPure, P.pure_ok h, Q.pure_ok h]
  halts := by
    obtain ⟨c₁, d₁, hP⟩ := P.eval_halts_poly
    obtain ⟨c₂, d₂, hQ⟩ := Q.eval_halts_poly
    refine ⟨c₁ + c₂ + 2, max (max d₁ d₂) 1, fun x => ?_⟩
    obtain ⟨s₁, hs₁, hp⟩ := hP x
    obtain ⟨s₂, hs₂, hq⟩ := hQ x
    let D := max (max d₁ d₂) 1
    let N := x.size + 1
    have hN : 1 ≤ N := by omega
    have h1 : c₁ * N ^ d₁ ≤ c₁ * N ^ D :=
      Nat.mul_le_mul_left c₁ (pow_le_pow_of_le hN (le_trans (le_max_left _ _) (le_max_left _ _)))
    have h2 : c₂ * N ^ d₂ ≤ c₂ * N ^ D :=
      Nat.mul_le_mul_left c₂ (pow_le_pow_of_le hN (le_trans (le_max_right _ _) (le_max_left _ _)))
    have h3 : x.size + 1 ≤ 1 * N ^ D := by
      have hpow : N ^ 1 ≤ N ^ D := pow_le_pow_of_le hN (le_max_right (max d₁ d₂) 1)
      simp only [pow_one, one_mul] at hpow ⊢; exact hpow
    let F := (c₁ + c₂ + 2) * N ^ D
    have hF : c₁ * N ^ d₁ + c₂ * N ^ d₂ + (x.size + 1) ≤ F := by
      have : F = c₁ * N ^ D + c₂ * N ^ D + 2 * N ^ D := by dsimp [F]; ring
      omega
    have hs₁N : s₁ ≤ c₁ * N ^ d₁ := hs₁
    have hs₂N : s₂ ≤ c₂ * N ^ d₂ := hs₂
    have hp' := execFuel_mono (show c₁ * N ^ d₁ ≤ F by omega) hp
    have hq' := execFuel_mono (show c₂ * N ^ d₂ ≤ F - s₁ by omega) hq
    refine ⟨Val.pair (P.eval x) (Q.eval x), s₁ + s₂ + x.size + 1, ?_⟩
    simp only [execFuel]
    change (match execFuel O P.prog x F with
      | none => none
      | some (y₁, s₁') =>
        match execFuel O Q.prog x (F - s₁') with
        | none => none
        | some (y₂, s₂') =>
          let cost := s₁' + s₂' + x.size + 1
          if cost ≤ F then some (Val.pair y₁ y₂, cost) else none) = _
    rw [hp']; dsimp only; rw [hq']
    have hcost : s₁ + s₂ + x.size + 1 ≤ F := by omega
    simp [hcost]

/-- Evaluation law for `PolyClocked.mkPair`. -/
@[simp] theorem mkPair_eval {po : Bool} {O : Val → Bool} (P Q : PolyClocked po O) (x : Val) :
    (P.mkPair Q).eval x = .pair (P.eval x) (Q.eval x) := by
  obtain ⟨f₁, s₁, hs₁, hp⟩ := P.eval_spec x
  obtain ⟨f₂, s₂, hs₂, hq⟩ := Q.eval_spec x
  let F := f₁ + f₂ + x.size + 1
  have hp' := execFuel_mono (show f₁ ≤ F by omega) hp
  have hq' := execFuel_mono (show f₂ ≤ F - s₁ by omega) hq
  apply (P.mkPair Q).eval_eq_of_execFuel (f := F) (s := s₁ + s₂ + x.size + 1)
  simp only [mkPair, execFuel]
  rw [hp']; dsimp only; rw [hq']
  have hcost : s₁ + s₂ + x.size + 1 ≤ F := by omega
  simp [hcost]

/-- Sequential composition combinator `P ∘ Q` in `PolyClocked`. -/
def comp {po : Bool} {O : Val → Bool} (P Q : PolyClocked po O) : PolyClocked po O where
  prog := .comp P.prog Q.prog
  pure_ok h := by simp [ClockedProg.isPure, P.pure_ok h, Q.pure_ok h]
  halts := by
    obtain ⟨c₂, d₂, hQ⟩ := Q.eval_halts_poly
    obtain ⟨c₁, d₁, hP⟩ := P.eval_halts_poly
    obtain ⟨cq, dq, hQsz⟩ := Q.eval_size_le
    refine ⟨c₂ + 1 + c₁ * (cq + 1) ^ d₁, max d₂ (dq * d₁), fun x => ?_⟩
    obtain ⟨s₁, hs₁, hq⟩ := hQ x
    obtain ⟨s₂, hs₂, hp⟩ := hP (Q.eval x)
    let N := x.size + 1
    have hN : 1 ≤ N := by omega
    have hqszN : (Q.eval x).size ≤ cq * N ^ dq := hQsz x
    have hs₁N : s₁ ≤ c₂ * N ^ d₂ := hs₁
    have hpow : ((Q.eval x).size + 1) ^ d₁ ≤ (cq + 1) ^ d₁ * N ^ (dq * d₁) := by
      have hb : (Q.eval x).size + 1 ≤ cq * N ^ dq + 1 := by omega
      calc ((Q.eval x).size + 1) ^ d₁
          ≤ (cq * N ^ dq + 1) ^ d₁ := Nat.pow_le_pow_left hb d₁
        _ ≤ (cq + 1) ^ d₁ * N ^ (dq * d₁) := poly_comp_pow_le hN
    let D := max d₂ (dq * d₁)
    let F := (c₂ + 1 + c₁ * (cq + 1) ^ d₁) * N ^ D
    have hQle : c₂ * N ^ d₂ ≤ c₂ * N ^ D :=
      Nat.mul_le_mul_left c₂ (pow_le_pow_of_le hN (le_max_left _ _))
    have h1 : 1 ≤ 1 * N ^ D := by simpa using Nat.one_le_pow D N hN
    have hPle : c₁ * ((Q.eval x).size + 1) ^ d₁ ≤ c₁ * (cq + 1) ^ d₁ * N ^ D := by
      calc c₁ * ((Q.eval x).size + 1) ^ d₁
          ≤ c₁ * ((cq + 1) ^ d₁ * N ^ (dq * d₁)) := Nat.mul_le_mul_left c₁ hpow
        _ = c₁ * (cq + 1) ^ d₁ * N ^ (dq * d₁) := by ring
        _ ≤ c₁ * (cq + 1) ^ d₁ * N ^ D :=
            Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_max_right _ _))
    have hF : c₂ * N ^ d₂ + 1 + c₁ * ((Q.eval x).size + 1) ^ d₁ ≤ F := by
      have : F = c₂ * N ^ D + 1 * N ^ D + c₁ * (cq + 1) ^ d₁ * N ^ D := by dsimp [F]; ring
      omega
    have hq' := execFuel_mono (show c₂ * N ^ d₂ ≤ F by omega) hq
    have hp' := execFuel_mono (show c₁ * ((Q.eval x).size + 1) ^ d₁ ≤ F - (s₁ + 1) by omega) hp
    refine ⟨P.eval (Q.eval x), s₁ + 1 + s₂, ?_⟩
    simp only [execFuel]
    change (match execFuel O Q.prog x F with
      | none => none
      | some (y₁, s₁') =>
        if s₁' + 1 ≤ F then
          match execFuel O P.prog y₁ (F - (s₁' + 1)) with
          | none => none
          | some (y₂, s₂') => some (y₂, s₁' + 1 + s₂')
        else none) = _
    rw [hq']; dsimp only
    have hcut : s₁ + 1 ≤ F := by omega
    simp only [hcut, ↓reduceIte]
    rw [hp']

/-- Evaluation law for `PolyClocked.comp`. -/
@[simp] theorem comp_eval {po : Bool} {O : Val → Bool} (P Q : PolyClocked po O) (x : Val) :
    (P.comp Q).eval x = P.eval (Q.eval x) := by
  obtain ⟨f₁, s₁, hs₁, hq⟩ := Q.eval_spec x
  obtain ⟨f₂, s₂, _, hp⟩ := P.eval_spec (Q.eval x)
  let F := f₁ + 1 + f₂
  have hq' := execFuel_mono (show f₁ ≤ F by omega) hq
  have hp' := execFuel_mono (show f₂ ≤ F - (s₁ + 1) by omega) hp
  apply (P.comp Q).eval_eq_of_execFuel (f := F) (s := s₁ + 1 + s₂)
  simp only [comp, execFuel]
  rw [hq']; dsimp only
  have hcut : s₁ + 1 ≤ F := by omega
  simp only [hcut, ↓reduceIte]
  rw [hp']

/-- Conditional branch combinator in `PolyClocked`. -/
def cond {po : Bool} {O : Val → Bool} (C T E : PolyClocked po O) : PolyClocked po O where
  prog := .cond C.prog T.prog E.prog
  pure_ok h := by simp [ClockedProg.isPure, C.pure_ok h, T.pure_ok h, E.pure_ok h]
  halts := by
    obtain ⟨cC, dC, hC⟩ := C.eval_halts_poly
    obtain ⟨cT, dT, hT⟩ := T.eval_halts_poly
    obtain ⟨cE, dE, hE⟩ := E.eval_halts_poly
    refine ⟨cC + 1 + max cT cE, max dC (max dT dE), fun x => ?_⟩
    obtain ⟨sc, hsc, hc⟩ := hC x
    let N := x.size + 1
    have hN : 1 ≤ N := by omega
    let D := max dC (max dT dE)
    let F := (cC + 1 + max cT cE) * N ^ D
    have hC_le : cC * N ^ dC ≤ cC * N ^ D :=
      Nat.mul_le_mul_left cC (pow_le_pow_of_le hN (le_max_left _ _))
    have h1 : 1 ≤ 1 * N ^ D := by simpa using Nat.one_le_pow D N hN
    have hscN : sc ≤ cC * N ^ dC := hsc
    have hF_eq : F = cC * N ^ D + 1 * N ^ D + max cT cE * N ^ D := by dsimp [F]; ring
    have hc' := execFuel_mono (show cC * N ^ dC ≤ F by omega) hc
    have hcut : sc + 1 ≤ F := by omega
    cases hcond : (C.eval x).toBool with
    | true =>
      obtain ⟨st, hst, ht⟩ := hT x
      have hT_le : cT * N ^ dT ≤ max cT cE * N ^ D :=
        Nat.mul_le_mul (le_max_left _ _) (pow_le_pow_of_le hN (le_trans (le_max_left _ _) (le_max_right _ _)))
      have ht' := execFuel_mono (show cT * N ^ dT ≤ F - (sc + 1) by omega) ht
      refine ⟨T.eval x, sc + 1 + st, ?_⟩
      simp only [execFuel]
      change (match execFuel O C.prog x F with
        | none => none
        | some (yc, sc') =>
          if sc' + 1 ≤ F then
            if yc.toBool then
              match execFuel O T.prog x (F - (sc' + 1)) with
              | none => none | some (yb, sb) => some (yb, sc' + 1 + sb)
            else
              match execFuel O E.prog x (F - (sc' + 1)) with
              | none => none | some (yb, sb) => some (yb, sc' + 1 + sb)
          else none) = _
      rw [hc']; simp only [hcut, hcond, ↓reduceIte]; rw [ht']
    | false =>
      obtain ⟨se, hse, he⟩ := hE x
      have hE_le : cE * N ^ dE ≤ max cT cE * N ^ D :=
        Nat.mul_le_mul (le_max_right _ _) (pow_le_pow_of_le hN (le_trans (le_max_right _ _) (le_max_right _ _)))
      have he' := execFuel_mono (show cE * N ^ dE ≤ F - (sc + 1) by omega) he
      refine ⟨E.eval x, sc + 1 + se, ?_⟩
      simp only [execFuel]
      change (match execFuel O C.prog x F with
        | none => none
        | some (yc, sc') =>
          if sc' + 1 ≤ F then
            if yc.toBool then
              match execFuel O T.prog x (F - (sc' + 1)) with
              | none => none | some (yb, sb) => some (yb, sc' + 1 + sb)
            else
              match execFuel O E.prog x (F - (sc' + 1)) with
              | none => none | some (yb, sb) => some (yb, sc' + 1 + sb)
          else none) = _
      rw [hc']; simp only [hcut, hcond, Bool.false_eq_true, ↓reduceIte]; rw [he']

/-- Evaluation law for `PolyClocked.cond`. -/
@[simp] theorem cond_eval {po : Bool} {O : Val → Bool} (C T E : PolyClocked po O) (x : Val) :
    (PolyClocked.cond C T E).eval x = if C.evalBool x then T.eval x else E.eval x := by
  obtain ⟨fc, sc, hsc, hc⟩ := C.eval_spec x
  unfold evalBool
  cases hcond : (C.eval x).toBool with
  | true =>
    obtain ⟨ft, st, _, ht⟩ := T.eval_spec x
    let F := fc + 1 + ft
    have hc' := execFuel_mono (show fc ≤ F by omega) hc
    have ht' := execFuel_mono (show ft ≤ F - (sc + 1) by omega) ht
    have h := (PolyClocked.cond C T E).eval_eq_of_execFuel (f := F) (s := sc + 1 + st) (by
      simp only [cond, execFuel]; rw [hc']; dsimp only
      have hcut : sc + 1 ≤ F := by omega
      simp only [hcut, hcond, ↓reduceIte]; rw [ht'])
    simpa [hcond] using h
  | false =>
    obtain ⟨fe, se, _, he⟩ := E.eval_spec x
    let F := fc + 1 + fe
    have hc' := execFuel_mono (show fc ≤ F by omega) hc
    have he' := execFuel_mono (show fe ≤ F - (sc + 1) by omega) he
    have h := (PolyClocked.cond C T E).eval_eq_of_execFuel (f := F) (s := sc + 1 + se) (by
      simp only [cond, execFuel]; rw [hc']; dsimp only
      have hcut : sc + 1 ≤ F := by omega
      simp only [hcut, hcond, Bool.false_eq_true, ↓reduceIte]; rw [he'])
    simpa [hcond] using h

/-- Structural equality combinator in `PolyClocked`. -/
def eqVal {po : Bool} {O : Val → Bool} (P Q : PolyClocked po O) : PolyClocked po O where
  prog := .eqVal P.prog Q.prog
  pure_ok h := by simp [ClockedProg.isPure, P.pure_ok h, Q.pure_ok h]
  halts := by
    obtain ⟨c₁, d₁, hP⟩ := P.eval_halts_poly
    obtain ⟨c₂, d₂, hQ⟩ := Q.eval_halts_poly
    refine ⟨c₁ + c₂ + 1, max d₁ d₂, fun x => ?_⟩
    obtain ⟨s₁, hs₁, hp⟩ := hP x
    obtain ⟨s₂, hs₂, hq⟩ := hQ x
    let N := x.size + 1
    have hN : 1 ≤ N := by omega
    let D := max d₁ d₂
    let F := (c₁ + c₂ + 1) * N ^ D
    have h1 : c₁ * N ^ d₁ ≤ c₁ * N ^ D :=
      Nat.mul_le_mul_left c₁ (pow_le_pow_of_le hN (le_max_left _ _))
    have h2 : c₂ * N ^ d₂ ≤ c₂ * N ^ D :=
      Nat.mul_le_mul_left c₂ (pow_le_pow_of_le hN (le_max_right _ _))
    have h3 : 1 ≤ 1 * N ^ D := by simpa using Nat.one_le_pow D N hN
    have hF : c₁ * N ^ d₁ + c₂ * N ^ d₂ + 1 ≤ F := by
      have : F = c₁ * N ^ D + c₂ * N ^ D + 1 * N ^ D := by dsimp [F]; ring
      omega
    have hs₁N : s₁ ≤ c₁ * N ^ d₁ := hs₁
    have hs₂N : s₂ ≤ c₂ * N ^ d₂ := hs₂
    have hp' := execFuel_mono (show c₁ * N ^ d₁ ≤ F by omega) hp
    have hq' := execFuel_mono (show c₂ * N ^ d₂ ≤ F - s₁ by omega) hq
    refine ⟨Val.bit (decide (P.eval x = Q.eval x)), s₁ + s₂ + 1, ?_⟩
    simp only [execFuel]
    change (match execFuel O P.prog x F with
      | none => none
      | some (y₁, s₁') =>
        match execFuel O Q.prog x (F - s₁') with
        | none => none
        | some (y₂, s₂') =>
          let cost := s₁' + s₂' + 1
          if cost ≤ F then some (Val.bit (decide (y₁ = y₂)), cost) else none) = _
    rw [hp']; dsimp only; rw [hq']
    have hcost : s₁ + s₂ + 1 ≤ F := by omega
    simp [hcost]

/-- Evaluation law for `PolyClocked.eqVal`. -/
@[simp] theorem eqVal_eval {po : Bool} {O : Val → Bool} (P Q : PolyClocked po O) (x : Val) :
    (P.eqVal Q).eval x = .bit (decide (P.eval x = Q.eval x)) := by
  obtain ⟨f₁, s₁, hs₁, hp⟩ := P.eval_spec x
  obtain ⟨f₂, s₂, hs₂, hq⟩ := Q.eval_spec x
  let F := f₁ + f₂ + 1
  have hp' := execFuel_mono (show f₁ ≤ F by omega) hp
  have hq' := execFuel_mono (show f₂ ≤ F - s₁ by omega) hq
  apply (P.eqVal Q).eval_eq_of_execFuel (f := F) (s := s₁ + s₂ + 1)
  simp only [eqVal, execFuel]
  rw [hp']; dsimp only; rw [hq']
  have hcost : s₁ + s₂ + 1 ≤ F := by omega
  simp [hcost]

/-- Boolean negation combinator in `PolyClocked`. -/
def notB {po : Bool} {O : Val → Bool} (P : PolyClocked po O) : PolyClocked po O :=
  PolyClocked.cond P (PolyClocked.const (.bit false)) (PolyClocked.const (.bit true))

/-- Evaluation law for `PolyClocked.notB`. -/
@[simp] theorem notB_eval {po : Bool} {O : Val → Bool} (P : PolyClocked po O) (x : Val) :
    (P.notB).eval x = .bit (!P.evalBool x) := by
  unfold notB
  simp only [cond_eval, const_eval]
  cases P.evalBool x <;> rfl

/-- Boolean conjunction combinator in `PolyClocked`. -/
def andB {po : Bool} {O : Val → Bool} (P Q : PolyClocked po O) : PolyClocked po O :=
  PolyClocked.cond P (PolyClocked.cond Q (PolyClocked.const (.bit true))
    (PolyClocked.const (.bit false))) (PolyClocked.const (.bit false))

/-- Evaluation law for `PolyClocked.andB`. -/
@[simp] theorem andB_eval {po : Bool} {O : Val → Bool} (P Q : PolyClocked po O) (x : Val) :
    (P.andB Q).eval x = .bit (P.evalBool x && Q.evalBool x) := by
  unfold andB
  simp only [cond_eval, const_eval]
  cases P.evalBool x <;> cases Q.evalBool x <;> rfl

/-- Boolean disjunction combinator in `PolyClocked`. -/
def orB {po : Bool} {O : Val → Bool} (P Q : PolyClocked po O) : PolyClocked po O :=
  PolyClocked.cond P (PolyClocked.const (.bit true))
    (PolyClocked.cond Q (PolyClocked.const (.bit true)) (PolyClocked.const (.bit false)))

/-- Evaluation law for `PolyClocked.orB`. -/
@[simp] theorem orB_eval {po : Bool} {O : Val → Bool} (P Q : PolyClocked po O) (x : Val) :
    (P.orB Q).eval x = .bit (P.evalBool x || Q.evalBool x) := by
  unfold orB
  simp only [cond_eval, const_eval]
  cases P.evalBool x <;> cases Q.evalBool x <;> rfl

/-- Boolean XOR combinator in `PolyClocked`. -/
def xorB {po : Bool} {O : Val → Bool} (P Q : PolyClocked po O) : PolyClocked po O :=
  PolyClocked.cond P (Q.notB)
    (PolyClocked.cond Q (PolyClocked.const (.bit true)) (PolyClocked.const (.bit false)))

/-- Evaluation law for `PolyClocked.xorB`. -/
@[simp] theorem xorB_eval {po : Bool} {O : Val → Bool} (P Q : PolyClocked po O) (x : Val) :
    (P.xorB Q).eval x = .bit (xor (P.evalBool x) (Q.evalBool x)) := by
  unfold xorB
  simp only [cond_eval, notB_eval, const_eval]
  cases P.evalBool x <;> cases Q.evalBool x <;> rfl

/-- Pure functional list fold corresponding to `execFoldList` over `valToList xs`. -/
def foldValList (stepFn : Val → Val → Val → Val) (env : Val) : Val → Val → Val
  | .pair h t, acc => foldValList stepFn env t (stepFn h acc env)
  | _, acc => acc

/-- Equivalence between `foldValList` and `List.foldl` over `valToList xs`. -/
theorem foldValList_eq_foldl (stepFn : Val → Val → Val → Val) (env xs acc : Val) :
    foldValList stepFn env xs acc =
      (valToList xs).foldl (fun a h => stepFn h a env) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | bit _ => rfl
  | pair h t _ iht =>
    simp [foldValList, valToList, iht]

/-- Fuel sufficiency for `execFoldList` when every intermediate accumulator along `xs` has size
bounded by `B` and every list element has size bounded by `H`. -/
theorem execFoldList_halts_of_bound {po : Bool} {O : Val → Bool}
    (Step : PolyClocked po O) {cS dS : ℕ}
    (hStepPoly : ∀ v : Val, ∃ s, s ≤ cS * (v.size + 1) ^ dS ∧
      execFuel O Step.prog v (cS * (v.size + 1) ^ dS) = some (Step.eval v, s))
    (env : Val) {H B : ℕ} :
    ∀ (xs acc : Val),
      (∀ v ∈ valToList xs, v.size ≤ H) →
      (∀ (pref : List Val), pref.IsPrefix (valToList xs) →
        (pref.foldl (fun a h => Step.eval (.pair h (.pair a env))) acc).size ≤ B) →
      ∃ s, s ≤ (valToList xs).length *
          (cS * (H + B + env.size + 3) ^ dS + env.size + 2) + 1 ∧
        execFoldList (execFuel O Step.prog) env xs acc
          ((valToList xs).length *
            (cS * (H + B + env.size + 3) ^ dS + env.size + 2) + 1) =
          some (foldValList (fun h a e => Step.eval (.pair h (.pair a e))) env xs acc, s) := by
  intro xs
  induction xs with
  | nil => intro acc _ _; exact ⟨1, by simp, by simp [execFoldList, foldValList]⟩
  | bit _ => intro acc _ _; exact ⟨1, by simp, by simp [execFoldList, foldValList]⟩
  | pair hd tl _ iht =>
    intro acc hH hB
    have hhd : hd.size ≤ H := hH hd (by simp [valToList])
    have hacc : acc.size ≤ B := by simpa using hB [] (List.nil_prefix)
    let inp := Val.pair hd (.pair acc env)
    have hinp : inp.size + 1 ≤ H + B + env.size + 3 := by simp only [inp, Val.size]; omega
    obtain ⟨s₁, hs₁, hstep⟩ := hStepPoly inp
    let perStep := cS * (H + B + env.size + 3) ^ dS + env.size + 2
    have hs₁_le : s₁ ≤ cS * (H + B + env.size + 3) ^ dS :=
      le_trans hs₁ (Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hinp dS))
    have hF_step : cS * (inp.size + 1) ^ dS ≤ ((valToList (.pair hd tl)).length * perStep + 1) := by
      simp only [valToList, List.length_cons, Nat.succ_mul]
      have : cS * (inp.size + 1) ^ dS ≤ perStep := by
        dsimp [perStep]
        have := Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hinp dS)
        omega
      omega
    have hstep' := execFuel_mono hF_step hstep
    let acc' := Step.eval inp
    have hHtl : ∀ v ∈ valToList tl, v.size ≤ H := fun v hv => hH v (by simp [valToList, hv])
    have hBtl : ∀ pref : List Val, pref.IsPrefix (valToList tl) →
        (pref.foldl (fun a h => Step.eval (.pair h (.pair a env))) acc').size ≤ B := by
      intro pref hpref
      have hpref' : (hd :: pref).IsPrefix (valToList (.pair hd tl)) := by
        simp only [valToList]; exact List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
      simpa [List.foldl_cons, acc', inp] using hB (hd :: pref) hpref'
    obtain ⟨s₂, hs₂, hrec⟩ := iht acc' hHtl hBtl
    let Ftot := (valToList (.pair hd tl)).length * perStep + 1
    have hcut : s₁ + (env.size + 2) ≤ Ftot := by
      simp only [Ftot, valToList, List.length_cons, Nat.succ_mul]; dsimp [perStep] at hs₁_le ⊢; omega
    have hrem : (valToList tl).length * perStep + 1 ≤ Ftot - (s₁ + (env.size + 2)) := by
      simp only [Ftot, valToList, List.length_cons, Nat.succ_mul]; dsimp [perStep] at hs₁_le ⊢; omega
    have hrec' := execFoldList_mono (f := execFuel O Step.prog)
      (fun _ _ _ _ hab hr => execFuel_mono hab hr) env tl acc' hrem hrec
    refine ⟨s₁ + (env.size + 2) + s₂, ?_, ?_⟩
    · simp only [valToList, List.length_cons, Nat.succ_mul] at hs₂ ⊢; omega
    · simp only [execFoldList, foldValList]
      change (match execFuel O Step.prog inp Ftot with
        | none => none
        | some (acc'', s₁') =>
          if s₁' + (env.size + 2) ≤ Ftot then
            match execFoldList (execFuel O Step.prog) env tl acc''
                (Ftot - (s₁' + (env.size + 2))) with
            | none => none | some (y, s₂') => some (y, s₁' + (env.size + 2) + s₂')
          else none) = _
      rw [hstep']; simp only [hcut, ↓reduceIte]; rw [hrec']

/-- General polynomial-time `foldList` constructor: if every intermediate accumulator has size
bounded by `cb * (x.size + 1) ^ db`, then `ClockedProg.foldList Init.prog Step.prog` lies in
`PolyClocked`. -/
def foldListBounded {po : Bool} {O : Val → Bool}
    (Init Step : PolyClocked po O) (cb db : ℕ)
    (hBound : ∀ (x : Val) (pref : List Val), pref.IsPrefix (valToList x.fst) →
      (pref.foldl (fun a h => Step.eval (.pair h (.pair a x.snd))) (Init.eval x.snd)).size ≤
        cb * (x.size + 1) ^ db) :
    PolyClocked po O where
  prog := .foldList Init.prog Step.prog
  pure_ok h := by simp [ClockedProg.isPure, Init.pure_ok h, Step.pure_ok h]
  halts := by
    obtain ⟨cI, dI, hInit⟩ := Init.eval_halts_poly
    obtain ⟨cS, dS, hStep⟩ := Step.eval_halts_poly
    refine ⟨cI + 2 + cS * (cb + 5) ^ dS + 3, max dI (max 2 (max db 1 * dS + 1)), fun x => ?_⟩
    let N := x.size + 1
    have hN : 1 ≤ N := by omega
    obtain ⟨s₀, hs₀, hinit⟩ := hInit x.snd
    have hsnd : x.snd.size ≤ x.size := x.snd_size_le
    have hinit_le : cI * (x.snd.size + 1) ^ dI ≤ cI * N ^ dI :=
      Nat.mul_le_mul_left cI (Nat.pow_le_pow_left (by omega) dI)
    have hH : ∀ v ∈ valToList x.fst, v.size ≤ x.size := fun v hv =>
      le_trans (Nat.le_of_lt (mem_valToList_size_lt hv)) x.fst_size_le
    let B := cb * N ^ db
    obtain ⟨s₁, hs₁, hfl⟩ :=
      execFoldList_halts_of_bound Step hStep x.snd x.fst (Init.eval x.snd) hH (hBound x)
    have hlen : (valToList x.fst).length ≤ N :=
      le_trans (Nat.le_of_lt (valToList_length_lt_size x.fst)) (le_trans x.fst_size_le (by omega))
    have harg : x.size + B + x.snd.size + 3 ≤ (cb + 5) * N ^ max db 1 := by
      have hB' : B ≤ cb * N ^ max db 1 :=
        Nat.mul_le_mul_left cb (pow_le_pow_of_le hN (le_max_left db 1))
      have hx' : x.size + x.snd.size + 3 ≤ 5 * N ^ max db 1 := by
        have h1 : N ≤ N ^ max db 1 := by simpa using pow_le_pow_of_le hN (le_max_right db 1)
        omega
      rw [Nat.add_mul]; omega
    have hpow : (x.size + B + x.snd.size + 3) ^ dS ≤ (cb + 5) ^ dS * N ^ (max db 1 * dS) := by
      calc (x.size + B + x.snd.size + 3) ^ dS
          ≤ ((cb + 5) * N ^ max db 1) ^ dS := Nat.pow_le_pow_left harg dS
        _ = (cb + 5) ^ dS * (N ^ max db 1) ^ dS := Nat.mul_pow _ _ _
        _ = (cb + 5) ^ dS * N ^ (max db 1 * dS) := by rw [← Nat.pow_mul]
    let D := max dI (max 2 (max db 1 * dS + 1))
    let F := (cI + 2 + cS * (cb + 5) ^ dS + 3) * N ^ D
    have hD_init : dI ≤ D := le_max_left _ _
    have hD_two : 2 ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
    have hD_step : max db 1 * dS + 1 ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
    have hND1 : 1 ≤ N ^ D := Nat.one_le_pow D N hN
    have hND_N : N ≤ N ^ D := by simpa using pow_le_pow_of_le hN (by omega : 1 ≤ D)
    have hND_N2 : N ^ 2 ≤ N ^ D := pow_le_pow_of_le hN hD_two
    have hfl_bound : (valToList x.fst).length *
        (cS * (x.size + B + x.snd.size + 3) ^ dS + x.snd.size + 2) + 1 ≤
        (cS * (cb + 5) ^ dS + 3) * N ^ D := by
      have hterm1 : cS * (x.size + B + x.snd.size + 3) ^ dS ≤
          cS * (cb + 5) ^ dS * N ^ (max db 1 * dS) := by
        calc cS * (x.size + B + x.snd.size + 3) ^ dS
            ≤ cS * ((cb + 5) ^ dS * N ^ (max db 1 * dS)) := Nat.mul_le_mul_left cS hpow
          _ = cS * (cb + 5) ^ dS * N ^ (max db 1 * dS) := by ring
      have hterm2 : x.snd.size + 2 ≤ 2 * N := by omega
      have hmul1 : (valToList x.fst).length *
          (cS * (x.size + B + x.snd.size + 3) ^ dS + x.snd.size + 2) ≤
          N * (cS * (cb + 5) ^ dS * N ^ (max db 1 * dS) + 2 * N) :=
        Nat.mul_le_mul hlen (by omega)
      have hNpow : N * (cS * (cb + 5) ^ dS * N ^ (max db 1 * dS)) ≤
          cS * (cb + 5) ^ dS * N ^ D := by
        have hstep_pow : N ^ (max db 1 * dS + 1) ≤ N ^ D := pow_le_pow_of_le hN hD_step
        have heq : N * (cS * (cb + 5) ^ dS * N ^ (max db 1 * dS)) =
            cS * (cb + 5) ^ dS * N ^ (max db 1 * dS + 1) := by rw [Nat.pow_succ]; ring
        rw [heq]; exact Nat.mul_le_mul_left _ hstep_pow
      have hN2 : N * (2 * N) ≤ 2 * N ^ D := by
        have : N * (2 * N) = 2 * N ^ 2 := by ring
        omega
      have hexp : N * (cS * (cb + 5) ^ dS * N ^ (max db 1 * dS) + 2 * N) =
          N * (cS * (cb + 5) ^ dS * N ^ (max db 1 * dS)) + N * (2 * N) := Nat.mul_add _ _ _
      have hrhs : (cS * (cb + 5) ^ dS + 3) * N ^ D =
          cS * (cb + 5) ^ dS * N ^ D + 2 * N ^ D + N ^ D := by ring
      omega
    have hinit_D : cI * (x.snd.size + 1) ^ dI ≤ cI * N ^ D :=
      le_trans hinit_le (Nat.mul_le_mul_left cI (pow_le_pow_of_le hN hD_init))
    have hF_eq : F = cI * N ^ D + 2 * N ^ D + (cS * (cb + 5) ^ dS + 3) * N ^ D := by
      dsimp [F]; ring
    have hsnd_ov : x.snd.size + 1 ≤ 2 * N ^ D := by omega
    have hinit' := execFuel_mono (show cI * (x.snd.size + 1) ^ dI ≤ F by omega) hinit
    have hcut : s₀ + (x.snd.size + 1) ≤ F := by omega
    have hrem : (valToList x.fst).length *
        (cS * (x.size + B + x.snd.size + 3) ^ dS + x.snd.size + 2) + 1 ≤
        F - (s₀ + (x.snd.size + 1)) := by omega
    have hfl' := execFoldList_mono (f := execFuel O Step.prog)
      (fun _ _ _ _ hab hr => execFuel_mono hab hr) x.snd x.fst (Init.eval x.snd) hrem hfl
    refine ⟨foldValList (fun h a e => Step.eval (.pair h (.pair a e))) x.snd x.fst
        (Init.eval x.snd), s₀ + (x.snd.size + 1) + s₁, ?_⟩
    simp only [execFuel]
    change (match execFuel O Init.prog x.snd F with
      | none => none
      | some (acc₀, s₀') =>
        if s₀' + (x.snd.size + 1) ≤ F then
          match execFoldList (execFuel O Step.prog) x.snd x.fst acc₀
              (F - (s₀' + (x.snd.size + 1))) with
          | none => none | some (y, s₁') => some (y, s₀' + (x.snd.size + 1) + s₁')
        else none) = _
    rw [hinit']; simp only [hcut, ↓reduceIte]; rw [hfl']

/-- Evaluation law for `PolyClocked.foldListBounded`. -/
@[simp] theorem foldListBounded_eval {po : Bool} {O : Val → Bool}
    (Init Step : PolyClocked po O) (cb db : ℕ)
    (hBound : ∀ (x : Val) (pref : List Val), pref.IsPrefix (valToList x.fst) →
      (pref.foldl (fun a h => Step.eval (.pair h (.pair a x.snd))) (Init.eval x.snd)).size ≤
        cb * (x.size + 1) ^ db) (x : Val) :
    (foldListBounded Init Step cb db hBound).eval x =
      (valToList x.fst).foldl (fun a h => Step.eval (.pair h (.pair a x.snd)))
        (Init.eval x.snd) := by
  obtain ⟨f₀, s₀, hs₀, hinit⟩ := Init.eval_spec x.snd
  obtain ⟨cS, dS, hStep⟩ := Step.eval_halts_poly
  have hH : ∀ v ∈ valToList x.fst, v.size ≤ x.size := fun v hv =>
    le_trans (Nat.le_of_lt (mem_valToList_size_lt hv)) x.fst_size_le
  obtain ⟨s₁, _, hfl⟩ :=
    execFoldList_halts_of_bound Step hStep x.snd x.fst (Init.eval x.snd) hH (hBound x)
  let M := (valToList x.fst).length *
    (cS * (x.size + cb * (x.size + 1) ^ db + x.snd.size + 3) ^ dS + x.snd.size + 2) + 1
  let F := f₀ + (x.snd.size + 1) + M
  have hinit' := execFuel_mono (show f₀ ≤ F by omega) hinit
  have hfl' := execFoldList_mono (f := execFuel O Step.prog)
    (fun _ _ _ _ hab hr => execFuel_mono hab hr)
    x.snd x.fst (Init.eval x.snd) (show M ≤ F - (s₀ + (x.snd.size + 1)) by omega) hfl
  have hev := (foldListBounded Init Step cb db hBound).eval_eq_of_execFuel (f := F)
    (s := s₀ + (x.snd.size + 1) + s₁) (by
      simp only [foldListBounded, execFuel]; rw [hinit']; dsimp only
      have hcut : s₀ + (x.snd.size + 1) ≤ F := by omega
      simp only [hcut, ↓reduceIte]; rw [hfl'])
  rw [hev, foldValList_eq_foldl]

/-- General `foldList` constructor with existential polynomial accumulator bound. -/
def foldListPoly {po : Bool} {O : Val → Bool}
    (Init Step : PolyClocked po O)
    (hBound : ∃ cb db : ℕ, ∀ (x : Val) (pref : List Val), pref.IsPrefix (valToList x.fst) →
      (pref.foldl (fun a h => Step.eval (.pair h (.pair a x.snd))) (Init.eval x.snd)).size ≤
        cb * (x.size + 1) ^ db) :
    PolyClocked po O where
  prog := .foldList Init.prog Step.prog
  pure_ok h := by simp [ClockedProg.isPure, Init.pure_ok h, Step.pure_ok h]
  halts := by
    obtain ⟨cb, db, hb⟩ := hBound
    exact (foldListBounded Init Step cb db hb).halts

/-- Evaluation law for `PolyClocked.foldListPoly`. -/
@[simp] theorem foldListPoly_eval {po : Bool} {O : Val → Bool}
    (Init Step : PolyClocked po O)
    (hBound : ∃ cb db : ℕ, ∀ (x : Val) (pref : List Val), pref.IsPrefix (valToList x.fst) →
      (pref.foldl (fun a h => Step.eval (.pair h (.pair a x.snd))) (Init.eval x.snd)).size ≤
        cb * (x.size + 1) ^ db) (x : Val) :
    (foldListPoly Init Step hBound).eval x =
      (valToList x.fst).foldl (fun a h => Step.eval (.pair h (.pair a x.snd)))
        (Init.eval x.snd) := by
  have ⟨cb, db, hb⟩ := hBound
  have h1 := foldListBounded_eval Init Step cb db hb x
  obtain ⟨f, s, _, hex⟩ := (foldListBounded Init Step cb db hb).eval_spec x
  rw [h1] at hex
  exact (foldListPoly Init Step hBound).eval_eq_of_execFuel hex

/-- Convenience constructor for `foldList` when each step increases `acc.size` by at most
`cg * (max h.size env.size + 1) ^ dg`. -/
def foldListAdditive {po : Bool} {O : Val → Bool}
    (Init Step : PolyClocked po O) (cg dg : ℕ)
    (hStep : ∀ (h a env : Val),
      (Step.eval (.pair h (.pair a env))).size ≤
        a.size + cg * (max h.size env.size + 1) ^ dg) :
    PolyClocked po O :=
  foldListPoly Init Step (by
    obtain ⟨cI, dI, hInit⟩ := Init.eval_size_le
    refine ⟨cI + cg, max dI (dg + 1), fun x pref hpref => ?_⟩
    have hN : 1 ≤ x.size + 1 := by omega
    have hinit : (Init.eval x.snd).size ≤ cI * (x.size + 1) ^ dI :=
      le_trans (hInit x.snd) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := x.snd_size_le; omega) _))
    have hfold : ∀ (l : List Val) (a₀ : Val),
        (∀ v ∈ l, v.size ≤ x.size) →
        (l.foldl (fun a h => Step.eval (.pair h (.pair a x.snd))) a₀).size ≤
          a₀.size + l.length * (cg * (x.size + 1) ^ dg) := by
      intro l
      induction l with
      | nil => intro a₀ _; simp
      | cons hd tl ih =>
        intro a₀ hl
        have hhd : hd.size ≤ x.size := hl hd (by simp)
        have htl : ∀ v ∈ tl, v.size ≤ x.size := fun v hv => hl v (by simp [hv])
        have h1 := ih (Step.eval (.pair hd (.pair a₀ x.snd))) htl
        have h2 := hStep hd a₀ x.snd
        have hmax : max hd.size x.snd.size ≤ x.size := max_le hhd x.snd_size_le
        have hpow : (max hd.size x.snd.size + 1) ^ dg ≤ (x.size + 1) ^ dg :=
          Nat.pow_le_pow_left (by omega) dg
        have hmul : cg * (max hd.size x.snd.size + 1) ^ dg ≤ cg * (x.size + 1) ^ dg :=
          Nat.mul_le_mul_left cg hpow
        simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
        omega
    have hpref_mem : ∀ v ∈ pref, v.size ≤ x.size := fun v hv =>
      le_trans (Nat.le_of_lt (mem_valToList_size_lt (hpref.subset hv))) x.fst_size_le
    have hpref_len : pref.length ≤ x.size + 1 :=
      le_trans hpref.length_le (le_trans (Nat.le_of_lt (valToList_length_lt_size x.fst))
        (le_trans x.fst_size_le (by omega)))
    have hbound := hfold pref (Init.eval x.snd) hpref_mem
    have hlen_mul : pref.length * (cg * (x.size + 1) ^ dg) ≤ cg * (x.size + 1) ^ (dg + 1) := by
      calc pref.length * (cg * (x.size + 1) ^ dg)
          ≤ (x.size + 1) * (cg * (x.size + 1) ^ dg) := Nat.mul_le_mul_right _ hpref_len
        _ = cg * (x.size + 1) ^ (dg + 1) := by rw [Nat.pow_succ]; ring
    have hD1 : cI * (x.size + 1) ^ dI ≤ cI * (x.size + 1) ^ max dI (dg + 1) :=
      Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_max_left _ _))
    have hD2 : cg * (x.size + 1) ^ (dg + 1) ≤ cg * (x.size + 1) ^ max dI (dg + 1) :=
      Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_max_right _ _))
    rw [Nat.add_mul]
    omega)

/-- Evaluation law for `PolyClocked.foldListAdditive`. -/
@[simp] theorem foldListAdditive_eval {po : Bool} {O : Val → Bool}
    (Init Step : PolyClocked po O) (cg dg : ℕ)
    (hStep : ∀ (h a env : Val),
      (Step.eval (.pair h (.pair a env))).size ≤
        a.size + cg * (max h.size env.size + 1) ^ dg) (x : Val) :
    (foldListAdditive Init Step cg dg hStep).eval x =
      (valToList x.fst).foldl (fun a h => Step.eval (.pair h (.pair a x.snd)))
        (Init.eval x.snd) :=
  foldListPoly_eval Init Step _ x

/-! ### Section 3c: Concrete `PolyClocked` Unary Arithmetic, List, and Word Utilities -/

/-- Unary addition on `(a, b) ↦ natToVal (valToNat a + valToNat b)` (preserving `b` when `b` is
unary). -/
def addUnaryProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  foldListAdditive
    (Init := PolyClocked.id)
    (Step := PolyClocked.mkPair (PolyClocked.const .nil) (PolyClocked.fst.comp PolyClocked.snd))
    2 0 (by
      intro h a env
      simp only [mkPair_eval, const_eval, comp_eval, fst_eval, snd_eval, Val.fst_pair,
        Val.snd_pair, Val.size, pow_zero, mul_one]
      omega)

/-- Evaluation law for `addUnaryProg` on unary inputs. -/
@[simp] theorem addUnaryProg_eval {po : Bool} {O : Val → Bool} (a b : ℕ) :
    (addUnaryProg (po := po) (O := O)).eval (.pair (natToVal a) (natToVal b)) =
      natToVal (a + b) := by
  unfold addUnaryProg
  rw [foldListAdditive_eval]
  simp only [Val.fst_pair, Val.snd_pair, id_eval, mkPair_eval, const_eval, comp_eval,
    fst_eval, snd_eval]
  have hfold : ∀ (m n : ℕ),
      (valToList (natToVal m)).foldl (fun acc _ => Val.pair .nil acc) (natToVal n) =
        natToVal (m + n) := by
    intro m
    induction m with
    | zero => intro n; simp [natToVal, valToList]
    | succ k ih =>
      intro n
      simp only [natToVal, valToList, List.foldl_cons]
      have := ih (n + 1)
      have hadd : k + (n + 1) = k + 1 + n := by omega
      rw [hadd] at this
      exact this
  exact hfold a b

/-- Unary multiplication on `(a, b) ↦ natToVal (valToNat a * valToNat b)`. -/
def mulUnaryProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  foldListAdditive
    (Init := PolyClocked.const .nil)
    (Step := addUnaryProg.comp
      (PolyClocked.mkPair (PolyClocked.snd.comp PolyClocked.snd)
        (PolyClocked.fst.comp PolyClocked.snd)))
    2 1 (by
      intro h a env
      simp only [comp_eval, mkPair_eval, fst_eval, snd_eval, Val.fst_pair, Val.snd_pair, pow_one]
      have hsz : ∀ (l : List Val) (acc : Val),
          (l.foldl (fun u _ => Val.pair .nil u) acc).size = acc.size + 2 * l.length := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons _ tl ih =>
          intro acc
          simp only [List.foldl_cons, List.length_cons, ih, Val.size]
          omega
      unfold addUnaryProg
      rw [foldListAdditive_eval]
      simp only [Val.fst_pair, Val.snd_pair, id_eval, mkPair_eval, const_eval, comp_eval,
        fst_eval, snd_eval, hsz]
      have hlt := valToList_length_lt_size env
      have hmax : env.size ≤ max h.size env.size := le_max_right _ _
      omega)

/-- Evaluation law for `mulUnaryProg` on unary inputs. -/
@[simp] theorem mulUnaryProg_eval {po : Bool} {O : Val → Bool} (a b : ℕ) :
    (mulUnaryProg (po := po) (O := O)).eval (.pair (natToVal a) (natToVal b)) =
      natToVal (a * b) := by
  unfold mulUnaryProg
  rw [foldListAdditive_eval]
  simp only [Val.fst_pair, Val.snd_pair, const_eval, comp_eval, mkPair_eval, fst_eval, snd_eval]
  have hfold : ∀ (m k : ℕ),
      (valToList (natToVal m)).foldl
        (fun acc _ => (addUnaryProg (po := po) (O := O)).eval (.pair (natToVal b) acc))
        (natToVal k) = natToVal (m * b + k) := by
    intro m
    induction m with
    | zero => intro k; simp [natToVal, valToList]
    | succ r ih =>
      intro k
      simp only [natToVal, valToList, List.foldl_cons, addUnaryProg_eval]
      rw [ih (b + k)]
      congr 1; ring
  simpa [natToVal] using hfold a 0

/-- Constant-exponent unary power `a ↦ natToVal (valToNat a ^ d)` in `PolyClocked`. -/
def powConstUnaryProg {po : Bool} {O : Val → Bool} : ℕ → PolyClocked po O
  | 0 => PolyClocked.const (natToVal 1)
  | k + 1 => mulUnaryProg.comp (PolyClocked.mkPair PolyClocked.id (powConstUnaryProg k))

/-- Evaluation law for `powConstUnaryProg`. -/
@[simp] theorem powConstUnaryProg_eval {po : Bool} {O : Val → Bool} (d a : ℕ) :
    (powConstUnaryProg (po := po) (O := O) d).eval (natToVal a) = natToVal (a ^ d) := by
  induction d with
  | zero => simp [powConstUnaryProg]
  | succ k ih =>
    simp only [powConstUnaryProg, comp_eval, mkPair_eval, id_eval, ih, mulUnaryProg_eval]
    rw [Nat.pow_succ']

/-- Unary polynomial evaluator `x ↦ natToVal (c * (x.size + 1) ^ d)` in `PolyClocked`. -/
def polyBoundProg {po : Bool} {O : Val → Bool} (c d : ℕ) : PolyClocked po O :=
  mulUnaryProg.comp (PolyClocked.mkPair (PolyClocked.const (natToVal c))
    ((powConstUnaryProg d).comp (PolyClocked.mkPair (PolyClocked.const .nil) PolyClocked.sizeUnary)))

/-- Evaluation law for `polyBoundProg`. -/
@[simp] theorem polyBoundProg_eval {po : Bool} {O : Val → Bool} (c d : ℕ) (x : Val) :
    (polyBoundProg (po := po) (O := O) c d).eval x = natToVal (c * (x.size + 1) ^ d) := by
  unfold polyBoundProg
  simp only [comp_eval, mkPair_eval, const_eval, sizeUnary_eval]
  change (mulUnaryProg (po := po) (O := O)).eval
    (.pair (natToVal c) ((powConstUnaryProg d).eval (natToVal (x.size + 1)))) = _
  rw [powConstUnaryProg_eval, mulUnaryProg_eval]

/-- List reversal `xs ↦ listToVal (valToList xs).reverse` in `PolyClocked`. -/
def reverseListProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  (foldListAdditive
    (Init := PolyClocked.const .nil)
    (Step := PolyClocked.mkPair PolyClocked.fst (PolyClocked.fst.comp PolyClocked.snd))
    1 1 (by
      intro h a env
      simp only [mkPair_eval, fst_eval, comp_eval, snd_eval, Val.fst_pair, Val.snd_pair,
        Val.size, pow_one, one_mul]
      have hmax : h.size ≤ max h.size env.size := le_max_left _ _
      omega)).comp (PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil))

/-- Evaluation law for `reverseListProg`. -/
@[simp] theorem reverseListProg_eval {po : Bool} {O : Val → Bool} (xs : List Val) :
    (reverseListProg (po := po) (O := O)).eval (listToVal xs) = listToVal xs.reverse := by
  unfold reverseListProg
  simp only [comp_eval, mkPair_eval, id_eval, const_eval, foldListAdditive_eval,
    Val.fst_pair, Val.snd_pair, fst_eval, snd_eval, valToList_listToVal]
  have hfold : ∀ (l acc : List Val),
      l.foldl (fun a h => Val.pair h a) (listToVal acc) = listToVal (l.reverse ++ acc) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact ih (hd :: acc)
  simpa [listToVal] using hfold xs []

/-- Helper for `splitAtProg`: pops `k` elements from `w` onto a reversed prefix, preserving total
structural size `rev.size + rem.size ≤ w.size + 2`. -/
def splitAtRevProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  foldListBounded
    (Init := PolyClocked.mkPair (PolyClocked.const .nil) PolyClocked.id)
    (Step :=
      let rem := PolyClocked.snd.comp (PolyClocked.fst.comp PolyClocked.snd)
      let rev := PolyClocked.fst.comp (PolyClocked.fst.comp PolyClocked.snd)
      PolyClocked.cond (PolyClocked.isPair.comp rem)
        (PolyClocked.mkPair (PolyClocked.mkPair (PolyClocked.fst.comp rem) rev)
          (PolyClocked.snd.comp rem))
        (PolyClocked.fst.comp PolyClocked.snd))
    3 1 (by
      intro x pref _
      have hinv : ∀ (l : List Val) (acc : Val),
          (l.foldl (fun a h =>
            if a.snd.isPair then Val.pair (.pair a.snd.fst a.fst) a.snd.snd else a) acc).size ≤
            acc.size := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons _ tl ih =>
          intro acc
          simp only [List.foldl_cons]
          refine le_trans (ih _) ?_
          cases hrem : acc.snd with
          | nil => simp [Val.isPair]
          | bit _ => simp [Val.isPair]
          | pair u v =>
            cases acc with
            | nil => simp [Val.snd] at hrem
            | bit _ => simp [Val.snd] at hrem
            | pair r rem' =>
              simp only [Val.snd_pair] at hrem; subst hrem
              simp [Val.isPair, Val.size]; omega
      simp only [mkPair_eval, const_eval, id_eval, cond_eval, evalBool, comp_eval, isPair_eval,
        fst_eval, snd_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit]
      have h1 := hinv pref (.pair .nil x.snd)
      have h2 := x.snd_size_le
      simp only [Val.size, pow_one] at h1 ⊢
      omega)

/-- Splits `(natToVal k, listToVal xs)` into `(listToVal (xs.take k), listToVal (xs.drop k))`. -/
def splitAtProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  PolyClocked.mkPair (reverseListProg.comp PolyClocked.fst) PolyClocked.snd |>.comp splitAtRevProg

/-- Evaluation law for `splitAtProg` on `(natToVal k, listToVal xs)`. -/
@[simp] theorem splitAtProg_eval {po : Bool} {O : Val → Bool} (k : ℕ) (xs : List Val) :
    (splitAtProg (po := po) (O := O)).eval (.pair (natToVal k) (listToVal xs)) =
      .pair (listToVal (xs.take k)) (listToVal (xs.drop k)) := by
  unfold splitAtProg splitAtRevProg
  simp only [comp_eval, mkPair_eval, fst_eval, snd_eval, foldListBounded_eval,
    Val.fst_pair, Val.snd_pair, const_eval, id_eval, cond_eval, evalBool, isPair_eval,
    Val.toBool_bit]
  have hstep : ∀ (m : ℕ) (rev rem : List Val),
      (valToList (natToVal m)).foldl
        (fun a _ => if a.snd.isPair then Val.pair (.pair a.snd.fst a.fst) a.snd.snd else a)
        (.pair (listToVal rev) (listToVal rem)) =
      .pair (listToVal ((rem.take m).reverse ++ rev)) (listToVal (rem.drop m)) := by
    intro m
    induction m with
    | zero => intro rev rem; simp [natToVal, valToList]
    | succ r ih =>
      intro rev rem
      simp only [natToVal, valToList, List.foldl_cons]
      cases rem with
      | nil =>
        have hnil := ih rev []
        simpa [listToVal, Val.snd_pair, Val.isPair] using hnil
      | cons hd tl =>
        simp only [listToVal, Val.snd_pair, Val.fst_pair, Val.isPair, ↓reduceIte,
          List.take_succ_cons, List.drop_succ_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        exact ih (hd :: rev) tl
  have h0 := hstep k [] xs
  simp only [List.append_nil, listToVal] at h0
  rw [h0, Val.fst_pair, Val.snd_pair, reverseListProg_eval, List.reverse_reverse]

/-- Specialization of `splitAtProg_eval` to binary words (`wordToVal`). -/
@[simp] theorem splitAtProg_eval_word {po : Bool} {O : Val → Bool} (k : ℕ) (w : Word) :
    (splitAtProg (po := po) (O := O)).eval (.pair (natToVal k) (wordToVal w)) =
      .pair (wordToVal (w.take k)) (wordToVal (w.drop k)) := by
  unfold wordToVal
  rw [splitAtProg_eval, List.map_take, List.map_drop]

/-- Checks whether every bit of a `Val` word is `false`. -/
def allFalseProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  (foldListBounded
    (Init := PolyClocked.const (.bit true))
    (Step := PolyClocked.andB (PolyClocked.fst.comp PolyClocked.snd)
      (PolyClocked.notB PolyClocked.fst))
    1 0 (by
      intro x pref _
      have hsz : ∀ (l : List Val) (acc : Val), acc.size ≤ 1 →
          (l.foldl (fun a h => Val.bit (a.toBool && !h.toBool)) acc).size ≤ 1 := by
        intro l
        induction l with
        | nil => intro acc ha; exact ha
        | cons _ tl ih => intro acc _; exact ih _ (by simp [Val.size])
      simp only [const_eval, andB_eval, notB_eval, evalBool, comp_eval, fst_eval, snd_eval,
        Val.fst_pair, Val.snd_pair, Val.toBool_bit, pow_zero, mul_one]
      exact hsz pref (.bit true) (by simp [Val.size]))).comp
    (PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil))

/-- Evaluation law for `allFalseProg` on `wordToVal w`. -/
@[simp] theorem allFalseProg_eval {po : Bool} {O : Val → Bool} (w : Word) :
    (allFalseProg (po := po) (O := O)).eval (wordToVal w) = .bit (w.all (!·)) := by
  unfold allFalseProg
  simp only [comp_eval, mkPair_eval, id_eval, const_eval, foldListBounded_eval,
    Val.fst_pair, Val.snd_pair, andB_eval, notB_eval, evalBool, fst_eval, snd_eval,
    Val.toBool_bit, wordToVal, valToList_listToVal]
  have hfold : ∀ (l : Word) (b : Bool),
      (l.map Val.bit).foldl (fun a h => Val.bit (a.toBool && !h.toBool)) (.bit b) =
        .bit (b && l.all (!·)) := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons hd tl ih =>
      intro b
      simp only [List.map_cons, List.foldl_cons, Val.toBool_bit, List.all_cons]
      rw [ih (b && !hd)]
      cases b <;> cases hd <;> rfl
  simpa using hfold w true

/-- Unary `≤` comparator on `(natToVal a, natToVal b)`. -/
def leUnaryProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  PolyClocked.fst.comp (foldListBounded
    (Init := PolyClocked.mkPair (PolyClocked.const (.bit true)) PolyClocked.id)
    (Step :=
      let ok := PolyClocked.fst.comp (PolyClocked.fst.comp PolyClocked.snd)
      let rem := PolyClocked.snd.comp (PolyClocked.fst.comp PolyClocked.snd)
      PolyClocked.cond (PolyClocked.isPair.comp rem)
        (PolyClocked.mkPair ok (PolyClocked.snd.comp rem))
        (PolyClocked.mkPair (PolyClocked.const (.bit false)) (PolyClocked.const .nil)))
    3 1 (by
      intro x pref _
      have hinv : ∀ (l : List Val) (acc : Val),
          (l.foldl (fun a _ =>
            if a.snd.isPair then Val.pair a.fst a.snd.snd
            else Val.pair (.bit false) .nil) acc).size ≤ max acc.size 3 := by
        intro l
        induction l with
        | nil => intro acc; exact le_max_left _ _
        | cons _ tl ih =>
          intro acc
          simp only [List.foldl_cons]
          refine le_trans (ih _) ?_
          have hstep : (if acc.snd.isPair then Val.pair acc.fst acc.snd.snd
              else Val.pair (.bit false) .nil).size ≤ max acc.size 3 := by
            cases hrem : acc.snd with
            | nil => simp [Val.isPair, Val.size]
            | bit _ => simp [Val.isPair, Val.size]
            | pair u v =>
              cases acc with
              | nil => simp [Val.snd] at hrem
              | bit _ => simp [Val.snd] at hrem
              | pair r rem' =>
                simp only [Val.snd_pair] at hrem; subst hrem
                simp only [Val.isPair, ↓reduceIte, Val.size]
                have : r.size + v.size + 1 ≤ r.size + (u.size + v.size + 1) + 1 := by omega
                exact le_trans this (le_max_left _ _)
          exact max_le hstep (le_max_right _ _)
      simp only [mkPair_eval, const_eval, id_eval, cond_eval, evalBool, comp_eval, isPair_eval,
        fst_eval, snd_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit, pow_one]
      have h1 := hinv pref (.pair (.bit true) x.snd)
      have h2 := x.snd_size_le
      simp only [Val.size] at h1
      omega))

/-- Evaluation law for `leUnaryProg` on `(natToVal a, natToVal b)`. -/
@[simp] theorem leUnaryProg_eval {po : Bool} {O : Val → Bool} (a b : ℕ) :
    (leUnaryProg (po := po) (O := O)).eval (.pair (natToVal a) (natToVal b)) =
      .bit (decide (a ≤ b)) := by
  unfold leUnaryProg
  simp only [comp_eval, fst_eval, foldListBounded_eval, Val.fst_pair, Val.snd_pair,
    mkPair_eval, const_eval, id_eval, cond_eval, evalBool, isPair_eval, snd_eval, Val.toBool_bit]
  have hfold : ∀ (m n : ℕ) (ok : Bool),
      ((valToList (natToVal m)).foldl
        (fun (acc : Val) _ => if acc.snd.isPair then Val.pair acc.fst acc.snd.snd
          else Val.pair (.bit false) .nil)
        (.pair (.bit ok) (natToVal n))).fst = .bit (ok && decide (m ≤ n)) := by
    intro m
    induction m with
    | zero => intro n ok; simp [natToVal, valToList]
    | succ r ih =>
      intro n ok
      simp only [natToVal, valToList, List.foldl_cons, Val.snd_pair, Val.fst_pair]
      cases n with
      | zero =>
        change ((valToList (natToVal r)).foldl
          (fun (acc : Val) _ => if acc.snd.isPair then Val.pair acc.fst acc.snd.snd
            else Val.pair (.bit false) .nil)
          (.pair (.bit false) (natToVal 0))).fst = .bit (ok && decide (r + 1 ≤ 0))
        rw [ih 0 false]
        simp
      | succ k =>
        change ((valToList (natToVal r)).foldl
          (fun (acc : Val) _ => if acc.snd.isPair then Val.pair acc.fst acc.snd.snd
            else Val.pair (.bit false) .nil)
          (.pair (.bit ok) (natToVal k))).fst = .bit (ok && decide (r + 1 ≤ k + 1))
        rw [ih k ok]
        have hiff : decide (r ≤ k) = decide (r + 1 ≤ k + 1) := by
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
        rw [hiff]
  simpa using hfold a b true

/-- Unary `div 2` and `mod 2` computer: `natToVal n ↦ (natToVal (n / 2), .bit (n % 2 == 1))`. -/
def divMod2UnaryProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  (foldListAdditive
    (Init := PolyClocked.mkPair (PolyClocked.const .nil) (PolyClocked.const (.bit false)))
    (Step :=
      let q := PolyClocked.fst.comp (PolyClocked.fst.comp PolyClocked.snd)
      let p := PolyClocked.snd.comp (PolyClocked.fst.comp PolyClocked.snd)
      PolyClocked.cond p
        (PolyClocked.mkPair (PolyClocked.mkPair (PolyClocked.const .nil) q)
          (PolyClocked.const (.bit false)))
        (PolyClocked.mkPair q (PolyClocked.const (.bit true))))
    4 0 (by
      intro h a env
      simp only [cond_eval, evalBool, mkPair_eval, const_eval, comp_eval, fst_eval, snd_eval,
        Val.fst_pair, Val.snd_pair, pow_zero, mul_one]
      have hfst := a.fst_size_le
      split_ifs <;> (simp only [Val.size]; omega))).comp
    (PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil))

/-- Evaluation law for `divMod2UnaryProg` on `natToVal n`. -/
@[simp] theorem divMod2UnaryProg_eval {po : Bool} {O : Val → Bool} (n : ℕ) :
    (divMod2UnaryProg (po := po) (O := O)).eval (natToVal n) =
      .pair (natToVal (n / 2)) (.bit (decide (n % 2 = 1))) := by
  unfold divMod2UnaryProg
  simp only [comp_eval, mkPair_eval, id_eval, const_eval, foldListAdditive_eval,
    Val.fst_pair, Val.snd_pair, cond_eval, evalBool, fst_eval, snd_eval]
  have hfold : ∀ (m q : ℕ) (p : Bool),
      (valToList (natToVal m)).foldl
        (fun a _ => if a.snd.toBool then Val.pair (.pair .nil a.fst) (.bit false)
          else Val.pair a.fst (.bit true))
        (.pair (natToVal q) (.bit p)) =
      .pair (natToVal ((m + 2 * q + p.toNat) / 2))
        (.bit (decide ((m + 2 * q + p.toNat) % 2 = 1))) := by
    intro m
    induction m with
    | zero =>
      intro q p
      cases p <;> simp [natToVal, valToList, Nat.add_div, Nat.add_mod]
    | succ r ih =>
      intro q p
      simp only [natToVal, valToList, List.foldl_cons, Val.snd_pair, Val.fst_pair, Val.toBool_bit]
      cases p with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih q true]
        congr 2 <;> simp <;> omega
      | true =>
        simp only [↓reduceIte]
        change (valToList (natToVal r)).foldl _ (Val.pair (natToVal (q + 1)) (.bit false)) = _
        rw [ih (q + 1) false]
        congr 2 <;> simp <;> omega
  simpa [natToVal] using hfold n 0 false

end PolyClocked

/-! ## Section 4: Fixed-Length Witness Space (`allWords`) and Concrete Base Classes -/

/-- Canonical enumeration of all `2 ^ n` binary words of length `n`. -/
def allWords : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

/-- Exact cardinality: `(allWords n).length = 2 ^ n`. -/
@[simp] theorem allWords_length (n : ℕ) : (allWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [allWords, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Membership characterization: `w ∈ allWords n ↔ w.length = n`. -/
theorem mem_allWords {n : ℕ} {w : Word} : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [allWords]
  | succ k ih =>
    simp only [allWords, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · simp [ih.mp hu]
      · simp [ih.mp hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons b t =>
        have ht : t.length = k := by simpa using hw
        cases b
        · exact Or.inl ⟨t, ih.mpr ht, rfl⟩
        · exact Or.inr ⟨t, ih.mpr ht, rfl⟩

/-- Every element of `allWords n` has exact length `n`. -/
theorem length_of_mem_allWords {n : ℕ} {w : Word} (h : w ∈ allWords n) : w.length = n :=
  mem_allWords.mp h

/-- Exact flatMap decomposition `allWords (a + b) = (allWords a).flatMap (fun u => (allWords b).map (u ++ ·))`. -/
theorem allWords_add (a b : ℕ) :
    allWords (a + b) = (allWords a).flatMap (fun u => (allWords b).map (u ++ ·)) := by
  induction a with
  | zero =>
    simp [allWords]
  | succ k ih =>
    have hsucc : k + 1 + b = (k + b) + 1 := by omega
    rw [hsucc, allWords, ih]
    simp only [allWords, List.flatMap_append, List.flatMap_map, List.map_flatMap, List.map_map]
    rfl

/-- Helper: integer sum over a `flatMap`. -/
theorem sum_map_flatMap_int {α β : Type} (xs : List α) (f : α → List β) (g : β → ℤ) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => simp
  | cons h t ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- Helper: pulling a constant left factor out of an integer list sum. -/
theorem sum_map_const_mul_int {α : Type} (c : ℤ) (xs : List α) (g : α → ℤ) :
    (xs.map (fun x => c * g x)).sum = c * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Helper: pulling a constant right factor out of an integer list sum. -/
theorem sum_map_mul_const_int {α : Type} (xs : List α) (f : α → ℤ) (c : ℤ) :
    (xs.map (fun x => f x * c)).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons h t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

/-- Exact sum-product factorization over `allWords (a + b)`. -/
theorem sum_allWords_add (a b : ℕ) (f g : Word → ℤ) :
    ((allWords (a + b)).map (fun w => f (w.take a) * g (w.drop a))).sum =
      ((allWords a).map f).sum * ((allWords b).map g).sum := by
  rw [allWords_add, sum_map_flatMap_int]
  have hcongr : (allWords a).map (fun u => (((allWords b).map (u ++ ·)).map
      (fun w => f (w.take a) * g (w.drop a))).sum) =
      (allWords a).map (fun u => f u * ((allWords b).map g).sum) := by
    apply List.map_congr_left
    intro u hu
    have hulen : u.length = a := length_of_mem_allWords hu
    rw [List.map_map]
    have hinner : ((allWords b).map ((fun w => f (w.take a) * g (w.drop a)) ∘ (u ++ ·))) =
        (allWords b).map (fun v => f u * g v) := by
      apply List.map_congr_left
      intro v _
      simp [Function.comp, List.take_left' hulen, List.drop_left' hulen]
    rw [hinner, sum_map_const_mul_int]
  rw [hcongr, sum_map_mul_const_int]

/-- Splitting a word into `m` consecutive chunks of length `R`. -/
def chunks : ℕ → ℕ → Word → List Word
  | 0, _, _ => []
  | m + 1, R, w => w.take R :: chunks m R (w.drop R)

/-- Exact iterated product-sum identity over `allWords (m * R)`: the sum of products over `m`
independent `R`-bit witness chunks equals the product of the `m` individual chunk sums. -/
theorem sum_allWords_mul (R : ℕ) (fs : List (Word → ℤ)) :
    ((allWords (fs.length * R)).map
      (fun w => (List.zipWith (fun f u => f u) fs (chunks fs.length R w)).prod)).sum =
      (fs.map (fun f => ((allWords R).map f).sum)).prod := by
  induction fs with
  | nil =>
    simp [allWords, chunks]
  | cons f₀ rest ih =>
    have hlen : (f₀ :: rest).length * R = R + rest.length * R := by
      simp only [List.length_cons, Nat.succ_mul]; omega
    rw [hlen]
    have hrew : ((allWords (R + rest.length * R)).map
        (fun w => (List.zipWith (fun f u => f u) (f₀ :: rest)
          (chunks (f₀ :: rest).length R w)).prod)) =
        ((allWords (R + rest.length * R)).map
          (fun w => f₀ (w.take R) *
            (List.zipWith (fun f u => f u) rest (chunks rest.length R (w.drop R))).prod)) := by
      apply List.map_congr_left
      intro w _
      simp [chunks, List.zipWith_cons_cons, List.prod_cons]
    rw [hrew, sum_allWords_add R (rest.length * R) f₀
      (fun v => (List.zipWith (fun f u => f u) rest (chunks rest.length R v)).prod), ih]
    simp

/-- Helper: integer sum over `allWords k` of an indicator that selects ONLY `List.replicate k false`
with value `c` (and `0` elsewhere) equals `c`. -/
theorem sum_allWords_only_false (k : ℕ) (c : ℤ) :
    ((allWords k).map (fun w => if w.all (!·) then c else 0)).sum = c := by
  induction k with
  | zero => simp [allWords]
  | succ r ih =>
    simp only [allWords, List.map_append, List.sum_append, List.map_map]
    have htrue : ((allWords r).map
        ((fun w => if w.all (!·) then c else 0) ∘ (true :: ·))).sum = 0 := by
      have hzero : ∀ (l : List Word), (l.map (fun _ => (0 : ℤ))).sum = 0 := by
        intro l; induction l with | nil => rfl | cons _ _ ih0 => simp [ih0]
      have hz : ((allWords r).map
          ((fun w => if w.all (!·) then c else 0) ∘ (true :: ·))) =
          (allWords r).map (fun _ => (0 : ℤ)) := by
        apply List.map_congr_left; intro w _; simp [Function.comp]
      rw [hz, hzero]
    have hfalse : ((allWords r).map
        ((fun w => if w.all (!·) then c else 0) ∘ (false :: ·))) =
        (allWords r).map (fun w => if w.all (!·) then c else 0) := by
      apply List.map_congr_left
      intro w _
      simp [Function.comp]
    rw [hfalse, htrue, ih, add_zero]

/-- Concrete deterministic polynomial-time class `P` (relativized when `po = false`). -/
def InPRel (po : Bool) (O : Val → Bool) (L : Val → Bool) : Prop :=
  ∃ P : PolyClocked po O, ∀ x : Val, P.evalBool x = L x

/-- Unrelativized concrete deterministic polynomial time `P`. -/
def InP (L : Val → Bool) : Prop := InPRel true (fun _ => false) L

/-- Polynomial-time computable function (relativized when `po = false`). -/
def PolyFnRel (po : Bool) (O : Val → Bool) (f : Val → Val) : Prop :=
  ∃ P : PolyClocked po O, ∀ x : Val, P.eval x = f x

/-- Unrelativized polynomial-time computable function `FP`. -/
def PolyFn (f : Val → Val) : Prop := PolyFnRel true (fun _ => false) f

/-- Polynomial-time many-one reducibility `L ≤_m^p A` (relativized when `po = false`). -/
def PolyReducesRel (po : Bool) (O : Val → Bool) (L A : Val → Bool) : Prop :=
  ∃ P : PolyClocked po O, ∀ x : Val, L x = A (P.eval x)

/-- Unrelativized polynomial-time many-one reducibility `L ≤_m^p A`. -/
def PolyReduces (L A : Val → Bool) : Prop := PolyReducesRel true (fun _ => false) L A

/-- Concrete nondeterministic polynomial-time verifier with polynomial witness bit-length
`cr * (x.size + 1) ^ dr`. -/
structure NPVerifier (po : Bool) (O : Val → Bool) where
  -- Deterministic clocked polynomial-time verifier on `(x, wordToVal w)`.
  ver : PolyClocked po O
  -- Multiplicative constant of witness length bound.
  cr : ℕ
  -- Degree of witness length bound.
  dr : ℕ

/-- Polynomial witness bit-length of an `NPVerifier` on input `x`. -/
def NPVerifier.witLen {po : Bool} {O : Val → Bool} (V : NPVerifier po O) (x : Val) : ℕ :=
  V.cr * (x.size + 1) ^ V.dr

/-- Concrete nondeterministic polynomial time `NP` (relativized when `po = false`). -/
def InNPRel (po : Bool) (O : Val → Bool) (L : Val → Bool) : Prop :=
  ∃ V : NPVerifier po O, ∀ x : Val,
    L x = true ↔ ∃ w : Word, w.length = V.witLen x ∧ V.ver.evalBool (.pair x (wordToVal w)) = true

/-- Unrelativized concrete nondeterministic polynomial time `NP`. -/
def InNP (L : Val → Bool) : Prop := InNPRel true (fun _ => false) L

/-- Concrete `co-NP` (relativized when `po = false`). -/
def InCoNPRel (po : Bool) (O : Val → Bool) (L : Val → Bool) : Prop :=
  InNPRel po O (fun x => !L x)

/-- Unrelativized concrete `co-NP`. -/
def InCoNP (L : Val → Bool) : Prop := InCoNPRel true (fun _ => false) L

/-- Tagged disjoint union of two languages on `Val`: `(.bit false, x) ↦ A x`,
`(.bit true, x) ↦ B x`. -/
def taggedUnion (A B : Val → Bool) (p : Val) : Bool :=
  if p.fst.toBool then B p.snd else A p.snd

/-- `P ⊆ NP` (uniformly for pure and relativized machines). -/
theorem inPRel_subset_inNPRel {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InPRel po O L) : InNPRel po O L := by
  obtain ⟨P, hP⟩ := hL
  refine ⟨⟨P.comp PolyClocked.fst, 0, 0⟩, fun x => ?_⟩
  simp only [NPVerifier.witLen, zero_mul, PolyClocked.evalBool, PolyClocked.comp_eval,
    PolyClocked.fst_eval, Val.fst_pair]
  have hx : (P.eval x).toBool = L x := hP x
  rw [hx]
  exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- Unrelativized `InP ⊆ InNP`. -/
theorem inP_subset_inNP {L : Val → Bool} (hL : InP L) : InNP L :=
  inPRel_subset_inNPRel hL

/-- `P` is downward closed under `≤_m^p`. -/
theorem inPRel_of_polyReducesRel {po : Bool} {O : Val → Bool} {L A : Val → Bool}
    (hRed : PolyReducesRel po O L A) (hA : InPRel po O A) : InPRel po O L := by
  obtain ⟨F, hF⟩ := hRed
  obtain ⟨P, hP⟩ := hA
  refine ⟨P.comp F, fun x => ?_⟩
  simp only [PolyClocked.evalBool, PolyClocked.comp_eval]
  rw [show (P.eval (F.eval x)).toBool = A (F.eval x) from hP (F.eval x), ← hF x]

/-! ## Section 5: Probabilistic Polynomial Time (`InPP`) and `GapP` (`InGapP`) -/

/-- Concrete probabilistic polynomial-time machine using `cr * (x.size + 1) ^ dr` fair coin flips. -/
structure PPMachine (po : Bool) (O : Val → Bool) where
  -- Concrete clocked polynomial-time verifier on `(x, wordToVal w)`.
  ver : PolyClocked po O
  -- Multiplicative constant of coin-flip length.
  cr : ℕ
  -- Degree of coin-flip length.
  dr : ℕ

/-- Polynomial coin-flip bit length of a `PPMachine` on input `x`. -/
def PPMachine.witLen {po : Bool} {O : Val → Bool} (M : PPMachine po O) (x : Val) : ℕ :=
  M.cr * (x.size + 1) ^ M.dr

/-- Exact number of accepting coin-flip witnesses for `M` on input `x`. -/
noncomputable def PPMachine.accCount {po : Bool} {O : Val → Bool} (M : PPMachine po O) (x : Val) : ℕ :=
  ((allWords (M.witLen x)).filter (fun w => M.ver.evalBool (.pair x (wordToVal w)))).length

/-- Exact signed-sum identity for `PPMachine`: `2 * #acc - 2^r = ∑_w (±1)`. -/
theorem PPMachine.sign_sum {po : Bool} {O : Val → Bool} (M : PPMachine po O) (x : Val) :
    (2 * M.accCount x : ℤ) - (2 ^ M.witLen x : ℤ) =
      ((allWords (M.witLen x)).map
        (fun w => if M.ver.evalBool (.pair x (wordToVal w)) then (1 : ℤ) else -1)).sum := by
  have hgen : ∀ (l : List Word) (p : Word → Bool),
      (2 * (l.filter p).length : ℤ) - (l.length : ℤ) =
        (l.map (fun w => if p w then (1 : ℤ) else -1)).sum := by
    intro l p
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.filter_cons, List.length_cons, List.map_cons, List.sum_cons]
      cases p hd <;> (simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]; omega)
  have h := hgen (allWords (M.witLen x)) (fun w => M.ver.evalBool (.pair x (wordToVal w)))
  rw [allWords_length] at h
  exact h

/-- Concrete probabilistic polynomial time `PP` via strict majority `2 * #acc > 2 ^ r(x)`. -/
def InPPRel (po : Bool) (O : Val → Bool) (L : Val → Bool) : Prop :=
  ∃ M : PPMachine po O, ∀ x : Val, L x = true ↔ 2 ^ M.witLen x < 2 * M.accCount x

/-- Unrelativized concrete probabilistic polynomial time `PP`. -/
def InPP (L : Val → Bool) : Prop := InPPRel true (fun _ => false) L

/-- Three-way computation path outcome of a `GapP` machine (`accept = +1`, `reject = -1`,
`inactive = 0`). -/
inductive BranchOutcome : Type
  -- Accepting computation leaf (`+1`).
  | accept : BranchOutcome
  -- Rejecting computation leaf (`-1`).
  | reject : BranchOutcome
  -- Inactive / pruned padding branch (`0`).
  | inactive : BranchOutcome
  deriving DecidableEq, Repr

namespace BranchOutcome

/-- Signed integer contribution of a `BranchOutcome`. -/
def toInt : BranchOutcome → ℤ
  | .accept => 1
  | .reject => -1
  | .inactive => 0

/-- Negation swaps `accept ↔ reject` and fixes `inactive`. -/
def neg : BranchOutcome → BranchOutcome
  | .accept => .reject
  | .reject => .accept
  | .inactive => .inactive

/-- Sign multiplication on `BranchOutcome`. -/
def mul : BranchOutcome → BranchOutcome → BranchOutcome
  | .accept, y => y
  | .reject, y => y.neg
  | .inactive, _ => .inactive

/-- `toInt` respects negation. -/
@[simp] theorem toInt_neg (a : BranchOutcome) : a.neg.toInt = -a.toInt := by
  cases a <;> rfl

/-- `toInt` respects multiplication. -/
@[simp] theorem toInt_mul (a b : BranchOutcome) : (a.mul b).toInt = a.toInt * b.toInt := by
  cases a <;> cases b <;> rfl

end BranchOutcome

/-- Canonical encoding of `BranchOutcome` into `Val` (`accept ↦ bit true`, `reject ↦ bit false`,
`inactive ↦ nil`). -/
def outcomeToVal : BranchOutcome → Val
  | .accept => .bit true
  | .reject => .bit false
  | .inactive => .nil

/-- Decoder from `Val` to `BranchOutcome`. -/
def valToOutcome : Val → BranchOutcome
  | .bit true => .accept
  | .bit false => .reject
  | _ => .inactive

/-- Round-trip law: `valToOutcome (outcomeToVal o) = o`. -/
@[simp] theorem valToOutcome_outcomeToVal (o : BranchOutcome) :
    valToOutcome (outcomeToVal o) = o := by
  cases o <;> rfl

/-- `PolyClocked` negation on encoded `BranchOutcome`. -/
def negOutcomeProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  PolyClocked.cond (PolyClocked.eqVal PolyClocked.id (PolyClocked.const (.bit true)))
    (PolyClocked.const (.bit false))
    (PolyClocked.cond (PolyClocked.eqVal PolyClocked.id (PolyClocked.const (.bit false)))
      (PolyClocked.const (.bit true)) (PolyClocked.const .nil))

/-- Evaluation law for `negOutcomeProg`. -/
@[simp] theorem negOutcomeProg_eval {po : Bool} {O : Val → Bool} (v : Val) :
    valToOutcome ((negOutcomeProg (po := po) (O := O)).eval v) = (valToOutcome v).neg := by
  unfold negOutcomeProg
  simp only [PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.eqVal_eval,
    PolyClocked.id_eval, PolyClocked.const_eval, Val.toBool_bit]
  cases v with
  | nil => rfl
  | bit b => cases b <;> rfl
  | pair _ _ => rfl

/-- `PolyClocked` multiplication on encoded pairs `(a, b)` of `BranchOutcome`. -/
def mulOutcomeProg {po : Bool} {O : Val → Bool} : PolyClocked po O :=
  PolyClocked.cond (PolyClocked.eqVal PolyClocked.fst (PolyClocked.const (.bit true)))
    (PolyClocked.cond (PolyClocked.eqVal PolyClocked.snd (PolyClocked.const (.bit true)))
      (PolyClocked.const (.bit true))
      (PolyClocked.cond (PolyClocked.eqVal PolyClocked.snd (PolyClocked.const (.bit false)))
        (PolyClocked.const (.bit false)) (PolyClocked.const .nil)))
    (PolyClocked.cond (PolyClocked.eqVal PolyClocked.fst (PolyClocked.const (.bit false)))
      (negOutcomeProg.comp PolyClocked.snd)
      (PolyClocked.const .nil))

/-- Evaluation law for `mulOutcomeProg`. -/
@[simp] theorem mulOutcomeProg_eval {po : Bool} {O : Val → Bool} (a b : Val) :
    valToOutcome ((mulOutcomeProg (po := po) (O := O)).eval (.pair a b)) =
      (valToOutcome a).mul (valToOutcome b) := by
  unfold mulOutcomeProg
  simp only [PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.eqVal_eval,
    PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.const_eval, PolyClocked.comp_eval,
    Val.fst_pair, Val.snd_pair, Val.toBool_bit]
  cases a with
  | nil => rfl
  | pair _ _ => rfl
  | bit ba =>
    cases ba with
    | false =>
      simp only [decide_eq_true_eq, reduceCtorEq, Bool.false_eq_true, ↓reduceIte,
        Val.bit.injEq, negOutcomeProg_eval]
      rfl
    | true =>
      cases b with
      | nil => rfl
      | pair _ _ => rfl
      | bit bb => cases bb <;> rfl

/-- Output size of `mulOutcomeProg` is always `1`. -/
theorem mulOutcomeProg_size {po : Bool} {O : Val → Bool} (v : Val) :
    ((mulOutcomeProg (po := po) (O := O)).eval v).size = 1 := by
  unfold mulOutcomeProg negOutcomeProg
  simp only [PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.eqVal_eval,
    PolyClocked.fst_eval, PolyClocked.snd_eval, PolyClocked.const_eval, PolyClocked.comp_eval,
    PolyClocked.id_eval, Val.toBool_bit]
  split_ifs <;> rfl

/-- Concrete `GapP` machine producing `#acc(x) - #rej(x) ∈ ℤ` over `2 ^ (cr * (x.size + 1) ^ dr)`
paths with `PolyClocked` 3-outcome verifier. -/
structure GapMachine (po : Bool) (O : Val → Bool) where
  -- Concrete clocked polynomial-time 3-outcome verifier on `(x, wordToVal w)`.
  ver : PolyClocked po O
  -- Multiplicative constant of witness length.
  cr : ℕ
  -- Degree of witness length.
  dr : ℕ

/-- Polynomial witness length of a `GapMachine`. -/
def GapMachine.witLen {po : Bool} {O : Val → Bool} (G : GapMachine po O) (x : Val) : ℕ :=
  G.cr * (x.size + 1) ^ G.dr

/-- Decoded `BranchOutcome` of `G` on input `x` and witness `w`. -/
noncomputable def GapMachine.evalOutcome {po : Bool} {O : Val → Bool} (G : GapMachine po O)
    (x : Val) (w : Word) : BranchOutcome :=
  valToOutcome (G.ver.eval (.pair x (wordToVal w)))

/-- Exact number of accepting witnesses of `G` on `x`. -/
noncomputable def GapMachine.accCount {po : Bool} {O : Val → Bool} (G : GapMachine po O) (x : Val) : ℕ :=
  ((allWords (G.witLen x)).filter (fun w => decide (G.evalOutcome x w = .accept))).length

/-- Exact number of rejecting witnesses of `G` on `x`. -/
noncomputable def GapMachine.rejCount {po : Bool} {O : Val → Bool} (G : GapMachine po O) (x : Val) : ℕ :=
  ((allWords (G.witLen x)).filter (fun w => decide (G.evalOutcome x w = .reject))).length

/-- Exact gap `gap(G, x) = #acc(G, x) - #rej(G, x) ∈ ℤ`. -/
noncomputable def GapMachine.gap {po : Bool} {O : Val → Bool} (G : GapMachine po O) (x : Val) : ℤ :=
  (G.accCount x : ℤ) - (G.rejCount x : ℤ)

/-- Exact signed-sum characterization of `GapMachine.gap`. -/
theorem GapMachine.gap_eq_sum_sign {po : Bool} {O : Val → Bool} (G : GapMachine po O) (x : Val) :
    G.gap x = ((allWords (G.witLen x)).map (fun w => (G.evalOutcome x w).toInt)).sum := by
  have hgen : ∀ (l : List Word) (f : Word → BranchOutcome),
      ((l.filter (fun w => decide (f w = .accept))).length : ℤ) -
      ((l.filter (fun w => decide (f w = .reject))).length : ℤ) =
        (l.map (fun w => (f w).toInt)).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hf : f hd with
      | accept =>
        simp only [decide_eq_true_eq, reduceCtorEq, ↓reduceIte, Bool.false_eq_true,
          List.length_cons]; change _ = (1 : ℤ) + _; omega
      | reject =>
        simp only [decide_eq_true_eq, reduceCtorEq, ↓reduceIte, Bool.false_eq_true,
          List.length_cons]; change _ = (-1 : ℤ) + _; omega
      | inactive =>
        simp only [decide_eq_true_eq, reduceCtorEq, ↓reduceIte, Bool.false_eq_true]
        change _ = (0 : ℤ) + _; omega
  exact hgen (allWords (G.witLen x)) (G.evalOutcome x)

/-- Concrete `GapP` class (relativized when `po = false`). -/
def InGapPRel (po : Bool) (O : Val → Bool) (g : Val → ℤ) : Prop :=
  ∃ G : GapMachine po O, ∀ x : Val, G.gap x = g x

/-- Unrelativized concrete `GapP`. -/
def InGapP (g : Val → ℤ) : Prop := InGapPRel true (fun _ => false) g

/-- Negated `GapMachine` swapping `accept ↔ reject`. -/
def negGapMachine {po : Bool} {O : Val → Bool} (G : GapMachine po O) : GapMachine po O where
  ver := negOutcomeProg.comp G.ver
  cr := G.cr
  dr := G.dr

/-- Negating a `GapMachine` negates its gap pointwise. -/
theorem negGapMachine_gap {po : Bool} {O : Val → Bool} (G : GapMachine po O) (x : Val) :
    (negGapMachine G).gap x = -G.gap x := by
  rw [GapMachine.gap_eq_sum_sign, GapMachine.gap_eq_sum_sign]
  have hneg : ∀ (l : List Word),
      (l.map (fun w => ((negGapMachine G).evalOutcome x w).toInt)).sum =
      -(l.map (fun w => (G.evalOutcome x w).toInt)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hhd : ((negGapMachine G).evalOutcome x hd).toInt = -(G.evalOutcome x hd).toInt := by
        simp [GapMachine.evalOutcome, negGapMachine]
      rw [hhd]; ring
  exact hneg (allWords (G.witLen x))

/-- `GapP` is closed under integer negation. -/
theorem inGapPRel_neg {po : Bool} {O : Val → Bool} {g : Val → ℤ}
    (hg : InGapPRel po O g) : InGapPRel po O (fun x => -g x) := by
  obtain ⟨G, hG⟩ := hg
  exact ⟨negGapMachine G, fun x => by rw [negGapMachine_gap, hG x]⟩

/-! ## Section 6: Zero-Free Gap Normalization (`inPP_iff_nonzero_gapP`) -/

/-- `PolyClocked` verifier implementing the 1-bit 50/50 split of inactive `GapMachine` paths. -/
private def gapToPPVer {po : Bool} {O : Val → Bool} (G : GapMachine po O) : PolyClocked po O :=
  let splitP := PolyClocked.splitAtProg.comp
    (PolyClocked.mkPair ((PolyClocked.polyBoundProg G.cr G.dr).comp PolyClocked.fst) PolyClocked.snd)
  let outP := G.ver.comp (PolyClocked.mkPair PolyClocked.fst (PolyClocked.fst.comp splitP))
  let bitB := PolyClocked.fst.comp (PolyClocked.snd.comp splitP)
  PolyClocked.cond (PolyClocked.eqVal outP (PolyClocked.const (.bit true)))
    (PolyClocked.const (.bit true))
    (PolyClocked.cond (PolyClocked.eqVal outP (PolyClocked.const (.bit false)))
      (PolyClocked.const (.bit false))
      (PolyClocked.notB bitB))

/-- Pointwise evaluation of `gapToPPVer` on `(x, w ++ b :: pad)` with `w.length = G.witLen x`. -/
private theorem gapToPPVer_eval {po : Bool} {O : Val → Bool} (G : GapMachine po O)
    (x : Val) (w pad : Word) (b : Bool) (hw : w.length = G.witLen x) :
    (gapToPPVer G).evalBool (.pair x (wordToVal (w ++ b :: pad))) =
      match G.evalOutcome x w with
      | .accept => true
      | .reject => false
      | .inactive => !b := by
  have ht : (w ++ b :: pad).take (G.cr * (x.size + 1) ^ G.dr) = w := List.take_left' hw
  have hd : (w ++ b :: pad).drop (G.cr * (x.size + 1) ^ G.dr) = b :: pad := List.drop_left' hw
  unfold gapToPPVer PolyClocked.evalBool GapMachine.evalOutcome
  simp only [PolyClocked.cond_eval, PolyClocked.eqVal_eval, PolyClocked.const_eval,
    PolyClocked.notB_eval, PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval,
    PolyClocked.snd_eval, PolyClocked.polyBoundProg_eval, Val.fst_pair, Val.snd_pair,
    PolyClocked.splitAtProg_eval_word, ht, hd, Val.toBool_bit, PolyClocked.evalBool]
  have hhead : (wordToVal (b :: pad)).fst = .bit b := rfl
  rw [hhead, Val.toBool_bit]
  cases G.ver.eval (.pair x (wordToVal w)) with
  | nil => simp [valToOutcome]
  | pair _ _ => simp [valToOutcome]
  | bit bv => cases bv <;> simp [valToOutcome]

/-- Any language separated by strict positivity of a `GapP` function lies in `PP` (via a 1-bit
50/50 split of inactive branches). -/
theorem inPPRel_of_gapPRel {po : Bool} {O : Val → Bool} {L : Val → Bool} {g : Val → ℤ}
    (hg : InGapPRel po O g) (hL : ∀ x : Val, L x = true ↔ 0 < g x) :
    InPPRel po O L := by
  obtain ⟨G, hG⟩ := hg
  let M : PPMachine po O := ⟨gapToPPVer G, G.cr + 1, G.dr⟩
  refine ⟨M, fun x => ?_⟩
  have hlen : M.witLen x = G.witLen x + (x.size + 1) ^ G.dr := by
    simp only [M, PPMachine.witLen, GapMachine.witLen, Nat.add_mul, one_mul]
  have hpos : 1 ≤ (x.size + 1) ^ G.dr := Nat.one_le_pow G.dr (x.size + 1) (by omega)
  let k := (x.size + 1) ^ G.dr - 1
  have hk : (x.size + 1) ^ G.dr = 1 + k := by omega
  have hconst : ∀ (c : ℤ) (l : List Word), (l.map (fun _ => c)).sum = (l.length : ℤ) * c := by
    intro c l; induction l with
    | nil => simp
    | cons _ tl ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring
  have hsum : (2 * M.accCount x : ℤ) - (2 ^ M.witLen x : ℤ) =
      (2 ^ (1 + k) : ℤ) * G.gap x := by
    rw [M.sign_sum, hlen, hk, allWords_add, sum_map_flatMap_int, G.gap_eq_sum_sign]
    have hinner : ∀ w ∈ allWords (G.witLen x),
        (((allWords (1 + k)).map (w ++ ·)).map
          (fun w' => if M.ver.evalBool (.pair x (wordToVal w')) then (1 : ℤ) else -1)).sum =
        (2 ^ (1 + k) : ℤ) * (G.evalOutcome x w).toInt := by
      intro w hw
      have hwlen : w.length = G.witLen x := length_of_mem_allWords hw
      rw [List.map_map]
      have hrew : (allWords (1 + k)).map
          ((fun w' => if M.ver.evalBool (.pair x (wordToVal w')) then (1 : ℤ) else -1) ∘
            (w ++ ·)) =
          (allWords (1 + k)).map (fun u =>
            match G.evalOutcome x w with
            | .accept => (1 : ℤ)
            | .reject => -1
            | .inactive => if u.headD false then -1 else 1) := by
        apply List.map_congr_left
        intro u hu
        have hulen : u.length = 1 + k := length_of_mem_allWords hu
        cases u with
        | nil => simp only [List.length_nil] at hulen; omega
        | cons b pad =>
          simp only [Function.comp, M, gapToPPVer_eval G x w pad b hwlen, List.headD_cons]
          cases G.evalOutcome x w <;> (try cases b) <;> rfl
      rw [hrew]
      cases G.evalOutcome x w with
      | accept => rw [hconst 1, allWords_length]; simp [BranchOutcome.toInt]
      | reject => rw [hconst (-1), allWords_length]; simp [BranchOutcome.toInt]
      | inactive =>
        simp only [BranchOutcome.toInt, mul_zero]
        have h1k : 1 + k = k + 1 := by omega
        rw [h1k, allWords, List.map_append, List.sum_append, List.map_map, List.map_map]
        have hf : (allWords k).map ((fun u : Word => if u.headD false then (-1 : ℤ) else 1) ∘
            (false :: ·)) = (allWords k).map (fun _ => (1 : ℤ)) :=
          List.map_congr_left (fun _ _ => rfl)
        have ht : (allWords k).map ((fun u : Word => if u.headD false then (-1 : ℤ) else 1) ∘
            (true :: ·)) = (allWords k).map (fun _ => (-1 : ℤ)) :=
          List.map_congr_left (fun _ _ => rfl)
        rw [hf, ht, hconst 1, hconst (-1)]; ring
    rw [List.map_congr_left hinner, sum_map_const_mul_int]
  rw [hL x, ← hG x]
  have h2pos : (0 : ℤ) < 2 ^ (1 + k) := by positivity
  have hint : 2 ^ M.witLen x < 2 * M.accCount x ↔ (0 : ℤ) < (2 * M.accCount x : ℤ) - (2 ^ M.witLen x : ℤ) := by
    constructor
    · intro hlt; have : (2 ^ M.witLen x : ℤ) < (2 * M.accCount x : ℤ) := by exact_mod_cast hlt
      omega
    · intro hlt; have : (2 ^ M.witLen x : ℤ) < (2 * M.accCount x : ℤ) := by omega
      exact_mod_cast this
  rw [hint, hsum]
  constructor
  · intro hgpos; exact mul_pos h2pos hgpos
  · intro hmul
    by_contra hle
    have hnonpos : (2 ^ (1 + k) : ℤ) * G.gap x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt h2pos) (by omega)
    omega

/-- `PolyClocked` verifier turning a `PPMachine` into a strictly odd `GapMachine` with exact gap
`4 * #acc(M, x) - 2 ^ (r(x) + 1) - 1`. -/
private def ppToOddGapVer {po : Bool} {O : Val → Bool} (M : PPMachine po O) : PolyClocked po O :=
  let b1P := PolyClocked.fst.comp PolyClocked.snd
  let afterB1 := PolyClocked.snd.comp PolyClocked.snd
  let b2P := PolyClocked.fst.comp afterB1
  let afterB2 := PolyClocked.snd.comp afterB1
  let splitW := PolyClocked.splitAtProg.comp
    (PolyClocked.mkPair ((PolyClocked.polyBoundProg M.cr M.dr).comp PolyClocked.fst) afterB2)
  let wP := PolyClocked.fst.comp splitW
  let tailP := PolyClocked.snd.comp splitW
  let mOut := PolyClocked.cond (M.ver.comp (PolyClocked.mkPair PolyClocked.fst wP))
    (PolyClocked.const (.bit true)) (PolyClocked.const (.bit false))
  PolyClocked.cond (PolyClocked.allFalseProg.comp tailP)
    (PolyClocked.cond b1P
      (PolyClocked.cond (PolyClocked.andB (PolyClocked.notB b2P)
          (PolyClocked.allFalseProg.comp wP))
        (PolyClocked.const (.bit false))
        (PolyClocked.const .nil))
      mOut)
    (PolyClocked.const .nil)

/-- Pointwise evaluation of `ppToOddGapVer` on `(x, [b₁, b₂] ++ w ++ tail)`. -/
private theorem ppToOddGapVer_eval {po : Bool} {O : Val → Bool} (M : PPMachine po O)
    (x : Val) (b₁ b₂ : Bool) (w tail : Word) (hw : w.length = M.witLen x) :
    (valToOutcome ((ppToOddGapVer M).eval (.pair x (wordToVal ([b₁, b₂] ++ (w ++ tail)))))).toInt =
      if tail.all (!·) then
        if b₁ then (if !b₂ && w.all (!·) then -1 else 0)
        else (if M.ver.evalBool (.pair x (wordToVal w)) then 1 else -1)
      else 0 := by
  have ht : (w ++ tail).take (M.cr * (x.size + 1) ^ M.dr) = w := List.take_left' hw
  have hd : (w ++ tail).drop (M.cr * (x.size + 1) ^ M.dr) = tail := List.drop_left' hw
  unfold ppToOddGapVer
  simp only [PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.comp_eval,
    PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
    PolyClocked.const_eval, PolyClocked.andB_eval, PolyClocked.notB_eval,
    PolyClocked.polyBoundProg_eval, Val.fst_pair, Val.snd_pair, List.cons_append, List.nil_append]
  have hf1 : (wordToVal (b₁ :: b₂ :: (w ++ tail))).fst = .bit b₁ := rfl
  have hs1 : (wordToVal (b₁ :: b₂ :: (w ++ tail))).snd = wordToVal (b₂ :: (w ++ tail)) := rfl
  have hf2 : (wordToVal (b₂ :: (w ++ tail))).fst = .bit b₂ := rfl
  have hs2 : (wordToVal (b₂ :: (w ++ tail))).snd = wordToVal (w ++ tail) := rfl
  rw [hf1, hs1, hf2, hs2]
  simp only [PolyClocked.splitAtProg_eval_word, ht, hd, Val.fst_pair, Val.snd_pair,
    PolyClocked.allFalseProg_eval, Val.toBool_bit]
  cases tail.all (!·) with
  | false => rfl
  | true =>
    cases b₁ with
    | false =>
      simp only [↓reduceIte, Bool.false_eq_true]
      by_cases hm : (M.ver.eval (.pair x (wordToVal w))).toBool = true <;>
        simp [hm, valToOutcome, BranchOutcome.toInt]
    | true =>
      cases b₂ with
      | true => simp [valToOutcome, BranchOutcome.toInt]
      | false => cases w.all (!·) <;> simp [valToOutcome, BranchOutcome.toInt]

/-- **Forward Zero-Free Gap Normalization (`nonzero_gapPRel_of_inPPRel`):**
Every `A ∈ PP` admits a concrete `GapP` function `g(x) = 4 * #acc(M, x) - 2 ^ (r(x) + 1) - 1`,
which is strictly odd (`g(x) ≠ 0`) on every input `x` and strictly positive iff `A x = true`. -/
theorem nonzero_gapPRel_of_inPPRel {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InPPRel po O L) :
    ∃ g : Val → ℤ, InGapPRel po O g ∧ ∀ x : Val, g x ≠ 0 ∧ (L x = true ↔ 0 < g x) := by
  obtain ⟨M, hM⟩ := hL
  let G : GapMachine po O := ⟨ppToOddGapVer M, M.cr + 2, M.dr⟩
  refine ⟨G.gap, ⟨G, fun _ => rfl⟩, fun x => ?_⟩
  have hpos : 1 ≤ (x.size + 1) ^ M.dr := Nat.one_le_pow M.dr (x.size + 1) (by omega)
  let k := 2 * (x.size + 1) ^ M.dr - 2
  have hlen : G.witLen x = 2 + (M.witLen x + k) := by
    simp only [G, GapMachine.witLen, PPMachine.witLen, k]
    have : (M.cr + 2) * (x.size + 1) ^ M.dr =
        M.cr * (x.size + 1) ^ M.dr + 2 * (x.size + 1) ^ M.dr := Nat.add_mul _ _ _
    omega
  have hgap : G.gap x = 2 * ((2 * M.accCount x : ℤ) - (2 ^ M.witLen x : ℤ)) - 1 := by
    rw [G.gap_eq_sum_sign, M.sign_sum, hlen, allWords_add 2 (M.witLen x + k), sum_map_flatMap_int]
    have h2 : allWords 2 = [[false, false], [false, true], [true, false], [true, true]] := by
      decide
    rw [h2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hsum_f : ∀ b₂ : Bool,
        (((allWords (M.witLen x + k)).map ([false, b₂] ++ ·)).map
          (fun z => (G.evalOutcome x z).toInt)).sum =
        ((allWords (M.witLen x)).map
          (fun w => if M.ver.evalBool (.pair x (wordToVal w)) then (1 : ℤ) else -1)).sum := by
      intro b₂
      rw [List.map_map]
      have hrew : (allWords (M.witLen x + k)).map
          ((fun z => (G.evalOutcome x z).toInt) ∘ ([false, b₂] ++ ·)) =
          (allWords (M.witLen x + k)).map (fun wt =>
            (if M.ver.evalBool (.pair x (wordToVal (wt.take (M.witLen x)))) then (1 : ℤ) else -1) *
            (if (wt.drop (M.witLen x)).all (!·) then (1 : ℤ) else 0)) := by
        apply List.map_congr_left; intro wt hwt
        have hwtlen := length_of_mem_allWords hwt
        have htlen : (wt.take (M.witLen x)).length = M.witLen x := by simp [hwtlen]
        have hsp : wt = wt.take (M.witLen x) ++ wt.drop (M.witLen x) :=
          (List.take_append_drop _ _).symm
        simp only [Function.comp, G, GapMachine.evalOutcome]
        conv_lhs => rw [hsp]
        rw [ppToOddGapVer_eval M x false b₂ _ _ htlen]
        cases (wt.drop (M.witLen x)).all (!·) <;> simp
      rw [hrew, sum_allWords_add (f := fun w => if M.ver.evalBool (.pair x (wordToVal w)) then (1 : ℤ) else -1)
        (g := fun t => if t.all (!·) then (1 : ℤ) else 0), sum_allWords_only_false k 1, mul_one]
    have hsum_tf : (((allWords (M.witLen x + k)).map ([true, false] ++ ·)).map
        (fun z => (G.evalOutcome x z).toInt)).sum = -1 := by
      rw [List.map_map]
      have hrew : (allWords (M.witLen x + k)).map
          ((fun z => (G.evalOutcome x z).toInt) ∘ ([true, false] ++ ·)) =
          (allWords (M.witLen x + k)).map (fun wt =>
            (if (wt.take (M.witLen x)).all (!·) then (-1 : ℤ) else 0) *
            (if (wt.drop (M.witLen x)).all (!·) then (1 : ℤ) else 0)) := by
        apply List.map_congr_left; intro wt hwt
        have hwtlen := length_of_mem_allWords hwt
        have htlen : (wt.take (M.witLen x)).length = M.witLen x := by simp [hwtlen]
        have hsp : wt = wt.take (M.witLen x) ++ wt.drop (M.witLen x) :=
          (List.take_append_drop _ _).symm
        simp only [Function.comp, G, GapMachine.evalOutcome]
        conv_lhs => rw [hsp]
        rw [ppToOddGapVer_eval M x true false _ _ htlen]
        cases (wt.drop (M.witLen x)).all (!·) <;> cases (wt.take (M.witLen x)).all (!·) <;> simp
      rw [hrew, sum_allWords_add (f := fun w => if w.all (!·) then (-1 : ℤ) else 0)
        (g := fun t => if t.all (!·) then (1 : ℤ) else 0), sum_allWords_only_false,
        sum_allWords_only_false]; ring
    have hsum_tt : (((allWords (M.witLen x + k)).map ([true, true] ++ ·)).map
        (fun z => (G.evalOutcome x z).toInt)).sum = 0 := by
      rw [List.map_map]
      have hzero : ∀ (l : List Word), (l.map (fun _ => (0 : ℤ))).sum = 0 := by
        intro l; induction l with | nil => rfl | cons _ _ ih0 => simp [ih0]
      have hrew : (allWords (M.witLen x + k)).map
          ((fun z => (G.evalOutcome x z).toInt) ∘ ([true, true] ++ ·)) =
          (allWords (M.witLen x + k)).map (fun _ => (0 : ℤ)) := by
        apply List.map_congr_left; intro wt hwt
        have hwtlen := length_of_mem_allWords hwt
        have htlen : (wt.take (M.witLen x)).length = M.witLen x := by simp [hwtlen]
        have hsp : wt = wt.take (M.witLen x) ++ wt.drop (M.witLen x) :=
          (List.take_append_drop _ _).symm
        simp only [Function.comp, G, GapMachine.evalOutcome]
        conv_lhs => rw [hsp]
        rw [ppToOddGapVer_eval M x true true _ _ htlen]; simp
      rw [hrew, hzero]
    rw [hsum_f false, hsum_f true, hsum_tf, hsum_tt]; ring
  rw [hM x, hgap]
  have hint : 2 ^ M.witLen x < 2 * M.accCount x ↔ (2 ^ M.witLen x : ℤ) < (2 * M.accCount x : ℤ) := by
    exact_mod_cast Iff.rfl
  rw [hint]
  constructor <;> omega

/-- **Zero-Free Gap Normalization Equivalence (`inPPRel_iff_nonzero_gapPRel`):**
`A ∈ PP` iff there exists a concrete `GapP` function `g` that is everywhere nonzero and strictly
positive precisely on `A`. -/
theorem inPPRel_iff_nonzero_gapPRel {po : Bool} {O : Val → Bool} (L : Val → Bool) :
    InPPRel po O L ↔
      ∃ g : Val → ℤ, InGapPRel po O g ∧ ∀ x : Val, g x ≠ 0 ∧ (L x = true ↔ 0 < g x) :=
  ⟨nonzero_gapPRel_of_inPPRel,
   fun ⟨_, hg, hspec⟩ => inPPRel_of_gapPRel hg (fun x => (hspec x).2)⟩

/-- Unrelativized Zero-Free Gap Normalization (`inPP_iff_nonzero_gapP`). -/
theorem inPP_iff_nonzero_gapP (L : Val → Bool) :
    InPP L ↔ ∃ g : Val → ℤ, InGapP g ∧ ∀ x : Val, g x ≠ 0 ∧ (L x = true ↔ 0 < g x) :=
  inPPRel_iff_nonzero_gapPRel L

/-! ## Section 7: Exact Polynomial-Length Product Closure of `GapP` -/

/-- One fold step of the polynomial-length `GapP` product machine on state `(remQs, (remW, acc))`
with block size `R_each = polyBound cR dR x`. -/
private def prodStepProg {po : Bool} {O : Val → Bool} (G : GapMachine po O)
    (cR dR : ℕ) : PolyClocked po O :=
  let remQsP := PolyClocked.fst.comp (PolyClocked.fst.comp PolyClocked.snd)
  let remWP := PolyClocked.fst.comp (PolyClocked.snd.comp (PolyClocked.fst.comp PolyClocked.snd))
  let accOutP := PolyClocked.snd.comp (PolyClocked.snd.comp (PolyClocked.fst.comp PolyClocked.snd))
  let rEachP := (PolyClocked.polyBoundProg cR dR).comp
    (PolyClocked.fst.comp (PolyClocked.snd.comp PolyClocked.snd))
  let splitBlk := PolyClocked.splitAtProg.comp (PolyClocked.mkPair rEachP remWP)
  let blkP := PolyClocked.fst.comp splitBlk
  let restWP := PolyClocked.snd.comp splitBlk
  let curQ := PolyClocked.fst.comp remQsP
  let restQs := PolyClocked.snd.comp remQsP
  let splitSub := PolyClocked.splitAtProg.comp
    (PolyClocked.mkPair ((PolyClocked.polyBoundProg G.cr G.dr).comp curQ) blkP)
  let qOut := PolyClocked.cond (PolyClocked.allFalseProg.comp (PolyClocked.snd.comp splitSub))
    (G.ver.comp (PolyClocked.mkPair curQ (PolyClocked.fst.comp splitSub)))
    (PolyClocked.const .nil)
  let padOut := PolyClocked.cond (PolyClocked.allFalseProg.comp blkP)
    (PolyClocked.const (.bit true)) (PolyClocked.const .nil)
  PolyClocked.cond (PolyClocked.isPair.comp remQsP)
    (PolyClocked.mkPair restQs
      (PolyClocked.mkPair restWP (mulOutcomeProg.comp (PolyClocked.mkPair accOutP qOut))))
    (PolyClocked.mkPair (PolyClocked.const .nil)
      (PolyClocked.mkPair restWP (mulOutcomeProg.comp (PolyClocked.mkPair accOutP padOut))))

/-- Size bound: `splitAtProg` never increases the structural size of the remaining suffix. -/
private theorem splitAtProg_snd_size_le {po : Bool} {O : Val → Bool} (k w : Val) :
    ((PolyClocked.splitAtProg (po := po) (O := O)).eval (.pair k w)).snd.size ≤ w.size := by
  unfold PolyClocked.splitAtProg PolyClocked.splitAtRevProg
  simp only [PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.snd_eval,
    PolyClocked.foldListBounded_eval, Val.fst_pair, Val.snd_pair, PolyClocked.const_eval,
    PolyClocked.id_eval, PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.isPair_eval,
    PolyClocked.fst_eval, Val.toBool_bit]
  have hfold : ∀ (l : List Val) (acc : Val),
      (l.foldl (fun p _ => if p.snd.isPair then Val.pair (.pair p.snd.fst p.fst) p.snd.snd
        else p) acc).snd.size ≤ acc.snd.size := by
    intro l
    induction l with
    | nil => intro acc; exact le_refl _
    | cons _ tl ih =>
      intro acc
      simp only [List.foldl_cons]
      refine le_trans (ih _) ?_
      cases hr : acc.snd with
      | nil => simp [hr, Val.isPair]
      | bit _ => simp [hr, Val.isPair]
      | pair u v => simp only [hr, Val.isPair, ↓reduceIte, Val.snd_pair, Val.size]; omega
  simpa [Val.snd_pair] using hfold (valToList k) (.pair .nil w)

/-- Size preservation for `prodStepProg`: accumulator size never exceeds `max a.size 5`. -/
private theorem prodStepProg_size_le {po : Bool} {O : Val → Bool} (G : GapMachine po O)
    (cR dR : ℕ) (h₀ a env : Val) :
    ((prodStepProg G cR dR).eval (.pair h₀ (.pair a env))).size ≤ max a.size 5 := by
  have hremW := splitAtProg_snd_size_le (po := po) (O := O)
    ((PolyClocked.polyBoundProg cR dR (po := po) (O := O)).eval env.fst) a.snd.fst
  unfold prodStepProg
  simp only [PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.isPair_eval,
    PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
    PolyClocked.const_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit]
  cases a with
  | nil =>
    simp only [Val.fst, Val.snd, Val.isPair, Bool.false_eq_true, ↓reduceIte, Val.size,
      mulOutcomeProg_size] at hremW ⊢; omega
  | bit _ =>
    simp only [Val.fst, Val.snd, Val.isPair, Bool.false_eq_true, ↓reduceIte, Val.size,
      mulOutcomeProg_size] at hremW ⊢; omega
  | pair af asnd =>
    cases asnd with
    | nil | bit _ =>
      cases af with
      | nil | bit _ =>
        simp only [Val.fst_pair, Val.snd_pair, Val.fst, Val.isPair, Bool.false_eq_true, ↓reduceIte,
          Val.size, mulOutcomeProg_size] at hremW ⊢; omega
      | pair q t =>
        simp only [Val.fst_pair, Val.snd_pair, Val.fst, Val.isPair, ↓reduceIte, Val.size,
          mulOutcomeProg_size] at hremW ⊢
        have := q.size_pos; omega
    | pair remW acc =>
      cases af with
      | nil | bit _ =>
        simp only [Val.fst_pair, Val.snd_pair, Val.isPair, Bool.false_eq_true, ↓reduceIte,
          Val.size, mulOutcomeProg_size] at hremW ⊢
        have := acc.size_pos; omega
      | pair q t =>
        simp only [Val.fst_pair, Val.snd_pair, Val.isPair, ↓reduceIte, Val.size,
          mulOutcomeProg_size] at hremW ⊢
        have := q.size_pos; have := acc.size_pos; omega

/-- Pointwise evaluation of `prodStepProg` on a pair state `(qs, (wordToVal w, acc))`. -/
private theorem prodStepProg_eval {po : Bool} {O : Val → Bool} (G : GapMachine po O)
    (cR dR : ℕ) (h₀ qs acc x envSnd : Val) (w : Word) :
    let R := cR * (x.size + 1) ^ dR
    (prodStepProg G cR dR).eval (.pair h₀ (.pair (.pair qs (.pair (wordToVal w) acc))
        (.pair x envSnd))) =
      match qs with
      | .pair q rest =>
        .pair rest (.pair (wordToVal (w.drop R))
          ((mulOutcomeProg (po := po) (O := O)).eval (.pair acc
            (if ((w.take R).drop (G.witLen q)).all (!·)
              then G.ver.eval (.pair q (wordToVal ((w.take R).take (G.witLen q))))
              else .nil))))
      | _ =>
        .pair .nil (.pair (wordToVal (w.drop R))
          ((mulOutcomeProg (po := po) (O := O)).eval (.pair acc
            (if (w.take R).all (!·) then .bit true else .nil)))) := by
  unfold prodStepProg
  simp only [PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.isPair_eval,
    PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
    PolyClocked.const_eval, PolyClocked.polyBoundProg_eval, PolyClocked.splitAtProg_eval_word,
    PolyClocked.allFalseProg_eval, Val.fst_pair, Val.snd_pair, Val.toBool_bit]
  cases qs with
  | nil | bit _ => simp only [Val.isPair, Bool.false_eq_true, ↓reduceIte]
  | pair q rest =>
    simp only [Val.isPair, ↓reduceIte, Val.fst_pair, Val.snd_pair, PolyClocked.polyBoundProg_eval,
      PolyClocked.splitAtProg_eval_word, PolyClocked.allFalseProg_eval, Val.toBool_bit,
      GapMachine.witLen]
    rfl

/-- Concrete `PolyClocked` verifier for the polynomial-length `GapP` product machine. -/
private def prodGapVer {po : Bool} {O : Val → Bool} (G : GapMachine po O)
    (Q : PolyClocked po O) (cQ dQ : ℕ) : PolyClocked po O :=
  let cR := G.cr * (cQ + 1) ^ G.dr
  let dR := dQ * G.dr
  let initP : PolyClocked po O :=
    PolyClocked.mkPair (Q.comp PolyClocked.fst)
      (PolyClocked.mkPair PolyClocked.snd (PolyClocked.const (.bit true)))
  let foldP : PolyClocked po O :=
    PolyClocked.foldListPoly initP (prodStepProg G cR dR) (by
      obtain ⟨cI, dI, hInit⟩ := initP.eval_size_le
      refine ⟨cI + 5, dI, fun inp pref _ => ?_⟩
      have hN : 1 ≤ inp.size + 1 := by omega
      have hfold : ∀ (l : List Val) (a₀ : Val),
          (l.foldl (fun a h₀ => (prodStepProg G cR dR).eval (.pair h₀ (.pair a inp.snd))) a₀).size ≤
            max a₀.size 5 := by
        intro l
        induction l with
        | nil => intro a₀; exact le_max_left _ _
        | cons hd tl ih =>
          intro a₀; simp only [List.foldl_cons]
          exact le_trans (ih _) (max_le (prodStepProg_size_le G cR dR hd a₀ inp.snd) (le_max_right _ _))
      have h1 : (initP.eval inp.snd).size ≤ cI * (inp.size + 1) ^ dI :=
        le_trans (hInit inp.snd)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := inp.snd_size_le; omega) _))
      have h5 : 5 ≤ 5 * (inp.size + 1) ^ dI := by
        have := Nat.one_le_pow dI (inp.size + 1) hN; omega
      have hres := hfold pref (initP.eval inp.snd)
      rw [Nat.add_mul]; omega)
  PolyClocked.snd.comp (PolyClocked.snd.comp
    (foldP.comp (PolyClocked.mkPair ((PolyClocked.polyBoundProg cQ dQ).comp PolyClocked.fst)
      PolyClocked.id)))

/-- Pointwise evaluation of `prodGapVer` via `List.foldl` over `natToVal Mmax`. -/
private theorem prodGapVer_eval {po : Bool} {O : Val → Bool} (G : GapMachine po O)
    (Q : PolyClocked po O) (cQ dQ : ℕ) (x : Val) (w : Word) :
    let cR := G.cr * (cQ + 1) ^ G.dr
    let dR := dQ * G.dr
    (prodGapVer G Q cQ dQ).eval (.pair x (wordToVal w)) =
      ((valToList (natToVal (cQ * (x.size + 1) ^ dQ))).foldl
        (fun a h₀ => (prodStepProg G cR dR).eval (.pair h₀ (.pair a (.pair x (wordToVal w)))))
        (.pair (Q.eval x) (.pair (wordToVal w) (.bit true)))).snd.snd := by
  unfold prodGapVer
  simp only [PolyClocked.comp_eval, PolyClocked.snd_eval, PolyClocked.foldListPoly_eval,
    PolyClocked.mkPair_eval, PolyClocked.polyBoundProg_eval, PolyClocked.fst_eval,
    PolyClocked.id_eval, PolyClocked.const_eval, Val.fst_pair, Val.snd_pair]

/-- **Exact Polynomial-Length Product Closure of `GapP` (`gapPRel_poly_prod_closure`):**
Given `h ∈ InGapP` and a `PolyClocked` query-list generator `Q(x) = [q₁, ..., qₘ]`, there is a
single concrete `GapMachine` whose gap on every input `x` is identically `∏_{q ∈ Q(x)} h(q)`. -/
theorem gapPRel_poly_prod_closure {po : Bool} {O : Val → Bool} {h : Val → ℤ}
    (hh : InGapPRel po O h) (Q : PolyClocked po O) :
    InGapPRel po O (fun x => ((valToList (Q.eval x)).map h).prod) := by
  obtain ⟨G, hG⟩ := hh
  obtain ⟨cQ, dQ, hQsz_all⟩ := Q.eval_size_le
  let cR := G.cr * (cQ + 1) ^ G.dr
  let dR := dQ * G.dr
  let N : GapMachine po O := ⟨prodGapVer G Q cQ dQ, cQ * cR, dQ + dR⟩
  refine ⟨N, fun x => ?_⟩
  let Mmax := cQ * (x.size + 1) ^ dQ
  let Reach := cR * (x.size + 1) ^ dR
  have hW : N.witLen x = Mmax * Reach := by
    simp only [N, GapMachine.witLen, Mmax, Reach, Nat.pow_add]; ring
  have hQsz : (Q.eval x).size ≤ Mmax := hQsz_all x
  have hMle : (valToList (Q.eval x)).length ≤ Mmax :=
    le_trans (Nat.le_of_lt (valToList_length_lt_size (Q.eval x))) hQsz
  have hRle : ∀ q ∈ valToList (Q.eval x), G.witLen q ≤ Reach := by
    intro q hq
    have hqsz : q.size ≤ Mmax := le_trans (Nat.le_of_lt (mem_valToList_size_lt hq)) hQsz
    have hbase : q.size + 1 ≤ (cQ + 1) * (x.size + 1) ^ dQ := by
      have h1 : 1 ≤ (x.size + 1) ^ dQ := Nat.one_le_pow dQ (x.size + 1) (by omega)
      dsimp only [Mmax] at hqsz; rw [Nat.add_mul, one_mul]; omega
    calc G.witLen q = G.cr * (q.size + 1) ^ G.dr := rfl
      _ ≤ G.cr * ((cQ + 1) * (x.size + 1) ^ dQ) ^ G.dr :=
          Nat.mul_le_mul_left G.cr (Nat.pow_le_pow_left hbase G.dr)
      _ = G.cr * ((cQ + 1) ^ G.dr * ((x.size + 1) ^ dQ) ^ G.dr) := by rw [Nat.mul_pow]
      _ = Reach := by rw [← Nat.pow_mul]; dsimp only [Reach, cR, dR]; ring
  let blkFn (q : Val) (blk : Word) : BranchOutcome :=
    if (blk.drop (G.witLen q)).all (!·) then G.evalOutcome q (blk.take (G.witLen q)) else .inactive
  let padFn (blk : Word) : BranchOutcome :=
    if blk.all (!·) then .accept else .inactive
  let fs : List (Word → ℤ) :=
    (valToList (Q.eval x)).map (fun q blk => (blkFn q blk).toInt) ++
      List.replicate (Mmax - (valToList (Q.eval x)).length) (fun blk => (padFn blk).toInt)
  have hfs_len : fs.length = Mmax := by
    simp only [fs, List.length_append, List.length_map, List.length_replicate]; omega
  have hmul_assoc : ∀ (a b c : BranchOutcome), (a.mul b).mul c = a.mul (b.mul c) := by
    intro a b c; cases a <;> cases b <;> cases c <;> rfl
  have hfold_mul : ∀ (os : List BranchOutcome) (u : BranchOutcome),
      os.foldl BranchOutcome.mul u = u.mul (os.foldl BranchOutcome.mul .accept) := by
    intro os
    induction os with
    | nil => intro u; cases u <;> rfl
    | cons o tl iho =>
      intro u; simp only [List.foldl_cons]
      rw [iho (u.mul o), iho (BranchOutcome.mul .accept o)]
      have hacc : BranchOutcome.mul .accept o = o := by cases o <;> rfl
      rw [hacc, hmul_assoc]
  have hfold_eval : ∀ (m : ℕ) (qs : Val) (remW : Word) (acc envSnd : Val),
      (valToList qs).length ≤ m →
      valToOutcome ((valToList (natToVal m)).foldl
        (fun a h₀ => (prodStepProg G cR dR).eval (.pair h₀ (.pair a (.pair x envSnd))))
        (.pair qs (.pair (wordToVal remW) acc))).snd.snd =
      (valToOutcome acc).mul
        ((List.zipWith (fun (f : Word → BranchOutcome) u => f u)
          ((valToList qs).map blkFn ++ List.replicate (m - (valToList qs).length) padFn)
          (chunks m Reach remW)).foldl BranchOutcome.mul .accept) := by
    intro m
    induction m with
    | zero =>
      intro qs remW acc envSnd hle
      have hnil : valToList qs = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [natToVal, valToList, List.foldl_nil, Val.snd_pair, hnil, List.length_nil,
        Nat.sub_zero, List.map_nil, List.nil_append, List.replicate_zero, chunks,
        List.zipWith_nil_left, List.foldl_nil]
      cases valToOutcome acc <;> rfl
    | succ r ih =>
      intro qs remW acc envSnd hle
      simp only [natToVal, valToList, List.foldl_cons, chunks]
      rw [prodStepProg_eval G cR dR .nil qs acc x envSnd remW]
      cases qs with
      | nil | bit _ =>
        simp only [valToList, List.length_nil, Nat.sub_zero, List.map_nil, List.nil_append,
          List.replicate_succ, List.zipWith_cons_cons, List.foldl_cons]
        have hrec := ih .nil (remW.drop Reach)
          ((mulOutcomeProg (po := po) (O := O)).eval (.pair acc
            (if (remW.take Reach).all (!·) then .bit true else .nil))) envSnd (by simp [valToList])
        have hpad : valToOutcome (if (remW.take Reach).all (!·) then .bit true else .nil) =
            padFn (remW.take Reach) := by
          dsimp only [padFn]; cases (remW.take Reach).all (!·) <;> rfl
        rw [hrec, mulOutcomeProg_eval, hpad, hmul_assoc]
        congr 1
        symm; rw [hfold_mul]
        simp only [valToList, List.length_nil, Nat.sub_zero, List.map_nil, List.nil_append]
        cases padFn (remW.take Reach) <;> rfl
      | pair q rest =>
        have hsub : r + 1 - (q :: valToList rest).length = r - (valToList rest).length := by simp
        simp only [valToList, List.map_cons, List.cons_append, hsub, List.zipWith_cons_cons,
          List.foldl_cons]
        have hrec := ih rest (remW.drop Reach)
          ((mulOutcomeProg (po := po) (O := O)).eval (.pair acc
            (if ((remW.take Reach).drop (G.witLen q)).all (!·)
              then G.ver.eval (.pair q (wordToVal ((remW.take Reach).take (G.witLen q))))
              else .nil))) envSnd (by simp [valToList] at hle; omega)
        have hqval : valToOutcome (if ((remW.take Reach).drop (G.witLen q)).all (!·)
            then G.ver.eval (.pair q (wordToVal ((remW.take Reach).take (G.witLen q))))
            else .nil) = blkFn q (remW.take Reach) := by
          dsimp only [blkFn, GapMachine.evalOutcome]
          cases ((remW.take Reach).drop (G.witLen q)).all (!·) <;> rfl
        rw [hrec, mulOutcomeProg_eval, hqval, hmul_assoc]
        congr 1
        symm; rw [hfold_mul]
        cases blkFn q (remW.take Reach) <;> rfl
  have hprod_toInt : ∀ (os : List BranchOutcome),
      (os.foldl BranchOutcome.mul .accept).toInt = (os.map BranchOutcome.toInt).prod := by
    intro os
    have hgen : ∀ (u : BranchOutcome),
        (os.foldl BranchOutcome.mul u).toInt = u.toInt * (os.map BranchOutcome.toInt).prod := by
      induction os with
      | nil => intro u; simp
      | cons o tl iho =>
        intro u; simp only [List.foldl_cons, List.map_cons, List.prod_cons, iho, BranchOutcome.toInt_mul]
        ring
    simpa [BranchOutcome.toInt] using hgen .accept
  have hzip_toInt : ∀ (gs : List (Word → BranchOutcome)) (ws : List Word),
      (List.zipWith (fun f u => f u) gs ws).map BranchOutcome.toInt =
      List.zipWith (fun f u => f u) (gs.map (fun g u => (g u).toInt)) ws := by
    intro gs; induction gs with
    | nil => intro ws; simp
    | cons g tl ih => intro ws; cases ws with | nil => simp | cons w wt => simp [ih]
  rw [N.gap_eq_sum_sign, hW, ← hfs_len]
  have hmap_eq : (allWords (fs.length * Reach)).map (fun w => (N.evalOutcome x w).toInt) =
      (allWords (fs.length * Reach)).map
        (fun w => (List.zipWith (fun f u => f u) fs (chunks fs.length Reach w)).prod) := by
    apply List.map_congr_left; intro w _
    have hN_eval : N.evalOutcome x w =
        (List.zipWith (fun (f : Word → BranchOutcome) u => f u)
          ((valToList (Q.eval x)).map blkFn ++
            List.replicate (Mmax - (valToList (Q.eval x)).length) padFn)
          (chunks Mmax Reach w)).foldl BranchOutcome.mul .accept := by
      have h0 := hfold_eval Mmax (Q.eval x) w (.bit true) (wordToVal w) hMle
      have hacc : valToOutcome (.bit true) = .accept := rfl
      rw [hacc] at h0
      have hacc_mul : ∀ o : BranchOutcome, BranchOutcome.accept.mul o = o := fun o => by cases o <;> rfl
      rw [hacc_mul] at h0
      change valToOutcome ((prodGapVer G Q cQ dQ).eval (.pair x (wordToVal w))) = _
      rw [prodGapVer_eval G Q cQ dQ x w]
      exact h0
    rw [hN_eval, hprod_toInt, hzip_toInt, hfs_len]
    congr 2
    simp [fs, List.map_append, List.map_map, List.map_replicate, Function.comp]
  rw [hmap_eq, sum_allWords_mul]
  -- Evaluate each factor sum in `fs`.
  have hblk_sum : ∀ q ∈ valToList (Q.eval x),
      ((allWords Reach).map (fun blk => (blkFn q blk).toInt)).sum = h q := by
    intro q hq
    have hqle : G.witLen q ≤ Reach := hRle q hq
    have hsp : Reach = G.witLen q + (Reach - G.witLen q) := by omega
    rw [hsp]
    have hrew : (allWords (G.witLen q + (Reach - G.witLen q))).map
        (fun blk => (blkFn q blk).toInt) =
        (allWords (G.witLen q + (Reach - G.witLen q))).map (fun blk =>
          (G.evalOutcome q (blk.take (G.witLen q))).toInt *
          (if (blk.drop (G.witLen q)).all (!·) then (1 : ℤ) else 0)) := by
      apply List.map_congr_left; intro blk _
      dsimp only [blkFn]
      cases (blk.drop (G.witLen q)).all (!·) <;> simp [BranchOutcome.toInt]
    rw [hrew, sum_allWords_add (f := fun u => (G.evalOutcome q u).toInt)
      (g := fun t => if t.all (!·) then (1 : ℤ) else 0), sum_allWords_only_false, mul_one,
      ← G.gap_eq_sum_sign, hG q]
  have hpad_sum : ((allWords Reach).map (fun blk => (padFn blk).toInt)).sum = 1 := by
    have hrew : (allWords Reach).map (fun blk => (padFn blk).toInt) =
        (allWords Reach).map (fun blk => if blk.all (!·) then (1 : ℤ) else 0) := by
      apply List.map_congr_left; intro blk _
      dsimp only [padFn]; cases blk.all (!·) <;> rfl
    rw [hrew, sum_allWords_only_false]
  have hprod_ones : ∀ n : ℕ, (List.replicate n (1 : ℤ)).prod = 1 := by
    intro n; induction n with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
  simp only [fs, List.map_append, List.prod_append, List.map_map, List.map_replicate]
  have hqmap : (valToList (Q.eval x)).map
      ((fun f => ((allWords Reach).map f).sum) ∘ (fun q blk => (blkFn q blk).toInt)) =
      (valToList (Q.eval x)).map h :=
    List.map_congr_left (fun q hq => hblk_sum q hq)
  rw [hqmap, hpad_sum, hprod_ones, mul_one]

/-- Negated polynomial-length product closure of `GapP`: `gap(x) = -∏_{q ∈ Q(x)} h(q)`. -/
theorem gapPRel_neg_poly_prod_closure {po : Bool} {O : Val → Bool} {h : Val → ℤ}
    (hh : InGapPRel po O h) (Q : PolyClocked po O) :
    InGapPRel po O (fun x => -((valToList (Q.eval x)).map h).prod) :=
  inGapPRel_neg (gapPRel_poly_prod_closure hh Q)

/-- Unrelativized polynomial-length product closure of `GapP`. -/
theorem gapP_poly_prod_closure {h : Val → ℤ} (hh : InGapP h) (Q : PurePoly) :
    InGapP (fun x => ((valToList (Q.eval x)).map h).prod) :=
  gapPRel_poly_prod_closure hh Q

/-- Unrelativized negated polynomial-length product closure of `GapP`. -/
theorem gapP_neg_poly_prod_closure {h : Val → ℤ} (hh : InGapP h) (Q : PurePoly) :
    InGapP (fun x => -((valToList (Q.eval x)).map h).prod) :=
  gapPRel_neg_poly_prod_closure hh Q

/-! ## Section 8: Fundamental `PP` Closures -/

/-- `NP ⊆ PP` (uniformly for pure and relativized machines): map accepting witnesses to `+1` and
rejecting witnesses to `0`, so `gap(x) = #{witnesses} > 0 ↔ x ∈ L`. -/
theorem inNPRel_subset_inPPRel {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InNPRel po O L) : InPPRel po O L := by
  obtain ⟨V, hV⟩ := hL
  let G : GapMachine po O :=
    ⟨PolyClocked.cond V.ver (PolyClocked.const (.bit true)) (PolyClocked.const .nil), V.cr, V.dr⟩
  refine inPPRel_of_gapPRel ⟨G, fun _ => rfl⟩ (fun x => ?_)
  have hrej : G.rejCount x = 0 := by
    unfold GapMachine.rejCount
    have hnil : (allWords (G.witLen x)).filter (fun w => decide (G.evalOutcome x w = .reject)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro w _
      simp only [decide_eq_true_eq, G, GapMachine.evalOutcome, PolyClocked.cond_eval,
        PolyClocked.const_eval]
      cases V.ver.evalBool (.pair x (wordToVal w)) <;> decide
    rw [hnil]; rfl
  have hgap : G.gap x = (G.accCount x : ℤ) := by simp [GapMachine.gap, hrej]
  rw [hgap, hV x]
  constructor
  · rintro ⟨w, hwlen, hwacc⟩
    have hmem : w ∈ (allWords (G.witLen x)).filter (fun u => decide (G.evalOutcome x u = .accept)) := by
      rw [List.mem_filter]
      refine ⟨mem_allWords.mpr hwlen, ?_⟩
      simp [G, GapMachine.evalOutcome, hwacc, valToOutcome]
    have hpos : 0 < G.accCount x := List.length_pos_of_mem hmem
    omega
  · intro hpos
    have hlen : 0 < ((allWords (G.witLen x)).filter (fun u => decide (G.evalOutcome x u = .accept))).length := by
      unfold GapMachine.accCount at hpos; omega
    obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hlen
    rw [List.mem_filter] at hw
    refine ⟨w, length_of_mem_allWords hw.1, ?_⟩
    have hacc : G.evalOutcome x w = .accept := of_decide_eq_true hw.2
    simp only [G, GapMachine.evalOutcome, PolyClocked.cond_eval, PolyClocked.const_eval] at hacc
    cases hb : V.ver.evalBool (.pair x (wordToVal w)) with
    | true => rfl
    | false => rw [hb] at hacc; cases hacc

/-- `P ⊆ PP` (uniformly for pure and relativized machines). -/
theorem inPRel_subset_inPPRel {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InPRel po O L) : InPPRel po O L :=
  inNPRel_subset_inPPRel (inPRel_subset_inNPRel hL)

/-- `PP` is closed under complement (uniformly for pure and relativized machines). -/
theorem inPPRel_compl {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InPPRel po O L) : InPPRel po O (fun x => !L x) := by
  obtain ⟨g, hg, hspec⟩ := (inPPRel_iff_nonzero_gapPRel L).mp hL
  refine inPPRel_of_gapPRel (inGapPRel_neg hg) (fun x => ?_)
  obtain ⟨hne, hiff⟩ := hspec x
  cases hLx : L x with
  | true =>
    have hpos : 0 < g x := hiff.mp hLx
    simp only [Bool.not_true, Bool.false_eq_true, false_iff]; omega
  | false =>
    have hneg : g x < 0 := by
      have : ¬(0 < g x) := fun h => by rw [hiff.mpr h] at hLx; cases hLx
      omega
    simp only [Bool.not_false, true_iff]; omega

/-- `co-NP ⊆ PP` (uniformly for pure and relativized machines). -/
theorem inCoNPRel_subset_inPPRel {po : Bool} {O : Val → Bool} {L : Val → Bool}
    (hL : InCoNPRel po O L) : InPPRel po O L := by
  have hc := inPPRel_compl (inNPRel_subset_inPPRel hL)
  simpa [Bool.not_not] using hc

/-- `PP` is downward closed under polynomial-time many-one reductions `≤_m^p`. -/
theorem inPPRel_of_polyReducesRel {po : Bool} {O : Val → Bool} {L A : Val → Bool}
    (hRed : PolyReducesRel po O L A) (hA : InPPRel po O A) : InPPRel po O L := by
  obtain ⟨F, hF⟩ := hRed
  obtain ⟨g, hg, hspec⟩ := (inPPRel_iff_nonzero_gapPRel A).mp hA
  let Q : PolyClocked po O := PolyClocked.mkPair F (PolyClocked.const .nil)
  have hprod := gapPRel_poly_prod_closure hg Q
  refine inPPRel_of_gapPRel hprod (fun x => ?_)
  have heq : ((valToList (Q.eval x)).map g).prod = g (F.eval x) := by
    simp [Q, valToList]
  rw [heq, hF x, (hspec (F.eval x)).2]

/-- `PolyClocked` verifier for the tagged disjoint union of two `GapMachine`s. -/
private def taggedGapVer {po : Bool} {O : Val → Bool}
    (G₁ G₂ : GapMachine po O) : PolyClocked po O :=
  let inp := PolyClocked.fst
  let tag := PolyClocked.fst.comp inp
  let body := PolyClocked.snd.comp inp
  let split1 := PolyClocked.splitAtProg.comp
    (PolyClocked.mkPair ((PolyClocked.polyBoundProg G₁.cr G₁.dr).comp body) PolyClocked.snd)
  let split2 := PolyClocked.splitAtProg.comp
    (PolyClocked.mkPair ((PolyClocked.polyBoundProg G₂.cr G₂.dr).comp body) PolyClocked.snd)
  let branch1 := PolyClocked.cond (PolyClocked.allFalseProg.comp (PolyClocked.snd.comp split1))
    (G₁.ver.comp (PolyClocked.mkPair body (PolyClocked.fst.comp split1)))
    (PolyClocked.const .nil)
  let branch2 := PolyClocked.cond (PolyClocked.allFalseProg.comp (PolyClocked.snd.comp split2))
    (G₂.ver.comp (PolyClocked.mkPair body (PolyClocked.fst.comp split2)))
    (PolyClocked.const .nil)
  PolyClocked.cond tag branch2 branch1

/-- Pointwise evaluation of `taggedGapVer`. -/
private theorem taggedGapVer_eval {po : Bool} {O : Val → Bool}
    (G₁ G₂ : GapMachine po O) (p : Val) (w : Word) :
    (valToOutcome ((taggedGapVer G₁ G₂).eval (.pair p (wordToVal w)))).toInt =
      if p.fst.toBool then
        (G₂.evalOutcome p.snd (w.take (G₂.witLen p.snd))).toInt *
          (if (w.drop (G₂.witLen p.snd)).all (!·) then (1 : ℤ) else 0)
      else
        (G₁.evalOutcome p.snd (w.take (G₁.witLen p.snd))).toInt *
          (if (w.drop (G₁.witLen p.snd)).all (!·) then (1 : ℤ) else 0) := by
  unfold taggedGapVer GapMachine.evalOutcome GapMachine.witLen
  simp only [PolyClocked.cond_eval, PolyClocked.evalBool, PolyClocked.comp_eval,
    PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
    PolyClocked.polyBoundProg_eval, PolyClocked.splitAtProg_eval_word,
    PolyClocked.allFalseProg_eval, PolyClocked.const_eval, Val.fst_pair, Val.snd_pair,
    Val.toBool_bit]
  cases p.fst.toBool with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases (w.drop (G₁.cr * (p.snd.size + 1) ^ G₁.dr)).all (!·) <;>
      simp [valToOutcome, BranchOutcome.toInt]
  | true =>
    simp only [↓reduceIte]
    cases (w.drop (G₂.cr * (p.snd.size + 1) ^ G₂.dr)).all (!·) <;>
      simp [valToOutcome, BranchOutcome.toInt]

/-- `PP` is closed under tagged disjoint union (`taggedUnion A B`). -/
theorem inPPRel_taggedUnion {po : Bool} {O : Val → Bool} {A B : Val → Bool}
    (hA : InPPRel po O A) (hB : InPPRel po O B) : InPPRel po O (taggedUnion A B) := by
  obtain ⟨g₁, ⟨G₁, hG₁⟩, hS₁⟩ := (inPPRel_iff_nonzero_gapPRel A).mp hA
  obtain ⟨g₂, ⟨G₂, hG₂⟩, hS₂⟩ := (inPPRel_iff_nonzero_gapPRel B).mp hB
  let G : GapMachine po O := ⟨taggedGapVer G₁ G₂, max G₁.cr G₂.cr, max G₁.dr G₂.dr⟩
  refine inPPRel_of_gapPRel ⟨G, fun _ => rfl⟩ (fun p => ?_)
  have hsz : p.snd.size ≤ p.size := p.snd_size_le
  have hN : 1 ≤ p.size + 1 := by omega
  have hle1 : G₁.witLen p.snd ≤ G.witLen p :=
    Nat.mul_le_mul (le_max_left _ _)
      (le_trans (Nat.pow_le_pow_left (by omega) G₁.dr) (pow_le_pow_of_le hN (le_max_left _ _)))
  have hle2 : G₂.witLen p.snd ≤ G.witLen p :=
    Nat.mul_le_mul (le_max_right _ _)
      (le_trans (Nat.pow_le_pow_left (by omega) G₂.dr) (pow_le_pow_of_le hN (le_max_right _ _)))
  have hpad : ∀ (H : GapMachine po O) (hH : H.witLen p.snd ≤ G.witLen p),
      ((allWords (G.witLen p)).map (fun w =>
        (H.evalOutcome p.snd (w.take (H.witLen p.snd))).toInt *
          (if (w.drop (H.witLen p.snd)).all (!·) then (1 : ℤ) else 0))).sum = H.gap p.snd := by
    intro H hH
    have hsp : G.witLen p = H.witLen p.snd + (G.witLen p - H.witLen p.snd) := by omega
    rw [hsp, sum_allWords_add (f := fun u => (H.evalOutcome p.snd u).toInt)
      (g := fun t => if t.all (!·) then (1 : ℤ) else 0), sum_allWords_only_false, mul_one,
      ← H.gap_eq_sum_sign]
  have hgap : G.gap p = if p.fst.toBool then G₂.gap p.snd else G₁.gap p.snd := by
    rw [G.gap_eq_sum_sign]
    have hrew : (allWords (G.witLen p)).map (fun w => (G.evalOutcome p w).toInt) =
        (allWords (G.witLen p)).map (fun w =>
          if p.fst.toBool then
            (G₂.evalOutcome p.snd (w.take (G₂.witLen p.snd))).toInt *
              (if (w.drop (G₂.witLen p.snd)).all (!·) then (1 : ℤ) else 0)
          else
            (G₁.evalOutcome p.snd (w.take (G₁.witLen p.snd))).toInt *
              (if (w.drop (G₁.witLen p.snd)).all (!·) then (1 : ℤ) else 0)) :=
      List.map_congr_left (fun w _ => taggedGapVer_eval G₁ G₂ p w)
    rw [hrew]
    cases p.fst.toBool with
    | false => simpa using hpad G₁ hle1
    | true => simpa using hpad G₂ hle2
  rw [hgap, taggedUnion]
  cases p.fst.toBool with
  | false => simp only [Bool.false_eq_true, ↓reduceIte, hG₁ p.snd]; exact (hS₁ p.snd).2
  | true => simp only [↓reduceIte, hG₂ p.snd]; exact (hS₂ p.snd).2

/-- Unrelativized `InNP ⊆ InPP`. -/
theorem inNP_subset_inPP {L : Val → Bool} (hL : InNP L) : InPP L :=
  inNPRel_subset_inPPRel hL

/-- Unrelativized `InP ⊆ InPP`. -/
theorem inP_subset_inPP {L : Val → Bool} (hL : InP L) : InPP L :=
  inPRel_subset_inPPRel hL

/-- Unrelativized closure of `InPP` under complement. -/
theorem inPP_compl {L : Val → Bool} (hL : InPP L) : InPP (fun x => !L x) :=
  inPPRel_compl hL

/-- Unrelativized `InCoNP ⊆ InPP`. -/
theorem inCoNP_subset_inPP {L : Val → Bool} (hL : InCoNP L) : InPP L :=
  inCoNPRel_subset_inPPRel hL

/-- Unrelativized closure of `InPP` under polynomial-time many-one reductions `≤_m^p`. -/
theorem inPP_of_polyReduces {L A : Val → Bool} (hRed : PolyReduces L A) (hA : InPP A) : InPP L :=
  inPPRel_of_polyReducesRel hRed hA

/-- Unrelativized closure of `InPP` under tagged disjoint union. -/
theorem inPP_taggedUnion {A B : Val → Bool} (hA : InPP A) (hB : InPP B) :
    InPP (taggedUnion A B) :=
  inPPRel_taggedUnion hA hB

end PNP.BHW91GapPAndParityClosureCore
