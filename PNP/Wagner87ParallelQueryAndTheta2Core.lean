/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Parallel NP Queries, Adaptive Log-Query Machines, and `Θ₂^P` Closures (Wagner 1987)

This module establishes the concrete clocked machine foundation and complexity-class definitions
for Klaus W. Wagner, *"More complicated questions about maxima and minima, and some closures of
NP"*, *Theoretical Computer Science* **51**(1–2):53–80 (1987),
`doi:10.1016/0304-3975(87)90049-1`.

## Architecture

1. **Structured Bit-Tree Values (`Val`) and Concrete Clocked Transducers (`ClockedProg`):**
   - `Val` provides finite binary-tree values (`nil`, `bit b`, `pair a b`) with structural size
     `Val.size`, embedding binary words (`Word := List Bool`), unary natural numbers, lists, pairs,
     and CNF formulas with linear size, together with an explicit prefix-free binary codec
     (`encodeVal` / `decodeVal`).
   - `ClockedProg` is a concrete 11-constructor deterministic transducer syntax with step-counted
     operational semantics `execFuel : ClockedProg → Val → ℕ → Option (Val × ℕ)`. Every operation
     charges explicit operational fuel, including writing constructed pairs (`a.size + b.size + 1`),
     structural equality checks, input-size scanning, and fold accumulator updates.
   - Soundness theorems prove fuel monotonicity (`execFuel_mono`), step-budget soundness
     (`execFuel_steps_le`), and the automatic output-size bound `y.size ≤ x.size + steps`
     (`execFuel_size_le`), yielding a direct non-vacuity separation (`no_clockedProg_exp_output`).
   - `PolyClocked` packages a `ClockedProg` together with explicit polynomial constants `(c, d)`
     such that `execFuel` halts within `c * (x.size + 1) ^ d` steps on every input `x`, supported
     by a compositional combinator library for Booleans, lists, unary arithmetic, polynomials, and
     ceiling base-2 logarithms.
2. **Concrete Base Classes (`InP`, `InNP`, `InCoNP`, `PolyReduces`):**
   - Deterministic polynomial-time languages (`InP`), nondeterministic languages with concrete
     `PolyClocked` verifiers and polynomial witness-size bounds (`NPVerifier`, `InNP`), their
     complements (`InCoNP`), and polynomial-time many-one reducibility (`PolyReduces`, `≤_m^p`).
3. **Wagner's Four `Θ₂^P` Access Models:**
   - **Parallel / Truth-Table Oracle Machines (`ParallelQueryMachine`, `InPParallelNP`):**
     emits a `PolyClocked`-generated list of queries `q₁, ..., q_m` (`m ≤ poly(|x|)`) in one
     non-adaptive round and evaluates a `PolyClocked` post-processor on `(x, answers)`.
   - **Adaptive Query-Bounded Oracle Machines (`AdaptiveQueryMachine`, `InPAdaptiveNP`,
     `InPLogNP`):** makes up to `q(|x|)` adaptive oracle queries (`q(n) = c * ⌈log₂(n + 2)⌉ + c`
     for `P^{NP[O(log n)]}`).
   - **Polynomial Mind-Change / Nested Difference Closure (`altDiff`, `InBHK`,
     `InMindChangePolyNP`):** fixed-`k` Boolean hierarchy `BH_k(NP)` and polynomial-length
     descending `NP` nested-difference chains `BH_{poly}(NP)`.
   - **Odd-Maximum Witness Class (`oddMax`, `InOddMaxNP`):** languages where the largest
     `k ≤ poly(|x|)` with `(x, k) ∈ A` (for `A ∈ NP`) is odd.
4. **Closure Properties of `P^{NP_{||}}`:**
   - Proves `P ⊆ NP ⊆ P^{NP_{||}}`, `co-NP ⊆ P^{NP_{||}}`, and closure of `P^{NP_{||}}` under
     complement, union, intersection, and `≤_m^p`-reductions.

## Prior Art Credit and Scope

The complexity classes `P^{NP_{||}}`, `P^{NP[O(log n)]}`, `BH_k(NP)`, `BH_{poly}(NP)`, and
`OddMax(NP)` and their closure properties are due to Wagner (1987), Papadimitriou–Zachos (1983),
Cai–Hemachandra (1986), and Hemachandra (1987). The concrete machine model `ClockedProg` uses
structured binary-tree values with linear-time prefix-free bit-string encoding; compilation to
single-tape Turing machine transition tables is not performed in this module.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Wagner87ParallelQueryAndTheta2Core

/-! ## Section 1: Polynomial Arithmetic Helpers -/

/-- Monotonicity of `N ^ d` for `1 ≤ N` in the exponent. -/
theorem pow_le_pow_of_le {N d₁ d₂ : ℕ} (hN : 1 ≤ N) (hd : d₁ ≤ d₂) :
    N ^ d₁ ≤ N ^ d₂ :=
  Nat.pow_le_pow_right hN hd

/-- Sum of two polynomials in `N ≥ 1` is bounded by a single polynomial. -/
theorem poly_add_le {N c₁ d₁ c₂ d₂ : ℕ} (hN : 1 ≤ N) :
    c₁ * N ^ d₁ + c₂ * N ^ d₂ ≤ (c₁ + c₂) * N ^ max d₁ d₂ := by
  have h1 : c₁ * N ^ d₁ ≤ c₁ * N ^ max d₁ d₂ :=
    Nat.mul_le_mul_left c₁ (pow_le_pow_of_le hN (le_max_left d₁ d₂))
  have h2 : c₂ * N ^ d₂ ≤ c₂ * N ^ max d₁ d₂ :=
    Nat.mul_le_mul_left c₂ (pow_le_pow_of_le hN (le_max_right d₁ d₂))
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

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

/-- Linear bound inside a polynomial: `a * N + b ≤ (a + b) * N ^ 1` for `1 ≤ N`. -/
theorem linear_le_poly1 {N a b : ℕ} (hN : 1 ≤ N) :
    a * N + b ≤ (a + b) * N ^ 1 := by
  have hb : b ≤ b * N := Nat.le_mul_of_pos_right b (by omega)
  simp only [pow_one, Nat.add_mul]
  omega

/-! ## Section 2: Structured Values (`Val`), Canonical Encodings, and Bit Codec -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Concrete finite binary-tree value manipulated by `ClockedProg` machines. Lists, binary words,
unary natural numbers, pairs, and CNF formulas all embed into `Val` with linear structural size. -/
inductive Val : Type
  -- Empty atom / list terminator / unary zero.
  | nil : Val
  -- Single Boolean bit atom.
  | bit : Bool → Val
  -- Ordered pair / list cons cell.
  | pair : Val → Val → Val
  deriving DecidableEq, Repr

namespace Val

/-- Structural size of a `Val`, counting every node (`nil`, `bit`, `pair`) as `1`. -/
def size : Val → ℕ
  | .nil => 1
  | .bit _ => 1
  | .pair a b => a.size + b.size + 1

/-- Every `Val` has positive structural size (`1 ≤ v.size`). -/
theorem size_pos (v : Val) : 1 ≤ v.size := by
  cases v <;> simp [size]

/-- Boolean truth interpretation of a `Val`: `bit true` is true, all other values are false. -/
def toBool : Val → Bool
  | .bit true => true
  | _ => false

/-- `toBool` of `Val.bit b` is `b`. -/
@[simp] theorem toBool_bit (b : Bool) : (Val.bit b).toBool = b := by
  cases b <;> rfl

/-- First projection of a `Val`, returning `nil` on atoms. -/
def fst : Val → Val
  | .pair a _ => a
  | _ => .nil

/-- Second projection of a `Val`, returning `nil` on atoms. -/
def snd : Val → Val
  | .pair _ b => b
  | _ => .nil

/-- `fst` of `Val.pair a b` is `a`. -/
@[simp] theorem fst_pair (a b : Val) : (Val.pair a b).fst = a := rfl

/-- `snd` of `Val.pair a b` is `b`. -/
@[simp] theorem snd_pair (a b : Val) : (Val.pair a b).snd = b := rfl

/-- Pair predicate on `Val`. -/
def isPair : Val → Bool
  | .pair _ _ => true
  | _ => false

/-- `fst` never increases structural size. -/
theorem fst_size_le (v : Val) : v.fst.size ≤ v.size := by
  cases v with
  | nil => simp [fst, size]
  | bit _ => simp [fst, size]
  | pair a b => simp [fst, size]; omega

/-- `snd` never increases structural size. -/
theorem snd_size_le (v : Val) : v.snd.size ≤ v.size := by
  cases v with
  | nil => simp [snd, size]
  | bit _ => simp [snd, size]
  | pair a b => simp [snd, size]; omega

end Val

/-- Encode a natural number in unary as a right-nested chain of `pair nil ...`. -/
def natToVal : ℕ → Val
  | 0 => .nil
  | n + 1 => .pair .nil (natToVal n)

/-- Decode a right-nested `Val` list/unary chain to its length. -/
def valToNat : Val → ℕ
  | .pair _ t => valToNat t + 1
  | _ => 0

/-- Round-trip law: `valToNat (natToVal n) = n`. -/
@[simp] theorem valToNat_natToVal : ∀ n : ℕ, valToNat (natToVal n) = n
  | 0 => rfl
  | n + 1 => by simp [natToVal, valToNat, valToNat_natToVal n]

/-- Exact structural size of `natToVal n`: `2 * n + 1`. -/
@[simp] theorem natToVal_size : ∀ n : ℕ, (natToVal n).size = 2 * n + 1
  | 0 => rfl
  | n + 1 => by simp [natToVal, Val.size, natToVal_size n]; omega

/-- `valToNat v` is strictly bounded by `v.size`. -/
theorem valToNat_lt_size : ∀ v : Val, valToNat v < v.size
  | .nil => by simp [valToNat, Val.size]
  | .bit _ => by simp [valToNat, Val.size]
  | .pair a b => by
    have ha := a.size_pos
    have hb := valToNat_lt_size b
    simp [valToNat, Val.size]
    omega

/-- Injectivity of `natToVal`. -/
theorem natToVal_injective {m n : ℕ} (h : natToVal m = natToVal n) : m = n := by
  have := congrArg valToNat h
  simpa using this

/-- Encode a list of `Val` elements as a right-nested pair list terminated by `nil`. -/
def listToVal : List Val → Val
  | [] => .nil
  | h :: t => .pair h (listToVal t)

/-- Decode a right-nested pair list back to `List Val`. -/
def valToList : Val → List Val
  | .pair h t => h :: valToList t
  | _ => []

/-- Round-trip law: `valToList (listToVal xs) = xs`. -/
@[simp] theorem valToList_listToVal : ∀ xs : List Val, valToList (listToVal xs) = xs
  | [] => rfl
  | h :: t => by simp [listToVal, valToList, valToList_listToVal t]

/-- Length of `valToList v` equals `valToNat v`. -/
theorem valToList_length (v : Val) : (valToList v).length = valToNat v := by
  induction v with
  | nil => rfl
  | bit _ => rfl
  | pair a b _ ihb => simp [valToList, valToNat, ihb]

/-- Every element in `valToList v` has size strictly less than `v.size`. -/
theorem size_lt_of_mem_valToList {v x : Val} (hx : x ∈ valToList v) : x.size < v.size := by
  induction v with
  | nil => simp [valToList] at hx
  | bit _ => simp [valToList] at hx
  | pair a b _ ihb =>
    simp only [valToList, List.mem_cons] at hx
    rcases hx with rfl | hb
    · have := b.size_pos; simp [Val.size]; omega
    · have := a.size_pos; have := ihb hb; simp [Val.size]; omega

/-- Structural size of `listToVal xs` equals `(xs.map (fun v => v.size + 1)).sum + 1`. -/
theorem listToVal_size_eq : ∀ xs : List Val,
    (listToVal xs).size = (xs.map (fun v => v.size + 1)).sum + 1
  | [] => rfl
  | h :: t => by simp [listToVal, Val.size, listToVal_size_eq t]; omega

/-- Sum of `size + 1` over `valToList v` is strictly bounded by `v.size`. -/
theorem valToList_sum_size_lt : ∀ v : Val,
    ((valToList v).map (fun x => x.size + 1)).sum < v.size
  | .nil => by simp [valToList, Val.size]
  | .bit _ => by simp [valToList, Val.size]
  | .pair a b => by
    have hb := valToList_sum_size_lt b
    simp only [valToList, List.map_cons, List.sum_cons, Val.size]
    omega

/-- Structural size of `listToVal xs` when every element has size `≤ B`. -/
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

/-- `listToVal` of `xs ++ ys` has exact additive size `(listToVal xs).size + (listToVal ys).size - 1`. -/
theorem listToVal_append_size (xs ys : List Val) :
    (listToVal (xs ++ ys)).size + 1 = (listToVal xs).size + (listToVal ys).size := by
  induction xs with
  | nil => simp [listToVal, Val.size]; omega
  | cons h t ih => simp [listToVal, Val.size]; omega

/-- Encode a binary word `List Bool` as a `Val` list of `Val.bit` atoms. -/
def wordToVal (w : Word) : Val :=
  listToVal (w.map Val.bit)

/-- Decode a `Val` list of bits back to a `Word` (via `Val.toBool`). -/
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

/-- Prefix-free decoder for `encodeVal`, returning `(decodedVal, remainingBits)`. -/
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

/-- Linear bit-length bound for `encodeVal`: `(encodeVal v).length ≤ 3 * v.size`. -/
theorem encodeVal_length_le : ∀ v : Val, (encodeVal v).length ≤ 3 * v.size
  | .nil => by decide
  | .bit false => by decide
  | .bit true => by decide
  | .pair a b => by
    have ha := encodeVal_length_le a
    have hb := encodeVal_length_le b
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
    | succ f => rfl
  | bit b =>
    intro rest fuel hf
    cases fuel with
    | zero => simp [Val.size] at hf
    | succ f => cases b <;> rfl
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

/-- `encodeVal` has length at least `v.size`. -/
theorem size_le_encodeVal_length : ∀ v : Val, v.size ≤ (encodeVal v).length
  | .nil => by decide
  | .bit false => by decide
  | .bit true => by decide
  | .pair a b => by
    have ha := size_le_encodeVal_length a
    have hb := size_le_encodeVal_length b
    simp [encodeVal, Val.size]
    omega

/-- Round-trip law: `decodeVal (encodeVal v) = some v`. -/
theorem decodeVal_encodeVal (v : Val) : decodeVal (encodeVal v) = some v := by
  unfold decodeVal
  have h := decodeValAux_encodeVal v [] (encodeVal v).length (size_le_encodeVal_length v)
  rw [List.append_nil] at h
  rw [h]

/-! ## Section 3: Concrete Clocked Polynomial-Time Transducer Machine (`ClockedProg`) -/

/-- Concrete syntactic language of deterministic clocked transducers over `Val`.
Every constructor executes with explicit operational fuel in `execFuel`. -/
inductive ClockedProg : Type
  -- Identity: returns input `x` (cost `1`).
  | id : ClockedProg
  -- Constant value `v` (cost `v.size`).
  | const : Val → ClockedProg
  -- First projection `x.fst` (cost `1`).
  | fst : ClockedProg
  -- Second projection `x.snd` (cost `1`).
  | snd : ClockedProg
  -- Pair construction `Val.pair (p x) (q x)` (charges writing both components).
  | mkPair : ClockedProg → ClockedProg → ClockedProg
  -- Sequential composition `p (q x)`.
  | comp : ClockedProg → ClockedProg → ClockedProg
  -- Conditional branch: `if (c x).toBool then t x else e x`.
  | cond : ClockedProg → ClockedProg → ClockedProg → ClockedProg
  -- Structural equality test `Val.bit (p x == q x)` (charges linear scan of both values).
  | eqVal : ClockedProg → ClockedProg → ClockedProg
  -- Pair discriminator `Val.bit x.isPair` (cost `1`).
  | isPair : ClockedProg
  -- Input size scanner `natToVal x.size` (cost `2 * x.size + 1`).
  | sizeUnary : ClockedProg
  -- Right-nested list fold over `x.fst` with environment `x.snd`:
  -- initializes `acc ← init x.snd`, then for each element `h` of `x.fst` updates
  -- `acc ← step (Val.pair h (Val.pair acc x.snd))`, charging `acc'.size + 1` per iteration.
  | fold : ClockedProg → ClockedProg → ClockedProg
  deriving DecidableEq, Repr

/-- Helper executing the loop phase of `ClockedProg.fold` over a `Val`-encoded list `xs`,
threading accumulator `acc` and environment `env` under explicit fuel budget `fuel`. -/
def execFoldAux (evalStep : Val → ℕ → Option (Val × ℕ)) (env : Val) :
    Val → Val → ℕ → Option (Val × ℕ)
  | .pair h t, acc, fuel =>
    match evalStep (.pair h (.pair acc env)) fuel with
    | none => none
    | some (acc', s₁) =>
      let writeCost := acc'.size + 1
      if s₁ + writeCost ≤ fuel then
        match execFoldAux evalStep env t acc' (fuel - (s₁ + writeCost)) with
        | none => none
        | some (res, s₂) => some (res, s₁ + writeCost + s₂)
      else
        none
  | _, acc, fuel =>
    if 1 ≤ fuel then some (acc, 1) else none

/-- Step-counted operational semantics of `ClockedProg`. Returns `some (out, steps)` iff the
program completes within `fuel` operational steps, and `none` on timeout. -/
def execFuel : ClockedProg → Val → ℕ → Option (Val × ℕ)
  | .id, x, fuel =>
    if 1 ≤ fuel then some (x, 1) else none
  | .const v, _, fuel =>
    if v.size ≤ fuel then some (v, v.size) else none
  | .fst, x, fuel =>
    if 1 ≤ fuel then some (x.fst, 1) else none
  | .snd, x, fuel =>
    if 1 ≤ fuel then some (x.snd, 1) else none
  | .mkPair p q, x, fuel =>
    match execFuel p x fuel with
    | none => none
    | some (a, s₁) =>
      match execFuel q x (fuel - s₁) with
      | none => none
      | some (b, s₂) =>
        let cost := s₁ + s₂ + a.size + b.size + 1
        if cost ≤ fuel then some (.pair a b, cost) else none
  | .comp p q, x, fuel =>
    match execFuel q x fuel with
    | none => none
    | some (z, s₁) =>
      match execFuel p z (fuel - s₁) with
      | none => none
      | some (y, s₂) =>
        if s₁ + s₂ ≤ fuel then some (y, s₁ + s₂) else none
  | .cond c t e, x, fuel =>
    match execFuel c x fuel with
    | none => none
    | some (cv, s₁) =>
      if s₁ + 1 ≤ fuel then
        if cv.toBool then
          match execFuel t x (fuel - (s₁ + 1)) with
          | none => none
          | some (y, s₂) => some (y, s₁ + 1 + s₂)
        else
          match execFuel e x (fuel - (s₁ + 1)) with
          | none => none
          | some (y, s₂) => some (y, s₁ + 1 + s₂)
      else
        none
  | .eqVal p q, x, fuel =>
    match execFuel p x fuel with
    | none => none
    | some (a, s₁) =>
      match execFuel q x (fuel - s₁) with
      | none => none
      | some (b, s₂) =>
        let cost := s₁ + s₂ + a.size + b.size + 1
        if cost ≤ fuel then some (.bit (decide (a = b)), cost) else none
  | .isPair, x, fuel =>
    if 1 ≤ fuel then some (.bit x.isPair, 1) else none
  | .sizeUnary, x, fuel =>
    let cost := 2 * x.size + 1
    if cost ≤ fuel then some (natToVal x.size, cost) else none
  | .fold init step, x, fuel =>
    match execFuel init x.snd fuel with
    | none => none
    | some (acc₀, s₀) =>
      match execFoldAux (execFuel step) x.snd x.fst acc₀ (fuel - s₀) with
      | none => none
      | some (res, s₁) =>
        if s₀ + s₁ ≤ fuel then some (res, s₀ + s₁) else none

/-- Step count reported by `execFoldAux` never exceeds its supplied fuel. -/
theorem execFoldAux_steps_le {evalStep : Val → ℕ → Option (Val × ℕ)} {env xs acc : Val}
    {fuel : ℕ} {res : Val} {s : ℕ}
    (h : execFoldAux evalStep env xs acc fuel = some (res, s)) : s ≤ fuel := by
  induction xs generalizing acc fuel res s with
  | nil =>
    simp only [execFoldAux] at h
    split_ifs at h with hf
    cases h; exact hf
  | bit b =>
    simp only [execFoldAux] at h
    split_ifs at h with hf
    cases h; exact hf
  | pair h0 t _ iht =>
    simp only [execFoldAux] at h
    cases hs : evalStep (.pair h0 (.pair acc env)) fuel with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨acc', s₁⟩
      simp only [hs] at h
      split_ifs at h with hle
      cases hr : execFoldAux evalStep env t acc' (fuel - (s₁ + (acc'.size + 1))) with
      | none => simp [hr] at h
      | some p2 =>
        rcases p2 with ⟨res', s₂⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hs₂ := iht hr
        omega

/-- Operational step count reported by `execFuel` never exceeds the supplied fuel budget. -/
theorem execFuel_steps_le (p : ClockedProg) :
    ∀ {x : Val} {fuel : ℕ} {y : Val} {s : ℕ},
      execFuel p x fuel = some (y, s) → s ≤ fuel := by
  induction p with
  | id =>
    intro x fuel y s h; simp only [execFuel] at h; split_ifs at h with hf; cases h; exact hf
  | const v =>
    intro x fuel y s h; simp only [execFuel] at h; split_ifs at h with hf; cases h; exact hf
  | fst =>
    intro x fuel y s h; simp only [execFuel] at h; split_ifs at h with hf; cases h; exact hf
  | snd =>
    intro x fuel y s h; simp only [execFuel] at h; split_ifs at h with hf; cases h; exact hf
  | mkPair p q _ _ =>
    intro x fuel y s h
    simp only [execFuel] at h
    cases hp : execFuel p x fuel with
    | none => simp [hp] at h
    | some r1 =>
      rcases r1 with ⟨a, s₁⟩; simp only [hp] at h
      cases hq : execFuel q x (fuel - s₁) with
      | none => simp [hq] at h
      | some r2 =>
        rcases r2 with ⟨b, s₂⟩; simp only [hq] at h
        split_ifs at h with hc; cases h; exact hc
  | comp p q _ _ =>
    intro x fuel y s h
    simp only [execFuel] at h
    cases hq : execFuel q x fuel with
    | none => simp [hq] at h
    | some r1 =>
      rcases r1 with ⟨z, s₁⟩; simp only [hq] at h
      cases hp : execFuel p z (fuel - s₁) with
      | none => simp [hp] at h
      | some r2 =>
        rcases r2 with ⟨y', s₂⟩; simp only [hp] at h
        split_ifs at h with hc; cases h; exact hc
  | cond c t e _ iht ihe =>
    intro x fuel y s h
    simp only [execFuel] at h
    cases hc : execFuel c x fuel with
    | none => simp [hc] at h
    | some r1 =>
      rcases r1 with ⟨cv, s₁⟩; simp only [hc] at h
      split_ifs at h with hle hb
      · cases ht : execFuel t x (fuel - (s₁ + 1)) with
        | none => simp [ht] at h
        | some r2 =>
          rcases r2 with ⟨y', s₂⟩; simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hs₂ := iht ht; omega
      · cases he : execFuel e x (fuel - (s₁ + 1)) with
        | none => simp [he] at h
        | some r2 =>
          rcases r2 with ⟨y', s₂⟩; simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hs₂ := ihe he; omega
  | eqVal p q _ _ =>
    intro x fuel y s h
    simp only [execFuel] at h
    cases hp : execFuel p x fuel with
    | none => simp [hp] at h
    | some r1 =>
      rcases r1 with ⟨a, s₁⟩; simp only [hp] at h
      cases hq : execFuel q x (fuel - s₁) with
      | none => simp [hq] at h
      | some r2 =>
        rcases r2 with ⟨b, s₂⟩; simp only [hq] at h
        split_ifs at h with hc; cases h; exact hc
  | isPair =>
    intro x fuel y s h; simp only [execFuel] at h; split_ifs at h with hf; cases h; exact hf
  | sizeUnary =>
    intro x fuel y s h; simp only [execFuel] at h; split_ifs at h with hf; cases h; exact hf
  | fold init step _ _ =>
    intro x fuel y s h
    simp only [execFuel] at h
    cases hi : execFuel init x.snd fuel with
    | none => simp [hi] at h
    | some r0 =>
      rcases r0 with ⟨acc₀, s₀⟩; simp only [hi] at h
      cases hf : execFoldAux (execFuel step) x.snd x.fst acc₀ (fuel - s₀) with
      | none => simp [hf] at h
      | some r1 =>
        rcases r1 with ⟨res, s₁⟩; simp only [hf] at h
        split_ifs at h with hc; cases h; exact hc

/-- Fuel monotonicity for `execFoldAux`. -/
theorem execFoldAux_mono {evalStep : Val → ℕ → Option (Val × ℕ)} {env xs acc : Val}
    {f₁ f₂ : ℕ} {res : Val} {s : ℕ}
    (hMono : ∀ v a b y st, a ≤ b → evalStep v a = some (y, st) → evalStep v b = some (y, st))
    (hle : f₁ ≤ f₂)
    (h : execFoldAux evalStep env xs acc f₁ = some (res, s)) :
    execFoldAux evalStep env xs acc f₂ = some (res, s) := by
  induction xs generalizing acc f₁ f₂ res s with
  | nil =>
    simp only [execFoldAux] at h ⊢
    split_ifs at h with hf; cases h
    have hf2 : 1 ≤ f₂ := le_trans hf hle
    simp [hf2]
  | bit b =>
    simp only [execFoldAux] at h ⊢
    split_ifs at h with hf; cases h
    have hf2 : 1 ≤ f₂ := le_trans hf hle
    simp [hf2]
  | pair h0 t _ iht =>
    simp only [execFoldAux] at h ⊢
    cases hs : evalStep (.pair h0 (.pair acc env)) f₁ with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨acc', s₁⟩
      simp only [hs] at h
      split_ifs at h with hc
      cases hr : execFoldAux evalStep env t acc' (f₁ - (s₁ + (acc'.size + 1))) with
      | none => simp [hr] at h
      | some p2 =>
        rcases p2 with ⟨res', s₂⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rw [hMono _ f₁ f₂ _ _ hle hs]
        have hc2 : s₁ + (acc'.size + 1) ≤ f₂ := le_trans hc hle
        simp only [hc2, ↓reduceIte]
        rw [iht (Nat.sub_le_sub_right hle _) hr]

/-- Fuel monotonicity of `execFuel`: increasing fuel never alters the output or step count. -/
theorem execFuel_mono (p : ClockedProg) :
    ∀ {x : Val} {f₁ f₂ : ℕ} {y : Val} {s : ℕ},
      f₁ ≤ f₂ → execFuel p x f₁ = some (y, s) → execFuel p x f₂ = some (y, s) := by
  induction p with
  | id =>
    intro x f₁ f₂ y s hle h; simp only [execFuel] at h ⊢
    split_ifs at h with hf; cases h; simp [le_trans hf hle]
  | const v =>
    intro x f₁ f₂ y s hle h; simp only [execFuel] at h ⊢
    split_ifs at h with hf; cases h; simp [le_trans hf hle]
  | fst =>
    intro x f₁ f₂ y s hle h; simp only [execFuel] at h ⊢
    split_ifs at h with hf; cases h; simp [le_trans hf hle]
  | snd =>
    intro x f₁ f₂ y s hle h; simp only [execFuel] at h ⊢
    split_ifs at h with hf; cases h; simp [le_trans hf hle]
  | mkPair p q ihp ihq =>
    intro x f₁ f₂ y s hle h; simp only [execFuel] at h ⊢
    cases hp : execFuel p x f₁ with
    | none => simp [hp] at h
    | some r1 =>
      rcases r1 with ⟨a, s₁⟩; simp only [hp] at h
      cases hq : execFuel q x (f₁ - s₁) with
      | none => simp [hq] at h
      | some r2 =>
        rcases r2 with ⟨b, s₂⟩; simp only [hq] at h
        split_ifs at h with hc; cases h
        rw [ihp hle hp]; dsimp only
        rw [ihq (Nat.sub_le_sub_right hle s₁) hq]
        simp [le_trans hc hle]
  | comp p q ihp ihq =>
    intro x f₁ f₂ y s hle h; simp only [execFuel] at h ⊢
    cases hq : execFuel q x f₁ with
    | none => simp [hq] at h
    | some r1 =>
      rcases r1 with ⟨z, s₁⟩; simp only [hq] at h
      cases hp : execFuel p z (f₁ - s₁) with
      | none => simp [hp] at h
      | some r2 =>
        rcases r2 with ⟨y', s₂⟩; simp only [hp] at h
        split_ifs at h with hc; cases h
        rw [ihq hle hq]; dsimp only
        rw [ihp (Nat.sub_le_sub_right hle s₁) hp]
        simp [le_trans hc hle]
  | cond c t e ihc iht ihe =>
    intro x f₁ f₂ y s hle h; simp only [execFuel] at h ⊢
    cases hc : execFuel c x f₁ with
    | none => simp [hc] at h
    | some r1 =>
      rcases r1 with ⟨cv, s₁⟩; simp only [hc] at h
      split_ifs at h with hs1 hb
      · rw [ihc hle hc]; dsimp only
        have hs2 : s₁ + 1 ≤ f₂ := le_trans hs1 hle
        simp only [hs2, hb, ↓reduceIte]
        cases ht : execFuel t x (f₁ - (s₁ + 1)) with
        | none => simp [ht] at h
        | some r2 =>
          rcases r2 with ⟨y', s₂⟩; simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [iht (Nat.sub_le_sub_right hle _) ht]
      · rw [ihc hle hc]; dsimp only
        have hs2 : s₁ + 1 ≤ f₂ := le_trans hs1 hle
        have hbf : cv.toBool = false := Bool.eq_false_iff.mpr hb
        simp only [hs2, hbf, Bool.false_eq_true, ↓reduceIte]
        cases he : execFuel e x (f₁ - (s₁ + 1)) with
        | none => simp [he] at h
        | some r2 =>
          rcases r2 with ⟨y', s₂⟩; simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rw [ihe (Nat.sub_le_sub_right hle _) he]
  | eqVal p q ihp ihq =>
    intro x f₁ f₂ y s hle h; simp only [execFuel] at h ⊢
    cases hp : execFuel p x f₁ with
    | none => simp [hp] at h
    | some r1 =>
      rcases r1 with ⟨a, s₁⟩; simp only [hp] at h
      cases hq : execFuel q x (f₁ - s₁) with
      | none => simp [hq] at h
      | some r2 =>
        rcases r2 with ⟨b, s₂⟩; simp only [hq] at h
        split_ifs at h with hc; cases h
        rw [ihp hle hp]; dsimp only
        rw [ihq (Nat.sub_le_sub_right hle s₁) hq]
        simp [le_trans hc hle]
  | isPair =>
    intro x f₁ f₂ y s hle h; simp only [execFuel] at h ⊢
    split_ifs at h with hf; cases h; simp [le_trans hf hle]
  | sizeUnary =>
    intro x f₁ f₂ y s hle h; simp only [execFuel] at h ⊢
    split_ifs at h with hf; cases h; simp [le_trans hf hle]
  | fold init step ihi ihs =>
    intro x f₁ f₂ y s hle h; simp only [execFuel] at h ⊢
    cases hi : execFuel init x.snd f₁ with
    | none => simp [hi] at h
    | some r0 =>
      rcases r0 with ⟨acc₀, s₀⟩; simp only [hi] at h
      cases hf : execFoldAux (execFuel step) x.snd x.fst acc₀ (f₁ - s₀) with
      | none => simp [hf] at h
      | some r1 =>
        rcases r1 with ⟨res, s₁⟩; simp only [hf] at h
        split_ifs at h with hc; cases h
        rw [ihi hle hi]; dsimp only
        have hf2 : execFoldAux (execFuel step) x.snd x.fst acc₀ (f₂ - s₀) = some (y, s₁) :=
          execFoldAux_mono (fun _ _ _ _ _ h' => ihs h') (Nat.sub_le_sub_right hle s₀) hf
        rw [hf2]; dsimp only
        simp [le_trans hc hle]

/-- Determinism of `execFuel`: two succeeding runs on the same `(p, x)` return identical `(y, s)`. -/
theorem execFuel_unique {p : ClockedProg} {x y₁ y₂ : Val} {f₁ f₂ s₁ s₂ : ℕ}
    (h₁ : execFuel p x f₁ = some (y₁, s₁)) (h₂ : execFuel p x f₂ = some (y₂, s₂)) :
    y₁ = y₂ ∧ s₁ = s₂ := by
  have hm₁ := execFuel_mono p (le_max_left f₁ f₂) h₁
  have hm₂ := execFuel_mono p (le_max_right f₁ f₂) h₂
  rw [hm₁] at hm₂
  exact Prod.mk.inj (Option.some.inj hm₂)

/-- Output-size invariant for `execFoldAux`: `res.size ≤ acc.size + s`. -/
theorem execFoldAux_size_le {evalStep : Val → ℕ → Option (Val × ℕ)} {env xs acc : Val}
    {fuel : ℕ} {res : Val} {s : ℕ}
    (h : execFoldAux evalStep env xs acc fuel = some (res, s)) :
    res.size ≤ acc.size + s := by
  induction xs generalizing acc fuel res s with
  | nil =>
    simp only [execFoldAux] at h; split_ifs at h; cases h; omega
  | bit b =>
    simp only [execFoldAux] at h; split_ifs at h; cases h; omega
  | pair h0 t _ iht =>
    simp only [execFoldAux] at h
    cases hs : evalStep (.pair h0 (.pair acc env)) fuel with
    | none => simp [hs] at h
    | some p =>
      rcases p with ⟨acc', s₁⟩; simp only [hs] at h
      split_ifs at h with hc
      cases hr : execFoldAux evalStep env t acc' (fuel - (s₁ + (acc'.size + 1))) with
      | none => simp [hr] at h
      | some p2 =>
        rcases p2 with ⟨res', s₂⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hrec := iht hr
        omega

/-- **Fundamental Output-Size Bound (`execFuel_size_le`):** every halted execution of a
`ClockedProg` satisfies `y.size ≤ x.size + steps`. -/
theorem execFuel_size_le (p : ClockedProg) :
    ∀ {x : Val} {fuel : ℕ} {y : Val} {s : ℕ},
      execFuel p x fuel = some (y, s) → y.size ≤ x.size + s := by
  induction p with
  | id =>
    intro x fuel y s h; simp only [execFuel] at h; split_ifs at h; cases h; omega
  | const v =>
    intro x fuel y s h; simp only [execFuel] at h; split_ifs at h; cases h; omega
  | fst =>
    intro x fuel y s h; simp only [execFuel] at h; split_ifs at h; cases h
    have := x.fst_size_le; omega
  | snd =>
    intro x fuel y s h; simp only [execFuel] at h; split_ifs at h; cases h
    have := x.snd_size_le; omega
  | mkPair p q _ _ =>
    intro x fuel y s h; simp only [execFuel] at h
    cases hp : execFuel p x fuel with
    | none => simp [hp] at h
    | some r1 =>
      rcases r1 with ⟨a, s₁⟩; simp only [hp] at h
      cases hq : execFuel q x (fuel - s₁) with
      | none => simp [hq] at h
      | some r2 =>
        rcases r2 with ⟨b, s₂⟩; simp only [hq] at h
        split_ifs at h; cases h; simp [Val.size]; omega
  | comp p q ihp ihq =>
    intro x fuel y s h; simp only [execFuel] at h
    cases hq : execFuel q x fuel with
    | none => simp [hq] at h
    | some r1 =>
      rcases r1 with ⟨z, s₁⟩; simp only [hq] at h
      cases hp : execFuel p z (fuel - s₁) with
      | none => simp [hp] at h
      | some r2 =>
        rcases r2 with ⟨y', s₂⟩; simp only [hp] at h
        split_ifs at h; cases h
        have h1 := ihq hq; have h2 := ihp hp; omega
  | cond c t e _ iht ihe =>
    intro x fuel y s h; simp only [execFuel] at h
    cases hc : execFuel c x fuel with
    | none => simp [hc] at h
    | some r1 =>
      rcases r1 with ⟨cv, s₁⟩; simp only [hc] at h
      split_ifs at h with hle hb
      · cases ht : execFuel t x (fuel - (s₁ + 1)) with
        | none => simp [ht] at h
        | some r2 =>
          rcases r2 with ⟨y', s₂⟩; simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have h2 := iht ht; omega
      · cases he : execFuel e x (fuel - (s₁ + 1)) with
        | none => simp [he] at h
        | some r2 =>
          rcases r2 with ⟨y', s₂⟩; simp only [he, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have h2 := ihe he; omega
  | eqVal p q _ _ =>
    intro x fuel y s h; simp only [execFuel] at h
    cases hp : execFuel p x fuel with
    | none => simp [hp] at h
    | some r1 =>
      rcases r1 with ⟨a, s₁⟩; simp only [hp] at h
      cases hq : execFuel q x (fuel - s₁) with
      | none => simp [hq] at h
      | some r2 =>
        rcases r2 with ⟨b, s₂⟩; simp only [hq] at h
        split_ifs at h; cases h; simp [Val.size]; omega
  | isPair =>
    intro x fuel y s h; simp only [execFuel] at h; split_ifs at h; cases h; simp [Val.size]
  | sizeUnary =>
    intro x fuel y s h; simp only [execFuel] at h; split_ifs at h; cases h
    simp [natToVal_size]
  | fold init step ihi _ =>
    intro x fuel y s h; simp only [execFuel] at h
    cases hi : execFuel init x.snd fuel with
    | none => simp [hi] at h
    | some r0 =>
      rcases r0 with ⟨acc₀, s₀⟩; simp only [hi] at h
      cases hf : execFoldAux (execFuel step) x.snd x.fst acc₀ (fuel - s₀) with
      | none => simp [hf] at h
      | some r1 =>
        rcases r1 with ⟨res, s₁⟩; simp only [hf] at h
        split_ifs at h; cases h
        have h0 := ihi hi
        have h1 := execFoldAux_size_le hf
        have hsnd := x.snd_size_le
        omega

/-- **Concrete Non-Vacuity Theorem (`no_clockedProg_exp_output`):** no `ClockedProg` with
fuel budget `fuel` can produce an output of structural size exceeding `x.size + fuel`. -/
theorem no_clockedProg_exp_output (p : ClockedProg) (x y : Val) (fuel s : ℕ)
    (h : execFuel p x fuel = some (y, s)) :
    y.size ≤ x.size + fuel :=
  le_trans (execFuel_size_le p h) (Nat.add_le_add_left (execFuel_steps_le p h) x.size)

/-! ## Section 4: Concrete Clocked Polynomial-Time Transducers (`PolyClocked`) -/

/-- A concrete clocked polynomial-time transducer: a syntactic `ClockedProg` equipped with an
explicit polynomial step bound `c * (x.size + 1) ^ d` and its total semantics `eval : Val → Val`. -/
structure PolyClocked where
  -- Underlying syntactic clocked program.
  prog : ClockedProg
  -- Polynomial multiplicative constant.
  c : ℕ
  -- Polynomial degree.
  d : ℕ
  -- Semantic function computed by `prog` within the polynomial clock.
  eval : Val → Val
  -- Operational soundness: `prog` halts with `eval x` within `c * (x.size + 1) ^ d` steps.
  halts : ∀ x : Val, ∃ s : ℕ, execFuel prog x (c * (x.size + 1) ^ d) = some (eval x, s)

namespace PolyClocked

/-- Boolean output extracted from a `PolyClocked` transducer. -/
def evalBool (f : PolyClocked) (x : Val) : Bool := (f.eval x).toBool

/-- Automatic polynomial output-size bound for every `PolyClocked` transducer. -/
theorem eval_size_le (f : PolyClocked) (x : Val) :
    (f.eval x).size ≤ (f.c + 1) * (x.size + 1) ^ (max f.d 1) := by
  obtain ⟨s, hs⟩ := f.halts x
  have h1 : (f.eval x).size ≤ x.size + f.c * (x.size + 1) ^ f.d :=
    no_clockedProg_exp_output f.prog x (f.eval x) _ s hs
  have hN : 1 ≤ x.size + 1 := by omega
  have h2 : f.c * (x.size + 1) ^ f.d + 1 * (x.size + 1) ^ 1 ≤
      (f.c + 1) * (x.size + 1) ^ max f.d 1 := poly_add_le hN
  simp only [one_mul, pow_one] at h2
  omega

/-- Convenience wrapper for running `f.prog` with any fuel at least `f.c * (x.size + 1) ^ f.d`. -/
theorem halts_of_ge (f : PolyClocked) (x : Val) {fuel : ℕ}
    (hf : f.c * (x.size + 1) ^ f.d ≤ fuel) :
    ∃ s : ℕ, s ≤ f.c * (x.size + 1) ^ f.d ∧ execFuel f.prog x fuel = some (f.eval x, s) := by
  obtain ⟨s, hs⟩ := f.halts x
  exact ⟨s, execFuel_steps_le f.prog hs, execFuel_mono f.prog hf hs⟩

/-- Extensionality helper: replace `eval` by a provably equal function. -/
def ofEq (f : PolyClocked) (g : Val → Val) (hg : ∀ x, f.eval x = g x) : PolyClocked where
  prog := f.prog
  c := f.c
  d := f.d
  eval := g
  halts := fun x => by rw [← hg x]; exact f.halts x

/-- Identity transducer (`x ↦ x`) in 1 step. -/
def id : PolyClocked where
  prog := .id
  c := 1
  d := 0
  eval := fun x => x
  halts := fun x => ⟨1, by simp [execFuel]⟩

/-- Constant transducer (`x ↦ v`) in `v.size` steps. -/
def const (v : Val) : PolyClocked where
  prog := .const v
  c := v.size
  d := 0
  eval := fun _ => v
  halts := fun _ => ⟨v.size, by simp [execFuel]⟩

/-- First projection (`x ↦ x.fst`) in 1 step. -/
def fst : PolyClocked where
  prog := .fst
  c := 1
  d := 0
  eval := Val.fst
  halts := fun _ => ⟨1, by simp [execFuel]⟩

/-- Second projection (`x ↦ x.snd`) in 1 step. -/
def snd : PolyClocked where
  prog := .snd
  c := 1
  d := 0
  eval := Val.snd
  halts := fun _ => ⟨1, by simp [execFuel]⟩

/-- Pair discriminator (`x ↦ bit x.isPair`) in 1 step. -/
def isPair : PolyClocked where
  prog := .isPair
  c := 1
  d := 0
  eval := fun x => .bit x.isPair
  halts := fun _ => ⟨1, by simp [execFuel]⟩

/-- Input structural-size scanner (`x ↦ natToVal x.size`) in `2 * x.size + 1` steps. -/
def sizeUnary : PolyClocked where
  prog := .sizeUnary
  c := 2
  d := 1
  eval := fun x => natToVal x.size
  halts := fun x => ⟨2 * x.size + 1, by
    simp only [execFuel, pow_one]
    have hle : 2 * x.size + 1 ≤ 2 * (x.size + 1) := by omega
    simp [hle]⟩

/-- Pairing combinator (`x ↦ pair (f x) (g x)`). -/
def mkPair (f g : PolyClocked) : PolyClocked where
  prog := .mkPair f.prog g.prog
  c := 2 * f.c + 2 * g.c + 3
  d := max (max f.d g.d) 1
  eval := fun x => .pair (f.eval x) (g.eval x)
  halts := fun x => by
    let N := x.size + 1
    have hN : 1 ≤ N := by omega
    let D := max (max f.d g.d) 1
    have hfN : f.c * N ^ f.d ≤ f.c * N ^ D :=
      Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hgN : g.c * N ^ g.d ≤ g.c * N ^ D :=
      Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hN1 : N ≤ N ^ D := by
      have h1 : N ^ 1 ≤ N ^ D := pow_le_pow_of_le hN (le_max_right (max f.d g.d) 1)
      simpa [pow_one] using h1
    have h1N : 1 ≤ N ^ D := Nat.one_le_pow D N hN
    let F := (2 * f.c + 2 * g.c + 3) * N ^ D
    have hF_f : f.c * N ^ f.d ≤ F :=
      le_trans hfN (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨s₁, hs₁le, hs₁⟩ := f.halts_of_ge x hF_f
    have hs₁D : s₁ ≤ f.c * N ^ D := le_trans hs₁le hfN
    have hF_g : g.c * N ^ g.d ≤ F - s₁ := by
      have : (f.c + g.c) * N ^ D ≤ F := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this; omega
    obtain ⟨s₂, hs₂le, hs₂⟩ := g.halts_of_ge x hF_g
    have hs₂D : s₂ ≤ g.c * N ^ D := le_trans hs₂le hgN
    have ha : (f.eval x).size ≤ x.size + s₁ := execFuel_size_le f.prog hs₁
    have hb : (g.eval x).size ≤ x.size + s₂ := execFuel_size_le g.prog hs₂
    have hcost : s₁ + s₂ + (f.eval x).size + (g.eval x).size + 1 ≤ F := by
      have hFexp : F = 2 * (f.c * N ^ D) + 2 * (g.c * N ^ D) + 2 * N ^ D + N ^ D := by
        dsimp [F]; ring
      dsimp only [N] at hN1 hFexp hfN hgN h1N hs₁D hs₂D ⊢; omega
    exact ⟨s₁ + s₂ + (f.eval x).size + (g.eval x).size + 1, by
      change execFuel (.mkPair f.prog g.prog) x F = _
      simp [execFuel, hs₁, hs₂, hcost]⟩

/-- Structural equality combinator (`x ↦ bit (decide (f x = g x))`). -/
def eqVal (f g : PolyClocked) : PolyClocked where
  prog := .eqVal f.prog g.prog
  c := 2 * f.c + 2 * g.c + 3
  d := max (max f.d g.d) 1
  eval := fun x => .bit (decide (f.eval x = g.eval x))
  halts := fun x => by
    let N := x.size + 1
    have hN : 1 ≤ N := by omega
    let D := max (max f.d g.d) 1
    have hfN : f.c * N ^ f.d ≤ f.c * N ^ D :=
      Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hgN : g.c * N ^ g.d ≤ g.c * N ^ D :=
      Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hN1 : N ≤ N ^ D := by
      have h1 : N ^ 1 ≤ N ^ D := pow_le_pow_of_le hN (le_max_right (max f.d g.d) 1)
      simpa [pow_one] using h1
    have h1N : 1 ≤ N ^ D := Nat.one_le_pow D N hN
    let F := (2 * f.c + 2 * g.c + 3) * N ^ D
    have hF_f : f.c * N ^ f.d ≤ F :=
      le_trans hfN (Nat.mul_le_mul_right _ (by omega))
    obtain ⟨s₁, hs₁le, hs₁⟩ := f.halts_of_ge x hF_f
    have hs₁D : s₁ ≤ f.c * N ^ D := le_trans hs₁le hfN
    have hF_g : g.c * N ^ g.d ≤ F - s₁ := by
      have : (f.c + g.c) * N ^ D ≤ F := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul] at this; omega
    obtain ⟨s₂, hs₂le, hs₂⟩ := g.halts_of_ge x hF_g
    have hs₂D : s₂ ≤ g.c * N ^ D := le_trans hs₂le hgN
    have ha : (f.eval x).size ≤ x.size + s₁ := execFuel_size_le f.prog hs₁
    have hb : (g.eval x).size ≤ x.size + s₂ := execFuel_size_le g.prog hs₂
    have hcost : s₁ + s₂ + (f.eval x).size + (g.eval x).size + 1 ≤ F := by
      have hFexp : F = 2 * (f.c * N ^ D) + 2 * (g.c * N ^ D) + 2 * N ^ D + N ^ D := by
        dsimp [F]; ring
      dsimp only [N] at hN1 hFexp hfN hgN h1N hs₁D hs₂D ⊢; omega
    exact ⟨s₁ + s₂ + (f.eval x).size + (g.eval x).size + 1, by
      change execFuel (.eqVal f.prog g.prog) x F = _
      simp [execFuel, hs₁, hs₂, hcost]⟩

/-- Sequential composition (`x ↦ f (g x)`). -/
def comp (f g : PolyClocked) : PolyClocked where
  prog := .comp f.prog g.prog
  c := g.c + f.c * (g.c + 2) ^ f.d
  d := max g.d (max g.d 1 * f.d)
  eval := fun x => f.eval (g.eval x)
  halts := fun x => by
    let N := x.size + 1
    have hN : 1 ≤ N := by omega
    let dg1 := max g.d 1
    let D := max g.d (dg1 * f.d)
    let C := g.c + f.c * (g.c + 2) ^ f.d
    have hgN : g.c * N ^ g.d ≤ g.c * N ^ D :=
      Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_max_left _ _))
    have hF_g : g.c * N ^ g.d ≤ C * N ^ D :=
      le_trans hgN (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    obtain ⟨s₁, hs₁le, hs₁⟩ := g.halts_of_ge x hF_g
    have hgz : (g.eval x).size + 1 ≤ (g.c + 1) * N ^ dg1 + 1 := by
      have := g.eval_size_le x; dsimp only [N, dg1]; omega
    have hpow : ((g.eval x).size + 1) ^ f.d ≤ (g.c + 2) ^ f.d * N ^ (dg1 * f.d) := by
      calc
        ((g.eval x).size + 1) ^ f.d ≤ ((g.c + 1) * N ^ dg1 + 1) ^ f.d :=
          Nat.pow_le_pow_left hgz f.d
        _ ≤ (g.c + 1 + 1) ^ f.d * N ^ (dg1 * f.d) := poly_comp_pow_le hN
        _ = (g.c + 2) ^ f.d * N ^ (dg1 * f.d) := by ring
    have hfbound : f.c * ((g.eval x).size + 1) ^ f.d ≤
        f.c * (g.c + 2) ^ f.d * N ^ D := by
      calc
        f.c * ((g.eval x).size + 1) ^ f.d
            ≤ f.c * ((g.c + 2) ^ f.d * N ^ (dg1 * f.d)) := Nat.mul_le_mul_left _ hpow
        _ = f.c * (g.c + 2) ^ f.d * N ^ (dg1 * f.d) := by ring
        _ ≤ f.c * (g.c + 2) ^ f.d * N ^ D :=
          Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_max_right _ _))
    have hCexp : C * N ^ D = g.c * N ^ D + f.c * (g.c + 2) ^ f.d * N ^ D := by
      dsimp [C]; rw [Nat.add_mul]
    have hF_f : f.c * ((g.eval x).size + 1) ^ f.d ≤ C * N ^ D - s₁ := by
      have : s₁ ≤ g.c * N ^ D := le_trans hs₁le hgN
      omega
    obtain ⟨s₂, hs₂le, hs₂⟩ := f.halts_of_ge (g.eval x) hF_f
    have hsum : s₁ + s₂ ≤ C * N ^ D := by
      have h1 : s₁ ≤ g.c * N ^ D := le_trans hs₁le hgN
      have h2 : s₂ ≤ f.c * (g.c + 2) ^ f.d * N ^ D := le_trans hs₂le hfbound
      omega
    exact ⟨s₁ + s₂, by
      change execFuel (.comp f.prog g.prog) x (C * N ^ D) = _
      simp [execFuel, hs₁, hs₂, hsum]⟩

/-- Conditional branch (`if (c x).toBool then t x else e x`). -/
def cond (c t e : PolyClocked) : PolyClocked where
  prog := .cond c.prog t.prog e.prog
  c := c.c + t.c + e.c + 1
  d := max c.d (max t.d e.d)
  eval := fun x => if (c.eval x).toBool then t.eval x else e.eval x
  halts := fun x => by
    let N := x.size + 1
    have hN : 1 ≤ N := by omega
    let D := max c.d (max t.d e.d)
    let F := (c.c + t.c + e.c + 1) * N ^ D
    have hcN : c.c * N ^ c.d ≤ c.c * N ^ D :=
      Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_max_left _ _))
    have htN : t.c * N ^ t.d ≤ t.c * N ^ D :=
      Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_trans (le_max_left _ _) (le_max_right _ _)))
    have heN : e.c * N ^ e.d ≤ e.c * N ^ D :=
      Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h1N : 1 ≤ N ^ D := Nat.one_le_pow D N hN
    have hFexp : F = c.c * N ^ D + t.c * N ^ D + e.c * N ^ D + N ^ D := by
      dsimp [F]; ring
    obtain ⟨s₁, hs₁le, hs₁⟩ := c.halts_of_ge x (by omega : c.c * N ^ c.d ≤ F)
    have hs₁D : s₁ ≤ c.c * N ^ D := le_trans hs₁le hcN
    have hs1leF : s₁ + 1 ≤ F := by omega
    by_cases hb : (c.eval x).toBool = true
    · obtain ⟨s₂, hs₂le, hs₂⟩ := t.halts_of_ge x (by omega : t.c * N ^ t.d ≤ F - (s₁ + 1))
      exact ⟨s₁ + 1 + s₂, by
        change execFuel (.cond c.prog t.prog e.prog) x F = _
        simp [execFuel, hs₁, hs1leF, hb, hs₂]⟩
    · obtain ⟨s₂, hs₂le, hs₂⟩ := e.halts_of_ge x (by omega : e.c * N ^ e.d ≤ F - (s₁ + 1))
      have hbf : (c.eval x).toBool = false := Bool.eq_false_iff.mpr hb
      exact ⟨s₁ + 1 + s₂, by
        change execFuel (.cond c.prog t.prog e.prog) x F = _
        simp [execFuel, hs₁, hs1leF, hbf, hs₂]⟩

/-- Pure functional specification of `ClockedProg.fold init step`. -/
def foldVal (stepFn : Val → Val) (env : Val) : Val → Val → Val
  | .pair h t, acc => foldVal stepFn env t (stepFn (.pair h (.pair acc env)))
  | _, acc => acc

/-- Relationship between `foldVal` and `List.foldl` over `valToList xs`. -/
theorem foldVal_eq_foldl (stepFn : Val → Val) (env : Val) :
    ∀ (xs acc : Val),
      foldVal stepFn env xs acc =
        (valToList xs).foldl (fun a h => stepFn (.pair h (.pair a env))) acc
  | .nil, _ => rfl
  | .bit _, _ => rfl
  | .pair h t, acc => by
    simp only [foldVal, valToList, List.foldl_cons]
    exact foldVal_eq_foldl stepFn env t _

/-- Helper lemma proving `execFoldAux` matches `foldVal` under a uniform size bound `B` on every
intermediate accumulator along prefixes `pref <+: valToList xs`. -/
theorem execFoldAux_poly (step : PolyClocked) (env : Val) (B : ℕ) :
    ∀ (xs acc : Val) (fuel : ℕ),
      (∀ (acc' : Val) (h' : Val),
        acc'.size ≤ B → h'.size ≤ xs.size →
        step.c * ((Val.pair h' (Val.pair acc' env)).size + 1) ^ step.d ≤
          step.c * (xs.size + B + env.size + 3) ^ step.d) →
      acc.size ≤ B →
      (∀ (pref : List Val), pref <+: valToList xs →
        (pref.foldl (fun a h => step.eval (.pair h (.pair a env))) acc).size ≤ B) →
      valToNat xs * (step.c * (xs.size + B + env.size + 3) ^ step.d + B + 1) + 1 ≤ fuel →
      ∃ s : ℕ, s ≤ valToNat xs * (step.c * (xs.size + B + env.size + 3) ^ step.d + B + 1) + 1 ∧
        execFoldAux (execFuel step.prog) env xs acc fuel =
          some (foldVal step.eval env xs acc, s) := by
  intro xs
  induction xs with
  | nil =>
    intro acc fuel _ _ _ hf
    refine ⟨1, by simp [valToNat], ?_⟩
    have hf1 : 1 ≤ fuel := by simp [valToNat] at hf; omega
    simp [execFoldAux, foldVal, hf1]
  | bit b =>
    intro acc fuel _ _ _ hf
    refine ⟨1, by simp [valToNat], ?_⟩
    have hf1 : 1 ≤ fuel := by simp [valToNat] at hf; omega
    simp [execFoldAux, foldVal, hf1]
  | pair h0 t _ iht =>
    intro acc fuel hmono hacc hall hf
    set stepB := step.c * ((Val.pair h0 t).size + B + env.size + 3) ^ step.d
    have hh0 : h0.size ≤ (Val.pair h0 t).size := by simp [Val.size]; omega
    have harg : step.c * ((Val.pair h0 (Val.pair acc env)).size + 1) ^ step.d ≤ stepB :=
      hmono acc h0 hacc hh0
    have hvn : valToNat (.pair h0 t) = valToNat t + 1 := rfl
    have hf_step : step.c * ((Val.pair h0 (Val.pair acc env)).size + 1) ^ step.d ≤ fuel := by
      rw [hvn, Nat.succ_mul] at hf; omega
    obtain ⟨s₁, hs₁le, hs₁⟩ := step.halts_of_ge (.pair h0 (.pair acc env)) hf_step
    set acc' := step.eval (.pair h0 (.pair acc env))
    have hacc' : acc'.size ≤ B := by
      have h1 := hall [h0] ⟨valToList t, by simp [valToList]⟩
      simpa [acc'] using h1
    have hcost1 : s₁ + (acc'.size + 1) ≤ stepB + B + 1 := by omega
    have hcost1_le : s₁ + (acc'.size + 1) ≤ fuel := by
      rw [hvn, Nat.succ_mul] at hf; omega
    have htSize : t.size ≤ (Val.pair h0 t).size := by simp [Val.size]; omega
    set stepBt := step.c * (t.size + B + env.size + 3) ^ step.d
    have hstepBt : stepBt ≤ stepB :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have hrem : valToNat t * (stepBt + B + 1) + 1 ≤ fuel - (s₁ + (acc'.size + 1)) := by
      have hmul : valToNat t * (stepBt + B + 1) ≤ valToNat t * (stepB + B + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [hvn, Nat.succ_mul] at hf; omega
    have hmono_t : ∀ (a' h' : Val), a'.size ≤ B → h'.size ≤ t.size →
        step.c * ((Val.pair h' (Val.pair a' env)).size + 1) ^ step.d ≤ stepBt := by
      intro a' h' ha' hh'
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
      simp [Val.size]; omega
    have hall_t : ∀ (pref : List Val), pref <+: valToList t →
        (pref.foldl (fun a h => step.eval (.pair h (.pair a env))) acc').size ≤ B := by
      intro pref hpref
      rcases hpref with ⟨suf, hsuf⟩
      have h2 := hall (h0 :: pref) ⟨suf, by simp [valToList, hsuf]⟩
      simpa [acc'] using h2
    obtain ⟨s₂, hs₂le, hs₂⟩ := iht acc' (fuel - (s₁ + (acc'.size + 1))) hmono_t hacc' hall_t hrem
    have hmul : valToNat t * (stepBt + B + 1) ≤ valToNat t * (stepB + B + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    refine ⟨s₁ + (acc'.size + 1) + s₂, ?_, ?_⟩
    · rw [hvn, Nat.succ_mul]; omega
    · simp only [execFoldAux, hs₁, hcost1_le, ↓reduceIte, hs₂, foldVal, acc']

/-- **Reusable Polynomial-Time Fold Theorem (`of_fold`):** if `init` and `step` are `PolyClocked`
and every intermediate accumulator along prefixes `pref <+: valToList x.fst` stays bounded by
`cB * (x.size + 1) ^ dB`, then `ClockedProg.fold init.prog step.prog` is `PolyClocked`. -/
def of_fold (init step : PolyClocked) (cB dB : ℕ)
    (hBound : ∀ (x : Val) (pref : List Val), pref <+: valToList x.fst →
      (pref.foldl (fun a h => step.eval (.pair h (.pair a x.snd))) (init.eval x.snd)).size ≤
        cB * (x.size + 1) ^ dB) : PolyClocked where
  prog := .fold init.prog step.prog
  c := init.c + (step.c * (cB + 5) ^ step.d + cB + 2)
  d := max init.d (1 + max dB 1 * step.d + dB)
  eval := fun x => foldVal step.eval x.snd x.fst (init.eval x.snd)
  halts := fun x => by
    set N := x.size + 1
    have hN : 1 ≤ N := by omega
    set B := cB * N ^ dB
    set dB1 := max dB 1
    set D := max init.d (1 + dB1 * step.d + dB)
    set C := init.c + (step.c * (cB + 5) ^ step.d + cB + 2)
    have hD_init : init.d ≤ D := le_max_left _ _
    have hD_rhs : 1 + dB1 * step.d + dB ≤ D := le_max_right _ _
    have hsndN : x.snd.size + 1 ≤ N := by have := x.snd_size_le; omega
    have hinitB : init.c * (x.snd.size + 1) ^ init.d ≤ init.c * N ^ D := by
      calc
        init.c * (x.snd.size + 1) ^ init.d ≤ init.c * N ^ init.d :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsndN _)
        _ ≤ init.c * N ^ D := Nat.mul_le_mul_left _ (pow_le_pow_of_le hN hD_init)
    have hF_init : init.c * (x.snd.size + 1) ^ init.d ≤ C * N ^ D :=
      le_trans hinitB (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    obtain ⟨s₀, hs₀le, hs₀⟩ := init.halts_of_ge x.snd hF_init
    have hB_le : B ≤ cB * N ^ dB1 := Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_max_left _ _))
    have hN_le : N ≤ N ^ dB1 := by
      have h1 : N ^ 1 ≤ N ^ dB1 := pow_le_pow_of_le hN (le_max_right dB 1)
      simpa [pow_one] using h1
    have harg_base : x.fst.size + B + x.snd.size + 3 ≤ (cB + 5) * N ^ dB1 := by
      have hf1 := x.fst_size_le; have hs1 := x.snd_size_le
      have h5 : (cB + 5) * N ^ dB1 = cB * N ^ dB1 + 5 * N ^ dB1 := Nat.add_mul cB 5 _
      omega
    have hstepB : step.c * (x.fst.size + B + x.snd.size + 3) ^ step.d ≤
        step.c * (cB + 5) ^ step.d * N ^ (dB1 * step.d) := by
      calc
        step.c * (x.fst.size + B + x.snd.size + 3) ^ step.d
            ≤ step.c * ((cB + 5) * N ^ dB1) ^ step.d :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg_base _)
        _ = step.c * ((cB + 5) ^ step.d * (N ^ dB1) ^ step.d) := by rw [Nat.mul_pow]
        _ = step.c * (cB + 5) ^ step.d * N ^ (dB1 * step.d) := by rw [← Nat.pow_mul]; ring
    have hvn : valToNat x.fst ≤ N := by
      have h1 := valToNat_lt_size x.fst; have h2 := x.fst_size_le; omega
    have h1N : 1 ≤ N ^ (dB1 * step.d + dB) := Nat.one_le_pow _ N hN
    have hNd1 : N ^ (dB1 * step.d) ≤ N ^ (dB1 * step.d + dB) :=
      pow_le_pow_of_le hN (Nat.le_add_right _ _)
    have hNd2 : N ^ dB ≤ N ^ (dB1 * step.d + dB) :=
      pow_le_pow_of_le hN (Nat.le_add_left _ _)
    have hperStep : step.c * (x.fst.size + B + x.snd.size + 3) ^ step.d + B + 1 ≤
        (step.c * (cB + 5) ^ step.d + cB + 1) * N ^ (dB1 * step.d + dB) := by
      have hstep' : step.c * (x.fst.size + B + x.snd.size + 3) ^ step.d ≤
          step.c * (cB + 5) ^ step.d * N ^ (dB1 * step.d + dB) :=
        le_trans hstepB (Nat.mul_le_mul_left _ hNd1)
      have hB' : B ≤ cB * N ^ (dB1 * step.d + dB) := Nat.mul_le_mul_left _ hNd2
      have hexp : (step.c * (cB + 5) ^ step.d + cB + 1) * N ^ (dB1 * step.d + dB) =
          step.c * (cB + 5) ^ step.d * N ^ (dB1 * step.d + dB) +
          cB * N ^ (dB1 * step.d + dB) + N ^ (dB1 * step.d + dB) := by ring
      omega
    have hfoldTotal :
        valToNat x.fst * (step.c * (x.fst.size + B + x.snd.size + 3) ^ step.d + B + 1) + 1 ≤
          (step.c * (cB + 5) ^ step.d + cB + 2) * N ^ D := by
      have hmul : valToNat x.fst * (step.c * (x.fst.size + B + x.snd.size + 3) ^ step.d + B + 1) ≤
          N * ((step.c * (cB + 5) ^ step.d + cB + 1) * N ^ (dB1 * step.d + dB)) :=
        Nat.mul_le_mul hvn hperStep
      have hpowEq : N * ((step.c * (cB + 5) ^ step.d + cB + 1) * N ^ (dB1 * step.d + dB)) =
          (step.c * (cB + 5) ^ step.d + cB + 1) * N ^ (1 + dB1 * step.d + dB) := by
        rw [show 1 + dB1 * step.d + dB = (dB1 * step.d + dB) + 1 by omega, pow_succ]; ring
      have hpowD : (step.c * (cB + 5) ^ step.d + cB + 1) * N ^ (1 + dB1 * step.d + dB) ≤
          (step.c * (cB + 5) ^ step.d + cB + 1) * N ^ D :=
        Nat.mul_le_mul_left _ (pow_le_pow_of_le hN hD_rhs)
      have h1ND : 1 ≤ N ^ D := Nat.one_le_pow D N hN
      have hexp : (step.c * (cB + 5) ^ step.d + cB + 2) * N ^ D =
          (step.c * (cB + 5) ^ step.d + cB + 1) * N ^ D + N ^ D := by ring
      omega
    have hrem : valToNat x.fst *
        (step.c * (x.fst.size + B + x.snd.size + 3) ^ step.d + B + 1) + 1 ≤ C * N ^ D - s₀ := by
      have hCexp : C * N ^ D = init.c * N ^ D + (step.c * (cB + 5) ^ step.d + cB + 2) * N ^ D := by
        dsimp [C]; rw [Nat.add_mul]
      omega
    have hmono : ∀ (a' h' : Val), a'.size ≤ B → h'.size ≤ x.fst.size →
        step.c * ((Val.pair h' (Val.pair a' x.snd)).size + 1) ^ step.d ≤
          step.c * (x.fst.size + B + x.snd.size + 3) ^ step.d := by
      intro a' h' ha' hh'
      refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
      simp [Val.size]; omega
    have hacc0 : (init.eval x.snd).size ≤ B := by
      simpa using hBound x [] ⟨valToList x.fst, rfl⟩
    obtain ⟨s₁, hs₁le, hs₁⟩ := execFoldAux_poly step x.snd B x.fst (init.eval x.snd)
      (C * N ^ D - s₀) hmono hacc0 (hBound x) hrem
    have hsum : s₀ + s₁ ≤ C * N ^ D := by
      have hCexp : C * N ^ D = init.c * N ^ D + (step.c * (cB + 5) ^ step.d + cB + 2) * N ^ D := by
        dsimp [C]; rw [Nat.add_mul]
      omega
    exact ⟨s₀ + s₁, by simp [execFuel, hs₀, hs₁, hsum]⟩

/-- Boolean negation combinator on `PolyClocked`. -/
def notB (f : PolyClocked) : PolyClocked :=
  (cond f (const (.bit false)) (const (.bit true))).ofEq
    (fun x => .bit !(f.eval x).toBool)
    (fun x => by simp only [cond, const]; cases (f.eval x).toBool <;> rfl)

/-- Boolean conjunction combinator on `PolyClocked`. -/
def andB (f g : PolyClocked) : PolyClocked :=
  (cond f (cond g (const (.bit true)) (const (.bit false))) (const (.bit false))).ofEq
    (fun x => .bit ((f.eval x).toBool && (g.eval x).toBool))
    (fun x => by simp only [cond, const]; cases (f.eval x).toBool <;> cases (g.eval x).toBool <;> rfl)

/-- Boolean disjunction combinator on `PolyClocked`. -/
def orB (f g : PolyClocked) : PolyClocked :=
  (cond f (const (.bit true)) (cond g (const (.bit true)) (const (.bit false)))).ofEq
    (fun x => .bit ((f.eval x).toBool || (g.eval x).toBool))
    (fun x => by simp only [cond, const]; cases (f.eval x).toBool <;> cases (g.eval x).toBool <;> rfl)

/-- Boolean exclusive-or combinator on `PolyClocked`. -/
def xorB (f g : PolyClocked) : PolyClocked :=
  (cond f (notB g) (cond g (const (.bit true)) (const (.bit false)))).ofEq
    (fun x => .bit (xor (f.eval x).toBool (g.eval x).toBool))
    (fun x => by simp only [cond, const, notB, ofEq]; cases (f.eval x).toBool <;> cases (g.eval x).toBool <;> rfl)

/-- Convenience projection extracting the accumulator from fold state `pair h (pair acc env)`. -/
def foldAcc : PolyClocked := comp fst snd

/-- Convenience projection extracting the environment from fold state `pair h (pair acc env)`. -/
def foldEnv : PolyClocked := comp snd snd

/-- `PolyClocked` unary-Nat successor (`k ↦ pair nil k`). -/
def natSucc (f : PolyClocked) : PolyClocked :=
  mkPair (const .nil) f

/-- Evaluation lemma for `PolyClocked.ofEq`. -/
@[simp] theorem ofEq_eval (f : PolyClocked) (g : Val → Val) (hg : ∀ x, f.eval x = g x) (x : Val) :
    (f.ofEq g hg).eval x = g x := rfl

/-- Evaluation lemma for `PolyClocked.id`. -/
@[simp] theorem id_eval (x : Val) : id.eval x = x := rfl

/-- Evaluation lemma for `PolyClocked.const`. -/
@[simp] theorem const_eval (v x : Val) : (const v).eval x = v := rfl

/-- Evaluation lemma for `PolyClocked.fst`. -/
@[simp] theorem fst_eval (x : Val) : fst.eval x = x.fst := rfl

/-- Evaluation lemma for `PolyClocked.snd`. -/
@[simp] theorem snd_eval (x : Val) : snd.eval x = x.snd := rfl

/-- Evaluation lemma for `PolyClocked.isPair`. -/
@[simp] theorem isPair_eval (x : Val) : isPair.eval x = .bit x.isPair := rfl

/-- Evaluation lemma for `PolyClocked.sizeUnary`. -/
@[simp] theorem sizeUnary_eval (x : Val) : sizeUnary.eval x = natToVal x.size := rfl

/-- Evaluation lemma for `PolyClocked.mkPair`. -/
@[simp] theorem mkPair_eval (f g : PolyClocked) (x : Val) :
    (mkPair f g).eval x = .pair (f.eval x) (g.eval x) := rfl

/-- Evaluation lemma for `PolyClocked.eqVal`. -/
@[simp] theorem eqVal_eval (f g : PolyClocked) (x : Val) :
    (eqVal f g).eval x = .bit (decide (f.eval x = g.eval x)) := rfl

/-- Evaluation lemma for `PolyClocked.comp`. -/
@[simp] theorem comp_eval (f g : PolyClocked) (x : Val) :
    (comp f g).eval x = f.eval (g.eval x) := rfl

/-- Evaluation lemma for `PolyClocked.cond`. -/
@[simp] theorem cond_eval (c t e : PolyClocked) (x : Val) :
    (cond c t e).eval x = if (c.eval x).toBool then t.eval x else e.eval x := rfl

/-- Evaluation lemma for `PolyClocked.notB`. -/
@[simp] theorem notB_eval (f : PolyClocked) (x : Val) :
    (notB f).eval x = .bit !(f.eval x).toBool := rfl

/-- Evaluation lemma for `PolyClocked.andB`. -/
@[simp] theorem andB_eval (f g : PolyClocked) (x : Val) :
    (andB f g).eval x = .bit ((f.eval x).toBool && (g.eval x).toBool) := rfl

/-- Evaluation lemma for `PolyClocked.orB`. -/
@[simp] theorem orB_eval (f g : PolyClocked) (x : Val) :
    (orB f g).eval x = .bit ((f.eval x).toBool || (g.eval x).toBool) := rfl

/-- Evaluation lemma for `PolyClocked.xorB`. -/
@[simp] theorem xorB_eval (f g : PolyClocked) (x : Val) :
    (xorB f g).eval x = .bit (xor (f.eval x).toBool (g.eval x).toBool) := rfl

/-- Evaluation lemma for `PolyClocked.foldAcc`. -/
@[simp] theorem foldAcc_eval (h a e : Val) :
    foldAcc.eval (.pair h (.pair a e)) = a := rfl

/-- Evaluation lemma for `PolyClocked.foldEnv`. -/
@[simp] theorem foldEnv_eval (h a e : Val) :
    foldEnv.eval (.pair h (.pair a e)) = e := rfl

/-- Evaluation lemma for `PolyClocked.natSucc`. -/
@[simp] theorem natSucc_eval (f : PolyClocked) (x : Val) :
    (natSucc f).eval x = .pair .nil (f.eval x) := rfl

/-- Helper: sum of `size + 1` over a prefix `pref <+: l` is at most that over `l`. -/
theorem sum_size_le_of_prefix {pref l : List Val} (h : pref <+: l) :
    (pref.map (fun v => v.size + 1)).sum ≤ (l.map (fun v => v.size + 1)).sum := by
  rcases h with ⟨suf, rfl⟩
  simp [List.map_append, List.sum_append]

/-- Helper: exact `size` of `l.foldl (fun acc h => Val.pair h acc) a`. -/
theorem foldl_pair_size (l : List Val) :
    ∀ a : Val, (l.foldl (fun acc h => Val.pair h acc) a).size =
      (l.map (fun v => v.size + 1)).sum + a.size := by
  induction l with
  | nil => intro a; simp
  | cons h t ih =>
    intro a
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Val.size]
    omega

/-- Helper: `l.foldl (fun acc h => Val.pair h acc) (listToVal ys) = listToVal (l.reverse ++ ys)`. -/
theorem foldl_pair_listToVal (l : List Val) :
    ∀ ys : List Val, l.foldl (fun acc h => Val.pair h acc) (listToVal ys) =
      listToVal (l.reverse ++ ys) := by
  induction l with
  | nil => intro ys; simp
  | cons h t ih =>
    intro ys
    simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    exact ih (h :: ys)

/-- `PolyClocked` reverse-prepend: maps `(xs, ys)` to `listToVal ((valToList xs).reverse ++ valToList ys)`
when `ys` is a `listToVal`. -/
def listRevAppend : PolyClocked :=
  of_fold id (mkPair fst foldAcc) 2 1 (fun x pref hpref => by
    have hfold : pref.foldl (fun a h => (mkPair fst foldAcc).eval (.pair h (.pair a x.snd)))
        (id.eval x.snd) = pref.foldl (fun a h => Val.pair h a) x.snd := rfl
    rw [hfold, foldl_pair_size]
    have h1 := sum_size_le_of_prefix hpref
    have h2 := valToList_sum_size_lt x.fst
    have h3 := x.fst_size_le
    have h4 := x.snd_size_le
    simp only [pow_one]
    omega)

/-- `PolyClocked` list reversal: maps `xs` to `listToVal (valToList xs).reverse`. -/
def listRev : PolyClocked :=
  (comp listRevAppend (mkPair id (const .nil))).ofEq
    (fun xs => listToVal (valToList xs).reverse) (fun xs => by
      simp only [comp_eval, mkPair_eval, id_eval, const_eval, listRevAppend, of_fold,
        Val.fst, Val.snd]
      rw [foldVal_eq_foldl]
      have hfn : (fun a h => (mkPair fst foldAcc).eval (.pair h (.pair a .nil))) =
          (fun a h => Val.pair h a) := by
        funext a h; simp
      rw [hfn]
      have h0 : Val.nil = listToVal [] := rfl
      rw [h0, foldl_pair_listToVal, List.append_nil])

/-- `PolyClocked` list concatenation: maps `(xs, ys)` to `listToVal (valToList xs ++ valToList ys)`
provided `ys` is a `listToVal` (in general reverses `xs` onto `ys`). -/
def listAppend : PolyClocked :=
  comp listRevAppend (mkPair (comp listRev fst) snd)

/-- Exact semantics of `listAppend` on `listToVal` inputs. -/
@[simp] theorem listAppend_eval (xs ys : List Val) :
    listAppend.eval (.pair (listToVal xs) (listToVal ys)) = listToVal (xs ++ ys) := by
  simp only [listAppend, comp_eval, mkPair_eval, fst_eval, snd_eval, listRev, ofEq_eval,
    listRevAppend, of_fold, id_eval, Val.fst, Val.snd, valToList_listToVal]
  rw [foldVal_eq_foldl, valToList_listToVal]
  have hfn : (fun a h => (mkPair fst foldAcc).eval (.pair h (.pair a (listToVal ys)))) =
      (fun a h => Val.pair h a) := by
    funext a h; simp
  rw [hfn, foldl_pair_listToVal, List.reverse_reverse]

/-- `PolyClocked` list length in unary: maps `xs` to `natToVal (valToList xs).length`. -/
def listLenUnary : PolyClocked :=
  let raw := of_fold (const .nil) (natSucc foldAcc) 2 1 (fun x pref hpref => by
    have hlen : ∀ (l : List Val) (n : ℕ),
        l.foldl (fun a h => (natSucc foldAcc).eval (.pair h (.pair a x.snd))) (natToVal n) =
          natToVal (n + l.length) := by
      intro l; induction l with
      | nil => intro n; simp
      | cons h t ih =>
        intro n
        simp only [List.foldl_cons, List.length_cons]
        have hstep : (natSucc foldAcc).eval (.pair h (.pair (natToVal n) x.snd)) =
            natToVal (n + 1) := rfl
        rw [hstep, ih (n + 1)]
        congr 1; omega
    have h0 : (const .nil).eval x.snd = natToVal 0 := rfl
    rw [h0, hlen pref 0, Nat.zero_add, natToVal_size]
    have hpl : pref.length ≤ (valToList x.fst).length := List.IsPrefix.length_le hpref
    rw [valToList_length] at hpl
    have hvn := valToNat_lt_size x.fst
    have hfst := x.fst_size_le
    simp only [pow_one]; omega)
  (comp raw (mkPair id (const .nil))).ofEq
    (fun xs => natToVal (valToList xs).length) (fun xs => by
      simp only [comp_eval, mkPair_eval, id_eval, const_eval, raw, of_fold, Val.fst, Val.snd]
      rw [foldVal_eq_foldl]
      have hlen : ∀ (l : List Val) (n : ℕ),
          l.foldl (fun a h => (natSucc foldAcc).eval (.pair h (.pair a .nil))) (natToVal n) =
            natToVal (n + l.length) := by
        intro l; induction l with
        | nil => intro n; simp
        | cons h t ih =>
          intro n
          simp only [List.foldl_cons, List.length_cons]
          have hstep : (natSucc foldAcc).eval (.pair h (.pair (natToVal n) .nil)) =
              natToVal (n + 1) := rfl
          rw [hstep, ih (n + 1)]
          congr 1; omega
      simpa [natToVal] using hlen (valToList xs) 0)

/-- Exact semantics of `listLenUnary`. -/
@[simp] theorem listLenUnary_eval (xs : Val) :
    listLenUnary.eval xs = natToVal (valToList xs).length := rfl

/-- `PolyClocked` list drop: maps `(k, xs)` to the tail after dropping `valToNat k` cons cells. -/
def listDropRaw : PolyClocked :=
  of_fold id (comp snd foldAcc) 1 1 (fun x pref _ => by
    have hsz : ∀ (l : List Val) (a : Val),
        (l.foldl (fun acc h => (comp snd foldAcc).eval (.pair h (.pair acc x.snd))) a).size ≤
          a.size := by
      intro l; induction l with
      | nil => intro a; exact le_rfl
      | cons h t ih =>
        intro a
        simp only [List.foldl_cons]
        exact le_trans (ih a.snd) a.snd_size_le
    have h1 := hsz pref x.snd
    have h2 := x.snd_size_le
    simp only [id, one_mul, pow_one]; omega)

/-- Exact semantics of `listDropRaw` on `(natToVal k, listToVal xs)`. -/
@[simp] theorem listDropRaw_eval (k : ℕ) (xs : List Val) :
    listDropRaw.eval (.pair (natToVal k) (listToVal xs)) = listToVal (xs.drop k) := by
  simp only [listDropRaw, of_fold, id_eval, Val.fst, Val.snd]
  rw [foldVal_eq_foldl]
  have hfn : (fun a h => (comp snd foldAcc).eval (.pair h (.pair a (listToVal xs)))) =
      (fun a _ => a.snd) := by
    funext a h; simp
  rw [hfn]
  have hgen : ∀ (m : ℕ) (l : List Val),
      (valToList (natToVal m)).foldl (fun a _ => a.snd) (listToVal l) =
        listToVal (l.drop m) := by
    intro m; induction m with
    | zero => intro l; simp [natToVal, valToList]
    | succ m ihm =>
      intro l
      cases l with
      | nil => simpa [natToVal, valToList, listToVal, Val.snd] using ihm []
      | cons u v => simpa [natToVal, valToList, listToVal, Val.snd] using ihm v
  exact hgen k xs

/-- `PolyClocked` list indexing: maps `(idx, xs)` to `(valToList xs).getD (valToNat idx) .nil`. -/
def listNth : PolyClocked :=
  comp fst listDropRaw

/-- Exact semantics of `listNth` on `(natToVal i, listToVal xs)`. -/
@[simp] theorem listNth_eval (i : ℕ) (xs : List Val) :
    listNth.eval (.pair (natToVal i) (listToVal xs)) = xs.getD i .nil := by
  simp only [listNth, comp, fst, listDropRaw_eval]
  cases h : xs.drop i with
  | nil =>
    have hge : xs.length ≤ i := List.drop_eq_nil_iff.mp h
    simp [listToVal, Val.fst, List.getD, List.getElem?_eq_none hge]
  | cons y ys =>
    have hlt : i < xs.length := by
      by_contra hge
      have := List.drop_eq_nil_iff.mpr (Nat.le_of_not_lt hge)
      rw [h] at this; cases this
    have hget : xs[i]? = some y := by
      have hhd := congrArg List.head? h
      rw [List.head?_drop] at hhd
      simpa using hhd
    simp [listToVal, Val.fst, List.getD, hget]

/-- `PolyClocked` list map with environment: maps `(xs, env)` to
`listToVal ((valToList xs).map (fun h => f.eval (.pair h env)))`. -/
def listMap (f : PolyClocked) : PolyClocked :=
  let revMap := of_fold (const .nil)
    (mkPair (comp f (mkPair fst foldEnv)) foldAcc)
    (f.c + 3) (max f.d 1 + 1) (fun x pref hpref => by
      have hsz : ∀ (l : List Val) (a : Val),
          (l.foldl (fun acc h =>
            (mkPair (comp f (mkPair fst foldEnv)) foldAcc).eval (.pair h (.pair acc x.snd)))
            a).size =
            (l.map (fun h => (f.eval (.pair h x.snd)).size + 1)).sum + a.size := by
        intro l; induction l with
        | nil => intro a; simp
        | cons h t ih =>
          intro a
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          have hstep : (mkPair (comp f (mkPair fst foldEnv)) foldAcc).eval
              (.pair h (.pair a x.snd)) = .pair (f.eval (.pair h x.snd)) a := rfl
          rw [hstep, ih, Val.size]; omega
      have h0 : (const .nil).eval x.snd = .nil := rfl
      rw [h0, hsz pref .nil]
      let N := x.size + 1
      have hN : 1 ≤ N := by omega
      let D := max f.d 1
      have helem : ∀ h ∈ pref, (f.eval (.pair h x.snd)).size + 1 ≤ (f.c + 2) * N ^ D := by
        intro h hh
        have hmem : h ∈ valToList x.fst := List.IsPrefix.subset hpref hh
        have hhs : h.size < x.fst.size := size_lt_of_mem_valToList hmem
        have hpair : (Val.pair h x.snd).size ≤ x.size := by
          cases x with
          | nil => simp [Val.fst, valToList] at hmem
          | bit _ => simp [Val.fst, valToList] at hmem
          | pair a b =>
            simp only [Val.fst, Val.snd] at hhs ⊢
            simp only [Val.size]
            omega
        have hfe : (f.eval (.pair h x.snd)).size ≤ (f.c + 1) * ((Val.pair h x.snd).size + 1) ^ D :=
          f.eval_size_le (.pair h x.snd)
        have hpow : ((Val.pair h x.snd).size + 1) ^ D ≤ N ^ D :=
          Nat.pow_le_pow_left (by dsimp only [N]; omega) D
        have h1N : 1 ≤ N ^ D := Nat.one_le_pow D N hN
        have hmul : (f.c + 1) * ((Val.pair h x.snd).size + 1) ^ D ≤ (f.c + 1) * N ^ D :=
          Nat.mul_le_mul_left _ hpow
        have hexp : (f.c + 2) * N ^ D = (f.c + 1) * N ^ D + N ^ D := by ring
        omega
      have hsum : (pref.map (fun h => (f.eval (.pair h x.snd)).size + 1)).sum ≤
          pref.length * ((f.c + 2) * N ^ D) := by
        clear hsz hpref
        induction pref with
        | nil => simp
        | cons h t ih =>
          have hh := helem h (List.mem_cons_self ..)
          have ht := ih (fun u hu => helem u (List.mem_cons_of_mem h hu))
          calc
            ((h :: t).map (fun h => (f.eval (.pair h x.snd)).size + 1)).sum
                = ((f.eval (.pair h x.snd)).size + 1) +
                  (t.map (fun h => (f.eval (.pair h x.snd)).size + 1)).sum := rfl
            _ ≤ (f.c + 2) * N ^ D + t.length * ((f.c + 2) * N ^ D) := Nat.add_le_add hh ht
            _ = (h :: t).length * ((f.c + 2) * N ^ D) := by simp [List.length_cons, Nat.succ_mul]; omega
      have hpl : pref.length ≤ N := by
        have h1 := List.IsPrefix.length_le hpref
        rw [valToList_length] at h1
        have h2 := valToNat_lt_size x.fst
        have h3 := x.fst_size_le
        dsimp only [N]; omega
      have h1ND : 1 ≤ N ^ (D + 1) := Nat.one_le_pow (D + 1) N hN
      calc
        (pref.map (fun h => (f.eval (.pair h x.snd)).size + 1)).sum + Val.nil.size
            ≤ pref.length * ((f.c + 2) * N ^ D) + 1 := by simp [Val.size]; exact hsum
        _ ≤ N * ((f.c + 2) * N ^ D) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hpl) 1
        _ = (f.c + 2) * N ^ (D + 1) + 1 := by rw [pow_succ]; ring
        _ ≤ (f.c + 3) * N ^ (D + 1) := by
          have : (f.c + 3) * N ^ (D + 1) = (f.c + 2) * N ^ (D + 1) + N ^ (D + 1) := by ring
          omega)
  (comp listRev revMap).ofEq
    (fun x => listToVal ((valToList x.fst).map (fun h => f.eval (.pair h x.snd)))) (fun x => by
      simp only [comp_eval, listRev, ofEq_eval, revMap, of_fold, const_eval]
      rw [foldVal_eq_foldl]
      have hrec : ∀ (l accL : List Val),
          l.foldl (fun a h =>
            (mkPair (comp f (mkPair fst foldEnv)) foldAcc).eval (.pair h (.pair a x.snd)))
            (listToVal accL) =
            listToVal ((l.map (fun h => f.eval (.pair h x.snd))).reverse ++ accL) := by
        intro l; induction l with
        | nil => intro accL; simp
        | cons h t ih =>
          intro accL
          simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.append_assoc,
            List.singleton_append]
          have hstep : (mkPair (comp f (mkPair fst foldEnv)) foldAcc).eval
              (.pair h (.pair (listToVal accL) x.snd)) =
              listToVal (f.eval (.pair h x.snd) :: accL) := rfl
          rw [hstep]
          exact ih (f.eval (.pair h x.snd) :: accL)
      have h0 : listToVal [] = Val.nil := rfl
      rw [← h0, hrec (valToList x.fst) [], List.append_nil, valToList_listToVal, List.reverse_reverse])

/-- `PolyClocked` existential fold over a list with environment:
maps `(xs, env)` to `Val.bit ((valToList xs).any (fun h => (p.eval (.pair h env)).toBool))`. -/
def listAny (p : PolyClocked) : PolyClocked :=
  (of_fold (const (.bit false)) (orB (comp p (mkPair fst foldEnv)) foldAcc) 1 0 (fun x pref _ => by
    have hbit : ∀ (l : List Val) (b : Bool),
        (l.foldl (fun a h =>
          (orB (comp p (mkPair fst foldEnv)) foldAcc).eval (.pair h (.pair a x.snd)))
          (.bit b)).size = 1 := by
      intro l; induction l with
      | nil => intro b; rfl
      | cons h t ih =>
        intro b
        simp only [List.foldl_cons]
        exact ih _
    simpa [const] using le_of_eq (hbit pref false))).ofEq
    (fun x => .bit ((valToList x.fst).any (fun h => (p.eval (.pair h x.snd)).toBool))) (fun x => by
      simp only [of_fold, const]
      rw [foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (b : Bool),
          l.foldl (fun a h =>
            (orB (comp p (mkPair fst foldEnv)) foldAcc).eval (.pair h (.pair a x.snd)))
            (.bit b) =
            .bit (b || l.any (fun h => (p.eval (.pair h x.snd)).toBool)) := by
        intro l; induction l with
        | nil => intro b; simp
        | cons h t ih =>
          intro b
          simp only [List.foldl_cons, List.any_cons]
          have hstep : (orB (comp p (mkPair fst foldEnv)) foldAcc).eval
              (.pair h (.pair (.bit b) x.snd)) =
              .bit ((p.eval (.pair h x.snd)).toBool || b) := by
            simp [Val.fst, Val.snd]
          rw [hstep, ih]
          congr 1
          cases b <;> cases (p.eval (.pair h x.snd)).toBool <;> simp
      simpa using hrec (valToList x.fst) false)

/-- `PolyClocked` universal fold over a list with environment:
maps `(xs, env)` to `Val.bit ((valToList xs).all (fun h => (p.eval (.pair h env)).toBool))`. -/
def listAll (p : PolyClocked) : PolyClocked :=
  (of_fold (const (.bit true)) (andB (comp p (mkPair fst foldEnv)) foldAcc) 1 0 (fun x pref _ => by
    have hbit : ∀ (l : List Val) (b : Bool),
        (l.foldl (fun a h =>
          (andB (comp p (mkPair fst foldEnv)) foldAcc).eval (.pair h (.pair a x.snd)))
          (.bit b)).size = 1 := by
      intro l; induction l with
      | nil => intro b; rfl
      | cons h t ih =>
        intro b
        simp only [List.foldl_cons]
        exact ih _
    simpa [const] using le_of_eq (hbit pref true))).ofEq
    (fun x => .bit ((valToList x.fst).all (fun h => (p.eval (.pair h x.snd)).toBool))) (fun x => by
      simp only [of_fold, const]
      rw [foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (b : Bool),
          l.foldl (fun a h =>
            (andB (comp p (mkPair fst foldEnv)) foldAcc).eval (.pair h (.pair a x.snd)))
            (.bit b) =
            .bit (b && l.all (fun h => (p.eval (.pair h x.snd)).toBool)) := by
        intro l; induction l with
        | nil => intro b; simp
        | cons h t ih =>
          intro b
          simp only [List.foldl_cons, List.all_cons]
          have hstep : (andB (comp p (mkPair fst foldEnv)) foldAcc).eval
              (.pair h (.pair (.bit b) x.snd)) =
              .bit ((p.eval (.pair h x.snd)).toBool && b) := by
            simp [Val.fst, Val.snd]
          rw [hstep, ih]
          congr 1
          cases b <;> cases (p.eval (.pair h x.snd)).toBool <;> simp
      simpa using hrec (valToList x.fst) true)

/-- `PolyClocked` unary addition: maps `(a, b)` to `natToVal (valToNat a + valToNat b)`. -/
def natAdd : PolyClocked :=
  (of_fold listLenUnary (natSucc foldAcc) 2 1 (fun x pref hpref => by
    have hrec : ∀ (l : List Val) (n : ℕ),
        l.foldl (fun acc h => (natSucc foldAcc).eval (.pair h (.pair acc x.snd))) (natToVal n) =
          natToVal (n + l.length) := by
      intro l; induction l with
      | nil => intro n; simp
      | cons h t ih =>
        intro n; simp only [List.foldl_cons, List.length_cons]
        have hs : (natSucc foldAcc).eval (.pair h (.pair (natToVal n) x.snd)) =
            natToVal (n + 1) := rfl
        rw [hs, ih (n + 1)]; congr 1; omega
    have hinit : listLenUnary.eval x.snd = natToVal (valToNat x.snd) := by
      simp [listLenUnary, ofEq, valToList_length]
    rw [hinit, hrec pref (valToNat x.snd), natToVal_size]
    have hpl : pref.length ≤ valToNat x.fst := by
      rw [← valToList_length]; exact List.IsPrefix.length_le hpref
    have h1 := valToNat_lt_size x.fst
    have h2 := valToNat_lt_size x.snd
    cases x with
    | nil => simp [Val.fst, Val.snd, valToNat] at hpl ⊢; simp [Val.size, hpl]
    | bit _ => simp [Val.fst, Val.snd, valToNat] at hpl ⊢; simp [Val.size, hpl]
    | pair a b =>
      simp only [Val.fst, Val.snd, Val.size] at hpl h1 h2 ⊢
      simp only [pow_one]; omega)).ofEq
    (fun x => natToVal (valToNat x.fst + valToNat x.snd)) (fun x => by
      simp only [of_fold]
      rw [foldVal_eq_foldl]
      have hinit : listLenUnary.eval x.snd = natToVal (valToNat x.snd) := by
        simp [listLenUnary, ofEq, valToList_length]
      have hrec : ∀ (l : List Val) (n : ℕ),
          l.foldl (fun acc h => (natSucc foldAcc).eval (.pair h (.pair acc x.snd))) (natToVal n) =
            natToVal (n + l.length) := by
        intro l; induction l with
        | nil => intro n; simp
        | cons h t ih =>
          intro n; simp only [List.foldl_cons, List.length_cons]
          have hs : (natSucc foldAcc).eval (.pair h (.pair (natToVal n) x.snd)) =
              natToVal (n + 1) := rfl
          rw [hs, ih (n + 1)]; congr 1; omega
      rw [hinit, hrec, valToList_length, Nat.add_comm])

/-- `PolyClocked` unary subtraction: maps `(a, b)` to `natToVal (valToNat a - valToNat b)`. -/
def natSub : PolyClocked :=
  let raw := of_fold listLenUnary (comp snd foldAcc) 2 1 (fun x pref _ => by
    have hrec : ∀ (l : List Val) (n : ℕ),
        l.foldl (fun acc h => (comp snd foldAcc).eval (.pair h (.pair acc x.snd))) (natToVal n) =
          natToVal (n - l.length) := by
      intro l; induction l with
      | nil => intro n; simp
      | cons h t ih =>
        intro n; simp only [List.foldl_cons, List.length_cons]
        have hs : (comp snd foldAcc).eval (.pair h (.pair (natToVal n) x.snd)) =
            natToVal (n - 1) := by cases n <;> rfl
        rw [hs, ih (n - 1)]; congr 1; omega
    have hinit : listLenUnary.eval x.snd = natToVal (valToNat x.snd) := by
      simp [listLenUnary, ofEq, valToList_length]
    rw [hinit, hrec pref (valToNat x.snd), natToVal_size]
    have h2 := valToNat_lt_size x.snd
    have h3 := x.snd_size_le
    simp only [pow_one]; omega)
  (comp raw (mkPair snd fst)).ofEq
    (fun x => natToVal (valToNat x.fst - valToNat x.snd)) (fun x => by
      simp only [comp_eval, mkPair_eval, snd_eval, fst_eval, raw, of_fold, Val.fst_pair, Val.snd_pair]
      rw [foldVal_eq_foldl]
      have hinit : listLenUnary.eval x.fst = natToVal (valToNat x.fst) := by
        simp [valToList_length]
      have hrec : ∀ (l : List Val) (n : ℕ),
          l.foldl (fun acc h => (comp snd foldAcc).eval (.pair h (.pair acc x.fst))) (natToVal n) =
            natToVal (n - l.length) := by
        intro l; induction l with
        | nil => intro n; simp
        | cons h t ih =>
          intro n; simp only [List.foldl_cons, List.length_cons]
          have hs : (comp snd foldAcc).eval (.pair h (.pair (natToVal n) x.fst)) =
              natToVal (n - 1) := by cases n <;> rfl
          rw [hs, ih (n - 1)]; congr 1; omega
      rw [hinit, hrec, valToList_length])

/-- Exact semantics of `natSub`. -/
@[simp] theorem natSub_eval (x : Val) :
    natSub.eval x = natToVal (valToNat x.fst - valToNat x.snd) := rfl

/-- `PolyClocked` unary `≤` test: maps `(a, b)` to `bit (decide (valToNat a ≤ valToNat b))`. -/
def natLe : PolyClocked :=
  (eqVal natSub (const .nil)).ofEq
    (fun x => .bit (decide (valToNat x.fst ≤ valToNat x.snd))) (fun x => by
      change Val.bit (decide (natToVal (valToNat x.fst - valToNat x.snd) = Val.nil)) =
        Val.bit (decide (valToNat x.fst ≤ valToNat x.snd))
      congr 1
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_iff, decide_eq_true_iff]
      constructor
      · intro h
        have h0 : valToNat x.fst - valToNat x.snd = 0 := by
          have h1 := congrArg valToNat h
          simpa [valToNat] using h1
        omega
      · intro h
        have h0 : valToNat x.fst - valToNat x.snd = 0 := by omega
        rw [h0]; rfl)

/-- Exact semantics of `natLe`. -/
@[simp] theorem natLe_eval (x : Val) :
    natLe.eval x = .bit (decide (valToNat x.fst ≤ valToNat x.snd)) := rfl

/-- `PolyClocked` unary `<` test: maps `(a, b)` to `bit (decide (valToNat a < valToNat b))`. -/
def natLt : PolyClocked :=
  (comp natLe (mkPair (natSucc fst) snd)).ofEq
    (fun x => .bit (decide (valToNat x.fst < valToNat x.snd))) (fun _ => rfl)

/-- Exact semantics of `natLt`. -/
@[simp] theorem natLt_eval (x : Val) :
    natLt.eval x = .bit (decide (valToNat x.fst < valToNat x.snd)) := rfl

/-- `PolyClocked` unary parity test: maps `a` to `bit (decide (valToNat a % 2 = 1))`. -/
def natOdd : PolyClocked :=
  let raw := of_fold (const (.bit false)) (notB foldAcc) 1 0 (fun x pref _ => by
    have hbit : ∀ (l : List Val) (b : Bool),
        (l.foldl (fun a h => (notB foldAcc).eval (.pair h (.pair a x.snd))) (.bit b)).size = 1 := by
      intro l; induction l with
      | nil => intro b; rfl
      | cons h t ih =>
        intro b
        simp only [List.foldl_cons, notB_eval, foldAcc_eval, Val.toBool_bit]
        exact ih (!b)
    simpa [const] using le_of_eq (hbit pref false))
  (comp raw (mkPair id (const .nil))).ofEq
    (fun a => .bit (decide (valToNat a % 2 = 1))) (fun a => by
      simp only [comp_eval, mkPair_eval, id_eval, const_eval, raw, of_fold, Val.fst, Val.snd]
      rw [foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (b : Bool),
          l.foldl (fun acc h => (notB foldAcc).eval (.pair h (.pair acc .nil))) (.bit b) =
            .bit (xor b (decide (l.length % 2 = 1))) := by
        intro l; induction l with
        | nil => intro b; simp
        | cons h t ih =>
          intro b
          simp only [List.foldl_cons, List.length_cons]
          have hs : (notB foldAcc).eval (.pair h (.pair (.bit b) .nil)) = .bit (!b) := by
            cases b <;> rfl
          rw [hs, ih (!b)]
          congr 1
          rcases Nat.mod_two_eq_zero_or_one t.length with hm | hm <;>
            cases b <;> simp [hm, Nat.add_mod]
      rw [hrec (valToList a) false, valToList_length]
      simp)

/-- `PolyClocked` unary halving: maps `a` to `natToVal (valToNat a / 2)`. -/
def natHalf : PolyClocked :=
  let step := cond (comp fst foldAcc)
    (mkPair (const (.bit false)) (natSucc (comp snd foldAcc)))
    (mkPair (const (.bit true)) (comp snd foldAcc))
  let raw := of_fold (const (.pair (.bit false) .nil)) step 2 1 (fun x pref hpref => by
    have hrec : ∀ (l : List Val) (p : Bool) (n : ℕ),
        l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd)))
          (.pair (.bit p) (natToVal n)) =
          .pair (.bit (xor p (decide (l.length % 2 = 1))))
            (natToVal (n + (l.length + p.toNat) / 2)) := by
      intro l; induction l with
      | nil => intro p n; cases p <;> simp
      | cons h t ih =>
        intro p n
        simp only [List.foldl_cons, List.length_cons]
        cases p with
        | false =>
          have hs : step.eval (.pair h (.pair (.pair (.bit false) (natToVal n)) x.snd)) =
              .pair (.bit true) (natToVal n) := rfl
          rw [hs, ih true n]
          congr 1
          rcases Nat.mod_two_eq_zero_or_one t.length with hm | hm <;> simp [hm, Nat.add_mod]
        | true =>
          have hs : step.eval (.pair h (.pair (.pair (.bit true) (natToVal n)) x.snd)) =
              .pair (.bit false) (natToVal (n + 1)) := rfl
          rw [hs, ih false (n + 1)]
          congr 1
          · rcases Nat.mod_two_eq_zero_or_one t.length with hm | hm <;> simp [hm, Nat.add_mod]
          · congr 1; simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]; omega
    have h0 : (const (.pair (.bit false) .nil)).eval x.snd =
        .pair (.bit false) (natToVal 0) := rfl
    rw [h0, hrec pref false 0]
    simp only [Val.size, natToVal_size, Bool.toNat_false, Nat.zero_add, Nat.add_zero]
    have hpl : pref.length ≤ valToNat x.fst := by
      rw [← valToList_length]; exact List.IsPrefix.length_le hpref
    have h1 := valToNat_lt_size x.fst
    have h2 := x.fst_size_le
    simp only [pow_one]; omega)
  (comp snd (comp raw (mkPair id (const .nil)))).ofEq
    (fun a => natToVal (valToNat a / 2)) (fun a => by
      simp only [comp_eval, snd_eval, raw, of_fold, mkPair_eval, id_eval, const_eval,
        Val.fst_pair, Val.snd_pair]
      rw [foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (p : Bool) (n : ℕ),
          l.foldl (fun acc h => step.eval (.pair h (.pair acc .nil)))
            (.pair (.bit p) (natToVal n)) =
            .pair (.bit (xor p (decide (l.length % 2 = 1))))
              (natToVal (n + (l.length + p.toNat) / 2)) := by
        intro l; induction l with
        | nil => intro p n; cases p <;> simp
        | cons h t ih =>
          intro p n
          simp only [List.foldl_cons, List.length_cons]
          cases p with
          | false =>
            have hs : step.eval (.pair h (.pair (.pair (.bit false) (natToVal n)) .nil)) =
                .pair (.bit true) (natToVal n) := rfl
            rw [hs, ih true n]
            congr 1
            rcases Nat.mod_two_eq_zero_or_one t.length with hm | hm <;> simp [hm, Nat.add_mod]
          | true =>
            have hs : step.eval (.pair h (.pair (.pair (.bit true) (natToVal n)) .nil)) =
                .pair (.bit false) (natToVal (n + 1)) := rfl
            rw [hs, ih false (n + 1)]
            congr 1
            · rcases Nat.mod_two_eq_zero_or_one t.length with hm | hm <;> simp [hm, Nat.add_mod]
            · congr 1; simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero]; omega
      have h0 : Val.pair (.bit false) .nil = .pair (.bit false) (natToVal 0) := rfl
      rw [h0, hrec (valToList a) false 0, valToList_length]
      simp)

/-- Exact semantics of `natHalf`. -/
@[simp] theorem natHalf_eval (a : Val) : natHalf.eval a = natToVal (valToNat a / 2) := rfl

/-- `PolyClocked` unary multiplication: maps `(a, b)` to `natToVal (valToNat a * valToNat b)`. -/
def natMul : PolyClocked :=
  (of_fold (const .nil) (comp natAdd (mkPair foldAcc foldEnv)) 2 2 (fun x pref hpref => by
    have hrec : ∀ (l : List Val) (n : ℕ),
        l.foldl (fun acc h =>
          (comp natAdd (mkPair foldAcc foldEnv)).eval (.pair h (.pair acc x.snd)))
          (natToVal n) = natToVal (n + l.length * valToNat x.snd) := by
      intro l; induction l with
      | nil => intro n; simp
      | cons h t ih =>
        intro n
        simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
        have hs : (comp natAdd (mkPair foldAcc foldEnv)).eval
            (.pair h (.pair (natToVal n) x.snd)) = natToVal (n + valToNat x.snd) := by
          simp [comp, natAdd, ofEq, mkPair, foldAcc, foldEnv, fst, snd, Val.fst, Val.snd]
        rw [hs, ih (n + valToNat x.snd)]; congr 1; omega
    have h0 : (const .nil).eval x.snd = natToVal 0 := rfl
    rw [h0, hrec pref 0, Nat.zero_add, natToVal_size]
    have hpl : pref.length ≤ x.size := by
      have h1 := List.IsPrefix.length_le hpref
      rw [valToList_length] at h1
      have h2 := valToNat_lt_size x.fst
      have h3 := x.fst_size_le; omega
    have hb : valToNat x.snd ≤ x.size := by
      have h1 := valToNat_lt_size x.snd; have h2 := x.snd_size_le; omega
    have hmul : pref.length * valToNat x.snd ≤ x.size * x.size := Nat.mul_le_mul hpl hb
    have hsq : x.size * x.size ≤ (x.size + 1) ^ 2 := by nlinarith
    have hpos : 1 ≤ (x.size + 1) ^ 2 := by nlinarith
    nlinarith)).ofEq
    (fun x => natToVal (valToNat x.fst * valToNat x.snd)) (fun x => by
      simp only [of_fold, const]
      rw [foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (n : ℕ),
          l.foldl (fun acc h =>
            (comp natAdd (mkPair foldAcc foldEnv)).eval (.pair h (.pair acc x.snd)))
            (natToVal n) = natToVal (n + l.length * valToNat x.snd) := by
        intro l; induction l with
        | nil => intro n; simp
        | cons h t ih =>
          intro n
          simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
          have hs : (comp natAdd (mkPair foldAcc foldEnv)).eval
              (.pair h (.pair (natToVal n) x.snd)) = natToVal (n + valToNat x.snd) := by
            simp [comp, natAdd, ofEq, mkPair, foldAcc, foldEnv, fst, snd, Val.fst, Val.snd]
          rw [hs, ih (n + valToNat x.snd)]; congr 1; omega
      have h0 : Val.nil = natToVal 0 := rfl
      rw [h0, hrec, valToList_length, Nat.zero_add])

/-- `PolyClocked` constant-degree unary power: maps `a` to `natToVal ((valToNat a) ^ d)`. -/
def natPowConst : ℕ → PolyClocked
  | 0 => const (natToVal 1)
  | d + 1 => comp natMul (mkPair id (natPowConst d))

/-- Exact semantics of `natPowConst d`. -/
@[simp] theorem natPowConst_eval : ∀ (d : ℕ) (a : Val),
    (natPowConst d).eval a = natToVal ((valToNat a) ^ d)
  | 0, a => by simp [natPowConst]
  | d + 1, a => by
    simp only [natPowConst, comp_eval, mkPair_eval, id_eval, natPowConst_eval d a]
    have hmul : natMul.eval (.pair a (natToVal (valToNat a ^ d))) =
        natToVal (valToNat a * valToNat (natToVal (valToNat a ^ d))) := rfl
    rw [hmul, valToNat_natToVal, pow_succ']

/-- `PolyClocked` unary polynomial bound generator: maps `x` to `natToVal (c * (x.size + 1) ^ d)`. -/
def polyBoundUnary (c d : ℕ) : PolyClocked :=
  (comp natMul (mkPair (const (natToVal c))
    (comp (natPowConst d) (natSucc sizeUnary)))).ofEq
    (fun x => natToVal (c * (x.size + 1) ^ d)) (fun x => by
      simp only [comp_eval, mkPair_eval, const_eval, natPowConst_eval, natSucc_eval, sizeUnary_eval]
      have hmul : natMul.eval (.pair (natToVal c) (natToVal (valToNat (.pair .nil (natToVal x.size)) ^ d))) =
          natToVal (valToNat (natToVal c) *
            valToNat (natToVal (valToNat (.pair .nil (natToVal x.size)) ^ d))) := rfl
      rw [hmul]
      simp [valToNat])

/-- Exact semantics of `polyBoundUnary`. -/
@[simp] theorem polyBoundUnary_eval (c d : ℕ) (x : Val) :
    (polyBoundUnary c d).eval x = natToVal (c * (x.size + 1) ^ d) := rfl

/-- Helper: iterated ceiling halving `(m + 1) / 2` for `k` steps computes `Nat.clog 2 m` once
`k ≥ m`. -/
def clogStepNat (p : ℕ × ℕ) : ℕ × ℕ :=
  if 1 < p.1 then ((p.1 + 1) / 2, p.2 + 1) else p

/-- Iterating `clogStepNat` `k` times from `(m, cnt)` with `m ≤ k + 1` reaches `(min m 1, cnt + Nat.clog 2 m)`. -/
theorem iterate_clogStepNat : ∀ (k m cnt : ℕ), m ≤ k + 1 →
    ((clogStepNat^[k]) (m, cnt)).2 = cnt + Nat.clog 2 m := by
  intro k
  induction k with
  | zero =>
    intro m cnt hm
    have hm1 : m ≤ 1 := by omega
    simp [Nat.clog_of_right_le_one hm1]
  | succ k ih =>
    intro m cnt hm
    rw [Function.iterate_succ_apply]
    by_cases h1 : 1 < m
    · simp only [clogStepNat, h1, ↓reduceIte]
      have hhalf_le : (m + 1) / 2 ≤ k + 1 := by omega
      rw [ih ((m + 1) / 2) (cnt + 1) hhalf_le]
      rw [Nat.clog_of_one_lt (by omega : 1 < 2) h1]
      have hdiv : (m + 2 - 1) / 2 = (m + 1) / 2 := by omega
      rw [hdiv]; omega
    · simp only [clogStepNat, h1, ↓reduceIte]
      have hm1 : m ≤ 1 := by omega
      rw [ih m cnt (by omega), Nat.clog_of_right_le_one hm1]

/-- First component of `clogStepNat^[k] (m, cnt)` never exceeds `m`, and second never exceeds
`cnt + k`. -/
theorem iterate_clogStepNat_bounds : ∀ (k m cnt : ℕ),
    ((clogStepNat^[k]) (m, cnt)).1 ≤ m ∧ ((clogStepNat^[k]) (m, cnt)).2 ≤ cnt + k := by
  intro k
  induction k with
  | zero => intro m cnt; simp
  | succ k ih =>
    intro m cnt
    rw [Function.iterate_succ_apply]
    by_cases h1 : 1 < m
    · simp only [clogStepNat, h1, ↓reduceIte]
      have hrec := ih ((m + 1) / 2) (cnt + 1)
      omega
    · simp only [clogStepNat, h1, ↓reduceIte]
      have hrec := ih m cnt
      omega

/-- `PolyClocked` ceiling base-2 logarithm: maps `n` to `natToVal (Nat.clog 2 (valToNat n))`. -/
def natClog2 : PolyClocked :=
  let step := cond (comp natLt (mkPair (const (natToVal 1)) (comp fst foldAcc)))
    (mkPair (comp natHalf (natSucc (comp fst foldAcc))) (natSucc (comp snd foldAcc)))
    foldAcc
  let raw := of_fold (mkPair listLenUnary (const .nil)) step 4 1 (fun x pref hpref => by
    have hrec : ∀ (l : List Val) (m cnt : ℕ),
        l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd)))
          (.pair (natToVal m) (natToVal cnt)) =
          .pair (natToVal ((clogStepNat^[l.length]) (m, cnt)).1)
            (natToVal ((clogStepNat^[l.length]) (m, cnt)).2) := by
      intro l; induction l with
      | nil => intro m cnt; simp
      | cons h t ih =>
        intro m cnt
        simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
        by_cases h1 : 1 < m
        · have hs : step.eval (.pair h (.pair (.pair (natToVal m) (natToVal cnt)) x.snd)) =
              .pair (natToVal ((m + 1) / 2)) (natToVal (cnt + 1)) := by
            simp [step, h1, valToNat]; rfl
          rw [hs, ih ((m + 1) / 2) (cnt + 1)]
          simp [clogStepNat, h1]
        · have hs : step.eval (.pair h (.pair (.pair (natToVal m) (natToVal cnt)) x.snd)) =
              .pair (natToVal m) (natToVal cnt) := by
            simp [step, h1]
          rw [hs, ih m cnt]
          simp [clogStepNat, h1]
    have hinit : (mkPair listLenUnary (const .nil)).eval x.snd =
        .pair (natToVal (valToNat x.snd)) (natToVal 0) := by
      simp [valToList_length, natToVal]
    rw [hinit, hrec pref (valToNat x.snd) 0]
    have hb := iterate_clogStepNat_bounds pref.length (valToNat x.snd) 0
    have hpl : pref.length ≤ valToNat x.fst := by
      rw [← valToList_length]; exact List.IsPrefix.length_le hpref
    have h1 := valToNat_lt_size x.fst
    have h2 := valToNat_lt_size x.snd
    have h3 := x.fst_size_le
    have h4 := x.snd_size_le
    simp only [Val.size, natToVal_size, pow_one]
    omega)
  (comp snd (comp raw (mkPair id id))).ofEq
    (fun n => natToVal (Nat.clog 2 (valToNat n))) (fun n => by
      simp only [comp_eval, snd_eval, raw, of_fold, mkPair_eval, id_eval, Val.fst_pair, Val.snd_pair]
      rw [foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (m cnt : ℕ),
          l.foldl (fun acc h => step.eval (.pair h (.pair acc n)))
            (.pair (natToVal m) (natToVal cnt)) =
            .pair (natToVal ((clogStepNat^[l.length]) (m, cnt)).1)
              (natToVal ((clogStepNat^[l.length]) (m, cnt)).2) := by
        intro l; induction l with
        | nil => intro m cnt; simp
        | cons h t ih =>
          intro m cnt
          simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
          by_cases h1 : 1 < m
          · have hs : step.eval (.pair h (.pair (.pair (natToVal m) (natToVal cnt)) n)) =
                .pair (natToVal ((m + 1) / 2)) (natToVal (cnt + 1)) := by
              simp [step, h1, valToNat]; rfl
            rw [hs, ih ((m + 1) / 2) (cnt + 1)]
            simp [clogStepNat, h1]
          · have hs : step.eval (.pair h (.pair (.pair (natToVal m) (natToVal cnt)) n)) =
                .pair (natToVal m) (natToVal cnt) := by
              simp [step, h1]
            rw [hs, ih m cnt]
            simp [clogStepNat, h1]
      have hinit : (listLenUnary.eval n).pair ((const .nil).eval n) =
          .pair (natToVal (valToNat n)) (natToVal 0) := by
        simp [valToList_length, natToVal]
      rw [hinit, hrec (valToList n) (valToNat n) 0, Val.snd_pair, valToList_length]
      have := iterate_clogStepNat (valToNat n) (valToNat n) 0 (by omega)
      simpa using congrArg natToVal this)

/-- `PolyClocked` count of `true` bits in a `Val`-encoded word:
maps `bs` to `natToVal ((valToWord bs).count true)`. -/
def natCountTrue : PolyClocked :=
  let raw := of_fold (const .nil) (cond fst (natSucc foldAcc) foldAcc) 2 1 (fun x pref hpref => by
    have hrec : ∀ (l : List Val) (n : ℕ),
        l.foldl (fun acc h =>
          (cond fst (natSucc foldAcc) foldAcc).eval (.pair h (.pair acc x.snd)))
          (natToVal n) = natToVal (n + (l.map Val.toBool).count true) := by
      intro l; induction l with
      | nil => intro n; simp
      | cons h t ih =>
        intro n
        simp only [List.foldl_cons, List.map_cons, List.count_cons]
        cases hb : h.toBool with
        | true =>
          have hs : (cond fst (natSucc foldAcc) foldAcc).eval
              (.pair h (.pair (natToVal n) x.snd)) = natToVal (n + 1) := by
            simp [cond, fst, natSucc, mkPair, const, foldAcc, comp, snd, Val.fst, Val.snd, hb]
            rfl
          rw [hs, ih (n + 1)]; simp; congr 1; omega
        | false =>
          have hs : (cond fst (natSucc foldAcc) foldAcc).eval
              (.pair h (.pair (natToVal n) x.snd)) = natToVal n := by
            simp [cond, fst, foldAcc, comp, snd, Val.fst, Val.snd, hb]
          rw [hs, ih n]; simp
    have h0 : (const .nil).eval x.snd = natToVal 0 := rfl
    rw [h0, hrec pref 0, Nat.zero_add, natToVal_size]
    have hcnt : (pref.map Val.toBool).count true ≤ pref.length := by
      have := List.count_le_length (a := true) (l := pref.map Val.toBool)
      simpa using this
    have hpl : pref.length ≤ valToNat x.fst := by
      rw [← valToList_length]; exact List.IsPrefix.length_le hpref
    have h1 := valToNat_lt_size x.fst
    have h2 := x.fst_size_le
    simp only [pow_one]; omega)
  (comp raw (mkPair id (const .nil))).ofEq
    (fun bs => natToVal ((valToWord bs).count true)) (fun bs => by
      simp only [comp_eval, raw, of_fold, mkPair_eval, id_eval, const_eval,
        Val.fst_pair, Val.snd_pair]
      rw [foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (n : ℕ),
          l.foldl (fun acc h =>
            (cond fst (natSucc foldAcc) foldAcc).eval (.pair h (.pair acc .nil)))
            (natToVal n) = natToVal (n + (l.map Val.toBool).count true) := by
        intro l; induction l with
        | nil => intro n; simp
        | cons h t ih =>
          intro n
          simp only [List.foldl_cons, List.map_cons, List.count_cons]
          cases hb : h.toBool with
          | true =>
            have hs : (cond fst (natSucc foldAcc) foldAcc).eval
                (.pair h (.pair (natToVal n) .nil)) = natToVal (n + 1) := by
              simp [hb]; rfl
            rw [hs, ih (n + 1)]; simp; congr 1; omega
          | false =>
            have hs : (cond fst (natSucc foldAcc) foldAcc).eval
                (.pair h (.pair (natToVal n) .nil)) = natToVal n := by
              simp [hb]
            rw [hs, ih n]; simp
      simpa [natToVal, valToWord] using hrec (valToList bs) 0)

/-- `PolyClocked` range generator: maps `k` to `listToVal ((List.range (valToNat k)).map natToVal)`. -/
def natRange : PolyClocked :=
  let step := mkPair (natSucc (comp fst foldAcc))
    (mkPair (comp fst foldAcc) (comp snd foldAcc))
  let raw := of_fold (const (.pair .nil .nil)) step 4 2 (fun x pref hpref => by
    have hrec : ∀ (l : List Val) (cur : ℕ) (accL : List Val),
        l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd)))
          (.pair (natToVal cur) (listToVal accL)) =
          .pair (natToVal (cur + l.length))
            (listToVal (((List.range l.length).map (fun i => natToVal (cur + i))).reverse ++ accL)) := by
      intro l; induction l with
      | nil => intro cur accL; simp
      | cons h t ih =>
        intro cur accL
        simp only [List.foldl_cons, List.length_cons]
        have hs : step.eval (.pair h (.pair (.pair (natToVal cur) (listToVal accL)) x.snd)) =
            .pair (natToVal (cur + 1)) (listToVal (natToVal cur :: accL)) := rfl
        rw [hs, ih (cur + 1) (natToVal cur :: accL)]
        congr 1
        · congr 1; omega
        · congr 1
          rw [List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.map_map]
          congr 1; congr 1; congr 1
          funext i; simp only [Function.comp_apply]; congr 1; omega
    have h0 : (const (.pair .nil .nil)).eval x.snd =
        .pair (natToVal 0) (listToVal []) := rfl
    rw [h0, hrec pref 0 [], Nat.zero_add, List.append_nil]
    have hall : ∀ v ∈ ((List.range pref.length).map (fun i => natToVal (0 + i))).reverse,
        v.size ≤ 2 * pref.length + 1 := by
      intro v hv
      rw [List.mem_reverse, List.mem_map] at hv
      rcases hv with ⟨i, hi, rfl⟩
      rw [List.mem_range] at hi
      rw [natToVal_size]; omega
    have hlist := listToVal_size_le_of_all hall
    simp only [List.length_reverse, List.length_map, List.length_range] at hlist
    have hpl : pref.length ≤ x.size := by
      have h1 := List.IsPrefix.length_le hpref
      rw [valToList_length] at h1
      have h2 := valToNat_lt_size x.fst; have h3 := x.fst_size_le; omega
    simp only [Val.size, natToVal_size]
    nlinarith)
  (comp listRev (comp snd (comp raw (mkPair id (const .nil))))).ofEq
    (fun k => listToVal ((List.range (valToNat k)).map natToVal)) (fun k => by
      simp only [comp_eval, listRev, ofEq_eval, snd_eval, raw, of_fold, mkPair_eval, id_eval,
        const_eval, Val.fst_pair, Val.snd_pair]
      rw [foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (cur : ℕ) (accL : List Val),
          l.foldl (fun acc h => step.eval (.pair h (.pair acc .nil)))
            (.pair (natToVal cur) (listToVal accL)) =
            .pair (natToVal (cur + l.length))
              (listToVal (((List.range l.length).map (fun i => natToVal (cur + i))).reverse ++ accL)) := by
        intro l; induction l with
        | nil => intro cur accL; simp
        | cons h t ih =>
          intro cur accL
          simp only [List.foldl_cons, List.length_cons]
          have hs : step.eval (.pair h (.pair (.pair (natToVal cur) (listToVal accL)) .nil)) =
              .pair (natToVal (cur + 1)) (listToVal (natToVal cur :: accL)) := rfl
          rw [hs, ih (cur + 1) (natToVal cur :: accL)]
          congr 1
          · congr 1; omega
          · congr 1
            rw [List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.append_assoc,
              List.singleton_append, List.map_map]
            congr 1; congr 1; congr 1
            funext i; simp only [Function.comp_apply]; congr 1; omega
      have h0 : Val.pair (natToVal 0) (listToVal []) = .pair .nil .nil := rfl
      rw [← h0, hrec (valToList k) 0 [], List.append_nil, Val.snd_pair, valToList_listToVal,
        List.reverse_reverse, valToList_length]
      simp)

/-- `PolyClocked` replicate: maps `(k, v)` to `listToVal (List.replicate (valToNat k) v)`. -/
def replicateVal : PolyClocked :=
  (of_fold (const .nil) (mkPair foldEnv foldAcc) 2 2 (fun x pref hpref => by
    have hrec : ∀ (l : List Val) (accL : List Val),
        l.foldl (fun acc h => (mkPair foldEnv foldAcc).eval (.pair h (.pair acc x.snd)))
          (listToVal accL) = listToVal (List.replicate l.length x.snd ++ accL) := by
      intro l; induction l with
      | nil => intro accL; simp
      | cons h t ih =>
        intro accL
        simp only [List.foldl_cons, List.length_cons]
        have hs : (mkPair foldEnv foldAcc).eval (.pair h (.pair (listToVal accL) x.snd)) =
            listToVal (x.snd :: accL) := rfl
        rw [hs, ih (x.snd :: accL)]
        congr 1
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have h0 : (const .nil).eval x.snd = listToVal [] := rfl
    rw [h0, hrec pref [], List.append_nil]
    have hall : ∀ v ∈ List.replicate pref.length x.snd, v.size ≤ x.size := by
      intro v hv
      rw [List.mem_replicate] at hv
      rw [hv.2]; exact x.snd_size_le
    have hlist := listToVal_size_le_of_all hall
    simp only [List.length_replicate] at hlist
    have hpl : pref.length ≤ x.size := by
      have h1 := List.IsPrefix.length_le hpref
      rw [valToList_length] at h1
      have h2 := valToNat_lt_size x.fst; have h3 := x.fst_size_le; omega
    nlinarith)).ofEq
    (fun x => listToVal (List.replicate (valToNat x.fst) x.snd)) (fun x => by
      simp only [of_fold, const]
      rw [foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (accL : List Val),
          l.foldl (fun acc h => (mkPair foldEnv foldAcc).eval (.pair h (.pair acc x.snd)))
            (listToVal accL) = listToVal (List.replicate l.length x.snd ++ accL) := by
        intro l; induction l with
        | nil => intro accL; simp
        | cons h t ih =>
          intro accL
          simp only [List.foldl_cons, List.length_cons]
          have hs : (mkPair foldEnv foldAcc).eval (.pair h (.pair (listToVal accL) x.snd)) =
              listToVal (x.snd :: accL) := rfl
          rw [hs, ih (x.snd :: accL)]
          congr 1
          rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      have h0 : listToVal [] = Val.nil := rfl
      rw [← h0, hrec, List.append_nil, valToList_length])

/-- `PolyClocked` list flattening: maps `xss` to `listToVal ((valToList xss).flatMap valToList)`. -/
def listConcat : PolyClocked :=
  let revFlat := of_fold (const .nil) (comp listRevAppend (mkPair fst foldAcc)) 2 1 (fun x pref hpref => by
    have hrec : ∀ (l : List Val) (accL : List Val),
        l.foldl (fun acc h =>
          (comp listRevAppend (mkPair fst foldAcc)).eval (.pair h (.pair acc x.snd)))
          (listToVal accL) =
          listToVal ((l.flatMap valToList).reverse ++ accL) := by
      intro l; induction l with
      | nil => intro accL; simp
      | cons h t ih =>
        intro accL
        simp only [List.foldl_cons, List.flatMap_cons, List.reverse_append, List.append_assoc]
        have hs : (comp listRevAppend (mkPair fst foldAcc)).eval
            (.pair h (.pair (listToVal accL) x.snd)) =
            listToVal ((valToList h).reverse ++ accL) := by
          simp only [comp_eval, listRevAppend, of_fold, mkPair_eval, fst_eval, foldAcc_eval,
            id_eval, Val.fst_pair, Val.snd_pair]
          rw [foldVal_eq_foldl]
          have hfn : (fun a u => (mkPair fst foldAcc).eval (.pair u (.pair a (listToVal accL)))) =
              (fun a u => Val.pair u a) := by
            funext a u; simp
          rw [hfn, foldl_pair_listToVal]
        rw [hs, ih ((valToList h).reverse ++ accL)]
    have h0 : (const .nil).eval x.snd = listToVal [] := rfl
    rw [h0, hrec pref [], List.append_nil, listToVal_size_eq]
    have hsum_rev : (((pref.flatMap valToList).reverse).map (fun v => v.size + 1)).sum =
        ((pref.flatMap valToList).map (fun v => v.size + 1)).sum := by
      rw [List.map_reverse, List.sum_reverse]
    rw [hsum_rev]
    have hflat_le : ∀ l : List Val,
        ((l.flatMap valToList).map (fun v => v.size + 1)).sum ≤
          (l.map (fun u => u.size + 1)).sum := by
      intro l; induction l with
      | nil => simp
      | cons h t ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        have hh := valToList_sum_size_lt h
        omega
    have h1 := hflat_le pref
    have h2 := sum_size_le_of_prefix hpref
    have h3 := valToList_sum_size_lt x.fst
    have h4 := x.fst_size_le
    simp only [pow_one]; omega)
  (comp listRev (comp revFlat (mkPair id (const .nil)))).ofEq
    (fun xss => listToVal ((valToList xss).flatMap valToList)) (fun xss => by
      simp only [comp_eval, listRev, ofEq_eval, revFlat, of_fold, mkPair_eval, id_eval,
        const_eval, Val.fst_pair, Val.snd_pair]
      rw [foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (accL : List Val),
          l.foldl (fun acc h =>
            (comp listRevAppend (mkPair fst foldAcc)).eval (.pair h (.pair acc .nil)))
            (listToVal accL) =
            listToVal ((l.flatMap valToList).reverse ++ accL) := by
        intro l; induction l with
        | nil => intro accL; simp
        | cons h t ih =>
          intro accL
          simp only [List.foldl_cons, List.flatMap_cons, List.reverse_append, List.append_assoc]
          have hs : (comp listRevAppend (mkPair fst foldAcc)).eval
              (.pair h (.pair (listToVal accL) .nil)) =
              listToVal ((valToList h).reverse ++ accL) := by
            simp only [comp_eval, listRevAppend, of_fold, mkPair_eval, fst_eval, foldAcc_eval,
              id_eval, Val.fst_pair, Val.snd_pair]
            rw [foldVal_eq_foldl]
            have hfn : (fun a u => (mkPair fst foldAcc).eval (.pair u (.pair a (listToVal accL)))) =
                (fun a u => Val.pair u a) := by
              funext a u; simp
            rw [hfn, foldl_pair_listToVal]
          rw [hs, ih ((valToList h).reverse ++ accL)]
      simpa [listToVal] using
        congrArg (fun v => listToVal (valToList v).reverse) (hrec (valToList xss) []))

/-- `PolyClocked` list prefix extraction: maps `(k, xs)` to `listToVal ((valToList xs).take (valToNat k))`. -/
def listTake : PolyClocked :=
  -- Step maintains `(revPrefix, remList)`: at each tick of `k`, moves head of `remList` to `revPrefix`.
  let step := cond (comp isPair (comp snd foldAcc))
    (mkPair (mkPair (comp fst (comp snd foldAcc)) (comp fst foldAcc))
      (comp snd (comp snd foldAcc)))
    foldAcc
  let raw := of_fold (mkPair (const .nil) id) step 2 1 (fun x pref _ => by
    have hinv : ∀ (l : List Val) (accL rem : Val),
        (l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd)))
          (.pair accL rem)).size ≤ accL.size + rem.size + 1 := by
      intro l; induction l with
      | nil => intro accL rem; simp [Val.size]
      | cons h t ih =>
        intro accL rem
        simp only [List.foldl_cons]
        cases rem with
        | nil =>
          have hs : step.eval (.pair h (.pair (.pair accL .nil) x.snd)) = .pair accL .nil := rfl
          rw [hs]; exact ih accL .nil
        | bit b =>
          have hs : step.eval (.pair h (.pair (.pair accL (.bit b)) x.snd)) =
              .pair accL (.bit b) := rfl
          rw [hs]; exact ih accL (.bit b)
        | pair u v =>
          have hs : step.eval (.pair h (.pair (.pair accL (.pair u v)) x.snd)) =
              .pair (.pair u accL) v := rfl
          rw [hs]
          have h1 := ih (.pair u accL) v
          simp only [Val.size] at h1 ⊢; omega
    have h0 : (mkPair (const .nil) id).eval x.snd = .pair .nil x.snd := rfl
    rw [h0]
    have h1 := hinv pref .nil x.snd
    have h2 := x.snd_size_le
    simp only [Val.size, pow_one] at h1 ⊢; omega)
  (comp listRev (comp fst raw)).ofEq
    (fun x => listToVal ((valToList x.snd).take (valToNat x.fst))) (fun x => by
      simp only [comp_eval, listRev, ofEq_eval, fst_eval, raw, of_fold]
      rw [foldVal_eq_foldl]
      have hrec : ∀ (l : List Val) (accL : List Val) (rem : Val),
          (l.foldl (fun acc h => step.eval (.pair h (.pair acc x.snd)))
            (.pair (listToVal accL) rem)).fst =
            listToVal (((valToList rem).take l.length).reverse ++ accL) := by
        intro l; induction l with
        | nil => intro accL rem; simp
        | cons h t ih =>
          intro accL rem
          simp only [List.foldl_cons, List.length_cons]
          cases rem with
          | nil =>
            have hs : step.eval (.pair h (.pair (.pair (listToVal accL) .nil) x.snd)) =
                .pair (listToVal accL) .nil := rfl
            rw [hs, ih accL .nil]; simp [valToList]
          | bit b =>
            have hs : step.eval (.pair h (.pair (.pair (listToVal accL) (.bit b)) x.snd)) =
                .pair (listToVal accL) (.bit b) := rfl
            rw [hs, ih accL (.bit b)]; simp [valToList]
          | pair u v =>
            have hs : step.eval (.pair h (.pair (.pair (listToVal accL) (.pair u v)) x.snd)) =
                .pair (listToVal (u :: accL)) v := rfl
            rw [hs, ih (u :: accL) v]
            simp [valToList, List.take_succ_cons, List.reverse_cons, List.append_assoc]
      have h0 : (mkPair (const .nil) id).eval x.snd = .pair (listToVal []) x.snd := rfl
      rw [h0, hrec (valToList x.fst) [] x.snd, List.append_nil, valToList_listToVal,
        List.reverse_reverse, valToList_length])

end PolyClocked

/-! ## Section 5: Concrete Base Complexity Classes (`InP`, `InNP`, `InCoNP`, `PolyReduces`) -/

/-- A language `L : Val → Bool` belongs to `InP` iff some concrete clocked polynomial-time
transducer `f : PolyClocked` decides `L x` for every `x : Val`. -/
def InP (L : Val → Bool) : Prop :=
  ∃ f : PolyClocked, ∀ x : Val, f.evalBool x = L x

/-- Concrete nondeterministic polynomial-time verifier: a `PolyClocked` verifier `verify` paired
with explicit polynomial witness-size constants `(cw, dw)`. -/
structure NPVerifier where
  -- Concrete clocked polynomial-time verification transducer on `Val.pair x w`.
  verify : PolyClocked
  -- Multiplicative constant for the polynomial witness-size bound.
  cw : ℕ
  -- Degree for the polynomial witness-size bound.
  dw : ℕ

/-- Acceptance predicate of a concrete `NPVerifier` `V` on input `x`. -/
def NPVerifier.accepts (V : NPVerifier) (x : Val) : Prop :=
  ∃ w : Val, w.size ≤ V.cw * (x.size + 1) ^ V.dw ∧ V.verify.evalBool (.pair x w) = true

/-- A language `L : Val → Bool` belongs to `InNP` iff it is accepted by some concrete
`NPVerifier`. -/
def InNP (L : Val → Bool) : Prop :=
  ∃ V : NPVerifier, ∀ x : Val, L x = true ↔ V.accepts x

/-- A language `L : Val → Bool` belongs to `InCoNP` iff its complement belongs to `InNP`. -/
def InCoNP (L : Val → Bool) : Prop :=
  InNP (fun x => !L x)

/-- Concrete polynomial-time many-one reducibility (`L₁ ≤_m^p L₂`) via a `PolyClocked`
transducer. -/
def PolyReduces (L₁ L₂ : Val → Bool) : Prop :=
  ∃ f : PolyClocked, ∀ x : Val, L₁ x = L₂ (f.eval x)

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Val → Bool} (hL : InP L) : InP (fun x => !L x) := by
  rcases hL with ⟨f, hf⟩
  refine ⟨PolyClocked.notB f, fun x => ?_⟩
  simp only [PolyClocked.evalBool, PolyClocked.notB_eval, Val.toBool_bit]
  rw [← hf x]; rfl

/-- `P ⊆ NP`: every `InP` language admits an `NPVerifier` ignoring the witness. -/
theorem inP_subset_inNP {L : Val → Bool} (hL : InP L) : InNP L := by
  rcases hL with ⟨f, hf⟩
  refine ⟨⟨PolyClocked.comp f PolyClocked.fst, 1, 0⟩, fun x => ?_⟩
  simp only [NPVerifier.accepts, PolyClocked.evalBool, PolyClocked.comp, PolyClocked.fst,
    Val.fst, pow_zero, mul_one]
  constructor
  · intro hx
    refine ⟨.nil, by simp [Val.size], ?_⟩
    simpa [PolyClocked.evalBool] using (hf x).trans hx
  · rintro ⟨_, _, hw⟩
    exact (hf x).symm.trans hw

/-- `P ⊆ co-NP`. -/
theorem inP_subset_inCoNP {L : Val → Bool} (hL : InP L) : InCoNP L :=
  inP_subset_inNP (inP_compl hL)

/-- Reflexivity of `PolyReduces`. -/
theorem polyReduces_refl (L : Val → Bool) : PolyReduces L L :=
  ⟨PolyClocked.id, fun _ => rfl⟩

/-- Transitivity of `PolyReduces`. -/
theorem polyReduces_trans {L₁ L₂ L₃ : Val → Bool}
    (h₁₂ : PolyReduces L₁ L₂) (h₂₃ : PolyReduces L₂ L₃) : PolyReduces L₁ L₃ := by
  rcases h₁₂ with ⟨f, hf⟩
  rcases h₂₃ with ⟨g, hg⟩
  exact ⟨PolyClocked.comp g f, fun x => (hf x).trans (hg (f.eval x))⟩

/-! ## Section 6: Wagner's Four `Θ₂^P` Access Models -/

/-- Tagged disjoint union of two languages `A₁ ⊕ A₂`: `pair (bit false) q` queries `A₁ q`,
`pair (bit true) q` queries `A₂ q`, and malformed inputs evaluate to `false`. -/
def disjointUnion (A₁ A₂ : Val → Bool) : Val → Bool
  | .pair (.bit false) q => A₁ q
  | .pair (.bit true) q => A₂ q
  | _ => false

/-- Disjoint union of two `InNP` languages belongs to `InNP`. -/
theorem inNP_disjointUnion {A₁ A₂ : Val → Bool} (h₁ : InNP A₁) (h₂ : InNP A₂) :
    InNP (disjointUnion A₁ A₂) := by
  rcases h₁ with ⟨V₁, hV₁⟩
  rcases h₂ with ⟨V₂, hV₂⟩
  let qArg := PolyClocked.comp PolyClocked.snd PolyClocked.fst
  let tagArg := PolyClocked.comp PolyClocked.fst PolyClocked.fst
  let wArg := PolyClocked.snd
  let checkSize₁ := PolyClocked.comp PolyClocked.natLe
    (PolyClocked.mkPair (PolyClocked.comp PolyClocked.sizeUnary wArg)
      (PolyClocked.comp (PolyClocked.polyBoundUnary V₁.cw V₁.dw) qArg))
  let checkSize₂ := PolyClocked.comp PolyClocked.natLe
    (PolyClocked.mkPair (PolyClocked.comp PolyClocked.sizeUnary wArg)
      (PolyClocked.comp (PolyClocked.polyBoundUnary V₂.cw V₂.dw) qArg))
  let check₁ := PolyClocked.andB checkSize₁
    (PolyClocked.comp V₁.verify (PolyClocked.mkPair qArg wArg))
  let check₂ := PolyClocked.andB checkSize₂
    (PolyClocked.comp V₂.verify (PolyClocked.mkPair qArg wArg))
  let body := PolyClocked.cond (PolyClocked.eqVal tagArg (PolyClocked.const (.bit false))) check₁
    (PolyClocked.cond (PolyClocked.eqVal tagArg (PolyClocked.const (.bit true))) check₂
      (PolyClocked.const (.bit false)))
  let ver := PolyClocked.cond (PolyClocked.comp PolyClocked.isPair PolyClocked.fst) body
    (PolyClocked.const (.bit false))
  refine ⟨⟨ver, V₁.cw + V₂.cw, max V₁.dw V₂.dw⟩, fun x => ?_⟩
  cases x with
  | nil =>
    simp only [disjointUnion, NPVerifier.accepts, ver, PolyClocked.evalBool, PolyClocked.cond_eval,
      PolyClocked.comp_eval, PolyClocked.isPair_eval, PolyClocked.fst_eval, PolyClocked.const_eval,
      Val.fst_pair, Val.isPair, Val.toBool_bit, Bool.false_eq_true, ↓reduceIte, and_false,
      exists_false]
  | bit b =>
    simp only [disjointUnion, NPVerifier.accepts, ver, PolyClocked.evalBool, PolyClocked.cond_eval,
      PolyClocked.comp_eval, PolyClocked.isPair_eval, PolyClocked.fst_eval, PolyClocked.const_eval,
      Val.fst_pair, Val.isPair, Val.toBool_bit, Bool.false_eq_true, ↓reduceIte, and_false,
      exists_false]
  | pair t q =>
    cases t with
    | nil =>
      simp only [disjointUnion, NPVerifier.accepts, ver, body, tagArg, PolyClocked.evalBool,
        PolyClocked.cond_eval, PolyClocked.comp_eval, PolyClocked.isPair_eval, PolyClocked.fst_eval,
        PolyClocked.eqVal_eval, PolyClocked.const_eval, Val.fst_pair, Val.isPair, Val.toBool_bit,
        ↓reduceIte, reduceCtorEq, decide_false, Bool.false_eq_true, and_false, exists_false]
    | pair a b =>
      simp only [disjointUnion, NPVerifier.accepts, ver, body, tagArg, PolyClocked.evalBool,
        PolyClocked.cond_eval, PolyClocked.comp_eval, PolyClocked.isPair_eval, PolyClocked.fst_eval,
        PolyClocked.eqVal_eval, PolyClocked.const_eval, Val.fst_pair, Val.isPair, Val.toBool_bit,
        ↓reduceIte, reduceCtorEq, decide_false, Bool.false_eq_true, and_false, exists_false]
    | bit b =>
      have hqle : q.size + 1 ≤ (Val.pair (.bit b) q).size + 1 := by simp [Val.size]; omega
      have hN : 1 ≤ (Val.pair (.bit b) q).size + 1 := by omega
      cases b with
      | false =>
        simp only [disjointUnion]
        rw [hV₁ q]
        simp only [NPVerifier.accepts]
        constructor
        · rintro ⟨w, hw, hacc⟩
          refine ⟨w, le_trans hw ?_, ?_⟩
          · calc
              V₁.cw * (q.size + 1) ^ V₁.dw
                  ≤ V₁.cw * ((Val.pair (.bit false) q).size + 1) ^ V₁.dw :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqle _)
              _ ≤ V₁.cw * ((Val.pair (.bit false) q).size + 1) ^ max V₁.dw V₂.dw :=
                    Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_max_left _ _))
              _ ≤ (V₁.cw + V₂.cw) * ((Val.pair (.bit false) q).size + 1) ^ max V₁.dw V₂.dw :=
                    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
          · simp only [ver, body, check₁, checkSize₁, tagArg, qArg, wArg, PolyClocked.evalBool,
              PolyClocked.cond_eval, PolyClocked.andB_eval, PolyClocked.comp_eval,
              PolyClocked.isPair_eval, PolyClocked.eqVal_eval, PolyClocked.const_eval,
              PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
              PolyClocked.natLe_eval, PolyClocked.sizeUnary_eval, PolyClocked.polyBoundUnary_eval,
              Val.fst_pair, Val.snd_pair, Val.isPair, Val.toBool_bit,
              decide_true, ↓reduceIte, valToNat_natToVal, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hw, hacc⟩
        · rintro ⟨w, _, hacc⟩
          simp only [ver, body, check₁, checkSize₁, tagArg, qArg, wArg, PolyClocked.evalBool,
            PolyClocked.cond_eval, PolyClocked.andB_eval, PolyClocked.comp_eval,
            PolyClocked.isPair_eval, PolyClocked.eqVal_eval, PolyClocked.const_eval,
            PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
            PolyClocked.natLe_eval, PolyClocked.sizeUnary_eval, PolyClocked.polyBoundUnary_eval,
            Val.fst_pair, Val.snd_pair, Val.isPair, Val.toBool_bit,
            decide_true, ↓reduceIte, valToNat_natToVal, Bool.and_eq_true, decide_eq_true_eq] at hacc
          exact ⟨w, hacc.1, hacc.2⟩
      | true =>
        simp only [disjointUnion]
        rw [hV₂ q]
        simp only [NPVerifier.accepts]
        constructor
        · rintro ⟨w, hw, hacc⟩
          refine ⟨w, le_trans hw ?_, ?_⟩
          · calc
              V₂.cw * (q.size + 1) ^ V₂.dw
                  ≤ V₂.cw * ((Val.pair (.bit true) q).size + 1) ^ V₂.dw :=
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqle _)
              _ ≤ V₂.cw * ((Val.pair (.bit true) q).size + 1) ^ max V₁.dw V₂.dw :=
                    Nat.mul_le_mul_left _ (pow_le_pow_of_le hN (le_max_right _ _))
              _ ≤ (V₁.cw + V₂.cw) * ((Val.pair (.bit true) q).size + 1) ^ max V₁.dw V₂.dw :=
                    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
          · simp only [ver, body, check₂, checkSize₂, tagArg, qArg, wArg, PolyClocked.evalBool,
              PolyClocked.cond_eval, PolyClocked.andB_eval, PolyClocked.comp_eval,
              PolyClocked.isPair_eval, PolyClocked.eqVal_eval, PolyClocked.const_eval,
              PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
              PolyClocked.natLe_eval, PolyClocked.sizeUnary_eval, PolyClocked.polyBoundUnary_eval,
              Val.fst_pair, Val.snd_pair, Val.isPair, Val.toBool_bit,
              Val.bit.injEq, Bool.true_eq_false, decide_false, Bool.false_eq_true,
              decide_true, ↓reduceIte, valToNat_natToVal, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hw, hacc⟩
        · rintro ⟨w, _, hacc⟩
          simp only [ver, body, check₂, checkSize₂, tagArg, qArg, wArg, PolyClocked.evalBool,
            PolyClocked.cond_eval, PolyClocked.andB_eval, PolyClocked.comp_eval,
            PolyClocked.isPair_eval, PolyClocked.eqVal_eval, PolyClocked.const_eval,
            PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
            PolyClocked.natLe_eval, PolyClocked.sizeUnary_eval, PolyClocked.polyBoundUnary_eval,
            Val.fst_pair, Val.snd_pair, Val.isPair, Val.toBool_bit,
            Val.bit.injEq, Bool.true_eq_false, decide_false, Bool.false_eq_true,
            decide_true, ↓reduceIte, valToNat_natToVal, Bool.and_eq_true, decide_eq_true_eq] at hacc
          exact ⟨w, hacc.1, hacc.2⟩

/-- Concrete non-adaptive (parallel / truth-table) oracle machine: generates a polynomial-length
list of queries `q₁, ..., q_m` in one round via `genQueries`, receives the answer vector
`a ∈ {false, true}^m`, and evaluates `post` on `(x, a)`. -/
structure ParallelQueryMachine where
  -- Concrete `PolyClocked` transducer generating the list of parallel queries on input `x`.
  genQueries : PolyClocked
  -- Concrete `PolyClocked` post-processor evaluating `(x, wordToVal answers)`.
  post : PolyClocked

/-- List of parallel queries emitted by `M` on input `x`. -/
def ParallelQueryMachine.queries (M : ParallelQueryMachine) (x : Val) : List Val :=
  valToList (M.genQueries.eval x)

/-- Parallel query count is automatically polynomially bounded by `M.genQueries`'s clock. -/
theorem ParallelQueryMachine.queries_length_le (M : ParallelQueryMachine) (x : Val) :
    (M.queries x).length ≤ (M.genQueries.c + 1) * (x.size + 1) ^ max M.genQueries.d 1 := by
  unfold queries
  rw [valToList_length]
  have h1 := valToNat_lt_size (M.genQueries.eval x)
  have h2 := M.genQueries.eval_size_le x
  omega

/-- Concrete execution of a `ParallelQueryMachine` with oracle `A` on input `x`. -/
def ParallelQueryMachine.eval (M : ParallelQueryMachine) (A : Val → Bool) (x : Val) : Bool :=
  M.post.evalBool (.pair x (wordToVal ((M.queries x).map A)))

/-- **`P^{NP_{||}}` (`InPParallelNP`):** languages decided by a concrete `ParallelQueryMachine`
querying an `InNP` oracle in one non-adaptive round. -/
def InPParallelNP (L : Val → Bool) : Prop :=
  ∃ (A : Val → Bool), InNP A ∧ ∃ (M : ParallelQueryMachine), ∀ x : Val, M.eval A x = L x

/-- **`P^{NP_{||}[m(n)]}` (`InPParallelNPBounded`):** parallel `NP`-oracle class with explicit
query-count upper bound `m : ℕ → ℕ`. -/
def InPParallelNPBounded (m : ℕ → ℕ) (L : Val → Bool) : Prop :=
  ∃ (A : Val → Bool), InNP A ∧ ∃ (M : ParallelQueryMachine),
    (∀ x : Val, (M.queries x).length ≤ m x.size) ∧ ∀ x : Val, M.eval A x = L x

/-- Concrete adaptive query-bounded oracle machine: makes `valToNat (boundProg.eval x)` adaptive
queries to an oracle, computing each query from `(x, history)` via `nextQuery` and the final
decision from `(x, finalHistory)` via `finish`. -/
structure AdaptiveQueryMachine where
  -- Concrete `PolyClocked` unary query-budget generator on input `x`.
  boundProg : PolyClocked
  -- Concrete `PolyClocked` next-query generator on `Val.pair x (wordToVal history)`.
  nextQuery : PolyClocked
  -- Concrete `PolyClocked` final decision transducer on `Val.pair x (wordToVal history)`.
  finish : PolyClocked

/-- Exact number of adaptive queries issued by `M` on input `x`. -/
def AdaptiveQueryMachine.numQueries (M : AdaptiveQueryMachine) (x : Val) : ℕ :=
  valToNat (M.boundProg.eval x)

/-- Concrete step-by-step adaptive oracle transcript of length `k` for `M` on `(A, x)`. -/
def AdaptiveQueryMachine.runSteps (M : AdaptiveQueryMachine) (A : Val → Bool) (x : Val) :
    ℕ → Word
  | 0 => []
  | k + 1 =>
    let hist := M.runSteps A x k
    let q := M.nextQuery.eval (.pair x (wordToVal hist))
    hist ++ [A q]

/-- The transcript produced by `runSteps A x k` has exact length `k`. -/
@[simp] theorem AdaptiveQueryMachine.runSteps_length (M : AdaptiveQueryMachine)
    (A : Val → Bool) (x : Val) : ∀ k : ℕ, (M.runSteps A x k).length = k
  | 0 => rfl
  | k + 1 => by simp [runSteps, runSteps_length M A x k]

/-- Concrete execution of an `AdaptiveQueryMachine` with oracle `A` on input `x`. -/
def AdaptiveQueryMachine.eval (M : AdaptiveQueryMachine) (A : Val → Bool) (x : Val) : Bool :=
  M.finish.evalBool (.pair x (wordToVal (M.runSteps A x (M.numQueries x))))

/-- **`P^{NP[q(n)]}` (`InPAdaptiveNP`):** languages decided by a concrete `AdaptiveQueryMachine`
issuing at most `q(|x|)` adaptive queries to an `InNP` oracle. -/
def InPAdaptiveNP (q : ℕ → ℕ) (L : Val → Bool) : Prop :=
  ∃ (A : Val → Bool), InNP A ∧ ∃ (M : AdaptiveQueryMachine),
    (∀ x : Val, M.numQueries x ≤ q x.size) ∧ ∀ x : Val, M.eval A x = L x

/-- **`P^{NP[O(log n)]}` (`InPLogNP`):** adaptive logarithmic-query `NP` oracle class with
query bound `q(n) = c * ⌈log₂(n + 2)⌉ + c`. -/
def InPLogNP (L : Val → Bool) : Prop :=
  ∃ c : ℕ, InPAdaptiveNP (fun n => c * Nat.clog 2 (n + 2) + c) L

/-- Largest index `k ∈ {1, ..., m}` satisfying `P k = true` (or `0` if none). -/
def maxTrue (P : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if P (m + 1) then m + 1 else maxTrue P m

/-- `maxTrue P m` never exceeds `m`. -/
theorem maxTrue_le (P : ℕ → Bool) : ∀ m : ℕ, maxTrue P m ≤ m
  | 0 => le_rfl
  | m + 1 => by
    unfold maxTrue
    split_ifs
    · exact le_rfl
    · exact Nat.le_succ_of_le (maxTrue_le P m)

/-- If `maxTrue P m > 0`, then `P (maxTrue P m) = true`. -/
theorem maxTrue_spec_true (P : ℕ → Bool) : ∀ m : ℕ, 0 < maxTrue P m → P (maxTrue P m) = true
  | 0, h => by simp [maxTrue] at h
  | m + 1, h => by
    unfold maxTrue at h ⊢
    split_ifs at h ⊢ with hp
    · exact hp
    · exact maxTrue_spec_true P m h

/-- Every index strictly above `maxTrue P m` and at most `m` evaluates `P` to `false`. -/
theorem maxTrue_spec_maximal (P : ℕ → Bool) :
    ∀ (m k : ℕ), maxTrue P m < k → k ≤ m → P k = false
  | 0, k, _, hkm => by omega
  | m + 1, k, hlt, hkm => by
    unfold maxTrue at hlt
    split_ifs at hlt with hp
    · omega
    · by_cases heq : k = m + 1
      · subst heq; exact Bool.eq_false_iff.mpr hp
      · exact maxTrue_spec_maximal P m k hlt (by omega)

/-- Characterization of `maxTrue P m` on a downward-monotone (`antitone`) predicate `P`. -/
theorem maxTrue_eq_of_antitone {P : ℕ → Bool} {m c : ℕ}
    (hc : c ≤ m)
    (hlo : ∀ k : ℕ, 1 ≤ k → k ≤ c → P k = true)
    (hhi : ∀ k : ℕ, c < k → k ≤ m → P k = false) :
    maxTrue P m = c := by
  induction m with
  | zero => simp [maxTrue]; omega
  | succ m ih =>
    unfold maxTrue
    by_cases hcm : c = m + 1
    · subst hcm
      have hp : P (m + 1) = true := hlo (m + 1) (by omega) le_rfl
      simp [hp]
    · have hp : P (m + 1) = false := hhi (m + 1) (by omega) le_rfl
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega) (fun k h1 h2 => hhi k h1 (by omega))

/-- Odd-maximum predicate: `true` iff the largest `k ∈ {1, ..., m}` with `P k = true` is odd. -/
def oddMax (P : ℕ → Bool) (m : ℕ) : Bool :=
  decide (maxTrue P m % 2 = 1)

/-- Nested Boolean difference operator on a predicate sequence `P 1, ..., P m`:
`altDiff P 0 = false`, `altDiff P (2j + 1) = altDiff P (2j) || P (2j + 1)`, and
`altDiff P (2j + 2) = altDiff P (2j + 1) && !P (2j + 2)` — literally
`((...((P 1 ∧ ¬P 2) ∨ P 3) ∧ ¬P 4) ...)` (Cai–Hemachandra 1986; Wagner 1987). -/
def altDiff (P : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 =>
    if (k + 1) % 2 = 1 then altDiff P k || P (k + 1)
    else altDiff P k && !P (k + 1)

/-- The nested Boolean difference `altDiff P m` coincides identically with `oddMax P m` for every
predicate `P` and length `m`. -/
theorem altDiff_eq_oddMax (P : ℕ → Bool) :
    ∀ m : ℕ, altDiff P m = oddMax P m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold altDiff oddMax maxTrue
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with hev | hodd
    · simp only [hev, zero_ne_one, ↓reduceIte]
      cases hp : P (m + 1) with
      | false =>
        simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        exact ih
      | true =>
        simp only [Bool.not_true, Bool.and_false, ↓reduceIte, hev, zero_ne_one, decide_false]
    · simp only [hodd, ↓reduceIte]
      cases hp : P (m + 1) with
      | false =>
        simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
      | true =>
        simp only [Bool.or_true, ↓reduceIte, hodd, decide_true]

/-- **`BH_k(NP)` (`InBHK`):** fixed-level Boolean hierarchy over `NP`, given by `k` descending
`NP` languages combined via the nested Boolean difference `altDiff`. -/
def InBHK (k : ℕ) (L : Val → Bool) : Prop :=
  ∃ (A : ℕ → Val → Bool),
    (∀ i : ℕ, 1 ≤ i → i ≤ k → InNP (A i)) ∧
    (∀ i : ℕ, 1 ≤ i → i < k → ∀ x : Val, A (i + 1) x = true → A i x = true) ∧
    (∀ x : Val, L x = altDiff (fun i => A i x) k)

/-- **`BH_{poly}(NP)` (`InMindChangePolyNP`):** polynomial-length nested difference / mind-change
closure over `NP`. -/
def InMindChangePolyNP (L : Val → Bool) : Prop :=
  ∃ (A : Val → Bool), InNP A ∧ ∃ (lenProg : PolyClocked),
    (∀ x : Val, ∀ k : ℕ, 1 ≤ k →
      A (.pair x (natToVal (k + 1))) = true → A (.pair x (natToVal k)) = true) ∧
    (∀ x : Val, L x = altDiff (fun k => A (.pair x (natToVal k))) (valToNat (lenProg.eval x)))

/-- **`OddMax(NP)` (`InOddMaxNP`):** languages decided by whether the maximum `k ≤ poly(|x|)`
with `(x, k) ∈ A` (for an `InNP` predicate `A`) is odd. -/
def InOddMaxNP (L : Val → Bool) : Prop :=
  ∃ (A : Val → Bool), InNP A ∧ ∃ (boundProg : PolyClocked),
    ∀ x : Val, L x = oddMax (fun k => A (.pair x (natToVal k))) (valToNat (boundProg.eval x))

/-! ## Section 7: Basic Closure Properties of `InNP` and `P^{NP_{||}}` -/

/-- `InNP` is closed under `≤_m^p`-reductions (with explicit witness-size verification). -/
theorem inNP_closed_polyReduces {L₁ L₂ : Val → Bool}
    (hRed : PolyReduces L₁ L₂) (h₂ : InNP L₂) : InNP L₁ := by
  rcases hRed with ⟨f, hf⟩
  rcases h₂ with ⟨V, hV⟩
  let dF := max f.d 1
  let fxArg := PolyClocked.comp f PolyClocked.fst
  let checkSize := PolyClocked.comp PolyClocked.natLe
    (PolyClocked.mkPair (PolyClocked.comp PolyClocked.sizeUnary PolyClocked.snd)
      (PolyClocked.comp (PolyClocked.polyBoundUnary V.cw V.dw) fxArg))
  let ver := PolyClocked.andB checkSize
    (PolyClocked.comp V.verify (PolyClocked.mkPair fxArg PolyClocked.snd))
  refine ⟨⟨ver, V.cw * (f.c + 2) ^ V.dw, dF * V.dw⟩, fun x => ?_⟩
  rw [hf x, hV (f.eval x)]
  simp only [NPVerifier.accepts]
  constructor
  · rintro ⟨w, hw, hacc⟩
    refine ⟨w, le_trans hw ?_, ?_⟩
    · let N := x.size + 1
      have hN : 1 ≤ N := by omega
      have hfx : (f.eval x).size + 1 ≤ (f.c + 1) * N ^ dF + 1 := by
        have := f.eval_size_le x; dsimp only [N, dF]; omega
      calc
        V.cw * ((f.eval x).size + 1) ^ V.dw
            ≤ V.cw * ((f.c + 1) * N ^ dF + 1) ^ V.dw :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfx V.dw)
        _ ≤ V.cw * ((f.c + 1 + 1) ^ V.dw * N ^ (dF * V.dw)) :=
              Nat.mul_le_mul_left _ (poly_comp_pow_le hN)
        _ = V.cw * (f.c + 2) ^ V.dw * N ^ (dF * V.dw) := by ring
    · simp only [ver, checkSize, fxArg, PolyClocked.evalBool, PolyClocked.andB_eval,
        PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
        PolyClocked.sizeUnary_eval, Val.fst, Val.snd, Val.toBool_bit, Bool.and_eq_true]
      have hle : PolyClocked.natLe.eval (.pair (natToVal w.size)
          ((PolyClocked.polyBoundUnary V.cw V.dw).eval (f.eval x))) =
          .bit (decide (w.size ≤ V.cw * ((f.eval x).size + 1) ^ V.dw)) := by
        have hp : (PolyClocked.polyBoundUnary V.cw V.dw).eval (f.eval x) =
            natToVal (V.cw * ((f.eval x).size + 1) ^ V.dw) := rfl
        rw [hp]
        change Val.bit (decide (valToNat (natToVal w.size) ≤
          valToNat (natToVal (V.cw * ((f.eval x).size + 1) ^ V.dw)))) = _
        simp
      rw [hle, Val.toBool_bit, decide_eq_true_eq]
      exact ⟨hw, hacc⟩
  · rintro ⟨w, _, hacc⟩
    simp only [ver, checkSize, fxArg, PolyClocked.evalBool, PolyClocked.andB_eval,
      PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
      PolyClocked.sizeUnary_eval, Val.fst, Val.snd, Val.toBool_bit, Bool.and_eq_true] at hacc
    have hle : PolyClocked.natLe.eval (.pair (natToVal w.size)
        ((PolyClocked.polyBoundUnary V.cw V.dw).eval (f.eval x))) =
        .bit (decide (w.size ≤ V.cw * ((f.eval x).size + 1) ^ V.dw)) := by
      have hp : (PolyClocked.polyBoundUnary V.cw V.dw).eval (f.eval x) =
          natToVal (V.cw * ((f.eval x).size + 1) ^ V.dw) := rfl
      rw [hp]
      change Val.bit (decide (valToNat (natToVal w.size) ≤
        valToNat (natToVal (V.cw * ((f.eval x).size + 1) ^ V.dw)))) = _
      simp
    rw [hle, Val.toBool_bit, decide_eq_true_eq] at hacc
    exact ⟨w, hacc.1, hacc.2⟩

/-- `NP ⊆ P^{NP_{||}}`: any `InNP` language is decided with a single parallel query `[x]`. -/
theorem inNP_subset_inPParallelNP {L : Val → Bool} (hL : InNP L) : InPParallelNP L := by
  refine ⟨L, hL, ⟨PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil),
    PolyClocked.comp PolyClocked.fst PolyClocked.snd⟩, fun x => ?_⟩
  simp [ParallelQueryMachine.eval, ParallelQueryMachine.queries, PolyClocked.evalBool,
    valToList, wordToVal, listToVal, Val.fst, Val.snd]

/-- `P ⊆ P^{NP_{||}}`. -/
theorem inP_subset_inPParallelNP {L : Val → Bool} (hL : InP L) : InPParallelNP L :=
  inNP_subset_inPParallelNP (inP_subset_inNP hL)

/-- `P^{NP_{||}}` is closed under complement. -/
theorem inPParallelNP_compl {L : Val → Bool} (hL : InPParallelNP L) :
    InPParallelNP (fun x => !L x) := by
  rcases hL with ⟨A, hA, M, hM⟩
  refine ⟨A, hA, ⟨M.genQueries, PolyClocked.notB M.post⟩, fun x => ?_⟩
  simp only [ParallelQueryMachine.eval, ParallelQueryMachine.queries, PolyClocked.evalBool,
    PolyClocked.notB_eval, Val.toBool_bit]
  have hx := hM x
  unfold ParallelQueryMachine.eval ParallelQueryMachine.queries PolyClocked.evalBool at hx
  rw [hx]

/-- `co-NP ⊆ P^{NP_{||}}`. -/
theorem inCoNP_subset_inPParallelNP {L : Val → Bool} (hL : InCoNP L) : InPParallelNP L := by
  have h1 := inPParallelNP_compl (inNP_subset_inPParallelNP hL)
  simpa [Bool.not_not] using h1

/-- Helper: tag every query in a list with a Boolean oracle selector bit `b`. -/
def tagQueriesProg (b : Bool) : PolyClocked :=
  PolyClocked.comp (PolyClocked.listMap (PolyClocked.mkPair (PolyClocked.const (.bit b))
    PolyClocked.fst)) (PolyClocked.mkPair PolyClocked.id (PolyClocked.const .nil))

/-- Exact semantics of `tagQueriesProg`. -/
@[simp] theorem tagQueriesProg_eval (b : Bool) (qs : List Val) :
    (tagQueriesProg b).eval (listToVal qs) =
      listToVal (qs.map (fun q => Val.pair (.bit b) q)) := by
  simp [tagQueriesProg, PolyClocked.listMap, Val.fst]

/-- `P^{NP_{||}}` is closed under binary Boolean combinations (`combine`), in particular union
and intersection. -/
theorem inPParallelNP_combine {L₁ L₂ : Val → Bool}
    (combine : PolyClocked)
    (h₁ : InPParallelNP L₁) (h₂ : InPParallelNP L₂) :
    InPParallelNP (fun x => (combine.eval (.pair (.bit (L₁ x)) (.bit (L₂ x)))).toBool) := by
  rcases h₁ with ⟨A₁, hA₁, M₁, hM₁⟩
  rcases h₂ with ⟨A₂, hA₂, M₂, hM₂⟩
  let q₁Prog := PolyClocked.comp (tagQueriesProg false) M₁.genQueries
  let q₂Prog := PolyClocked.comp (tagQueriesProg true) M₂.genQueries
  let genBoth := PolyClocked.comp PolyClocked.listAppend (PolyClocked.mkPair q₁Prog q₂Prog)
  let len₁ := PolyClocked.comp PolyClocked.listLenUnary
    (PolyClocked.comp M₁.genQueries PolyClocked.fst)
  let ans₁ := PolyClocked.comp PolyClocked.listTake (PolyClocked.mkPair len₁ PolyClocked.snd)
  let ans₂ := PolyClocked.comp PolyClocked.listDropRaw (PolyClocked.mkPair len₁ PolyClocked.snd)
  let res₁ := PolyClocked.comp M₁.post (PolyClocked.mkPair PolyClocked.fst ans₁)
  let res₂ := PolyClocked.comp M₂.post (PolyClocked.mkPair PolyClocked.fst ans₂)
  let postBoth := PolyClocked.comp combine
    (PolyClocked.mkPair
      (PolyClocked.cond res₁ (PolyClocked.const (.bit true)) (PolyClocked.const (.bit false)))
      (PolyClocked.cond res₂ (PolyClocked.const (.bit true)) (PolyClocked.const (.bit false))))
  refine ⟨disjointUnion A₁ A₂, inNP_disjointUnion hA₁ hA₂, ⟨genBoth, postBoth⟩, fun x => ?_⟩
  have hq1 : q₁Prog.eval x = listToVal ((M₁.queries x).map (fun q => Val.pair (.bit false) q)) := by
    simp only [q₁Prog, PolyClocked.comp_eval, tagQueriesProg, PolyClocked.listMap,
      PolyClocked.ofEq_eval, PolyClocked.mkPair_eval, PolyClocked.id_eval, PolyClocked.const_eval,
      PolyClocked.fst_eval, Val.fst]
    rfl
  have hq2 : q₂Prog.eval x = listToVal ((M₂.queries x).map (fun q => Val.pair (.bit true) q)) := by
    simp only [q₂Prog, PolyClocked.comp_eval, tagQueriesProg, PolyClocked.listMap,
      PolyClocked.ofEq_eval, PolyClocked.mkPair_eval, PolyClocked.id_eval, PolyClocked.const_eval,
      PolyClocked.fst_eval, Val.fst]
    rfl
  have hgen : genBoth.eval x =
      listToVal ((M₁.queries x).map (fun q => Val.pair (.bit false) q) ++
        (M₂.queries x).map (fun q => Val.pair (.bit true) q)) := by
    simp only [genBoth, PolyClocked.comp_eval, PolyClocked.mkPair_eval, hq1, hq2,
      PolyClocked.listAppend_eval]
  have hmaps : ((M₁.queries x).map (fun q => Val.pair (.bit false) q) ++
      (M₂.queries x).map (fun q => Val.pair (.bit true) q)).map (disjointUnion A₁ A₂) =
      (M₁.queries x).map A₁ ++ (M₂.queries x).map A₂ := by
    rw [List.map_append, List.map_map, List.map_map]
    rfl
  have hw_app : wordToVal ((M₁.queries x).map A₁ ++ (M₂.queries x).map A₂) =
      listToVal (((M₁.queries x).map A₁).map Val.bit ++ ((M₂.queries x).map A₂).map Val.bit) := by
    simp [wordToVal, List.map_append]
  have hans1 : ans₁.eval (.pair x (wordToVal ((M₁.queries x).map A₁ ++ (M₂.queries x).map A₂))) =
      wordToVal ((M₁.queries x).map A₁) := by
    simp only [ans₁, len₁, PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval,
      PolyClocked.snd_eval, Val.fst, Val.snd, hw_app]
    have hlt : PolyClocked.listTake.eval
        (.pair (PolyClocked.listLenUnary.eval (M₁.genQueries.eval x))
          (listToVal (((M₁.queries x).map A₁).map Val.bit ++ ((M₂.queries x).map A₂).map Val.bit))) =
        listToVal ((((M₁.queries x).map A₁).map Val.bit ++ ((M₂.queries x).map A₂).map Val.bit).take
          (valToList (M₁.genQueries.eval x)).length) := by
      have hl : PolyClocked.listLenUnary.eval (M₁.genQueries.eval x) =
          natToVal (valToList (M₁.genQueries.eval x)).length := rfl
      rw [hl]
      change listToVal ((valToList (listToVal _)).take (valToNat (natToVal _))) = _
      simp
    rw [hlt, List.take_left' (by simp [ParallelQueryMachine.queries])]
    rfl
  have hans2 : ans₂.eval (.pair x (wordToVal ((M₁.queries x).map A₁ ++ (M₂.queries x).map A₂))) =
      wordToVal ((M₂.queries x).map A₂) := by
    simp only [ans₂, len₁, PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval,
      PolyClocked.snd_eval, Val.fst, Val.snd, hw_app]
    have hl : PolyClocked.listLenUnary.eval (M₁.genQueries.eval x) =
        natToVal (valToList (M₁.genQueries.eval x)).length := rfl
    rw [hl, PolyClocked.listDropRaw_eval, List.drop_left' (by simp [ParallelQueryMachine.queries])]
    rfl
  have hr1 : (res₁.eval (.pair x (wordToVal ((M₁.queries x).map A₁ ++ (M₂.queries x).map A₂)))).toBool =
      L₁ x := by
    simp only [res₁, PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval,
      Val.fst, hans1]
    exact hM₁ x
  have hr2 : (res₂.eval (.pair x (wordToVal ((M₁.queries x).map A₁ ++ (M₂.queries x).map A₂)))).toBool =
      L₂ x := by
    simp only [res₂, PolyClocked.comp_eval, PolyClocked.mkPair_eval, PolyClocked.fst_eval,
      Val.fst, hans2]
    exact hM₂ x
  rw [ParallelQueryMachine.eval, ParallelQueryMachine.queries, hgen, valToList_listToVal, hmaps]
  simp only [postBoth, PolyClocked.evalBool, PolyClocked.comp_eval, PolyClocked.mkPair_eval,
    PolyClocked.cond_eval, PolyClocked.const_eval, hr1, hr2]
  cases L₁ x <;> cases L₂ x <;> rfl

/-- `P^{NP_{||}}` is closed under union. -/
theorem inPParallelNP_union {L₁ L₂ : Val → Bool}
    (h₁ : InPParallelNP L₁) (h₂ : InPParallelNP L₂) :
    InPParallelNP (fun x => L₁ x || L₂ x) := by
  have h := inPParallelNP_combine (PolyClocked.orB PolyClocked.fst PolyClocked.snd) h₁ h₂
  convert h using 1
  funext x
  simp only [PolyClocked.orB_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
    Val.fst, Val.snd, Val.toBool_bit]

/-- `P^{NP_{||}}` is closed under intersection. -/
theorem inPParallelNP_inter {L₁ L₂ : Val → Bool}
    (h₁ : InPParallelNP L₁) (h₂ : InPParallelNP L₂) :
    InPParallelNP (fun x => L₁ x && L₂ x) := by
  have h := inPParallelNP_combine (PolyClocked.andB PolyClocked.fst PolyClocked.snd) h₁ h₂
  convert h using 1
  funext x
  simp only [PolyClocked.andB_eval, PolyClocked.fst_eval, PolyClocked.snd_eval,
    Val.fst, Val.snd, Val.toBool_bit]

/-- `P^{NP_{||}}` is closed under `≤_m^p`-reductions. -/
theorem inPParallelNP_closed_polyReduces {L₁ L₂ : Val → Bool}
    (hRed : PolyReduces L₁ L₂) (h₂ : InPParallelNP L₂) : InPParallelNP L₁ := by
  rcases hRed with ⟨f, hf⟩
  rcases h₂ with ⟨A, hA, M, hM⟩
  refine ⟨A, hA, ⟨PolyClocked.comp M.genQueries f,
    PolyClocked.comp M.post (PolyClocked.mkPair (PolyClocked.comp f PolyClocked.fst)
      PolyClocked.snd)⟩, fun x => ?_⟩
  rw [hf x, ← hM (f.eval x)]
  rfl

end PNP.Wagner87ParallelQueryAndTheta2Core

