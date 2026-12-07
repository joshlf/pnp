/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Clocked Polynomial-Time Oracle Programs, the Polynomial Hierarchy, and Bounded-Query Classes (HHH98 Core)

This module establishes the concrete clocked computational foundation and structural complexity
lattice for Edith Hemaspaandra, Lane A. Hemaspaandra, and Harald Hempel,
*"A Downward Collapse within the Polynomial Hierarchy"*, *SIAM Journal on Computing*
**28**(2):383–393 (1998), `doi:10.1137/s0097539796306474` (14th STACS '97, LNCS 1200,
pp. 319–328, `doi:10.1007/bfb0023469`).

## Architecture

1. **Self-Delimiting Bit-Doubling Pairing & List Codecs (`Section 1`):**
   Defines binary words `Word := List Bool`, prefix-free pairing (`pairWord`, `unpairWord`,
   `fstWord`, `sndWord`) with exact length `|pairWord x y| = 2|x| + |y| + 2`, linked word-list
   encoding (`encodeWordList`, `nthItemAux`), and polynomial-bound arithmetic helpers.
2. **Concrete Clocked Word Transducers (`WordProg`, `PolyWordProg`, `Section 2`):**
   Defines a concrete 20-constructor deterministic transducer syntax `WordProg` with step-counted
   fuel semantics `execFuel : WordProg → Word → Nat → Option (Word × Nat)`. Every operation
   charges explicit operational fuel (`≥ 1`), satisfies fuel monotonicity (`execFuel_mono`),
   step-budget soundness (`execFuel_steps_le`), and the output-length invariant
   `out.length ≤ x.length + steps` (`execFuel_size_le`), yielding the unconditional non-vacuity
   theorem `no_wordProg_exp_output`. `PolyWordProg` packages a `WordProg` with explicit polynomial
   step constants `(c, d)`, accompanied by a compositional combinator library including
   `polyPadProg` (exact unary polynomial length `c * (|x| + 1)^d`).
3. **Concrete Polynomial Hierarchy (`InP`, `InNP`, `InCoNP`, `InSigmaP`, `InPiP`, `InPH`, `Section 3`):**
   Defines `InP` via `PolyWordProg` deciders, `InSigmaP k` via `k` alternating polynomial-length
   bounded quantifiers over a `PolyWordProg` base decider, `InPiP k` by complement duality,
   `InNP := InSigmaP 1`, `InCoNP := InPiP 1`, and `InPH := ∃ k, InSigmaP k`. Proves exact
   closure of `InSigmaP k` and `InPiP k` under polynomial-time many-one reductions (`PolyReduces`),
   union, intersection, quantifier contraction, hierarchy monotonicity, and upward PH collapse
   (`sigmaP_eq_piP_implies_ph_collapse`).
4. **Bounded-Query, Parallel-Query, Stateful Oracle, and Difference Hierarchies (`Section 4`):**
   Defines concrete adaptive `q`-query programs (`AdaptiveQueryProg`, `InPSigmaKBounded k q` =
   `P^{Σ_k^P[q]}`), non-adaptive `q`-query programs (`ParallelQueryProg`, `InPSigmaKParallel k q` =
   `P^{Σ_k^P[q]}_{||}`), polynomially many adaptive query programs (`OracleWordProg`,
   `InDeltaP (k + 1)` = `P^{Σ_k^P}`), the Boolean difference hierarchy (`InDiffHier k m` =
   `DIFF_m(Σ_k^P)`, `InCoDiffHier k m`), and `P`-partitioned classes (`InPPartitionSigmaPi k` =
   `Σ_k^P ⊕_P Π_k^P`). Proves the complete level-`k` structural lattice (`hhh98_structural_lattice`),
   exact characterizations `InDiffHier k 2 = {L₁ \ L₂ | L₁, L₂ ∈ InSigmaP k}`
   (`inDiffHier_two_iff`), `InDiffHier k m ⊆ InPSigmaKParallel k m` (`inDiffHier_subset_parallel`),
   and `InPSigmaKBounded k 1 = InSigmaP k ⊕_P InPiP k` (`inPSigmaKBounded1_iff_pPartition`).
-/

set_option autoImplicit false

namespace PNP.HHH98

/-! ## Section 1: Binary Words, Bit-Doubling Pairing, and Polynomial Arithmetic -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Monotonicity of `N ^ d` in the exponent for `1 ≤ N`. -/
theorem pow_le_pow_right_one {N d₁ d₂ : Nat} (hN : 1 ≤ N) (hd : d₁ ≤ d₂) :
    N ^ d₁ ≤ N ^ d₂ :=
  Nat.pow_le_pow_right hN hd

/-- Sum of two polynomials in `N ≥ 1` is bounded by a single polynomial. -/
theorem poly_add_le {N c₁ d₁ c₂ d₂ : Nat} (hN : 1 ≤ N) :
    c₁ * N ^ d₁ + c₂ * N ^ d₂ ≤ (c₁ + c₂) * N ^ max d₁ d₂ := by
  have h1 : c₁ * N ^ d₁ ≤ c₁ * N ^ max d₁ d₂ :=
    Nat.mul_le_mul_left c₁ (pow_le_pow_right_one hN (Nat.le_max_left d₁ d₂))
  have h2 : c₂ * N ^ d₂ ≤ c₂ * N ^ max d₁ d₂ :=
    Nat.mul_le_mul_left c₂ (pow_le_pow_right_one hN (Nat.le_max_right d₁ d₂))
  rw [Nat.add_mul]
  exact Nat.add_le_add h1 h2

/-- Composition bound: `(c * N ^ d + k) ^ e ≤ (c + k) ^ e * N ^ (d * e)` for `1 ≤ N`. -/
theorem poly_comp_pow_le {N c d k e : Nat} (hN : 1 ≤ N) :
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

/-- Linear-plus-constant bound inside degree-1 polynomial for `1 ≤ N`. -/
theorem linear_le_poly1 {N a b : Nat} (hN : 1 ≤ N) :
    a * N + b ≤ (a + b) * N ^ 1 := by
  have hb : b ≤ b * N := Nat.le_mul_of_pos_right b (by omega)
  rw [Nat.pow_one, Nat.add_mul]
  exact Nat.add_le_add_left hb _

/-- Product of two polynomials in `N`. -/
theorem poly_mul_eq (N c₁ d₁ c₂ d₂ : Nat) :
    (c₁ * N ^ d₁) * (c₂ * N ^ d₂) = (c₁ * c₂) * N ^ (d₁ + d₂) := by
  rw [Nat.pow_add]
  have h1 : c₁ * N ^ d₁ * (c₂ * N ^ d₂) = c₁ * (N ^ d₁ * (c₂ * N ^ d₂)) := Nat.mul_assoc ..
  have h2 : N ^ d₁ * (c₂ * N ^ d₂) = c₂ * (N ^ d₁ * N ^ d₂) := Nat.mul_left_comm ..
  rw [h1, h2, ← Nat.mul_assoc]

/-- Quadratic-vs-exponential helper: `a * a < 2 ^ (a + 4)` for all `a : Nat`. -/
theorem sq_lt_two_pow_add_four (a : Nat) : a * a < 2 ^ (a + 4) := by
  induction a with
  | zero => decide
  | succ n ih =>
      match n with
      | 0 => decide
      | 1 => decide
      | 2 => decide
      | m + 3 =>
          have h2 : 2 ^ (m + 3 + 1 + 4) = 2 * 2 ^ (m + 3 + 4) := by
            rw [show m + 3 + 1 + 4 = (m + 3 + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          have hsq : (m + 3 + 1) * (m + 3 + 1) ≤ 2 * ((m + 3) * (m + 3)) := by
            have : 3 * (m + 3) ≤ (m + 3) * (m + 3) := Nat.mul_le_mul_right (m + 3) (by omega)
            have hmul : (m + 3 + 1) * (m + 3 + 1) = (m + 3) * (m + 3) + 2 * (m + 3) + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
            omega
          omega

/-- Doubles every bit of a binary word for prefix-free self-delimiting pairing. -/
def doubleBits : Word → Word
  | [] => []
  | b :: bs => b :: b :: doubleBits bs

/-- Exact length of `doubleBits x`. -/
@[simp] theorem doubleBits_length (x : Word) : (doubleBits x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
      simp only [doubleBits, List.length_cons, ih]
      omega

/-- Prefix-free pairing of two binary words using bit-doubling and delimiter `[false, true]`. -/
def pairWord (x y : Word) : Word :=
  doubleBits x ++ [false, true] ++ y

/-- Exact length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 2 := by
  simp only [pairWord, List.length_append, doubleBits_length, List.length_cons, List.length_nil]
  omega

/-- Decodes a prefix-free bit-doubled word pair back into `(fst, snd)`. -/
def unpairWord : Word → Word × Word
  | true :: true :: rest =>
      let p := unpairWord rest
      (true :: p.1, p.2)
  | false :: false :: rest =>
      let p := unpairWord rest
      (false :: p.1, p.2)
  | false :: true :: rest => ([], rest)
  | _ => ([], [])

/-- First projection of a bit-doubled word pair. -/
def fstWord (z : Word) : Word := (unpairWord z).1

/-- Second projection of a bit-doubled word pair. -/
def sndWord (z : Word) : Word := (unpairWord z).2

/-- `unpairWord` is the exact left inverse of `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) : unpairWord (pairWord x y) = (x, y) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
      cases b <;> simp only [pairWord, doubleBits, List.cons_append, unpairWord] at ih ⊢ <;>
        rw [ih]

/-- `fstWord` recovers the first component of `pairWord`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by
  simp [fstWord]

/-- `sndWord` recovers the second component of `pairWord`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by
  simp [sndWord]

/-- Combined output length of `unpairWord z` never exceeds `z.length`. -/
theorem unpairWord_length_le (z : Word) :
    (unpairWord z).1.length + (unpairWord z).2.length ≤ z.length := by
  match z with
  | [] => simp [unpairWord]
  | [_] => simp [unpairWord]
  | true :: true :: rest =>
      have ih := unpairWord_length_le rest
      simp only [unpairWord, List.length_cons]
      omega
  | false :: false :: rest =>
      have ih := unpairWord_length_le rest
      simp only [unpairWord, List.length_cons]
      omega
  | false :: true :: rest =>
      simp only [unpairWord, List.length_nil, List.length_cons]
      omega
  | true :: false :: rest =>
      simp [unpairWord]

/-- First projection length never exceeds the input length. -/
theorem fstWord_length_le (z : Word) : (fstWord z).length ≤ z.length := by
  have h := unpairWord_length_le z
  simp only [fstWord] at *
  omega

/-- Second projection length never exceeds the input length. -/
theorem sndWord_length_le (z : Word) : (sndWord z).length ≤ z.length := by
  have h := unpairWord_length_le z
  simp only [sndWord] at *
  omega

/-- Right-nested triple encoding on binary words. -/
def pair3 (a b c : Word) : Word := pairWord a (pairWord b c)

/-- Exact length of `pair3 a b c`. -/
@[simp] theorem pair3_length (a b c : Word) :
    (pair3 a b c).length = 2 * a.length + 2 * b.length + c.length + 4 := by
  simp only [pair3, pairWord_length]
  omega

/-- Encodes a finite list of binary words as a right-nested `pairWord` linked list. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Extracts the `i`-th element of a right-nested `pairWord` linked list (or `[]` past end). -/
def nthItemAux : Nat → Word → Word
  | 0, w => fstWord w
  | n + 1, w => nthItemAux n (sndWord w)

/-- Length of `nthItemAux n w` never exceeds `w.length`. -/
theorem nthItemAux_length_le (n : Nat) (w : Word) : (nthItemAux n w).length ≤ w.length := by
  induction n generalizing w with
  | zero => exact fstWord_length_le w
  | succ n ih => exact Nat.le_trans (ih (sndWord w)) (sndWord_length_le w)

/-- `nthItemAux` recovers the `i`-th element of `encodeWordList ws`. -/
theorem nthItemAux_encodeWordList (ws : List Word) (i : Nat) :
    nthItemAux i (encodeWordList ws) = ws.getD i [] := by
  induction ws generalizing i with
  | nil =>
      induction i with
      | zero => rfl
      | succ n ih => exact ih
  | cons w ws ih =>
      cases i with
      | zero => simp [nthItemAux, encodeWordList]
      | succ n => simp [nthItemAux, encodeWordList, ih]

/-- Length bound on `encodeWordList ws` when every element has length at most `B`. -/
theorem encodeWordList_length_le (ws : List Word) (B : Nat)
    (hB : ∀ w ∈ ws, w.length ≤ B) :
    (encodeWordList ws).length ≤ ws.length * (2 * B + 2) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
      have hw : w.length ≤ B := hB w (List.mem_cons_self ..)
      have hws : (encodeWordList ws).length ≤ ws.length * (2 * B + 2) :=
        ih fun u hu => hB u (List.mem_cons_of_mem _ hu)
      have hmul : (ws.length + 1) * (2 * B + 2) = ws.length * (2 * B + 2) + (2 * B + 2) :=
        Nat.succ_mul ws.length (2 * B + 2)
      simp only [encodeWordList, pairWord_length, List.length_cons]
      omega

/-- Helper: `List.getD` agrees with `xs[i]` whenever `i < xs.length`. -/
private theorem list_getD_eq_getElem {α : Type} (xs : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : xs.getD i d = xs[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Interprets a binary word as a Boolean via its leading bit (`false` on empty word). -/
def wordToBool (w : Word) : Bool := w.headD false

/-- Canonical 1-bit word encoding of a Boolean. -/
def boolToWord (b : Bool) : Word := [b]

/-- Round-trip identity `wordToBool (boolToWord b) = b`. -/
@[simp] theorem wordToBool_boolToWord (b : Bool) : wordToBool (boolToWord b) = b := rfl

/-! ## Section 2: Concrete Clocked Word Transducers (`WordProg` and `PolyWordProg`) -/

/-- Concrete 20-constructor deterministic clocked word transducer syntax. Every constructor has
exact step-counted operational semantics (`execFuel`) charging explicit fuel proportional to the
lengths of its intermediate operands and outputs. -/
inductive WordProg : Type
  -- Identity transducer returning the input word unchanged.
  | id : WordProg
  -- Constant transducer emitting a fixed binary word `w`.
  | const : Word → WordProg
  -- Sequential composition `comp p q` running `q` then `p`.
  | comp : WordProg → WordProg → WordProg
  -- Prepends a constant Boolean bit to the output of `p`.
  | consBit : Bool → WordProg → WordProg
  -- Tests whether the output of `p` is non-empty.
  | isNonEmpty : WordProg → WordProg
  -- Extracts the leading bit of the output of `p` (defaulting to `false`).
  | headBit : WordProg → WordProg
  -- Drops the leading bit of the output of `p`.
  | tailWord : WordProg → WordProg
  -- Boolean negation on the leading bit of `p`.
  | notBit : WordProg → WordProg
  -- Boolean conjunction on the leading bits of `p` and `q`.
  | andBit : WordProg → WordProg → WordProg
  -- Boolean disjunction on the leading bits of `p` and `q`.
  | orBit : WordProg → WordProg → WordProg
  -- Exact structural equality test between the outputs of `p` and `q`.
  | eqWord : WordProg → WordProg → WordProg
  -- Length comparison `|p(x)| ≤ |q(x)|`.
  | leLen : WordProg → WordProg → WordProg
  -- Exact length equality `|p(x)| = |q(x)|`.
  | sameLen : WordProg → WordProg → WordProg
  -- Conditional branch on the leading bit of `c`.
  | iteBit : WordProg → WordProg → WordProg → WordProg
  -- Prefix-free pairing `pairWord (p x) (q x)`.
  | pairW : WordProg → WordProg → WordProg
  -- First projection `fstWord (p x)`.
  | fstW : WordProg → WordProg
  -- Second projection `sndWord (p x)`.
  | sndW : WordProg → WordProg
  -- Drops `|u(x)|` leading bits from `w(x)`.
  | dropLen : WordProg → WordProg → WordProg
  -- Indexes the `|u(x)|`-th item of the right-nested list `w(x)`.
  | nthItem : WordProg → WordProg → WordProg
  -- Emits a unary word of length `|p(x)| * |q(x)|` for polynomial padding.
  | mulLen : WordProg → WordProg → WordProg
  deriving DecidableEq, Repr

/-- Exact step-counted operational semantics for `WordProg`. Returns `some (out, steps)` iff
execution completes within the available `fuel`, charging `steps ≤ fuel`. -/
def WordProg.execFuel : WordProg → Word → Nat → Option (Word × Nat)
  | .id, x, fuel =>
      if 1 ≤ fuel then some (x, 1) else none
  | .const w, _, fuel =>
      let cost := w.length + 1
      if cost ≤ fuel then some (w, cost) else none
  | .comp p q, x, fuel =>
      match q.execFuel x fuel with
      | none => none
      | some (y, s1) =>
          match p.execFuel y (fuel - s1) with
          | none => none
          | some (z, s2) =>
              if s1 + s2 + 1 ≤ fuel then some (z, s1 + s2 + 1) else none
  | .consBit b p, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (y, s) =>
          if s + 1 ≤ fuel then some (b :: y, s + 1) else none
  | .isNonEmpty p, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (y, s) =>
          if s + 1 ≤ fuel then some (boolToWord (!y.isEmpty), s + 1) else none
  | .headBit p, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (y, s) =>
          if s + 1 ≤ fuel then some (boolToWord (wordToBool y), s + 1) else none
  | .tailWord p, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (y, s) =>
          if s + 1 ≤ fuel then some (y.tail, s + 1) else none
  | .notBit p, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (y, s) =>
          if s + 1 ≤ fuel then some (boolToWord (!wordToBool y), s + 1) else none
  | .andBit p q, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (a, s1) =>
          match q.execFuel x (fuel - s1) with
          | none => none
          | some (b, s2) =>
              if s1 + s2 + 1 ≤ fuel then
                some (boolToWord (wordToBool a && wordToBool b), s1 + s2 + 1)
              else none
  | .orBit p q, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (a, s1) =>
          match q.execFuel x (fuel - s1) with
          | none => none
          | some (b, s2) =>
              if s1 + s2 + 1 ≤ fuel then
                some (boolToWord (wordToBool a || wordToBool b), s1 + s2 + 1)
              else none
  | .eqWord p q, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (a, s1) =>
          match q.execFuel x (fuel - s1) with
          | none => none
          | some (b, s2) =>
              let cost := s1 + s2 + a.length + b.length + 1
              if cost ≤ fuel then some (boolToWord (decide (a = b)), cost) else none
  | .leLen p q, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (a, s1) =>
          match q.execFuel x (fuel - s1) with
          | none => none
          | some (b, s2) =>
              let cost := s1 + s2 + a.length + b.length + 1
              if cost ≤ fuel then some (boolToWord (decide (a.length ≤ b.length)), cost) else none
  | .sameLen p q, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (a, s1) =>
          match q.execFuel x (fuel - s1) with
          | none => none
          | some (b, s2) =>
              let cost := s1 + s2 + a.length + b.length + 1
              if cost ≤ fuel then some (boolToWord (decide (a.length = b.length)), cost) else none
  | .iteBit c t e, x, fuel =>
      match c.execFuel x fuel with
      | none => none
      | some (b, s1) =>
          if wordToBool b then
            match t.execFuel x (fuel - s1) with
            | none => none
            | some (y, s2) =>
                if s1 + s2 + 1 ≤ fuel then some (y, s1 + s2 + 1) else none
          else
            match e.execFuel x (fuel - s1) with
            | none => none
            | some (y, s2) =>
                if s1 + s2 + 1 ≤ fuel then some (y, s1 + s2 + 1) else none
  | .pairW p q, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (a, s1) =>
          match q.execFuel x (fuel - s1) with
          | none => none
          | some (b, s2) =>
              let cost := s1 + s2 + 2 * a.length + b.length + 3
              if cost ≤ fuel then some (pairWord a b, cost) else none
  | .fstW p, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (a, s) =>
          let cost := s + a.length + 1
          if cost ≤ fuel then some (fstWord a, cost) else none
  | .sndW p, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (a, s) =>
          let cost := s + a.length + 1
          if cost ≤ fuel then some (sndWord a, cost) else none
  | .dropLen u w, x, fuel =>
      match u.execFuel x fuel with
      | none => none
      | some (a, s1) =>
          match w.execFuel x (fuel - s1) with
          | none => none
          | some (b, s2) =>
              let cost := s1 + s2 + a.length + b.length + 1
              if cost ≤ fuel then some (b.drop a.length, cost) else none
  | .nthItem u w, x, fuel =>
      match u.execFuel x fuel with
      | none => none
      | some (a, s1) =>
          match w.execFuel x (fuel - s1) with
          | none => none
          | some (b, s2) =>
              let cost := s1 + s2 + a.length + b.length + 1
              if cost ≤ fuel then some (nthItemAux a.length b, cost) else none
  | .mulLen p q, x, fuel =>
      match p.execFuel x fuel with
      | none => none
      | some (a, s1) =>
          match q.execFuel x (fuel - s1) with
          | none => none
          | some (b, s2) =>
              let cost := s1 + s2 + a.length * b.length + a.length + b.length + 1
              if cost ≤ fuel then some (List.replicate (a.length * b.length) false, cost) else none

/-- Unbounded functional denotation of a `WordProg`. -/
def WordProg.eval : WordProg → Word → Word
  | .id, x => x
  | .const w, _ => w
  | .comp p q, x => p.eval (q.eval x)
  | .consBit b p, x => b :: p.eval x
  | .isNonEmpty p, x => boolToWord (!(p.eval x).isEmpty)
  | .headBit p, x => boolToWord (wordToBool (p.eval x))
  | .tailWord p, x => (p.eval x).tail
  | .notBit p, x => boolToWord (!wordToBool (p.eval x))
  | .andBit p q, x => boolToWord (wordToBool (p.eval x) && wordToBool (q.eval x))
  | .orBit p q, x => boolToWord (wordToBool (p.eval x) || wordToBool (q.eval x))
  | .eqWord p q, x => boolToWord (decide (p.eval x = q.eval x))
  | .leLen p q, x => boolToWord (decide ((p.eval x).length ≤ (q.eval x).length))
  | .sameLen p q, x => boolToWord (decide ((p.eval x).length = (q.eval x).length))
  | .iteBit c t e, x => if wordToBool (c.eval x) then t.eval x else e.eval x
  | .pairW p q, x => pairWord (p.eval x) (q.eval x)
  | .fstW p, x => fstWord (p.eval x)
  | .sndW p, x => sndWord (p.eval x)
  | .dropLen u w, x => (w.eval x).drop (u.eval x).length
  | .nthItem u w, x => nthItemAux (u.eval x).length (w.eval x)
  | .mulLen p q, x => List.replicate ((p.eval x).length * (q.eval x).length) false

/-- Exact operational step cost of executing a `WordProg` on input `x`. -/
def WordProg.steps : WordProg → Word → Nat
  | .id, _ => 1
  | .const w, _ => w.length + 1
  | .comp p q, x => q.steps x + p.steps (q.eval x) + 1
  | .consBit _ p, x => p.steps x + 1
  | .isNonEmpty p, x => p.steps x + 1
  | .headBit p, x => p.steps x + 1
  | .tailWord p, x => p.steps x + 1
  | .notBit p, x => p.steps x + 1
  | .andBit p q, x => p.steps x + q.steps x + 1
  | .orBit p q, x => p.steps x + q.steps x + 1
  | .eqWord p q, x => p.steps x + q.steps x + (p.eval x).length + (q.eval x).length + 1
  | .leLen p q, x => p.steps x + q.steps x + (p.eval x).length + (q.eval x).length + 1
  | .sameLen p q, x => p.steps x + q.steps x + (p.eval x).length + (q.eval x).length + 1
  | .iteBit c t e, x =>
      c.steps x + (if wordToBool (c.eval x) then t.steps x else e.steps x) + 1
  | .pairW p q, x => p.steps x + q.steps x + 2 * (p.eval x).length + (q.eval x).length + 3
  | .fstW p, x => p.steps x + (p.eval x).length + 1
  | .sndW p, x => p.steps x + (p.eval x).length + 1
  | .dropLen u w, x => u.steps x + w.steps x + (u.eval x).length + (w.eval x).length + 1
  | .nthItem u w, x => u.steps x + w.steps x + (u.eval x).length + (w.eval x).length + 1
  | .mulLen p q, x =>
      p.steps x + q.steps x + (p.eval x).length * (q.eval x).length +
        (p.eval x).length + (q.eval x).length + 1

/-- Every `WordProg` charges at least `1` step on every input. -/
theorem WordProg.steps_pos (p : WordProg) (x : Word) : 1 ≤ p.steps x := by
  cases p <;> simp only [WordProg.steps] <;> omega

/-- Exact specification of `execFuel`: it halts with `(eval, steps)` iff `p.steps x ≤ fuel`. -/
theorem WordProg.execFuel_spec (p : WordProg) (x : Word) (fuel : Nat) :
    p.execFuel x fuel = if p.steps x ≤ fuel then some (p.eval x, p.steps x) else none := by
  induction p generalizing x fuel with
  | id => rfl
  | const w => rfl
  | comp p q ihp ihq =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ihq x fuel]
      by_cases hq : q.steps x ≤ fuel
      · simp only [hq, ↓reduceIte, ihp (q.eval x) (fuel - q.steps x)]
        by_cases hp : p.steps (q.eval x) ≤ fuel - q.steps x
        · simp only [hp, ↓reduceIte]
          rfl
        · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
      · simp only [hq, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | consBit b p ih =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ih x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte]; rfl
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | isNonEmpty p ih =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ih x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte]; rfl
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | headBit p ih =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ih x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte]; rfl
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | tailWord p ih =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ih x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte]; rfl
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | notBit p ih =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ih x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte]; rfl
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | andBit p q ihp ihq =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ihp x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte, ihq x (fuel - p.steps x)]
        by_cases hq : q.steps x ≤ fuel - p.steps x
        · simp only [hq, ↓reduceIte]; rfl
        · simp only [hq, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | orBit p q ihp ihq =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ihp x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte, ihq x (fuel - p.steps x)]
        by_cases hq : q.steps x ≤ fuel - p.steps x
        · simp only [hq, ↓reduceIte]; rfl
        · simp only [hq, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | eqWord p q ihp ihq =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ihp x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte, ihq x (fuel - p.steps x)]
        by_cases hq : q.steps x ≤ fuel - p.steps x
        · simp only [hq, ↓reduceIte]; rfl
        · simp only [hq, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | leLen p q ihp ihq =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ihp x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte, ihq x (fuel - p.steps x)]
        by_cases hq : q.steps x ≤ fuel - p.steps x
        · simp only [hq, ↓reduceIte]; rfl
        · simp only [hq, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | sameLen p q ihp ihq =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ihp x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte, ihq x (fuel - p.steps x)]
        by_cases hq : q.steps x ≤ fuel - p.steps x
        · simp only [hq, ↓reduceIte]; rfl
        · simp only [hq, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | iteBit c t e ihc iht ihe =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ihc x fuel]
      by_cases hc : c.steps x ≤ fuel
      · simp only [hc, ↓reduceIte]
        by_cases hb : wordToBool (c.eval x) = true
        · simp only [hb, ↓reduceIte, iht x (fuel - c.steps x)]
          by_cases ht : t.steps x ≤ fuel - c.steps x
          · simp only [ht, ↓reduceIte]
          · simp only [ht, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, ihe x (fuel - c.steps x)]
          by_cases he : e.steps x ≤ fuel - c.steps x
          · simp only [he, ↓reduceIte]
          · simp only [he, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
      · simp only [hc, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by
          by_cases hb : wordToBool (c.eval x) = true <;> simp [hb] at h <;> omega
  | pairW p q ihp ihq =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ihp x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte, ihq x (fuel - p.steps x)]
        by_cases hq : q.steps x ≤ fuel - p.steps x
        · simp only [hq, ↓reduceIte]; rfl
        · simp only [hq, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | fstW p ih =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ih x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte]; rfl
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | sndW p ih =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ih x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte]; rfl
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | dropLen u w ihu ihw =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ihu x fuel]
      by_cases hu : u.steps x ≤ fuel
      · simp only [hu, ↓reduceIte, ihw x (fuel - u.steps x)]
        by_cases hw : w.steps x ≤ fuel - u.steps x
        · simp only [hw, ↓reduceIte]; rfl
        · simp only [hw, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
      · simp only [hu, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | nthItem u w ihu ihw =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ihu x fuel]
      by_cases hu : u.steps x ≤ fuel
      · simp only [hu, ↓reduceIte, ihw x (fuel - u.steps x)]
        by_cases hw : w.steps x ≤ fuel - u.steps x
        · simp only [hw, ↓reduceIte]; rfl
        · simp only [hw, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
      · simp only [hu, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
  | mulLen p q ihp ihq =>
      simp only [WordProg.execFuel, WordProg.eval, WordProg.steps, ihp x fuel]
      by_cases hp : p.steps x ≤ fuel
      · simp only [hp, ↓reduceIte, ihq x (fuel - p.steps x)]
        by_cases hq : q.steps x ≤ fuel - p.steps x
        · simp only [hq, ↓reduceIte]; rfl
        · simp only [hq, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega
      · simp only [hp, ↓reduceIte]; symm; exact ite_eq_right_iff.mpr fun h => by omega

/-- Exact equivalence between `execFuel` and `(eval, steps)` whenever `p.steps x ≤ fuel`. -/
theorem WordProg.execFuel_eq_some_of_le (p : WordProg) (x : Word) {fuel : Nat}
    (h : p.steps x ≤ fuel) :
    p.execFuel x fuel = some (p.eval x, p.steps x) := by
  simp [p.execFuel_spec x fuel, h]

/-- Soundness of `execFuel`: whenever `execFuel` halts, it agrees with `eval` and `steps ≤ fuel`. -/
theorem WordProg.execFuel_sound (p : WordProg) (x : Word) {fuel : Nat} {y : Word} {s : Nat}
    (h : p.execFuel x fuel = some (y, s)) :
    y = p.eval x ∧ s = p.steps x ∧ s ≤ fuel := by
  rw [p.execFuel_spec x fuel] at h
  by_cases hle : p.steps x ≤ fuel
  · simp only [hle, ↓reduceIte] at h; cases h; exact ⟨rfl, rfl, hle⟩
  · simp only [hle, ↓reduceIte] at h; cases h

/-- Fuel monotonicity of `WordProg.execFuel`. -/
theorem WordProg.execFuel_mono {p : WordProg} {x y : Word} {f₁ f₂ s : Nat}
    (h : p.execFuel x f₁ = some (y, s)) (hle : f₁ ≤ f₂) :
    p.execFuel x f₂ = some (y, s) := by
  obtain ⟨rfl, rfl, hs⟩ := p.execFuel_sound x h
  exact p.execFuel_eq_some_of_le x (Nat.le_trans hs hle)

/-- Step-budget soundness: every halting `execFuel` run uses at most `fuel` steps. -/
theorem WordProg.execFuel_steps_le {p : WordProg} {x y : Word} {fuel s : Nat}
    (h : p.execFuel x fuel = some (y, s)) : s ≤ fuel :=
  (p.execFuel_sound x h).2.2

/-- Fundamental output-length invariant: `(p.eval x).length ≤ x.length + p.steps x`. -/
theorem WordProg.eval_length_le_add_steps (p : WordProg) (x : Word) :
    (p.eval x).length ≤ x.length + p.steps x := by
  induction p generalizing x with
  | id => simp [WordProg.eval, WordProg.steps]
  | const w => simp only [WordProg.eval, WordProg.steps]; omega
  | comp p q ihp ihq =>
      have hq := ihq x
      have hp := ihp (q.eval x)
      simp only [WordProg.eval, WordProg.steps]
      omega
  | consBit b p ih =>
      have hp := ih x
      simp only [WordProg.eval, WordProg.steps, List.length_cons]
      omega
  | isNonEmpty p _ =>
      have := p.steps_pos x
      simp only [WordProg.eval, WordProg.steps, boolToWord, List.length_cons, List.length_nil]
      omega
  | headBit p _ =>
      have := p.steps_pos x
      simp only [WordProg.eval, WordProg.steps, boolToWord, List.length_cons, List.length_nil]
      omega
  | tailWord p ih =>
      have hp := ih x
      have ht : (p.eval x).tail.length ≤ (p.eval x).length := by
        cases p.eval x <;> simp
      simp only [WordProg.eval, WordProg.steps]
      omega
  | notBit p _ =>
      have := p.steps_pos x
      simp only [WordProg.eval, WordProg.steps, boolToWord, List.length_cons, List.length_nil]
      omega
  | andBit p q _ _ =>
      have := p.steps_pos x
      simp only [WordProg.eval, WordProg.steps, boolToWord, List.length_cons, List.length_nil]
      omega
  | orBit p q _ _ =>
      have := p.steps_pos x
      simp only [WordProg.eval, WordProg.steps, boolToWord, List.length_cons, List.length_nil]
      omega
  | eqWord p q _ _ =>
      have := p.steps_pos x
      simp only [WordProg.eval, WordProg.steps, boolToWord, List.length_cons, List.length_nil]
      omega
  | leLen p q _ _ =>
      have := p.steps_pos x
      simp only [WordProg.eval, WordProg.steps, boolToWord, List.length_cons, List.length_nil]
      omega
  | sameLen p q _ _ =>
      have := p.steps_pos x
      simp only [WordProg.eval, WordProg.steps, boolToWord, List.length_cons, List.length_nil]
      omega
  | iteBit c t e _ iht ihe =>
      have ht := iht x
      have he := ihe x
      simp only [WordProg.eval, WordProg.steps]
      split <;> omega
  | pairW p q _ _ =>
      simp only [WordProg.eval, WordProg.steps, pairWord_length]
      omega
  | fstW p _ =>
      have hf := fstWord_length_le (p.eval x)
      simp only [WordProg.eval, WordProg.steps]
      omega
  | sndW p _ =>
      have hs := sndWord_length_le (p.eval x)
      simp only [WordProg.eval, WordProg.steps]
      omega
  | dropLen u w _ _ =>
      simp only [WordProg.eval, WordProg.steps, List.length_drop]
      omega
  | nthItem u w _ _ =>
      have hn := nthItemAux_length_le (u.eval x).length (w.eval x)
      simp only [WordProg.eval, WordProg.steps]
      omega
  | mulLen p q _ _ =>
      simp only [WordProg.eval, WordProg.steps, List.length_replicate]
      omega

/-- Output-size bound directly on `execFuel`: `y.length ≤ x.length + s`. -/
theorem WordProg.execFuel_size_le {p : WordProg} {x y : Word} {fuel s : Nat}
    (h : p.execFuel x fuel = some (y, s)) :
    y.length ≤ x.length + s := by
  obtain ⟨rfl, rfl, _⟩ := p.execFuel_sound x h
  exact p.eval_length_le_add_steps x

/-- A polynomial-time clocked `WordProg` with explicit polynomial step constants `(c, d)` such that
`execFuel` halts within `c * (x.length + 1) ^ d` steps on every input `x`. -/
structure PolyWordProg : Type where
  -- Underlying concrete word transducer program.
  prog : WordProg
  -- Leading multiplicative constant of the step polynomial.
  c : Nat
  -- Degree of the step polynomial.
  d : Nat
  -- Proof that `prog.steps x ≤ c * (x.length + 1) ^ d` for every input `x`.
  steps_le : ∀ x : Word, prog.steps x ≤ c * (x.length + 1) ^ d

/-- Runs a `PolyWordProg` on input `x`. -/
def PolyWordProg.run (P : PolyWordProg) (x : Word) : Word := P.prog.eval x

/-- Halts-within-polynomial-fuel certificate for any `PolyWordProg`. -/
theorem PolyWordProg.execFuel_halts (P : PolyWordProg) (x : Word) :
    ∃ s ≤ P.c * (x.length + 1) ^ P.d,
      P.prog.execFuel x (P.c * (x.length + 1) ^ P.d) = some (P.run x, s) :=
  ⟨P.prog.steps x, P.steps_le x, P.prog.execFuel_eq_some_of_le x (P.steps_le x)⟩

/-- Polynomial output-length upper bound for any `PolyWordProg`. -/
theorem PolyWordProg.run_length_le (P : PolyWordProg) (x : Word) :
    (P.run x).length ≤ (P.c + 1) * (x.length + 1) ^ (max P.d 1) := by
  have h1 := P.prog.eval_length_le_add_steps x
  have h2 := P.steps_le x
  have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hx : x.length ≤ 1 * (x.length + 1) ^ 1 := by simp
  have hsum : P.c * (x.length + 1) ^ P.d + 1 * (x.length + 1) ^ 1 ≤
      (P.c + 1) * (x.length + 1) ^ max P.d 1 := poly_add_le hN
  change (P.prog.eval x).length ≤ _
  omega

/-- Non-vacuity of `PolyWordProg`: no polynomial-time `WordProg` can compute exponential-length
unary outputs `List.replicate (2 ^ x.length) false`. -/
theorem no_wordProg_exp_output :
    ¬∃ P : PolyWordProg, ∀ x : Word, P.run x = List.replicate (2 ^ x.length) false := by
  rintro ⟨P, hP⟩
  let A := P.c + 1
  let D := max P.d 1
  let a := A + D + 10
  let m := a + 6
  have ha2 : a * a < 2 ^ (a + 4) := sq_lt_two_pow_add_four a
  have hpowm : 2 ^ m = 4 * 2 ^ (a + 4) := by
    have hm : m = (a + 4) + 2 := rfl
    rw [hm, Nat.pow_add]
    omega
  have hlt_exp : A + m * D + 1 < 2 ^ m := by
    have hD : D ≤ a := by omega
    have hA : A ≤ a := by omega
    have hmD : m * D ≤ (a + 6) * a := Nat.mul_le_mul_left m hD
    have hexp : (a + 6) * a = a * a + 6 * a := Nat.add_mul a 6 a
    have h7a : 7 * a + 1 ≤ 3 * (a * a) := by
      have : 10 * a ≤ a * a := Nat.mul_le_mul_right a (by omega)
      omega
    omega
  let n := 2 ^ m - 1
  have hn1 : n + 1 = 2 ^ m := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega
  have hA_le : A ≤ 2 ^ A := by
    have hlin : ∀ t : Nat, t < 2 ^ t := by
      intro t
      induction t with
      | zero => decide
      | succ k ih =>
          rw [Nat.pow_succ]
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
          omega
    exact Nat.le_of_lt (hlin A)
  have hbound : A * (n + 1) ^ D < 2 ^ n := by
    calc
      A * (n + 1) ^ D = A * (2 ^ m) ^ D := by rw [hn1]
      _ = A * 2 ^ (m * D) := by rw [← Nat.pow_mul]
      _ ≤ 2 ^ A * 2 ^ (m * D) := Nat.mul_le_mul_right _ hA_le
      _ = 2 ^ (A + m * D) := by rw [← Nat.pow_add]
      _ < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  let x := List.replicate n false
  have hxlen : x.length = n := List.length_replicate
  have hrun := P.run_length_le x
  rw [hP x, List.length_replicate, hxlen] at hrun
  change 2 ^ n ≤ A * (n + 1) ^ D at hrun
  omega

/-! ### Section 2b: Compositional `PolyWordProg` Combinator Library -/

/-- Identity `PolyWordProg`. -/
def PolyWordProg.id : PolyWordProg where
  prog := .id
  c := 1
  d := 0
  steps_le := fun _ => by simp [WordProg.steps]

/-- Constant `PolyWordProg` emitting `w`. -/
def PolyWordProg.const (w : Word) : PolyWordProg where
  prog := .const w
  c := w.length + 1
  d := 0
  steps_le := fun _ => by simp [WordProg.steps]

/-- Sequential composition of two `PolyWordProg`s. -/
def PolyWordProg.comp (P Q : PolyWordProg) : PolyWordProg where
  prog := .comp P.prog Q.prog
  c := Q.c + P.c * (Q.c + 2) ^ P.d + 1
  d := max Q.d (max Q.d 1 * P.d)
  steps_le := fun x => by
    have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hq := Q.steps_le x
    have hlen := Q.run_length_le x
    have hp := P.steps_le (Q.run x)
    have hcomp : ((Q.c + 1) * (x.length + 1) ^ max Q.d 1 + 1) ^ P.d ≤
        (Q.c + 2) ^ P.d * (x.length + 1) ^ (max Q.d 1 * P.d) :=
      poly_comp_pow_le hN
    have hp2 : P.prog.steps (Q.prog.eval x) ≤
        P.c * (Q.c + 2) ^ P.d * (x.length + 1) ^ (max Q.d 1 * P.d) := by
      calc
        P.prog.steps (Q.prog.eval x) ≤ P.c * ((Q.run x).length + 1) ^ P.d := hp
        _ ≤ P.c * ((Q.c + 1) * (x.length + 1) ^ max Q.d 1 + 1) ^ P.d :=
            Nat.mul_le_mul_left P.c (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) P.d)
        _ ≤ P.c * ((Q.c + 2) ^ P.d * (x.length + 1) ^ (max Q.d 1 * P.d)) :=
            Nat.mul_le_mul_left P.c hcomp
        _ = P.c * (Q.c + 2) ^ P.d * (x.length + 1) ^ (max Q.d 1 * P.d) := by
            rw [Nat.mul_assoc]
    have hsum := poly_add_le (N := x.length + 1) (c₁ := Q.c) (d₁ := Q.d)
      (c₂ := P.c * (Q.c + 2) ^ P.d) (d₂ := max Q.d 1 * P.d) hN
    have h1 : 1 ≤ 1 * (x.length + 1) ^ max Q.d (max Q.d 1 * P.d) := by
      simpa using Nat.one_le_pow (max Q.d (max Q.d 1 * P.d)) (x.length + 1) hN
    simp only [WordProg.steps]
    rw [Nat.add_mul]
    omega

/-- Prepends a bit `b` to the output of `P`. -/
def PolyWordProg.consBit (b : Bool) (P : PolyWordProg) : PolyWordProg where
  prog := .consBit b P.prog
  c := P.c + 1
  d := P.d
  steps_le := fun x => by
    have h := P.steps_le x
    have h1 : 1 ≤ (x.length + 1) ^ P.d := Nat.one_le_pow P.d (x.length + 1) (by omega)
    simp only [WordProg.steps, Nat.add_mul, Nat.one_mul]
    omega

/-- Tests whether the output of `P` is non-empty. -/
def PolyWordProg.isNonEmpty (P : PolyWordProg) : PolyWordProg where
  prog := .isNonEmpty P.prog
  c := P.c + 1
  d := P.d
  steps_le := fun x => by
    have h := P.steps_le x
    have h1 : 1 ≤ (x.length + 1) ^ P.d := Nat.one_le_pow P.d (x.length + 1) (by omega)
    simp only [WordProg.steps, Nat.add_mul, Nat.one_mul]
    omega

/-- Extracts the leading bit of `P`. -/
def PolyWordProg.headBit (P : PolyWordProg) : PolyWordProg where
  prog := .headBit P.prog
  c := P.c + 1
  d := P.d
  steps_le := fun x => by
    have h := P.steps_le x
    have h1 : 1 ≤ (x.length + 1) ^ P.d := Nat.one_le_pow P.d (x.length + 1) (by omega)
    simp only [WordProg.steps, Nat.add_mul, Nat.one_mul]
    omega

/-- Drops the leading bit of `P`. -/
def PolyWordProg.tailWord (P : PolyWordProg) : PolyWordProg where
  prog := .tailWord P.prog
  c := P.c + 1
  d := P.d
  steps_le := fun x => by
    have h := P.steps_le x
    have h1 : 1 ≤ (x.length + 1) ^ P.d := Nat.one_le_pow P.d (x.length + 1) (by omega)
    simp only [WordProg.steps, Nat.add_mul, Nat.one_mul]
    omega

/-- Boolean negation on the leading bit of `P`. -/
def PolyWordProg.notBit (P : PolyWordProg) : PolyWordProg where
  prog := .notBit P.prog
  c := P.c + 1
  d := P.d
  steps_le := fun x => by
    have h := P.steps_le x
    have h1 : 1 ≤ (x.length + 1) ^ P.d := Nat.one_le_pow P.d (x.length + 1) (by omega)
    simp only [WordProg.steps, Nat.add_mul, Nat.one_mul]
    omega

/-- Boolean conjunction on the leading bits of `P` and `Q`. -/
def PolyWordProg.andBit (P Q : PolyWordProg) : PolyWordProg where
  prog := .andBit P.prog Q.prog
  c := P.c + Q.c + 1
  d := max P.d Q.d
  steps_le := fun x => by
    have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hp := P.steps_le x
    have hq := Q.steps_le x
    have hsum := poly_add_le (N := x.length + 1) (c₁ := P.c) (d₁ := P.d)
      (c₂ := Q.c) (d₂ := Q.d) hN
    have h1 : 1 ≤ (x.length + 1) ^ max P.d Q.d := Nat.one_le_pow _ _ hN
    simp only [WordProg.steps, Nat.add_mul, Nat.one_mul] at hsum ⊢
    omega

/-- Boolean disjunction on the leading bits of `P` and `Q`. -/
def PolyWordProg.orBit (P Q : PolyWordProg) : PolyWordProg where
  prog := .orBit P.prog Q.prog
  c := P.c + Q.c + 1
  d := max P.d Q.d
  steps_le := fun x => by
    have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hp := P.steps_le x
    have hq := Q.steps_le x
    have hsum := poly_add_le (N := x.length + 1) (c₁ := P.c) (d₁ := P.d)
      (c₂ := Q.c) (d₂ := Q.d) hN
    have h1 : 1 ≤ (x.length + 1) ^ max P.d Q.d := Nat.one_le_pow _ _ hN
    simp only [WordProg.steps, Nat.add_mul, Nat.one_mul] at hsum ⊢
    omega

/-- Structural word equality between `P` and `Q`. -/
def PolyWordProg.eqWord (P Q : PolyWordProg) : PolyWordProg where
  prog := .eqWord P.prog Q.prog
  c := 2 * P.c + 2 * Q.c + 3
  d := max (max P.d 1) (max Q.d 1)
  steps_le := fun x => by
    have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    let D := max (max P.d 1) (max Q.d 1)
    have hpowP : (x.length + 1) ^ P.d ≤ (x.length + 1) ^ D :=
      pow_le_pow_right_one hN (Nat.le_trans (Nat.le_max_left P.d 1) (Nat.le_max_left ..))
    have hpowP1 : (x.length + 1) ^ max P.d 1 ≤ (x.length + 1) ^ D :=
      pow_le_pow_right_one hN (Nat.le_max_left ..)
    have hpowQ : (x.length + 1) ^ Q.d ≤ (x.length + 1) ^ D :=
      pow_le_pow_right_one hN (Nat.le_trans (Nat.le_max_left Q.d 1) (Nat.le_max_right ..))
    have hpowQ1 : (x.length + 1) ^ max Q.d 1 ≤ (x.length + 1) ^ D :=
      pow_le_pow_right_one hN (Nat.le_max_right ..)
    have hp := Nat.le_trans (P.steps_le x) (Nat.mul_le_mul_left P.c hpowP)
    have hq := Nat.le_trans (Q.steps_le x) (Nat.mul_le_mul_left Q.c hpowQ)
    have hlp := Nat.le_trans (P.run_length_le x) (Nat.mul_le_mul_left (P.c + 1) hpowP1)
    have hlq := Nat.le_trans (Q.run_length_le x) (Nat.mul_le_mul_left (Q.c + 1) hpowQ1)
    have h1 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D _ hN
    simp only [WordProg.steps, PolyWordProg.run] at hlp hlq ⊢
    have hmul : (2 * P.c + 2 * Q.c + 3) * (x.length + 1) ^ D =
        P.c * (x.length + 1) ^ D + Q.c * (x.length + 1) ^ D +
        (P.c + 1) * (x.length + 1) ^ D + (Q.c + 1) * (x.length + 1) ^ D +
        (x.length + 1) ^ D := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      have h2p : 2 * (P.c * (x.length + 1) ^ D) =
          P.c * (x.length + 1) ^ D + P.c * (x.length + 1) ^ D := by omega
      have h2q : 2 * (Q.c * (x.length + 1) ^ D) =
          Q.c * (x.length + 1) ^ D + Q.c * (x.length + 1) ^ D := by omega
      omega
    change _ ≤ (2 * P.c + 2 * Q.c + 3) * (x.length + 1) ^ D
    omega

/-- Length comparison `|P(x)| ≤ |Q(x)|`. -/
def PolyWordProg.leLen (P Q : PolyWordProg) : PolyWordProg where
  prog := .leLen P.prog Q.prog
  c := (PolyWordProg.eqWord P Q).c
  d := (PolyWordProg.eqWord P Q).d
  steps_le := fun x => (PolyWordProg.eqWord P Q).steps_le x

/-- Exact length equality `|P(x)| = |Q(x)|`. -/
def PolyWordProg.sameLen (P Q : PolyWordProg) : PolyWordProg where
  prog := .sameLen P.prog Q.prog
  c := (PolyWordProg.eqWord P Q).c
  d := (PolyWordProg.eqWord P Q).d
  steps_le := fun x => (PolyWordProg.eqWord P Q).steps_le x

/-- Conditional branch `if wordToBool (C x) then T x else E x`. -/
def PolyWordProg.iteBit (C T E : PolyWordProg) : PolyWordProg where
  prog := .iteBit C.prog T.prog E.prog
  c := C.c + T.c + E.c + 1
  d := max C.d (max T.d E.d)
  steps_le := fun x => by
    have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    let D := max C.d (max T.d E.d)
    have hc : C.prog.steps x ≤ C.c * (x.length + 1) ^ D :=
      Nat.le_trans (C.steps_le x)
        (Nat.mul_le_mul_left C.c (pow_le_pow_right_one hN (Nat.le_max_left C.d (max T.d E.d))))
    have ht : T.prog.steps x ≤ T.c * (x.length + 1) ^ D :=
      Nat.le_trans (T.steps_le x)
        (Nat.mul_le_mul_left T.c (pow_le_pow_right_one hN
          (Nat.le_trans (Nat.le_max_left T.d E.d) (Nat.le_max_right C.d (max T.d E.d)))))
    have he : E.prog.steps x ≤ E.c * (x.length + 1) ^ D :=
      Nat.le_trans (E.steps_le x)
        (Nat.mul_le_mul_left E.c (pow_le_pow_right_one hN
          (Nat.le_trans (Nat.le_max_right T.d E.d) (Nat.le_max_right C.d (max T.d E.d)))))
    have h1 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D _ hN
    change _ ≤ (C.c + T.c + E.c + 1) * (x.length + 1) ^ D
    simp only [WordProg.steps, Nat.add_mul, Nat.one_mul]
    split <;> omega

/-- Prefix-free pairing `pairWord (P x) (Q x)`. -/
def PolyWordProg.pairW (P Q : PolyWordProg) : PolyWordProg where
  prog := .pairW P.prog Q.prog
  c := 3 * P.c + 2 * Q.c + 6
  d := max (max P.d 1) (max Q.d 1)
  steps_le := fun x => by
    have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    let D := max (max P.d 1) (max Q.d 1)
    have hp : P.prog.steps x ≤ P.c * (x.length + 1) ^ D :=
      Nat.le_trans (P.steps_le x)
        (Nat.mul_le_mul_left P.c (pow_le_pow_right_one hN
          (Nat.le_trans (Nat.le_max_left P.d 1) (Nat.le_max_left (max P.d 1) (max Q.d 1)))))
    have hq : Q.prog.steps x ≤ Q.c * (x.length + 1) ^ D :=
      Nat.le_trans (Q.steps_le x)
        (Nat.mul_le_mul_left Q.c (pow_le_pow_right_one hN
          (Nat.le_trans (Nat.le_max_left Q.d 1) (Nat.le_max_right (max P.d 1) (max Q.d 1)))))
    have hlp : (P.run x).length ≤ (P.c + 1) * (x.length + 1) ^ D :=
      Nat.le_trans (P.run_length_le x)
        (Nat.mul_le_mul_left (P.c + 1) (pow_le_pow_right_one hN
          (Nat.le_max_left (max P.d 1) (max Q.d 1))))
    have hlq : (Q.run x).length ≤ (Q.c + 1) * (x.length + 1) ^ D :=
      Nat.le_trans (Q.run_length_le x)
        (Nat.mul_le_mul_left (Q.c + 1) (pow_le_pow_right_one hN
          (Nat.le_max_right (max P.d 1) (max Q.d 1))))
    have h1 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D _ hN
    simp only [WordProg.steps, PolyWordProg.run] at hlp hlq ⊢
    have hmul : (3 * P.c + 2 * Q.c + 6) * (x.length + 1) ^ D =
        P.c * (x.length + 1) ^ D + Q.c * (x.length + 1) ^ D +
        2 * ((P.c + 1) * (x.length + 1) ^ D) + (Q.c + 1) * (x.length + 1) ^ D +
        3 * (x.length + 1) ^ D := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc]
      omega
    change _ ≤ (3 * P.c + 2 * Q.c + 6) * (x.length + 1) ^ D
    omega

/-- First projection `fstWord (P x)`. -/
def PolyWordProg.fstW (P : PolyWordProg) : PolyWordProg where
  prog := .fstW P.prog
  c := 2 * P.c + 2
  d := max P.d 1
  steps_le := fun x => by
    have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hp := Nat.le_trans (P.steps_le x)
      (Nat.mul_le_mul_left P.c (pow_le_pow_right_one hN (Nat.le_max_left P.d 1)))
    have hlp := P.run_length_le x
    have h1 : 1 ≤ (x.length + 1) ^ max P.d 1 := Nat.one_le_pow _ _ hN
    simp only [WordProg.steps, PolyWordProg.run] at hlp ⊢
    have hmul : (2 * P.c + 2) * (x.length + 1) ^ max P.d 1 =
        P.c * (x.length + 1) ^ max P.d 1 + (P.c + 1) * (x.length + 1) ^ max P.d 1 +
        (x.length + 1) ^ max P.d 1 := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    omega

/-- Second projection `sndWord (P x)`. -/
def PolyWordProg.sndW (P : PolyWordProg) : PolyWordProg where
  prog := .sndW P.prog
  c := (PolyWordProg.fstW P).c
  d := (PolyWordProg.fstW P).d
  steps_le := fun x => (PolyWordProg.fstW P).steps_le x

/-- Drops `|(U x)|` bits from `W x`. -/
def PolyWordProg.dropLen (U W : PolyWordProg) : PolyWordProg where
  prog := .dropLen U.prog W.prog
  c := (PolyWordProg.eqWord U W).c
  d := (PolyWordProg.eqWord U W).d
  steps_le := fun x => (PolyWordProg.eqWord U W).steps_le x

/-- Extracts the `|(U x)|`-th item of the right-nested list `W x`. -/
def PolyWordProg.nthItem (U W : PolyWordProg) : PolyWordProg where
  prog := .nthItem U.prog W.prog
  c := (PolyWordProg.eqWord U W).c
  d := (PolyWordProg.eqWord U W).d
  steps_le := fun x => (PolyWordProg.eqWord U W).steps_le x

/-- Emits a unary word of length `|(P x)| * |(Q x)|`. -/
def PolyWordProg.mulLen (P Q : PolyWordProg) : PolyWordProg where
  prog := .mulLen P.prog Q.prog
  c := 2 * P.c + 2 * Q.c + (P.c + 1) * (Q.c + 1) + 3
  d := max P.d 1 + max Q.d 1
  steps_le := fun x => by
    have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    let D := max P.d 1 + max Q.d 1
    have hp : P.prog.steps x ≤ P.c * (x.length + 1) ^ D :=
      Nat.le_trans (P.steps_le x)
        (Nat.mul_le_mul_left P.c (pow_le_pow_right_one hN
          (Nat.le_trans (Nat.le_max_left P.d 1) (Nat.le_add_right (max P.d 1) (max Q.d 1)))))
    have hq : Q.prog.steps x ≤ Q.c * (x.length + 1) ^ D :=
      Nat.le_trans (Q.steps_le x)
        (Nat.mul_le_mul_left Q.c (pow_le_pow_right_one hN
          (Nat.le_trans (Nat.le_max_left Q.d 1) (Nat.le_add_left (max Q.d 1) (max P.d 1)))))
    have hlp0 := P.run_length_le x
    have hlq0 := Q.run_length_le x
    have hlp : (P.run x).length ≤ (P.c + 1) * (x.length + 1) ^ D :=
      Nat.le_trans hlp0
        (Nat.mul_le_mul_left (P.c + 1) (pow_le_pow_right_one hN
          (Nat.le_add_right (max P.d 1) (max Q.d 1))))
    have hlq : (Q.run x).length ≤ (Q.c + 1) * (x.length + 1) ^ D :=
      Nat.le_trans hlq0
        (Nat.mul_le_mul_left (Q.c + 1) (pow_le_pow_right_one hN
          (Nat.le_add_left (max Q.d 1) (max P.d 1))))
    have hprod : (P.run x).length * (Q.run x).length ≤
        ((P.c + 1) * (Q.c + 1)) * (x.length + 1) ^ D := by
      calc
        (P.run x).length * (Q.run x).length
            ≤ ((P.c + 1) * (x.length + 1) ^ max P.d 1) *
              ((Q.c + 1) * (x.length + 1) ^ max Q.d 1) := Nat.mul_le_mul hlp0 hlq0
        _ = ((P.c + 1) * (Q.c + 1)) * (x.length + 1) ^ D := poly_mul_eq ..
    have h1 : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow D _ hN
    simp only [WordProg.steps, PolyWordProg.run] at hlp hlq hprod ⊢
    have hmul : (2 * P.c + 2 * Q.c + (P.c + 1) * (Q.c + 1) + 3) * (x.length + 1) ^ D =
        P.c * (x.length + 1) ^ D + Q.c * (x.length + 1) ^ D +
        ((P.c + 1) * (Q.c + 1)) * (x.length + 1) ^ D +
        (P.c + 1) * (x.length + 1) ^ D + (Q.c + 1) * (x.length + 1) ^ D +
        (x.length + 1) ^ D := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    change _ ≤ (2 * P.c + 2 * Q.c + (P.c + 1) * (Q.c + 1) + 3) * (x.length + 1) ^ D
    omega

/-- Unary power-padding `PolyWordProg` emitting a word of exact length `(x.length + 1) ^ d`. -/
def PolyWordProg.powPad : Nat → PolyWordProg
  | 0 => PolyWordProg.const [false]
  | d + 1 => PolyWordProg.mulLen (PolyWordProg.powPad d) (PolyWordProg.consBit false PolyWordProg.id)

/-- Exact length of `PolyWordProg.powPad d`. -/
@[simp] theorem PolyWordProg.powPad_length (d : Nat) (x : Word) :
    ((PolyWordProg.powPad d).run x).length = (x.length + 1) ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [PolyWordProg.powPad, PolyWordProg.mulLen, PolyWordProg.consBit,
        PolyWordProg.id, PolyWordProg.run, WordProg.eval, List.length_replicate,
        List.length_cons, Nat.pow_succ] at ih ⊢
      rw [ih]

/-- Unary polynomial-padding `PolyWordProg` emitting a word of exact length `c * (x.length + 1)^d`. -/
def PolyWordProg.polyPad (c d : Nat) : PolyWordProg :=
  PolyWordProg.mulLen (PolyWordProg.const (List.replicate c false)) (PolyWordProg.powPad d)

/-- Exact length of `PolyWordProg.polyPad c d`. -/
@[simp] theorem PolyWordProg.polyPad_length (c d : Nat) (x : Word) :
    ((PolyWordProg.polyPad c d).run x).length = c * (x.length + 1) ^ d := by
  simp only [PolyWordProg.polyPad, PolyWordProg.mulLen, PolyWordProg.const,
    PolyWordProg.run, WordProg.eval, List.length_replicate]
  exact congrArg (c * ·) (PolyWordProg.powPad_length d x)

/-- Simplification rules for `PolyWordProg.run`. -/
@[simp] theorem PolyWordProg.run_id (x : Word) : PolyWordProg.id.run x = x := rfl

/-- Constant evaluation rule for `PolyWordProg.const`. -/
@[simp] theorem PolyWordProg.run_const (w x : Word) : (PolyWordProg.const w).run x = w := rfl

/-- Composition evaluation rule for `PolyWordProg.comp`. -/
@[simp] theorem PolyWordProg.run_comp (P Q : PolyWordProg) (x : Word) :
    (P.comp Q).run x = P.run (Q.run x) := rfl

/-- Cons-bit evaluation rule for `PolyWordProg.consBit`. -/
@[simp] theorem PolyWordProg.run_consBit (b : Bool) (P : PolyWordProg) (x : Word) :
    (P.consBit b).run x = b :: P.run x := rfl

/-- Non-empty test evaluation rule for `PolyWordProg.isNonEmpty`. -/
@[simp] theorem PolyWordProg.run_isNonEmpty (P : PolyWordProg) (x : Word) :
    P.isNonEmpty.run x = boolToWord (!(P.run x).isEmpty) := rfl

/-- Head-bit evaluation rule for `PolyWordProg.headBit`. -/
@[simp] theorem PolyWordProg.run_headBit (P : PolyWordProg) (x : Word) :
    P.headBit.run x = boolToWord (wordToBool (P.run x)) := rfl

/-- Tail-word evaluation rule for `PolyWordProg.tailWord`. -/
@[simp] theorem PolyWordProg.run_tailWord (P : PolyWordProg) (x : Word) :
    P.tailWord.run x = (P.run x).tail := rfl

/-- Negation evaluation rule for `PolyWordProg.notBit`. -/
@[simp] theorem PolyWordProg.run_notBit (P : PolyWordProg) (x : Word) :
    P.notBit.run x = boolToWord (!wordToBool (P.run x)) := rfl

/-- Conjunction evaluation rule for `PolyWordProg.andBit`. -/
@[simp] theorem PolyWordProg.run_andBit (P Q : PolyWordProg) (x : Word) :
    (P.andBit Q).run x = boolToWord (wordToBool (P.run x) && wordToBool (Q.run x)) := rfl

/-- Disjunction evaluation rule for `PolyWordProg.orBit`. -/
@[simp] theorem PolyWordProg.run_orBit (P Q : PolyWordProg) (x : Word) :
    (P.orBit Q).run x = boolToWord (wordToBool (P.run x) || wordToBool (Q.run x)) := rfl

/-- Word equality evaluation rule for `PolyWordProg.eqWord`. -/
@[simp] theorem PolyWordProg.run_eqWord (P Q : PolyWordProg) (x : Word) :
    (P.eqWord Q).run x = boolToWord (decide (P.run x = Q.run x)) := rfl

/-- Length comparison evaluation rule for `PolyWordProg.leLen`. -/
@[simp] theorem PolyWordProg.run_leLen (P Q : PolyWordProg) (x : Word) :
    (P.leLen Q).run x = boolToWord (decide ((P.run x).length ≤ (Q.run x).length)) := rfl

/-- Same-length evaluation rule for `PolyWordProg.sameLen`. -/
@[simp] theorem PolyWordProg.run_sameLen (P Q : PolyWordProg) (x : Word) :
    (P.sameLen Q).run x = boolToWord (decide ((P.run x).length = (Q.run x).length)) := rfl

/-- Conditional evaluation rule for `PolyWordProg.iteBit`. -/
@[simp] theorem PolyWordProg.run_iteBit (C T E : PolyWordProg) (x : Word) :
    (PolyWordProg.iteBit C T E).run x = if wordToBool (C.run x) then T.run x else E.run x := rfl

/-- Pairing evaluation rule for `PolyWordProg.pairW`. -/
@[simp] theorem PolyWordProg.run_pairW (P Q : PolyWordProg) (x : Word) :
    (P.pairW Q).run x = pairWord (P.run x) (Q.run x) := rfl

/-- First-projection evaluation rule for `PolyWordProg.fstW`. -/
@[simp] theorem PolyWordProg.run_fstW (P : PolyWordProg) (x : Word) :
    P.fstW.run x = fstWord (P.run x) := rfl

/-- Second-projection evaluation rule for `PolyWordProg.sndW`. -/
@[simp] theorem PolyWordProg.run_sndW (P : PolyWordProg) (x : Word) :
    P.sndW.run x = sndWord (P.run x) := rfl

/-- Drop-length evaluation rule for `PolyWordProg.dropLen`. -/
@[simp] theorem PolyWordProg.run_dropLen (U W : PolyWordProg) (x : Word) :
    (U.dropLen W).run x = (W.run x).drop (U.run x).length := rfl

/-- Indexed-list evaluation rule for `PolyWordProg.nthItem`. -/
@[simp] theorem PolyWordProg.run_nthItem (U W : PolyWordProg) (x : Word) :
    (U.nthItem W).run x = nthItemAux (U.run x).length (W.run x) := rfl

/-- Right-nested triple `PolyWordProg` combinator. -/
def PolyWordProg.pair3W (A B C : PolyWordProg) : PolyWordProg :=
  A.pairW (B.pairW C)

/-- Evaluation rule for `PolyWordProg.pair3W`. -/
@[simp] theorem PolyWordProg.run_pair3W (A B C : PolyWordProg) (x : Word) :
    (PolyWordProg.pair3W A B C).run x = pair3 (A.run x) (B.run x) (C.run x) := rfl

/-! ## Section 3: Concrete Complexity Classes `InP`, `InNP`, `InCoNP`, `InSigmaP`, `InPiP`, `InPH` -/

/-- Deterministic polynomial-time languages decided by a clocked `PolyWordProg`. -/
def InP (L : Word → Bool) : Prop :=
  ∃ P : PolyWordProg, ∀ x : Word, wordToBool (P.run x) = L x

/-- Polynomial-time many-one reducibility `L₁ ≤_m^p L₂` witnessed by a `PolyWordProg`. -/
def PolyReduces (L₁ L₂ : Word → Bool) : Prop :=
  ∃ f : PolyWordProg, ∀ x : Word, L₁ x = L₂ (f.run x)

/-- Extensional congruence for `InP`. -/
theorem inP_of_eq {L₁ L₂ : Word → Bool} (h : InP L₁) (heq : ∀ x, L₁ x = L₂ x) : InP L₂ := by
  rcases h with ⟨P, hP⟩
  exact ⟨P, fun x => (hP x).trans (heq x)⟩

/-- Constant Boolean languages lie in `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b) :=
  ⟨PolyWordProg.const (boolToWord b), fun _ => rfl⟩

/-- `InP` is closed under complement. -/
theorem inP_not {L : Word → Bool} (h : InP L) : InP (fun x => !L x) := by
  rcases h with ⟨P, hP⟩
  exact ⟨P.notBit, fun x => by simp [hP x]⟩

/-- `InP` is closed under conjunction. -/
theorem inP_and {L₁ L₂ : Word → Bool} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨P₁, hP₁⟩
  rcases h₂ with ⟨P₂, hP₂⟩
  exact ⟨P₁.andBit P₂, fun x => by simp [hP₁ x, hP₂ x]⟩

/-- `InP` is closed under disjunction. -/
theorem inP_or {L₁ L₂ : Word → Bool} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x || L₂ x) := by
  rcases h₁ with ⟨P₁, hP₁⟩
  rcases h₂ with ⟨P₂, hP₂⟩
  exact ⟨P₁.orBit P₂, fun x => by simp [hP₁ x, hP₂ x]⟩

/-- `InP` is closed under polynomial-time many-one reductions. -/
theorem inP_of_polyReduces {L₁ L₂ : Word → Bool} (h₂ : InP L₂) (hred : PolyReduces L₁ L₂) :
    InP L₁ := by
  rcases h₂ with ⟨P, hP⟩
  rcases hred with ⟨f, hf⟩
  exact ⟨P.comp f, fun x => by simp [hP (f.run x), hf x]⟩

/-- Word equality between two `PolyWordProg` outputs is in `InP`. -/
theorem inP_eqWord (P Q : PolyWordProg) : InP (fun x => decide (P.run x = Q.run x)) :=
  ⟨P.eqWord Q, fun _ => rfl⟩

/-- Length comparison between two `PolyWordProg` outputs is in `InP`. -/
theorem inP_leLen (P Q : PolyWordProg) :
    InP (fun x => decide ((P.run x).length ≤ (Q.run x).length)) :=
  ⟨P.leLen Q, fun _ => rfl⟩

/-- Exact length equality between two `PolyWordProg` outputs is in `InP`. -/
theorem inP_sameLen (P Q : PolyWordProg) :
    InP (fun x => decide ((P.run x).length = (Q.run x).length)) :=
  ⟨P.sameLen Q, fun _ => rfl⟩

/-- The `k`-th existential level `Σ_k^P` of the Polynomial Hierarchy over `PolyWordProg`. -/
def InSigmaP : Nat → (Word → Bool) → Prop
  | 0, L => InP L
  | k + 1, L =>
      ∃ (V : Word → Bool) (c d : Nat),
        InSigmaP k (fun z => !V z) ∧
        ∀ x : Word, L x = true ↔
          ∃ w : Word, w.length ≤ c * (x.length + 1) ^ d ∧ V (pairWord x w) = true

/-- The `k`-th universal level `Π_k^P` of the Polynomial Hierarchy defined by complement duality. -/
def InPiP (k : Nat) (L : Word → Bool) : Prop :=
  InSigmaP k (fun x => !L x)

/-- Concrete `NP := Σ_1^P`. -/
abbrev InNP (L : Word → Bool) : Prop := InSigmaP 1 L

/-- Concrete `co-NP := Π_1^P`. -/
abbrev InCoNP (L : Word → Bool) : Prop := InPiP 1 L

/-- The Polynomial Hierarchy `PH = ⋃_k Σ_k^P`. -/
def InPH (L : Word → Bool) : Prop :=
  ∃ k : Nat, InSigmaP k L

/-- Extensional congruence for `InSigmaP k`. -/
theorem inSigmaP_of_eq {k : Nat} {L₁ L₂ : Word → Bool}
    (h : InSigmaP k L₁) (heq : ∀ x, L₁ x = L₂ x) : InSigmaP k L₂ := by
  have hfun : L₁ = L₂ := funext heq
  rwa [← hfun]

/-- Extensional congruence for `InPiP k`. -/
theorem inPiP_of_eq {k : Nat} {L₁ L₂ : Word → Bool}
    (h : InPiP k L₁) (heq : ∀ x, L₁ x = L₂ x) : InPiP k L₂ :=
  inSigmaP_of_eq h (fun x => by rw [heq x])

/-- Complement duality `Σ_k^P(¬L) ↔ Π_k^P(L)`. -/
theorem inSigmaP_compl_iff (k : Nat) (L : Word → Bool) :
    InSigmaP k (fun x => !L x) ↔ InPiP k L :=
  Iff.rfl

/-- Complement duality `Π_k^P(¬L) ↔ Σ_k^P(L)`. -/
theorem inPiP_compl_iff (k : Nat) (L : Word → Bool) :
    InPiP k (fun x => !L x) ↔ InSigmaP k L := by
  unfold InPiP
  have h : (fun x => !!L x) = L := funext fun x => Bool.not_not (L x)
  rw [h]

/-- Level 0 satisfies `Π_0^P = P`. -/
theorem inPiP_zero_iff_inP (L : Word → Bool) : InPiP 0 L ↔ InP L := by
  constructor
  · intro h; exact inP_of_eq (inP_not h) (fun x => Bool.not_not (L x))
  · intro h; exact inP_not h

/-- Universal quantifier characterization of `InPiP (k + 1)`. -/
theorem inPiP_succ_iff (k : Nat) (L : Word → Bool) :
    InPiP (k + 1) L ↔
      ∃ (V : Word → Bool) (c d : Nat),
        InSigmaP k V ∧
        ∀ x : Word, L x = true ↔
          ∀ w : Word, w.length ≤ c * (x.length + 1) ^ d → V (pairWord x w) = true := by
  rw [InPiP, InSigmaP]
  constructor
  · rintro ⟨V, c, d, hV, hspec⟩
    refine ⟨fun z => !V z, c, d, hV, fun x => ?_⟩
    have hs := hspec x
    constructor
    · intro hLx w hw
      exact Classical.byContradiction fun hVw => by
        have hVtrue : V (pairWord x w) = true := by
          cases h : V (pairWord x w) <;> simp_all
        have hnot : (!L x) = true := hs.mpr ⟨w, hw, hVtrue⟩
        simp [hLx] at hnot
    · intro hall
      exact Classical.byContradiction fun hLx => by
        have hnot : (!L x) = true := by cases h : L x <;> simp_all
        obtain ⟨w, hw, hVw⟩ := hs.mp hnot
        have := hall w hw
        simp [hVw] at this
  · rintro ⟨V, c, d, hV, hspec⟩
    refine ⟨fun z => !V z, c, d,
      inSigmaP_of_eq hV (fun z => (Bool.not_not (V z)).symm), fun x => ?_⟩
    have hs := hspec x
    constructor
    · intro hnot
      have hLx : L x ≠ true := by cases h : L x <;> simp_all
      have hnotall : ¬∀ w : Word, w.length ≤ c * (x.length + 1) ^ d → V (pairWord x w) = true :=
        fun hall => hLx (hs.mpr hall)
      exact Classical.byContradiction fun hno =>
        hnotall fun w hw => Classical.byContradiction fun hVw =>
          hno ⟨w, hw, by cases h : V (pairWord x w) <;> simp_all⟩
    · rintro ⟨w, hw, hVw⟩
      exact Classical.byContradiction fun hnot => by
        have hLx : L x = true := by cases h : L x <;> simp_all
        have := hs.mp hLx w hw
        simp [this] at hVw

/-- Simultaneous induction proving closure of `InSigmaP k` under `PolyReduces`, `&&`, and `||`,
together with `InP ⊆ InSigmaP k` and `InPiP k ⊆ InSigmaP (k + 1)`. -/
private theorem inSigmaP_closures_aux (k : Nat) :
    (∀ {L : Word → Bool}, InP L → InSigmaP k L) ∧
    (∀ {L₁ L₂ : Word → Bool}, InSigmaP k L₂ → PolyReduces L₁ L₂ → InSigmaP k L₁) ∧
    (∀ {L₁ L₂ : Word → Bool}, InSigmaP k L₁ → InSigmaP k L₂ → InSigmaP k (fun x => L₁ x && L₂ x)) ∧
    (∀ {L₁ L₂ : Word → Bool}, InSigmaP k L₁ → InSigmaP k L₂ → InSigmaP k (fun x => L₁ x || L₂ x)) := by
  induction k with
  | zero =>
      exact ⟨fun h => h, fun h₂ hr => inP_of_polyReduces h₂ hr,
        fun h₁ h₂ => inP_and h₁ h₂, fun h₁ h₂ => inP_or h₁ h₂⟩
  | succ k ih =>
      obtain ⟨ihP, ihRed, ihAnd, ihOr⟩ := ih
      -- Derive the dual closures for `InPiP k` immediately by De Morgan.
      have ihPiP : ∀ {L : Word → Bool}, InP L → InPiP k L := fun h => ihP (inP_not h)
      have ihPiRed : ∀ {L₁ L₂ : Word → Bool}, InPiP k L₂ → PolyReduces L₁ L₂ → InPiP k L₁ := by
        intro L₁ L₂ h₂ ⟨f, hf⟩
        exact ihRed h₂ ⟨f, fun x => congrArg (!·) (hf x)⟩
      have ihPiAnd : ∀ {L₁ L₂ : Word → Bool}, InPiP k L₁ → InPiP k L₂ →
          InPiP k (fun x => L₁ x && L₂ x) := by
        intro L₁ L₂ h₁ h₂
        exact inSigmaP_of_eq (ihOr h₁ h₂) (fun x => by dsimp only; cases L₁ x <;> cases L₂ x <;> rfl)
      have ihPiOr : ∀ {L₁ L₂ : Word → Bool}, InPiP k L₁ → InPiP k L₂ →
          InPiP k (fun x => L₁ x || L₂ x) := by
        intro L₁ L₂ h₁ h₂
        exact inSigmaP_of_eq (ihAnd h₁ h₂) (fun x => by dsimp only; cases L₁ x <;> cases L₂ x <;> rfl)
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- `InP ⊆ InSigmaP (k + 1)`
        intro L hL
        refine ⟨fun z => L (fstWord z), 0, 0,
          ihPiRed (ihPiP hL) ⟨PolyWordProg.id.fstW, fun _ => rfl⟩, fun x => ?_⟩
        constructor
        · intro hx; exact ⟨[], by simp, by simpa⟩
        · rintro ⟨w, _, hw⟩; simpa using hw
      · -- `PolyReduces` closure for `InSigmaP (k + 1)`
        intro L₁ L₂ ⟨V, c, d, hV, hspec⟩ ⟨f, hf⟩
        have hlen_f : ∀ x : Word, (f.run x).length ≤ (f.c + 1) * (x.length + 1) ^ max f.d 1 :=
          f.run_length_le
        let c' := c * (f.c + 2) ^ d
        let d' := max f.d 1 * d
        have hbound : ∀ x : Word, c * ((f.run x).length + 1) ^ d ≤ c' * (x.length + 1) ^ d' := by
          intro x
          have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
          calc
            c * ((f.run x).length + 1) ^ d
                ≤ c * ((f.c + 1) * (x.length + 1) ^ max f.d 1 + 1) ^ d :=
                Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ (hlen_f x)) d)
            _ ≤ c * ((f.c + 2) ^ d * (x.length + 1) ^ d') :=
                Nat.mul_le_mul_left c (poly_comp_pow_le hN)
            _ = c' * (x.length + 1) ^ d' := by rw [Nat.mul_assoc]
        let lenCheck : Word → Bool := fun z =>
          decide ((sndWord z).length ≤ c * ((f.run (fstWord z)).length + 1) ^ d)
        have hlenCheck : InP lenCheck := by
          refine inP_of_eq (inP_leLen PolyWordProg.id.sndW
            ((PolyWordProg.polyPad c d).comp (f.comp PolyWordProg.id.fstW))) fun z => ?_
          simp [lenCheck]
        let V' : Word → Bool := fun z => lenCheck z && V (pairWord (f.run (fstWord z)) (sndWord z))
        have hV' : InPiP k V' :=
          ihPiAnd (ihPiP hlenCheck)
            (ihPiRed hV ⟨(f.comp PolyWordProg.id.fstW).pairW PolyWordProg.id.sndW, fun _ => rfl⟩)
        refine ⟨V', c', d', hV', fun x => ?_⟩
        rw [hf x, hspec (f.run x)]
        constructor
        · rintro ⟨w, hw, hVw⟩
          refine ⟨w, Nat.le_trans hw (hbound x), ?_⟩
          simp [V', lenCheck, hw, hVw]
        · rintro ⟨w, _, hVw⟩
          simp only [V', lenCheck, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
            decide_eq_true_eq] at hVw
          exact ⟨w, hVw.1, hVw.2⟩
      · -- `&&` closure for `InSigmaP (k + 1)`
        intro L₁ L₂ ⟨V₁, c₁, d₁, hV₁, hs₁⟩ ⟨V₂, c₂, d₂, hV₂, hs₂⟩
        let c' := 2 * c₁ + c₂ + 2
        let d' := max d₁ d₂
        let check1 : Word → Bool := fun z =>
          decide ((fstWord (sndWord z)).length ≤ c₁ * ((fstWord z).length + 1) ^ d₁)
        let check2 : Word → Bool := fun z =>
          decide ((sndWord (sndWord z)).length ≤ c₂ * ((fstWord z).length + 1) ^ d₂)
        have hc1 : InP check1 := by
          refine inP_of_eq (inP_leLen PolyWordProg.id.sndW.fstW
            ((PolyWordProg.polyPad c₁ d₁).comp PolyWordProg.id.fstW)) fun z => ?_
          simp [check1]
        have hc2 : InP check2 := by
          refine inP_of_eq (inP_leLen PolyWordProg.id.sndW.sndW
            ((PolyWordProg.polyPad c₂ d₂).comp PolyWordProg.id.fstW)) fun z => ?_
          simp [check2]
        let V : Word → Bool := fun z =>
          (check1 z && check2 z) &&
            (V₁ (pairWord (fstWord z) (fstWord (sndWord z))) &&
             V₂ (pairWord (fstWord z) (sndWord (sndWord z))))
        have hV : InPiP k V :=
          ihPiAnd (ihPiP (inP_and hc1 hc2))
            (ihPiAnd
              (ihPiRed hV₁ ⟨PolyWordProg.id.fstW.pairW PolyWordProg.id.sndW.fstW, fun _ => rfl⟩)
              (ihPiRed hV₂ ⟨PolyWordProg.id.fstW.pairW PolyWordProg.id.sndW.sndW, fun _ => rfl⟩))
        refine ⟨V, c', d', hV, fun x => ?_⟩
        rw [Bool.and_eq_true, hs₁ x, hs₂ x]
        constructor
        · rintro ⟨⟨w₁, hw₁, h1⟩, ⟨w₂, hw₂, h2⟩⟩
          refine ⟨pairWord w₁ w₂, ?_, ?_⟩
          · have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
            have hp1 : (x.length + 1) ^ d₁ ≤ (x.length + 1) ^ d' :=
              pow_le_pow_right_one hN (Nat.le_max_left ..)
            have hp2 : (x.length + 1) ^ d₂ ≤ (x.length + 1) ^ d' :=
              pow_le_pow_right_one hN (Nat.le_max_right ..)
            have h1p : 1 ≤ (x.length + 1) ^ d' := Nat.one_le_pow d' _ hN
            have hw1' : w₁.length ≤ c₁ * (x.length + 1) ^ d' :=
              Nat.le_trans hw₁ (Nat.mul_le_mul_left c₁ hp1)
            have hw2' : w₂.length ≤ c₂ * (x.length + 1) ^ d' :=
              Nat.le_trans hw₂ (Nat.mul_le_mul_left c₂ hp2)
            simp only [pairWord_length, c', Nat.add_mul, Nat.mul_assoc]
            omega
          · simp [V, check1, check2, hw₁, hw₂, h1, h2]
        · rintro ⟨w, _, hVw⟩
          simp only [V, check1, check2, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
            decide_eq_true_eq] at hVw
          exact ⟨⟨fstWord w, hVw.1.1, hVw.2.1⟩, ⟨sndWord w, hVw.1.2, hVw.2.2⟩⟩
      · -- `||` closure for `InSigmaP (k + 1)`
        intro L₁ L₂ ⟨V₁, c₁, d₁, hV₁, hs₁⟩ ⟨V₂, c₂, d₂, hV₂, hs₂⟩
        let c' := c₁ + c₂ + 1
        let d' := max d₁ d₂
        let check1 : Word → Bool := fun z =>
          !wordToBool (sndWord z) &&
            decide ((sndWord z).tail.length ≤ c₁ * ((fstWord z).length + 1) ^ d₁)
        let check2 : Word → Bool := fun z =>
          wordToBool (sndWord z) &&
            decide ((sndWord z).tail.length ≤ c₂ * ((fstWord z).length + 1) ^ d₂)
        have hc1 : InP check1 := by
          refine inP_and (inP_not ⟨PolyWordProg.id.sndW.headBit, fun _ => rfl⟩) ?_
          refine inP_of_eq (inP_leLen PolyWordProg.id.sndW.tailWord
            ((PolyWordProg.polyPad c₁ d₁).comp PolyWordProg.id.fstW)) fun z => ?_
          simp
        have hc2 : InP check2 := by
          refine inP_and ⟨PolyWordProg.id.sndW.headBit, fun _ => rfl⟩ ?_
          refine inP_of_eq (inP_leLen PolyWordProg.id.sndW.tailWord
            ((PolyWordProg.polyPad c₂ d₂).comp PolyWordProg.id.fstW)) fun z => ?_
          simp
        let V : Word → Bool := fun z =>
          (check1 z && V₁ (pairWord (fstWord z) (sndWord z).tail)) ||
          (check2 z && V₂ (pairWord (fstWord z) (sndWord z).tail))
        have hV : InPiP k V :=
          ihPiOr
            (ihPiAnd (ihPiP hc1)
              (ihPiRed hV₁ ⟨PolyWordProg.id.fstW.pairW PolyWordProg.id.sndW.tailWord, fun _ => rfl⟩))
            (ihPiAnd (ihPiP hc2)
              (ihPiRed hV₂ ⟨PolyWordProg.id.fstW.pairW PolyWordProg.id.sndW.tailWord, fun _ => rfl⟩))
        refine ⟨V, c', d', hV, fun x => ?_⟩
        rw [Bool.or_eq_true, hs₁ x, hs₂ x]
        constructor
        · rintro (⟨w₁, hw₁, h1⟩ | ⟨w₂, hw₂, h2⟩)
          · refine ⟨false :: w₁, ?_, ?_⟩
            · have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
              have hp1 : c₁ * (x.length + 1) ^ d₁ ≤ c₁ * (x.length + 1) ^ d' :=
                Nat.mul_le_mul_left c₁ (pow_le_pow_right_one hN (Nat.le_max_left d₁ d₂))
              have h1p : 1 ≤ (x.length + 1) ^ d' := Nat.one_le_pow d' _ hN
              simp only [List.length_cons, c', Nat.add_mul, Nat.one_mul]
              omega
            · simp [V, check1, wordToBool, hw₁, h1]
          · refine ⟨true :: w₂, ?_, ?_⟩
            · have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
              have hp2 : c₂ * (x.length + 1) ^ d₂ ≤ c₂ * (x.length + 1) ^ d' :=
                Nat.mul_le_mul_left c₂ (pow_le_pow_right_one hN (Nat.le_max_right d₁ d₂))
              have h1p : 1 ≤ (x.length + 1) ^ d' := Nat.one_le_pow d' _ hN
              simp only [List.length_cons, c', Nat.add_mul, Nat.one_mul]
              omega
            · simp [V, check2, wordToBool, hw₂, h2]
        · rintro ⟨w, _, hVw⟩
          simp only [V, check1, check2, fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true,
            Bool.and_eq_true, decide_eq_true_eq] at hVw
          rcases hVw with ⟨⟨_, hw1⟩, h1⟩ | ⟨⟨_, hw2⟩, h2⟩
          · exact Or.inl ⟨w.tail, hw1, h1⟩
          · exact Or.inr ⟨w.tail, hw2, h2⟩

/-- Every `InP` language lies in `InSigmaP k` for every `k`. -/
theorem inP_subset_inSigmaP {k : Nat} {L : Word → Bool} (h : InP L) : InSigmaP k L :=
  (inSigmaP_closures_aux k).1 h

/-- Every `InP` language lies in `InPiP k` for every `k`. -/
theorem inP_subset_inPiP {k : Nat} {L : Word → Bool} (h : InP L) : InPiP k L :=
  inP_subset_inSigmaP (inP_not h)

/-- Constant Boolean languages lie in `InSigmaP k`. -/
theorem inSigmaP_const (k : Nat) (b : Bool) : InSigmaP k (fun _ => b) :=
  inP_subset_inSigmaP (inP_const b)

/-- Constant Boolean languages lie in `InPiP k`. -/
theorem inPiP_const (k : Nat) (b : Bool) : InPiP k (fun _ => b) :=
  inP_subset_inPiP (inP_const b)

/-- `InSigmaP k` is closed under polynomial-time many-one reductions (`≤_m^p`). -/
theorem inSigmaP_of_polyReduces {k : Nat} {L₁ L₂ : Word → Bool}
    (h₂ : InSigmaP k L₂) (hred : PolyReduces L₁ L₂) : InSigmaP k L₁ :=
  (inSigmaP_closures_aux k).2.1 h₂ hred

/-- `InPiP k` is closed under polynomial-time many-one reductions (`≤_m^p`). -/
theorem inPiP_of_polyReduces {k : Nat} {L₁ L₂ : Word → Bool}
    (h₂ : InPiP k L₂) (hred : PolyReduces L₁ L₂) : InPiP k L₁ := by
  rcases hred with ⟨f, hf⟩
  exact inSigmaP_of_polyReduces h₂ ⟨f, fun x => congrArg (!·) (hf x)⟩

/-- `InSigmaP k` is closed under polynomial-time intersection (`&&`). -/
theorem inSigmaP_and {k : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InSigmaP k L₁) (h₂ : InSigmaP k L₂) : InSigmaP k (fun x => L₁ x && L₂ x) :=
  (inSigmaP_closures_aux k).2.2.1 h₁ h₂

/-- `InSigmaP k` is closed under polynomial-time union (`||`). -/
theorem inSigmaP_or {k : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InSigmaP k L₁) (h₂ : InSigmaP k L₂) : InSigmaP k (fun x => L₁ x || L₂ x) :=
  (inSigmaP_closures_aux k).2.2.2 h₁ h₂

/-- `InPiP k` is closed under polynomial-time intersection (`&&`). -/
theorem inPiP_and {k : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InPiP k L₁) (h₂ : InPiP k L₂) : InPiP k (fun x => L₁ x && L₂ x) :=
  inSigmaP_of_eq (inSigmaP_or h₁ h₂) (fun x => by dsimp only; cases L₁ x <;> cases L₂ x <;> rfl)

/-- `InPiP k` is closed under polynomial-time union (`||`). -/
theorem inPiP_or {k : Nat} {L₁ L₂ : Word → Bool}
    (h₁ : InPiP k L₁) (h₂ : InPiP k L₂) : InPiP k (fun x => L₁ x || L₂ x) :=
  inSigmaP_of_eq (inSigmaP_and h₁ h₂) (fun x => by dsimp only; cases L₁ x <;> cases L₂ x <;> rfl)

/-- Every `Π_k^P` language lies in `Σ_{k+1}^P`. -/
theorem inPiP_subset_inSigmaP_succ_of {k : Nat} {L : Word → Bool} (h : InPiP k L) :
    InSigmaP (k + 1) L := by
  refine ⟨fun z => L (fstWord z), 0, 0,
    inPiP_of_polyReduces h ⟨PolyWordProg.id.fstW, fun _ => rfl⟩, fun x => ?_⟩
  constructor
  · intro hx; exact ⟨[], by simp, by simpa⟩
  · rintro ⟨_, _, hw⟩; simpa using hw

/-- Every `Σ_k^P` language lies in `Π_{k+1}^P`. -/
theorem inSigmaP_subset_inPiP_succ {k : Nat} {L : Word → Bool} (h : InSigmaP k L) :
    InPiP (k + 1) L :=
  inPiP_subset_inSigmaP_succ_of ((inPiP_compl_iff k L).mpr h)

/-- Every `Σ_k^P` language lies in `Σ_{k+1}^P`. -/
theorem inSigmaP_subset_inSigmaP_succ {k : Nat} {L : Word → Bool} (h : InSigmaP k L) :
    InSigmaP (k + 1) L := by
  induction k generalizing L with
  | zero => exact inP_subset_inSigmaP h
  | succ k ih =>
      rcases h with ⟨V, c, d, hV, hspec⟩
      exact ⟨V, c, d, ih hV, hspec⟩

/-- Every `Π_k^P` language lies in `Π_{k+1}^P`. -/
theorem inPiP_subset_inPiP_succ {k : Nat} {L : Word → Bool} (h : InPiP k L) :
    InPiP (k + 1) L :=
  inSigmaP_subset_inSigmaP_succ h

/-- Hierarchy monotonicity for `InSigmaP`: if `j ≤ k`, then `InSigmaP j ⊆ InSigmaP k`. -/
theorem inSigmaP_mono {j k : Nat} (hle : j ≤ k) {L : Word → Bool} (h : InSigmaP j L) :
    InSigmaP k L := by
  induction hle with
  | refl => exact h
  | step _ ih => exact inSigmaP_subset_inSigmaP_succ ih

/-- Hierarchy monotonicity for `InPiP`: if `j ≤ k`, then `InPiP j ⊆ InPiP k`. -/
theorem inPiP_mono {j k : Nat} (hle : j ≤ k) {L : Word → Bool} (h : InPiP j L) :
    InPiP k L :=
  inSigmaP_mono hle h

/-- Strict-level cross-inclusion: if `j < k`, then `InPiP j ⊆ InSigmaP k`. -/
theorem inPiP_subset_inSigmaP_of_lt {j k : Nat} (hlt : j < k) {L : Word → Bool} (h : InPiP j L) :
    InSigmaP k L :=
  inSigmaP_mono hlt (inPiP_subset_inSigmaP_succ_of h)

/-- Strict-level cross-inclusion: if `j < k`, then `InSigmaP j ⊆ InPiP k`. -/
theorem inSigmaP_subset_inPiP_of_lt {j k : Nat} (hlt : j < k) {L : Word → Bool} (h : InSigmaP j L) :
    InPiP k L :=
  inPiP_mono hlt (inSigmaP_subset_inPiP_succ h)

/-- Introducing one bounded existential quantifier over `Π_k^P` produces `Σ_{k+1}^P`. -/
theorem inSigmaP_succ_of_exists_piP {k c d : Nat} {L V : Word → Bool}
    (hV : InPiP k V)
    (hspec : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c * (x.length + 1) ^ d ∧ V (pairWord x w) = true) :
    InSigmaP (k + 1) L :=
  ⟨V, c, d, hV, hspec⟩

/-- Introducing one bounded universal quantifier over `Σ_k^P` produces `Π_{k+1}^P`. -/
theorem inPiP_succ_of_forall_sigmaP {k c d : Nat} {L V : Word → Bool}
    (hV : InSigmaP k V)
    (hspec : ∀ x : Word, L x = true ↔
      ∀ w : Word, w.length ≤ c * (x.length + 1) ^ d → V (pairWord x w) = true) :
    InPiP (k + 1) L :=
  (inPiP_succ_iff k L).mpr ⟨V, c, d, hV, hspec⟩

/-- Existential quantifier contraction: for `k ≥ 1`, adding a polynomial-length `∃` quantifier in
front of a `Σ_k^P` predicate stays in `Σ_k^P`. -/
theorem inSigmaP_exists_poly {k c d : Nat} (hk : 1 ≤ k) {L U : Word → Bool}
    (hU : InSigmaP k U)
    (hspec : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c * (x.length + 1) ^ d ∧ U (pairWord x w) = true) :
    InSigmaP k L := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases hU with ⟨V, cU, dU, hV, hUspec⟩
  let cPair := 2 + c + 2
  let dPair := max d 1
  have hpair_le : ∀ (x w : Word), w.length ≤ c * (x.length + 1) ^ d →
      (pairWord x w).length + 1 ≤ (cPair + 1) * (x.length + 1) ^ dPair := by
    intro x w hw
    have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hx : x.length ≤ 1 * (x.length + 1) ^ dPair := by
      have : (x.length + 1) ^ 1 ≤ (x.length + 1) ^ dPair :=
        pow_le_pow_right_one hN (Nat.le_max_right d 1)
      simp only [Nat.pow_one, Nat.one_mul] at this ⊢; omega
    have hw' : w.length ≤ c * (x.length + 1) ^ dPair :=
      Nat.le_trans hw (Nat.mul_le_mul_left c (pow_le_pow_right_one hN (Nat.le_max_left d 1)))
    have h1 : 1 ≤ (x.length + 1) ^ dPair := Nat.one_le_pow dPair _ hN
    simp only [pairWord_length, cPair, Nat.add_mul, Nat.one_mul]
    omega
  let cV := cU * (cPair + 1) ^ dU
  let dV := dPair * dU
  have hv_le : ∀ (x w : Word), w.length ≤ c * (x.length + 1) ^ d →
      cU * ((pairWord x w).length + 1) ^ dU ≤ cV * (x.length + 1) ^ dV := by
    intro x w hw
    have h1 := Nat.pow_le_pow_left (hpair_le x w hw) dU
    rw [Nat.mul_pow, ← Nat.pow_mul] at h1
    calc
      cU * ((pairWord x w).length + 1) ^ dU
          ≤ cU * ((cPair + 1) ^ dU * (x.length + 1) ^ dV) := Nat.mul_le_mul_left cU h1
      _ = cV * (x.length + 1) ^ dV := by rw [Nat.mul_assoc]
  let cTot := 2 * c + cV + 2
  let dTot := max d dV
  let chkW : Word → Bool := fun z =>
    decide ((fstWord (sndWord z)).length ≤ c * ((fstWord z).length + 1) ^ d)
  let chkU : Word → Bool := fun z =>
    decide ((sndWord (sndWord z)).length ≤
      cU * ((pairWord (fstWord z) (fstWord (sndWord z))).length + 1) ^ dU)
  have hchkW : InP chkW := by
    refine inP_of_eq (inP_leLen PolyWordProg.id.sndW.fstW
      ((PolyWordProg.polyPad c d).comp PolyWordProg.id.fstW)) fun z => ?_
    simp [chkW]
  have hchkU : InP chkU := by
    refine inP_of_eq (inP_leLen PolyWordProg.id.sndW.sndW
      ((PolyWordProg.polyPad cU dU).comp
        (PolyWordProg.id.fstW.pairW PolyWordProg.id.sndW.fstW))) fun z => ?_
    simp [chkU]
  let V' : Word → Bool := fun z =>
    (chkW z && chkU z) &&
      V (pairWord (pairWord (fstWord z) (fstWord (sndWord z))) (sndWord (sndWord z)))
  have hV' : InPiP k' V' :=
    inPiP_and (inP_subset_inPiP (inP_and hchkW hchkU))
      (inPiP_of_polyReduces hV
        ⟨(PolyWordProg.id.fstW.pairW PolyWordProg.id.sndW.fstW).pairW PolyWordProg.id.sndW.sndW,
         fun _ => rfl⟩)
  refine ⟨V', cTot, dTot, hV', fun x => ?_⟩
  rw [hspec x]
  constructor
  · rintro ⟨w, hw, hUw⟩
    obtain ⟨v, hv, hVv⟩ := (hUspec (pairWord x w)).mp hUw
    refine ⟨pairWord w v, ?_, ?_⟩
    · have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hw' : w.length ≤ c * (x.length + 1) ^ dTot :=
        Nat.le_trans hw (Nat.mul_le_mul_left c (pow_le_pow_right_one hN (Nat.le_max_left ..)))
      have hv' : v.length ≤ cV * (x.length + 1) ^ dTot :=
        Nat.le_trans (Nat.le_trans hv (hv_le x w hw))
          (Nat.mul_le_mul_left cV (pow_le_pow_right_one hN (Nat.le_max_right ..)))
      have h1 : 1 ≤ (x.length + 1) ^ dTot := Nat.one_le_pow dTot _ hN
      simp only [pairWord_length, cTot, Nat.add_mul, Nat.mul_assoc]
      omega
    · simp only [V', chkW, chkU, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨⟨hw, hv⟩, hVv⟩
  · rintro ⟨p, _, hp⟩
    simp only [V', chkW, chkU, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      decide_eq_true_eq] at hp
    exact ⟨fstWord p, hp.1.1, (hUspec (pairWord x (fstWord p))).mpr ⟨sndWord p, hp.1.2, hp.2⟩⟩

/-- Universal quantifier contraction: for `k ≥ 1`, adding a polynomial-length `∀` quantifier in
front of a `Π_k^P` predicate stays in `Π_k^P`. -/
theorem inPiP_forall_poly {k c d : Nat} (hk : 1 ≤ k) {L U : Word → Bool}
    (hU : InPiP k U)
    (hspec : ∀ x : Word, L x = true ↔
      ∀ w : Word, w.length ≤ c * (x.length + 1) ^ d → U (pairWord x w) = true) :
    InPiP k L := by
  refine inSigmaP_exists_poly (c := c) (d := d) hk hU (L := fun x => !L x) (U := fun z => !U z) fun x => ?_
  have hs := hspec x
  constructor
  · intro hnot
    have hLx : L x ≠ true := by cases h : L x <;> simp_all
    exact Classical.byContradiction fun hno =>
      hLx (hs.mpr fun w hw => Classical.byContradiction fun hUw =>
        hno ⟨w, hw, by cases h : U (pairWord x w) <;> simp_all⟩)
  · rintro ⟨w, hw, hUw⟩
    exact Classical.byContradiction fun hnot => by
      have hLx : L x = true := by cases h : L x <;> simp_all
      have := hs.mp hLx w hw
      simp [this] at hUw

/-- Single-step upward PH collapse: if `Σ_k^P = Π_k^P`, then `Σ_{k+1}^P = Σ_k^P` (for `k ≥ 1`,
and also `Σ_0^P = Π_0^P` trivially). -/
theorem sigmaP_eq_piP_implies_sigmaP_succ_eq {k : Nat} (hk : 1 ≤ k)
    (heq : ∀ L : Word → Bool, InSigmaP k L ↔ InPiP k L) :
    ∀ L : Word → Bool, InSigmaP (k + 1) L ↔ InSigmaP k L := by
  intro L
  constructor
  · rintro ⟨V, c, d, hV, hspec⟩
    have hVs : InSigmaP k V := (heq V).mpr hV
    exact inSigmaP_exists_poly hk hVs hspec
  · exact inSigmaP_subset_inSigmaP_succ

/-- Upward PH collapse: for any `k ≥ 1`, if `Σ_k^P = Π_k^P`, then `PH = Σ_k^P` (every level
`InSigmaP j` and `InPiP j` collapses into `InSigmaP k`). -/
theorem sigmaP_eq_piP_implies_ph_collapse {k : Nat} (hk : 1 ≤ k)
    (heq : ∀ L : Word → Bool, InSigmaP k L ↔ InPiP k L) :
    ∀ L : Word → Bool, InPH L ↔ InSigmaP k L := by
  have hall : ∀ j : Nat, ∀ L : Word → Bool, InSigmaP j L → InSigmaP k L := by
    intro j
    induction j with
    | zero => intro L hL; exact inP_subset_inSigmaP hL
    | succ j ih =>
        intro L hL
        by_cases hjk : j + 1 ≤ k
        · exact inSigmaP_mono hjk hL
        · rcases hL with ⟨V, c, d, hV, hspec⟩
          have hVc : InSigmaP k (fun z => !V z) := ih (fun z => !V z) hV
          have hVpi : InPiP k V := hVc
          have hVs : InSigmaP k V := (heq V).mpr hVpi
          exact inSigmaP_exists_poly hk hVs hspec
  intro L
  constructor
  · rintro ⟨j, hj⟩; exact hall j L hj
  · intro hL; exact ⟨k, hL⟩

/-! ## Section 4: Adaptive/Parallel Bounded Queries, Stateful Oracle `Δ_{k+1}^P`, and `DIFF_m(Σ_k^P)` -/

/-- Concrete adaptive `q`-query polynomial-time oracle program tree over `PolyWordProg`. -/
inductive AdaptiveQueryProg : Nat → Type
  -- Halting leaf returning `wordToBool (p.run x)`.
  | halt (p : PolyWordProg) : AdaptiveQueryProg 0
  -- Unused-query padding step embedding a `q`-query program into `q + 1`.
  | skip {q : Nat} (m : AdaptiveQueryProg q) : AdaptiveQueryProg (q + 1)
  -- Adaptive query step computing query `qgen.run x`, querying oracle `A`, and branching.
  | query {q : Nat} (qgen : PolyWordProg)
      (onFalse onTrue : AdaptiveQueryProg q) : AdaptiveQueryProg (q + 1)

/-- Evaluates an `AdaptiveQueryProg q` with oracle `A` on input `x`. -/
def AdaptiveQueryProg.eval {q : Nat} : AdaptiveQueryProg q → (Word → Bool) → Word → Bool
  | .halt p, _, x => wordToBool (p.run x)
  | .skip m, A, x => m.eval A x
  | .query qgen onF onT, A, x =>
      if A (qgen.run x) then onT.eval A x else onF.eval A x

/-- Negates the output of an `AdaptiveQueryProg q` while preserving its query budget. -/
def AdaptiveQueryProg.negate {q : Nat} : AdaptiveQueryProg q → AdaptiveQueryProg q
  | .halt p => .halt p.notBit
  | .skip m => .skip m.negate
  | .query qgen onF onT => .query qgen onF.negate onT.negate

/-- `AdaptiveQueryProg.negate` flips the evaluated Boolean on every input and oracle. -/
theorem AdaptiveQueryProg.eval_negate {q : Nat} (M : AdaptiveQueryProg q) (A : Word → Bool)
    (x : Word) : M.negate.eval A x = !M.eval A x := by
  induction M with
  | halt p => simp [AdaptiveQueryProg.negate, AdaptiveQueryProg.eval]
  | skip m ih => exact ih
  | query qgen onF onT ihF ihT =>
      simp only [AdaptiveQueryProg.negate, AdaptiveQueryProg.eval]
      cases A (qgen.run x) <;> simp [ihF, ihT]

/-- Re-targets all oracle queries of an `AdaptiveQueryProg q` through a `PolyWordProg` wrapper `f`. -/
def AdaptiveQueryProg.mapQueries {q : Nat} (f : PolyWordProg) :
    AdaptiveQueryProg q → AdaptiveQueryProg q
  | .halt p => .halt p
  | .skip m => .skip (m.mapQueries f)
  | .query qgen onF onT => .query (f.comp qgen) (onF.mapQueries f) (onT.mapQueries f)

/-- `mapQueries f` evaluates identically against `A ∘ f.run`. -/
theorem AdaptiveQueryProg.eval_mapQueries {q : Nat} (f : PolyWordProg) (M : AdaptiveQueryProg q)
    (A : Word → Bool) (x : Word) :
    (M.mapQueries f).eval A x = M.eval (fun y => A (f.run y)) x := by
  induction M with
  | halt p => rfl
  | skip m ih => exact ih
  | query qgen onF onT ihF ihT =>
      simp only [AdaptiveQueryProg.mapQueries, AdaptiveQueryProg.eval, PolyWordProg.run_comp]
      by_cases hA : A (f.run (qgen.run x)) = true <;> simp [hA, ihF, ihT]

/-- Pre-composes the input of an `AdaptiveQueryProg q` with a `PolyWordProg` transducer `f`. -/
def AdaptiveQueryProg.precomp {q : Nat} (f : PolyWordProg) :
    AdaptiveQueryProg q → AdaptiveQueryProg q
  | .halt p => .halt (p.comp f)
  | .skip m => .skip (m.precomp f)
  | .query qgen onF onT => .query (qgen.comp f) (onF.precomp f) (onT.precomp f)

/-- `precomp f` computes `M.eval A (f.run x)`. -/
theorem AdaptiveQueryProg.eval_precomp {q : Nat} (f : PolyWordProg) (M : AdaptiveQueryProg q)
    (A : Word → Bool) (x : Word) :
    (M.precomp f).eval A x = M.eval A (f.run x) := by
  induction M with
  | halt p => rfl
  | skip m ih => exact ih
  | query qgen onF onT ihF ihT =>
      simp only [AdaptiveQueryProg.precomp, AdaptiveQueryProg.eval, PolyWordProg.run_comp]
      by_cases hA : A (qgen.run (f.run x)) = true <;> simp [hA, ihF, ihT]

/-- Languages decided by a `PolyWordProg` making at most `q` adaptive queries to oracle `A`. -/
def InPBoundedOracle (q : Nat) (A L : Word → Bool) : Prop :=
  ∃ M : AdaptiveQueryProg q, ∀ x : Word, M.eval A x = L x

/-- The bounded adaptive query class `P^{Σ_k^P[q]}`. -/
def InPSigmaKBounded (k q : Nat) (L : Word → Bool) : Prop :=
  ∃ A : Word → Bool, InSigmaP k A ∧ InPBoundedOracle q A L

/-- Concrete non-adaptive (parallel / truth-table) `q`-query polynomial-time oracle program. -/
structure ParallelQueryProg (q : Nat) : Type where
  -- `q` non-adaptive `PolyWordProg` query generators evaluated simultaneously on `x`.
  queries : Fin q → PolyWordProg
  -- `PolyWordProg` post-processor indexed by the `q`-bit answer vector.
  post : (Fin q → Bool) → PolyWordProg

/-- Evaluates a `ParallelQueryProg q` with oracle `A` on input `x`. -/
def ParallelQueryProg.eval {q : Nat} (M : ParallelQueryProg q) (A : Word → Bool) (x : Word) : Bool :=
  wordToBool ((M.post (fun i => A ((M.queries i).run x))).run x)

/-- Languages decided by `q` non-adaptive (parallel) queries to oracle `A`. -/
def InPParallelOracle (q : Nat) (A L : Word → Bool) : Prop :=
  ∃ M : ParallelQueryProg q, ∀ x : Word, M.eval A x = L x

/-- The bounded parallel query class `P^{Σ_k^P[q]}_{||}`. -/
def InPSigmaKParallel (k q : Nat) (L : Word → Bool) : Prop :=
  ∃ A : Word → Bool, InSigmaP k A ∧ InPParallelOracle q A L

/-- Concrete stateful polynomial-time oracle program `OracleWordProg` making polynomially many
adaptive queries (`|(budgetProg.run x)|`) to an oracle `A` via an answer-history transcript. -/
structure OracleWordProg : Type where
  -- Unary polynomial query-count generator: query budget is `(budgetProg.run x).length`.
  budgetProg : PolyWordProg
  -- Computes the next oracle query from `pairWord x history`.
  queryProg : PolyWordProg
  -- Computes the final acceptance bit from `pairWord x finalHistory`.
  acceptProg : PolyWordProg

/-- Runs `t` adaptive oracle query steps, pushing newest answers onto the head of the history. -/
def OracleWordProg.runHist (M : OracleWordProg) (A : Word → Bool) (x : Word) : Nat → Word
  | 0 => []
  | t + 1 =>
      let h := M.runHist A x t
      A (M.queryProg.run (pairWord x h)) :: h

/-- Length of `M.runHist A x t` is exactly `t`. -/
@[simp] theorem OracleWordProg.runHist_length (M : OracleWordProg) (A : Word → Bool)
    (x : Word) (t : Nat) : (M.runHist A x t).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [OracleWordProg.runHist, ih]

/-- Evaluates an `OracleWordProg` with oracle `A` on input `x`. -/
def OracleWordProg.eval (M : OracleWordProg) (A : Word → Bool) (x : Word) : Bool :=
  wordToBool (M.acceptProg.run (pairWord x (M.runHist A x (M.budgetProg.run x).length)))

/-- Exact local transcript characterization of `M.runHist A x t`: a word `h` of length `t` equals
`M.runHist A x t` iff at every offset `i < t`, `(h.drop i).headD false` matches the oracle answer
on `M.queryProg.run (pairWord x (h.drop i).tail)`. -/
theorem OracleWordProg.eq_runHist_iff (M : OracleWordProg) (A : Word → Bool) (x : Word) :
    ∀ (t : Nat) (h : Word),
      h = M.runHist A x t ↔
        h.length = t ∧
        ∀ i : Nat, i < t →
          wordToBool (h.drop i) = A (M.queryProg.run (pairWord x (h.drop i).tail)) := by
  intro t
  induction t with
  | zero =>
      intro h
      constructor
      · rintro rfl; exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      · rintro ⟨hlen, _⟩
        cases h with
        | nil => rfl
        | cons _ _ => simp at hlen
  | succ t ih =>
      intro h
      constructor
      · rintro rfl
        refine ⟨M.runHist_length A x (t + 1), fun i hi => ?_⟩
        cases i with
        | zero => rfl
        | succ j =>
            have hsub := (ih (M.runHist A x t)).mp rfl
            exact hsub.2 j (Nat.lt_of_succ_lt_succ hi)
      · rintro ⟨hlen, hall⟩
        cases h with
        | nil => simp at hlen
        | cons b rest =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have hrest : rest = M.runHist A x t := (ih rest).mpr
              ⟨hlen, fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)⟩
            have hb : b = A (M.queryProg.run (pairWord x rest)) := hall 0 (Nat.zero_lt_succ t)
            subst hrest; subst hb; rfl

/-- The `Δ_k^P` hierarchy: `Δ_0^P = P` and `Δ_{k+1}^P = P^{Σ_k^P}` via `OracleWordProg`. -/
def InDeltaP : Nat → (Word → Bool) → Prop
  | 0, L => InP L
  | k + 1, L =>
      ∃ (A : Word → Bool) (M : OracleWordProg),
        InSigmaP k A ∧ ∀ x : Word, M.eval A x = L x

/-- Alternating nested set difference over a list of languages:
`diffChain [L₁, L₂, ...] x = L₁ x && !(L₂ x && !...)`. -/
def diffChain : List (Word → Bool) → Word → Bool
  | [], _ => false
  | L :: Ls, x => L x && !diffChain Ls x

/-- The `m`-th level `DIFF_m(Σ_k^P)` of the Boolean difference hierarchy over `Σ_k^P`. -/
def InDiffHier (k m : Nat) (L : Word → Bool) : Prop :=
  ∃ Ls : List (Word → Bool),
    Ls.length = m ∧ (∀ A ∈ Ls, InSigmaP k A) ∧ ∀ x : Word, L x = diffChain Ls x

/-- The dual class `co-DIFF_m(Σ_k^P)`. -/
def InCoDiffHier (k m : Nat) (L : Word → Bool) : Prop :=
  InDiffHier k m (fun x => !L x)

/-- The `P`-partitioned class `Σ_k^P ⊕_P Π_k^P`: languages decided by a polynomial-time selector
choosing between a `Σ_k^P` branch and a `Π_k^P` branch. -/
def InPPartitionSigmaPi (k : Nat) (L : Word → Bool) : Prop :=
  ∃ (sel S T : Word → Bool),
    InP sel ∧ InSigmaP k S ∧ InPiP k T ∧
    ∀ x : Word, L x = if sel x then S x else T x

/-! ### Section 4b: Basic Closure, Monotonicity, and Lattice Proofs -/

/-- Extensional congruence for `InPSigmaKBounded k q`. -/
theorem inPSigmaKBounded_of_eq {k q : Nat} {L₁ L₂ : Word → Bool}
    (h : InPSigmaKBounded k q L₁) (heq : ∀ x, L₁ x = L₂ x) : InPSigmaKBounded k q L₂ := by
  rcases h with ⟨A, hA, M, hM⟩
  exact ⟨A, hA, M, fun x => (hM x).trans (heq x)⟩

/-- Extensional congruence for `InPSigmaKParallel k q`. -/
theorem inPSigmaKParallel_of_eq {k q : Nat} {L₁ L₂ : Word → Bool}
    (h : InPSigmaKParallel k q L₁) (heq : ∀ x, L₁ x = L₂ x) : InPSigmaKParallel k q L₂ := by
  rcases h with ⟨A, hA, M, hM⟩
  exact ⟨A, hA, M, fun x => (hM x).trans (heq x)⟩

/-- Extensional congruence for `InDiffHier k m`. -/
theorem inDiffHier_of_eq {k m : Nat} {L₁ L₂ : Word → Bool}
    (h : InDiffHier k m L₁) (heq : ∀ x, L₁ x = L₂ x) : InDiffHier k m L₂ := by
  rcases h with ⟨Ls, hlen, hmem, hspec⟩
  exact ⟨Ls, hlen, hmem, fun x => (heq x).symm.trans (hspec x)⟩

/-- `InPSigmaKBounded k q` is closed under complement. -/
theorem inPSigmaKBounded_compl {k q : Nat} {L : Word → Bool}
    (h : InPSigmaKBounded k q L) : InPSigmaKBounded k q (fun x => !L x) := by
  rcases h with ⟨A, hA, M, hM⟩
  exact ⟨A, hA, M.negate, fun x => by rw [M.eval_negate, hM x]⟩

/-- `InPSigmaKParallel k q` is closed under complement. -/
theorem inPSigmaKParallel_compl {k q : Nat} {L : Word → Bool}
    (h : InPSigmaKParallel k q L) : InPSigmaKParallel k q (fun x => !L x) := by
  rcases h with ⟨A, hA, M, hM⟩
  refine ⟨A, hA, ⟨M.queries, fun v => (M.post v).notBit⟩, fun x => ?_⟩
  simp [ParallelQueryProg.eval, ← hM x]

/-- `InDeltaP k` is closed under complement for every `k`. -/
theorem inDeltaP_compl {k : Nat} {L : Word → Bool} (h : InDeltaP k L) :
    InDeltaP k (fun x => !L x) := by
  cases k with
  | zero => exact inP_not h
  | succ k =>
      rcases h with ⟨A, M, hA, hM⟩
      let M' : OracleWordProg := ⟨M.budgetProg, M.queryProg, M.acceptProg.notBit⟩
      have hrun : ∀ (x : Word) (t : Nat), M'.runHist A x t = M.runHist A x t := by
        intro x t
        induction t with
        | zero => rfl
        | succ t ih => simp [OracleWordProg.runHist, M', ih]
      refine ⟨A, M', hA, fun x => ?_⟩
      simp only [OracleWordProg.eval, M', hrun, PolyWordProg.run_notBit, wordToBool_boolToWord]
      exact congrArg (!·) (hM x)

/-- `InPSigmaKBounded k q` is closed under polynomial-time many-one reductions. -/
theorem inPSigmaKBounded_of_polyReduces {k q : Nat} {L₁ L₂ : Word → Bool}
    (h₂ : InPSigmaKBounded k q L₂) (hred : PolyReduces L₁ L₂) : InPSigmaKBounded k q L₁ := by
  rcases h₂ with ⟨A, hA, M, hM⟩
  rcases hred with ⟨f, hf⟩
  exact ⟨A, hA, M.precomp f, fun x => by rw [M.eval_precomp, hM (f.run x), hf x]⟩

/-- Query-budget monotonicity for `InPSigmaKBounded`. -/
theorem inPSigmaKBounded_mono {k q₁ q₂ : Nat} (hle : q₁ ≤ q₂) {L : Word → Bool}
    (h : InPSigmaKBounded k q₁ L) : InPSigmaKBounded k q₂ L := by
  induction hle with
  | refl => exact h
  | step _ ih =>
      rcases ih with ⟨A, hA, M, hM⟩
      exact ⟨A, hA, .skip M, hM⟩

/-- Query-budget monotonicity for `InPSigmaKParallel`. -/
theorem inPSigmaKParallel_mono {k q₁ q₂ : Nat} (hle : q₁ ≤ q₂) {L : Word → Bool}
    (h : InPSigmaKParallel k q₁ L) : InPSigmaKParallel k q₂ L := by
  rcases h with ⟨A, hA, M, hM⟩
  refine ⟨A, hA, ⟨fun i => if hi : i.val < q₁ then M.queries ⟨i.val, hi⟩ else PolyWordProg.const [],
    fun v => M.post (fun j => v ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩)⟩, fun x => ?_⟩
  have hfn : (fun j : Fin q₁ =>
      A ((if hi : j.val < q₁ then M.queries ⟨j.val, hi⟩ else PolyWordProg.const []).run x)) =
      (fun j : Fin q₁ => A ((M.queries j).run x)) := by
    funext j; simp [j.isLt]
  simpa [ParallelQueryProg.eval, hfn] using hM x

/-- Every `Σ_k^P` language lies in `P^{Σ_k^P[1]}`. -/
theorem inSigmaP_subset_pSigmaKBounded1 {k : Nat} {L : Word → Bool} (h : InSigmaP k L) :
    InPSigmaKBounded k 1 L :=
  ⟨L, h, .query PolyWordProg.id (.halt (PolyWordProg.const [false]))
    (.halt (PolyWordProg.const [true])), fun x => by
      simp only [AdaptiveQueryProg.eval, PolyWordProg.run_id, PolyWordProg.run_const]
      by_cases hL : L x = true <;> simp [hL, wordToBool]⟩

/-- Every `Π_k^P` language lies in `P^{Σ_k^P[1]}`. -/
theorem inPiP_subset_pSigmaKBounded1 {k : Nat} {L : Word → Bool} (h : InPiP k L) :
    InPSigmaKBounded k 1 L :=
  ⟨fun x => !L x, h, .query PolyWordProg.id (.halt (PolyWordProg.const [true]))
    (.halt (PolyWordProg.const [false])), fun x => by
      simp only [AdaptiveQueryProg.eval, PolyWordProg.run_id, PolyWordProg.run_const]
      by_cases hL : L x = true <;> simp [hL, wordToBool]⟩

/-- Exact equivalence `P^{Σ_k^P[1]} = P^{Σ_k^P[1]}_{||}`: one adaptive query equals one parallel
query. -/
theorem inPSigmaKBounded1_iff_parallel1 (k : Nat) (L : Word → Bool) :
    InPSigmaKBounded k 1 L ↔ InPSigmaKParallel k 1 L := by
  constructor
  · rintro ⟨A, hA, M, hM⟩
    cases M with
    | skip m0 =>
        cases m0 with
        | halt p =>
            exact ⟨A, hA, ⟨fun _ => PolyWordProg.const [], fun _ => p⟩, hM⟩
    | query qgen onF onT =>
        cases onF with
        | halt pF =>
            cases onT with
            | halt pT =>
                refine ⟨A, hA, ⟨fun _ => qgen, fun v => if v 0 then pT else pF⟩, fun x => ?_⟩
                have hx := hM x
                simp only [ParallelQueryProg.eval, AdaptiveQueryProg.eval] at hx ⊢
                by_cases hAq : A (qgen.run x) = true <;> simpa [hAq] using hx
  · rintro ⟨A, hA, M, hM⟩
    refine ⟨A, hA, .query (M.queries 0)
      (.halt (M.post (fun _ => false))) (.halt (M.post (fun _ => true))), fun x => ?_⟩
    have hx := hM x
    simp only [ParallelQueryProg.eval, AdaptiveQueryProg.eval] at hx ⊢
    cases hA0 : A ((M.queries 0).run x)
    · have hfn : (fun i : Fin 1 => A ((M.queries i).run x)) = fun _ => false := by
        funext i
        rcases i with ⟨i, hi⟩
        have hi0 : i = 0 := by omega
        subst hi0
        exact hA0
      simpa [hfn] using hx
    · have hfn : (fun i : Fin 1 => A ((M.queries i).run x)) = fun _ => true := by
        funext i
        rcases i with ⟨i, hi⟩
        have hi0 : i = 0 := by omega
        subst hi0
        exact hA0
      simpa [hfn] using hx

/-- Every `ParallelQueryProg q` compiles directly into an `AdaptiveQueryProg q`. -/
def ParallelQueryProg.toAdaptive : {q : Nat} → ParallelQueryProg q → AdaptiveQueryProg q
  | 0, M => .halt (M.post (fun i => Fin.elim0 i))
  | _ + 1, M =>
      .query (M.queries 0)
        (ParallelQueryProg.toAdaptive
          ⟨fun i => M.queries i.succ, fun v => M.post (Fin.cases false v)⟩)
        (ParallelQueryProg.toAdaptive
          ⟨fun i => M.queries i.succ, fun v => M.post (Fin.cases true v)⟩)

/-- `ParallelQueryProg.toAdaptive` preserves semantics on every oracle and input. -/
theorem ParallelQueryProg.eval_toAdaptive :
    ∀ {q : Nat} (M : ParallelQueryProg q) (A : Word → Bool) (x : Word),
      M.toAdaptive.eval A x = M.eval A x
  | 0, M, A, x => by
      have hfn : (fun i : Fin 0 => A ((M.queries i).run x)) = fun i => Fin.elim0 i := by
        funext i; exact Fin.elim0 i
      simp [ParallelQueryProg.toAdaptive, AdaptiveQueryProg.eval, ParallelQueryProg.eval, hfn]
  | q + 1, M, A, x => by
      simp only [ParallelQueryProg.toAdaptive, AdaptiveQueryProg.eval]
      cases h0 : A ((M.queries 0).run x)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ParallelQueryProg.eval_toAdaptive]
        have hfn : Fin.cases false (fun i : Fin q => A ((M.queries i.succ).run x)) =
            fun i : Fin (q + 1) => A ((M.queries i).run x) := by
          funext i; cases i using Fin.cases with
          | zero => simpa using h0.symm
          | succ j => rfl
        simp only [ParallelQueryProg.eval, hfn]
      · simp only [↓reduceIte]
        rw [ParallelQueryProg.eval_toAdaptive]
        have hfn : Fin.cases true (fun i : Fin q => A ((M.queries i.succ).run x)) =
            fun i : Fin (q + 1) => A ((M.queries i).run x) := by
          funext i; cases i using Fin.cases with
          | zero => simpa using h0.symm
          | succ j => rfl
        simp only [ParallelQueryProg.eval, hfn]

/-- Every parallel `q`-query class is contained in the adaptive `q`-query class:
`P^{Σ_k^P[q]}_{||} ⊆ P^{Σ_k^P[q]}`. -/
theorem inPSigmaKParallel_subset_bounded {k q : Nat} {L : Word → Bool}
    (h : InPSigmaKParallel k q L) : InPSigmaKBounded k q L := by
  rcases h with ⟨A, hA, M, hM⟩
  exact ⟨A, hA, M.toAdaptive, fun x => (M.eval_toAdaptive A x).trans (hM x)⟩

/-- `P^{Σ_k^P[1]} ⊆ P^{Σ_k^P[2]}_{||}`. -/
theorem inPSigmaKBounded1_subset_parallel2 {k : Nat} {L : Word → Bool}
    (h : InPSigmaKBounded k 1 L) : InPSigmaKParallel k 2 L :=
  inPSigmaKParallel_mono (by omega) ((inPSigmaKBounded1_iff_parallel1 k L).mp h)

/-- Parameterized compilation of `AdaptiveQueryProg q` into `(queryProg, acceptProg)` at history
prefix offset `base`: when the full history has `base` older bits already at the tail, the
current subtree reads its own query answers from the newest `hist.length - base` bits! -/
private def compileAdaptiveAt : {q : Nat} → Nat → AdaptiveQueryProg q → PolyWordProg × PolyWordProg
  | 0, _, .halt p =>
      (PolyWordProg.const [], p.comp PolyWordProg.id.fstW)
  | _ + 1, base, .skip m =>
      let (qSub, aSub) := compileAdaptiveAt (base + 1) m
      let atBase := PolyWordProg.id.sndW.sameLen (PolyWordProg.const (List.replicate base false))
      (PolyWordProg.iteBit atBase (PolyWordProg.const []) qSub, aSub)
  | q + 1, base, .query qgen onF onT =>
      let (qF, aF) := compileAdaptiveAt (base + 1) onF
      let (qT, aT) := compileAdaptiveAt (base + 1) onT
      -- At step `base` (`hist.length = base`), emit `qgen x`.
      -- At any step `t > base`, `hist` has `b_base` at position `(hist.length - 1 - base)` from
      -- the front! Wait: how do we get `b_base` when `hist` grows on the front?
      -- `hist.reverse[base]` — OR even simpler: look at `hist` of length `t ≥ base + 1`:
      -- `hist` has `base` older bits at the tail, preceded immediately by `b_base`!
      -- Since we know `q` is a FIXED Nat, there are only `q` steps `base + 1, ..., base + q`!
      -- At exact length `base + 1 + j`, `b_base` is at exact offset `j` from the front!
      -- Check: `(hist.drop j).headD false = b_base`!!
      let atBase := PolyWordProg.id.sndW.sameLen (PolyWordProg.const (List.replicate base false))
      let rec dispatchBit : Nat → PolyWordProg → PolyWordProg → PolyWordProg
        | 0, eF, eT =>
            PolyWordProg.iteBit PolyWordProg.id.sndW.headBit eT eF
        | j + 1, eF, eT =>
            let isLen := PolyWordProg.id.sndW.sameLen
              (PolyWordProg.const (List.replicate (base + 1 + (j + 1)) false))
            let bitAt := ((PolyWordProg.const (List.replicate (j + 1) false)).dropLen
              PolyWordProg.id.sndW).headBit
            PolyWordProg.iteBit isLen
              (PolyWordProg.iteBit bitAt eT eF)
              (dispatchBit j eF eT)
      let accBit := ((PolyWordProg.const (List.replicate q false)).dropLen
        PolyWordProg.id.sndW).headBit
      (PolyWordProg.iteBit atBase (qgen.comp PolyWordProg.id.fstW)
          (dispatchBit q qF qT),
       PolyWordProg.iteBit accBit aT aF)

/-- Helper lemma: `drop` on `runHist` recovers the exact oracle answer at step `base`. -/
private theorem runHist_drop_head (M : OracleWordProg) (A : Word → Bool) (x : Word)
    (base j : Nat) :
    wordToBool ((M.runHist A x (base + 1 + j)).drop j) =
      A (M.queryProg.run (pairWord x (M.runHist A x base))) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      have h : base + 1 + (j + 1) = (base + 1 + j) + 1 := by omega
      rw [h]
      exact ih

/-- Helper: `compileAdaptiveAt` agrees with `AdaptiveQueryProg.eval` for any `OracleWordProg`
whose `queryProg` matches on history lengths `base .. base + q - 1`. -/
private theorem compileAdaptiveAt_correct :
    ∀ {q : Nat} (base : Nat) (m : AdaptiveQueryProg q) (M : OracleWordProg)
      (A : Word → Bool) (x : Word),
      (∀ t : Nat, base ≤ t → t < base + q →
        M.queryProg.run (pairWord x (M.runHist A x t)) =
          (compileAdaptiveAt base m).1.run (pairWord x (M.runHist A x t))) →
      wordToBool ((compileAdaptiveAt base m).2.run (pairWord x (M.runHist A x (base + q)))) =
        m.eval A x
  | 0, base, .halt p, M, A, x, _ => by
      simp [compileAdaptiveAt, AdaptiveQueryProg.eval]
  | q + 1, base, .skip m, M, A, x, hagree => by
      have hsub : ∀ t : Nat, base + 1 ≤ t → t < base + 1 + q →
          M.queryProg.run (pairWord x (M.runHist A x t)) =
            (compileAdaptiveAt (base + 1) m).1.run (pairWord x (M.runHist A x t)) := by
        intro t ht1 ht2
        have ha := hagree t (by omega) (by omega)
        rw [ha]
        simp only [compileAdaptiveAt, PolyWordProg.run_iteBit, PolyWordProg.run_sameLen,
          PolyWordProg.run_sndW, PolyWordProg.run_id, sndWord_pairWord, PolyWordProg.run_const,
          OracleWordProg.runHist_length, List.length_replicate, wordToBool_boolToWord]
        have hne : t ≠ base := by omega
        simp [hne]
      have ih := compileAdaptiveAt_correct (base + 1) m M A x hsub
      have heq : base + (q + 1) = base + 1 + q := by omega
      rw [heq]
      simpa [compileAdaptiveAt, AdaptiveQueryProg.eval] using ih
  | q + 1, base, .query qgen onF onT, M, A, x, hagree => by
      -- First show what query `M` asks at step `base`.
      have hqbase : M.queryProg.run (pairWord x (M.runHist A x base)) = qgen.run x := by
        have ha := hagree base (Nat.le_refl _) (by omega)
        rw [ha]
        simp [compileAdaptiveAt, OracleWordProg.runHist_length]
      -- Show `dispatchBit` extracts `A (qgen.run x)` at every step `base + 1 + j` (`j ≤ q`).
      have hdisp : ∀ (bound j : Nat) (eF eT : PolyWordProg),
          j ≤ bound →
          (compileAdaptiveAt.dispatchBit base bound eF eT).run
            (pairWord x (M.runHist A x (base + 1 + j))) =
            if A (qgen.run x) then eT.run (pairWord x (M.runHist A x (base + 1 + j)))
            else eF.run (pairWord x (M.runHist A x (base + 1 + j))) := by
        intro bound
        induction bound with
        | zero =>
            intro j eF eT hj
            obtain rfl : j = 0 := by omega
            have hb := runHist_drop_head M A x base 0
            rw [List.drop_zero, hqbase] at hb
            simp [compileAdaptiveAt.dispatchBit, hb]
        | succ b ihb =>
            intro j eF eT hj
            by_cases hje : j = b + 1
            · subst hje
              have hb := runHist_drop_head M A x base (b + 1)
              rw [hqbase] at hb
              simp [compileAdaptiveAt.dispatchBit, OracleWordProg.runHist_length, hb]
            · have hne : base + 1 + j ≠ base + 1 + (b + 1) := by omega
              simp only [compileAdaptiveAt.dispatchBit, PolyWordProg.run_iteBit,
                PolyWordProg.run_sameLen, PolyWordProg.run_sndW, PolyWordProg.run_id,
                sndWord_pairWord, PolyWordProg.run_const, OracleWordProg.runHist_length,
                List.length_replicate, wordToBool_boolToWord, decide_eq_true_eq, hne, ↓reduceIte]
              exact ihb j eF eT (by omega)
      have heq : base + (q + 1) = base + 1 + q := by omega
      have haccBit : wordToBool ((M.runHist A x (base + 1 + q)).drop q) = A (qgen.run x) := by
        rw [runHist_drop_head M A x base q, hqbase]
      cases hAns : A (qgen.run x)
      · have hsubF : ∀ t : Nat, base + 1 ≤ t → t < base + 1 + q →
            M.queryProg.run (pairWord x (M.runHist A x t)) =
              (compileAdaptiveAt (base + 1) onF).1.run (pairWord x (M.runHist A x t)) := by
          intro t ht1 ht2
          have ha := hagree t (by omega) (by omega)
          rw [ha]
          have hne : t ≠ base := by omega
          obtain ⟨j, rfl⟩ : ∃ j, t = base + 1 + j := ⟨t - (base + 1), by omega⟩
          simp only [compileAdaptiveAt, PolyWordProg.run_iteBit, PolyWordProg.run_sameLen,
            PolyWordProg.run_sndW, PolyWordProg.run_id, sndWord_pairWord, PolyWordProg.run_const,
            OracleWordProg.runHist_length, List.length_replicate, wordToBool_boolToWord,
            decide_eq_true_eq, hne, ↓reduceIte]
          rw [hdisp q j _ _ (by omega), hAns]
          simp
        have ihF := compileAdaptiveAt_correct (base + 1) onF M A x hsubF
        rw [heq]
        simp [compileAdaptiveAt, AdaptiveQueryProg.eval, haccBit, hAns, ihF]
      · have hsubT : ∀ t : Nat, base + 1 ≤ t → t < base + 1 + q →
            M.queryProg.run (pairWord x (M.runHist A x t)) =
              (compileAdaptiveAt (base + 1) onT).1.run (pairWord x (M.runHist A x t)) := by
          intro t ht1 ht2
          have ha := hagree t (by omega) (by omega)
          rw [ha]
          have hne : t ≠ base := by omega
          obtain ⟨j, rfl⟩ : ∃ j, t = base + 1 + j := ⟨t - (base + 1), by omega⟩
          simp only [compileAdaptiveAt, PolyWordProg.run_iteBit, PolyWordProg.run_sameLen,
            PolyWordProg.run_sndW, PolyWordProg.run_id, sndWord_pairWord, PolyWordProg.run_const,
            OracleWordProg.runHist_length, List.length_replicate, wordToBool_boolToWord,
            decide_eq_true_eq, hne, ↓reduceIte]
          rw [hdisp q j _ _ (by omega), hAns]
          simp
        have ihT := compileAdaptiveAt_correct (base + 1) onT M A x hsubT
        rw [heq]
        simp [compileAdaptiveAt, AdaptiveQueryProg.eval, haccBit, hAns, ihT]

/-- Every constant-query adaptive class lies in `Δ_{k+1}^P = P^{Σ_k^P}`:
`P^{Σ_k^P[q]} ⊆ Δ_{k+1}^P`. -/
theorem inPSigmaKBounded_subset_deltaP {k q : Nat} {L : Word → Bool}
    (h : InPSigmaKBounded k q L) : InDeltaP (k + 1) L := by
  rcases h with ⟨A, hA, m, hm⟩
  let pr := compileAdaptiveAt 0 m
  let M : OracleWordProg :=
    ⟨PolyWordProg.const (List.replicate q false), pr.1, pr.2⟩
  refine ⟨A, M, hA, fun x => ?_⟩
  have hc := compileAdaptiveAt_correct 0 m M A x (fun _ _ _ => rfl)
  simpa [OracleWordProg.eval, M, pr, hm x] using hc

/-- For every `k ≥ 1`, `Δ_{k+1}^P = P^{Σ_k^P} ⊆ Σ_{k+1}^P ∩ Π_{k+1}^P`. -/
theorem inDeltaP_succ_subset_sigmaP_inter_piP {k : Nat} (hk : 1 ≤ k) {L : Word → Bool}
    (h : InDeltaP (k + 1) L) : InSigmaP (k + 1) L ∧ InPiP (k + 1) L := by
  -- Prove `InDeltaP (k + 1) L → InSigmaP (k + 1) L` for any `L`, then apply to `!L` for `Π_{k+1}^P`.
  have hsub : ∀ {L' : Word → Bool}, InDeltaP (k + 1) L' → InSigmaP (k + 1) L' := by
    intro L' ⟨A, M, hA, hM⟩
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    rcases hA with ⟨R, cR, dR, hR, hAspec⟩
    -- Polynomial bound `T(x) = |(M.budgetProg.run x)| ≤ cT * (|x| + 1)^dT`.
    let cT := M.budgetProg.c + 1
    let dT := max M.budgetProg.d 1
    have hT_le : ∀ x : Word, (M.budgetProg.run x).length ≤ cT * (x.length + 1) ^ dT :=
      M.budgetProg.run_length_le
    -- Upper bound on `|pairWord x h_pre|` for `|h_pre| ≤ T(x)`:
    let cPH := 2 + cT + 2
    let dPH := dT
    have hPH_le : ∀ (x hpre : Word), hpre.length ≤ (M.budgetProg.run x).length →
        (pairWord x hpre).length + 1 ≤ (cPH + 1) * (x.length + 1) ^ dPH := by
      intro x hpre hle
      have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hx : x.length ≤ (x.length + 1) ^ dPH := by
        have : (x.length + 1) ^ 1 ≤ (x.length + 1) ^ dPH :=
          pow_le_pow_right_one hN (Nat.le_max_right M.budgetProg.d 1)
        simp only [Nat.pow_one] at this; omega
      have h1 : 1 ≤ (x.length + 1) ^ dPH := Nat.one_le_pow dPH _ hN
      have hT := Nat.le_trans hle (hT_le x)
      simp only [pairWord_length, cPH, dPH, Nat.add_mul, Nat.one_mul] at hx h1 ⊢
      omega
    -- Upper bound on query length `|q| + 1`:
    let cQ := (M.queryProg.c + 1) * (cPH + 1) ^ max M.queryProg.d 1 + 1
    let dQ := dPH * max M.queryProg.d 1
    have hQ_le : ∀ (x hpre : Word), hpre.length ≤ (M.budgetProg.run x).length →
        (M.queryProg.run (pairWord x hpre)).length + 1 ≤ cQ * (x.length + 1) ^ dQ := by
      intro x hpre hle
      have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have hq1 := M.queryProg.run_length_le (pairWord x hpre)
      have hq2 := Nat.pow_le_pow_left (hPH_le x hpre hle) (max M.queryProg.d 1)
      rw [Nat.mul_pow, ← Nat.pow_mul] at hq2
      have h1 : 1 ≤ (x.length + 1) ^ dQ := Nat.one_le_pow dQ _ hN
      have hq3 : (M.queryProg.run (pairWord x hpre)).length ≤
          ((M.queryProg.c + 1) * (cPH + 1) ^ max M.queryProg.d 1) * (x.length + 1) ^ dQ := by
        calc
          (M.queryProg.run (pairWord x hpre)).length
              ≤ (M.queryProg.c + 1) * ((pairWord x hpre).length + 1) ^ max M.queryProg.d 1 := hq1
          _ ≤ (M.queryProg.c + 1) * ((cPH + 1) ^ max M.queryProg.d 1 * (x.length + 1) ^ dQ) :=
              Nat.mul_le_mul_left _ hq2
          _ = ((M.queryProg.c + 1) * (cPH + 1) ^ max M.queryProg.d 1) * (x.length + 1) ^ dQ := by
              rw [Nat.mul_assoc]
      have hmul : cQ * (x.length + 1) ^ dQ =
          ((M.queryProg.c + 1) * (cPH + 1) ^ max M.queryProg.d 1) * (x.length + 1) ^ dQ +
          (x.length + 1) ^ dQ := by
        dsimp only [cQ]; rw [Nat.add_mul, Nat.one_mul]
      omega
    -- Upper bound on individual witness length `|w_i| ≤ cW * (|x| + 1)^dW`:
    let cW := cR * cQ ^ dR
    let dW := dQ * dR
    have hW_le : ∀ (x hpre : Word), hpre.length ≤ (M.budgetProg.run x).length →
        cR * ((M.queryProg.run (pairWord x hpre)).length + 1) ^ dR ≤ cW * (x.length + 1) ^ dW := by
      intro x hpre hle
      have h1 := Nat.pow_le_pow_left (hQ_le x hpre hle) dR
      rw [Nat.mul_pow, ← Nat.pow_mul] at h1
      calc
        cR * ((M.queryProg.run (pairWord x hpre)).length + 1) ^ dR
            ≤ cR * (cQ ^ dR * (x.length + 1) ^ dW) := Nat.mul_le_mul_left cR h1
        _ = cW * (x.length + 1) ^ dW := by rw [Nat.mul_assoc]
    -- Total encoded `(h, W)` length bound:
    let cEnc := cT * (2 * cW + 2)
    let dEnc := dT + dW
    let cGuess := 2 * cT + cEnc + 2
    let dGuess := max dT dEnc
    -- Build the `Π_{k'+1}^P` inner verifier on `z = pairWord x (pairWord h W)`:
    -- (1) `h.length = (M.budgetProg.run x).length` and `M.acceptProg.run (pairWord x h) = true`,
    -- (2) `∀ u` with `|u| ≤ cT * (|z| + 1)^dT`, if `isNonEmpty (h.drop |u|)` then step `|u|` matches!
    let xP := PolyWordProg.id.fstW
    let hP := PolyWordProg.id.sndW.fstW
    let wP := PolyWordProg.id.sndW.sndW
    let checkHead : Word → Bool := fun z =>
      decide ((fstWord (sndWord z)).length = (M.budgetProg.run (fstWord z)).length) &&
      wordToBool (M.acceptProg.run (pairWord (fstWord z) (fstWord (sndWord z))))
    have hcheckHead : InP checkHead :=
      inP_and (inP_sameLen hP (M.budgetProg.comp xP))
        ⟨M.acceptProg.comp (xP.pairW hP), fun _ => rfl⟩
    -- Step-check predicate on `p = pairWord z u` (where `z = pairWord x (pairWord h W)`):
    let zP := PolyWordProg.id.fstW
    let uP := PolyWordProg.id.sndW
    let xP2 := zP.fstW
    let hP2 := zP.sndW.fstW
    let wP2 := zP.sndW.sndW
    let remP := uP.dropLen hP2
    let queryAtP := M.queryProg.comp (xP2.pairW remP.tailWord)
    let witAtP := uP.nthItem wP2
    let stepActive : Word → Bool := fun p => !((fstWord (sndWord (fstWord p))).drop (sndWord p).length).isEmpty
    have hstepActive : InP stepActive := ⟨remP.isNonEmpty, fun _ => rfl⟩
    let stepBit : Word → Bool := fun p => wordToBool ((fstWord (sndWord (fstWord p))).drop (sndWord p).length)
    have hstepBit : InP stepBit := ⟨remP.headBit, fun _ => rfl⟩
    let witLenOk : Word → Bool := fun p =>
      decide ((witAtP.run p).length ≤ cR * ((queryAtP.run p).length + 1) ^ dR)
    have hwitLenOk : InP witLenOk := by
      refine inP_of_eq (inP_leLen witAtP ((PolyWordProg.polyPad cR dR).comp queryAtP)) fun p => ?_
      simp [witLenOk]
    let posCheck : Word → Bool := fun p =>
      !(stepActive p && stepBit p) || (witLenOk p && R (pairWord (queryAtP.run p) (witAtP.run p)))
    let negCheck : Word → Bool := fun p =>
      !(stepActive p && !stepBit p) || !A (queryAtP.run p)
    have hposPi : InPiP (k' + 1) posCheck :=
      inPiP_or (inP_subset_inPiP (inP_not (inP_and hstepActive hstepBit)))
        (inPiP_and (inP_subset_inPiP hwitLenOk)
          (inPiP_subset_inPiP_succ (inPiP_of_polyReduces hR ⟨queryAtP.pairW witAtP, fun _ => rfl⟩)))
    have hnegPi : InPiP (k' + 1) negCheck :=
      inPiP_or (inP_subset_inPiP (inP_not (inP_and hstepActive (inP_not hstepBit))))
        (inPiP_of_polyReduces (L₂ := fun q => !A q)
          (inSigmaP_of_eq (by exact ⟨R, cR, dR, hR, hAspec⟩) (fun q => (Bool.not_not (A q)).symm))
          ⟨queryAtP, fun _ => rfl⟩)
    let stepCheck : Word → Bool := fun p => posCheck p && negCheck p
    have hstepPi : InPiP (k' + 1) stepCheck := inPiP_and hposPi hnegPi
    -- Quantify `∀ u, |u| ≤ cT * (|z| + 1)^dT → stepCheck (pairWord z u) = true` in `Π_{k'+1}^P`:
    let allSteps : Word → Bool := fun z =>
      @decide (∀ u : Word, u.length ≤ cT * (z.length + 1) ^ dT → stepCheck (pairWord z u) = true)
        (Classical.propDecidable _)
    have hallSteps : InPiP (k' + 1) allSteps :=
      inPiP_forall_poly (c := cT) (d := dT) (Nat.succ_le_succ (Nat.zero_le k')) hstepPi fun z => by
        simp [allSteps]
    let fullVerif : Word → Bool := fun z => checkHead z && allSteps z
    have hfullVerif : InPiP (k' + 1) fullVerif :=
      inPiP_and (inP_subset_inPiP hcheckHead) hallSteps
    refine ⟨fullVerif, cGuess, dGuess, hfullVerif, fun x => ?_⟩
    rw [← hM x]
    constructor
    · intro hEval
      let T := (M.budgetProg.run x).length
      let h := M.runHist A x T
      -- Construct witness list `ws` of length `T` using classical choice for each `true` query.
      let mkWit : Nat → Word := fun i =>
        let rem := h.drop i
        let q := M.queryProg.run (pairWord x rem.tail)
        if hq : A q = true then
          Classical.choose ((hAspec q).mp hq)
        else []
      let ws : List Word := (List.range T).map mkWit
      have hws_len : ws.length = T := by simp [ws]
      have hws_bound : ∀ w ∈ ws, w.length ≤ cW * (x.length + 1) ^ dW := by
        intro w hw
        simp only [ws, List.mem_map, List.mem_range] at hw
        obtain ⟨i, hi, rfl⟩ := hw
        simp only [mkWit]
        split
        · rename_i hq
          have hspec_w := Classical.choose_spec ((hAspec _).mp hq)
          have htail_le : (h.drop i).tail.length ≤ T := by
            have h1 : (h.drop i).tail.length ≤ (h.drop i).length := by
              cases h.drop i <;> simp
            have h2 : (h.drop i).length ≤ h.length := by simp
            have h3 : h.length = T := M.runHist_length A x T
            omega
          exact Nat.le_trans hspec_w.1 (hW_le x (h.drop i).tail htail_le)
        · exact Nat.zero_le _
      let W := encodeWordList ws
      have hW_tot : W.length ≤ cEnc * (x.length + 1) ^ dEnc := by
        have h1 := encodeWordList_length_le ws (cW * (x.length + 1) ^ dW) hws_bound
        rw [hws_len] at h1
        have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
        have h1w : 1 ≤ (x.length + 1) ^ dW := Nat.one_le_pow dW _ hN
        have h2w : 2 * (cW * (x.length + 1) ^ dW) + 2 ≤ (2 * cW + 2) * (x.length + 1) ^ dW := by
          rw [Nat.add_mul, Nat.mul_assoc 2 cW]
          omega
        calc
          W.length ≤ T * (2 * (cW * (x.length + 1) ^ dW) + 2) := h1
          _ ≤ (cT * (x.length + 1) ^ dT) * ((2 * cW + 2) * (x.length + 1) ^ dW) :=
              Nat.mul_le_mul (hT_le x) h2w
          _ = cEnc * (x.length + 1) ^ dEnc := poly_mul_eq ..
      refine ⟨pairWord h W, ?_, ?_⟩
      · have hN : 1 ≤ x.length + 1 := Nat.succ_le_succ (Nat.zero_le _)
        have hh1 : h.length ≤ cT * (x.length + 1) ^ dGuess := by
          rw [M.runHist_length]
          exact Nat.le_trans (hT_le x)
            (Nat.mul_le_mul_left cT (pow_le_pow_right_one hN (Nat.le_max_left ..)))
        have hW1 : W.length ≤ cEnc * (x.length + 1) ^ dGuess :=
          Nat.le_trans hW_tot
            (Nat.mul_le_mul_left cEnc (pow_le_pow_right_one hN (Nat.le_max_right ..)))
        have h1g : 1 ≤ (x.length + 1) ^ dGuess := Nat.one_le_pow dGuess _ hN
        simp only [pairWord_length, cGuess, Nat.add_mul, Nat.mul_assoc]
        omega
      · simp only [fullVerif, Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · simp only [checkHead, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨M.runHist_length A x T, hEval⟩
        · simp only [allSteps, decide_eq_true_eq]
          intro u _
          have hloc := (M.eq_runHist_iff A x T h).mp rfl
          simp only [stepCheck, posCheck, negCheck, stepActive, stepBit, witLenOk,
            queryAtP, witAtP, remP, uP, xP2, hP2, wP2, zP, PolyWordProg.run_comp,
            PolyWordProg.run_pairW, PolyWordProg.run_fstW, PolyWordProg.run_sndW,
            PolyWordProg.run_dropLen, PolyWordProg.run_nthItem, PolyWordProg.run_tailWord,
            PolyWordProg.run_id, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
            Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
          by_cases hlt : u.length < T
          · have hbit := hloc.2 u.length hlt
            cases hb : wordToBool (h.drop u.length)
            · rw [hb] at hbit
              refine ⟨Or.inl (by simp), Or.inr hbit.symm⟩
            · rw [hb] at hbit
              have hqTrue : A (M.queryProg.run (pairWord x (h.drop u.length).tail)) = true :=
                hbit.symm
              have hnth : nthItemAux u.length W = mkWit u.length := by
                rw [nthItemAux_encodeWordList]
                have hlen_lt : u.length < ws.length := by rw [hws_len]; exact hlt
                rw [list_getD_eq_getElem _ _ hlen_lt]
                simp [ws]
              have hmk : mkWit u.length = Classical.choose ((hAspec _).mp hqTrue) := by
                simp only [mkWit, hqTrue, ↓reduceDIte]
              have hcs := Classical.choose_spec ((hAspec _).mp hqTrue)
              refine ⟨Or.inr ?_, Or.inl (by simp)⟩
              rw [hnth, hmk]
              exact ⟨hcs.1, hcs.2⟩
          · have hdrop_emp : (h.drop u.length).isEmpty = true := by
              rw [List.isEmpty_iff, List.drop_eq_nil_iff, hloc.1]
              omega
            exact ⟨Or.inl (by simp [hdrop_emp]), Or.inl (by simp [hdrop_emp])⟩
    · rintro ⟨p, _, hp⟩
      simp only [fullVerif, checkHead, allSteps, fstWord_pairWord, sndWord_pairWord,
        Bool.and_eq_true, decide_eq_true_eq] at hp
      rcases hp with ⟨⟨hlen, hacc⟩, hall⟩
      let T := (M.budgetProg.run x).length
      let h := fstWord p
      have hheq : h = M.runHist A x T := by
        apply (M.eq_runHist_iff A x T h).mpr
        refine ⟨hlen, fun i hi => ?_⟩
        let u := List.replicate i false
        have hu_len : u.length ≤ cT * ((pairWord x p).length + 1) ^ dT := by
          have h1 : i ≤ T := Nat.le_of_lt hi
          have h2 : T ≤ cT * (x.length + 1) ^ dT := hT_le x
          have h3 : x.length ≤ (pairWord x p).length := by simp; omega
          have h4 : (x.length + 1) ^ dT ≤ ((pairWord x p).length + 1) ^ dT :=
            Nat.pow_le_pow_left (Nat.succ_le_succ h3) dT
          have h5 : cT * (x.length + 1) ^ dT ≤ cT * ((pairWord x p).length + 1) ^ dT :=
            Nat.mul_le_mul_left cT h4
          simp only [u, List.length_replicate]
          omega
        have hstep := hall u hu_len
        have hdrop_ne : ((fstWord p).drop i).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff_exists_mem]
          have hlen_pos : 0 < ((fstWord p).drop i).length := by rw [List.length_drop, hlen]; omega
          cases hd : (fstWord p).drop i with
          | nil => simp [hd] at hlen_pos
          | cons b bs => exact ⟨b, List.mem_cons_self ..⟩
        simp only [stepCheck, posCheck, negCheck, stepActive, stepBit, witLenOk,
          queryAtP, witAtP, remP, uP, xP2, hP2, wP2, zP, PolyWordProg.run_comp,
          PolyWordProg.run_pairW, PolyWordProg.run_fstW, PolyWordProg.run_sndW,
          PolyWordProg.run_dropLen, PolyWordProg.run_nthItem, PolyWordProg.run_tailWord,
          PolyWordProg.run_id, fstWord_pairWord, sndWord_pairWord, u, List.length_replicate,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hstep
        cases hb : wordToBool ((fstWord p).drop i)
        · rcases hstep.2 with hcontra | hneg
          · simp [hdrop_ne, hb] at hcontra
          · exact hneg.symm
        · rcases hstep.1 with hcontra | ⟨hwlen, hR⟩
          · simp [hdrop_ne, hb] at hcontra
          · exact ((hAspec _).mpr ⟨nthItemAux i (sndWord p), hwlen, hR⟩).symm
      rw [OracleWordProg.eval, ← hheq]
      exact hacc
  exact ⟨hsub h, hsub (inDeltaP_compl h)⟩

/-! ### Section 4c: Difference Hierarchy Characterizations and Complete Structural Lattice -/

/-- Exact characterization of `InDiffHier k 0`: only the empty language. -/
theorem inDiffHier_zero_iff (k : Nat) (L : Word → Bool) :
    InDiffHier k 0 L ↔ ∀ x : Word, L x = false := by
  constructor
  · rintro ⟨Ls, hlen, _, hspec⟩ x
    cases Ls with
    | nil => exact hspec x
    | cons _ _ => simp at hlen
  · intro h; exact ⟨[], rfl, fun _ hm => by simp at hm, h⟩

/-- Exact characterization of `InDiffHier k 1`: equals `InSigmaP k`. -/
theorem inDiffHier_one_iff (k : Nat) (L : Word → Bool) :
    InDiffHier k 1 L ↔ InSigmaP k L := by
  constructor
  · rintro ⟨Ls, hlen, hmem, hspec⟩
    cases Ls with
    | nil => simp at hlen
    | cons A tl =>
        cases tl with
        | nil =>
            refine inSigmaP_of_eq (hmem A (List.mem_cons_self ..)) fun x => ?_
            have hx := hspec x
            simp [diffChain] at hx
            exact hx.symm
        | cons _ _ => simp at hlen
  · intro hL
    exact ⟨[L], rfl, fun A hA => by simp at hA; rwa [hA], fun x => by simp [diffChain]⟩

/-- Exact characterization of `InDiffHier k 2`: `D_2(Σ_k^P) = {L₁ \ L₂ | L₁, L₂ ∈ Σ_k^P}`. -/
theorem inDiffHier_two_iff (k : Nat) (L : Word → Bool) :
    InDiffHier k 2 L ↔
      ∃ L₁ L₂ : Word → Bool, InSigmaP k L₁ ∧ InSigmaP k L₂ ∧
        ∀ x : Word, L x = (L₁ x && !L₂ x) := by
  constructor
  · rintro ⟨Ls, hlen, hmem, hspec⟩
    match Ls, hlen with
    | [L₁, L₂], _ =>
        refine ⟨L₁, L₂, hmem L₁ (by simp), hmem L₂ (by simp), fun x => ?_⟩
        simpa [diffChain] using hspec x
  · rintro ⟨L₁, L₂, h₁, h₂, hspec⟩
    refine ⟨[L₁, L₂], rfl, ?_, fun x => by simpa [diffChain] using hspec x⟩
    intro A hA
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl <;> assumption

/-- Appending the empty language to a `diffChain` leaves its semantics unchanged. -/
theorem diffChain_append_false (Ls : List (Word → Bool)) (x : Word) :
    diffChain (Ls ++ [fun _ => false]) x = diffChain Ls x := by
  induction Ls with
  | nil => rfl
  | cons A tl ih => simp [diffChain, ih]

/-- Difference hierarchy monotonicity: `DIFF_m(Σ_k^P) ⊆ DIFF_{m+1}(Σ_k^P)`. -/
theorem inDiffHier_mono {k m₁ m₂ : Nat} (hle : m₁ ≤ m₂) {L : Word → Bool}
    (h : InDiffHier k m₁ L) : InDiffHier k m₂ L := by
  induction hle with
  | refl => exact h
  | step _ ih =>
      rcases ih with ⟨Ls, hlen, hmem, hspec⟩
      refine ⟨Ls ++ [fun _ => false], by simp [hlen], ?_, fun x => ?_⟩
      · intro A hA
        simp only [List.mem_append, List.mem_singleton] at hA
        rcases hA with h1 | rfl
        · exact hmem A h1
        · exact inSigmaP_const k false
      · rw [diffChain_append_false]; exact hspec x

/-- Helper: tagged finite disjoint union of a list of `Σ_k^P` languages lies in `Σ_k^P`. -/
private def taggedUnion (Ls : List (Word → Bool)) (z : Word) : Bool :=
  (Ls.getD (fstWord z).length (fun _ => false)) (sndWord z)

/-- The tagged disjoint union of any finite list of `InSigmaP k` languages lies in `InSigmaP k`. -/
theorem inSigmaP_taggedUnion {k : Nat} (Ls : List (Word → Bool))
    (hLs : ∀ A ∈ Ls, InSigmaP k A) : InSigmaP k (taggedUnion Ls) := by
  have haux : ∀ (offset : Nat) (Ms : List (Word → Bool)),
      (∀ A ∈ Ms, InSigmaP k A) →
      InSigmaP k (fun z =>
        if (fstWord z).length < offset then false
        else (Ms.getD ((fstWord z).length - offset) (fun _ => false)) (sndWord z)) := by
    intro offset Ms
    induction Ms generalizing offset with
    | nil =>
        intro _
        refine inSigmaP_of_eq (inSigmaP_const k false) fun z => ?_
        split <;> rfl
    | cons A tl ih =>
        intro hMs
        have hA := hMs A (List.mem_cons_self ..)
        have htl := ih (offset + 1) (fun B hB => hMs B (List.mem_cons_of_mem _ hB))
        let atOff : Word → Bool := fun z => decide ((fstWord z).length = offset)
        have hatOff : InP atOff :=
          inP_of_eq (inP_sameLen PolyWordProg.id.fstW
            (PolyWordProg.const (List.replicate offset false))) fun z => by simp [atOff]
        have hhead : InSigmaP k (fun z => atOff z && A (sndWord z)) :=
          inSigmaP_and (inP_subset_inSigmaP hatOff)
            (inSigmaP_of_polyReduces hA ⟨PolyWordProg.id.sndW, fun _ => rfl⟩)
        refine inSigmaP_of_eq (inSigmaP_or hhead htl) fun z => ?_
        by_cases hlt : (fstWord z).length < offset
        · have hne : (fstWord z).length ≠ offset := by omega
          have hlt2 : (fstWord z).length < offset + 1 := by omega
          simp [atOff, hne, hlt, hlt2]
        · by_cases heq : (fstWord z).length = offset
          · simp [atOff, heq]
          · have hlt2 : ¬((fstWord z).length < offset + 1) := by omega
            have hsub : (fstWord z).length - offset = ((fstWord z).length - (offset + 1)) + 1 := by
              omega
            simp [atOff, heq, hlt, hlt2, hsub]
  refine inSigmaP_of_eq (haux 0 Ls hLs) fun z => ?_
  simp [taggedUnion]

/-- Every `DIFF_m(Σ_k^P)` language is decided by `m` parallel queries to a single `Σ_k^P` oracle:
`InDiffHier k m ⊆ InPSigmaKParallel k m`. -/
theorem inDiffHier_subset_parallel {k m : Nat} {L : Word → Bool}
    (h : InDiffHier k m L) : InPSigmaKParallel k m L := by
  rcases h with ⟨Ls, hlen, hmem, hspec⟩
  let A := taggedUnion Ls
  have hA : InSigmaP k A := inSigmaP_taggedUnion Ls hmem
  let evalBits : {n : Nat} → (Fin n → Bool) → Bool := fun {n} v =>
    (List.ofFn v).foldr (fun a acc => a && !acc) false
  have hevalBits_eq : ∀ (Ms : List (Word → Bool)) (x : Word),
      (List.ofFn (fun i : Fin Ms.length => Ms[i.val] x)).foldr (fun a acc => a && !acc) false =
        diffChain Ms x := by
    intro Ms x
    induction Ms with
    | nil => rfl
    | cons B tl ih =>
        simp only [List.length_cons, List.ofFn_succ, List.foldr_cons, diffChain,
          Fin.val_zero, Fin.val_succ, List.getElem_cons_succ]
        rw [ih]
        rfl
  refine ⟨A, hA, ⟨fun i => (PolyWordProg.const (List.replicate i.val false)).pairW PolyWordProg.id,
    fun v => PolyWordProg.const (boolToWord (evalBits v))⟩, fun x => ?_⟩
  subst hlen
  have hfn : (fun i : Fin Ls.length =>
      A (((PolyWordProg.const (List.replicate i.val false)).pairW PolyWordProg.id).run x)) =
      (fun i : Fin Ls.length => Ls[i.val] x) := by
    funext i
    simp [A, taggedUnion]
  simp only [ParallelQueryProg.eval, hfn, PolyWordProg.run_const, wordToBool_boolToWord, evalBits]
  rw [hevalBits_eq Ls x, hspec x]

/-- Exact characterization of `P^{Σ_k^P[1]}` as `P`-partitioned `Σ_k^P ⊕_P Π_k^P`:
every `1`-query `P^{Σ_k^P[1]}` machine partitions inputs in `P` into a `Σ_k^P` branch and a
`Π_k^P` branch, and conversely. -/
theorem inPSigmaKBounded1_iff_pPartition (k : Nat) (L : Word → Bool) :
    InPSigmaKBounded k 1 L ↔ InPPartitionSigmaPi k L := by
  constructor
  · rintro ⟨A, hA, M, hM⟩
    cases M with
    | skip m0 =>
        cases m0 with
        | halt p =>
            have hp : InP L := ⟨p, hM⟩
            exact ⟨fun _ => true, L, fun _ => false, inP_const true,
              inP_subset_inSigmaP hp, inPiP_const k false, fun x => by simp⟩
    | query qgen onF onT =>
        cases onF with
        | halt pF =>
            cases onT with
            | halt pT =>
                -- Partition: `sel x = !(wordToBool (pF.run x) && !wordToBool (pT.run x))`
                -- i.e. `sel x = false` strictly on the `neg` branch (`pF = true, pT = false`)!
                let bF : Word → Bool := fun x => wordToBool (pF.run x)
                let bT : Word → Bool := fun x => wordToBool (pT.run x)
                let sel : Word → Bool := fun x => !(bF x && !bT x)
                let S : Word → Bool := fun x => (bF x && bT x) || (!bF x && bT x && A (qgen.run x))
                let T : Word → Bool := fun x => !A (qgen.run x)
                have hbF : InP bF := ⟨pF, fun _ => rfl⟩
                have hbT : InP bT := ⟨pT, fun _ => rfl⟩
                have hsel : InP sel := inP_not (inP_and hbF (inP_not hbT))
                have hAq : InSigmaP k (fun x => A (qgen.run x)) :=
                  inSigmaP_of_polyReduces hA ⟨qgen, fun _ => rfl⟩
                have hS : InSigmaP k S :=
                  inSigmaP_or (inP_subset_inSigmaP (inP_and hbF hbT))
                    (inSigmaP_and (inP_subset_inSigmaP (inP_and (inP_not hbF) hbT)) hAq)
                have hT : InPiP k T := (inPiP_compl_iff k _).mpr hAq
                refine ⟨sel, S, T, hsel, hS, hT, fun x => ?_⟩
                have hx := hM x
                simp only [AdaptiveQueryProg.eval] at hx
                rw [← hx]
                simp only [sel, S, T, bF, bT]
                cases wordToBool (pF.run x) <;> cases wordToBool (pT.run x) <;>
                  cases A (qgen.run x) <;> rfl
  · rintro ⟨sel, S, T, ⟨pSel, hpSel⟩, hS, hT, hspec⟩
    -- Combine `S` and `!T` (both in `Σ_k^P`) into one tagged oracle `A ∈ Σ_k^P`!
    let A : Word → Bool := taggedUnion [S, fun x => !T x]
    have hA : InSigmaP k A := inSigmaP_taggedUnion [S, fun x => !T x] fun B hB => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl
      · exact hS
      · exact hT
    let qgen : PolyWordProg :=
      PolyWordProg.iteBit pSel
        ((PolyWordProg.const []).pairW PolyWordProg.id)
        ((PolyWordProg.const [false]).pairW PolyWordProg.id)
    refine ⟨A, hA, .query qgen (.halt pSel.notBit) (.halt pSel), fun x => ?_⟩
    rw [hspec x]
    simp only [AdaptiveQueryProg.eval, qgen, PolyWordProg.run_iteBit, hpSel x,
      PolyWordProg.run_notBit, wordToBool_boolToWord]
    cases hsel : sel x
    · simp only [Bool.false_eq_true, ↓reduceIte, PolyWordProg.run_pairW, PolyWordProg.run_const,
        PolyWordProg.run_id, A, taggedUnion, fstWord_pairWord, sndWord_pairWord,
        List.length_cons, List.length_nil, Nat.zero_add]
      have hget : ([S, fun x => !T x] : List (Word → Bool)).getD 1 (fun _ => false) = fun x => !T x := rfl
      rw [hget]
      dsimp only
      by_cases hTx : T x = true <;> simp [hTx]
    · simp only [↓reduceIte, PolyWordProg.run_pairW, PolyWordProg.run_const,
        PolyWordProg.run_id, A, taggedUnion, fstWord_pairWord, sndWord_pairWord,
        List.length_nil]
      have hget : ([S, fun x => !T x] : List (Word → Bool)).getD 0 (fun _ => false) = S := rfl
      rw [hget]
      by_cases hSx : S x = true <;> simp [hSx]

/-- **Complete Structural Lattice Theorem (`hhh98_structural_lattice`):**
For every level `k ≥ 1`:
1. `Σ_k^P ∪ Π_k^P ⊆ P^{Σ_k^P[1]} = P^{Σ_k^P[1]}_{||} = Σ_k^P ⊕_P Π_k^P`;
2. `P^{Σ_k^P[1]} ⊆ P^{Σ_k^P[2]}_{||} ⊆ P^{Σ_k^P[2]} ⊆ Δ_{k+1}^P ⊆ Σ_{k+1}^P ∩ Π_{k+1}^P`;
3. `DIFF_2(Σ_k^P) ⊆ P^{Σ_k^P[2]}_{||}`. -/
theorem hhh98_structural_lattice {k : Nat} (hk : 1 ≤ k) :
    (∀ L : Word → Bool, (InSigmaP k L ∨ InPiP k L) → InPSigmaKBounded k 1 L) ∧
    (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPSigmaKParallel k 1 L) ∧
    (∀ L : Word → Bool, InPSigmaKBounded k 1 L ↔ InPPartitionSigmaPi k L) ∧
    (∀ L : Word → Bool, InPSigmaKBounded k 1 L → InPSigmaKParallel k 2 L) ∧
    (∀ L : Word → Bool, InDiffHier k 2 L → InPSigmaKParallel k 2 L) ∧
    (∀ L : Word → Bool, InPSigmaKParallel k 2 L → InPSigmaKBounded k 2 L) ∧
    (∀ L : Word → Bool, InPSigmaKBounded k 2 L → InDeltaP (k + 1) L) ∧
    (∀ L : Word → Bool, InDeltaP (k + 1) L → InSigmaP (k + 1) L ∧ InPiP (k + 1) L) :=
  ⟨fun _ h => h.elim inSigmaP_subset_pSigmaKBounded1 inPiP_subset_pSigmaKBounded1,
   inPSigmaKBounded1_iff_parallel1 k,
   inPSigmaKBounded1_iff_pPartition k,
   fun _ => inPSigmaKBounded1_subset_parallel2,
   fun _ => inDiffHier_subset_parallel,
   fun _ => inPSigmaKParallel_subset_bounded,
   fun _ => inPSigmaKBounded_subset_deltaP,
   fun _ => inDeltaP_succ_subset_sigmaP_inter_piP hk⟩

end PNP.HHH98
