/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chang–Kadin (1996) Foundation: Clocked Word/Oracle Model and Polynomial-Time Hierarchy

This module establishes the concrete clocked syntactic word/oracle machine model (`WordProg`),
polynomial-time functions (`PolyFn`), and the Polynomial-Time Hierarchy (`PH`) supporting the
formalization of Richard Chang and Jim Kadin, *"The Boolean Hierarchy and the Polynomial
Hierarchy: A Closer Connection"*, *SIAM Journal on Computing* **25**(2):340–354 (1996),
`doi:10.1137/s0097539790178069`.

## Contents

1. **Binary Words, Pairing, Fixed-Arity Tuples, and Polynomial Bounds (Section 1):**
   Self-delimiting `unary`/`pairWord`/`unpairWord`, fixed-arity tuple codecs
   `encodeTuple`/`decodeTuple`, binary natural codecs `natToBits`/`bitsToNat`, and monotone
   univariate polynomial bounds `PolyBound` (`c * (n + 1) ^ d`) closed under addition,
   multiplication, scaling, and composition.
2. **Concrete Step-Charged Syntactic Word and Oracle Programs (`WordProg`, Section 2):**
   Factored 8-constructor syntactic program algebra (`var`, `constW`, `unOp`, `binOp`, `iteW`,
   `letW`, `oracleQuery`, `runCode`) with linear fuel threading (`evalWP`), bijective Gödel
   numbering (`encodeWP`/`decodeWP`), fuel monotonicity (`evalWP_fuel_add`, `evalWP_fuel_mono`),
   exact output-length and query-count bounds (`evalWP_bounds`), oracle-free invariance
   (`evalWP_oracleFree`), scope sanitization (`WordProg.sanitize`, `evalWP_closedAt`), and
   verified `PolyFn` combinators including bounded universal simulation (`polyFn_runCode`).
3. **Complexity Classes `P`, `NP`, `co-NP`, `NP/poly`, `PH`, and Oracle Classes (Section 3):**
   Defines `InP`, `PolyManyOneRed`, `ExistsOp`, `ForallOp`, `CoClass`, `InSigmaP m`, `InPiP m`,
   `InNP`, `InCoNP`, `InPH`, `InNPPoly`, `InPOracle C`, `InPBoundedQuery C q`, and `InDeltaP m`,
   and proves `ClosedBoolClass` closure for `InP`, `InSigmaP m`, and `InPiP m`, existential
   idempotence (`existsOp_idempotent`), and hierarchy monotonicity (`inSigmaP_mono`, `inPiP_mono`).

## Scope Notes

- All complexity classes (`InP`, `InNP`, `InSigmaP`, `InPiP`, `InPH`, `InPOracle`,
  `InPBoundedQuery`, `InDeltaP`) are defined natively over the concrete step- and bit-charged
  syntactic program model `WordProg`. Equivalence with multitape Turing machines is not
  mechanized here.
- All proofs use only Lean's standard logical foundation (no custom axioms).
-/

set_option autoImplicit false

namespace PNP.CK96

/-! ## Section 1: Binary Words, Pairing, Fixed-Arity Tuples, and Polynomial Bounds -/

/-- Binary word over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- Decision language over binary words. -/
abbrev Lang : Type := Word → Bool

/-- Complexity class as a predicate on binary decision languages. -/
abbrev CompClass : Type := Lang → Prop

/-- Pointwise complement of a language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Pointwise intersection of two languages. -/
def interLang (A B : Lang) : Lang := fun x => A x && B x

/-- Pointwise union of two languages. -/
def unionLang (A B : Lang) : Lang := fun x => A x || B x

/-- Pointwise set difference `A \ B = A ∩ co-B`. -/
def diffLang (A B : Lang) : Lang := fun x => A x && !B x

/-- Constant-false (empty) language. -/
def constFalseLang : Lang := fun _ => false

/-- Constant-true (universal) language. -/
def constTrueLang : Lang := fun _ => true

/-- Double complementation is the identity on languages. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x; simp [complLang]

/-- Leading bit of a binary word, defaulting to `false` on `[]`. -/
def headBool (w : Word) : Bool := w.headD false

/-- `headBool` of a cons cell returns its leading bit. -/
@[simp] theorem headBool_cons (b : Bool) (w : Word) : headBool (b :: w) = b := rfl

/-- `headBool` of the empty word is `false`. -/
@[simp] theorem headBool_nil : headBool [] = false := rfl

/-- Self-delimiting unary encoding of `n`: `n` `true` bits followed by `false`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Exact length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

/-- Parse a leading `unary n` prefix, returning `some (n, rest)` when valid. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- Round-trip law: `parseUnary (unary n ++ rest) = some (n, rest)`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [unary, List.replicate_succ, List.cons_append, parseUnary]
      rw [show List.replicate k true ++ [false] ++ rest = unary k ++ rest from rfl, ih]; rfl

/-- Soundness of `parseUnary`: any word parsing to `some (n, rest)` equals `unary n ++ rest`. -/
theorem parseUnary_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
      cases b with
      | false => simp [parseUnary] at h; rcases h with ⟨rfl, rfl⟩; rfl
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨m, r⟩, hm, hmk⟩
          cases hmk
          have := ih hm
          simp [unary, List.replicate_succ, this]

/-- Self-delimiting pairing `unary u.length ++ u ++ v`. -/
def pairWord (u v : Word) : Word := unary u.length ++ u ++ v

/-- Exact bit-length of `pairWord u v` is `2 * u.length + 1 + v.length`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + 1 + v.length := by
  simp [pairWord, unary]; omega

/-- Partial inverse of `pairWord`. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  match parseUnary xs with
  | none => none
  | some (n, rest) =>
      if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- Round-trip law: `unpairWord (pairWord u v) = some (u, v)`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) : unpairWord (pairWord u v) = some (u, v) := by
  simp [pairWord, List.append_assoc, unpairWord, parseUnary_append]

/-- Soundness of `unpairWord`: `unpairWord xs = some (u, v)` implies `xs = pairWord u v`. -/
theorem unpairWord_sound {xs u v : Word} (h : unpairWord xs = some (u, v)) :
    xs = pairWord u v := by
  unfold unpairWord at h
  cases hp : parseUnary xs with
  | none => simp [hp] at h
  | some p =>
      rcases p with ⟨n, rest⟩
      simp only [hp] at h
      by_cases hle : n ≤ rest.length
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hlen : (rest.take n).length = n := by simp [hle]
        have hs := parseUnary_sound hp
        rw [hs, pairWord, hlen, List.append_assoc, List.take_append_drop]
      · simp [hle] at h

/-- First projection of a self-delimiting word pair, defaulting to `[]`. -/
def fstWord (xs : Word) : Word := (unpairWord xs).elim [] Prod.fst

/-- Second projection of a self-delimiting word pair, defaulting to `[]`. -/
def sndWord (xs : Word) : Word := (unpairWord xs).elim [] Prod.snd

/-- First projection of `pairWord u v` is `u`. -/
@[simp] theorem fstWord_pairWord (u v : Word) : fstWord (pairWord u v) = u := by simp [fstWord]

/-- Second projection of `pairWord u v` is `v`. -/
@[simp] theorem sndWord_pairWord (u v : Word) : sndWord (pairWord u v) = v := by simp [sndWord]

/-- Length of `fstWord xs` is at most `xs.length`. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord
  cases hu : unpairWord xs with
  | none => simp
  | some p =>
      have hs := unpairWord_sound hu
      rw [hs, pairWord_length]; simp; omega

/-- Length of `sndWord xs` is at most `xs.length`. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord
  cases hu : unpairWord xs with
  | none => simp
  | some p =>
      have hs := unpairWord_sound hu
      rw [hs, pairWord_length]; simp

/-- Injectivity of `pairWord`. -/
theorem pairWord_inj {u₁ v₁ u₂ v₂ : Word} (h : pairWord u₁ v₁ = pairWord u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have h1 := congrArg fstWord h
  have h2 := congrArg sndWord h
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- Encode a list of words as right-nested `pairWord` cells terminated by `[]`. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Encoding of `[]` is `[]`. -/
@[simp] theorem encodeWordList_nil : encodeWordList [] = [] := rfl

/-- Encoding of `w :: ws` is `pairWord w (encodeWordList ws)`. -/
@[simp] theorem encodeWordList_cons (w : Word) (ws : List Word) :
    encodeWordList (w :: ws) = pairWord w (encodeWordList ws) := rfl

/-- Extract the `idx`-th word from a right-nested `pairWord` list (`[]` if out of range). -/
def nthWordVal : Nat → Word → Word
  | 0, xs => fstWord xs
  | i + 1, xs => nthWordVal i (sndWord xs)

/-- `nthWordVal` never exceeds the input word's length. -/
theorem nthWordVal_length_le : ∀ (i : Nat) (xs : Word), (nthWordVal i xs).length ≤ xs.length
  | 0, xs => fstWord_length_le xs
  | i + 1, xs => le_trans (nthWordVal_length_le i (sndWord xs)) (sndWord_length_le xs)

/-- `nthWordVal` recovers the `i`-th element of `encodeWordList ws` for `i < ws.length`. -/
theorem nthWordVal_encodeWordList :
    ∀ (ws : List Word) (i : Nat) (h : i < ws.length), nthWordVal i (encodeWordList ws) = ws[i]'h
  | [], _, h => by cases h
  | w :: _, 0, _ => by simp [nthWordVal, encodeWordList]
  | _ :: ws, i + 1, h => by
      simp only [nthWordVal, encodeWordList, sndWord_pairWord]
      exact nthWordVal_encodeWordList ws i (by simp at h; omega)

/-- Encode a fixed-arity `Fin k → Word` tuple as `encodeWordList (List.ofFn t)`. -/
def encodeTuple {k : Nat} (t : Fin k → Word) : Word :=
  encodeWordList (List.ofFn t)

/-- Decode a fixed-arity `Fin k → Word` tuple from an encoded word using `nthWordVal`. -/
def decodeTuple (k : Nat) (w : Word) : Fin k → Word :=
  fun i => nthWordVal i.1 w

/-- Round-trip law: `decodeTuple k (encodeTuple t) = t`. -/
@[simp] theorem decodeTuple_encodeTuple {k : Nat} (t : Fin k → Word) :
    decodeTuple k (encodeTuple t) = t := by
  funext i
  simp only [decodeTuple, encodeTuple]
  have hi : i.1 < (List.ofFn t).length := by simp
  rw [nthWordVal_encodeWordList (List.ofFn t) i.1 hi]
  simp

/-- Every coordinate of `decodeTuple k w` has length at most `w.length`. -/
theorem decodeTuple_length_le (k : Nat) (w : Word) (i : Fin k) :
    (decodeTuple k w i).length ≤ w.length :=
  nthWordVal_length_le i.1 w

/-- Bit-length bound for `encodeWordList ws` when every element has length at most `M`. -/
theorem encodeWordList_length_le (ws : List Word) (M : Nat) (hM : ∀ w ∈ ws, w.length ≤ M) :
    (encodeWordList ws).length ≤ ws.length * (2 * M + 1) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      simp only [encodeWordList, pairWord_length, List.length_cons]
      have hw : w.length ≤ M := hM w (by simp)
      have hws : (encodeWordList ws).length ≤ ws.length * (2 * M + 1) :=
        ih (fun u hu => hM u (by simp [hu]))
      nlinarith

/-- Bit-length bound for `encodeTuple t` when every coordinate has length at most `M`. -/
theorem encodeTuple_length_le {k : Nat} (t : Fin k → Word) (M : Nat)
    (hM : ∀ i : Fin k, (t i).length ≤ M) :
    (encodeTuple t).length ≤ k * (2 * M + 1) := by
  unfold encodeTuple
  have h := encodeWordList_length_le (List.ofFn t) M (by
    intro w hw; rw [List.mem_ofFn] at hw; rcases hw with ⟨i, rfl⟩; exact hM i)
  simpa using h

/-- LSB-first binary decoding of a word into a natural number. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- LSB-first binary encoding of a natural number (`0 ↦ []`). -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)
termination_by n => n

/-- Round-trip law: `bitsToNat (natToBits n) = n`. -/
@[simp] theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits, bitsToNat]
      | succ m =>
          rw [natToBits, bitsToNat,
            ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))]
          rcases Nat.mod_two_eq_zero_or_one (m + 1) with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega

/-- Linear length bound `(natToBits n).length ≤ n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits]
      | succ m =>
          rw [natToBits, List.length_cons]
          have := ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))
          omega

/-- Monotone univariate polynomial bound `eval n = c * (n + 1) ^ d`. -/
structure PolyBound where
  -- Nonnegative leading coefficient.
  c : Nat
  -- Polynomial degree exponent.
  d : Nat
  deriving DecidableEq, Repr

/-- Evaluate `PolyBound` at `n` as `p.c * (n + 1) ^ p.d`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat := p.c * (n + 1) ^ p.d

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear upper bound `1 * (n + 1) ^ 1`. -/
def PolyBound.linear : PolyBound := ⟨1, 1⟩

/-- Pointwise sum upper bound of two polynomials. -/
def PolyBound.add (p q : PolyBound) : PolyBound := ⟨p.c + q.c, max p.d q.d⟩

/-- Pointwise product of two polynomials. -/
def PolyBound.mul (p q : PolyBound) : PolyBound := ⟨p.c * q.c, p.d + q.d⟩

/-- Composition upper bound dominating `p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound := ⟨p.c * (q.c + 1) ^ p.d, p.d * q.d⟩

/-- Scalar multiple of a polynomial bound. -/
def PolyBound.scale (a : Nat) (p : PolyBound) : PolyBound := ⟨a * p.c, p.d⟩

/-- Constant polynomial evaluates to `c`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.eval, PolyBound.const]

/-- Linear polynomial evaluates to `n + 1`. -/
@[simp] theorem PolyBound.eval_linear (n : Nat) : PolyBound.linear.eval n = n + 1 := by
  simp [PolyBound.eval, PolyBound.linear]

/-- `PolyBound.eval` is monotone in its input `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {n m : Nat} (h : n ≤ m) :
    p.eval n ≤ p.eval m :=
  Nat.mul_le_mul_left p.c (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.d)

/-- `PolyBound.add` dominates the pointwise sum `p.eval n + q.eval n`. -/
theorem PolyBound.eval_add_le (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  simp only [PolyBound.eval, PolyBound.add, Nat.add_mul]
  have h1 : (n + 1) ^ p.d ≤ (n + 1) ^ max p.d q.d :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left p.d q.d)
  have h2 : (n + 1) ^ q.d ≤ (n + 1) ^ max p.d q.d :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right p.d q.d)
  exact Nat.add_le_add (Nat.mul_le_mul_left p.c h1) (Nat.mul_le_mul_left q.c h2)

/-- `PolyBound.mul` equals the pointwise product `p.eval n * q.eval n`. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  simp only [PolyBound.eval, PolyBound.mul, Nat.pow_add]; ring

/-- `PolyBound.scale` equals `a * p.eval n`. -/
theorem PolyBound.eval_scale (a : Nat) (p : PolyBound) (n : Nat) :
    (p.scale a).eval n = a * p.eval n := by
  simp only [PolyBound.eval, PolyBound.scale]; ring

/-- `PolyBound.comp` dominates `p.eval (q.eval n)`. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  simp only [PolyBound.eval, PolyBound.comp]
  have hpow : 1 ≤ (n + 1) ^ q.d := Nat.one_le_pow q.d (n + 1) (Nat.succ_pos n)
  have h1 : q.c * (n + 1) ^ q.d + 1 ≤ (q.c + 1) * (n + 1) ^ q.d := by nlinarith
  have h2 : (q.c * (n + 1) ^ q.d + 1) ^ p.d ≤ ((q.c + 1) * (n + 1) ^ q.d) ^ p.d :=
    Nat.pow_le_pow_left h1 p.d
  rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm q.d p.d] at h2
  calc p.c * (q.c * (n + 1) ^ q.d + 1) ^ p.d
      ≤ p.c * ((q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d)) := Nat.mul_le_mul_left p.c h2
    _ = p.c * (q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d) := by ring

/-- Left summand is dominated by `p.add q`. -/
theorem PolyBound.le_add_left (p q : PolyBound) (n : Nat) : p.eval n ≤ (p.add q).eval n :=
  le_trans (Nat.le_add_right _ _) (p.eval_add_le q n)

/-- Right summand is dominated by `p.add q`. -/
theorem PolyBound.le_add_right (p q : PolyBound) (n : Nat) : q.eval n ≤ (p.add q).eval n :=
  le_trans (Nat.le_add_left _ _) (p.eval_add_le q n)

/-! ## Section 2: Concrete Step-Charged Syntactic Word and Oracle Programs (`WordProg`) -/

/-- Unary primitive operations on binary words. -/
inductive UnaryOp : Type where
  -- Prepend a single bit `b`.
  | consBit (b : Bool)
  -- Extract leading bit (`[]` on `[]`).
  | headBit
  -- Tail of a word.
  | tailW
  -- Emptiness predicate `[v.isEmpty]`.
  | isNil
  -- First projection of a self-delimiting pair.
  | fstW
  -- Second projection of a self-delimiting pair.
  | sndW
  -- Unary length word `List.replicate v.length false`.
  | unaryLen
  deriving DecidableEq, Repr

/-- Semantics of unary word primitives. -/
def evalUnaryOp : UnaryOp → Word → Word
  | .consBit b, v => b :: v
  | .headBit, [] => []
  | .headBit, b :: _ => [b]
  | .tailW, v => v.tail
  | .isNil, v => [v.isEmpty]
  | .fstW, v => fstWord v
  | .sndW, v => sndWord v
  | .unaryLen, v => List.replicate v.length false

/-- Extra fuel cost charged by a unary primitive. -/
def unaryOpExtraCost : UnaryOp → Word → Nat
  | .unaryLen, v => v.length + 1
  | _, _ => 0

/-- Output length of any unary primitive satisfies `(evalUnaryOp op v).length ≤ v.length + cost + 1`. -/
theorem evalUnaryOp_length_le (op : UnaryOp) (v : Word) :
    (evalUnaryOp op v).length ≤ v.length + unaryOpExtraCost op v + 1 := by
  cases op with
  | consBit _ => simp [evalUnaryOp, unaryOpExtraCost]
  | headBit => cases v <;> simp [evalUnaryOp, unaryOpExtraCost]
  | tailW =>
      cases v with
      | nil => simp [evalUnaryOp, unaryOpExtraCost]
      | cons _ _ => simp [evalUnaryOp, unaryOpExtraCost]; omega
  | isNil => simp [evalUnaryOp, unaryOpExtraCost]
  | fstW => have := fstWord_length_le v; simp [evalUnaryOp, unaryOpExtraCost]; omega
  | sndW => have := sndWord_length_le v; simp [evalUnaryOp, unaryOpExtraCost]; omega
  | unaryLen => simp [evalUnaryOp, unaryOpExtraCost]; omega

/-- Binary primitive operations on binary words. -/
inductive BinOp : Type where
  -- Self-delimiting pair `pairWord v₁ v₂`.
  | pairW
  -- Word concatenation `v₁ ++ v₂`.
  | appendW
  -- Equality test `[v₁ == v₂]`.
  | eqWord
  -- Unary product `List.replicate (v₁.length * v₂.length) false`.
  | unaryMul
  -- Prefix `v₂.take v₁.length`.
  | takeLen
  -- Suffix `v₂.drop v₁.length`.
  | dropLen
  -- Extract `v₁.length`-th word from a right-nested pair list `v₂`.
  | nthWord
  deriving DecidableEq, Repr

/-- Semantics of binary word primitives. -/
def evalBinOp : BinOp → Word → Word → Word
  | .pairW, v₁, v₂ => pairWord v₁ v₂
  | .appendW, v₁, v₂ => v₁ ++ v₂
  | .eqWord, v₁, v₂ => [v₁ == v₂]
  | .unaryMul, v₁, v₂ => List.replicate (v₁.length * v₂.length) false
  | .takeLen, v₁, v₂ => v₂.take v₁.length
  | .dropLen, v₁, v₂ => v₂.drop v₁.length
  | .nthWord, v₁, v₂ => nthWordVal v₁.length v₂

/-- Extra fuel cost charged by a binary primitive. -/
def binOpExtraCost : BinOp → Word → Word → Nat
  | .pairW, v₁, v₂ => (pairWord v₁ v₂).length + 1
  | .appendW, v₁, v₂ => (v₁ ++ v₂).length + 1
  | .unaryMul, v₁, v₂ => v₁.length * v₂.length + 1
  | _, _, _ => 0

/-- Output length of any binary primitive is bounded by `v₂.length + binOpExtraCost op v₁ v₂ + 1`. -/
theorem evalBinOp_length_le (op : BinOp) (v₁ v₂ : Word) :
    (evalBinOp op v₁ v₂).length ≤ v₂.length + binOpExtraCost op v₁ v₂ + 1 := by
  cases op with
  | pairW => simp [evalBinOp, binOpExtraCost]; omega
  | appendW => simp [evalBinOp, binOpExtraCost]; omega
  | eqWord => simp [evalBinOp, binOpExtraCost]
  | unaryMul => simp [evalBinOp, binOpExtraCost]; omega
  | takeLen => simp [evalBinOp, binOpExtraCost]
  | dropLen => simp [evalBinOp, binOpExtraCost]; omega
  | nthWord => have := nthWordVal_length_le v₁.length v₂; simp [evalBinOp, binOpExtraCost]; omega

/-- Encode `UnaryOp` injectively into `Nat`. -/
def encodeUnaryOp : UnaryOp → Nat
  | .consBit false => 0
  | .consBit true => 1
  | .headBit => 2
  | .tailW => 3
  | .isNil => 4
  | .fstW => 5
  | .sndW => 6
  | .unaryLen => 7

/-- Decode `UnaryOp` from `Nat`. -/
def decodeUnaryOp : Nat → Option UnaryOp
  | 0 => some (.consBit false)
  | 1 => some (.consBit true)
  | 2 => some .headBit
  | 3 => some .tailW
  | 4 => some .isNil
  | 5 => some .fstW
  | 6 => some .sndW
  | 7 => some .unaryLen
  | _ => none

/-- Round-trip law for `UnaryOp` coding. -/
@[simp] theorem decodeUnaryOp_encodeUnaryOp (op : UnaryOp) :
    decodeUnaryOp (encodeUnaryOp op) = some op := by
  cases op with
  | consBit b => cases b <;> rfl
  | _ => rfl

/-- Encode `BinOp` injectively into `Nat`. -/
def encodeBinOp : BinOp → Nat
  | .pairW => 0
  | .appendW => 1
  | .eqWord => 2
  | .unaryMul => 3
  | .takeLen => 4
  | .dropLen => 5
  | .nthWord => 6

/-- Decode `BinOp` from `Nat`. -/
def decodeBinOp : Nat → Option BinOp
  | 0 => some .pairW
  | 1 => some .appendW
  | 2 => some .eqWord
  | 3 => some .unaryMul
  | 4 => some .takeLen
  | 5 => some .dropLen
  | 6 => some .nthWord
  | _ => none

/-- Round-trip law for `BinOp` coding. -/
@[simp] theorem decodeBinOp_encodeBinOp (op : BinOp) :
    decodeBinOp (encodeBinOp op) = some op := by
  cases op <;> rfl

/-- Factored 8-constructor syntactic algebra of deterministic word/oracle programs with bounded
universal simulation (`runCode`). Environments are de Bruijn stacks `env : List Word`. -/
inductive WordProg : Type where
  -- De Bruijn environment variable lookup (`env.getD idx []`).
  | var (idx : Nat)
  -- Constant binary word literal.
  | constW (w : Word)
  -- Unary word primitive applied to `e`.
  | unOp (op : UnaryOp) (e : WordProg)
  -- Binary word primitive applied to `e₁` and `e₂`.
  | binOp (op : BinOp) (e₁ e₂ : WordProg)
  -- Conditional branch on `headBool` of `cond`.
  | iteW (cond t f : WordProg)
  -- Local binding pushing the value of `e₁` onto the environment for `e₂`.
  | letW (e₁ e₂ : WordProg)
  -- Single adaptive query to the ambient oracle `O`, returning `[O v]`.
  | oracleQuery (e : WordProg)
  -- Bounded oracle-free universal simulation of encoded program `codeP` on `inP` for `|fuelP|`
  -- steps, returning `[true]` iff simulation halts with `headBool = true`.
  | runCode (codeP inP fuelP : WordProg)
  deriving DecidableEq, Repr

/-- Syntactic predicate checking that a `WordProg` contains no `oracleQuery` nodes. -/
def WordProg.isOracleFree : WordProg → Bool
  | .var _ => true
  | .constW _ => true
  | .unOp _ e => e.isOracleFree
  | .binOp _ e₁ e₂ => e₁.isOracleFree && e₂.isOracleFree
  | .iteW c t f => c.isOracleFree && t.isOracleFree && f.isOracleFree
  | .letW e₁ e₂ => e₁.isOracleFree && e₂.isOracleFree
  | .oracleQuery _ => false
  | .runCode c i f => c.isOracleFree && i.isOracleFree && f.isOracleFree

/-- Bijective natural-number encoding of a binary word for program Gödel numbering. -/
def encodeWordNat : Word → Nat
  | [] => 0
  | b :: bs => Nat.pair (if b then 1 else 0) (encodeWordNat bs) + 1

/-- Fuel-bounded decoder inverting `encodeWordNat`. -/
def decodeWordNatAux : Nat → Nat → Word
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, n + 1 =>
      let p := Nat.unpair n
      (p.1 == 1) :: decodeWordNatAux fuel p.2

/-- Total inverse of `encodeWordNat`. -/
def decodeWordNat (n : Nat) : Word := decodeWordNatAux (n + 1) n

private theorem decodeWordNatAux_encodeWordNat :
    ∀ (w : Word) (fuel : Nat), encodeWordNat w < fuel → decodeWordNatAux fuel (encodeWordNat w) = w
  | [], _ + 1, _ => rfl
  | [], 0, h => by cases h
  | b :: bs, fuel + 1, h => by
      simp only [encodeWordNat, decodeWordNatAux, Nat.unpair_pair]
      have hle := Nat.right_le_pair (if b then 1 else 0) (encodeWordNat bs)
      simp only [encodeWordNat] at h
      rw [decodeWordNatAux_encodeWordNat bs fuel (by omega)]
      cases b <;> rfl

/-- Round-trip law: `decodeWordNat (encodeWordNat w) = w`. -/
@[simp] theorem decodeWordNat_encodeWordNat (w : Word) : decodeWordNat (encodeWordNat w) = w :=
  decodeWordNatAux_encodeWordNat w (encodeWordNat w + 1) (Nat.lt_succ_self _)

/-- Injectively encode a `WordProg` syntax tree as a natural number. -/
def encodeWPNat : WordProg → Nat
  | .var idx => Nat.pair 0 idx + 1
  | .constW w => Nat.pair 1 (encodeWordNat w) + 1
  | .unOp op e => Nat.pair 2 (Nat.pair (encodeUnaryOp op) (encodeWPNat e)) + 1
  | .binOp op e₁ e₂ =>
      Nat.pair 3 (Nat.pair (encodeBinOp op) (Nat.pair (encodeWPNat e₁) (encodeWPNat e₂))) + 1
  | .iteW c t f =>
      Nat.pair 4 (Nat.pair (encodeWPNat c) (Nat.pair (encodeWPNat t) (encodeWPNat f))) + 1
  | .letW e₁ e₂ => Nat.pair 5 (Nat.pair (encodeWPNat e₁) (encodeWPNat e₂)) + 1
  | .oracleQuery e => Nat.pair 6 (encodeWPNat e) + 1
  | .runCode c i f =>
      Nat.pair 7 (Nat.pair (encodeWPNat c) (Nat.pair (encodeWPNat i) (encodeWPNat f))) + 1

/-- Fuel-bounded decoder inverting `encodeWPNat`. -/
def decodeWPNatAux : Nat → Nat → Option WordProg
  | 0, _ => none
  | _ + 1, 0 => none
  | fuel + 1, n + 1 =>
      let p := Nat.unpair n
      match p.1 with
      | 0 => some (.var p.2)
      | 1 => some (.constW (decodeWordNat p.2))
      | 2 =>
          let q := Nat.unpair p.2
          do let op ← decodeUnaryOp q.1; let e ← decodeWPNatAux fuel q.2; pure (.unOp op e)
      | 3 =>
          let q := Nat.unpair p.2
          let r := Nat.unpair q.2
          do
            let op ← decodeBinOp q.1
            let e₁ ← decodeWPNatAux fuel r.1
            let e₂ ← decodeWPNatAux fuel r.2
            pure (.binOp op e₁ e₂)
      | 4 =>
          let q := Nat.unpair p.2
          let r := Nat.unpair q.2
          do
            let c ← decodeWPNatAux fuel q.1
            let t ← decodeWPNatAux fuel r.1
            let f ← decodeWPNatAux fuel r.2
            pure (.iteW c t f)
      | 5 =>
          let q := Nat.unpair p.2
          do let e₁ ← decodeWPNatAux fuel q.1; let e₂ ← decodeWPNatAux fuel q.2; pure (.letW e₁ e₂)
      | 6 => (decodeWPNatAux fuel p.2).map .oracleQuery
      | 7 =>
          let q := Nat.unpair p.2
          let r := Nat.unpair q.2
          do
            let c ← decodeWPNatAux fuel q.1
            let i ← decodeWPNatAux fuel r.1
            let f ← decodeWPNatAux fuel r.2
            pure (.runCode c i f)
      | _ => none

/-- Total inverse of `encodeWPNat`. -/
def decodeWPNat (n : Nat) : Option WordProg := decodeWPNatAux (n + 1) n

private theorem decodeWPNatAux_encodeWPNat :
    ∀ (p : WordProg) (fuel : Nat), encodeWPNat p < fuel → decodeWPNatAux fuel (encodeWPNat p) = some p
  | .var _, _ + 1, _ => by simp [encodeWPNat, decodeWPNatAux]
  | .var _, 0, h => by cases h
  | .constW _, _ + 1, _ => by simp [encodeWPNat, decodeWPNatAux]
  | .constW _, 0, h => by cases h
  | .unOp op e, fuel + 1, h => by
      simp only [encodeWPNat, decodeWPNatAux, Nat.unpair_pair, decodeUnaryOp_encodeUnaryOp]
      have h1 := Nat.right_le_pair (encodeUnaryOp op) (encodeWPNat e)
      have h2 := Nat.right_le_pair 2 (Nat.pair (encodeUnaryOp op) (encodeWPNat e))
      simp only [encodeWPNat] at h
      rw [decodeWPNatAux_encodeWPNat e fuel (by omega)]; rfl
  | .unOp _ _, 0, h => by cases h
  | .binOp op e₁ e₂, fuel + 1, h => by
      simp only [encodeWPNat, decodeWPNatAux, Nat.unpair_pair, decodeBinOp_encodeBinOp]
      have hR1 := Nat.left_le_pair (encodeWPNat e₁) (encodeWPNat e₂)
      have hR2 := Nat.right_le_pair (encodeWPNat e₁) (encodeWPNat e₂)
      have hR := Nat.right_le_pair (encodeBinOp op) (Nat.pair (encodeWPNat e₁) (encodeWPNat e₂))
      have h2 := Nat.right_le_pair 3
        (Nat.pair (encodeBinOp op) (Nat.pair (encodeWPNat e₁) (encodeWPNat e₂)))
      simp only [encodeWPNat] at h
      rw [decodeWPNatAux_encodeWPNat e₁ fuel (by omega),
          decodeWPNatAux_encodeWPNat e₂ fuel (by omega)]; rfl
  | .binOp _ _ _, 0, h => by cases h
  | .iteW c t f, fuel + 1, h => by
      simp only [encodeWPNat, decodeWPNatAux, Nat.unpair_pair]
      have hR1 := Nat.left_le_pair (encodeWPNat t) (encodeWPNat f)
      have hR2 := Nat.right_le_pair (encodeWPNat t) (encodeWPNat f)
      have hL := Nat.left_le_pair (encodeWPNat c) (Nat.pair (encodeWPNat t) (encodeWPNat f))
      have hR := Nat.right_le_pair (encodeWPNat c) (Nat.pair (encodeWPNat t) (encodeWPNat f))
      have h2 := Nat.right_le_pair 4
        (Nat.pair (encodeWPNat c) (Nat.pair (encodeWPNat t) (encodeWPNat f)))
      simp only [encodeWPNat] at h
      rw [decodeWPNatAux_encodeWPNat c fuel (by omega),
          decodeWPNatAux_encodeWPNat t fuel (by omega),
          decodeWPNatAux_encodeWPNat f fuel (by omega)]; rfl
  | .iteW _ _ _, 0, h => by cases h
  | .letW e₁ e₂, fuel + 1, h => by
      simp only [encodeWPNat, decodeWPNatAux, Nat.unpair_pair]
      have hL := Nat.left_le_pair (encodeWPNat e₁) (encodeWPNat e₂)
      have hR := Nat.right_le_pair (encodeWPNat e₁) (encodeWPNat e₂)
      have h2 := Nat.right_le_pair 5 (Nat.pair (encodeWPNat e₁) (encodeWPNat e₂))
      simp only [encodeWPNat] at h
      rw [decodeWPNatAux_encodeWPNat e₁ fuel (by omega),
          decodeWPNatAux_encodeWPNat e₂ fuel (by omega)]; rfl
  | .letW _ _, 0, h => by cases h
  | .oracleQuery e, fuel + 1, h => by
      simp only [encodeWPNat, decodeWPNatAux, Nat.unpair_pair]
      have h2 := Nat.right_le_pair 6 (encodeWPNat e)
      simp only [encodeWPNat] at h
      rw [decodeWPNatAux_encodeWPNat e fuel (by omega)]; rfl
  | .oracleQuery _, 0, h => by cases h
  | .runCode c i f, fuel + 1, h => by
      simp only [encodeWPNat, decodeWPNatAux, Nat.unpair_pair]
      have hR1 := Nat.left_le_pair (encodeWPNat i) (encodeWPNat f)
      have hR2 := Nat.right_le_pair (encodeWPNat i) (encodeWPNat f)
      have hL := Nat.left_le_pair (encodeWPNat c) (Nat.pair (encodeWPNat i) (encodeWPNat f))
      have hR := Nat.right_le_pair (encodeWPNat c) (Nat.pair (encodeWPNat i) (encodeWPNat f))
      have h2 := Nat.right_le_pair 7
        (Nat.pair (encodeWPNat c) (Nat.pair (encodeWPNat i) (encodeWPNat f)))
      simp only [encodeWPNat] at h
      rw [decodeWPNatAux_encodeWPNat c fuel (by omega),
          decodeWPNatAux_encodeWPNat i fuel (by omega),
          decodeWPNatAux_encodeWPNat f fuel (by omega)]; rfl
  | .runCode _ _ _, 0, h => by cases h

/-- Binary word Gödel encoding of a `WordProg`. -/
def encodeWP (p : WordProg) : Word := natToBits (encodeWPNat p)

/-- Binary word Gödel decoding inverting `encodeWP`. -/
def decodeWP (w : Word) : Option WordProg := decodeWPNat (bitsToNat w)

/-- Round-trip law: `decodeWP (encodeWP p) = some p`. -/
@[simp] theorem decodeWP_encodeWP (p : WordProg) : decodeWP (encodeWP p) = some p := by
  simp only [decodeWP, encodeWP, bitsToNat_natToBits, decodeWPNat]
  exact decodeWPNatAux_encodeWPNat p (encodeWPNat p + 1) (Nat.lt_succ_self _)

/-- Maximum bit-length among words currently stored in an environment stack. -/
def envMaxLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (envMaxLen ws)

/-- Every variable lookup in `env` has length at most `envMaxLen env`. -/
theorem getD_length_le_envMaxLen (env : List Word) (idx : Nat) :
    (env.getD idx []).length ≤ envMaxLen env := by
  induction env generalizing idx with
  | nil => simp [envMaxLen]
  | cons w ws ih =>
      cases idx with
      | zero => simp [envMaxLen]
      | succ i =>
          simp only [List.getD_cons_succ, envMaxLen]
          exact le_trans (ih i) (le_max_right _ _)

/-- Linear fuel-threaded evaluator `evalWP O fuel p env`, returning `(val, remFuel, queriesUsed)`.
Every evaluation step strictly decreases `fuel` and charges newly created output bits against
the fuel budget. -/
def evalWP (O : Lang) : Nat → WordProg → List Word → Option (Word × Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, .var idx, env => some (env.getD idx [], fuel, 0)
  | fuel + 1, .constW w, _ =>
      if w.length ≤ fuel then some (w, fuel - w.length, 0) else none
  | fuel + 1, .unOp op e, env =>
      match evalWP O fuel e env with
      | none => none
      | some (v, f1, q1) =>
          let cost := unaryOpExtraCost op v
          if cost ≤ f1 then some (evalUnaryOp op v, f1 - cost, q1) else none
  | fuel + 1, .binOp op e₁ e₂, env =>
      match evalWP O fuel e₁ env with
      | none => none
      | some (v₁, f1, q1) =>
          if _h1 : f1 ≤ fuel then
            match evalWP O f1 e₂ env with
            | none => none
            | some (v₂, f2, q2) =>
                let cost := binOpExtraCost op v₁ v₂
                if cost ≤ f2 then some (evalBinOp op v₁ v₂, f2 - cost, q1 + q2) else none
          else none
  | fuel + 1, .iteW c t f, env =>
      match evalWP O fuel c env with
      | none => none
      | some (vc, f1, q1) =>
          if _h1 : f1 ≤ fuel then
            match evalWP O f1 (if headBool vc then t else f) env with
            | none => none
            | some (v, f2, q2) => some (v, f2, q1 + q2)
          else none
  | fuel + 1, .letW e₁ e₂, env =>
      match evalWP O fuel e₁ env with
      | none => none
      | some (v₁, f1, q1) =>
          if _h1 : f1 ≤ fuel then
            match evalWP O f1 e₂ (v₁ :: env) with
            | none => none
            | some (v₂, f2, q2) => some (v₂, f2, q1 + q2)
          else none
  | fuel + 1, .oracleQuery e, env =>
      match evalWP O fuel e env with
      | none => none
      | some (v, f1, q1) => some ([O v], f1, q1 + 1)
  | fuel + 1, .runCode cP iP fP, env =>
      match evalWP O fuel cP env with
      | none => none
      | some (cVal, f1, q1) =>
          if _h1 : f1 ≤ fuel then
            match evalWP O f1 iP env with
            | none => none
            | some (iVal, f2, q2) =>
                if _h2 : f2 ≤ fuel then
                  match evalWP O f2 fP env with
                  | none => none
                  | some (fVal, f3, q3) =>
                      if _h3 : f3 ≤ fuel then
                        if _hc : fVal.length + 1 ≤ f3 then
                          let res : Bool :=
                            match decodeWP cVal with
                            | some inner =>
                                if inner.isOracleFree then
                                  match evalWP constFalseLang fVal.length inner [iVal] with
                                  | some (v, _, _) => headBool v
                                  | none => false
                                else false
                            | none => false
                          some ([res], f3 - (fVal.length + 1), q1 + q2 + q3)
                        else none
                      else none
                else none
          else none
termination_by fuel => fuel
decreasing_by all_goals (simp_wf; try omega)

/-- Semantic output of bounded oracle-free universal simulation `runCode`. -/
def runCodeVal (cVal iVal fVal : Word) : Bool :=
  match decodeWP cVal with
  | some inner =>
      if inner.isOracleFree then
        match evalWP constFalseLang fVal.length inner [iVal] with
        | some (v, _, _) => headBool v
        | none => false
      else false
  | none => false

/-- Fundamental invariants of `evalWP`: strict fuel decrease (`rem < fuel`), output length bound
(`v.length ≤ (fuel - rem) + envMaxLen env`), and query-count bound (`q ≤ fuel - rem`). -/
theorem evalWP_bounds (O : Lang) :
    ∀ (fuel : Nat) (p : WordProg) (env : List Word) {v : Word} {rem q : Nat},
      evalWP O fuel p env = some (v, rem, q) →
      rem < fuel ∧ v.length ≤ (fuel - rem) + envMaxLen env ∧ q ≤ fuel - rem := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      intro p env v rem q hev
      cases fuel with
      | zero => simp only [evalWP] at hev; cases hev
      | succ fuel =>
          cases p with
          | var idx =>
              simp only [evalWP, Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have := getD_length_le_envMaxLen env idx
              exact ⟨by omega, by omega, by omega⟩
          | constW w =>
              simp only [evalWP] at hev
              by_cases hle : w.length ≤ fuel
              · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                exact ⟨by omega, by omega, by omega⟩
              · simp [hle] at hev
          | unOp op e =>
              simp only [evalWP] at hev
              cases h1 : evalWP O fuel e env with
              | none => simp [h1] at hev
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  obtain ⟨hf1, hl1, hq1⟩ := ih fuel (Nat.lt_succ_self _) e env h1
                  simp only [h1] at hev
                  by_cases hc : unaryOpExtraCost op v1 ≤ f1
                  · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    have hlen := evalUnaryOp_length_le op v1
                    exact ⟨by omega, by omega, by omega⟩
                  · simp [hc] at hev
          | binOp op e₁ e₂ =>
              simp only [evalWP] at hev
              cases h1 : evalWP O fuel e₁ env with
              | none => simp [h1] at hev
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  obtain ⟨hf1, hl1, hq1⟩ := ih fuel (Nat.lt_succ_self _) e₁ env h1
                  have hle1 : f1 ≤ fuel := by omega
                  simp only [h1, hle1, ↓reduceDIte] at hev
                  cases h2 : evalWP O f1 e₂ env with
                  | none => simp [h2] at hev
                  | some r2 =>
                      rcases r2 with ⟨v2, f2, q2⟩
                      obtain ⟨hf2, hl2, hq2⟩ := ih f1 (by omega) e₂ env h2
                      simp only [h2] at hev
                      by_cases hc : binOpExtraCost op v1 v2 ≤ f2
                      · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl, rfl⟩
                        have hlen := evalBinOp_length_le op v1 v2
                        exact ⟨by omega, by omega, by omega⟩
                      · simp [hc] at hev
          | iteW c t f =>
              simp only [evalWP] at hev
              cases h1 : evalWP O fuel c env with
              | none => simp [h1] at hev
              | some r1 =>
                  rcases r1 with ⟨vc, f1, q1⟩
                  obtain ⟨hf1, _, hq1⟩ := ih fuel (Nat.lt_succ_self _) c env h1
                  have hle1 : f1 ≤ fuel := by omega
                  simp only [h1, hle1, ↓reduceDIte] at hev
                  cases h2 : evalWP O f1 (if headBool vc then t else f) env with
                  | none => simp [h2] at hev
                  | some r2 =>
                      rcases r2 with ⟨v2, f2, q2⟩
                      obtain ⟨hf2, hl2, hq2⟩ := ih f1 (by omega) _ env h2
                      simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl, rfl⟩
                      exact ⟨by omega, by omega, by omega⟩
          | letW e₁ e₂ =>
              simp only [evalWP] at hev
              cases h1 : evalWP O fuel e₁ env with
              | none => simp [h1] at hev
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  obtain ⟨hf1, hl1, hq1⟩ := ih fuel (Nat.lt_succ_self _) e₁ env h1
                  have hle1 : f1 ≤ fuel := by omega
                  simp only [h1, hle1, ↓reduceDIte] at hev
                  cases h2 : evalWP O f1 e₂ (v1 :: env) with
                  | none => simp [h2] at hev
                  | some r2 =>
                      rcases r2 with ⟨v2, f2, q2⟩
                      obtain ⟨hf2, hl2, hq2⟩ := ih f1 (by omega) e₂ (v1 :: env) h2
                      simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl, rfl⟩
                      have hmax : envMaxLen (v1 :: env) ≤ (fuel - f1) + envMaxLen env := by
                        simp only [envMaxLen]; exact max_le hl1 (Nat.le_add_left _ _)
                      exact ⟨by omega, by omega, by omega⟩
          | oracleQuery e =>
              simp only [evalWP] at hev
              cases h1 : evalWP O fuel e env with
              | none => simp [h1] at hev
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  obtain ⟨hf1, _, hq1⟩ := ih fuel (Nat.lt_succ_self _) e env h1
                  simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  exact ⟨by omega, by simp; omega, by omega⟩
          | runCode cP iP fP =>
              simp only [evalWP] at hev
              cases h1 : evalWP O fuel cP env with
              | none => simp [h1] at hev
              | some r1 =>
                  rcases r1 with ⟨cVal, f1, q1⟩
                  obtain ⟨hf1, _, hq1⟩ := ih fuel (Nat.lt_succ_self _) cP env h1
                  have hle1 : f1 ≤ fuel := by omega
                  simp only [h1, hle1, ↓reduceDIte] at hev
                  cases h2 : evalWP O f1 iP env with
                  | none => simp [h2] at hev
                  | some r2 =>
                      rcases r2 with ⟨iVal, f2, q2⟩
                      obtain ⟨hf2, _, hq2⟩ := ih f1 (by omega) iP env h2
                      have hle2 : f2 ≤ fuel := by omega
                      simp only [h2, hle2, ↓reduceDIte] at hev
                      cases h3 : evalWP O f2 fP env with
                      | none => simp [h3] at hev
                      | some r3 =>
                          rcases r3 with ⟨fVal, f3, q3⟩
                          obtain ⟨hf3, _, hq3⟩ := ih f2 (by omega) fP env h3
                          have hle3 : f3 ≤ fuel := by omega
                          simp only [h3, hle3, ↓reduceDIte] at hev
                          by_cases hc : fVal.length + 1 ≤ f3
                          · simp only [hc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨rfl, rfl, rfl⟩
                            exact ⟨by omega, by simp; omega, by omega⟩
                          · simp [hc] at hev

/-- Exact linear fuel-addition monotonicity: adding `Δ` fuel preserves output and query count
while shifting remaining fuel by `+ Δ`. -/
theorem evalWP_fuel_add (O : Lang) :
    ∀ (fuel : Nat) (p : WordProg) (env : List Word) {v : Word} {rem q : Nat} (Δ : Nat),
      evalWP O fuel p env = some (v, rem, q) →
      evalWP O (fuel + Δ) p env = some (v, rem + Δ, q) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      intro p env v rem q Δ hev
      cases fuel with
      | zero => simp only [evalWP] at hev; cases hev
      | succ fuel =>
          rw [show fuel + 1 + Δ = (fuel + Δ) + 1 by omega]
          cases p with
          | var idx =>
              simp only [evalWP, Option.some.injEq, Prod.mk.injEq] at hev ⊢
              rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
          | constW w =>
              simp only [evalWP] at hev ⊢
              by_cases hle : w.length ≤ fuel
              · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have hle' : w.length ≤ fuel + Δ := by omega
                simp only [hle', ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
                omega
              · simp [hle] at hev
          | unOp op e =>
              simp only [evalWP] at hev ⊢
              cases h1 : evalWP O fuel e env with
              | none => simp [h1] at hev
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  rw [ih fuel (Nat.lt_succ_self _) e env Δ h1]
                  simp only [h1] at hev
                  by_cases hc : unaryOpExtraCost op v1 ≤ f1
                  · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
                    rcases hev with ⟨rfl, rfl, rfl⟩
                    have hc' : unaryOpExtraCost op v1 ≤ f1 + Δ := by omega
                    simp only [hc', ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
                    omega
                  · simp [hc] at hev
          | binOp op e₁ e₂ =>
              simp only [evalWP] at hev ⊢
              cases h1 : evalWP O fuel e₁ env with
              | none => simp [h1] at hev
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  obtain ⟨hf1, _, _⟩ := evalWP_bounds O fuel e₁ env h1
                  have hle1 : f1 ≤ fuel := by omega
                  simp only [h1, hle1, ↓reduceDIte] at hev
                  cases h2 : evalWP O f1 e₂ env with
                  | none => simp [h2] at hev
                  | some r2 =>
                      rcases r2 with ⟨v2, f2, q2⟩
                      rw [ih fuel (Nat.lt_succ_self _) e₁ env Δ h1]
                      have hle1' : f1 + Δ ≤ fuel + Δ := by omega
                      simp only [hle1', ↓reduceDIte]
                      rw [ih f1 (by omega) e₂ env Δ h2]
                      simp only [h2] at hev
                      by_cases hc : binOpExtraCost op v1 v2 ≤ f2
                      · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hev
                        rcases hev with ⟨rfl, rfl, rfl⟩
                        have hc' : binOpExtraCost op v1 v2 ≤ f2 + Δ := by omega
                        simp only [hc', ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
                        omega
                      · simp [hc] at hev
          | iteW c t f =>
              simp only [evalWP] at hev ⊢
              cases h1 : evalWP O fuel c env with
              | none => simp [h1] at hev
              | some r1 =>
                  rcases r1 with ⟨vc, f1, q1⟩
                  obtain ⟨hf1, _, _⟩ := evalWP_bounds O fuel c env h1
                  have hle1 : f1 ≤ fuel := by omega
                  simp only [h1, hle1, ↓reduceDIte] at hev
                  cases h2 : evalWP O f1 (if headBool vc then t else f) env with
                  | none => simp [h2] at hev
                  | some r2 =>
                      rcases r2 with ⟨v2, f2, q2⟩
                      simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl, rfl⟩
                      rw [ih fuel (Nat.lt_succ_self _) c env Δ h1]
                      have hle1' : f1 + Δ ≤ fuel + Δ := by omega
                      simp only [hle1', ↓reduceDIte]
                      rw [ih f1 (by omega) _ env Δ h2]
          | letW e₁ e₂ =>
              simp only [evalWP] at hev ⊢
              cases h1 : evalWP O fuel e₁ env with
              | none => simp [h1] at hev
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  obtain ⟨hf1, _, _⟩ := evalWP_bounds O fuel e₁ env h1
                  have hle1 : f1 ≤ fuel := by omega
                  simp only [h1, hle1, ↓reduceDIte] at hev
                  cases h2 : evalWP O f1 e₂ (v1 :: env) with
                  | none => simp [h2] at hev
                  | some r2 =>
                      rcases r2 with ⟨v2, f2, q2⟩
                      simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev
                      rcases hev with ⟨rfl, rfl, rfl⟩
                      rw [ih fuel (Nat.lt_succ_self _) e₁ env Δ h1]
                      have hle1' : f1 + Δ ≤ fuel + Δ := by omega
                      simp only [hle1', ↓reduceDIte]
                      rw [ih f1 (by omega) e₂ (v1 :: env) Δ h2]
          | oracleQuery e =>
              simp only [evalWP] at hev ⊢
              cases h1 : evalWP O fuel e env with
              | none => simp [h1] at hev
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  simp only [h1, Option.some.injEq, Prod.mk.injEq] at hev
                  rcases hev with ⟨rfl, rfl, rfl⟩
                  rw [ih fuel (Nat.lt_succ_self _) e env Δ h1]
          | runCode cP iP fP =>
              simp only [evalWP] at hev ⊢
              cases h1 : evalWP O fuel cP env with
              | none => simp [h1] at hev
              | some r1 =>
                  rcases r1 with ⟨cVal, f1, q1⟩
                  obtain ⟨hf1, _, _⟩ := evalWP_bounds O fuel cP env h1
                  have hle1 : f1 ≤ fuel := by omega
                  simp only [h1, hle1, ↓reduceDIte] at hev
                  cases h2 : evalWP O f1 iP env with
                  | none => simp [h2] at hev
                  | some r2 =>
                      rcases r2 with ⟨iVal, f2, q2⟩
                      obtain ⟨hf2, _, _⟩ := evalWP_bounds O f1 iP env h2
                      have hle2 : f2 ≤ fuel := by omega
                      simp only [h2, hle2, ↓reduceDIte] at hev
                      cases h3 : evalWP O f2 fP env with
                      | none => simp [h3] at hev
                      | some r3 =>
                          rcases r3 with ⟨fVal, f3, q3⟩
                          obtain ⟨hf3, _, _⟩ := evalWP_bounds O f2 fP env h3
                          have hle3 : f3 ≤ fuel := by omega
                          simp only [h3, hle3, ↓reduceDIte] at hev
                          rw [ih fuel (Nat.lt_succ_self _) cP env Δ h1]
                          have hle1' : f1 + Δ ≤ fuel + Δ := by omega
                          simp only [hle1', ↓reduceDIte]
                          rw [ih f1 (by omega) iP env Δ h2]
                          have hle2' : f2 + Δ ≤ fuel + Δ := by omega
                          simp only [hle2', ↓reduceDIte]
                          rw [ih f2 (by omega) fP env Δ h3]
                          have hle3' : f3 + Δ ≤ fuel + Δ := by omega
                          simp only [hle3', ↓reduceDIte]
                          by_cases hc : fVal.length + 1 ≤ f3
                          · simp only [hc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hev
                            rcases hev with ⟨rfl, rfl, rfl⟩
                            have hc' : fVal.length + 1 ≤ f3 + Δ := by omega
                            simp only [hc', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq,
                              true_and, and_true]
                            omega
                          · simp [hc] at hev

/-- General fuel monotonicity: increasing `fuel` to any `fuel' ≥ fuel` preserves output and
query count. -/
theorem evalWP_fuel_mono {O : Lang} {fuel fuel' : Nat} {p : WordProg} {env : List Word}
    {v : Word} {rem q : Nat} (hle : fuel ≤ fuel') (hev : evalWP O fuel p env = some (v, rem, q)) :
    ∃ rem', evalWP O fuel' p env = some (v, rem', q) := by
  refine ⟨rem + (fuel' - fuel), ?_⟩
  have h := evalWP_fuel_add O fuel p env (fuel' - fuel) hev
  rwa [Nat.add_sub_of_le hle] at h

/-- Oracle-free programs produce identical results and `0` queries under any two oracles. -/
theorem evalWP_oracleFree (O₁ O₂ : Lang) :
    ∀ (fuel : Nat) (p : WordProg) (env : List Word),
      p.isOracleFree = true →
      evalWP O₁ fuel p env = evalWP O₂ fuel p env ∧
      ∀ {v rem q}, evalWP O₁ fuel p env = some (v, rem, q) → q = 0 := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      intro p env hof
      cases fuel with
      | zero => simp [evalWP]
      | succ fuel =>
          cases p with
          | var _ => simp [evalWP]
          | constW w =>
              refine ⟨by simp [evalWP], fun {v rem q} h => ?_⟩
              simp only [evalWP] at h
              by_cases hle : w.length ≤ fuel
              · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.2.symm
              · simp [hle] at h
          | unOp op e =>
              simp only [WordProg.isOracleFree] at hof
              obtain ⟨heq, hq0⟩ := ih fuel (Nat.lt_succ_self _) e env hof
              refine ⟨by simp only [evalWP, heq], fun {v rem q} h => ?_⟩
              simp only [evalWP, heq] at h
              cases h1 : evalWP O₂ fuel e env with
              | none => simp [h1] at h
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  simp only [h1] at h
                  by_cases hc : unaryOpExtraCost op v1 ≤ f1
                  · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    exact hq0 (by rw [heq, h1])
                  · simp [hc] at h
          | binOp op e₁ e₂ =>
              simp only [WordProg.isOracleFree, Bool.and_eq_true] at hof
              obtain ⟨heq1, hq1⟩ := ih fuel (Nat.lt_succ_self _) e₁ env hof.1
              have hEqMain : evalWP O₁ (fuel + 1) (.binOp op e₁ e₂) env =
                  evalWP O₂ (fuel + 1) (.binOp op e₁ e₂) env := by
                simp only [evalWP, heq1]
                cases h1 : evalWP O₂ fuel e₁ env with
                | none => rfl
                | some r1 =>
                    rcases r1 with ⟨v1, f1, q1⟩
                    by_cases hle1 : f1 ≤ fuel
                    · obtain ⟨heq2, _⟩ := ih f1 (by omega) e₂ env hof.2
                      simp only [hle1, ↓reduceDIte, heq2]
                    · simp [hle1]
              refine ⟨hEqMain, fun {v rem q} h => ?_⟩
              simp only [evalWP, heq1] at h
              cases h1 : evalWP O₂ fuel e₁ env with
              | none => simp [h1] at h
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  have hq10 := hq1 (by rw [heq1, h1])
                  simp only [h1] at h
                  by_cases hle1 : f1 ≤ fuel
                  · obtain ⟨heq2, hq2⟩ := ih f1 (by omega) e₂ env hof.2
                    simp only [hle1, ↓reduceDIte, heq2] at h
                    cases h2 : evalWP O₂ f1 e₂ env with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨v2, f2, q2⟩
                        have hq20 := hq2 (by rw [heq2, h2])
                        simp only [h2] at h
                        by_cases hc : binOpExtraCost op v1 v2 ≤ f2
                        · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                          omega
                        · simp [hc] at h
                  · simp [hle1] at h
          | iteW c t f =>
              simp only [WordProg.isOracleFree, Bool.and_eq_true] at hof
              obtain ⟨heq1, hq1⟩ := ih fuel (Nat.lt_succ_self _) c env hof.1.1
              have hEqMain : evalWP O₁ (fuel + 1) (.iteW c t f) env =
                  evalWP O₂ (fuel + 1) (.iteW c t f) env := by
                simp only [evalWP, heq1]
                cases h1 : evalWP O₂ fuel c env with
                | none => rfl
                | some r1 =>
                    rcases r1 with ⟨vc, f1, q1⟩
                    by_cases hle1 : f1 ≤ fuel
                    · have hof2 : (if headBool vc then t else f).isOracleFree = true := by
                        split_ifs <;> [exact hof.1.2; exact hof.2]
                      obtain ⟨heq2, _⟩ := ih f1 (by omega) _ env hof2
                      simp only [hle1, ↓reduceDIte, heq2]
                    · simp [hle1]
              refine ⟨hEqMain, fun {v rem q} h => ?_⟩
              simp only [evalWP, heq1] at h
              cases h1 : evalWP O₂ fuel c env with
              | none => simp [h1] at h
              | some r1 =>
                  rcases r1 with ⟨vc, f1, q1⟩
                  have hq10 := hq1 (by rw [heq1, h1])
                  simp only [h1] at h
                  by_cases hle1 : f1 ≤ fuel
                  · have hof2 : (if headBool vc then t else f).isOracleFree = true := by
                      split_ifs <;> [exact hof.1.2; exact hof.2]
                    obtain ⟨heq2, hq2⟩ := ih f1 (by omega) _ env hof2
                    simp only [hle1, ↓reduceDIte, heq2] at h
                    cases h2 : evalWP O₂ f1 (if headBool vc then t else f) env with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨v2, f2, q2⟩
                        have hq20 := hq2 (by rw [heq2, h2])
                        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                        omega
                  · simp [hle1] at h
          | letW e₁ e₂ =>
              simp only [WordProg.isOracleFree, Bool.and_eq_true] at hof
              obtain ⟨heq1, hq1⟩ := ih fuel (Nat.lt_succ_self _) e₁ env hof.1
              have hEqMain : evalWP O₁ (fuel + 1) (.letW e₁ e₂) env =
                  evalWP O₂ (fuel + 1) (.letW e₁ e₂) env := by
                simp only [evalWP, heq1]
                cases h1 : evalWP O₂ fuel e₁ env with
                | none => rfl
                | some r1 =>
                    rcases r1 with ⟨v1, f1, q1⟩
                    by_cases hle1 : f1 ≤ fuel
                    · obtain ⟨heq2, _⟩ := ih f1 (by omega) e₂ (v1 :: env) hof.2
                      simp only [hle1, ↓reduceDIte, heq2]
                    · simp [hle1]
              refine ⟨hEqMain, fun {v rem q} h => ?_⟩
              simp only [evalWP, heq1] at h
              cases h1 : evalWP O₂ fuel e₁ env with
              | none => simp [h1] at h
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  have hq10 := hq1 (by rw [heq1, h1])
                  simp only [h1] at h
                  by_cases hle1 : f1 ≤ fuel
                  · obtain ⟨heq2, hq2⟩ := ih f1 (by omega) e₂ (v1 :: env) hof.2
                    simp only [hle1, ↓reduceDIte, heq2] at h
                    cases h2 : evalWP O₂ f1 e₂ (v1 :: env) with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨v2, f2, q2⟩
                        have hq20 := hq2 (by rw [heq2, h2])
                        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
                        omega
                  · simp [hle1] at h
          | oracleQuery _ => simp [WordProg.isOracleFree] at hof
          | runCode cP iP fP =>
              simp only [WordProg.isOracleFree, Bool.and_eq_true] at hof
              obtain ⟨heq1, hq1⟩ := ih fuel (Nat.lt_succ_self _) cP env hof.1.1
              have hEqMain : evalWP O₁ (fuel + 1) (.runCode cP iP fP) env =
                  evalWP O₂ (fuel + 1) (.runCode cP iP fP) env := by
                simp only [evalWP, heq1]
                cases h1 : evalWP O₂ fuel cP env with
                | none => rfl
                | some r1 =>
                    rcases r1 with ⟨cVal, f1, q1⟩
                    by_cases hle1 : f1 ≤ fuel
                    · obtain ⟨heq2, _⟩ := ih f1 (by omega) iP env hof.1.2
                      simp only [hle1, ↓reduceDIte, heq2]
                      cases h2 : evalWP O₂ f1 iP env with
                      | none => rfl
                      | some r2 =>
                          rcases r2 with ⟨iVal, f2, q2⟩
                          by_cases hle2 : f2 ≤ fuel
                          · obtain ⟨heq3, _⟩ := ih f2 (by omega) fP env hof.2
                            simp only [hle2, ↓reduceDIte, heq3]
                          · simp [hle2]
                    · simp [hle1]
              refine ⟨hEqMain, fun {v rem q} h => ?_⟩
              simp only [evalWP, heq1] at h
              cases h1 : evalWP O₂ fuel cP env with
              | none => simp [h1] at h
              | some r1 =>
                  rcases r1 with ⟨cVal, f1, q1⟩
                  have hq10 := hq1 (by rw [heq1, h1])
                  simp only [h1] at h
                  by_cases hle1 : f1 ≤ fuel
                  · obtain ⟨heq2, hq2⟩ := ih f1 (by omega) iP env hof.1.2
                    simp only [hle1, ↓reduceDIte, heq2] at h
                    cases h2 : evalWP O₂ f1 iP env with
                    | none => simp [h2] at h
                    | some r2 =>
                        rcases r2 with ⟨iVal, f2, q2⟩
                        have hq20 := hq2 (by rw [heq2, h2])
                        simp only [h2] at h
                        by_cases hle2 : f2 ≤ fuel
                        · obtain ⟨heq3, hq3⟩ := ih f2 (by omega) fP env hof.2
                          simp only [hle2, ↓reduceDIte, heq3] at h
                          cases h3 : evalWP O₂ f2 fP env with
                          | none => simp [h3] at h
                          | some r3 =>
                              rcases r3 with ⟨fVal, f3, q3⟩
                              have hq30 := hq3 (by rw [heq3, h3])
                              simp only [h3] at h
                              by_cases hle3 : f3 ≤ fuel
                              · simp only [hle3, ↓reduceDIte] at h
                                by_cases hc : fVal.length + 1 ≤ f3
                                · simp only [hc, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
                                  omega
                                · simp [hc] at h
                              · simp [hle3] at h
                        · simp [hle2] at h
                  · simp [hle1] at h

/-- De Bruijn scope-closedness predicate: every `var idx` lies strictly below `depth`. -/
def WordProg.closedAt (depth : Nat) : WordProg → Bool
  | .var idx => decide (idx < depth)
  | .constW _ => true
  | .unOp _ e => e.closedAt depth
  | .binOp _ e₁ e₂ => e₁.closedAt depth && e₂.closedAt depth
  | .iteW c t f => c.closedAt depth && t.closedAt depth && f.closedAt depth
  | .letW e₁ e₂ => e₁.closedAt depth && e₂.closedAt (depth + 1)
  | .oracleQuery e => e.closedAt depth
  | .runCode c i f => c.closedAt depth && i.closedAt depth && f.closedAt depth

/-- Replace any out-of-scope `var idx` (`idx ≥ depth`) by `constW []`, ensuring `closedAt depth`
while preserving semantics on any environment of length `depth`. -/
def WordProg.sanitize (depth : Nat) : WordProg → WordProg
  | .var idx => if idx < depth then .var idx else .constW []
  | .constW w => .constW w
  | .unOp op e => .unOp op (e.sanitize depth)
  | .binOp op e₁ e₂ => .binOp op (e₁.sanitize depth) (e₂.sanitize depth)
  | .iteW c t f => .iteW (c.sanitize depth) (t.sanitize depth) (f.sanitize depth)
  | .letW e₁ e₂ => .letW (e₁.sanitize depth) (e₂.sanitize (depth + 1))
  | .oracleQuery e => .oracleQuery (e.sanitize depth)
  | .runCode c i f => .runCode (c.sanitize depth) (i.sanitize depth) (f.sanitize depth)

/-- `sanitize depth p` is always closed at `depth`. -/
theorem WordProg.sanitize_closedAt (p : WordProg) :
    ∀ depth : Nat, (p.sanitize depth).closedAt depth = true := by
  induction p with
  | var idx => intro d; simp only [sanitize]; split_ifs with h <;> simp [closedAt, h]
  | constW _ => intro _; rfl
  | unOp _ _ ih => intro d; exact ih d
  | binOp _ _ _ ih1 ih2 => intro d; simp [sanitize, closedAt, ih1 d, ih2 d]
  | iteW _ _ _ ih1 ih2 ih3 => intro d; simp [sanitize, closedAt, ih1 d, ih2 d, ih3 d]
  | letW _ _ ih1 ih2 => intro d; simp [sanitize, closedAt, ih1 d, ih2 (d + 1)]
  | oracleQuery _ ih => intro d; exact ih d
  | runCode _ _ _ ih1 ih2 ih3 => intro d; simp [sanitize, closedAt, ih1 d, ih2 d, ih3 d]

/-- `sanitize depth p` preserves oracle-freeness. -/
theorem WordProg.sanitize_isOracleFree (p : WordProg) :
    ∀ depth : Nat, p.isOracleFree = true → (p.sanitize depth).isOracleFree = true := by
  induction p with
  | var _ => intro _ _; simp only [sanitize]; split_ifs <;> rfl
  | constW _ => intro _ _; rfl
  | unOp _ _ ih => intro d h; exact ih d h
  | binOp _ _ _ ih1 ih2 =>
      intro d h; simp only [isOracleFree, Bool.and_eq_true] at h
      simp [sanitize, isOracleFree, ih1 d h.1, ih2 d h.2]
  | iteW _ _ _ ih1 ih2 ih3 =>
      intro d h; simp only [isOracleFree, Bool.and_eq_true] at h
      simp [sanitize, isOracleFree, ih1 d h.1.1, ih2 d h.1.2, ih3 d h.2]
  | letW _ _ ih1 ih2 =>
      intro d h; simp only [isOracleFree, Bool.and_eq_true] at h
      simp [sanitize, isOracleFree, ih1 d h.1, ih2 (d + 1) h.2]
  | oracleQuery _ _ => intro _ h; simp [isOracleFree] at h
  | runCode _ _ _ ih1 ih2 ih3 =>
      intro d h; simp only [isOracleFree, Bool.and_eq_true] at h
      simp [sanitize, isOracleFree, ih1 d h.1.1, ih2 d h.1.2, ih3 d h.2]

/-- Evaluating `p.sanitize env.length` on `env` produces the exact same result as evaluating `p`. -/
theorem evalWP_sanitize (O : Lang) :
    ∀ (fuel : Nat) (p : WordProg) (env : List Word),
      evalWP O fuel (p.sanitize env.length) env = evalWP O fuel p env := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      intro p env
      cases fuel with
      | zero => simp [evalWP]
      | succ fuel =>
          cases p with
          | var idx =>
              simp only [WordProg.sanitize]
              by_cases h : idx < env.length
              · simp [h]
              · have hget : env.getD idx [] = [] := by
                  simp [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (by omega : env.length ≤ idx)]
                simp only [h, ↓reduceIte, evalWP, List.length_nil, Nat.zero_le, Nat.sub_zero, hget]
          | constW _ => rfl
          | unOp op e =>
              simp only [WordProg.sanitize, evalWP, ih fuel (Nat.lt_succ_self _) e env]
          | binOp op e₁ e₂ =>
              simp only [WordProg.sanitize, evalWP, ih fuel (Nat.lt_succ_self _) e₁ env]
              cases h1 : evalWP O fuel e₁ env with
              | none => rfl
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  by_cases hle : f1 ≤ fuel
                  · simp only [hle, ↓reduceDIte, ih f1 (by omega) e₂ env]
                  · simp [hle]
          | iteW c t f =>
              simp only [WordProg.sanitize, evalWP, ih fuel (Nat.lt_succ_self _) c env]
              cases h1 : evalWP O fuel c env with
              | none => rfl
              | some r1 =>
                  rcases r1 with ⟨vc, f1, q1⟩
                  by_cases hle : f1 ≤ fuel
                  · simp only [hle, ↓reduceDIte]
                    by_cases hb : headBool vc = true
                    · simp only [hb, ↓reduceIte, ih f1 (by omega) t env]
                    · simp only [hb, Bool.false_eq_true, ↓reduceIte, ih f1 (by omega) f env]
                  · simp [hle]
          | letW e₁ e₂ =>
              simp only [WordProg.sanitize, evalWP, ih fuel (Nat.lt_succ_self _) e₁ env]
              cases h1 : evalWP O fuel e₁ env with
              | none => rfl
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  by_cases hle : f1 ≤ fuel
                  · simp only [hle, ↓reduceDIte]
                    have h2 := ih f1 (by omega) e₂ (v1 :: env)
                    simp only [List.length_cons] at h2
                    rw [h2]
                  · simp [hle]
          | oracleQuery e =>
              simp only [WordProg.sanitize, evalWP, ih fuel (Nat.lt_succ_self _) e env]
          | runCode cP iP fP =>
              simp only [WordProg.sanitize, evalWP, ih fuel (Nat.lt_succ_self _) cP env]
              cases h1 : evalWP O fuel cP env with
              | none => rfl
              | some r1 =>
                  rcases r1 with ⟨cVal, f1, q1⟩
                  by_cases hle1 : f1 ≤ fuel
                  · simp only [hle1, ↓reduceDIte, ih f1 (by omega) iP env]
                    cases h2 : evalWP O f1 iP env with
                    | none => rfl
                    | some r2 =>
                        rcases r2 with ⟨iVal, f2, q2⟩
                        by_cases hle2 : f2 ≤ fuel
                        · simp only [hle2, ↓reduceDIte, ih f2 (by omega) fP env]
                        · simp [hle2]
                  · simp [hle1]

/-- A program closed at `env.length` is invariant under appending extra variables `tail` to `env`. -/
theorem evalWP_closedAt (O : Lang) :
    ∀ (fuel : Nat) (p : WordProg) (env tail : List Word),
      p.closedAt env.length = true →
      evalWP O fuel p (env ++ tail) = evalWP O fuel p env := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      intro p env tail hcl
      cases fuel with
      | zero => simp [evalWP]
      | succ fuel =>
          cases p with
          | var idx =>
              simp only [WordProg.closedAt, decide_eq_true_eq] at hcl
              have hget : (env ++ tail).getD idx [] = env.getD idx [] := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hcl]
              simp only [evalWP, hget]
          | constW _ => simp only [evalWP]
          | unOp op e =>
              simp only [WordProg.closedAt] at hcl
              simp only [evalWP, ih fuel (Nat.lt_succ_self _) e env tail hcl]
          | binOp op e₁ e₂ =>
              simp only [WordProg.closedAt, Bool.and_eq_true] at hcl
              simp only [evalWP, ih fuel (Nat.lt_succ_self _) e₁ env tail hcl.1]
              cases h1 : evalWP O fuel e₁ env with
              | none => rfl
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  by_cases hle : f1 ≤ fuel
                  · simp only [hle, ↓reduceDIte, ih f1 (by omega) e₂ env tail hcl.2]
                  · simp [hle]
          | iteW c t f =>
              simp only [WordProg.closedAt, Bool.and_eq_true] at hcl
              simp only [evalWP, ih fuel (Nat.lt_succ_self _) c env tail hcl.1.1]
              cases h1 : evalWP O fuel c env with
              | none => rfl
              | some r1 =>
                  rcases r1 with ⟨vc, f1, q1⟩
                  by_cases hle : f1 ≤ fuel
                  · simp only [hle, ↓reduceDIte]
                    by_cases hb : headBool vc = true
                    · simp only [hb, ↓reduceIte, ih f1 (by omega) t env tail hcl.1.2]
                    · simp only [hb, Bool.false_eq_true, ↓reduceIte, ih f1 (by omega) f env tail hcl.2]
                  · simp [hle]
          | letW e₁ e₂ =>
              simp only [WordProg.closedAt, Bool.and_eq_true] at hcl
              simp only [evalWP, ih fuel (Nat.lt_succ_self _) e₁ env tail hcl.1]
              cases h1 : evalWP O fuel e₁ env with
              | none => rfl
              | some r1 =>
                  rcases r1 with ⟨v1, f1, q1⟩
                  by_cases hle : f1 ≤ fuel
                  · simp only [hle, ↓reduceDIte]
                    have h2 := ih f1 (by omega) e₂ (v1 :: env) tail (by simpa using hcl.2)
                    simp only [List.cons_append] at h2
                    rw [h2]
                  · simp [hle]
          | oracleQuery e =>
              simp only [WordProg.closedAt] at hcl
              simp only [evalWP, ih fuel (Nat.lt_succ_self _) e env tail hcl]
          | runCode cP iP fP =>
              simp only [WordProg.closedAt, Bool.and_eq_true] at hcl
              simp only [evalWP, ih fuel (Nat.lt_succ_self _) cP env tail hcl.1.1]
              cases h1 : evalWP O fuel cP env with
              | none => rfl
              | some r1 =>
                  rcases r1 with ⟨cVal, f1, q1⟩
                  by_cases hle1 : f1 ≤ fuel
                  · simp only [hle1, ↓reduceDIte, ih f1 (by omega) iP env tail hcl.1.2]
                    cases h2 : evalWP O f1 iP env with
                    | none => rfl
                    | some r2 =>
                        rcases r2 with ⟨iVal, f2, q2⟩
                        by_cases hle2 : f2 ≤ fuel
                        · simp only [hle2, ↓reduceDIte, ih f2 (by omega) fP env tail hcl.2]
                        · simp [hle2]
                  · simp [hle1]

/-- Polynomial-time computable word function witnessed by an oracle-free `WordProg` and a
`PolyBound` step clock. -/
def PolyFn (f : Word → Word) : Prop :=
  ∃ (p : WordProg) (t : PolyBound),
    p.isOracleFree = true ∧
    ∀ x : Word, ∃ rem : Nat, evalWP constFalseLang (t.eval x.length) p [x] = some (f x, rem, 0)

/-- Extensionality for `PolyFn`. -/
theorem PolyFn.congr {f g : Word → Word} (hf : PolyFn f) (h : ∀ x, f x = g x) : PolyFn g := by
  have : f = g := funext h
  rwa [← this]

/-- Any `PolyFn` admits a sanitized witness closed at depth `1`. -/
theorem PolyFn.exists_closed {f : Word → Word} (hf : PolyFn f) :
    ∃ (p : WordProg) (t : PolyBound),
      p.isOracleFree = true ∧ p.closedAt 1 = true ∧
      ∀ x : Word, ∃ rem : Nat, evalWP constFalseLang (t.eval x.length) p [x] = some (f x, rem, 0) := by
  rcases hf with ⟨p, t, hof, hev⟩
  refine ⟨p.sanitize 1, t, p.sanitize_isOracleFree 1 hof, p.sanitize_closedAt 1, fun x => ?_⟩
  rcases hev x with ⟨rem, h⟩
  exact ⟨rem, by simpa using (evalWP_sanitize constFalseLang (t.eval x.length) p [x]).trans h⟩

/-- Every `PolyFn` obeys an explicit polynomial output-length bound. -/
theorem PolyFn.length_bound {f : Word → Word} (hf : PolyFn f) :
    ∃ q : PolyBound, ∀ x : Word, (f x).length ≤ q.eval x.length := by
  rcases hf with ⟨p, t, _, hev⟩
  refine ⟨t.add PolyBound.linear, fun x => ?_⟩
  rcases hev x with ⟨rem, h⟩
  obtain ⟨_, hl, _⟩ := evalWP_bounds constFalseLang (t.eval x.length) p [x] h
  have hmax : envMaxLen [x] = x.length := by simp [envMaxLen]
  have hle := t.eval_add_le PolyBound.linear x.length
  simp only [PolyBound.eval_linear] at hle
  omega

/-- Identity word function is in `PolyFn`. -/
theorem polyFn_id : PolyFn (fun x => x) :=
  ⟨.var 0, PolyBound.const 1, rfl, fun _ => ⟨0, by simp [evalWP]⟩⟩

/-- Constant word function is in `PolyFn`. -/
theorem polyFn_const (w : Word) : PolyFn (fun _ => w) :=
  ⟨.constW w, PolyBound.const (w.length + 1), rfl, fun _ => ⟨0, by simp [evalWP]⟩⟩

/-- Any unary primitive composed with a `PolyFn` is in `PolyFn`. -/
theorem polyFn_unOp (op : UnaryOp) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => evalUnaryOp op (f x)) := by
  rcases hf with ⟨pf, tf, hoff, hevf⟩
  obtain ⟨qf, hqf⟩ := PolyFn.length_bound ⟨pf, tf, hoff, hevf⟩
  let qcost := qf.add (PolyBound.const 1)
  let ttot := (tf.add qcost).add (PolyBound.const 1)
  refine ⟨.unOp op pf, ttot, hoff, fun x => ?_⟩
  rcases hevf x with ⟨remf, h1⟩
  let Δ := qcost.eval x.length
  have h1' := evalWP_fuel_add constFalseLang (tf.eval x.length) pf [x] Δ h1
  have hc : unaryOpExtraCost op (f x) ≤ remf + Δ := by
    have hq := hqf x
    have ha := qf.eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at ha
    cases op <;> simp only [unaryOpExtraCost, Δ, qcost] <;> omega
  have hrun : evalWP constFalseLang (tf.eval x.length + Δ + 1) (.unOp op pf) [x] =
      some (evalUnaryOp op (f x), remf + Δ - unaryOpExtraCost op (f x), 0) := by
    simp [evalWP, h1', hc]
  have htot : tf.eval x.length + Δ + 1 ≤ ttot.eval x.length := by
    have hA := tf.eval_add_le qcost x.length
    have hC := (tf.add qcost).eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at hC; simp only [ttot, Δ]; omega
  exact evalWP_fuel_mono htot hrun

/-- Any binary primitive applied to two `PolyFn`s is in `PolyFn`. -/
theorem polyFn_binOp (op : BinOp) {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => evalBinOp op (f x) (g x)) := by
  rcases hf with ⟨pf, tf, hoff, hevf⟩
  rcases hg with ⟨pg, tg, hofg, hevg⟩
  obtain ⟨qf, hqf⟩ := PolyFn.length_bound ⟨pf, tf, hoff, hevf⟩
  obtain ⟨qg, hqg⟩ := PolyFn.length_bound ⟨pg, tg, hofg, hevg⟩
  let qcost := ((qf.scale 2).add qg).add ((qf.mul qg).add (PolyBound.const 2))
  let ttot := (tf.add tg).add (qcost.add (PolyBound.const 1))
  refine ⟨.binOp op pf pg, ttot, by simp [WordProg.isOracleFree, hoff, hofg], fun x => ?_⟩
  rcases hevf x with ⟨remf, h1⟩
  rcases hevg x with ⟨remg, h2⟩
  let Δ₂ := qcost.eval x.length
  let Δ₁ := tg.eval x.length + Δ₂
  have h1' := evalWP_fuel_add constFalseLang (tf.eval x.length) pf [x] Δ₁ h1
  obtain ⟨hf1, _, _⟩ := evalWP_bounds constFalseLang (tf.eval x.length) pf [x] h1
  have h2' := evalWP_fuel_add constFalseLang (tg.eval x.length) pg [x] (remf + Δ₂) h2
  have h2'' : evalWP constFalseLang (remf + Δ₁) pg [x] = some (g x, remg + (remf + Δ₂), 0) := by
    rwa [show tg.eval x.length + (remf + Δ₂) = remf + Δ₁ by omega] at h2'
  have hc : binOpExtraCost op (f x) (g x) ≤ remg + (remf + Δ₂) := by
    have hfx := hqf x; have hgx := hqg x
    have hmul : (f x).length * (g x).length ≤ (qf.mul qg).eval x.length := by
      rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hfx hgx
    have ha1 := ((qf.scale 2).add qg).eval_add_le ((qf.mul qg).add (PolyBound.const 2)) x.length
    have ha2 := (qf.scale 2).eval_add_le qg x.length
    have ha3 := (qf.mul qg).eval_add_le (PolyBound.const 2) x.length
    simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha2 ha3
    cases op <;> simp only [binOpExtraCost, pairWord_length, List.length_append, Δ₂, qcost] <;> omega
  have hrun : evalWP constFalseLang (tf.eval x.length + Δ₁ + 1) (.binOp op pf pg) [x] =
      some (evalBinOp op (f x) (g x), remg + (remf + Δ₂) - binOpExtraCost op (f x) (g x), 0) := by
    simp only [evalWP, h1']
    have hle1 : remf + Δ₁ ≤ tf.eval x.length + Δ₁ := by omega
    simp only [hle1, ↓reduceDIte, h2'', hc, ↓reduceIte, add_zero]
  have htot : tf.eval x.length + Δ₁ + 1 ≤ ttot.eval x.length := by
    have hA := tf.eval_add_le tg x.length
    have hB := qcost.eval_add_le (PolyBound.const 1) x.length
    have hC := (tf.add tg).eval_add_le (qcost.add (PolyBound.const 1)) x.length
    simp only [PolyBound.eval_const] at hB; simp only [ttot, Δ₁, Δ₂]; omega
  exact evalWP_fuel_mono htot hrun

/-- Bounded universal simulation `fun x => [runCodeVal (c x) (i x) (f x)]` is in `PolyFn`. -/
theorem polyFn_runCode {c i f : Word → Word} (hc : PolyFn c) (hi : PolyFn i) (hf : PolyFn f) :
    PolyFn (fun x => [runCodeVal (c x) (i x) (f x)]) := by
  rcases hc with ⟨pc, tc, hofc, hevc⟩
  rcases hi with ⟨pi, ti, hofi, hevi⟩
  rcases hf with ⟨pf, tf, hoff, hevf⟩
  obtain ⟨qf, hqf⟩ := PolyFn.length_bound ⟨pf, tf, hoff, hevf⟩
  let qcost := qf.add (PolyBound.const 1)
  let ttot := ((tc.add ti).add tf).add (qcost.add (PolyBound.const 1))
  refine ⟨.runCode pc pi pf, ttot, by simp [WordProg.isOracleFree, hofc, hofi, hoff], fun x => ?_⟩
  rcases hevc x with ⟨remc, h1⟩
  rcases hevi x with ⟨remi, h2⟩
  rcases hevf x with ⟨remf, h3⟩
  let Δ₃ := qcost.eval x.length
  let Δ₂ := tf.eval x.length + Δ₃
  let Δ₁ := ti.eval x.length + Δ₂
  have h1' := evalWP_fuel_add constFalseLang (tc.eval x.length) pc [x] Δ₁ h1
  obtain ⟨hf1, _, _⟩ := evalWP_bounds constFalseLang (tc.eval x.length) pc [x] h1
  have h2' := evalWP_fuel_add constFalseLang (ti.eval x.length) pi [x] (remc + Δ₂) h2
  have h2'' : evalWP constFalseLang (remc + Δ₁) pi [x] = some (i x, remi + (remc + Δ₂), 0) := by
    rwa [show ti.eval x.length + (remc + Δ₂) = remc + Δ₁ by omega] at h2'
  obtain ⟨hf2, _, _⟩ := evalWP_bounds constFalseLang (ti.eval x.length) pi [x] h2
  have h3' := evalWP_fuel_add constFalseLang (tf.eval x.length) pf [x] (remi + remc + Δ₃) h3
  have h3'' : evalWP constFalseLang (remi + (remc + Δ₂)) pf [x] =
      some (f x, remf + (remi + remc + Δ₃), 0) := by
    rwa [show tf.eval x.length + (remi + remc + Δ₃) = remi + (remc + Δ₂) by omega] at h3'
  obtain ⟨hf3, _, _⟩ := evalWP_bounds constFalseLang (tf.eval x.length) pf [x] h3
  have hle1 : remc + Δ₁ ≤ tc.eval x.length + Δ₁ := by omega
  have hle2 : remi + (remc + Δ₂) ≤ tc.eval x.length + Δ₁ := by simp only [Δ₁]; omega
  have hle3 : remf + (remi + remc + Δ₃) ≤ tc.eval x.length + Δ₁ := by simp only [Δ₁, Δ₂]; omega
  have hcost : (f x).length + 1 ≤ remf + (remi + remc + Δ₃) := by
    have hfx := hqf x
    have ha := qf.eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at ha; simp only [Δ₃, qcost]; omega
  have hrun : evalWP constFalseLang (tc.eval x.length + Δ₁ + 1) (.runCode pc pi pf) [x] =
      some ([runCodeVal (c x) (i x) (f x)], remf + (remi + remc + Δ₃) - ((f x).length + 1), 0) := by
    simp only [evalWP, h1', hle1, ↓reduceDIte, h2'', hle2, h3'', hle3, hcost, add_zero]
    rfl
  have htot : tc.eval x.length + Δ₁ + 1 ≤ ttot.eval x.length := by
    have hA := tc.eval_add_le ti x.length
    have hB := (tc.add ti).eval_add_le tf x.length
    have hC := qcost.eval_add_le (PolyBound.const 1) x.length
    have hD := ((tc.add ti).add tf).eval_add_le (qcost.add (PolyBound.const 1)) x.length
    simp only [PolyBound.eval_const] at hC; simp only [ttot, Δ₁, Δ₂, Δ₃]; omega
  exact evalWP_fuel_mono htot hrun

/-- `consBit b ∘ f` is in `PolyFn`. -/
theorem polyFn_consBit (b : Bool) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => b :: f x) := polyFn_unOp (.consBit b) hf

/-- `isEmpty ∘ f` is in `PolyFn`. -/
theorem polyFn_isNil {f : Word → Word} (hf : PolyFn f) : PolyFn (fun x => [(f x).isEmpty]) :=
  polyFn_unOp .isNil hf

/-- `fstWord ∘ f` is in `PolyFn`. -/
theorem polyFn_fst {f : Word → Word} (hf : PolyFn f) : PolyFn (fun x => fstWord (f x)) :=
  polyFn_unOp .fstW hf

/-- `sndWord ∘ f` is in `PolyFn`. -/
theorem polyFn_snd {f : Word → Word} (hf : PolyFn f) : PolyFn (fun x => sndWord (f x)) :=
  polyFn_unOp .sndW hf

/-- `List.replicate (f x).length false` is in `PolyFn`. -/
theorem polyFn_unaryLen {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => List.replicate (f x).length false) := polyFn_unOp .unaryLen hf

/-- `pairWord (f x) (g x)` is in `PolyFn`. -/
theorem polyFn_pair {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => pairWord (f x) (g x)) := polyFn_binOp .pairW hf hg

/-- `f x ++ g x` is in `PolyFn`. -/
theorem polyFn_append {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f x ++ g x) := polyFn_binOp .appendW hf hg

/-- `[f x == g x]` is in `PolyFn`. -/
theorem polyFn_eq {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [f x == g x]) := polyFn_binOp .eqWord hf hg

/-- `List.replicate ((f x).length * (g x).length) false` is in `PolyFn`. -/
theorem polyFn_unaryMul {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => List.replicate ((f x).length * (g x).length) false) :=
  polyFn_binOp .unaryMul hf hg

/-- `(g x).take (f x).length` is in `PolyFn`. -/
theorem polyFn_takeLen {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => (g x).take (f x).length) := polyFn_binOp .takeLen hf hg

/-- `(g x).drop (f x).length` is in `PolyFn`. -/
theorem polyFn_dropLen {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => (g x).drop (f x).length) := polyFn_binOp .dropLen hf hg

/-- `nthWordVal (f x).length (g x)` is in `PolyFn`. -/
theorem polyFn_nthWord {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => nthWordVal (f x).length (g x)) := polyFn_binOp .nthWord hf hg

/-- Conditional `if headBool (c x) then t x else f x` is in `PolyFn`. -/
theorem polyFn_ite {c t f : Word → Word} (hc : PolyFn c) (ht : PolyFn t) (hf : PolyFn f) :
    PolyFn (fun x => if headBool (c x) then t x else f x) := by
  rcases hc with ⟨pc, tc, hofc, hevc⟩
  rcases ht with ⟨pt, tt, hoft, hevt⟩
  rcases hf with ⟨pf, tf, hoff, hevf⟩
  let tbr := tt.add tf
  let ttot := (tc.add tbr).add (PolyBound.const 1)
  refine ⟨.iteW pc pt pf, ttot, by simp [WordProg.isOracleFree, hofc, hoft, hoff], fun x => ?_⟩
  rcases hevc x with ⟨remc, h1⟩
  have h1' := evalWP_fuel_add constFalseLang (tc.eval x.length) pc [x] (tbr.eval x.length) h1
  obtain ⟨hf1, _, _⟩ := evalWP_bounds constFalseLang (tc.eval x.length) pc [x] h1
  have hle1 : remc + tbr.eval x.length ≤ tc.eval x.length + tbr.eval x.length := by omega
  have htot : tc.eval x.length + tbr.eval x.length + 1 ≤ ttot.eval x.length := by
    have hA := tc.eval_add_le tbr x.length
    have hC := (tc.add tbr).eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at hC; simp only [ttot]; omega
  by_cases hcond : headBool (c x) = true
  · rcases hevt x with ⟨remt, h2⟩
    have hleB : tt.eval x.length ≤ remc + tbr.eval x.length :=
      le_trans (tt.le_add_left tf x.length) (Nat.le_add_left _ _)
    obtain ⟨rem2, h2'⟩ := evalWP_fuel_mono hleB h2
    have hrun : evalWP constFalseLang (tc.eval x.length + tbr.eval x.length + 1)
        (.iteW pc pt pf) [x] = some (t x, rem2, 0) := by
      simp only [evalWP, h1', hle1, ↓reduceDIte, hcond, ↓reduceIte, h2', add_zero]
    simpa [hcond] using evalWP_fuel_mono htot hrun
  · rcases hevf x with ⟨remf, h2⟩
    have hleB : tf.eval x.length ≤ remc + tbr.eval x.length :=
      le_trans (tt.le_add_right tf x.length) (Nat.le_add_left _ _)
    obtain ⟨rem2, h2'⟩ := evalWP_fuel_mono hleB h2
    have hrun : evalWP constFalseLang (tc.eval x.length + tbr.eval x.length + 1)
        (.iteW pc pt pf) [x] = some (f x, rem2, 0) := by
      simp only [evalWP, h1', hle1, ↓reduceDIte, hcond, Bool.false_eq_true, ↓reduceIte, h2',
        add_zero]
    simpa [hcond] using evalWP_fuel_mono htot hrun

/-- Composition `g ∘ f` of two polynomial-time word functions is in `PolyFn`. -/
theorem polyFn_comp {f g : Word → Word} (hg : PolyFn g) (hf : PolyFn f) :
    PolyFn (fun x => g (f x)) := by
  rcases hf with ⟨pf, tf, hoff, hevf⟩
  obtain ⟨pg, tg, hofg, hclg, hevg⟩ := hg.exists_closed
  obtain ⟨qf, hqf⟩ := PolyFn.length_bound ⟨pf, tf, hoff, hevf⟩
  let tgComp := tg.comp qf
  let ttot := (tf.add tgComp).add (PolyBound.const 1)
  refine ⟨.letW pf pg, ttot, by simp [WordProg.isOracleFree, hoff, hofg], fun x => ?_⟩
  rcases hevf x with ⟨remf, h1⟩
  rcases hevg (f x) with ⟨remg, h2⟩
  have h1' := evalWP_fuel_add constFalseLang (tf.eval x.length) pf [x] (tgComp.eval x.length) h1
  obtain ⟨hf1, _, _⟩ := evalWP_bounds constFalseLang (tf.eval x.length) pf [x] h1
  have hle1 : remf + tgComp.eval x.length ≤ tf.eval x.length + tgComp.eval x.length := by omega
  have hleG : tg.eval (f x).length ≤ remf + tgComp.eval x.length := by
    have hm := tg.eval_mono (hqf x)
    have hc := tg.eval_comp_le qf x.length
    simp only [tgComp]; omega
  obtain ⟨rem2, h2'⟩ := evalWP_fuel_mono hleG h2
  have h2env : evalWP constFalseLang (remf + tgComp.eval x.length) pg [f x, x] =
      some (g (f x), rem2, 0) := by
    have hcl := evalWP_closedAt constFalseLang (remf + tgComp.eval x.length) pg [f x] [x] hclg
    simpa using hcl.trans h2'
  have hrun : evalWP constFalseLang (tf.eval x.length + tgComp.eval x.length + 1)
      (.letW pf pg) [x] = some (g (f x), rem2, 0) := by
    simp only [evalWP, h1', hle1, ↓reduceDIte, h2env, add_zero]
  have htot : tf.eval x.length + tgComp.eval x.length + 1 ≤ ttot.eval x.length := by
    have hA := tf.eval_add_le tgComp x.length
    have hC := (tf.add tgComp).eval_add_le (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at hC; simp only [ttot]; omega
  exact evalWP_fuel_mono htot hrun

/-- Producing unary padding `List.replicate (q.eval x.length) false` is in `PolyFn`. -/
theorem polyFn_polyUnary (q : PolyBound) :
    PolyFn (fun x => List.replicate (q.eval x.length) false) := by
  rcases q with ⟨c, d⟩
  induction d with
  | zero => simpa [PolyBound.eval] using polyFn_const (List.replicate c false)
  | succ d ih =>
      have hmul := polyFn_unaryMul ih (polyFn_consBit false (polyFn_unaryLen polyFn_id))
      refine hmul.congr (fun x => ?_)
      simp only [List.length_replicate, List.length_cons, PolyBound.eval, Nat.pow_succ]
      congr 1; ring

/-- Fixed-index tuple extraction `fun x => nthWordVal i (f x)` is in `PolyFn`. -/
theorem polyFn_nthConst (i : Nat) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => nthWordVal i (f x)) :=
  (polyFn_nthWord (polyFn_const (List.replicate i false)) hf).congr (fun x => by simp)

/-- Encoding a fixed-arity family of `PolyFn` functions as a tuple is in `PolyFn`. -/
theorem polyFn_encodeTuple {k : Nat} (fs : Fin k → Word → Word) (hfs : ∀ i, PolyFn (fs i)) :
    PolyFn (fun x => encodeTuple (fun i => fs i x)) := by
  induction k with
  | zero => exact (polyFn_const []).congr (fun _ => by simp [encodeTuple])
  | succ k ih =>
      have h0 : PolyFn (fs 0) := hfs 0
      have htail : PolyFn (fun x => encodeTuple (fun i : Fin k => fs i.succ x)) :=
        ih (fun i => fs i.succ) (fun i => hfs i.succ)
      exact (polyFn_pair h0 htail).congr (fun x => by simp [encodeTuple, List.ofFn_succ])

/-- Length comparison `[ decide ((f x).length ≤ (g x).length) ]` is in `PolyFn`. -/
theorem polyFn_lenLe {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [decide ((f x).length ≤ (g x).length)]) :=
  (polyFn_isNil (polyFn_dropLen hg (polyFn_unaryLen hf))).congr (fun x => by
    congr 1
    by_cases hle : (f x).length ≤ (g x).length
    · simp [hle]
    · simp [hle]; omega)

/-- Exact length equality `[ decide ((f x).length = (g x).length) ]` is in `PolyFn`. -/
theorem polyFn_lenEq {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [decide ((f x).length = (g x).length)]) :=
  (polyFn_eq (polyFn_unaryLen hf) (polyFn_unaryLen hg)).congr (fun x => by
    by_cases heq : (f x).length = (g x).length
    · simp [heq]
    · have hne : List.replicate (f x).length false ≠ List.replicate (g x).length false := by
        intro hrep; exact heq (by simpa using congrArg List.length hrep)
      simp [heq, beq_false_of_ne hne])

/-! ## Section 3: Complexity Classes `P`, `NP`, `co-NP`, `NP/poly`, `PH`, and Oracle Classes -/

/-- Polynomial-time decidable languages (`P`). -/
def InP (L : Lang) : Prop := PolyFn (fun x => [L x])

/-- Polynomial-time many-one reduction `A ≤_m^p B`. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-bounded existential quantifier operator `∃^p · C`. -/
def ExistsOp (C : CompClass) (L : Lang) : Prop :=
  ∃ (q : PolyBound) (V : Lang), C V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ q.eval x.length ∧ V (pairWord x w) = true

/-- Polynomial-bounded universal quantifier operator `∀^p · C`. -/
def ForallOp (C : CompClass) (L : Lang) : Prop :=
  ∃ (q : PolyBound) (V : Lang), C V ∧
    ∀ x : Word, L x = true ↔ ∀ w : Word, w.length ≤ q.eval x.length → V (pairWord x w) = true

/-- Complement class `co-C`. -/
def CoClass (C : CompClass) : CompClass := fun L => C (complLang L)

/-- Levels of the Polynomial-Time Hierarchy: `Σ_0^P = P`, `Σ_{m+1}^P = ∃^p · Π_m^P`. -/
def InSigmaP : Nat → CompClass
  | 0 => InP
  | m + 1 => ExistsOp (CoClass (InSigmaP m))

/-- Dual levels of the Polynomial-Time Hierarchy: `Π_m^P = co-Σ_m^P`. -/
def InPiP (m : Nat) : CompClass := CoClass (InSigmaP m)

/-- Nondeterministic polynomial time (`NP = Σ_1^P`). -/
abbrev InNP : CompClass := InSigmaP 1

/-- Co-nondeterministic polynomial time (`co-NP = Π_1^P`). -/
abbrev InCoNP : CompClass := InPiP 1

/-- The full Polynomial-Time Hierarchy `PH = ⋃_m Σ_m^P`. -/
def InPH (L : Lang) : Prop := ∃ m : Nat, InSigmaP m L

/-- Non-uniform `NP/poly`: polynomial-size advice per input length verified by a `P` predicate. -/
def InNPPoly (L : Lang) : Prop :=
  ∃ (qa qw : PolyBound) (V : Lang), InP V ∧
    ∀ n : Nat, ∃ a : Word, a.length ≤ qa.eval n ∧
      ∀ x : Word, x.length = n →
        (L x = true ↔ ∃ w : Word, w.length ≤ qw.eval n ∧ V (pairWord (pairWord x a) w) = true)

/-- Polynomial-time oracle class `P^C` (`WordProg` with oracle access to some `A ∈ C`). -/
def InPOracle (C : CompClass) (L : Lang) : Prop :=
  ∃ (A : Lang), C A ∧ ∃ (p : WordProg) (t : PolyBound),
    ∀ x : Word, ∃ rem qUsed : Nat,
      evalWP A (t.eval x.length) p [x] = some ([L x], rem, qUsed)

/-- Bounded adaptive oracle query class `P^{C[q]}` (`≤ q` adaptive queries to an oracle in `C`). -/
def InPBoundedQuery (C : CompClass) (q : Nat) (L : Lang) : Prop :=
  ∃ (A : Lang), C A ∧ ∃ (p : WordProg) (t : PolyBound),
    ∀ x : Word, ∃ rem qUsed : Nat, qUsed ≤ q ∧
      evalWP A (t.eval x.length) p [x] = some ([L x], rem, qUsed)

/-- Levels of the deterministic oracle polynomial hierarchy: `Δ_0^P = P`, `Δ_{m+1}^P = P^{Σ_m^P}`. -/
def InDeltaP : Nat → CompClass
  | 0 => InP
  | m + 1 => InPOracle (InSigmaP m)

/-- Every bounded-query language `P^{C[q]}` lies in `P^C`. -/
theorem inPBoundedQuery_subset_inPOracle {C : CompClass} {q : Nat} {L : Lang}
    (h : InPBoundedQuery C q L) : InPOracle C L := by
  rcases h with ⟨A, hA, p, t, hev⟩
  exact ⟨A, hA, p, t, fun x => let ⟨rem, qU, _, h⟩ := hev x; ⟨rem, qU, h⟩⟩

/-- Closure package for a base complexity class supporting Boolean-hierarchy normal forms and
logarithmic bounded-query binary search. -/
structure ClosedBoolClass (C : CompClass) : Prop where
  -- Contains every polynomial-time decidable language (`P ⊆ C`).
  inPSubset : ∀ {L : Lang}, InP L → C L
  -- Closed under finite intersection.
  inter : ∀ {A B : Lang}, C A → C B → C (interLang A B)
  -- Closed under finite union.
  union : ∀ {A B : Lang}, C A → C B → C (unionLang A B)
  -- Closed under polynomial-time many-one pullback.
  pullback : ∀ {A B : Lang}, PolyManyOneRed A B → C B → C A

/-- Every `ClosedBoolClass` contains `constFalseLang`. -/
theorem ClosedBoolClass.constFalse {C : CompClass} (hC : ClosedBoolClass C) : C constFalseLang :=
  hC.inPSubset (polyFn_const [false])

/-- Every `ClosedBoolClass` contains `constTrueLang`. -/
theorem ClosedBoolClass.constTrue {C : CompClass} (hC : ClosedBoolClass C) : C constTrueLang :=
  hC.inPSubset (polyFn_const [true])

/-- `InP` contains `constFalseLang`. -/
theorem inP_constFalse : InP constFalseLang := polyFn_const [false]

/-- `InP` contains `constTrueLang`. -/
theorem inP_constTrue : InP constTrueLang := polyFn_const [true]

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) :=
  (polyFn_ite hL (polyFn_const [false]) (polyFn_const [true])).congr (fun x => by
    cases h : L x <;> simp [complLang, h])

/-- `InP` is closed under intersection. -/
theorem inP_inter {A B : Lang} (hA : InP A) (hB : InP B) : InP (interLang A B) :=
  (polyFn_ite hA hB (polyFn_const [false])).congr (fun x => by
    cases ha : A x <;> cases hb : B x <;> simp [interLang, ha, hb])

/-- `InP` is closed under union. -/
theorem inP_union {A B : Lang} (hA : InP A) (hB : InP B) : InP (unionLang A B) :=
  (polyFn_ite hA (polyFn_const [true]) hB).congr (fun x => by
    cases ha : A x <;> cases hb : B x <;> simp [unionLang, ha, hb])

/-- `InP` is closed under polynomial-time many-one pullback. -/
theorem inP_pullback {A B : Lang} (hred : PolyManyOneRed A B) (hB : InP B) : InP A := by
  rcases hred with ⟨f, hf, hspec⟩
  exact (polyFn_comp hB hf).congr (fun x => by rw [hspec x])

/-- `InP` satisfies `ClosedBoolClass`. -/
theorem closedBoolClass_inP : ClosedBoolClass InP where
  inPSubset := fun h => h
  inter := inP_inter
  union := inP_union
  pullback := inP_pullback

/-- `PolyManyOneRed` is reflexive. -/
theorem polyManyOneRed_refl (L : Lang) : PolyManyOneRed L L :=
  ⟨fun x => x, polyFn_id, fun _ => rfl⟩

/-- `PolyManyOneRed` is transitive. -/
theorem polyManyOneRed_trans {A B C : Lang} (h1 : PolyManyOneRed A B) (h2 : PolyManyOneRed B C) :
    PolyManyOneRed A C := by
  rcases h1 with ⟨f, hf, h1⟩
  rcases h2 with ⟨g, hg, h2⟩
  exact ⟨fun x => g (f x), polyFn_comp hg hf, fun x => by rw [h1 x, h2 (f x)]⟩

/-- `PolyManyOneRed` commutes with complementation. -/
theorem polyManyOneRed_compl {A B : Lang} (h : PolyManyOneRed A B) :
    PolyManyOneRed (complLang A) (complLang B) := by
  rcases h with ⟨f, hf, hspec⟩
  exact ⟨f, hf, fun x => by simp [complLang, hspec x]⟩

/-- `InP` is closed under `CoClass`, so `InPiP 0 = InP`. -/
theorem inPiP_zero_iff (L : Lang) : InPiP 0 L ↔ InP L :=
  ⟨fun h => by simpa [complLang_complLang] using inP_compl h, fun h => inP_compl h⟩

/-- `InNP` equals `ExistsOp InP`. -/
theorem inNP_iff_exists_inP (L : Lang) : InNP L ↔ ExistsOp InP L := by
  constructor
  · rintro ⟨q, V, hV, hspec⟩; exact ⟨q, V, (inPiP_zero_iff V).mp hV, hspec⟩
  · rintro ⟨q, V, hV, hspec⟩; exact ⟨q, V, (inPiP_zero_iff V).mpr hV, hspec⟩

/-- `InCoNP` equals `ForallOp InP`. -/
theorem inCoNP_iff_forall_inP (L : Lang) : InCoNP L ↔ ForallOp InP L := by
  constructor
  · intro h
    obtain ⟨q, V, hV, hspec⟩ := (inNP_iff_exists_inP (complLang L)).mp h
    refine ⟨q, complLang V, inP_compl hV, fun x => ?_⟩
    have hnx := hspec x
    simp only [complLang, Bool.not_eq_true'] at hnx ⊢
    constructor
    · intro hL w hw
      by_contra hne
      have hVt : V (pairWord x w) = true := by cases hv : V (pairWord x w) <;> simp_all
      have hLf : L x = false := hnx.mpr ⟨w, hw, hVt⟩
      rw [hL] at hLf; cases hLf
    · intro hall
      by_contra hne
      have hLf : L x = false := by cases hl : L x <;> simp_all
      rcases hnx.mp hLf with ⟨w, hw, hVt⟩
      have hVf := hall w hw
      rw [hVt] at hVf; cases hVf
  · rintro ⟨q, V, hV, hspec⟩
    refine (inNP_iff_exists_inP (complLang L)).mpr ⟨q, complLang V, inP_compl hV, fun x => ?_⟩
    have hx := hspec x
    simp only [complLang, Bool.not_eq_true'] at hx ⊢
    constructor
    · intro hLf
      by_contra hno
      push Not at hno
      have hLt : L x = true := hx.mpr fun w hw => by
        have := hno w hw
        cases hv : V (pairWord x w) <;> simp_all
      rw [hLf] at hLt; cases hLt
    · rintro ⟨w, hw, hVf⟩
      by_contra hne
      have hLt : L x = true := by cases hl : L x <;> simp_all
      have hVt := hx.mp hLt w hw
      rw [hVf] at hVt; cases hVt

/-- `InPiP (m + 1)` equals `ForallOp (InSigmaP m)`. -/
theorem inPiP_succ_iff_forall (m : Nat) (L : Lang) :
    InPiP (m + 1) L ↔ ForallOp (InSigmaP m) L := by
  constructor
  · rintro ⟨q, V, hV, hspec⟩
    refine ⟨q, complLang V, hV, fun x => ?_⟩
    have hnx := hspec x
    simp only [complLang, Bool.not_eq_true'] at hnx ⊢
    constructor
    · intro hL w hw
      by_contra hne
      have hVt : V (pairWord x w) = true := by cases hv : V (pairWord x w) <;> simp_all
      have hLf := hnx.mpr ⟨w, hw, hVt⟩
      rw [hL] at hLf; cases hLf
    · intro hall
      by_contra hne
      have hLf : L x = false := by cases hl : L x <;> simp_all
      rcases hnx.mp hLf with ⟨w, hw, hVt⟩
      have hVf := hall w hw
      rw [hVt] at hVf; cases hVf
  · rintro ⟨q, V, hV, hspec⟩
    refine ⟨q, complLang V, by simpa [CoClass, complLang_complLang] using hV, fun x => ?_⟩
    have hx := hspec x
    simp only [complLang, Bool.not_eq_true'] at hx ⊢
    constructor
    · intro hLf
      by_contra hno
      push Not at hno
      have hLt : L x = true := hx.mpr fun w hw => by
        have := hno w hw
        cases hv : V (pairWord x w) <;> simp_all
      rw [hLf] at hLt; cases hLt
    · rintro ⟨w, hw, hVf⟩
      by_contra hne
      have hLt : L x = true := by cases hl : L x <;> simp_all
      have hVt := hx.mp hLt w hw
      rw [hVf] at hVt; cases hVt

/-- Any class `C` embeds into `ExistsOp C` via dummy witnesses when closed under pullback. -/
theorem subset_existsOp {C : CompClass} (hC : ClosedBoolClass C) {L : Lang} (hL : C L) :
    ExistsOp C L := by
  refine ⟨PolyBound.const 0, fun z => L (fstWord z),
    hC.pullback ⟨fstWord, polyFn_fst polyFn_id, fun _ => rfl⟩ hL, fun x => ?_⟩
  constructor
  · intro hx; exact ⟨[], by simp, by simpa using hx⟩
  · rintro ⟨_, _, hw⟩; simpa using hw

/-- `ClosedBoolClass` transfers across `CoClass` (De Morgan duality). -/
theorem closedBoolClass_coClass {C : CompClass} (hC : ClosedBoolClass C) :
    ClosedBoolClass (CoClass C) where
  inPSubset := fun hL => hC.inPSubset (inP_compl hL)
  inter := fun {A B} hA hB => by
    have hEq : complLang (interLang A B) = unionLang (complLang A) (complLang B) := by
      funext x; simp [complLang, interLang, unionLang]
    change C (complLang (interLang A B))
    rw [hEq]; exact hC.union hA hB
  union := fun {A B} hA hB => by
    have hEq : complLang (unionLang A B) = interLang (complLang A) (complLang B) := by
      funext x; simp [complLang, interLang, unionLang]
    change C (complLang (unionLang A B))
    rw [hEq]; exact hC.inter hA hB
  pullback := fun {A B} hred hB => hC.pullback (polyManyOneRed_compl hred) hB

/-- `ClosedBoolClass` transfers across `ExistsOp`. -/
theorem closedBoolClass_existsOp {C : CompClass} (hC : ClosedBoolClass C) :
    ClosedBoolClass (ExistsOp C) where
  inPSubset := fun hL => subset_existsOp hC (hC.inPSubset hL)
  inter := fun {A B} hA hB => by
    rcases hA with ⟨qA, VA, hVA, hspecA⟩
    rcases hB with ⟨qB, VB, hVB, hspecB⟩
    let q := (qA.scale 2).add (qB.add (PolyBound.const 1))
    let projA : Word → Word := fun z =>
      pairWord (fstWord z) ((fstWord (sndWord z)).take (qA.eval (fstWord z).length))
    let projB : Word → Word := fun z =>
      pairWord (fstWord z) ((sndWord (sndWord z)).take (qB.eval (fstWord z).length))
    have hprojA : PolyFn projA :=
      (polyFn_pair (polyFn_fst polyFn_id)
        (polyFn_takeLen (polyFn_comp (polyFn_polyUnary qA) (polyFn_fst polyFn_id))
          (polyFn_fst (polyFn_snd polyFn_id)))).congr (fun z => by simp [projA])
    have hprojB : PolyFn projB :=
      (polyFn_pair (polyFn_fst polyFn_id)
        (polyFn_takeLen (polyFn_comp (polyFn_polyUnary qB) (polyFn_fst polyFn_id))
          (polyFn_snd (polyFn_snd polyFn_id)))).congr (fun z => by simp [projB])
    refine ⟨q, interLang (fun z => VA (projA z)) (fun z => VB (projB z)),
      hC.inter (hC.pullback ⟨projA, hprojA, fun _ => rfl⟩ hVA)
        (hC.pullback ⟨projB, hprojB, fun _ => rfl⟩ hVB), fun x => ?_⟩
    simp only [interLang, Bool.and_eq_true, hspecA, hspecB]
    constructor
    · rintro ⟨⟨wA, hwA, hVAt⟩, ⟨wB, hwB, hVBt⟩⟩
      refine ⟨pairWord wA wB, ?_, ?_, ?_⟩
      · have h1 := (qA.scale 2).eval_add_le (qB.add (PolyBound.const 1)) x.length
        have h2 := qB.eval_add_le (PolyBound.const 1) x.length
        simp only [PolyBound.eval_scale, PolyBound.eval_const] at h1 h2
        simp only [pairWord_length, q]; omega
      · simpa [projA, List.take_of_length_le hwA] using hVAt
      · simpa [projB, List.take_of_length_le hwB] using hVBt
    · rintro ⟨w, _, h1, h2⟩
      exact ⟨⟨(fstWord w).take (qA.eval x.length), List.length_take_le _ _, by simpa [projA] using h1⟩,
        ⟨(sndWord w).take (qB.eval x.length), List.length_take_le _ _, by simpa [projB] using h2⟩⟩
  union := fun {A B} hA hB => by
    rcases hA with ⟨qA, VA, hVA, hspecA⟩
    rcases hB with ⟨qB, VB, hVB, hspecB⟩
    let q := qA.add qB
    let projA : Word → Word := fun z =>
      pairWord (fstWord z) ((sndWord z).take (qA.eval (fstWord z).length))
    let projB : Word → Word := fun z =>
      pairWord (fstWord z) ((sndWord z).take (qB.eval (fstWord z).length))
    have hprojA : PolyFn projA :=
      (polyFn_pair (polyFn_fst polyFn_id)
        (polyFn_takeLen (polyFn_comp (polyFn_polyUnary qA) (polyFn_fst polyFn_id))
          (polyFn_snd polyFn_id))).congr (fun z => by simp [projA])
    have hprojB : PolyFn projB :=
      (polyFn_pair (polyFn_fst polyFn_id)
        (polyFn_takeLen (polyFn_comp (polyFn_polyUnary qB) (polyFn_fst polyFn_id))
          (polyFn_snd polyFn_id))).congr (fun z => by simp [projB])
    refine ⟨q, unionLang (fun z => VA (projA z)) (fun z => VB (projB z)),
      hC.union (hC.pullback ⟨projA, hprojA, fun _ => rfl⟩ hVA)
        (hC.pullback ⟨projB, hprojB, fun _ => rfl⟩ hVB), fun x => ?_⟩
    simp only [unionLang, Bool.or_eq_true, hspecA, hspecB]
    constructor
    · rintro (⟨wA, hwA, hVAt⟩ | ⟨wB, hwB, hVBt⟩)
      · refine ⟨wA, le_trans hwA (qA.le_add_left qB x.length), Or.inl ?_⟩
        simpa [projA, List.take_of_length_le hwA] using hVAt
      · refine ⟨wB, le_trans hwB (qA.le_add_right qB x.length), Or.inr ?_⟩
        simpa [projB, List.take_of_length_le hwB] using hVBt
    · rintro ⟨w, _, h1 | h2⟩
      · exact Or.inl ⟨w.take (qA.eval x.length), List.length_take_le _ _, by simpa [projA] using h1⟩
      · exact Or.inr ⟨w.take (qB.eval x.length), List.length_take_le _ _, by simpa [projB] using h2⟩
  pullback := fun {A B} hred hB => by
    rcases hred with ⟨f, hf, hspec⟩
    rcases hB with ⟨qB, VB, hVB, hspecB⟩
    obtain ⟨qf, hqf⟩ := hf.length_bound
    let q := qB.comp qf
    let proj : Word → Word := fun z =>
      pairWord (f (fstWord z)) ((sndWord z).take (qB.eval (f (fstWord z)).length))
    have hproj : PolyFn proj :=
      (polyFn_pair (polyFn_comp hf (polyFn_fst polyFn_id))
        (polyFn_takeLen (polyFn_comp (polyFn_polyUnary qB) (polyFn_comp hf (polyFn_fst polyFn_id)))
          (polyFn_snd polyFn_id))).congr (fun z => by simp [proj])
    refine ⟨q, fun z => VB (proj z), hC.pullback ⟨proj, hproj, fun _ => rfl⟩ hVB, fun x => ?_⟩
    rw [hspec x, hspecB (f x)]
    constructor
    · rintro ⟨w, hw, hVBt⟩
      refine ⟨w, le_trans hw (le_trans (qB.eval_mono (hqf x)) (qB.eval_comp_le qf x.length)), ?_⟩
      simpa [proj, List.take_of_length_le hw] using hVBt
    · rintro ⟨w, _, hVBt⟩
      exact ⟨w.take (qB.eval (f x).length), List.length_take_le _ _, by simpa [proj] using hVBt⟩

/-- Every level `InSigmaP m` satisfies `ClosedBoolClass`. -/
theorem closedBoolClass_inSigmaP (m : Nat) : ClosedBoolClass (InSigmaP m) := by
  induction m with
  | zero => exact closedBoolClass_inP
  | succ m ih => exact closedBoolClass_existsOp (closedBoolClass_coClass ih)

/-- Every dual level `InPiP m` satisfies `ClosedBoolClass`. -/
theorem closedBoolClass_inPiP (m : Nat) : ClosedBoolClass (InPiP m) :=
  closedBoolClass_coClass (closedBoolClass_inSigmaP m)

/-- `InNP` satisfies `ClosedBoolClass`. -/
theorem closedBoolClass_inNP : ClosedBoolClass InNP := closedBoolClass_inSigmaP 1

/-- `InSigmaP 2` satisfies `ClosedBoolClass`. -/
theorem closedBoolClass_inSigma2 : ClosedBoolClass (InSigmaP 2) := closedBoolClass_inSigmaP 2

/-- Existential projection collapses two adjacent existential blocks (`∃^p · ∃^p · C ⊆ ∃^p · C`). -/
theorem existsOp_idempotent {C : CompClass} (hC : ClosedBoolClass C) {L : Lang}
    (hL : ExistsOp (ExistsOp C) L) : ExistsOp C L := by
  rcases hL with ⟨q₁, M, ⟨q₂, V, hV, hspecM⟩, hspecL⟩
  let pairBound := (PolyBound.linear.scale 2).add (q₁.add (PolyBound.const 1))
  let q₂Comp := q₂.comp pairBound
  let q := (q₁.scale 2).add (q₂Comp.add (PolyBound.const 1))
  let proj : Word → Word := fun z =>
    let x := fstWord z
    let w₁ := (fstWord (sndWord z)).take (q₁.eval x.length)
    let w₂ := (sndWord (sndWord z)).take (q₂.eval (pairWord x w₁).length)
    pairWord (pairWord x w₁) w₂
  have hw₁Fn : PolyFn (fun z => (fstWord (sndWord z)).take (q₁.eval (fstWord z).length)) :=
    (polyFn_takeLen (polyFn_comp (polyFn_polyUnary q₁) (polyFn_fst polyFn_id))
      (polyFn_fst (polyFn_snd polyFn_id))).congr (fun z => by simp)
  have hxw₁Fn : PolyFn (fun z =>
      pairWord (fstWord z) ((fstWord (sndWord z)).take (q₁.eval (fstWord z).length))) :=
    polyFn_pair (polyFn_fst polyFn_id) hw₁Fn
  have hproj : PolyFn proj :=
    (polyFn_pair hxw₁Fn
      (polyFn_takeLen (polyFn_comp (polyFn_polyUnary q₂) hxw₁Fn)
        (polyFn_snd (polyFn_snd polyFn_id)))).congr (fun z => by simp [proj])
  refine ⟨q, fun z => V (proj z), hC.pullback ⟨proj, hproj, fun _ => rfl⟩ hV, fun x => ?_⟩
  rw [hspecL x]
  constructor
  · rintro ⟨w₁, hw₁, hM⟩
    obtain ⟨w₂, hw₂, hVt⟩ := (hspecM (pairWord x w₁)).mp hM
    refine ⟨pairWord w₁ w₂, ?_, ?_⟩
    · have hp : (pairWord x w₁).length ≤ pairBound.eval x.length := by
        have hA := (PolyBound.linear.scale 2).eval_add_le (q₁.add (PolyBound.const 1)) x.length
        have hB := q₁.eval_add_le (PolyBound.const 1) x.length
        simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at hA hB
        simp only [pairWord_length, pairBound]; omega
      have hq₂le : q₂.eval (pairWord x w₁).length ≤ q₂Comp.eval x.length :=
        le_trans (q₂.eval_mono hp) (q₂.eval_comp_le pairBound x.length)
      have hA := (q₁.scale 2).eval_add_le (q₂Comp.add (PolyBound.const 1)) x.length
      have hB := q₂Comp.eval_add_le (PolyBound.const 1) x.length
      simp only [PolyBound.eval_scale, PolyBound.eval_const] at hA hB
      simp only [pairWord_length, q]; omega
    · have hprojEq : proj (pairWord x (pairWord w₁ w₂)) = pairWord (pairWord x w₁) w₂ := by
        simp only [proj, fstWord_pairWord, sndWord_pairWord, List.take_of_length_le hw₁,
          List.take_of_length_le hw₂]
      dsimp only
      rw [hprojEq]; exact hVt
  · rintro ⟨w, _, hVt⟩
    let w₁ := (fstWord w).take (q₁.eval x.length)
    let w₂ := (sndWord w).take (q₂.eval (pairWord x w₁).length)
    refine ⟨w₁, List.length_take_le _ _,
      (hspecM (pairWord x w₁)).mpr ⟨w₂, List.length_take_le _ _, ?_⟩⟩
    have hEq : proj (pairWord x w) = pairWord (pairWord x w₁) w₂ := by simp [proj, w₁, w₂]
    rwa [← hEq]

/-- Monotonicity of `ExistsOp` in the base complexity class. -/
theorem existsOp_mono {C₁ C₂ : CompClass} (h : ∀ L, C₁ L → C₂ L) {L : Lang}
    (hL : ExistsOp C₁ L) : ExistsOp C₂ L := by
  rcases hL with ⟨q, V, hV, hspec⟩
  exact ⟨q, V, h V hV, hspec⟩

/-- `InPiP m ⊆ InSigmaP (m + 1)`. -/
theorem inPiP_subset_inSigmaP_succ (m : Nat) {L : Lang} (hL : InPiP m L) : InSigmaP (m + 1) L :=
  subset_existsOp (closedBoolClass_inPiP m) hL

/-- `InSigmaP m ⊆ InPiP (m + 1)`. -/
theorem inSigmaP_subset_inPiP_succ (m : Nat) {L : Lang} (hL : InSigmaP m L) : InPiP (m + 1) L :=
  inPiP_subset_inSigmaP_succ m (by simpa [InPiP, CoClass, complLang_complLang] using hL)

/-- `InSigmaP m ⊆ InSigmaP (m + 1)`. -/
theorem inSigmaP_subset_inSigmaP_succ : ∀ (m : Nat) {L : Lang}, InSigmaP m L → InSigmaP (m + 1) L
  | 0, _, hL => inPiP_subset_inSigmaP_succ 0 ((inPiP_zero_iff _).mpr hL)
  | m + 1, _, hL =>
      existsOp_mono (fun _ hV => inSigmaP_subset_inSigmaP_succ m hV) hL

/-- `InPiP m ⊆ InPiP (m + 1)`. -/
theorem inPiP_subset_inPiP_succ (m : Nat) {L : Lang} (hL : InPiP m L) : InPiP (m + 1) L :=
  inSigmaP_subset_inSigmaP_succ m hL

/-- `InSigmaP` is monotone in its level index (`m ≤ n → Σ_m^P ⊆ Σ_n^P`). -/
theorem inSigmaP_mono {m n : Nat} (hle : m ≤ n) {L : Lang} (hL : InSigmaP m L) : InSigmaP n L := by
  induction hle with
  | refl => exact hL
  | step _ ih => exact inSigmaP_subset_inSigmaP_succ _ ih

/-- `InPiP` is monotone in its level index (`m ≤ n → Π_m^P ⊆ Π_n^P`). -/
theorem inPiP_mono {m n : Nat} (hle : m ≤ n) {L : Lang} (hL : InPiP m L) : InPiP n L :=
  inSigmaP_mono hle hL

end PNP.CK96
