/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Terse, Superterse, Verbose, and Bounded-Enumerable Sets (Core Model)

This module establishes the concrete clocked oracle-program foundation and core bounded-query
theorems of Richard Beigel, William I. Gasarch, John Gill, and James C. Owings Jr.,
*Terse, Superterse, and Verbose Sets* (*Information and Computation* 103(1):68–85, 1993,
doi:10.1006/inco.1993.1014; polynomial-time companion: A. Amir and W. I. Gasarch,
*3rd IEEE Structure in Complexity Theory Conference*, 1988).

## Architecture

1. **Concrete value algebra (`Val`) and polynomial bounds (`PolyBound`):**
   Binary words (`Word := List Bool`), natural numbers (LSB-first binary), lists, fixed-arity
   tuples `Fin n → Word`, and membership bitvectors `Fin n → Bool` embed canonically into `Val`
   with exact round-trip and bit-size bounds.
2. **Concrete clocked syntactic oracle programs (`OracleProg`):**
   A compact 11-constructor inductive AST (`nil`, `bit`, `var`, `unOp`, `binOp`, `cond`, `letIn`,
   `foldList`, `foldNat`, `query`, `sim`) equipped with an injective Gödel numbering
   (`encodeProg` / `decodeProg`), a fuel-indexed big-step evaluator `evalCore` tracking exact
   step counts, exact adaptive oracle queries, and bit-level value-size costs (`v.size ≤ steps`),
   and a compositional `EvalTo` judgment.
3. **Complexity classes and bounded-query predicates:**
   Defines `InP`, `InNP`, `InE`, `PolyManyOneReduces`, `InPSelective`,
   `ComputesTupleInQueries`, `IsPTerse`, `IsPSuperterse`, `IsPVerbose`, and `IsPBoundedEnum`
   over the unified syntactic model `OracleProg`.
4. **Oracle-free `2^q`-path simulation (`bggo93_queries_implies_oracle_free_enum`):**
   For every oracle `X` (even undecidable) and every polynomial-time machine `M` computing
   `(A x_0, …, A x_{n-1})` with at most `q` adaptive queries to `X`, replaying `M` over all
   `2^q` oracle-answer bitstrings produces an oracle-free polynomial-time `(n, 2^q)`-enumerator.
   Consequently `¬ IsPSuperterse A` yields `∃ n ≥ 1, IsPBoundedEnum n (2 ^ (n - 1)) A`.
5. **`p`-selective sets are `p`-verbose (`bggo93_pSelective_implies_pVerbose`):**
   Iterative bucket-refinement pivot-partition sort (`bucketPivotSort`) orders any `n` inputs
   under a (possibly non-transitive) polynomial-time tournament selector so that `A`-members
   form a contiguous prefix, after which binary search locates the cut in
   `Nat.clog 2 (n + 1)` adaptive queries to `A`.
-/

namespace PNP.BGGO93TerseSuperterseEnumCore

/-! ## Section 1: Words, Languages, Oracles, and Polynomial Bounds -/

/-- A binary word represented as a list of Boolean bits. -/
abbrev Word := List Bool

/-- A decision language over binary words. -/
abbrev Language := Word → Bool

/-- An oracle answering membership queries on binary words. -/
abbrev Oracle := Word → Bool

/-- A concrete polynomial bound `m ↦ coeff * (m + 1) ^ deg + coeff`. -/
structure PolyBound where
  -- Leading multiplicative and additive constant.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluate a polynomial bound at input size `m`. -/
def PolyBound.eval (p : PolyBound) (m : Nat) : Nat :=
  p.coeff * (m + 1) ^ p.deg + p.coeff

/-- Constant polynomial bound `m ↦ 2 * c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `m ↦ c * (m + 1) + c`. -/
def PolyBound.linear (c : Nat) : PolyBound := ⟨c, 1⟩

/-- Pointwise upper-bound sum of two polynomial bounds. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Pointwise upper-bound product of two polynomial bounds. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨2 * p.coeff * q.coeff + p.coeff + q.coeff, p.deg + q.deg⟩

/-- Scale a polynomial bound by a constant factor `k`. -/
def PolyBound.scale (k : Nat) (p : PolyBound) : PolyBound :=
  ⟨k * p.coeff, p.deg⟩

/-- Composition upper bound for polynomial bounds: `p.eval (q.eval m) ≤ (p.comp q).eval m`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (2 * q.coeff + 1) ^ p.deg + p.coeff, p.deg * q.deg⟩

/-- `PolyBound.eval` is monotone in its argument. -/
theorem PolyBound.mono (p : PolyBound) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  unfold PolyBound.eval; have hp : (a + 1) ^ p.deg ≤ (b + 1) ^ p.deg := Nat.pow_le_pow_left (by omega) p.deg
  exact Nat.add_le_add_right (Nat.mul_le_mul_left p.coeff hp) p.coeff

/-- Every constant `c` is bounded by `(PolyBound.const c).eval m`. -/
theorem PolyBound.le_const (c m : Nat) : c ≤ (PolyBound.const c).eval m := by
  simp [PolyBound.const, PolyBound.eval]

/-- `PolyBound.add` upper-bounds the sum of two polynomial bounds. -/
theorem PolyBound.add_le (p q : PolyBound) (m : Nat) :
    p.eval m + q.eval m ≤ (p.add q).eval m := by
  unfold PolyBound.eval PolyBound.add
  dsimp only; have h1 : (m + 1) ^ p.deg ≤ (m + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _); have h2 : (m + 1) ^ q.deg ≤ (m + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _); have hm1 := Nat.mul_le_mul_left p.coeff h1
  have hm2 := Nat.mul_le_mul_left q.coeff h2; rw [Nat.add_mul]
  omega

/-- `PolyBound.scale` equals scalar multiplication of `PolyBound.eval`. -/
theorem PolyBound.scale_eval (k : Nat) (p : PolyBound) (m : Nat) :
    k * p.eval m = (p.scale k).eval m := by
  simp [PolyBound.scale, PolyBound.eval, Nat.mul_add, Nat.mul_assoc]

/-- `PolyBound.mul` upper-bounds the product of two polynomial bounds. -/
theorem PolyBound.mul_le (p q : PolyBound) (m : Nat) :
    p.eval m * q.eval m ≤ (p.mul q).eval m := by
  unfold PolyBound.eval PolyBound.mul
  dsimp only
  set A := (m + 1) ^ p.deg
  set B := (m + 1) ^ q.deg; have hA : 1 ≤ A := Nat.one_le_pow _ _ (by omega)
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hAB : (m + 1) ^ (p.deg + q.deg) = A * B := by simp [A, B, Nat.pow_add]
  rw [hAB]
  have h1 : A + B ≤ A * B + 1 := by nlinarith
  have h2 : (p.coeff * A + p.coeff) * (q.coeff * B + q.coeff) =
      p.coeff * q.coeff * (A * B + A + B + 1) := by ring
  rw [h2]
  have h3 : p.coeff * q.coeff * (A * B + A + B + 1) ≤
      p.coeff * q.coeff * (2 * (A * B) + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : p.coeff * q.coeff * (2 * (A * B) + 2) =
      2 * p.coeff * q.coeff * (A * B) + 2 * p.coeff * q.coeff := by ring
  rw [h4] at h3
  have h5 : 2 * p.coeff * q.coeff * (A * B) + 2 * p.coeff * q.coeff ≤
      (2 * p.coeff * q.coeff + p.coeff + q.coeff) * (A * B) +
      (2 * p.coeff * q.coeff + p.coeff + q.coeff) := by
    have : (2 * p.coeff * q.coeff + p.coeff + q.coeff) * (A * B) =
        2 * p.coeff * q.coeff * (A * B) + (p.coeff + q.coeff) * (A * B) := by ring
    omega
  exact le_trans h3 h5

/-- `PolyBound.comp` upper-bounds the composition of two polynomial bounds. -/
theorem PolyBound.comp_le (p q : PolyBound) (m : Nat) :
    p.eval (q.eval m) ≤ (p.comp q).eval m := by
  unfold PolyBound.eval PolyBound.comp
  dsimp only
  have h1 : q.eval m + 1 ≤ (2 * q.coeff + 1) * (m + 1) ^ q.deg := by
    unfold PolyBound.eval; have hpow : 1 ≤ (m + 1) ^ q.deg := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have h2 : (q.eval m + 1) ^ p.deg ≤ ((2 * q.coeff + 1) * (m + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left h1 p.deg
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm q.deg p.deg] at h2
  have h3 : p.coeff * (q.eval m + 1) ^ p.deg ≤
      p.coeff * ((2 * q.coeff + 1) ^ p.deg * (m + 1) ^ (p.deg * q.deg)) :=
    Nat.mul_le_mul_left p.coeff h2
  have h4 : p.coeff * ((2 * q.coeff + 1) ^ p.deg * (m + 1) ^ (p.deg * q.deg)) =
      (p.coeff * (2 * q.coeff + 1) ^ p.deg) * (m + 1) ^ (p.deg * q.deg) := by ring
  rw [h4] at h3
  have h5 : p.coeff * (q.eval m + 1) ^ p.deg + p.coeff ≤
      (p.coeff * (2 * q.coeff + 1) ^ p.deg + p.coeff) * (m + 1) ^ (p.deg * q.deg) +
      (p.coeff * (2 * q.coeff + 1) ^ p.deg + p.coeff) := by
    have hdist : (p.coeff * (2 * q.coeff + 1) ^ p.deg + p.coeff) * (m + 1) ^ (p.deg * q.deg) =
        p.coeff * (2 * q.coeff + 1) ^ p.deg * (m + 1) ^ (p.deg * q.deg) +
        p.coeff * (m + 1) ^ (p.deg * q.deg) := by ring
    rw [hdist]; omega
  simpa [PolyBound.eval] using h5

/-! ## Section 2: Concrete Value Algebra `Val` and Encodings -/

/-- Structured binary-tree values manipulated by clocked oracle programs. -/
inductive Val : Type where
  -- Empty list / zero / unit sentinel.
  | nil : Val
  -- Single Boolean bit.
  | bit (b : Bool) : Val
  -- Ordered pair constructor.
  | pair (a b : Val) : Val
  deriving DecidableEq, Repr

/-- Exact structural tree size of a value (always at least `1`). -/
def Val.size : Val → Nat
  | .nil => 1
  | .bit _ => 1
  | .pair a b => 1 + a.size + b.size

/-- Every value has size at least `1`. -/
theorem Val.size_pos (v : Val) : 1 ≤ v.size := by
  cases v with
  | nil => simp [Val.size]
  | bit _ => simp [Val.size]
  | pair _ _ => simp [Val.size]; omega

/-- Truthiness predicate on values (`bit true` and `pair _ _` are truthy). -/
def Val.isTrue : Val → Bool
  | .bit true => true
  | .pair _ _ => true
  | _ => false

/-- Encode a binary word `List Bool` into `Val`. -/
def wordToVal : Word → Val
  | [] => .nil
  | b :: bs => .pair (.bit b) (wordToVal bs)

/-- Decode a binary word from `Val`. -/
def valToWord : Val → Word
  | .pair (.bit b) rest => b :: valToWord rest
  | _ => []

/-- Round-trip decoding of `wordToVal`. -/
@[simp] theorem valToWord_wordToVal (w : Word) : valToWord (wordToVal w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [wordToVal, valToWord, ih]

/-- Exact size of `wordToVal w`. -/
@[simp] theorem size_wordToVal (w : Word) : (wordToVal w).size = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [wordToVal, Val.size, ih]; omega

/-- Length of `valToWord v` is bounded by `v.size`. -/
theorem length_valToWord_le (v : Val) : (valToWord v).length ≤ v.size := by
  induction v with
  | nil => simp [valToWord, Val.size]
  | bit _ => simp [valToWord, Val.size]
  | pair a b _ ihb =>
    cases a with
    | bit _ => simp [valToWord, Val.size]; omega
    | nil => simp [valToWord, Val.size]
    | pair _ _ => simp [valToWord, Val.size]

/-- Encode a natural number into `Val` in LSB-first binary representation. -/
def natToVal (n : Nat) : Val :=
  if _h : n = 0 then .nil
  else .pair (.bit (n % 2 == 1)) (natToVal (n / 2))
termination_by n
decreasing_by omega

/-- Decode a natural number from LSB-first binary `Val`. -/
def valToNat : Val → Nat
  | .pair (.bit b) rest => (if b then 1 else 0) + 2 * valToNat rest
  | _ => 0

/-- `natToVal 0 = .nil`. -/
@[simp] theorem natToVal_zero : natToVal 0 = .nil := by
  rw [natToVal]; simp

/-- Unfolding equation for `natToVal` on positive naturals. -/
theorem natToVal_of_ne_zero {n : Nat} (h : n ≠ 0) :
    natToVal n = .pair (.bit (n % 2 == 1)) (natToVal (n / 2)) := by
  rw [natToVal]; simp [h]

/-- Round-trip decoding of `natToVal`. -/
@[simp] theorem valToNat_natToVal (n : Nat) : valToNat (natToVal n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [valToNat]
    · rw [natToVal_of_ne_zero h0, valToNat, ih (n / 2) (by omega)]
      by_cases hodd : n % 2 = 1
      · simp [hodd]; omega
      · have hev : n % 2 = 0 := by omega
        simp [hev]; omega

/-- Every `valToNat v` is strictly below `2 ^ v.size`. -/
theorem valToNat_lt_two_pow_size (v : Val) : valToNat v < 2 ^ v.size := by
  induction v with
  | nil => simp [valToNat, Val.size]
  | bit _ => simp [valToNat, Val.size]
  | pair a b _ ihb =>
    cases a with
    | bit flag =>
      simp only [valToNat, Val.size]
      have hpow : 2 ^ (1 + 1 + b.size) = 4 * 2 ^ b.size := by
        have : 1 + 1 + b.size = b.size + 2 := by omega
        rw [this, Nat.pow_add]; ring
      rw [hpow]
      cases flag <;> simp <;> omega
    | nil => simp only [valToNat]; exact Nat.two_pow_pos _
    | pair _ _ => simp only [valToNat]; exact Nat.two_pow_pos _

/-- Bit-size bound: if `n < 2 ^ k` then `(natToVal n).size ≤ 2 * k + 1`. -/
theorem size_natToVal_le_of_lt_pow : ∀ (k n : Nat), n < 2 ^ k → (natToVal n).size ≤ 2 * k + 1
  | 0, n, h => by
    have hn : n = 0 := by simp at h; omega
    subst hn; simp [Val.size]
  | k + 1, n, h => by
    by_cases h0 : n = 0
    · subst h0; simp [Val.size]
    · rw [natToVal_of_ne_zero h0, Val.size, Val.size]; have hdiv : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      have ih := size_natToVal_le_of_lt_pow k (n / 2) hdiv; omega

/-- Linear fallback size bound `(natToVal n).size ≤ 2 * n + 1`. -/
theorem size_natToVal_le_linear (n : Nat) : (natToVal n).size ≤ 2 * n + 1 :=
  size_natToVal_le_of_lt_pow n n Nat.lt_two_pow_self

/-- Logarithmic size bound `(natToVal n).size ≤ 2 * (Nat.log 2 n + 1) + 1`. -/
theorem size_natToVal_le_log (n : Nat) : (natToVal n).size ≤ 2 * (Nat.log 2 n + 1) + 1 :=
  size_natToVal_le_of_lt_pow _ _ (Nat.lt_pow_succ_log_self (by omega) n)

/-- Encode a list of values as a right-nested `Val.pair` spine terminated by `.nil`. -/
def listToVal : List Val → Val
  | [] => .nil
  | v :: vs => .pair v (listToVal vs)

/-- Decode a right-nested `Val.pair` spine into a `List Val`. -/
def valToList : Val → List Val
  | .pair hd tl => hd :: valToList tl
  | _ => []

/-- Round-trip decoding of `listToVal`. -/
@[simp] theorem valToList_listToVal (vs : List Val) : valToList (listToVal vs) = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [listToVal, valToList, ih]

/-- Exact size formula for `listToVal`. -/
theorem size_listToVal (vs : List Val) :
    (listToVal vs).size = 1 + vs.length + (vs.map Val.size).sum := by
  induction vs with
  | nil => simp [listToVal, Val.size]
  | cons v vs ih => simp [listToVal, Val.size, ih]; omega

/-- Length of `valToList v` is bounded by `v.size`. -/
theorem length_valToList_le (v : Val) : (valToList v).length ≤ v.size := by
  induction v with
  | nil => simp [valToList, Val.size]
  | bit _ => simp [valToList, Val.size]
  | pair a b _ ihb => simp [valToList, Val.size]; have := a.size_pos; omega

/-- Encode an `n`-tuple of words `Fin n → Word` into `Val`. -/
def tupleToVal (n : Nat) (xs : Fin n → Word) : Val :=
  listToVal ((List.finRange n).map (fun i => wordToVal (xs i)))

/-- Encode a membership bitvector `Fin n → Bool` into `Val`. -/
def vecToVal (n : Nat) (v : Fin n → Bool) : Val :=
  wordToVal ((List.finRange n).map v)

/-- Decode a membership bitvector `Fin n → Bool` from `Val`. -/
def valToVec (n : Nat) (val : Val) : Fin n → Bool :=
  fun i => (valToWord val).getD i.val false

/-- Round-trip decoding of `vecToVal`. -/
@[simp] theorem valToVec_vecToVal (n : Nat) (v : Fin n → Bool) :
    valToVec n (vecToVal n v) = v := by
  funext i
  simp [valToVec, vecToVal, List.getD_eq_getElem?_getD, i.isLt]

/-- Decode a list of `n`-bit membership vectors from `Val`. -/
def valToVecList (n : Nat) (val : Val) : List (Fin n → Bool) :=
  (valToList val).map (valToVec n)

/-- Convert a natural `u` into its `k`-bit LSB-first Boolean list. -/
def bitsOfNat (k u : Nat) : List Bool :=
  (List.range k).map (fun i => u.testBit i)

/-- Length of `bitsOfNat k u` is `k`. -/
@[simp] theorem length_bitsOfNat (k u : Nat) : (bitsOfNat k u).length = k := by
  simp [bitsOfNat]

/-- Convert a Boolean list (LSB-first) back to a natural number `< 2 ^ bs.length`. -/
def natOfBits : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- `natOfBits bs < 2 ^ bs.length`. -/
theorem natOfBits_lt (bs : List Bool) : natOfBits bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [natOfBits]
  | cons b bs ih =>
    simp only [natOfBits, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Bit lookup on `natOfBits bs`. -/
theorem testBit_natOfBits (bs : List Bool) (i : Nat) :
    (natOfBits bs).testBit i = bs.getD i false := by
  induction bs generalizing i with
  | nil => simp [natOfBits]
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [natOfBits, List.getD_cons_zero, Nat.testBit_zero]
      cases b <;> simp
    | succ j =>
      simp only [natOfBits, List.getD_cons_succ, Nat.testBit_succ]
      have hdiv : ((if b then 1 else 0) + 2 * natOfBits bs) / 2 = natOfBits bs := by
        cases b
        · simp
        · simp; omega
      rw [hdiv, ih]

/-- Every Boolean list of length `k` equals `bitsOfNat k (natOfBits bs)`. -/
theorem bitsOfNat_natOfBits (bs : List Bool) :
    bitsOfNat bs.length (natOfBits bs) = bs := by
  apply List.ext_getElem
  · simp
  · intro i _ h2
    simp only [bitsOfNat, List.getElem_map, List.getElem_range]; rw [testBit_natOfBits]
    simp [List.getD_eq_getElem?_getD, h2]

/-! ## Section 3: Concrete Syntactic Clocked Oracle Programs & Gödel Numbering -/

/-- Unary elementary operations on `Val`. -/
inductive UnOp : Type where
  -- Left projection `fst`.
  | fst : UnOp
  -- Right projection `snd`.
  | snd : UnOp
  -- Test whether a value is a `.pair`.
  | isPair : UnOp
  -- Structural size encoded via `natToVal`.
  | valSize : UnOp
  -- Integer halving `n / 2`.
  | natDiv2 : UnOp
  -- Cantor unpairing `n ↦ pair (unpair n).1 (unpair n).2`.
  | natUnpair : UnOp
  -- Boolean negation of `Val.isTrue`.
  | boolNot : UnOp
  deriving DecidableEq, Repr

/-- Semantics of a unary operation on `Val`. -/
def UnOp.apply : UnOp → Val → Val
  | .fst, .pair a _ => a
  | .fst, _ => .nil
  | .snd, .pair _ b => b
  | .snd, _ => .nil
  | .isPair, .pair _ _ => .bit true
  | .isPair, _ => .bit false
  | .valSize, v => natToVal v.size
  | .natDiv2, v => natToVal (valToNat v / 2)
  | .natUnpair, v =>
      let up := Nat.unpair (valToNat v)
      .pair (natToVal up.1) (natToVal up.2)
  | .boolNot, v => .bit (!v.isTrue)

/-- Numerical tag for `UnOp` (in `{0, …, 6}`). -/
def UnOp.code : UnOp → Nat
  | .fst => 0 | .snd => 1 | .isPair => 2 | .valSize => 3
  | .natDiv2 => 4 | .natUnpair => 5 | .boolNot => 6

/-- Decoder for `UnOp.code`. -/
def UnOp.ofCode : Nat → Option UnOp
  | 0 => some .fst | 1 => some .snd | 2 => some .isPair | 3 => some .valSize
  | 4 => some .natDiv2 | 5 => some .natUnpair | 6 => some .boolNot | _ => none

/-- Round-trip decoding of `UnOp.code`. -/
@[simp] theorem UnOp.ofCode_code (op : UnOp) : UnOp.ofCode op.code = some op := by
  cases op <;> rfl

/-- Binary elementary operations on `Val`. -/
inductive BinOp : Type where
  -- Ordered pair constructor `pair a b`.
  | pair : BinOp
  -- Structural equality test `a = b`.
  | eqVal : BinOp
  -- Natural addition `a + b`.
  | natAdd : BinOp
  -- Truncated natural subtraction `a - b`.
  | natSub : BinOp
  -- Natural multiplication `a * b`.
  | natMul : BinOp
  -- Strict order comparison `a < b`.
  | natLt : BinOp
  -- Bit test `a.testBit b`.
  | natTestBit : BinOp
  deriving DecidableEq, Repr

/-- Semantics of a binary operation on `Val`. -/
def BinOp.apply : BinOp → Val → Val → Val
  | .pair, a, b => .pair a b
  | .eqVal, a, b => .bit (decide (a = b))
  | .natAdd, a, b => natToVal (valToNat a + valToNat b)
  | .natSub, a, b => natToVal (valToNat a - valToNat b)
  | .natMul, a, b => natToVal (valToNat a * valToNat b)
  | .natLt, a, b => .bit (decide (valToNat a < valToNat b))
  | .natTestBit, a, b => .bit ((valToNat a).testBit (valToNat b))

/-- Numerical tag for `BinOp` (in `{0, …, 6}`). -/
def BinOp.code : BinOp → Nat
  | .pair => 0 | .eqVal => 1 | .natAdd => 2 | .natSub => 3
  | .natMul => 4 | .natLt => 5 | .natTestBit => 6

/-- Decoder for `BinOp.code`. -/
def BinOp.ofCode : Nat → Option BinOp
  | 0 => some .pair | 1 => some .eqVal | 2 => some .natAdd | 3 => some .natSub
  | 4 => some .natMul | 5 => some .natLt | 6 => some .natTestBit | _ => none

/-- Round-trip decoding of `BinOp.code`. -/
@[simp] theorem BinOp.ofCode_code (op : BinOp) : BinOp.ofCode op.code = some op := by
  cases op <;> rfl

/-- Concrete 11-constructor syntactic AST for clocked oracle programs over `Val`. -/
inductive OracleProg : Type where
  -- Constant `.nil`.
  | nil : OracleProg
  -- Constant Boolean bit `.bit b`.
  | bit (b : Bool) : OracleProg
  -- Lexical environment lookup at de Bruijn index `idx` (deep-copy cost).
  | var (idx : Nat) : OracleProg
  -- Unary value/ALU operation.
  | unOp (op : UnOp) (e : OracleProg) : OracleProg
  -- Binary value/ALU operation.
  | binOp (op : BinOp) (a b : OracleProg) : OracleProg
  -- Conditional branch `if c.isTrue then t else f`.
  | cond (c t f : OracleProg) : OracleProg
  -- Lexical binding `let x = rhs in body`.
  | letIn (rhs body : OracleProg) : OracleProg
  -- Bounded fold over a list value: `step` runs in `elem :: acc :: env`.
  | foldList (xs init step : OracleProg) : OracleProg
  -- Bounded fold for `0 .. bound - 1`: `step` runs in `natToVal k :: acc :: env`.
  | foldNat (bound init step : OracleProg) : OracleProg
  -- Adaptive oracle query on `valToWord arg`.
  | query (arg : OracleProg) : OracleProg
  -- Oracle-free universal simulation of `decodeProg code` on `arg` with answer tape `ans`
  -- and explicit step budget `budget`.
  | sim (code arg ans budget : OracleProg) : OracleProg
  deriving DecidableEq, Repr

/-- Convenience constructor for `.binOp .pair`. -/
abbrev OracleProg.pair (a b : OracleProg) : OracleProg := .binOp .pair a b
/-- Convenience constructor for `.unOp .fst`. -/
abbrev OracleProg.fst (e : OracleProg) : OracleProg := .unOp .fst e
/-- Convenience constructor for `.unOp .snd`. -/
abbrev OracleProg.snd (e : OracleProg) : OracleProg := .unOp .snd e
/-- Convenience constructor for `.unOp .isPair`. -/
abbrev OracleProg.isPair (e : OracleProg) : OracleProg := .unOp .isPair e
/-- Convenience constructor for `.unOp .valSize`. -/
abbrev OracleProg.valSize (e : OracleProg) : OracleProg := .unOp .valSize e
/-- Convenience constructor for `.unOp .natDiv2`. -/
abbrev OracleProg.natDiv2 (e : OracleProg) : OracleProg := .unOp .natDiv2 e
/-- Convenience constructor for `.unOp .natUnpair`. -/
abbrev OracleProg.natUnpair (e : OracleProg) : OracleProg := .unOp .natUnpair e
/-- Convenience constructor for `.unOp .boolNot`. -/
abbrev OracleProg.boolNot (e : OracleProg) : OracleProg := .unOp .boolNot e
/-- Convenience constructor for `.binOp .eqVal`. -/
abbrev OracleProg.eqVal (a b : OracleProg) : OracleProg := .binOp .eqVal a b
/-- Convenience constructor for `.binOp .natAdd`. -/
abbrev OracleProg.natAdd (a b : OracleProg) : OracleProg := .binOp .natAdd a b
/-- Convenience constructor for `.binOp .natSub`. -/
abbrev OracleProg.natSub (a b : OracleProg) : OracleProg := .binOp .natSub a b
/-- Convenience constructor for `.binOp .natMul`. -/
abbrev OracleProg.natMul (a b : OracleProg) : OracleProg := .binOp .natMul a b
/-- Convenience constructor for `.binOp .natLt`. -/
abbrev OracleProg.natLt (a b : OracleProg) : OracleProg := .binOp .natLt a b
/-- Convenience constructor for `.binOp .natTestBit`. -/
abbrev OracleProg.natTestBit (a b : OracleProg) : OracleProg := .binOp .natTestBit a b

/-- Predicate asserting that an `OracleProg` contains no `query` instructions. -/
def OracleProg.OracleFree : OracleProg → Prop
  | .nil | .bit _ | .var _ => True
  | .unOp _ e => e.OracleFree
  | .binOp _ a b | .letIn a b => a.OracleFree ∧ b.OracleFree
  | .cond a b c | .foldList a b c | .foldNat a b c => a.OracleFree ∧ b.OracleFree ∧ c.OracleFree
  | .query _ => False
  | .sim a b c d => a.OracleFree ∧ b.OracleFree ∧ c.OracleFree ∧ d.OracleFree

/-- Total injective Gödel numbering `encodeProg : OracleProg → Nat` (all codes `≥ 1`). -/
def encodeProg : OracleProg → Nat
  | .nil => 11 * 0 + 0 + 1
  | .bit false => 11 * 0 + 1 + 1
  | .bit true => 11 * 1 + 1 + 1
  | .var idx => 11 * idx + 2 + 1
  | .unOp op e => 11 * Nat.pair op.code (encodeProg e) + 3 + 1
  | .binOp op a b => 11 * Nat.pair op.code (Nat.pair (encodeProg a) (encodeProg b)) + 4 + 1
  | .cond c t f => 11 * Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)) + 5 + 1
  | .letIn r b => 11 * Nat.pair (encodeProg r) (encodeProg b) + 6 + 1
  | .foldList x i s => 11 * Nat.pair (encodeProg x) (Nat.pair (encodeProg i) (encodeProg s)) + 7 + 1
  | .foldNat b i s => 11 * Nat.pair (encodeProg b) (Nat.pair (encodeProg i) (encodeProg s)) + 8 + 1
  | .query e => 11 * encodeProg e + 9 + 1
  | .sim a b c d =>
      11 * Nat.pair (Nat.pair (encodeProg a) (encodeProg b))
                    (Nat.pair (encodeProg c) (encodeProg d)) + 10 + 1

private theorem unpair_l_lt {q n : Nat} (hq : q < n) : (Nat.unpair q).1 < n :=
  lt_of_le_of_lt (Nat.unpair_left_le q) hq

private theorem unpair_r_lt {q n : Nat} (hq : q < n) : (Nat.unpair q).2 < n :=
  lt_of_le_of_lt (Nat.unpair_right_le q) hq

/-- Total Gödel decoder `decodeProg : Nat → Option OracleProg`, left-inverse to `encodeProg`. -/
def decodeProg (n : Nat) : Option OracleProg :=
  if _h0 : n = 0 then none
  else
    let m := n - 1
    let q := m / 11
    let tag := m % 11; have hq : q < n := by omega
    match tag with
    | 0 => if q = 0 then some .nil else none
    | 1 => if q = 0 then some (.bit false) else if q = 1 then some (.bit true) else none
    | 2 => some (.var q)
    | 3 =>
      let oe := Nat.unpair q
      match UnOp.ofCode oe.1, decodeProg oe.2 with
      | some op, some e => some (.unOp op e)
      | _, _ => none
    | 4 =>
      let oab := Nat.unpair q
      let ab := Nat.unpair oab.2
      match BinOp.ofCode oab.1, decodeProg ab.1, decodeProg ab.2 with
      | some op, some a, some b => some (.binOp op a b)
      | _, _, _ => none
    | 5 =>
      let ctf := Nat.unpair q
      let tf := Nat.unpair ctf.2
      match decodeProg ctf.1, decodeProg tf.1, decodeProg tf.2 with
      | some c, some t, some f => some (.cond c t f)
      | _, _, _ => none
    | 6 =>
      let rb := Nat.unpair q
      match decodeProg rb.1, decodeProg rb.2 with
      | some r, some b => some (.letIn r b)
      | _, _ => none
    | 7 =>
      let xis := Nat.unpair q
      let is_ := Nat.unpair xis.2
      match decodeProg xis.1, decodeProg is_.1, decodeProg is_.2 with
      | some x, some i, some s => some (.foldList x i s)
      | _, _, _ => none
    | 8 =>
      let bis := Nat.unpair q
      let is_ := Nat.unpair bis.2
      match decodeProg bis.1, decodeProg is_.1, decodeProg is_.2 with
      | some b, some i, some s => some (.foldNat b i s)
      | _, _, _ => none
    | 9 => (decodeProg q).map .query
    | 10 =>
      let abcd := Nat.unpair q
      let ab := Nat.unpair abcd.1
      let cd := Nat.unpair abcd.2
      match decodeProg ab.1, decodeProg ab.2, decodeProg cd.1, decodeProg cd.2 with
      | some a, some b, some c, some d => some (.sim a b c d)
      | _, _, _, _ => none
    | _ => none
termination_by n
decreasing_by
  all_goals
    first
    | exact hq
    | exact unpair_l_lt hq
    | exact unpair_r_lt hq
    | exact unpair_l_lt (unpair_r_lt hq)
    | exact unpair_r_lt (unpair_r_lt hq)
    | exact unpair_l_lt (unpair_l_lt hq)
    | exact unpair_r_lt (unpair_l_lt hq)

/-- Exact round-trip decoding for `encodeProg`. -/
@[simp] theorem decodeProg_encodeProg (p : OracleProg) : decodeProg (encodeProg p) = some p := by
  induction p with
  | nil => rw [encodeProg, decodeProg]; simp
  | bit b => cases b <;> (rw [encodeProg, decodeProg]; simp)
  | var idx => rw [encodeProg, decodeProg]; simp; omega
  | unOp op e ihe => rw [encodeProg, decodeProg]; simp [Nat.mul_add_div, ihe]
  | binOp op a b iha ihb => rw [encodeProg, decodeProg]; simp [Nat.mul_add_div, iha, ihb]
  | cond c t f ihc iht ihf => rw [encodeProg, decodeProg]; simp [Nat.mul_add_div, ihc, iht, ihf]
  | letIn r b ihr ihb => rw [encodeProg, decodeProg]; simp [Nat.mul_add_div, ihr, ihb]
  | foldList x i s ihx ihi ihs => rw [encodeProg, decodeProg]; simp [Nat.mul_add_div, ihx, ihi, ihs]
  | foldNat b i s ihb ihi ihs => rw [encodeProg, decodeProg]; simp [Nat.mul_add_div, ihb, ihi, ihs]
  | query e ihe => rw [encodeProg, decodeProg]; simp [Nat.mul_add_div, ihe]
  | sim a b c d iha ihb ihc ihd => rw [encodeProg, decodeProg]; simp [Nat.mul_add_div, iha, ihb, ihc, ihd]

/-! ## Section 4: Fuel-Indexed Evaluator, Invariants, and Compositional `EvalTo` -/

/-- Outcome of evaluating a clocked `OracleProg` within a fuel budget. -/
structure EvalRes where
  -- Output value.
  val : Val
  -- Exact number of elementary steps consumed (`1 ≤ steps ≤ fuel`).
  steps : Nat
  -- Exact number of adaptive oracle queries made (always `0` when `X = none`).
  queries : Nat
  -- Remaining oracle-answer tape (used only in oracle-free replay mode `X = none`).
  remAns : List Bool
  deriving DecidableEq, Repr

mutual
/-- Fuel-indexed evaluator for `OracleProg`.
Every terminating run satisfies `1 ≤ res.steps ≤ fuel` and `res.val.size ≤ res.steps`. -/
def evalCore (X : Option Oracle) (ans : List Bool) (env : List Val)
    (p : OracleProg) (fuel : Nat) : Option EvalRes :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match p with
    | .nil => some ⟨.nil, 1, 0, ans⟩
    | .bit b => some ⟨.bit b, 1, 0, ans⟩
    | .var idx =>
      let v := env.getD idx .nil
      let cost := 1 + v.size
      if cost ≤ f + 1 then some ⟨v, cost, 0, ans⟩ else none
    | .unOp op e =>
      match evalCore X ans env e f with
      | none => none
      | some re =>
        let out := op.apply re.val
        let cost := 1 + re.steps + out.size
        if cost ≤ f + 1 then some ⟨out, cost, re.queries, re.remAns⟩ else none
    | .binOp op a b =>
      match evalCore X ans env a f with
      | none => none
      | some ra =>
        if ra.steps ≤ f then
          match evalCore X ra.remAns env b (f - ra.steps) with
          | none => none
          | some rb =>
            let out := op.apply ra.val rb.val
            let cost := 1 + ra.steps + rb.steps + out.size
            if cost ≤ f + 1 then
              some ⟨out, cost, ra.queries + rb.queries, rb.remAns⟩
            else none
        else none
    | .cond c t fBr =>
      match evalCore X ans env c f with
      | none => none
      | some rc =>
        if rc.steps ≤ f then
          let branch := if rc.val.isTrue then t else fBr
          match evalCore X rc.remAns env branch (f - rc.steps) with
          | none => none
          | some rb => some ⟨rb.val, 1 + rc.steps + rb.steps, rc.queries + rb.queries, rb.remAns⟩
        else none
    | .letIn rhs body =>
      match evalCore X ans env rhs f with
      | none => none
      | some rr =>
        if rr.steps ≤ f then
          match evalCore X rr.remAns (rr.val :: env) body (f - rr.steps) with
          | none => none
          | some rb => some ⟨rb.val, 1 + rr.steps + rb.steps, rr.queries + rb.queries, rb.remAns⟩
        else none
    | .foldList xs init step =>
      match evalCore X ans env xs f with
      | none => none
      | some rx =>
        if rx.steps ≤ f then
          match evalCore X rx.remAns env init (f - rx.steps) with
          | none => none
          | some ri =>
            if rx.steps + ri.steps ≤ f then
              match evalFoldList X ri.remAns env step (valToList rx.val) ri.val
                      (f - rx.steps - ri.steps) with
              | none => none
              | some rf =>
                some ⟨rf.val, 1 + rx.steps + ri.steps + rf.steps,
                      rx.queries + ri.queries + rf.queries, rf.remAns⟩
            else none
        else none
    | .foldNat bound init step =>
      match evalCore X ans env bound f with
      | none => none
      | some rb =>
        if rb.steps ≤ f then
          match evalCore X rb.remAns env init (f - rb.steps) with
          | none => none
          | some ri =>
            if rb.steps + ri.steps ≤ f then
              match evalFoldNat X ri.remAns env step 0 (valToNat rb.val) ri.val
                      (f - rb.steps - ri.steps) with
              | none => none
              | some rf =>
                some ⟨rf.val, 1 + rb.steps + ri.steps + rf.steps,
                      rb.queries + ri.queries + rf.queries, rf.remAns⟩
            else none
        else none
    | .query arg =>
      match evalCore X ans env arg f with
      | none => none
      | some ra =>
        match X with
        | some O => some ⟨.bit (O (valToWord ra.val)), 1 + ra.steps, ra.queries + 1, ra.remAns⟩
        | none => some ⟨.bit (ra.remAns.headD false), 1 + ra.steps, ra.queries, ra.remAns.tail⟩
    | .sim code arg ansE budget =>
      match evalCore X ans env code f with
      | none => none
      | some r1 =>
        if r1.steps ≤ f then
          match evalCore X r1.remAns env arg (f - r1.steps) with
          | none => none
          | some r2 =>
            if r1.steps + r2.steps ≤ f then
              match evalCore X r2.remAns env ansE (f - r1.steps - r2.steps) with
              | none => none
              | some r3 =>
                if r1.steps + r2.steps + r3.steps ≤ f then
                  match evalCore X r3.remAns env budget
                          (f - r1.steps - r2.steps - r3.steps) with
                  | none => none
                  | some r4 =>
                    let b := valToNat r4.val
                    let used := r1.steps + r2.steps + r3.steps + r4.steps
                    if _h4 : used + b + 2 ≤ f then
                      let out :=
                        match decodeProg (valToNat r1.val) with
                        | none => Val.pair (.bit false) .nil
                        | some pInner =>
                          match evalCore none (valToWord r3.val) [r2.val] pInner b with
                          | none => Val.pair (.bit false) .nil
                          | some rIn => Val.pair (.bit true) rIn.val
                      some ⟨out, 1 + used + b + 2,
                            r1.queries + r2.queries + r3.queries + r4.queries, r4.remAns⟩
                    else none
                else none
            else none
        else none
termination_by (fuel, 1)
decreasing_by
  all_goals
    simp only [Prod.lex_iff]; exact Or.inl (by omega)

/-- Fuel-indexed fold loop over a decoded list of values. -/
def evalFoldList (X : Option Oracle) (ans : List Bool) (env : List Val)
    (step : OracleProg) (elems : List Val) (acc : Val) (fuel : Nat) : Option EvalRes :=
  match elems with
  | [] => some ⟨acc, 0, 0, ans⟩
  | hd :: tl =>
    match fuel with
    | 0 => none
    | f + 1 =>
      match evalCore X ans (hd :: acc :: env) step f with
      | none => none
      | some rs =>
        if rs.steps ≤ f then
          match evalFoldList X rs.remAns env step tl rs.val (f - rs.steps) with
          | none => none
          | some rt => some ⟨rt.val, 1 + rs.steps + rt.steps, rs.queries + rt.queries, rt.remAns⟩
        else none
termination_by (fuel, 0)
decreasing_by
  all_goals
    simp only [Prod.lex_iff]; exact Or.inl (by omega)

/-- Fuel-indexed bounded counter loop over `k, k + 1, …, k + count - 1`. -/
def evalFoldNat (X : Option Oracle) (ans : List Bool) (env : List Val)
    (step : OracleProg) (k count : Nat) (acc : Val) (fuel : Nat) : Option EvalRes :=
  match count with
  | 0 => some ⟨acc, 0, 0, ans⟩
  | c + 1 =>
    match fuel with
    | 0 => none
    | f + 1 =>
      match evalCore X ans (natToVal k :: acc :: env) step f with
      | none => none
      | some rs =>
        if rs.steps ≤ f then
          match evalFoldNat X rs.remAns env step (k + 1) c rs.val (f - rs.steps) with
          | none => none
          | some rt => some ⟨rt.val, 1 + rs.steps + rt.steps, rs.queries + rt.queries, rt.remAns⟩
        else none
termination_by (fuel, 0)
decreasing_by
  all_goals
    simp only [Prod.lex_iff]; exact Or.inl (by omega)
end

/-- Combined step-bound, value-size, and fuel-monotonicity invariants for `evalCore`,
`evalFoldList`, and `evalFoldNat`. -/
private theorem eval_invariants :
    ∀ (fuel : Nat),
      (∀ X ans env p res, evalCore X ans env p fuel = some res →
        1 ≤ res.steps ∧ res.steps ≤ fuel ∧ res.val.size ≤ res.steps ∧
        (X = none → res.queries = 0 ∧ (ans = [] → res.remAns = [])) ∧
        ∀ fuel', res.steps ≤ fuel' → evalCore X ans env p fuel' = some res) ∧
      (∀ X ans env step elems acc res, evalFoldList X ans env step elems acc fuel = some res →
        res.steps ≤ fuel ∧ res.val.size ≤ max acc.size res.steps ∧
        (X = none → res.queries = 0 ∧ (ans = [] → res.remAns = [])) ∧
        ∀ fuel', res.steps ≤ fuel' → evalFoldList X ans env step elems acc fuel' = some res) ∧
      (∀ X ans env step k count acc res,
        evalFoldNat X ans env step k count acc fuel = some res →
        res.steps ≤ fuel ∧ res.val.size ≤ max acc.size res.steps ∧
        (X = none → res.queries = 0 ∧ (ans = [] → res.remAns = [])) ∧
        ∀ fuel', res.steps ≤ fuel' →
          evalFoldNat X ans env step k count acc fuel' = some res) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    have ihCore := fun f hf => (ih f hf).1
    have ihFL := fun f hf => (ih f hf).2.1; have ihFN := fun f hf => (ih f hf).2.2
    have hFL : ∀ X ans env step elems acc res,
        evalFoldList X ans env step elems acc fuel = some res →
        res.steps ≤ fuel ∧ res.val.size ≤ max acc.size res.steps ∧
        (X = none → res.queries = 0 ∧ (ans = [] → res.remAns = [])) ∧
        ∀ fuel', res.steps ≤ fuel' → evalFoldList X ans env step elems acc fuel' = some res := by
      intro X ans env step elems acc res h
      cases elems with
      | nil =>
        simp [evalFoldList] at h; rcases h with rfl; dsimp only
        exact ⟨Nat.zero_le _, by simp, fun _ => ⟨rfl, fun h0 => h0⟩, fun _ _ => by simp [evalFoldList]⟩
      | cons hd tl =>
        cases fuel with | zero => simp [evalFoldList] at h | succ f =>
          simp only [evalFoldList] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i rs hrs
          (split at h <;> try simp only [reduceCtorEq] at h); rename_i hs
          (split at h <;> try simp only [reduceCtorEq] at h); rename_i rt hrt
          simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
          have ⟨h1s, h2s, hszs, hns, hms⟩ := ihCore f (by omega) _ _ _ _ _ hrs
          have ⟨h2t, hszt, hnt, hmt⟩ := ihFL (f - rs.steps) (by omega) _ _ _ _ _ _ _ hrt
          refine ⟨by omega, by omega, fun hX => ⟨by have := (hns hX).1; have := (hnt hX).1; omega,
            fun h0 => (hnt hX).2 ((hns hX).2 h0)⟩, fun f' hf' => ?_⟩
          cases f' with | zero => omega | succ g =>
            simp only [evalFoldList, hms g (by omega)]; have hg : rs.steps ≤ g := by omega
            simp only [hg, ↓reduceIte, hmt (g - rs.steps) (by omega)]
    have hFN : ∀ X ans env step k count acc res,
        evalFoldNat X ans env step k count acc fuel = some res →
        res.steps ≤ fuel ∧ res.val.size ≤ max acc.size res.steps ∧
        (X = none → res.queries = 0 ∧ (ans = [] → res.remAns = [])) ∧
        ∀ fuel', res.steps ≤ fuel' →
          evalFoldNat X ans env step k count acc fuel' = some res := by
      intro X ans env step k count acc res h
      cases count with
      | zero =>
        simp [evalFoldNat] at h; rcases h with rfl; dsimp only
        exact ⟨Nat.zero_le _, by simp, fun _ => ⟨rfl, fun h0 => h0⟩, fun _ _ => by simp [evalFoldNat]⟩
      | succ c =>
        cases fuel with | zero => simp [evalFoldNat] at h | succ f =>
          simp only [evalFoldNat] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i rs hrs
          (split at h <;> try simp only [reduceCtorEq] at h); rename_i hs
          (split at h <;> try simp only [reduceCtorEq] at h); rename_i rt hrt
          simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
          have ⟨h1s, h2s, hszs, hns, hms⟩ := ihCore f (by omega) _ _ _ _ _ hrs
          have ⟨h2t, hszt, hnt, hmt⟩ := ihFN (f - rs.steps) (by omega) _ _ _ _ _ _ _ _ hrt
          refine ⟨by omega, by omega, fun hX => ⟨by have := (hns hX).1; have := (hnt hX).1; omega,
            fun h0 => (hnt hX).2 ((hns hX).2 h0)⟩, fun f' hf' => ?_⟩
          cases f' with | zero => omega | succ g =>
            simp only [evalFoldNat, hms g (by omega)]; have hg : rs.steps ≤ g := by omega
            simp only [hg, ↓reduceIte, hmt (g - rs.steps) (by omega)]
    refine ⟨?_, hFL, hFN⟩
    intro X ans env p res h
    cases fuel with | zero => simp [evalCore] at h | succ f =>
      cases p with
      | nil =>
        simp [evalCore] at h; rcases h with rfl; dsimp only
        exact ⟨by omega, by omega, by simp [Val.size], fun _ => ⟨rfl, fun h0 => h0⟩, fun f' hf' => by
          cases f' with | zero => omega | succ _ => simp [evalCore]⟩
      | bit b =>
        simp [evalCore] at h; rcases h with rfl; dsimp only
        exact ⟨by omega, by omega, by simp [Val.size], fun _ => ⟨rfl, fun h0 => h0⟩, fun f' hf' => by
          cases f' with | zero => omega | succ _ => simp [evalCore]⟩
      | var idx =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i hcost
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        refine ⟨by omega, hcost, by omega, fun _ => ⟨rfl, fun h0 => h0⟩, fun f' hf' => ?_⟩
        cases f' with | zero => omega | succ g =>
          simp only [evalCore]; have hg : 1 + (env.getD idx Val.nil).size ≤ g + 1 := by omega
          simp only [hg, ↓reduceIte]
      | unOp op e =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i re hre
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hcost
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        have ⟨_, _, _, hne, hme⟩ := ihCore f (by omega) _ _ _ _ _ hre
        refine ⟨by omega, hcost, by omega, hne, fun f' hf' => ?_⟩
        cases f' with | zero => omega | succ g =>
          simp only [evalCore, hme g (by omega)]; have hg : 1 + re.steps + (op.apply re.val).size ≤ g + 1 := by omega
          simp only [hg, ↓reduceIte]
      | binOp op a b =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i ra hra
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i ha
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i rb hrb
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hcost
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        have ⟨_, _, _, hna, hma⟩ := ihCore f (by omega) _ _ _ _ _ hra
        have ⟨_, _, _, hnb, hmb⟩ := ihCore (f - ra.steps) (by omega) _ _ _ _ _ hrb
        refine ⟨by omega, hcost, by omega,
          fun hX => ⟨by have := (hna hX).1; have := (hnb hX).1; omega,
            fun h0 => (hnb hX).2 ((hna hX).2 h0)⟩, fun f' hf' => ?_⟩
        cases f' with | zero => omega | succ g =>
          simp only [evalCore, hma g (by omega)]; have hg1 : ra.steps ≤ g := by omega
          simp only [hg1, ↓reduceIte, hmb (g - ra.steps) (by omega)]
          have hg2 : 1 + ra.steps + rb.steps + (op.apply ra.val rb.val).size ≤ g + 1 := by omega
          simp only [hg2, ↓reduceIte]
      | cond c t fBr =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i rc hrc
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hc
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i rb hrb
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        have ⟨_, _, _, hnc, hmc⟩ := ihCore f (by omega) _ _ _ _ _ hrc
        have ⟨_, h2b, hszb, hnb, hmb⟩ := ihCore (f - rc.steps) (by omega) _ _ _ _ _ hrb
        refine ⟨by omega, by omega, by omega,
          fun hX => ⟨by have := (hnc hX).1; have := (hnb hX).1; omega,
            fun h0 => (hnb hX).2 ((hnc hX).2 h0)⟩, fun f' hf' => ?_⟩
        cases f' with | zero => omega | succ g =>
          simp only [evalCore, hmc g (by omega)]; have hg : rc.steps ≤ g := by omega
          simp only [hg, ↓reduceIte, hmb (g - rc.steps) (by omega)]
      | letIn rhs body =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i rr hrr
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hr
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i rb hrb
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        have ⟨_, _, _, hnr, hmr⟩ := ihCore f (by omega) _ _ _ _ _ hrr
        have ⟨_, h2b, hszb, hnb, hmb⟩ := ihCore (f - rr.steps) (by omega) _ _ _ _ _ hrb
        refine ⟨by omega, by omega, by omega,
          fun hX => ⟨by have := (hnr hX).1; have := (hnb hX).1; omega,
            fun h0 => (hnb hX).2 ((hnr hX).2 h0)⟩, fun f' hf' => ?_⟩
        cases f' with | zero => omega | succ g =>
          simp only [evalCore, hmr g (by omega)]; have hg : rr.steps ≤ g := by omega
          simp only [hg, ↓reduceIte, hmb (g - rr.steps) (by omega)]
      | foldList xs init step =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i rx hrx
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hx
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i ri hri
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hi
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i rf hrf
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        have ⟨_, _, _, hnx, hmx⟩ := ihCore f (by omega) _ _ _ _ _ hrx
        have ⟨_, _, hszi, hni, hmi⟩ := ihCore (f - rx.steps) (by omega) _ _ _ _ _ hri
        have ⟨h2f, hszf, hnf, hmf⟩ := ihFL (f - rx.steps - ri.steps) (by omega) _ _ _ _ _ _ _ hrf
        refine ⟨by omega, by omega, by omega,
          fun hX => ⟨by have := (hnx hX).1; have := (hni hX).1; have := (hnf hX).1; omega,
            fun h0 => (hnf hX).2 ((hni hX).2 ((hnx hX).2 h0))⟩, fun f' hf' => ?_⟩
        cases f' with | zero => omega | succ g =>
          simp only [evalCore, hmx g (by omega)]; have hg1 : rx.steps ≤ g := by omega
          simp only [hg1, ↓reduceIte, hmi (g - rx.steps) (by omega)]; have hg2 : rx.steps + ri.steps ≤ g := by omega
          simp only [hg2, ↓reduceIte, hmf (g - rx.steps - ri.steps) (by omega)]
      | foldNat bound init step =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i rb hrb
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hb
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i ri hri
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hi
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i rf hrf
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        have ⟨_, _, _, hnb, hmb⟩ := ihCore f (by omega) _ _ _ _ _ hrb
        have ⟨_, _, hszi, hni, hmi⟩ := ihCore (f - rb.steps) (by omega) _ _ _ _ _ hri
        have ⟨h2f, hszf, hnf, hmf⟩ := ihFN (f - rb.steps - ri.steps) (by omega) _ _ _ _ _ _ _ _ hrf
        refine ⟨by omega, by omega, by omega,
          fun hX => ⟨by have := (hnb hX).1; have := (hni hX).1; have := (hnf hX).1; omega,
            fun h0 => (hnf hX).2 ((hni hX).2 ((hnb hX).2 h0))⟩, fun f' hf' => ?_⟩
        cases f' with | zero => omega | succ g =>
          simp only [evalCore, hmb g (by omega)]; have hg1 : rb.steps ≤ g := by omega
          simp only [hg1, ↓reduceIte, hmi (g - rb.steps) (by omega)]; have hg2 : rb.steps + ri.steps ≤ g := by omega
          simp only [hg2, ↓reduceIte, hmf (g - rb.steps - ri.steps) (by omega)]
      | query arg =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i ra hra
        have ⟨_, h2a, _, hna, hma⟩ := ihCore f (by omega) _ _ _ _ _ hra
        cases X with
        | some O =>
          simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
          refine ⟨by omega, by omega, by simp [Val.size], (fun hX => by cases hX), fun f' hf' => ?_⟩
          cases f' with | zero => omega | succ g => simp [evalCore, hma g (by omega)]
        | none =>
          simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
          refine ⟨by omega, by omega, by simp [Val.size],
            fun _ => ⟨(hna rfl).1, fun h0 => by rw [(hna rfl).2 h0]; rfl⟩, fun f' hf' => ?_⟩
          cases f' with | zero => omega | succ g => simp [evalCore, hma g (by omega)]
      | sim code arg ansE budget =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i r1 hr1
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i h1
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i r2 hr2
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i h2
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i r3 hr3
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i h3
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i r4 hr4
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i h4
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        have ⟨_, _, _, hn1, hm1⟩ := ihCore f (by omega) _ _ _ _ _ hr1
        have ⟨_, _, _, hn2, hm2⟩ := ihCore (f - r1.steps) (by omega) _ _ _ _ _ hr2
        have ⟨_, _, _, hn3, hm3⟩ := ihCore (f - r1.steps - r2.steps) (by omega) _ _ _ _ _ hr3
        have ⟨_, _, _, hn4, hm4⟩ :=
          ihCore (f - r1.steps - r2.steps - r3.steps) (by omega) _ _ _ _ _ hr4
        have hszOut :
            (match decodeProg (valToNat r1.val) with
              | none => Val.pair (.bit false) .nil
              | some pInner =>
                match evalCore none (valToWord r3.val) [r2.val] pInner (valToNat r4.val) with
                | none => Val.pair (.bit false) .nil
                | some rIn => Val.pair (.bit true) rIn.val).size ≤
            1 + (r1.steps + r2.steps + r3.steps + r4.steps) + valToNat r4.val + 2 := by
          cases hd : decodeProg (valToNat r1.val) with
          | none => simp [Val.size]; omega
          | some pInner =>
            dsimp only
            cases hin : evalCore none (valToWord r3.val) [r2.val] pInner (valToNat r4.val) with
            | none => simp [Val.size]; omega
            | some rIn =>
              have ⟨_, h2in, hszin, _, _⟩ := ihCore (valToNat r4.val) (by omega) _ _ _ _ _ hin
              simp [Val.size]; omega
        refine ⟨by omega, by omega, hszOut,
          fun hX => ⟨by have := (hn1 hX).1; have := (hn2 hX).1; have := (hn3 hX).1; have := (hn4 hX).1; omega,
            fun h0 => (hn4 hX).2 ((hn3 hX).2 ((hn2 hX).2 ((hn1 hX).2 h0)))⟩, fun f' hf' => ?_⟩
        cases f' with | zero => omega | succ g =>
          simp only [evalCore, hm1 g (by omega)]; have hg1 : r1.steps ≤ g := by omega
          simp only [hg1, ↓reduceIte, hm2 (g - r1.steps) (by omega)]; have hg2 : r1.steps + r2.steps ≤ g := by omega
          simp only [hg2, ↓reduceIte, hm3 (g - r1.steps - r2.steps) (by omega)]
          have hg3 : r1.steps + r2.steps + r3.steps ≤ g := by omega
          simp only [hg3, ↓reduceIte, hm4 (g - r1.steps - r2.steps - r3.steps) (by omega)]
          have hg4 : r1.steps + r2.steps + r3.steps + r4.steps + valToNat r4.val + 2 ≤ g := by
            omega
          simp only [hg4, ↓reduceDIte]

/-- Step-count lower/upper bound for `evalCore`. -/
theorem evalCore_steps_bounds {X ans env p fuel res}
    (h : evalCore X ans env p fuel = some res) :
    1 ≤ res.steps ∧ res.steps ≤ fuel :=
  ⟨((eval_invariants fuel).1 X ans env p res h).1,
   ((eval_invariants fuel).1 X ans env p res h).2.1⟩

/-- Every output value produced by `evalCore` has size at most the steps consumed. -/
theorem evalCore_size_le_steps {X ans env p fuel res}
    (h : evalCore X ans env p fuel = some res) :
    res.val.size ≤ res.steps :=
  ((eval_invariants fuel).1 X ans env p res h).2.2.1

/-- In oracle-free mode (`X = none`, `ans = []`), `evalCore` always makes `0` queries and leaves
`remAns` empty. -/
theorem evalCore_none_zero_queries {env p fuel res}
    (h : evalCore none [] env p fuel = some res) :
    res.queries = 0 ∧ res.remAns = [] :=
  let h0 := ((eval_invariants fuel).1 none [] env p res h).2.2.2.1 rfl
  ⟨h0.1, h0.2 rfl⟩

/-- Fuel monotonicity and exact-fuel sufficiency for `evalCore`. -/
theorem evalCore_mono {X ans env p fuel fuel' res}
    (h : evalCore X ans env p fuel = some res) (hle : res.steps ≤ fuel') :
    evalCore X ans env p fuel' = some res :=
  ((eval_invariants fuel).1 X ans env p res h).2.2.2.2 fuel' hle

/-- Fuel monotonicity from `fuel ≤ fuel'` for `evalCore`. -/
theorem evalCore_mono_le {X ans env p fuel fuel' res}
    (h : evalCore X ans env p fuel = some res) (hle : fuel ≤ fuel') :
    evalCore X ans env p fuel' = some res :=
  evalCore_mono h (le_trans (evalCore_steps_bounds h).2 hle)

/-- **Exact Oracle-Replay Theorem (with arbitrary trailing tape `extra`):**
Every terminating oracle execution `evalCore (some X) [] env p fuel = some res` leaves `remAns`
empty and admits a concrete oracle-answer bitstring `ans` of length `res.queries` such that for
every trailing bit-list `extra`, oracle-free replay `evalCore none (ans ++ extra) env p fuel`
produces the exact same output value and step count, makes `0` queries, and leaves `extra`
untouched. -/
theorem evalCore_replay_suffix :
    ∀ (fuel : Nat),
      (∀ X env p res,
        evalCore (some X) [] env p fuel = some res →
        res.remAns = [] ∧
        ∃ ans : List Bool, ans.length = res.queries ∧
          ∀ extra : List Bool,
            evalCore none (ans ++ extra) env p fuel =
              some ⟨res.val, res.steps, 0, extra⟩) ∧
      (∀ X env step elems acc res,
        evalFoldList (some X) [] env step elems acc fuel = some res →
        res.remAns = [] ∧
        ∃ ans : List Bool, ans.length = res.queries ∧
          ∀ extra : List Bool,
            evalFoldList none (ans ++ extra) env step elems acc fuel =
              some ⟨res.val, res.steps, 0, extra⟩) ∧
      (∀ X env step k count acc res,
        evalFoldNat (some X) [] env step k count acc fuel = some res →
        res.remAns = [] ∧
        ∃ ans : List Bool, ans.length = res.queries ∧
          ∀ extra : List Bool,
            evalFoldNat none (ans ++ extra) env step k count acc fuel =
              some ⟨res.val, res.steps, 0, extra⟩) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    have ihC := fun f hf => (ih f hf).1
    have ihFL := fun f hf => (ih f hf).2.1; have ihFN := fun f hf => (ih f hf).2.2
    have hFL : ∀ X env step elems acc res,
        evalFoldList (some X) [] env step elems acc fuel = some res →
        res.remAns = [] ∧
        ∃ ans : List Bool, ans.length = res.queries ∧
          ∀ extra : List Bool,
            evalFoldList none (ans ++ extra) env step elems acc fuel =
              some ⟨res.val, res.steps, 0, extra⟩ := by
      intro X env step elems acc res h
      cases elems with
      | nil =>
        simp [evalFoldList] at h; rcases h with rfl; dsimp only
        exact ⟨rfl, [], rfl, fun extra => by simp [evalFoldList]⟩
      | cons hd tl =>
        cases fuel with | zero => simp [evalFoldList] at h | succ f =>
          simp only [evalFoldList] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i rs hrs
          (split at h <;> try simp only [reduceCtorEq] at h); rename_i hs
          (split at h <;> try simp only [reduceCtorEq] at h); rename_i rt hrt
          simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
          obtain ⟨hrem1, a1, hl1, hr1⟩ := ihC f (by omega) _ _ _ _ hrs; rw [hrem1] at hrt
          obtain ⟨hrem2, a2, hl2, hr2⟩ := ihFL (f - rs.steps) (by omega) _ _ _ _ _ _ hrt
          refine ⟨hrem2, a1 ++ a2, by simp [hl1, hl2], fun extra => ?_⟩
          simp only [evalFoldList, List.append_assoc, hr1 (a2 ++ extra), hs, ↓reduceIte, hr2 extra]
    have hFN : ∀ X env step k count acc res,
        evalFoldNat (some X) [] env step k count acc fuel = some res →
        res.remAns = [] ∧
        ∃ ans : List Bool, ans.length = res.queries ∧
          ∀ extra : List Bool,
            evalFoldNat none (ans ++ extra) env step k count acc fuel =
              some ⟨res.val, res.steps, 0, extra⟩ := by
      intro X env step k count acc res h
      cases count with
      | zero =>
        simp [evalFoldNat] at h; rcases h with rfl; dsimp only
        exact ⟨rfl, [], rfl, fun extra => by simp [evalFoldNat]⟩
      | succ c =>
        cases fuel with | zero => simp [evalFoldNat] at h | succ f =>
          simp only [evalFoldNat] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i rs hrs
          (split at h <;> try simp only [reduceCtorEq] at h); rename_i hs
          (split at h <;> try simp only [reduceCtorEq] at h); rename_i rt hrt
          simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
          obtain ⟨hrem1, a1, hl1, hr1⟩ := ihC f (by omega) _ _ _ _ hrs; rw [hrem1] at hrt
          obtain ⟨hrem2, a2, hl2, hr2⟩ := ihFN (f - rs.steps) (by omega) _ _ _ _ _ _ _ hrt
          refine ⟨hrem2, a1 ++ a2, by simp [hl1, hl2], fun extra => ?_⟩
          simp only [evalFoldNat, List.append_assoc, hr1 (a2 ++ extra), hs, ↓reduceIte, hr2 extra]
    refine ⟨?_, hFL, hFN⟩
    intro X env p res h
    cases fuel with | zero => simp [evalCore] at h | succ f =>
      cases p with
      | nil =>
        simp [evalCore] at h; rcases h with rfl; dsimp only; exact ⟨rfl, [], rfl, fun extra => by simp [evalCore]⟩
      | bit _ =>
        simp [evalCore] at h; rcases h with rfl; dsimp only; exact ⟨rfl, [], rfl, fun extra => by simp [evalCore]⟩
      | var _ =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i hc
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        exact ⟨rfl, [], rfl, fun extra => by simp only [evalCore, List.nil_append, hc, ↓reduceIte]⟩
      | unOp _ e =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i re hre
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hc
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        obtain ⟨hreme, ae, hle, hre'⟩ := ihC f (by omega) _ _ _ _ hre
        exact ⟨hreme, ae, hle, fun extra => by simp only [evalCore, hre' extra, hc, ↓reduceIte]⟩
      | binOp _ a b =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i ra hra
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i ha
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i rb hrb
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hc
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        obtain ⟨hrem1, a1, hl1, hr1⟩ := ihC f (by omega) _ _ _ _ hra; rw [hrem1] at hrb
        obtain ⟨hrem2, a2, hl2, hr2⟩ := ihC (f - ra.steps) (by omega) _ _ _ _ hrb
        refine ⟨hrem2, a1 ++ a2, by simp [hl1, hl2], fun extra => ?_⟩
        simp only [evalCore, List.append_assoc, hr1 (a2 ++ extra), ha, ↓reduceIte, hr2 extra, hc]
      | cond c t fBr =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i rc hrc
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hc
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i rb hrb
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        obtain ⟨hrem1, a1, hl1, hr1⟩ := ihC f (by omega) _ _ _ _ hrc; rw [hrem1] at hrb
        obtain ⟨hrem2, a2, hl2, hr2⟩ := ihC (f - rc.steps) (by omega) _ _ _ _ hrb
        refine ⟨hrem2, a1 ++ a2, by simp [hl1, hl2], fun extra => ?_⟩
        simp only [evalCore, List.append_assoc, hr1 (a2 ++ extra), hc, ↓reduceIte, hr2 extra]
      | letIn rhs body =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i rr hrr
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hr
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i rb hrb
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        obtain ⟨hrem1, a1, hl1, hr1⟩ := ihC f (by omega) _ _ _ _ hrr; rw [hrem1] at hrb
        obtain ⟨hrem2, a2, hl2, hr2⟩ := ihC (f - rr.steps) (by omega) _ _ _ _ hrb
        refine ⟨hrem2, a1 ++ a2, by simp [hl1, hl2], fun extra => ?_⟩
        simp only [evalCore, List.append_assoc, hr1 (a2 ++ extra), hr, ↓reduceIte, hr2 extra]
      | foldList xs init step =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i rx hrx
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hx
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i ri hri
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hi
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i rf hrf
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        obtain ⟨hrem1, a1, hl1, hr1⟩ := ihC f (by omega) _ _ _ _ hrx; rw [hrem1] at hri
        obtain ⟨hrem2, a2, hl2, hr2⟩ := ihC (f - rx.steps) (by omega) _ _ _ _ hri; rw [hrem2] at hrf
        obtain ⟨hrem3, a3, hl3, hr3⟩ := ihFL (f - rx.steps - ri.steps) (by omega) _ _ _ _ _ _ hrf
        refine ⟨hrem3, a1 ++ a2 ++ a3, by simp [hl1, hl2, hl3]; omega, fun extra => ?_⟩
        simp only [evalCore, List.append_assoc, hr1 (a2 ++ (a3 ++ extra)), hx, ↓reduceIte,
          hr2 (a3 ++ extra), hi, hr3 extra]
      | foldNat bound init step =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i rb hrb
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hb
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i ri hri
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i hi
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i rf hrf
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        obtain ⟨hrem1, a1, hl1, hr1⟩ := ihC f (by omega) _ _ _ _ hrb; rw [hrem1] at hri
        obtain ⟨hrem2, a2, hl2, hr2⟩ := ihC (f - rb.steps) (by omega) _ _ _ _ hri; rw [hrem2] at hrf
        obtain ⟨hrem3, a3, hl3, hr3⟩ := ihFN (f - rb.steps - ri.steps) (by omega) _ _ _ _ _ _ _ hrf
        refine ⟨hrem3, a1 ++ a2 ++ a3, by simp [hl1, hl2, hl3]; omega, fun extra => ?_⟩
        simp only [evalCore, List.append_assoc, hr1 (a2 ++ (a3 ++ extra)), hb, ↓reduceIte,
          hr2 (a3 ++ extra), hi, hr3 extra]
      | query arg =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i ra hra
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        obtain ⟨hrema, aa, hla, hra'⟩ := ihC f (by omega) _ _ _ _ hra
        refine ⟨hrema, aa ++ [X (valToWord ra.val)], by simp [hla], fun extra => ?_⟩
        simp only [evalCore, List.append_assoc, List.cons_append, List.nil_append,
          hra' (X (valToWord ra.val) :: extra)]
        rfl
      | sim code arg ansE budget =>
        simp only [evalCore] at h; (split at h <;> try simp only [reduceCtorEq] at h); rename_i r1 hr1
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i h1
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i r2 hr2
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i h2
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i r3 hr3
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i h3
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i r4 hr4
        (split at h <;> try simp only [reduceCtorEq] at h); rename_i h4
        simp only [Option.some.injEq] at h; rcases h with rfl; dsimp only
        obtain ⟨hrem1, a1, hl1, hrep1⟩ := ihC f (by omega) _ _ _ _ hr1; rw [hrem1] at hr2
        obtain ⟨hrem2, a2, hl2, hrep2⟩ := ihC (f - r1.steps) (by omega) _ _ _ _ hr2; rw [hrem2] at hr3
        obtain ⟨hrem3, a3, hl3, hrep3⟩ := ihC (f - r1.steps - r2.steps) (by omega) _ _ _ _ hr3; rw [hrem3] at hr4
        obtain ⟨hrem4, a4, hl4, hrep4⟩ :=
          ihC (f - r1.steps - r2.steps - r3.steps) (by omega) _ _ _ _ hr4
        refine ⟨hrem4, a1 ++ a2 ++ a3 ++ a4, by simp [hl1, hl2, hl3, hl4]; omega, fun extra => ?_⟩
        simp only [evalCore, List.append_assoc, hrep1 (a2 ++ (a3 ++ (a4 ++ extra))), h1, ↓reduceIte,
          hrep2 (a3 ++ (a4 ++ extra)), h2, hrep3 (a4 ++ extra), h3, hrep4 extra]
        simp only [h4, ↓reduceDIte]

/-- Direct corollary of `evalCore_replay_suffix` for `evalCore`. -/
theorem evalCore_replay {X env p fuel res}
    (h : evalCore (some X) [] env p fuel = some res) :
    ∃ ans : List Bool, ans.length = res.queries ∧
      ∀ extra : List Bool,
        evalCore none (ans ++ extra) env p fuel = some ⟨res.val, res.steps, 0, extra⟩ :=
  ((evalCore_replay_suffix fuel).1 X env p res h).2

/-! ### Compositional Big-Step Judgment `EvalTo` -/

/-- Big-step fuel-sufficient evaluation judgment: `p` evaluates in `steps` steps and `qs` queries
to `v` whenever `fuel ≥ steps`. -/
def EvalTo (X : Option Oracle) (ans : List Bool) (env : List Val) (p : OracleProg)
    (v : Val) (steps qs : Nat) (remAns : List Bool) : Prop :=
  ∀ fuel, steps ≤ fuel → evalCore X ans env p fuel = some ⟨v, steps, qs, remAns⟩

/-- Extract `EvalTo` from any single terminating `evalCore` call. -/
theorem evalTo_of_evalCore {X ans env p fuel res}
    (h : evalCore X ans env p fuel = some res) :
    EvalTo X ans env p res.val res.steps res.queries res.remAns :=
  fun _ hle => evalCore_mono h hle

/-- `EvalTo` rule for `.nil`. -/
theorem EvalTo.nil {X ans env} : EvalTo X ans env .nil .nil 1 0 ans := fun f hf => by
  cases f with | zero => omega | succ _ => simp [evalCore]

/-- `EvalTo` rule for `.bit b`. -/
theorem EvalTo.bit {X ans env b} : EvalTo X ans env (.bit b) (.bit b) 1 0 ans := fun f hf => by
  cases f with | zero => omega | succ _ => simp [evalCore]

/-- `EvalTo` rule for `.var idx`. -/
theorem EvalTo.var {X ans env idx} :
    EvalTo X ans env (.var idx) (env.getD idx .nil) (1 + (env.getD idx .nil).size) 0 ans :=
  fun f hf => by
    cases f with | zero => omega | succ g =>
      simp only [evalCore]; have h : 1 + (env.getD idx Val.nil).size ≤ g + 1 := by omega
      simp only [h, ↓reduceIte]

/-- `EvalTo` rule for `.unOp op e`. -/
theorem EvalTo.unOp {X ans env op e v s q ans'}
    (he : EvalTo X ans env e v s q ans') :
    EvalTo X ans env (.unOp op e) (op.apply v) (1 + s + (op.apply v).size) q ans' :=
  fun f hf => by
    cases f with | zero => omega | succ g =>
      simp only [evalCore, he g (by omega)]; have h : 1 + s + (op.apply v).size ≤ g + 1 := by omega
      simp only [h, ↓reduceIte]

/-- `EvalTo` rule for `.binOp op a b`. -/
theorem EvalTo.binOp {X ans env op a b va vb sa sb qa qb ans1 ans2}
    (ha : EvalTo X ans env a va sa qa ans1)
    (hb : EvalTo X ans1 env b vb sb qb ans2) :
    EvalTo X ans env (.binOp op a b) (op.apply va vb)
      (1 + sa + sb + (op.apply va vb).size) (qa + qb) ans2 :=
  fun f hf => by
    cases f with | zero => omega | succ g =>
      simp only [evalCore, ha g (by omega)]; have h1 : sa ≤ g := by omega
      simp only [h1, ↓reduceIte, hb (g - sa) (by omega)]
      have h2 : 1 + sa + sb + (op.apply va vb).size ≤ g + 1 := by omega
      simp only [h2, ↓reduceIte]

/-- `EvalTo` rule for `.cond c t fBr`. -/
theorem EvalTo.cond {X ans env c t fBr vc sc qc ans1 vb sb qb ans2}
    (hc : EvalTo X ans env c vc sc qc ans1)
    (hb : EvalTo X ans1 env (if vc.isTrue then t else fBr) vb sb qb ans2) :
    EvalTo X ans env (.cond c t fBr) vb (1 + sc + sb) (qc + qb) ans2 :=
  fun f hf => by
    cases f with | zero => omega | succ g =>
      simp only [evalCore, hc g (by omega)]; have h1 : sc ≤ g := by omega
      simp only [h1, ↓reduceIte, hb (g - sc) (by omega)]

/-- `EvalTo` rule for `.letIn rhs body`. -/
theorem EvalTo.letIn {X ans env rhs body vr sr qr ans1 vb sb qb ans2}
    (hr : EvalTo X ans env rhs vr sr qr ans1)
    (hb : EvalTo X ans1 (vr :: env) body vb sb qb ans2) :
    EvalTo X ans env (.letIn rhs body) vb (1 + sr + sb) (qr + qb) ans2 :=
  fun f hf => by
    cases f with | zero => omega | succ g =>
      simp only [evalCore, hr g (by omega)]; have h1 : sr ≤ g := by omega
      simp only [h1, ↓reduceIte, hb (g - sr) (by omega)]

/-- `EvalTo` rule for `.query arg` in oracle mode (`X = some O`). -/
theorem EvalTo.query_oracle {O ans env arg va sa qa ans1}
    (ha : EvalTo (some O) ans env arg va sa qa ans1) :
    EvalTo (some O) ans env (.query arg) (.bit (O (valToWord va))) (1 + sa) (qa + 1) ans1 :=
  fun f hf => by
    cases f with | zero => omega | succ g => simp only [evalCore, ha g (by omega)]

/-- `EvalTo` rule for `.sim code arg ansE budget`. -/
theorem EvalTo.sim {X ans env code arg ansE budget v1 v2 v3 v4 s1 s2 s3 s4 q1 q2 q3 q4 a1 a2 a3 a4}
    (h1 : EvalTo X ans env code v1 s1 q1 a1)
    (h2 : EvalTo X a1 env arg v2 s2 q2 a2)
    (h3 : EvalTo X a2 env ansE v3 s3 q3 a3)
    (h4 : EvalTo X a3 env budget v4 s4 q4 a4) :
    let out :=
      match decodeProg (valToNat v1) with
      | none => Val.pair (.bit false) .nil
      | some pInner =>
        match evalCore none (valToWord v3) [v2] pInner (valToNat v4) with
        | none => Val.pair (.bit false) .nil
        | some rIn => Val.pair (.bit true) rIn.val
    EvalTo X ans env (.sim code arg ansE budget) out
      (1 + (s1 + s2 + s3 + s4) + valToNat v4 + 2) (q1 + q2 + q3 + q4) a4 :=
  fun f hf => by
    cases f with | zero => omega | succ g =>
      simp only [evalCore, h1 g (by omega)]; have hg1 : s1 ≤ g := by omega
      simp only [hg1, ↓reduceIte, h2 (g - s1) (by omega)]; have hg2 : s1 + s2 ≤ g := by omega
      simp only [hg2, ↓reduceIte, h3 (g - s1 - s2) (by omega)]; have hg3 : s1 + s2 + s3 ≤ g := by omega
      simp only [hg3, ↓reduceIte, h4 (g - s1 - s2 - s3) (by omega)]
      have hg4 : s1 + s2 + s3 + s4 + valToNat v4 + 2 ≤ g := by omega
      simp only [hg4, ↓reduceDIte]

/-- Big-step fold-list evaluation judgment. -/
def FoldListTo (X : Option Oracle) (ans : List Bool) (env : List Val) (step : OracleProg)
    (elems : List Val) (acc : Val) (out : Val) (steps qs : Nat) (remAns : List Bool) : Prop :=
  ∀ fuel, steps ≤ fuel → evalFoldList X ans env step elems acc fuel = some ⟨out, steps, qs, remAns⟩

/-- `FoldListTo` base rule for `[]`. -/
theorem FoldListTo.nil {X ans env step acc} :
    FoldListTo X ans env step [] acc acc 0 0 ans := fun _ _ => by simp [evalFoldList]

/-- `FoldListTo` step rule for `hd :: tl`. -/
theorem FoldListTo.cons {X ans env step hd tl acc mid s1 q1 ans1 out s2 q2 ans2}
    (h1 : EvalTo X ans (hd :: acc :: env) step mid s1 q1 ans1)
    (h2 : FoldListTo X ans1 env step tl mid out s2 q2 ans2) :
    FoldListTo X ans env step (hd :: tl) acc out (1 + s1 + s2) (q1 + q2) ans2 :=
  fun f hf => by
    cases f with | zero => omega | succ g =>
      simp only [evalFoldList, h1 g (by omega)]; have hg : s1 ≤ g := by omega
      simp only [hg, ↓reduceIte, h2 (g - s1) (by omega)]

/-- `EvalTo` rule for `.foldList xs init step`. -/
theorem EvalTo.foldList {X ans env xs init step vxs sx qx a1 vi si qi a2 out sf qf a3}
    (hx : EvalTo X ans env xs vxs sx qx a1)
    (hi : EvalTo X a1 env init vi si qi a2)
    (hf : FoldListTo X a2 env step (valToList vxs) vi out sf qf a3) :
    EvalTo X ans env (.foldList xs init step) out (1 + sx + si + sf) (qx + qi + qf) a3 :=
  fun fuel hle => by
    cases fuel with | zero => omega | succ g =>
      simp only [evalCore, hx g (by omega)]; have hg1 : sx ≤ g := by omega
      simp only [hg1, ↓reduceIte, hi (g - sx) (by omega)]; have hg2 : sx + si ≤ g := by omega
      simp only [hg2, ↓reduceIte, hf (g - sx - si) (by omega)]

/-- Big-step fold-nat evaluation judgment. -/
def FoldNatTo (X : Option Oracle) (ans : List Bool) (env : List Val) (step : OracleProg)
    (k count : Nat) (acc : Val) (out : Val) (steps qs : Nat) (remAns : List Bool) : Prop :=
  ∀ fuel, steps ≤ fuel → evalFoldNat X ans env step k count acc fuel = some ⟨out, steps, qs, remAns⟩

/-- `FoldNatTo` base rule for `count = 0`. -/
theorem FoldNatTo.zero {X ans env step k acc} :
    FoldNatTo X ans env step k 0 acc acc 0 0 ans := fun _ _ => by simp [evalFoldNat]

/-- `FoldNatTo` step rule for `count + 1`. -/
theorem FoldNatTo.succ {X ans env step k count acc mid s1 q1 ans1 out s2 q2 ans2}
    (h1 : EvalTo X ans (natToVal k :: acc :: env) step mid s1 q1 ans1)
    (h2 : FoldNatTo X ans1 env step (k + 1) count mid out s2 q2 ans2) :
    FoldNatTo X ans env step k (count + 1) acc out (1 + s1 + s2) (q1 + q2) ans2 :=
  fun f hf => by
    cases f with | zero => omega | succ g =>
      simp only [evalFoldNat, h1 g (by omega)]; have hg : s1 ≤ g := by omega
      simp only [hg, ↓reduceIte, h2 (g - s1) (by omega)]

/-- `EvalTo` rule for `.foldNat bound init step`. -/
theorem EvalTo.foldNat {X ans env bound init step vb sb qb a1 vi si qi a2 out sf qf a3}
    (hb : EvalTo X ans env bound vb sb qb a1)
    (hi : EvalTo X a1 env init vi si qi a2)
    (hf : FoldNatTo X a2 env step 0 (valToNat vb) vi out sf qf a3) :
    EvalTo X ans env (.foldNat bound init step) out (1 + sb + si + sf) (qb + qi + qf) a3 :=
  fun fuel hle => by
    cases fuel with | zero => omega | succ g =>
      simp only [evalCore, hb g (by omega)]; have hg1 : sb ≤ g := by omega
      simp only [hg1, ↓reduceIte, hi (g - sb) (by omega)]; have hg2 : sb + si ≤ g := by omega
      simp only [hg2, ↓reduceIte, hf (g - sb - si) (by omega)]

/-! ## Section 5: Program Combinators, Complexity Classes, and Bounded-Query Predicates -/

/-- Constant-value `OracleProg` literal producing `v`. -/
def OracleProg.constVal : Val → OracleProg
  | .nil => .nil
  | .bit b => .bit b
  | .pair a b => .pair (constVal a) (constVal b)

/-- Every `constVal v` is syntactically oracle-free. -/
theorem OracleProg.constVal_oracleFree (v : Val) : (OracleProg.constVal v).OracleFree := by
  induction v with
  | nil => trivial
  | bit _ => trivial
  | pair _ _ iha ihb => exact ⟨iha, ihb⟩

/-- Exact step count of `OracleProg.constVal v`. -/
def constValSteps : Val → Nat
  | .nil => 1
  | .bit _ => 1
  | .pair a b => 1 + constValSteps a + constValSteps b + (Val.pair a b).size

/-- `constValSteps v` is at most `v.size * v.size` (and linear in `v.size` for lists/nats). -/
theorem constValSteps_le (v : Val) : constValSteps v ≤ v.size * v.size := by
  induction v with
  | nil => simp [constValSteps, Val.size]
  | bit _ => simp [constValSteps, Val.size]
  | pair a b iha ihb =>
    simp only [constValSteps, Val.size]; have ha := a.size_pos
    have hb := b.size_pos
    nlinarith

/-- Compositional `EvalTo` lemma for `OracleProg.constVal v`. -/
theorem EvalTo.constVal {X ans env} (v : Val) :
    EvalTo X ans env (OracleProg.constVal v) v (constValSteps v) 0 ans := by
  induction v with
  | nil => exact EvalTo.nil
  | bit b => exact EvalTo.bit
  | pair a b iha ihb =>
    simpa [OracleProg.constVal, constValSteps, BinOp.apply] using
      EvalTo.binOp (op := .pair) iha ihb

/-- Constant natural-number `OracleProg` literal producing `natToVal k`. -/
def OracleProg.constNat (k : Nat) : OracleProg :=
  OracleProg.constVal (natToVal k)

/-- Every `constNat k` is syntactically oracle-free. -/
theorem OracleProg.constNat_oracleFree (k : Nat) : (OracleProg.constNat k).OracleFree :=
  OracleProg.constVal_oracleFree _

/-- Compositional `EvalTo` lemma for `OracleProg.constNat k`. -/
theorem EvalTo.constNat {X ans env} (k : Nat) :
    EvalTo X ans env (OracleProg.constNat k) (natToVal k) (constValSteps (natToVal k)) 0 ans :=
  EvalTo.constVal (natToVal k)

/-- Unrolled constant-degree exponentiation program `e ^ d`. -/
def OracleProg.powProg : Nat → OracleProg → OracleProg
  | 0, _ => OracleProg.constNat 1
  | d + 1, e => .natMul e (powProg d e)

/-- `powProg d e` is oracle-free whenever `e` is oracle-free. -/
theorem OracleProg.powProg_oracleFree (d : Nat) {e : OracleProg} (he : e.OracleFree) :
    (OracleProg.powProg d e).OracleFree := by
  induction d with
  | zero => exact OracleProg.constNat_oracleFree 1
  | succ _ ih => exact ⟨he, ih⟩

/-- Program evaluating a fixed polynomial bound `p.eval (valToNat e)`. -/
def OracleProg.polyEvalProg (p : PolyBound) (e : OracleProg) : OracleProg :=
  .natAdd
    (.natMul (OracleProg.constNat p.coeff)
      (OracleProg.powProg p.deg (.natAdd e (OracleProg.constNat 1))))
    (OracleProg.constNat p.coeff)

/-- `polyEvalProg p e` is oracle-free whenever `e` is oracle-free. -/
theorem OracleProg.polyEvalProg_oracleFree (p : PolyBound) {e : OracleProg} (he : e.OracleFree) :
    (OracleProg.polyEvalProg p e).OracleFree :=
  ⟨⟨OracleProg.constNat_oracleFree _,
    OracleProg.powProg_oracleFree _ ⟨he, OracleProg.constNat_oracleFree _⟩⟩,
   OracleProg.constNat_oracleFree _⟩

/-- Elementary bound `a ^ d < 2 ^ (d * a + 1)`. -/
theorem pow_lt_two_pow_mul_add_one (a d : Nat) : a ^ d < 2 ^ (d * a + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ]; have hmul := Nat.mul_lt_mul_of_lt_of_lt ih (Nat.lt_two_pow_self (n := a))
    have hexp : 2 ^ (d * a + 1) * 2 ^ a = 2 ^ ((d + 1) * a + 1) := by
      rw [← Nat.pow_add]; congr 1; ring
    omega

/-- Bit-size bound for `natToVal (a ^ d)` linear in `a` (for fixed degree `d`). -/
theorem size_natToVal_pow_le (a d : Nat) : (natToVal (a ^ d)).size ≤ 2 * (d * a + 1) + 1 :=
  size_natToVal_le_of_lt_pow (d * a + 1) (a ^ d) (pow_lt_two_pow_mul_add_one a d)

/-- Compositional `EvalTo` and linear step bound for `OracleProg.powProg d e`. -/
theorem evalTo_powProg {X ans env e a se}
    (he : EvalTo X ans env e (natToVal a) se 0 ans) (d : Nat) :
    ∃ steps : Nat, steps ≤ (d + 1) * (se + 2 * (d + 1) * a + 12) ∧
      EvalTo X ans env (OracleProg.powProg d e) (natToVal (a ^ d)) steps 0 ans := by
  induction d with
  | zero =>
    refine ⟨constValSteps (natToVal 1), ?_, ?_⟩
    · have hsz := size_natToVal_le_of_lt_pow 1 1 (by omega); have hcs := constValSteps_le (natToVal 1)
      nlinarith
    · simpa [OracleProg.powProg] using EvalTo.constNat (X := X) (ans := ans) (env := env) 1
  | succ d ih =>
    obtain ⟨sd, hsd, hed⟩ := ih; have hmul := EvalTo.binOp (op := .natMul) he hed
    have hpow : a * a ^ d = a ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [BinOp.apply, valToNat_natToVal, hpow, Nat.add_zero] at hmul
    refine ⟨1 + se + sd + (natToVal (a ^ (d + 1))).size, ?_, hmul⟩; have hout := size_natToVal_pow_le a (d + 1)
    have h1 : (d + 1) * (se + 2 * (d + 1) * a + 12) ≤
        (d + 1) * (se + 2 * (d + 2) * a + 12) := by
      apply Nat.mul_le_mul_left; have : 2 * (d + 2) * a = 2 * (d + 1) * a + 2 * a := by ring
      omega
    have h2 : (d + 1 + 1) * (se + 2 * (d + 1 + 1) * a + 12) =
        (d + 1) * (se + 2 * (d + 2) * a + 12) + (se + 2 * (d + 2) * a + 12) := by ring
    have h3 : 2 * ((d + 1) * a + 1) + 1 ≤ 2 * (d + 2) * a + 3 := by
      have : 2 * (d + 2) * a = 2 * (d + 1) * a + 2 * a := by ring
      have : 2 * ((d + 1) * a + 1) = 2 * (d + 1) * a + 2 := by ring
      omega
    omega

/-- Compositional `EvalTo` and linear-in-`(m + se)` step bound for `OracleProg.polyEvalProg p e`. -/
theorem evalTo_polyEvalProg {X ans env e m se} (p : PolyBound)
    (he : EvalTo X ans env e (natToVal m) se 0 ans) :
    ∃ steps : Nat,
      steps ≤ (p.deg + 2) * (se + 6 * (p.deg + 2) * (m + 1) + 12 * (p.coeff + 1) ^ 2 + 40) ∧
      EvalTo X ans env (OracleProg.polyEvalProg p e) (natToVal (p.eval m)) steps 0 ans := by
  have he1 := EvalTo.binOp (op := .natAdd) he (EvalTo.constNat 1)
  simp only [BinOp.apply, valToNat_natToVal, Nat.add_zero] at he1
  obtain ⟨spow, hspow, hepow⟩ := evalTo_powProg he1 p.deg
  have hmul := EvalTo.binOp (op := .natMul) (EvalTo.constNat p.coeff) hepow
  simp only [BinOp.apply, valToNat_natToVal, Nat.add_zero] at hmul
  have hadd := EvalTo.binOp (op := .natAdd) hmul (EvalTo.constNat p.coeff)
  simp only [BinOp.apply, valToNat_natToVal, Nat.add_zero] at hadd
  refine ⟨_, ?_, hadd⟩; have hc1Sz : (natToVal 1).size ≤ 3 := size_natToVal_le_of_lt_pow 1 1 (by omega)
  have hc1Cs : constValSteps (natToVal 1) ≤ 9 := le_trans (constValSteps_le _) (by nlinarith)
  have hm1Sz : (natToVal (m + 1)).size ≤ 2 * (m + 1) + 1 := size_natToVal_le_linear (m + 1)
  have hcSz : (natToVal p.coeff).size ≤ 2 * p.coeff + 1 := size_natToVal_le_linear p.coeff
  have hcCs : constValSteps (natToVal p.coeff) ≤ 4 * (p.coeff + 1) ^ 2 := by
    have := constValSteps_le (natToVal p.coeff)
    nlinarith
  have hprodLt : p.coeff * (m + 1) ^ p.deg < 2 ^ (p.coeff + p.deg * (m + 1) + 1) := by
    have h1 := Nat.lt_two_pow_self (n := p.coeff); have h2 := pow_lt_two_pow_mul_add_one (m + 1) p.deg
    have h3 := Nat.mul_lt_mul_of_lt_of_lt h1 h2; rw [← Nat.pow_add] at h3
    simpa [Nat.add_assoc] using h3
  have hprodSz := size_natToVal_le_of_lt_pow _ _ hprodLt
  have houtLt : p.eval m < 2 ^ (p.coeff + p.deg * (m + 1) + 2) := by
    unfold PolyBound.eval; have h2 : p.coeff < 2 ^ (p.coeff + p.deg * (m + 1) + 1) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow : 2 ^ (p.coeff + p.deg * (m + 1) + 2) =
        2 ^ (p.coeff + p.deg * (m + 1) + 1) + 2 ^ (p.coeff + p.deg * (m + 1) + 1) := by
      rw [Nat.pow_succ]; ring
    omega
  have houtSz := size_natToVal_le_of_lt_pow _ _ houtLt
  have hse1 : 1 + se + constValSteps (natToVal 1) + (natToVal (m + 1)).size ≤
      se + 2 * (m + 1) + 11 := by omega
  have hspow' : spow ≤ (p.deg + 1) * (se + 6 * (p.deg + 2) * (m + 1) +
      12 * (p.coeff + 1) ^ 2 + 40) := by
    apply le_trans hspow
    apply Nat.mul_le_mul_left
    have : 6 * (p.deg + 2) * (m + 1) = 2 * (p.deg + 1) * (m + 1) + 2 * (m + 1) +
        4 * (p.deg + 2) * (m + 1) + 0 := by ring
    omega
  have hrem : 2 + 2 * constValSteps (natToVal p.coeff) +
      (natToVal (p.coeff * (m + 1) ^ p.deg)).size + (natToVal (p.eval m)).size ≤
      se + 6 * (p.deg + 2) * (m + 1) + 12 * (p.coeff + 1) ^ 2 + 40 := by
    have : 2 * (p.coeff + p.deg * (m + 1) + 1) + 1 +
        (2 * (p.coeff + p.deg * (m + 1) + 2) + 1) =
        4 * p.coeff + 4 * p.deg * (m + 1) + 8 := by ring
    have : 4 * p.coeff ≤ 4 * (p.coeff + 1) ^ 2 := by nlinarith
    have : 4 * p.deg * (m + 1) ≤ 6 * (p.deg + 2) * (m + 1) := by nlinarith
    omega
  have hdist : (p.deg + 2) * (se + 6 * (p.deg + 2) * (m + 1) + 12 * (p.coeff + 1) ^ 2 + 40) =
      (p.deg + 1) * (se + 6 * (p.deg + 2) * (m + 1) + 12 * (p.coeff + 1) ^ 2 + 40) +
      (se + 6 * (p.deg + 2) * (m + 1) + 12 * (p.coeff + 1) ^ 2 + 40) := by ring
  dsimp only [PolyBound.eval] at houtSz hrem ⊢; omega

/-- Standard polynomial bound for evaluating `polyEvalProg p (.valSize (.var 0))`. -/
def polyEvalValSizeBound (p : PolyBound) : PolyBound :=
  ⟨(p.deg + 2) * (6 * (p.deg + 2) + 12 * (p.coeff + 1) ^ 2 + 45) + 10, 1⟩

/-- Packaged `EvalTo` and `PolyBound` estimate for `polyEvalProg p (.valSize (.var 0))`. -/
theorem evalTo_polyEval_valSize {X ans} (p : PolyBound) (v : Val) (rest : List Val) :
    ∃ s : Nat, s ≤ (polyEvalValSizeBound p).eval v.size ∧
      EvalTo X ans (v :: rest) (OracleProg.polyEvalProg p (.valSize (.var 0)))
        (natToVal (p.eval v.size)) s 0 ans := by
  have hvsz := EvalTo.unOp (op := .valSize)
    (EvalTo.var (X := X) (ans := ans) (env := v :: rest) (idx := 0))
  simp only [List.getD_cons_zero, UnOp.apply] at hvsz; obtain ⟨s, hs, hev⟩ := evalTo_polyEvalProg p hvsz
  refine ⟨s, ?_, hev⟩
  have hseSz : 1 + (1 + v.size) + (natToVal v.size).size ≤ 3 * v.size + 4 := by
    have := size_natToVal_le_linear v.size; omega
  dsimp only [polyEvalValSizeBound, PolyBound.eval]
  have hstep : 1 + (1 + v.size) + (natToVal v.size).size +
      6 * (p.deg + 2) * (v.size + 1) + 12 * (p.coeff + 1) ^ 2 + 40 ≤
      (6 * (p.deg + 2) + 12 * (p.coeff + 1) ^ 2 + 45) * (v.size + 1) := by
    have : (6 * (p.deg + 2) + 12 * (p.coeff + 1) ^ 2 + 45) * (v.size + 1) =
        6 * (p.deg + 2) * (v.size + 1) +
        12 * (p.coeff + 1) ^ 2 * (v.size + 1) + 45 * (v.size + 1) := by ring
    have hsq : 12 * (p.coeff + 1) ^ 2 ≤ 12 * (p.coeff + 1) ^ 2 * (v.size + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hmul := Nat.mul_le_mul_left (p.deg + 2) hstep
  have : (p.deg + 2) * ((6 * (p.deg + 2) + 12 * (p.coeff + 1) ^ 2 + 45) * (v.size + 1)) =
      ((p.deg + 2) * (6 * (p.deg + 2) + 12 * (p.coeff + 1) ^ 2 + 45)) * (v.size + 1) := by ring
  rw [Nat.pow_one]
  have hadd10 : ((p.deg + 2) * (6 * (p.deg + 2) + 12 * (p.coeff + 1) ^ 2 + 45) + 10) *
      (v.size + 1) =
      ((p.deg + 2) * (6 * (p.deg + 2) + 12 * (p.coeff + 1) ^ 2 + 45)) * (v.size + 1) +
        10 * (v.size + 1) := by ring
  omega

/-! ### Complexity Classes and Bounded-Query Definitions -/

/-- A program `p` decides language `L` with oracle `X` within time budget `T : Nat → Nat`. -/
def DecidesInTime (p : OracleProg) (X : Option Oracle) (T : Nat → Nat) (L : Language) : Prop :=
  ∀ x : Word, ∃ res : EvalRes,
    evalCore X [] [wordToVal x] p (T x.length) = some res ∧ res.val.isTrue = L x

/-- Deterministic polynomial time `P` in the clocked `OracleProg` model. -/
def InP (L : Language) : Prop :=
  ∃ (p : OracleProg) (B : PolyBound), p.OracleFree ∧ DecidesInTime p none B.eval L

/-- Nondeterministic polynomial time `NP` in the clocked `OracleProg` model. -/
def InNP (L : Language) : Prop :=
  ∃ (v : OracleProg) (Bv Bw : PolyBound), v.OracleFree ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ Bw.eval x.length ∧
        ∃ res : EvalRes,
          evalCore none [] [Val.pair (wordToVal x) (wordToVal w)] v
            (Bv.eval (x.length + w.length)) = some res ∧
          res.val.isTrue = true

/-- Linear-exponential time `E = DTIME(2^{O(n)})` in the clocked `OracleProg` model. -/
def InE (L : Language) : Prop :=
  ∃ (p : OracleProg) (c : Nat), p.OracleFree ∧
    DecidesInTime p none (fun m => 2 ^ (c * (m + 1))) L

/-- Polynomial-time many-one reducibility `L₁ ≤_m^p L₂` in the clocked `OracleProg` model. -/
def PolyManyOneReduces (L₁ L₂ : Language) : Prop :=
  ∃ (f : OracleProg) (B : PolyBound), f.OracleFree ∧
    ∀ x : Word, ∃ (y : Word) (res : EvalRes),
      evalCore none [] [wordToVal x] f (B.eval x.length) = some res ∧
      res.val = wordToVal y ∧ L₁ x = L₂ y

/-- `p`-selectivity (Selman 1979; BGGO 1993): a polynomial-time oracle-free selector choosing
one of `(x, y)` such that whenever either belongs to `A`, the chosen word belongs to `A`. -/
def InPSelective (A : Language) : Prop :=
  ∃ (sel : OracleProg) (B : PolyBound), sel.OracleFree ∧
    ∀ x y : Word, ∃ res : EvalRes,
      evalCore none [] [Val.pair (wordToVal x) (wordToVal y)] sel
        (B.eval (x.length + y.length)) = some res ∧
      ((A x = true ∨ A y = true) → A (if res.val.isTrue then x else y) = true)

/-- Total bit length of an `n`-tuple of binary words `xs : Fin n → Word`. -/
def tupleLen (n : Nat) (xs : Fin n → Word) : Nat :=
  ((List.finRange n).map (fun i => (xs i).length)).sum

/-- Exact structural size of `tupleToVal n xs` in terms of `tupleLen n xs` and `n`. -/
theorem size_tupleToVal (n : Nat) (xs : Fin n → Word) :
    (tupleToVal n xs).size = 2 * tupleLen n xs + 2 * n + 1 := by
  unfold tupleToVal tupleLen
  rw [size_listToVal, List.length_map, List.length_finRange, List.map_map]
  have hsum : ∀ (l : List (Fin n)),
      (l.map (fun i => (wordToVal (xs i)).size)).sum =
        2 * (l.map (fun i => (xs i).length)).sum + l.length := by
    intro l
    induction l with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons, List.sum_cons, size_wordToVal, List.length_cons, ih]
      simp only [List.map_cons, List.sum_cons]; omega
  have h := hsum (List.finRange n); simp only [List.length_finRange] at h
  change 1 + n + ((List.finRange n).map (fun i => (wordToVal (xs i)).size)).sum = _
  rw [h]; omega

/-- Helper: every element of a list of naturals is bounded by the list sum. -/
theorem mem_le_list_sum {a : Nat} {l : List Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.mem_cons] at h; rcases h with rfl | htl
    · simp only [List.sum_cons]; omega
    · have := ih htl; simp only [List.sum_cons]; omega

/-- Every component word `xs i` has length at most `tupleLen n xs`. -/
theorem length_le_tupleLen {n : Nat} (xs : Fin n → Word) (i : Fin n) :
    (xs i).length ≤ tupleLen n xs :=
  mem_le_list_sum (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-- `M^X` computes the `n`-tuple membership bitvector `(A (xs 0), …, A (xs (n - 1)))` in
polynomial time while making at most `q` adaptive queries to oracle `X`. -/
def ComputesTupleInQueries (M : OracleProg) (X : Oracle) (n q : Nat) (A : Language) : Prop :=
  ∃ B : PolyBound, ∀ xs : Fin n → Word, ∃ res : EvalRes,
    evalCore (some X) [] [tupleToVal n xs] M (B.eval (tupleLen n xs)) = some res ∧
    res.queries ≤ q ∧
    valToVec n res.val = fun i => A (xs i)

/-- A language `A` is **`p`-terse** if for every `n ≥ 1`, no polynomial-time machine with
oracle `A` computes `n`-tuples of `A`-membership bits using at most `n - 1` adaptive queries. -/
def IsPTerse (A : Language) : Prop :=
  ∀ n : Nat, 1 ≤ n → ¬ ∃ M : OracleProg, ComputesTupleInQueries M A n (n - 1) A

/-- A language `A` is **`p`-superterse** if for every `n ≥ 1` and **every** oracle `X` (even
undecidable), no polynomial-time machine with oracle `X` computes `n`-tuples of `A`-membership
bits using at most `n - 1` adaptive queries. -/
def IsPSuperterse (A : Language) : Prop :=
  ∀ n : Nat, 1 ≤ n → ∀ X : Oracle, ¬ ∃ M : OracleProg, ComputesTupleInQueries M X n (n - 1) A

/-- A language `A` is **`p`-verbose** if for every `n ≥ 1`, some polynomial-time machine with
oracle `A` computes `n`-tuples of `A`-membership bits in `⌈log₂(n + 1)⌉` adaptive queries. -/
def IsPVerbose (A : Language) : Prop :=
  ∀ n : Nat, 1 ≤ n → ∃ M : OracleProg, ComputesTupleInQueries M A n (Nat.clog 2 (n + 1)) A

/-- A language `A` is **`(n, k)`-polynomial-time enumerable** (`P-mc(n)` for `k`) if an
oracle-free polynomial-time machine produces on every `n`-tuple `xs` a list of at most `k`
candidate bitvectors in `{0, 1}^n` containing `(A (xs 0), …, A (xs (n - 1)))`. -/
def IsPBoundedEnum (n k : Nat) (A : Language) : Prop :=
  ∃ (E : OracleProg) (B : PolyBound), E.OracleFree ∧
    ∀ xs : Fin n → Word, ∃ res : EvalRes,
      evalCore none [] [tupleToVal n xs] E (B.eval (tupleLen n xs)) = some res ∧
      (valToVecList n res.val).length ≤ k ∧
      (fun i => A (xs i)) ∈ valToVecList n res.val

/-- Every `p`-superterse language is `p`-terse. -/
theorem IsPSuperterse.isPTerse {A : Language} (h : IsPSuperterse A) : IsPTerse A :=
  fun n hn => h n hn A

/-- Monotonicity of `IsPBoundedEnum` in the candidate-list size bound `k`. -/
theorem IsPBoundedEnum.mono_k {n k₁ k₂ : Nat} {A : Language} (hk : k₁ ≤ k₂)
    (h : IsPBoundedEnum n k₁ A) : IsPBoundedEnum n k₂ A := by
  obtain ⟨E, B, hof, hrun⟩ := h
  exact ⟨E, B, hof, fun xs => by
    obtain ⟨res, hev, hlen, hmem⟩ := hrun xs
    exact ⟨res, hev, le_trans hlen hk, hmem⟩⟩

/-- Closure of `InP` under polynomial-time many-one reductions (`PolyManyOneReduces`). -/
theorem PolyManyOneReduces.inP {L₁ L₂ : Language}
    (hred : PolyManyOneReduces L₁ L₂) (hP : InP L₂) : InP L₁ := by
  obtain ⟨f, Bf, hof_f, hf⟩ := hred; obtain ⟨p, Bp, hof_p, hp⟩ := hP
  let budgetProg := OracleProg.polyEvalProg Bp (.valSize (.var 0))
  let comp : OracleProg :=
    .letIn f (.snd (.sim (OracleProg.constNat (encodeProg p)) (.var 0) .nil budgetProg))
  have hof_comp : comp.OracleFree :=
    ⟨hof_f, OracleProg.constNat_oracleFree _, trivial, trivial,
     OracleProg.polyEvalProg_oracleFree _ trivial⟩
  let cCode := constValSteps (natToVal (encodeProg p))
  let Bsize : PolyBound := Bf.add (PolyBound.const 2)
  let Binner : PolyBound := Bp.comp Bsize
  let Bpoly : PolyBound := polyEvalValSizeBound Bp
  let Btot : PolyBound :=
    (((Bf.add (Bpoly.comp Bsize)).add Binner).add (PolyBound.const (cCode + 40))).scale 4
  refine ⟨comp, Btot, hof_comp, fun x => ?_⟩
  obtain ⟨y, rf, hrf, hyVal, hEq⟩ := hf x; have hrf_b := evalCore_steps_bounds hrf
  have hrf_sz : rf.val.size ≤ Bf.eval x.length := le_trans (evalCore_size_le_steps hrf) hrf_b.2
  have hy_len : y.length ≤ rf.val.size := by rw [hyVal, size_wordToVal]; omega
  obtain ⟨rp, hrp, hrp_b⟩ := hp y
  have hrp_mono : evalCore none [] [rf.val] p (Bp.eval rf.val.size) = some rp := by
    have hy_len' : y.length ≤ (wordToVal y).size := by simpa [hyVal] using hy_len
    rw [hyVal]
    exact evalCore_mono_le hrp (Bp.mono hy_len')
  obtain ⟨sBud, hsBud_le, hsBud_ev⟩ := evalTo_polyEval_valSize (X := none) (ans := []) Bp rf.val [wordToVal x]
  have hsim := EvalTo.sim (EvalTo.constNat (encodeProg p)) (EvalTo.var (idx := 0)) EvalTo.nil hsBud_ev
  simp only [List.getD_cons_zero, valToNat_natToVal, decodeProg_encodeProg, valToWord,
    hrp_mono, Nat.add_zero] at hsim
  have hsnd := EvalTo.unOp (op := .snd) hsim; simp only [UnOp.apply] at hsnd
  have hrf_of := evalCore_none_zero_queries hrf
  have hrf_et : EvalTo none [] [wordToVal x] f rf.val rf.steps 0 [] := by
    have := evalTo_of_evalCore hrf
    rw [hrf_of.1, hrf_of.2] at this; exact this
  have hcomp_et := EvalTo.letIn hrf_et hsnd; simp only [Nat.add_zero] at hcomp_et
  have hrf_Bsize : rf.val.size ≤ Bsize.eval x.length := by
    have h1 := PolyBound.add_le Bf (PolyBound.const 2) x.length; dsimp only [Bsize] at h1 ⊢; omega
  have hsBud_poly : sBud ≤ (Bpoly.comp Bsize).eval x.length :=
    le_trans hsBud_le (le_trans (Bpoly.mono hrf_Bsize) (PolyBound.comp_le Bpoly Bsize x.length))
  have hBp_poly : Bp.eval rf.val.size ≤ Binner.eval x.length :=
    le_trans (Bp.mono hrf_Bsize) (PolyBound.comp_le Bp Bsize x.length)
  have hrp_sz : rp.val.size ≤ Bp.eval rf.val.size :=
    le_trans (evalCore_size_le_steps hrp_mono) (evalCore_steps_bounds hrp_mono).2
  have htot_le : 1 + rf.steps + (1 + (1 + (cCode + (1 + rf.val.size) + 1 + sBud) +
      Bp.eval rf.val.size + 2) + rp.val.size) ≤ Btot.eval x.length := by
    have hsum1 := PolyBound.add_le Bf (Bpoly.comp Bsize) x.length
    have hsum2 := PolyBound.add_le (Bf.add (Bpoly.comp Bsize)) Binner x.length
    have hsum3 := PolyBound.add_le ((Bf.add (Bpoly.comp Bsize)).add Binner)
      (PolyBound.const (cCode + 40)) x.length; have hconst := PolyBound.le_const (cCode + 40) x.length
    rw [← PolyBound.scale_eval]; omega
  exact ⟨_, hcomp_et (Btot.eval x.length) htot_le, by rw [hrp_b, hEq]⟩

/-- Every language in `P` can be computed on `n = 1` input using `0` queries (`¬ IsPTerse A`). -/
theorem bggo93_inP_implies_not_pTerse {A : Language} (hP : InP A) : ¬ IsPTerse A := by
  intro hTerse; obtain ⟨p, B, _hof, hp⟩ := hP
  let M : OracleProg :=
    .letIn (.fst (.var 0))
      (.pair
        (.cond
          (.snd (.sim (OracleProg.constNat (encodeProg p)) (.var 0) .nil
            (OracleProg.polyEvalProg B (.valSize (.var 0)))))
          (.bit true) (.bit false))
        .nil)
  have hcomp : ComputesTupleInQueries M A 1 0 A := by
    let cCode := constValSteps (natToVal (encodeProg p))
    let Bsz : PolyBound := ⟨2, 1⟩
    let Bbud : PolyBound := B.comp Bsz
    let Bpoly : PolyBound := polyEvalValSizeBound B
    let Btot : PolyBound :=
      ((((Bpoly.comp Bsz).add Bbud).add Bsz).add (PolyBound.const (cCode + 60))).scale 4
    refine ⟨Btot, fun xs => ?_⟩
    let x := xs 0
    have htup : tupleToVal 1 xs = Val.pair (wordToVal x) .nil := by
      simp [tupleToVal, listToVal, List.finRange, x]
    have htlen : tupleLen 1 xs = x.length := by
      simp [tupleLen, List.finRange, x]
    obtain ⟨rp, hrp, hrp_b⟩ := hp x; have hx_le : x.length ≤ (wordToVal x).size := by simp; omega
    have hrp_mono : evalCore none [] [wordToVal x] p (B.eval (wordToVal x).size) = some rp :=
      evalCore_mono_le hrp (B.mono hx_le); have hfst := EvalTo.unOp (op := .fst)
      (EvalTo.var (X := some A) (ans := []) (env := [tupleToVal 1 xs]) (idx := 0))
    simp only [htup, List.getD_cons_zero, UnOp.apply] at hfst
    obtain ⟨sBud, hsBud_le, hsBud_ev⟩ :=
      evalTo_polyEval_valSize (X := some A) (ans := []) B (wordToVal x) [tupleToVal 1 xs]
    have hsim := EvalTo.sim (EvalTo.constNat (encodeProg p)) (EvalTo.var (idx := 0))
      EvalTo.nil hsBud_ev
    simp only [List.getD_cons_zero, valToNat_natToVal, decodeProg_encodeProg, valToWord,
      hrp_mono, Nat.add_zero] at hsim
    have hsnd := EvalTo.unOp (op := .snd) hsim; simp only [UnOp.apply] at hsnd
    have hbr : EvalTo (some A) [] [wordToVal x, tupleToVal 1 xs]
        (if rp.val.isTrue then .bit true else .bit false) (.bit (A x)) 1 0 [] := by
      rw [hrp_b]; cases A x <;> exact EvalTo.bit
    have hcond := EvalTo.cond hsnd hbr
    simp only [Nat.add_zero] at hcond; have hpair := EvalTo.binOp (op := .pair) hcond EvalTo.nil
    simp only [BinOp.apply, Nat.add_zero] at hpair; have hM := EvalTo.letIn hfst hpair
    simp only [Nat.add_zero] at hM
    have hxBsz : (wordToVal x).size ≤ Bsz.eval (tupleLen 1 xs) := by
      rw [htlen, size_wordToVal]; simp [Bsz, PolyBound.eval]; omega
    have hsBud_poly : sBud ≤ (Bpoly.comp Bsz).eval (tupleLen 1 xs) :=
      le_trans hsBud_le (le_trans (Bpoly.mono hxBsz) (PolyBound.comp_le Bpoly Bsz (tupleLen 1 xs)))
    have hB_poly : B.eval (wordToVal x).size ≤ Bbud.eval (tupleLen 1 xs) :=
      le_trans (B.mono hxBsz) (PolyBound.comp_le B Bsz (tupleLen 1 xs))
    have hrp_sz : rp.val.size ≤ B.eval (wordToVal x).size :=
      le_trans (evalCore_size_le_steps hrp_mono) (evalCore_steps_bounds hrp_mono).2
    have htup_sz : (Val.pair (wordToVal x) .nil).size = (wordToVal x).size + 2 := by
      simp [Val.size]; omega
    have hbitpair_sz : (Val.pair (.bit (A x)) .nil).size = 3 := rfl
    have htot_le : 1 + (1 + (1 + (Val.pair (wordToVal x) .nil).size) + (wordToVal x).size) +
        (1 + (1 + (1 + (1 + (cCode + (1 + (wordToVal x).size) + 1 + sBud) +
          B.eval (wordToVal x).size + 2) + rp.val.size) + 1) + 1 +
          (Val.pair (.bit (A x)) .nil).size) ≤ Btot.eval (tupleLen 1 xs) := by
      have hs1 := PolyBound.add_le (Bpoly.comp Bsz) Bbud (tupleLen 1 xs)
      have hs2 := PolyBound.add_le ((Bpoly.comp Bsz).add Bbud) Bsz (tupleLen 1 xs)
      have hs3 := PolyBound.add_le (((Bpoly.comp Bsz).add Bbud).add Bsz)
        (PolyBound.const (cCode + 60)) (tupleLen 1 xs); have hc := PolyBound.le_const (cCode + 60) (tupleLen 1 xs)
      rw [← PolyBound.scale_eval]; omega
    refine ⟨_, hM (Btot.eval (tupleLen 1 xs)) htot_le, Nat.zero_le _, ?_⟩
    funext i; have hi : i = 0 := Fin.ext (by omega)
    subst hi; simp [valToVec, valToWord, x]
  exact hTerse 1 (by omega) ⟨M, hcomp⟩

/-! ## Section 6: Key Lemma 1 — Oracle-Free `2^q`-Path Simulation -/

/-- Helper program extracting the `q`-bit LSB-first answer tape `wordToVal (bitsOfNat q u)`
from `var 0 = natToVal u`. -/
def buildBitsProg (q : Nat) : OracleProg :=
  .foldNat (OracleProg.constNat q) .nil
    (.pair (.natTestBit (.var 2) (.natSub (OracleProg.constNat (q - 1)) (.var 0))) (.var 1))

/-- `buildBitsProg q` is syntactically oracle-free. -/
theorem buildBitsProg_oracleFree (q : Nat) : (buildBitsProg q).OracleFree :=
  ⟨OracleProg.constNat_oracleFree q, trivial,
   ⟨⟨trivial, ⟨OracleProg.constNat_oracleFree (q - 1), trivial⟩⟩, trivial⟩⟩

private def tailBits (q u t : Nat) : Word :=
  (List.range t).map (fun i => u.testBit (q - t + i))

private theorem tailBits_succ (q u t : Nat) (ht : t < q) :
    u.testBit (q - 1 - t) :: tailBits q u t = tailBits q u (t + 1) := by
  unfold tailBits
  apply List.ext_getElem
  · simp
  · intro i _ _
    cases i with
    | zero => simp; congr 1; omega
    | succ j => simp; congr 1; omega

/-- Compositional `EvalTo` and quadratic-in-`q` step bound for `buildBitsProg q`. -/
theorem evalTo_buildBitsProg (X : Option Oracle) (ans : List Bool) (rest : List Val)
    (q u : Nat) (hu : u < 2 ^ q) :
    ∃ steps : Nat, steps ≤ 20 * (q + 1) ^ 3 + 40 ∧
      EvalTo X ans (natToVal u :: rest) (buildBitsProg q) (wordToVal (bitsOfNat q u)) steps 0 ans := by
  have huSz : (natToVal u).size ≤ 2 * q + 1 := size_natToVal_le_of_lt_pow q u hu
  have hq1Cs : constValSteps (natToVal (q - 1)) ≤ 4 * (q + 1) ^ 2 := by
    have h1 := constValSteps_le (natToVal (q - 1)); have h2 : (natToVal (q - 1)).size ≤ 2 * q + 1 :=
      le_trans (size_natToVal_le_linear (q - 1)) (by omega)
    nlinarith
  have hloop : ∀ c k, k + c = q →
      ∃ s : Nat, s ≤ c * (4 * (q + 1) ^ 2 + 12 * q + 25) ∧
        FoldNatTo X ans (natToVal u :: rest)
          (.pair (.natTestBit (.var 2) (.natSub (OracleProg.constNat (q - 1)) (.var 0))) (.var 1))
          k c (wordToVal (tailBits q u k)) (wordToVal (tailBits q u q)) s 0 ans := by
    intro c
    induction c with
    | zero =>
      intro k hk; obtain rfl : k = q := by omega
      exact ⟨0, by simp, FoldNatTo.zero⟩
    | succ c ih =>
      intro k hk; have hk_lt : k < q := by omega
      obtain ⟨sc, hsc_le, hsc_ev⟩ := ih (k + 1) (by omega)
      have hsub := EvalTo.binOp (op := .natSub) (OracleProg.constNat (q - 1) |> fun _ =>
        EvalTo.constNat (X := X) (ans := ans)
          (env := natToVal k :: wordToVal (tailBits q u k) :: natToVal u :: rest) (q - 1))
        (EvalTo.var (idx := 0))
      simp only [BinOp.apply, List.getD_cons_zero, valToNat_natToVal, Nat.add_zero] at hsub
      have hbit := EvalTo.binOp (op := .natTestBit) (EvalTo.var (idx := 2)) hsub
      simp only [BinOp.apply, List.getD_cons_succ, List.getD_cons_zero, valToNat_natToVal,
        Nat.add_zero] at hbit
      have hpr := EvalTo.binOp (op := .pair) hbit (EvalTo.var (idx := 1))
      simp only [BinOp.apply, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero] at hpr
      have hEqW : Val.pair (.bit (u.testBit (q - 1 - k))) (wordToVal (tailBits q u k)) =
          wordToVal (tailBits q u (k + 1)) := by
        rw [← tailBits_succ q u k hk_lt]; rfl
      rw [hEqW] at hpr
      refine ⟨_, ?_, FoldNatTo.succ hpr hsc_ev⟩; have hkSz : (natToVal k).size ≤ 2 * q + 1 :=
        le_trans (size_natToVal_le_linear k) (by omega); have hsubSz : (natToVal (q - 1 - k)).size ≤ 2 * q + 1 :=
        le_trans (size_natToVal_le_linear (q - 1 - k)) (by omega)
      have haccSz : (wordToVal (tailBits q u k)).size ≤ 2 * q + 1 := by
        simp [tailBits]; omega
      have hnextSz : (wordToVal (tailBits q u (k + 1))).size ≤ 2 * q + 1 := by
        simp [tailBits]; omega
      have hbitSz : (Val.bit (u.testBit (q - 1 - k))).size = 1 := rfl
      have hdist : (c + 1) * (4 * (q + 1) ^ 2 + 12 * q + 25) =
          c * (4 * (q + 1) ^ 2 + 12 * q + 25) + (4 * (q + 1) ^ 2 + 12 * q + 25) := by ring
      omega
  obtain ⟨sLoop, hsLoop_le, hsLoop_ev⟩ := hloop q 0 (by omega)
  have htailq : tailBits q u q = bitsOfNat q u := by unfold tailBits bitsOfNat; simp
  rw [htailq] at hsLoop_ev
  have hfn := EvalTo.foldNat (EvalTo.constNat q) EvalTo.nil (by
    simpa [valToNat_natToVal, tailBits, wordToVal] using hsLoop_ev)
  simp only [Nat.add_zero] at hfn
  refine ⟨_, ?_, hfn⟩
  have hqCs : constValSteps (natToVal q) ≤ 4 * (q + 1) ^ 2 := by
    have := constValSteps_le (natToVal q)
    have := size_natToVal_le_linear q
    nlinarith
  nlinarith

/-- Concrete oracle-free `2^q`-path enumerator program simulating `M` (with polynomial step
bound `B`) across all `2^q` oracle-answer bitstrings `u ∈ {0, …, 2^q - 1}`. -/
def enumReplayProg (M : OracleProg) (B : PolyBound) (q : Nat) : OracleProg :=
  .letIn (OracleProg.polyEvalProg B (.valSize (.var 0)))
    (.foldNat (OracleProg.constNat (2 ^ q)) .nil
      (.letIn (buildBitsProg q)
        (.pair
          (.snd (.sim (OracleProg.constNat (encodeProg M)) (.var 4) (.var 0) (.var 3)))
          (.var 2))))

/-- `enumReplayProg M B q` is syntactically oracle-free regardless of whether `M` queries an
oracle. -/
theorem enumReplayProg_oracleFree (M : OracleProg) (B : PolyBound) (q : Nat) :
    (enumReplayProg M B q).OracleFree :=
  ⟨OracleProg.polyEvalProg_oracleFree B trivial,
   OracleProg.constNat_oracleFree (2 ^ q),
   trivial,
   ⟨buildBitsProg_oracleFree q,
    ⟨⟨OracleProg.constNat_oracleFree _, trivial, trivial, trivial⟩, trivial⟩⟩⟩

/-- **Key Lemma 1 (Oracle-Free `2^q`-Path Simulation, BGGO 1993):**
For EVERY `n ≥ 1`, EVERY query budget `q`, EVERY oracle `X : Oracle` (even undecidable!),
and EVERY machine `M` computing `n`-tuples of `A`-membership bits in polynomial time using
at most `q` adaptive queries to `X`, `enumReplayProg M B q` is an oracle-free polynomial-time
`(n, 2 ^ q)`-enumerator for `A`. -/
theorem bggo93_queries_implies_oracle_free_enum {A : Language} {X : Oracle}
    {M : OracleProg} {n q : Nat}
    (hcomp : ComputesTupleInQueries M X n q A) :
    IsPBoundedEnum n (2 ^ q) A := by
  obtain ⟨B, hM⟩ := hcomp
  let E := enumReplayProg M B q; have hof : E.OracleFree := enumReplayProg_oracleFree M B q
  let cCode := constValSteps (natToVal (encodeProg M))
  let cBits := 20 * (q + 1) ^ 3 + 40
  let cPow := 2 ^ q
  let cPowCs := constValSteps (natToVal cPow)
  let Bsz : PolyBound := ⟨2, 1⟩
  let BszN : PolyBound := Bsz.add (PolyBound.const (2 * n + 2))
  let Bbud : PolyBound := B.comp BszN
  let Bpoly : PolyBound := polyEvalValSizeBound B
  let Biter : PolyBound :=
    ((Bbud.add BszN).add (PolyBound.const (cCode + cBits + 4 * q + 40))).scale (4 * cPow + 12)
  let Btot : PolyBound :=
    (((Bpoly.comp BszN).add (Biter.scale (cPow + 1))).add
      (PolyBound.const (cPowCs + 40))).scale 4
  refine ⟨E, Btot, hof, fun xs => ?_⟩
  let v := tupleToVal n xs
  let bud := B.eval v.size; have hvSz : v.size = 2 * tupleLen n xs + 2 * n + 1 := size_tupleToVal n xs
  have hvBszN : v.size ≤ BszN.eval (tupleLen n xs) := by
    have h1 := PolyBound.add_le Bsz (PolyBound.const (2 * n + 2)) (tupleLen n xs)
    have h2 : 2 * tupleLen n xs ≤ Bsz.eval (tupleLen n xs) := by
      simp [Bsz, PolyBound.eval]; omega
    have h3 := PolyBound.le_const (2 * n + 2) (tupleLen n xs)
    dsimp only [BszN] at h1 ⊢; omega
  have hbud_le : bud ≤ Bbud.eval (tupleLen n xs) :=
    le_trans (B.mono hvBszN) (PolyBound.comp_le B BszN (tupleLen n xs))
  obtain ⟨sBud, hsBud_le, hsBud_ev⟩ := evalTo_polyEval_valSize (X := none) (ans := []) B v []
  have hsBud_poly : sBud ≤ (Bpoly.comp BszN).eval (tupleLen n xs) :=
    le_trans hsBud_le (le_trans (Bpoly.mono hvBszN) (PolyBound.comp_le Bpoly BszN (tupleLen n xs)))
  let simOut (u : Nat) : Val :=
    match evalCore none (bitsOfNat q u) [v] M bud with
    | none => .nil
    | some rIn => rIn.val
  have hsimOut_sz : ∀ u, (simOut u).size ≤ bud + 1 := by
    intro u; dsimp only [simOut]
    cases h : evalCore none (bitsOfNat q u) [v] M bud with
    | none => simp [Val.size]
    | some rIn =>
      have h1 := evalCore_size_le_steps h
      have h2 := (evalCore_steps_bounds h).2; dsimp only
      omega
  let stepProg : OracleProg :=
    .letIn (buildBitsProg q)
      (.pair (.snd (.sim (OracleProg.constNat (encodeProg M)) (.var 4) (.var 0) (.var 3)))
        (.var 2))
  let iterCost := (4 * cPow + 12) * (bud + v.size + cCode + cBits + 4 * q + 40)
  have hiter_poly : iterCost ≤ Biter.eval (tupleLen n xs) := by
    have h1 := PolyBound.add_le Bbud BszN (tupleLen n xs)
    have h2 := PolyBound.add_le (Bbud.add BszN)
      (PolyBound.const (cCode + cBits + 4 * q + 40)) (tupleLen n xs)
    have h3 := PolyBound.le_const (cCode + cBits + 4 * q + 40) (tupleLen n xs); rw [← PolyBound.scale_eval]
    exact Nat.mul_le_mul_left (4 * cPow + 12) (by omega)
  have hloop : ∀ c k (acc : Val), k + c = cPow → acc.size ≤ 1 + k * (bud + 2) →
      ∃ (outVal : Val) (s : Nat),
        s ≤ c * iterCost ∧
        (valToList outVal).length = c + (valToList acc).length ∧
        (∀ u, k ≤ u → u < cPow → simOut u ∈ valToList outVal) ∧
        (∀ w ∈ valToList acc, w ∈ valToList outVal) ∧
        FoldNatTo none [] [natToVal bud, v] stepProg k c acc outVal s 0 [] := by
    intro c
    induction c with
    | zero =>
      intro k acc _ _; exact ⟨acc, 0, by simp, by simp, fun u h1 h2 => by omega, fun _ hx => hx, FoldNatTo.zero⟩
    | succ c ih =>
      intro k acc hk haccSz; have hk_lt : k < cPow := by omega
      let nextAcc := Val.pair (simOut k) acc
      have hnextSz : nextAcc.size ≤ 1 + (k + 1) * (bud + 2) := by
        have hso := hsimOut_sz k
        simp only [nextAcc, Val.size]
        have : (k + 1) * (bud + 2) = k * (bud + 2) + (bud + 2) := by ring
        omega
      obtain ⟨outVal, sc, hsc_le, hlen, hmemNew, hmemOld, hsc_ev⟩ :=
        ih (k + 1) nextAcc (by omega) hnextSz
      obtain ⟨sBits, hsBits_le, hsBits_ev⟩ :=
        evalTo_buildBitsProg none [] [acc, natToVal bud, v] q k hk_lt
      have hsim := EvalTo.sim (X := none) (ans := [])
        (env := wordToVal (bitsOfNat q k) :: natToVal k :: acc :: [natToVal bud, v])
        (EvalTo.constNat (encodeProg M)) (EvalTo.var (idx := 4))
        (EvalTo.var (idx := 0)) (EvalTo.var (idx := 3))
      simp only [List.getD_cons_succ, List.getD_cons_zero, valToNat_natToVal,
        decodeProg_encodeProg, valToWord_wordToVal, Nat.add_zero] at hsim
      have hsnd := EvalTo.unOp (op := .snd) hsim
      have hsndEq : UnOp.apply .snd
          (match evalCore none (bitsOfNat q k) [v] M bud with
            | none => Val.pair (.bit false) .nil
            | some rIn => Val.pair (.bit true) rIn.val) = simOut k := by
        dsimp only [simOut]
        cases evalCore none (bitsOfNat q k) [v] M bud <;> rfl
      rw [hsndEq] at hsnd
      have hpair := EvalTo.binOp (op := .pair) hsnd (EvalTo.var (idx := 2))
      simp only [BinOp.apply, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero] at hpair
      have hstep := EvalTo.letIn hsBits_ev hpair
      simp only [Nat.add_zero] at hstep
      refine ⟨outVal, _, ?_, ?_, ?_, ?_, FoldNatTo.succ hstep hsc_ev⟩
      · have hansSz : (wordToVal (bitsOfNat q k)).size = 2 * q + 1 := by simp
        have hbudSz : (natToVal bud).size ≤ 2 * bud + 1 := size_natToVal_le_linear bud
        have hsoSz : (simOut k).size ≤ bud + 1 := hsimOut_sz k
        have haccBound : acc.size ≤ 1 + cPow * (bud + 2) := by
          have := Nat.mul_le_mul_right (bud + 2) (Nat.le_of_lt hk_lt)
          omega
        have hsBits_c : sBits ≤ cBits := hsBits_le
        have hdist1 : (c + 1) * iterCost = c * iterCost + iterCost := by ring
        have hstep_le : 1 + (1 + sBits + (1 + (1 + (1 + (cCode + (1 + v.size) +
            (1 + (wordToVal (bitsOfNat q k)).size) + (1 + (natToVal bud).size)) + bud + 2) +
            (simOut k).size) + (1 + acc.size) + ((simOut k).pair acc).size)) ≤ iterCost := by
          have hns : ((simOut k).pair acc).size = 1 + (simOut k).size + acc.size := rfl
          have hmul : (4 * cPow + 12) * (bud + v.size + cCode + cBits + 4 * q + 40) =
              4 * cPow * bud + 4 * cPow * v.size + 4 * cPow * cCode + 4 * cPow * cBits +
              16 * cPow * q + 160 * cPow + 12 * bud + 12 * v.size + 12 * cCode + 12 * cBits +
              48 * q + 480 := by ring
          dsimp only [iterCost]
          rw [hmul, hns]
          nlinarith
        change 1 + (1 + sBits + (1 + (1 + (1 + (cCode + (1 + v.size) +
          (1 + (wordToVal (bitsOfNat q k)).size) + (1 + (natToVal bud).size)) + bud + 2) +
          (simOut k).size) + (1 + acc.size) + ((simOut k).pair acc).size)) + sc ≤ (c + 1) * iterCost
        omega
      · simp only [nextAcc, valToList, List.length_cons] at hlen; omega
      · intro u hu1 hu2
        by_cases huk : u = k
        · subst huk; exact hmemOld (simOut u) (by simp [nextAcc, valToList])
        · exact hmemNew u (by omega) hu2
      · intro w hw; exact hmemOld w (by simp [nextAcc, valToList, hw])
  obtain ⟨outVal, sLoop, hsLoop_le, hlenOut, hmemOut, _, hsLoop_ev⟩ :=
    hloop cPow 0 .nil (by omega) (by simp [Val.size])
  have hfn := EvalTo.foldNat (EvalTo.constNat cPow) EvalTo.nil
    (by simpa [valToNat_natToVal] using hsLoop_ev)
  simp only [Nat.add_zero] at hfn
  have hE_et := EvalTo.letIn hsBud_ev hfn
  simp only [Nat.add_zero] at hE_et
  have htot_le : 1 + sBud + (1 + cPowCs + 1 + sLoop) ≤ Btot.eval (tupleLen n xs) := by
    have hs1 := PolyBound.add_le (Bpoly.comp BszN) (Biter.scale (cPow + 1)) (tupleLen n xs)
    have hs2 := PolyBound.add_le ((Bpoly.comp BszN).add (Biter.scale (cPow + 1)))
      (PolyBound.const (cPowCs + 40)) (tupleLen n xs)
    have hconst := PolyBound.le_const (cPowCs + 40) (tupleLen n xs)
    have hsc : sLoop ≤ (Biter.scale (cPow + 1)).eval (tupleLen n xs) := by
      rw [← PolyBound.scale_eval]
      exact le_trans hsLoop_le (Nat.mul_le_mul (by omega) hiter_poly)
    rw [← PolyBound.scale_eval]
    omega
  obtain ⟨resM, hresM, hqM, hvecM⟩ := hM xs
  have hresM_bud : evalCore (some X) [] [v] M bud = some resM :=
    evalCore_mono_le hresM (B.mono (by omega))
  obtain ⟨ans, hansLen, hansReplay⟩ := evalCore_replay hresM_bud
  let fullAns := ans ++ List.replicate (q - ans.length) false
  have hfullLen : fullAns.length = q := by simp [fullAns]; omega
  let uStar := natOfBits fullAns
  have huStar_lt : uStar < cPow := by
    have := natOfBits_lt fullAns; rw [hfullLen] at this; exact this
  have hbitsStar : bitsOfNat q uStar = fullAns := by
    rw [← hfullLen]; exact bitsOfNat_natOfBits fullAns
  have hsimStar : simOut uStar = resM.val := by
    dsimp only [simOut]
    rw [hbitsStar, hansReplay (List.replicate (q - ans.length) false)]
  refine ⟨_, hE_et (Btot.eval (tupleLen n xs)) htot_le, ?_, ?_⟩
  · simp only [valToVecList, List.length_map, hlenOut, valToList, List.length_nil, Nat.add_zero]
    exact le_refl _
  · rw [← hvecM, ← hsimStar]
    exact List.mem_map.mpr ⟨simOut uStar, hmemOut uStar (Nat.zero_le _) huStar_lt, rfl⟩

/-- **Immediate Corollary (`bggo93_not_superterse_implies_strict_enum`):**
If `A` is NOT `p`-superterse, then there exists `n ≥ 1` such that `A` is
`(n, 2 ^ (n - 1))`-polynomial-time enumerable in pure oracle-free `P`. -/
theorem bggo93_not_superterse_implies_strict_enum {A : Language}
    (h : ¬ IsPSuperterse A) :
    ∃ n : Nat, 1 ≤ n ∧ IsPBoundedEnum n (2 ^ (n - 1)) A := by
  unfold IsPSuperterse at h
  push Not at h
  obtain ⟨n, hn, X, M, hcomp⟩ := h
  exact ⟨n, hn, bggo93_queries_implies_oracle_free_enum hcomp⟩

/-- Weakened strict-enumeration corollary with bound `2 ^ n - 1` (since `2 ^ (n - 1) ≤ 2 ^ n - 1`
for every `n ≥ 1`). -/
theorem bggo93_not_superterse_implies_lt_two_pow_enum {A : Language}
    (h : ¬ IsPSuperterse A) :
    ∃ n : Nat, 1 ≤ n ∧ IsPBoundedEnum n (2 ^ n - 1) A := by
  obtain ⟨n, hn, henum⟩ := bggo93_not_superterse_implies_strict_enum h
  have hle : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    rw [Nat.add_sub_cancel, Nat.pow_succ]
    omega
  exact ⟨n, hn, henum.mono_k hle⟩

/-! ## Section 7: Key Lemma 2 — `p`-Selective Sets Are `p`-Verbose -/

/-- A binary selector `selFn` is sound for language `A` if whenever `A x` or `A y` holds,
`selFn x y = true` forces `A x = true` and `selFn x y = false` forces `A y = true`. -/
def SelectorSound (A : Language) (selFn : Word → Word → Bool) : Prop :=
  ∀ x y : Word, (A x = true ∨ A y = true) → A (if selFn x y then x else y) = true

/-- Flat linear-cut invariant: `A`-members form a contiguous prefix of `xs`. -/
def HasLinearCut (A : Language) (xs : List (Nat × Word)) : Prop :=
  ∀ i j, i < j → (hi : i < xs.length) → (hj : j < xs.length) →
    A xs[j].2 = true → A xs[i].2 = true

/-- Pivot-partition quicksort on indexed words using a (possibly non-transitive) tournament
selector `selFn`: partitions around the head pivot into winners (`left`) and losers (`right`). -/
def pivotSort (selFn : Word → Word → Bool) : List (Nat × Word) → List (Nat × Word)
  | [] => []
  | p :: rest =>
      let left := rest.filter (fun z => selFn z.2 p.2)
      let right := rest.filter (fun z => !selFn z.2 p.2)
      have _hl : left.length < (p :: rest).length :=
        Nat.lt_succ_of_le (List.length_filter_le _ _)
      have _hr : right.length < (p :: rest).length :=
        Nat.lt_succ_of_le (List.length_filter_le _ _)
      pivotSort selFn left ++ [p] ++ pivotSort selFn right
termination_by l => l.length

/-- Tournament insertion of item `x` before the first element `y` beaten by `x` (`selFn x y`). -/
def selInsert (selFn : Word → Word → Bool) (x : Nat × Word) :
    List (Nat × Word) → List (Nat × Word)
  | [] => [x]
  | y :: ys => if selFn x.2 y.2 then x :: y :: ys else y :: selInsert selFn x ys

/-- Iterative tournament insertion sort over indexed words. -/
def selSort (selFn : Word → Word → Bool) : List (Nat × Word) → List (Nat × Word)
  | [] => []
  | x :: xs => selInsert selFn x (selSort selFn xs)

private theorem hasLinearCut_cons_iff {A : Language} {y : Nat × Word} {ys : List (Nat × Word)} :
    HasLinearCut A (y :: ys) ↔
      (∀ z ∈ ys, A z.2 = true → A y.2 = true) ∧ HasLinearCut A ys := by
  constructor
  · intro h
    refine ⟨fun z hz hAz => ?_, fun i j hij hi hj => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
      exact h 0 (k + 1) (by omega) (by simp) (by simp; omega) hAz
    · exact h (i + 1) (j + 1) (by omega) (by simp; omega) (by simp; omega)
  · rintro ⟨hhead, htail⟩ i j hij hi hj hAj
    cases i with
    | zero =>
      cases j with | zero => omega | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hAj ⊢
        exact hhead (ys[j']'(by simp at hj; omega)) (List.getElem_mem (by simp at hj; omega)) hAj
    | succ i' =>
      cases j with | zero => omega | succ j' =>
        simp only [List.getElem_cons_succ] at hAj ⊢
        exact htail i' j' (by omega) (by simp at hi; omega) (by simp at hj; omega) hAj

private theorem hasLinearCut_append {A : Language} {l r : List (Nat × Word)}
    (hl : HasLinearCut A l) (hr : HasLinearCut A r)
    (hcross : ∀ x ∈ l, ∀ y ∈ r, A y.2 = true → A x.2 = true) :
    HasLinearCut A (l ++ r) := by
  intro i j hij hi hj hAj
  by_cases hiL : i < l.length
  · by_cases hjL : j < l.length
    · rw [List.getElem_append_left hiL]
      rw [List.getElem_append_left hjL] at hAj
      exact hl i j hij hiL hjL hAj
    · rw [List.getElem_append_left hiL]
      rw [List.getElem_append_right (by omega)] at hAj
      exact hcross l[i] (List.getElem_mem hiL) (r[j - l.length]'(by simp at hj; omega))
        (List.getElem_mem (by simp at hj; omega)) hAj
  · rw [List.getElem_append_right (by omega)]
    rw [List.getElem_append_right (by omega)] at hAj
    exact hr (i - l.length) (j - l.length) (by omega)
      (by simp at hi; omega) (by simp at hj; omega) hAj

/-- `pivotSort` preserves membership, preserves length, and enforces `HasLinearCut A` for every
sound (even non-transitive) tournament selector `selFn`. -/
theorem pivotSort_spec {A : Language} {selFn : Word → Word → Bool}
    (hsound : SelectorSound A selFn) (items : List (Nat × Word)) :
    (∀ z, z ∈ pivotSort selFn items ↔ z ∈ items) ∧
    (pivotSort selFn items).length = items.length ∧
    HasLinearCut A (pivotSort selFn items) := by
  induction items using WellFounded.induction (r := InvImage (· < ·) List.length)
    (InvImage.wf List.length Nat.lt_wfRel.wf) with
  | h items ih =>
    cases items with | nil => simp [pivotSort, HasLinearCut] | cons p rest =>
      let left := rest.filter (fun z => selFn z.2 p.2)
      let right := rest.filter (fun z => !selFn z.2 p.2)
      have hlLt : left.length < (p :: rest).length :=
        Nat.lt_succ_of_le (List.length_filter_le _ _)
      have hrLt : right.length < (p :: rest).length :=
        Nat.lt_succ_of_le (List.length_filter_le _ _)
      obtain ⟨hml, hll, hcl⟩ := ih left hlLt
      obtain ⟨hmr, hlr, hcr⟩ := ih right hrLt
      have hlenPart : left.length + right.length = rest.length := by
        have haux : ∀ (l : List (Nat × Word)) (f : Nat × Word → Bool),
            (l.filter f).length + (l.filter (fun z => !f z)).length = l.length := by
          intro l f
          induction l with
          | nil => simp
          | cons x xs ihx =>
            simp only [List.filter_cons, List.length_cons]
            cases f x <;> simp <;> omega
        exact haux rest (fun z => selFn z.2 p.2)
      have hlp : ∀ x ∈ pivotSort selFn left, A p.2 = true → A x.2 = true := by
        intro x hx hAp
        have hfx := (List.mem_filter.mp ((hml x).mp hx)).2
        simpa [hfx] using hsound x.2 p.2 (Or.inr hAp)
      have hpr : ∀ y ∈ pivotSort selFn right, A y.2 = true → A p.2 = true := by
        intro y hy hAy
        have hfy := (List.mem_filter.mp ((hmr y).mp hy)).2
        have hfalse : selFn y.2 p.2 = false := by cases h : selFn y.2 p.2 <;> simp [h] at hfy ⊢
        simpa [hfalse] using hsound y.2 p.2 (Or.inl hAy)
      have hEqPiv : pivotSort selFn (p :: rest) =
          pivotSort selFn left ++ [p] ++ pivotSort selFn right := by
        rw [pivotSort]
      rw [hEqPiv]
      refine ⟨fun z => ?_, ?_, ?_⟩
      · simp only [List.mem_append, hml, hmr, List.mem_cons, List.not_mem_nil, or_false,
          left, right, List.mem_filter, Bool.not_eq_true']
        constructor
        · rintro ((⟨hz, _⟩ | rfl) | ⟨hz, _⟩)
          · exact Or.inr hz
          · exact Or.inl rfl
          · exact Or.inr hz
        · rintro (rfl | hz)
          · exact Or.inl (Or.inr rfl)
          · cases selFn z.2 p.2
            · exact Or.inr ⟨hz, rfl⟩
            · exact Or.inl (Or.inl ⟨hz, rfl⟩)
      · simp only [List.length_append, hll, hlr, List.length_cons, List.length_nil]
        omega
      · apply hasLinearCut_append
        · exact hasLinearCut_append hcl (by intro i j hij hi hj; simp at hi hj; omega)
            (fun x hx y hy hAy => by simp at hy; subst hy; exact hlp x hx hAy)
        · exact hcr
        · intro x hx y hy hAy
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hxL | rfl
          · exact hlp x hxL (hpr y hy hAy)
          · exact hpr y hy hAy

/-- `selInsert` preserves membership, increments length by `1`, and preserves `HasLinearCut A`
for every sound (possibly non-transitive) tournament selector `selFn`. -/
theorem selInsert_spec {A : Language} {selFn : Word → Word → Bool}
    (hsound : SelectorSound A selFn) (x : Nat × Word) (xs : List (Nat × Word))
    (hcut : HasLinearCut A xs) :
    (∀ z, z ∈ selInsert selFn x xs ↔ z = x ∨ z ∈ xs) ∧
    (selInsert selFn x xs).length = xs.length + 1 ∧
    HasLinearCut A (selInsert selFn x xs) := by
  induction xs with
  | nil =>
    refine ⟨fun z => by simp [selInsert], by simp [selInsert],
      fun i j hij hi hj => by simp [selInsert] at hi hj; omega⟩
  | cons y ys ih =>
    rcases hasLinearCut_cons_iff.mp hcut with ⟨hhead, htail⟩
    obtain ⟨hm, hl, hc⟩ := ih htail
    simp only [selInsert]
    cases hs : selFn x.2 y.2 with
    | true =>
      simp only [↓reduceIte]
      refine ⟨fun z => by simp, by simp, ?_⟩
      rw [hasLinearCut_cons_iff]
      refine ⟨fun z hz hAz => ?_, hcut⟩
      have hAy : A y.2 = true := by
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hzy
        · exact hAz
        · exact hhead z hzy hAz
      simpa [hs] using hsound x.2 y.2 (Or.inr hAy)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun z => by simp [hm, or_left_comm], by simp [hl], ?_⟩
      rw [hasLinearCut_cons_iff]
      refine ⟨fun z hz hAz => ?_, hc⟩
      rcases (hm z).mp hz with rfl | hzy
      · simpa [hs] using hsound z.2 y.2 (Or.inl hAz)
      · exact hhead z hzy hAz

/-- Pure binary-search step maintaining `[lo, hi]` over a `HasLinearCut` list. -/
def cutSearchStep (A : Language) (sorted : List (Nat × Word)) (st : Nat × Nat) : Nat × Nat :=
  let (lo, hi) := st
  if lo < hi then
    let mid := (lo + hi) / 2
    if A (sorted.getD mid (0, [])).2 then (mid + 1, hi) else (lo, mid)
  else (lo, hi)

/-- Iterate `cutSearchStep` `k` times from `(lo, hi)`. -/
def cutSearchIter (A : Language) (sorted : List (Nat × Word)) : Nat → Nat × Nat → Nat × Nat
  | 0, st => st
  | k + 1, st => cutSearchIter A sorted k (cutSearchStep A sorted st)

/-- Correctness of `cutSearchIter`: if `hi - lo + 1 ≤ 2 ^ k` and `[lo, hi]` brackets the cut of
a `HasLinearCut` list `sorted`, then after `k` adaptive queries `lo' = hi'` equals the exact cut! -/
theorem cutSearchIter_spec {A : Language} {sorted : List (Nat × Word)}
    (hcut : HasLinearCut A sorted) :
    ∀ k lo hi, lo ≤ hi → hi ≤ sorted.length → hi - lo + 1 ≤ 2 ^ k →
      (∀ i < lo, (h : i < sorted.length) → A sorted[i].2 = true) →
      (∀ i, hi ≤ i → (h : i < sorted.length) → A sorted[i].2 = false) →
      let res := cutSearchIter A sorted k (lo, hi)
      res.1 = res.2 ∧ res.1 ≤ sorted.length ∧
      ∀ i (h : i < sorted.length), A sorted[i].2 = decide (i < res.1) := by
  intro k
  induction k with
  | zero =>
    intro lo hi hle hhi hspan hlo hhi_f
    simp only [Nat.pow_zero] at hspan
    obtain rfl : lo = hi := by omega
    refine ⟨rfl, hhi, fun i hi_lt => ?_⟩
    by_cases h : i < lo
    · simp [cutSearchIter, h, hlo i h hi_lt]
    · simp [cutSearchIter, h, hhi_f i (by omega) hi_lt]
  | succ k ih =>
    intro lo hi hle hhi hspan hlo hhi_f
    simp only [cutSearchIter, cutSearchStep]
    by_cases hlt : lo < hi
    · simp only [hlt, ↓reduceIte]
      set mid := (lo + hi) / 2
      have hmid_lt : mid < sorted.length := by omega
      have hget : (sorted.getD mid (0, [])).2 = sorted[mid].2 := by
        simp [List.getD_eq_getElem?_getD, hmid_lt]
      rw [hget]
      cases hAmid : A sorted[mid].2 with
      | true =>
        simp only [↓reduceIte]
        apply ih (mid + 1) hi (by omega) hhi (by rw [Nat.pow_succ] at hspan; omega)
        · intro i hi_lt hlt_s
          by_cases him : i = mid
          · subst him; exact hAmid
          · exact hcut i mid (by omega) hlt_s hmid_lt hAmid
        · exact hhi_f
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply ih lo mid (by omega) (by omega) (by rw [Nat.pow_succ] at hspan; omega) hlo
        · intro i hi_ge hlt_s
          by_cases him : i = mid
          · subst him; exact hAmid
          · cases hAi : A sorted[i].2 with
            | false => rfl
            | true =>
              have := hcut mid i (by omega) hmid_lt hlt_s hAi
              rw [hAmid] at this; cases this
    · simp only [hlt, ↓reduceIte]
      obtain rfl : lo = hi := by omega
      exact ih lo lo (le_refl _) hhi (by have := Nat.one_le_pow k 2 (by omega); omega) hlo hhi_f

/-! ### Concrete `OracleProg` Implementation of Tournament Sort + Binary Search -/

/-- Encode an indexed word `(idx, w)` into `Val`. -/
def itemToVal (it : Nat × Word) : Val :=
  Val.pair (natToVal it.1) (wordToVal it.2)

/-- Encode a list of indexed words into `Val`. -/
def itemsToVal (xs : List (Nat × Word)) : Val :=
  listToVal (xs.map itemToVal)

/-- Program reversing list `e` into a new list. -/
def revProg (e : OracleProg) : OracleProg :=
  .foldList e .nil (.pair (.var 0) (.var 1))

/-- Program fetching element at index `var idxIdx` from list `var xsIdx` by iterating `.snd`. -/
def nthAtProg (xsIdx idxIdx : Nat) : OracleProg :=
  .fst (.foldNat (.var idxIdx) (.var xsIdx) (.snd (.var 1)))

/-- Program testing whether original index `var jIdx` appears in the first `var cutIdx` entries of
`var sortedIdx`, returning `.bit true` iff found. -/
def lookupBitAtProg (sortedIdx cutIdx jIdx : Nat) : OracleProg :=
  .fst (.foldNat (.var cutIdx) (.pair (.bit false) (.var sortedIdx))
    (.pair
      (.cond (.fst (.var 1)) (.bit true)
        (.eqVal (.fst (.fst (.snd (.var 1)))) (.var (jIdx + 2))))
      (.snd (.snd (.var 1)))))

/-- Complete `p`-verbose oracle program for fixed arity `n ≥ 1` built from a `p`-selector
`(sel, B)`: sorts the `n` inputs via iterative tournament insertion (`0` queries), locates the
linear cut via binary search in `Nat.clog 2 (n + 1)` adaptive queries to `A`, and reconstructs
the `n`-bit membership vector in original order. -/
def pSelectiveVerboseProg (sel : OracleProg) (B : PolyBound) (n : Nat) : OracleProg :=
  .letIn (OracleProg.polyEvalProg B (.valSize (.var 0)))
    (.letIn
      (.snd (.foldList (.var 1) (.pair .nil .nil)
        (.letIn (.pair (.fst (.var 1)) (.var 0))
          (.letIn
            (.foldList (.snd (.var 2)) (.pair (.bit false) .nil)
              (.cond (.fst (.var 1))
                (.pair (.bit true) (.pair (.var 0) (.snd (.var 1))))
                (.cond
                  (.snd (.sim (OracleProg.constNat (encodeProg sel))
                    (.pair (.snd (.var 2)) (.snd (.var 0))) .nil (.var 5)))
                  (.pair (.bit true) (.pair (.var 0) (.pair (.var 2) (.snd (.var 1)))))
                  (.pair (.bit false) (.pair (.var 0) (.snd (.var 1)))))))
            (.pair
              (.natAdd (.fst (.var 3)) (OracleProg.constNat 1))
              (revProg (.cond (.fst (.var 0)) (.snd (.var 0))
                (.pair (.var 1) (.snd (.var 0))))))))))
      (.letIn
        (.fst (.foldNat (OracleProg.constNat (Nat.clog 2 (n + 1)))
          (.pair .nil (OracleProg.constNat n))
          (.cond (.natLt (.fst (.var 1)) (.snd (.var 1)))
            (.letIn (.natDiv2 (.natAdd (.fst (.var 1)) (.snd (.var 1))))
              (.cond
                (.query (.snd (nthAtProg 3 0)))
                (.pair (.natAdd (.var 0) (OracleProg.constNat 1)) (.snd (.var 2)))
                (.pair (.fst (.var 2)) (.var 0))))
            (.var 1))))
        (.foldNat (OracleProg.constNat n) .nil
          (.letIn (.natSub (OracleProg.constNat (n - 1)) (.var 0))
            (.pair (lookupBitAtProg 4 3 0) (.var 2))))))

private theorem size_listToVal_drop (vs : List Val) (k : Nat) :
    (listToVal (vs.drop k)).size ≤ (listToVal vs).size := by
  induction vs generalizing k with
  | nil => simp [listToVal]
  | cons a as ih =>
    cases k with
    | zero => exact le_refl _
    | succ k' =>
      simp only [List.drop_succ_cons, listToVal, Val.size]
      have := ih k'; omega

private theorem evalTo_revProg {X ans env e vs se}
    (he : EvalTo X ans env e (listToVal vs) se 0 ans) :
    ∃ s : Nat, s ≤ se + (vs.length + 1) * (4 * (listToVal vs).size + 10) ∧
      EvalTo X ans env (revProg e) (listToVal vs.reverse) s 0 ans := by
  have hloop : ∀ (l acc : List Val),
      ∃ s : Nat, s ≤ l.length * (2 * (listToVal l).size + 2 * (listToVal acc).size + 10) ∧
        FoldListTo X ans env (.pair (.var 0) (.var 1)) l (listToVal acc)
          (listToVal (l.reverse ++ acc)) s 0 ans := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨0, by simp, FoldListTo.nil⟩
    | cons hd tl ih =>
      intro acc
      obtain ⟨st, hst, htev⟩ := ih (hd :: acc)
      have hp := EvalTo.binOp (op := .pair)
        (EvalTo.var (X := X) (ans := ans) (env := hd :: listToVal acc :: env) (idx := 0))
        (EvalTo.var (idx := 1))
      simp only [BinOp.apply, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at hp
      refine ⟨_, ?_, by
        simpa [listToVal, List.reverse_cons, List.append_assoc] using FoldListTo.cons hp htev⟩
      have hsz1 : (listToVal (hd :: tl)).size = 1 + hd.size + (listToVal tl).size := rfl
      have hsz2 : (listToVal (hd :: acc)).size = 1 + hd.size + (listToVal acc).size := rfl
      have hmul : tl.length * (2 * (listToVal tl).size + 2 * (listToVal (hd :: acc)).size + 10) ≤
          tl.length * (2 * (listToVal (hd :: tl)).size + 2 * (listToVal acc).size + 10) :=
        Nat.mul_le_mul_left tl.length (by omega)
      simp only [List.length_cons]
      have : (tl.length + 1) * (2 * (listToVal (hd :: tl)).size + 2 * (listToVal acc).size + 10) =
          tl.length * (2 * (listToVal (hd :: tl)).size + 2 * (listToVal acc).size + 10) +
          (2 * (listToVal (hd :: tl)).size + 2 * (listToVal acc).size + 10) := by ring
      have : (Val.pair hd (listToVal acc)).size = 1 + hd.size + (listToVal acc).size := rfl
      omega
  obtain ⟨sl, hsl, hlev⟩ := hloop vs []
  have hfl := EvalTo.foldList he EvalTo.nil (by
    simpa [valToList_listToVal, listToVal, List.append_nil] using hlev)
  simp only [Nat.add_zero] at hfl
  refine ⟨_, ?_, hfl⟩
  have hnil : (listToVal []).size = 1 := rfl
  rw [hnil] at hsl
  have h1 : vs.length * (2 * (listToVal vs).size + 2 * 1 + 10) ≤
      vs.length * (4 * (listToVal vs).size + 10) :=
    Nat.mul_le_mul_left _ (by have := (listToVal vs).size_pos; omega)
  have : (vs.length + 1) * (4 * (listToVal vs).size + 10) =
      vs.length * (4 * (listToVal vs).size + 10) + (4 * (listToVal vs).size + 10) := by ring
  omega

private theorem evalTo_nthAtProg {X ans env xsIdx idxIdx} (xs : List (Nat × Word)) (target : Nat)
    (hxs : env.getD xsIdx .nil = itemsToVal xs)
    (hidx : env.getD idxIdx .nil = natToVal target)
    (htarget : target < xs.length) :
    ∃ s : Nat,
      s ≤ (xs.length + 2) * (4 * (itemsToVal xs).size + 10) ∧
      EvalTo X ans env (nthAtProg xsIdx idxIdx) (itemToVal (xs[target]'htarget)) s 0 ans := by
  let vs := xs.map itemToVal
  have hloop : ∀ c k, k + c ≤ vs.length →
      ∃ s : Nat, s ≤ c * (2 * (listToVal vs).size + 4) ∧
        FoldNatTo X ans env (.snd (.var 1)) k c (listToVal (vs.drop k))
          (listToVal (vs.drop (k + c))) s 0 ans := by
    intro c
    induction c with
    | zero => intro k _; exact ⟨0, by simp, FoldNatTo.zero⟩
    | succ c ih =>
      intro k hk
      obtain ⟨sc, hsc, hcev⟩ := ih (k + 1) (by omega)
      have hdrop : vs.drop k = vs[k]'(by omega) :: vs.drop (k + 1) := List.drop_eq_getElem_cons (by omega)
      have hstep := EvalTo.unOp (op := .snd)
        (EvalTo.var (X := X) (ans := ans) (env := natToVal k :: listToVal (vs.drop k) :: env) (idx := 1))
      simp only [List.getD_cons_succ, List.getD_cons_zero] at hstep
      have hsnd : UnOp.apply .snd (listToVal (vs.drop k)) = listToVal (vs.drop (k + 1)) := by
        rw [hdrop]; rfl
      rw [hsnd] at hstep
      refine ⟨_, ?_, by simpa [Nat.add_assoc, Nat.add_comm 1 c] using FoldNatTo.succ hstep hcev⟩
      have h1 := size_listToVal_drop vs k
      have h2 := size_listToVal_drop vs (k + 1)
      have : (c + 1) * (2 * (listToVal vs).size + 4) =
          c * (2 * (listToVal vs).size + 4) + (2 * (listToVal vs).size + 4) := by ring
      omega
  obtain ⟨sl, hsl, hlev⟩ := hloop target 0 (by simp [vs]; omega)
  have hvarI := EvalTo.var (X := X) (ans := ans) (env := env) (idx := idxIdx)
  rw [hidx] at hvarI
  have hvarX := EvalTo.var (X := X) (ans := ans) (env := env) (idx := xsIdx)
  rw [hxs] at hvarX
  have hfn := EvalTo.foldNat hvarI hvarX (by
    simpa [itemsToVal, vs, valToNat_natToVal, Nat.zero_add] using hlev)
  simp only [Nat.add_zero] at hfn
  have hfst := EvalTo.unOp (op := .fst) hfn
  have hdropT : vs.drop target = itemToVal (xs[target]'htarget) :: vs.drop (target + 1) := by
    rw [List.drop_eq_getElem_cons (by simp [vs]; omega)]; simp [vs]
  have hfstEq : UnOp.apply .fst (listToVal (vs.drop target)) = itemToVal (xs[target]'htarget) := by
    rw [hdropT]; rfl
  rw [hfstEq] at hfst
  refine ⟨_, ?_, hfst⟩
  have hszT : (itemToVal (xs[target]'htarget)).size ≤ (listToVal vs).size := by
    have h1 := size_listToVal_drop vs target; rw [hdropT] at h1; simp [listToVal, Val.size] at h1; omega
  have hszI : (natToVal target).size ≤ 2 * xs.length + 1 :=
    le_trans (size_natToVal_le_linear target) (by omega)
  have hlenSz : xs.length ≤ (listToVal vs).size := by
    have haux : ∀ l : List Val, l.length ≤ (listToVal l).size := by
      intro l; induction l with | nil => simp [listToVal, Val.size] | cons a as ih =>
        simp [listToVal, Val.size]; omega
    simpa [vs] using haux vs
  have hmul : target * (2 * (listToVal vs).size + 4) ≤ xs.length * (4 * (listToVal vs).size + 10) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hdist : (xs.length + 2) * (4 * (listToVal vs).size + 10) =
      xs.length * (4 * (listToVal vs).size + 10) + 2 * (4 * (listToVal vs).size + 10) := by ring
  dsimp only [itemsToVal, vs] at hdist hmul hsl hszT hlenSz ⊢
  omega

private theorem evalTo_lookupBitAtProg {X ans env sortedIdx cutIdx jIdx}
    (sorted : List (Nat × Word)) (cut j pIdx : Nat)
    (hsorted : env.getD sortedIdx .nil = itemsToVal sorted)
    (hcut : env.getD cutIdx .nil = natToVal cut)
    (hj : env.getD jIdx .nil = natToVal j)
    (hcutLe : cut ≤ sorted.length) (hjLt : j < sorted.length)
    (hpLt : pIdx < sorted.length) (hpEq : sorted[pIdx].1 = j)
    (huniq : ∀ q (hq : q < sorted.length), sorted[q].1 = j → q = pIdx) :
    ∃ s : Nat,
      s ≤ (sorted.length + 2) * (16 * (itemsToVal sorted).size + 36) ∧
      EvalTo X ans env (lookupBitAtProg sortedIdx cutIdx jIdx) (.bit (decide (pIdx < cut))) s 0 ans := by
  let vs := sorted.map itemToVal
  have hjSz : (natToVal j).size ≤ 2 * sorted.length + 1 :=
    le_trans (size_natToVal_le_linear j) (by omega)
  have hlenSz : sorted.length ≤ (listToVal vs).size := by
    have haux : ∀ l : List Val, l.length ≤ (listToVal l).size := by
      intro l; induction l with | nil => simp [listToVal, Val.size] | cons a as ih =>
        simp [listToVal, Val.size]; omega
    simpa [vs] using haux vs
  have hloop : ∀ c k (found : Bool), k + c = cut →
      ∃ s : Nat, s ≤ c * (16 * (listToVal vs).size + 34) ∧
        FoldNatTo X ans env
          (.pair
            (.cond (.fst (.var 1)) (.bit true)
              (.eqVal (.fst (.fst (.snd (.var 1)))) (.var (jIdx + 2))))
            (.snd (.snd (.var 1))))
          k c (Val.pair (.bit found) (listToVal (vs.drop k)))
          (Val.pair (.bit (found || decide (k ≤ pIdx ∧ pIdx < cut))) (listToVal (vs.drop cut)))
          s 0 ans := by
    intro c
    induction c with
    | zero =>
      intro k found hk
      have hkc : k = cut := by omega
      subst hkc
      have hnot : ¬ (k ≤ pIdx ∧ pIdx < k) := by omega
      exact ⟨0, by simp, by simpa [hnot] using FoldNatTo.zero⟩
    | succ c ih =>
      intro k found hk
      have hkLt : k < sorted.length := by omega
      let nextF := found || decide (sorted[k].1 = j)
      obtain ⟨sc, hsc, hcev⟩ := ih (k + 1) nextF (by omega)
      let env' := natToVal k :: Val.pair (.bit found) (listToVal (vs.drop k)) :: env
      have hdrop : vs.drop k = itemToVal sorted[k] :: vs.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [vs]; omega)]; simp [vs]
      have hfst1 := EvalTo.unOp (op := .fst) (EvalTo.var (X := X) (ans := ans) (env := env') (idx := 1))
      simp only [env', List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hfst1
      have hsnd1 := EvalTo.unOp (op := .snd) (EvalTo.var (X := X) (ans := ans) (env := env') (idx := 1))
      simp only [env', List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hsnd1
      have htail := EvalTo.unOp (op := .snd) hsnd1
      have htailEq : UnOp.apply .snd (listToVal (vs.drop k)) = listToVal (vs.drop (k + 1)) := by
        rw [hdrop]; rfl
      rw [htailEq] at htail
      have hszK := size_listToVal_drop vs k
      have hszK1 := size_listToVal_drop vs (k + 1)
      have hszIt : (itemToVal sorted[k]).size ≤ (listToVal vs).size := by
        rw [hdrop] at hszK; simp [listToVal, Val.size] at hszK; omega
      have hszKey : (natToVal sorted[k].1).size ≤ (itemToVal sorted[k]).size := by
        simp [itemToVal, Val.size]; omega
      have hcond : ∃ sC, sC ≤ 9 * (listToVal vs).size + 18 ∧
          EvalTo X ans env'
            (.cond (.fst (.var 1)) (.bit true)
              (.eqVal (.fst (.fst (.snd (.var 1)))) (.var (jIdx + 2))))
            (.bit nextF) sC 0 ans := by
        cases found with
        | true =>
          have hb := EvalTo.cond (fBr := .eqVal (.fst (.fst (.snd (.var 1)))) (.var (jIdx + 2)))
            hfst1 (by simpa [Val.isTrue] using EvalTo.bit (X := X) (ans := ans) (env := env') (b := true))
          simp only [Nat.add_zero] at hb
          refine ⟨_, ?_, by simpa [nextF] using hb⟩
          simp only [Val.size]; omega
        | false =>
          have hhd := EvalTo.unOp (op := .fst) hsnd1
          have hhdEq : UnOp.apply .fst (listToVal (vs.drop k)) = itemToVal sorted[k] := by
            rw [hdrop]; rfl
          rw [hhdEq] at hhd
          have hkey := EvalTo.unOp (op := .fst) hhd
          have hkeyEq : UnOp.apply .fst (itemToVal sorted[k]) = natToVal sorted[k].1 := rfl
          rw [hkeyEq] at hkey
          have hvarJ := EvalTo.var (X := X) (ans := ans) (env := env') (idx := jIdx + 2)
          have hgetJ : env'.getD (jIdx + 2) .nil = natToVal j := by
            simp only [env', List.getD_cons_succ, hj]
          rw [hgetJ] at hvarJ
          have heq := EvalTo.binOp (op := .eqVal) hkey hvarJ
          simp only [BinOp.apply, Nat.add_zero] at heq
          have hdec : decide (natToVal sorted[k].1 = natToVal j) = decide (sorted[k].1 = j) := by
            by_cases h : sorted[k].1 = j
            · simp [h]
            · have hne : natToVal sorted[k].1 ≠ natToVal j := fun he =>
                h (by simpa using congrArg valToNat he)
              simp [h, hne]
          rw [hdec] at heq
          have hb := EvalTo.cond (t := .bit true) hfst1 (by simpa [Val.isTrue] using heq)
          simp only [Nat.add_zero] at hb
          refine ⟨_, ?_, by simpa [nextF] using hb⟩
          simp only [Val.size]; omega
      obtain ⟨sC, hsC, hcondEv⟩ := hcond
      have hpr := EvalTo.binOp (op := .pair) hcondEv htail
      simp only [BinOp.apply, Nat.add_zero] at hpr
      have hboolEq : (nextF || decide (k + 1 ≤ pIdx ∧ pIdx < cut)) =
          (found || decide (k ≤ pIdx ∧ pIdx < cut)) := by
        dsimp only [nextF]
        have hkIff : sorted[k].1 = j ↔ k = pIdx :=
          ⟨fun h => huniq k hkLt h, fun h => by subst h; exact hpEq⟩
        by_cases hkp : k = pIdx
        · have hk1 : sorted[k].1 = j := hkIff.mpr hkp
          have h1 : k ≤ pIdx ∧ pIdx < cut := by omega
          simp [hk1, h1]
        · have hk1 : sorted[k].1 ≠ j := fun hh => hkp (hkIff.mp hh)
          have hiff : (k + 1 ≤ pIdx ∧ pIdx < cut) ↔ (k ≤ pIdx ∧ pIdx < cut) := by omega
          simp [hk1, hiff]
      rw [hboolEq] at hcev
      refine ⟨_, ?_, FoldNatTo.succ hpr hcev⟩
      have : (c + 1) * (16 * (listToVal vs).size + 34) =
          c * (16 * (listToVal vs).size + 34) + (16 * (listToVal vs).size + 34) := by ring
      simp only [Val.size]; omega
  obtain ⟨sl, hsl, hlev⟩ := hloop cut 0 false (by omega)
  have hvarC := EvalTo.var (X := X) (ans := ans) (env := env) (idx := cutIdx)
  rw [hcut] at hvarC
  have hvarS := EvalTo.var (X := X) (ans := ans) (env := env) (idx := sortedIdx)
  rw [hsorted] at hvarS
  have hinit := EvalTo.binOp (op := .pair) (EvalTo.bit (b := false)) hvarS
  simp only [BinOp.apply, Nat.add_zero] at hinit
  have hfn := EvalTo.foldNat hvarC hinit (by
    simpa [itemsToVal, vs, valToNat_natToVal, Nat.zero_le, true_and, Bool.false_or] using hlev)
  simp only [Nat.add_zero] at hfn
  have hfst := EvalTo.unOp (op := .fst) hfn
  simp only [UnOp.apply] at hfst
  refine ⟨_, ?_, hfst⟩
  have hcutSz : (natToVal cut).size ≤ 2 * sorted.length + 1 :=
    le_trans (size_natToVal_le_linear cut) (by omega)
  have hmul : cut * (16 * (listToVal vs).size + 34) ≤
      sorted.length * (16 * (listToVal vs).size + 36) :=
    Nat.mul_le_mul hcutLe (by omega)
  have hdist : (sorted.length + 2) * (16 * (listToVal vs).size + 36) =
      sorted.length * (16 * (listToVal vs).size + 36) + 2 * (16 * (listToVal vs).size + 36) := by ring
  dsimp only [itemsToVal, vs] at hdist hmul hsl hlenSz ⊢
  simp only [Val.size]
  omega

/-- Pure left-fold mirror of `selInsert`. -/
private def insFold (selFn : Word → Word → Bool) (x : Nat × Word) :
    Bool → List (Nat × Word) → List (Nat × Word) → Bool × List (Nat × Word)
  | ins, revOut, [] => (ins, revOut)
  | true, revOut, y :: ys => insFold selFn x true (y :: revOut) ys
  | false, revOut, y :: ys =>
      if selFn x.2 y.2 then insFold selFn x true (y :: x :: revOut) ys
      else insFold selFn x false (y :: revOut) ys

private theorem insFold_true (selFn : Word → Word → Bool) (x : Nat × Word)
    (ys revOut : List (Nat × Word)) :
    insFold selFn x true revOut ys = (true, ys.reverse ++ revOut) := by
  induction ys generalizing revOut with
  | nil => simp [insFold]
  | cons y ys ih => simp [insFold, ih, List.reverse_cons, List.append_assoc]

private theorem insFold_eq_selInsert (selFn : Word → Word → Bool) (x : Nat × Word)
    (sorted revOut : List (Nat × Word)) :
    (let r := insFold selFn x false revOut sorted
     (if r.1 then r.2 else x :: r.2).reverse) = revOut.reverse ++ selInsert selFn x sorted := by
  induction sorted generalizing revOut with
  | nil => simp [insFold, selInsert]
  | cons y ys ih =>
    by_cases hs : selFn x.2 y.2 = true
    · simp only [insFold, selInsert, hs, ↓reduceIte, insFold_true, List.reverse_append,
        List.reverse_reverse, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    · have hs' : selFn x.2 y.2 = false := Bool.eq_false_iff.mpr hs
      simp only [insFold, selInsert, hs', Bool.false_eq_true, ↓reduceIte, ih (y :: revOut),
        List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem selInsert_nodup_fst (selFn : Word → Word → Bool) (x : Nat × Word)
    (xs : List (Nat × Word)) (hfresh : x.1 ∉ xs.map Prod.fst) (hnd : (xs.map Prod.fst).Nodup) :
    ((selInsert selFn x xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [selInsert]
  | cons y ys ih =>
    simp only [List.map_cons, List.mem_cons, not_or, List.nodup_cons] at hfresh hnd
    simp only [selInsert]
    split
    · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hfresh.1, hfresh.2⟩, hnd.1, hnd.2⟩
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih hfresh.2 hnd.2⟩
      obtain ⟨z, hz, hzeq⟩ := List.mem_map.mp hmem
      have hsub : ∀ l, z ∈ selInsert selFn x l → z = x ∨ z ∈ l := by
        intro l; induction l with
        | nil => simp [selInsert]
        | cons a as ihl =>
          simp only [selInsert]; split
          · simp
          · intro h; rcases List.mem_cons.mp h with rfl | htl
            · exact Or.inr List.mem_cons_self
            · rcases ihl htl with rfl | h2; exact Or.inl rfl; exact Or.inr (List.mem_cons_of_mem _ h2)
      rcases hsub ys hz with rfl | hzys
      · exact hfresh.1 hzeq
      · exact hnd.1 (List.mem_map.mpr ⟨z, hzys, hzeq⟩)

private theorem nodup_fst_uniq {xs : List (Nat × Word)} (hnd : (xs.map Prod.fst).Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (heq : xs[i].1 = xs[j].1) : i = j := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with | zero => rfl | succ j' =>
        exact absurd (List.mem_map.mpr ⟨as[j']'(by simp at hj; omega), List.getElem_mem _,
          by simpa using heq.symm⟩) hnd.1
    | succ i' =>
      cases j with
      | zero =>
        exact absurd (List.mem_map.mpr ⟨as[i']'(by simp at hi; omega), List.getElem_mem _,
          by simpa using heq⟩) hnd.1
      | succ j' =>
        exact congrArg Nat.succ (ih hnd.2 (by simp at hi; omega) (by simp at hj; omega)
          (by simpa using heq))

/-- **Key Lemma 2 (`p`-Selective Sets Are `p`-Verbose, BGGO 1993):**
Every `p`-selective language `A` is `p`-verbose: for every `n ≥ 1`, `pSelectiveVerboseProg`
computes `(A (xs 0), …, A (xs (n - 1)))` in polynomial time using at most `⌈log₂(n + 1)⌉`
adaptive queries to `A`. -/
theorem bggo93_pSelective_implies_pVerbose {A : Language} (hSel : InPSelective A) :
    IsPVerbose A := by
  intro n hn
  obtain ⟨sel, B, _hof_sel, hselRun⟩ := hSel
  let selFn : Word → Word → Bool := fun x y =>
    match evalCore none [] [Val.pair (wordToVal x) (wordToVal y)] sel
            (B.eval (x.length + y.length)) with
    | none => false
    | some r => r.val.isTrue
  have hselSound : SelectorSound A selFn := by
    intro x y hxy
    obtain ⟨r, hr, hsound⟩ := hselRun x y
    simpa [selFn, hr] using hsound hxy
  refine ⟨pSelectiveVerboseProg sel B n, ?_⟩
  let cCode := constValSteps (natToVal (encodeProg sel))
  let cN := constValSteps (natToVal n)
  let cN1 := constValSteps (natToVal (n - 1))
  let cK := constValSteps (natToVal (Nat.clog 2 (n + 1)))
  let Bsz : PolyBound := ⟨2, 1⟩
  let BszN : PolyBound := Bsz.add (PolyBound.const (2 * n + 2))
  let Bbud : PolyBound := B.comp BszN
  let Bpoly : PolyBound := polyEvalValSizeBound B
  let Bbase : PolyBound :=
    (Bbud.add BszN).add (PolyBound.const (cCode + cN + cN1 + cK + 40 * n + 120))
  let Btot : PolyBound :=
    (((Bpoly.comp BszN).add (Bbase.scale (200 * (n + 2) ^ 4 + 200))).add
      (PolyBound.const 400)).scale 4
  refine ⟨Btot, fun xs => ?_⟩
  let v := tupleToVal n xs
  let bud := B.eval v.size
  have hvSz : v.size = 2 * tupleLen n xs + 2 * n + 1 := size_tupleToVal n xs
  have hvBszN : v.size ≤ BszN.eval (tupleLen n xs) := by
    have h1 := PolyBound.add_le Bsz (PolyBound.const (2 * n + 2)) (tupleLen n xs)
    have h2 : 2 * tupleLen n xs ≤ Bsz.eval (tupleLen n xs) := by simp [Bsz, PolyBound.eval]; omega
    have h3 := PolyBound.le_const (2 * n + 2) (tupleLen n xs)
    dsimp only [BszN] at h1 ⊢; omega
  have hbud_le : bud ≤ Bbud.eval (tupleLen n xs) :=
    le_trans (B.mono hvBszN) (PolyBound.comp_le B BszN (tupleLen n xs))
  let U := bud + v.size + cCode + cN + cN1 + cK + 40 * n + 120
  have hU_le : U ≤ Bbase.eval (tupleLen n xs) := by
    have h1 := PolyBound.add_le Bbud BszN (tupleLen n xs)
    have h2 := PolyBound.add_le (Bbud.add BszN)
      (PolyBound.const (cCode + cN + cN1 + cK + 40 * n + 120)) (tupleLen n xs)
    have h3 := PolyBound.le_const (cCode + cN + cN1 + cK + 40 * n + 120) (tupleLen n xs)
    dsimp only [Bbase, U] at h2 ⊢; omega
  have hc1Cs : constValSteps (natToVal 1) ≤ 9 := by
    have := constValSteps_le (natToVal 1)
    have := size_natToVal_le_of_lt_pow 1 1 (by omega); nlinarith
  have hSmax : ∀ l : List (Nat × Word),
      l.length ≤ n + 1 → (∀ it ∈ l, it.1 < n ∧ it.2.length ≤ tupleLen n xs) →
      (itemsToVal l).size ≤ (n + 2) * U := by
    intro l hlen hmem
    have haux : ∀ m : List (Nat × Word),
        (∀ it ∈ m, it.1 < n ∧ it.2.length ≤ tupleLen n xs) →
        (itemsToVal m).size ≤ 1 + m.length * (v.size + 2 * n + 3) := by
      intro m hm
      induction m with
      | nil => simp [itemsToVal, listToVal, Val.size]
      | cons a as ih =>
        have ha := hm a List.mem_cons_self
        have has := ih (fun it hit => hm it (List.mem_cons_of_mem _ hit))
        have hn1 : (natToVal a.1).size ≤ 2 * n + 1 :=
          le_trans (size_natToVal_le_linear a.1) (by omega)
        simp only [itemsToVal, List.map_cons, listToVal, Val.size, itemToVal, size_wordToVal,
          List.length_cons] at has ⊢
        have : (as.length + 1) * (v.size + 2 * n + 3) =
            as.length * (v.size + 2 * n + 3) + (v.size + 2 * n + 3) := by ring
        omega
    have h1 := haux l hmem
    have h2 : l.length * (v.size + 2 * n + 3) ≤ (n + 1) * U :=
      Nat.mul_le_mul hlen (by dsimp only [U]; omega)
    have h3 : (n + 2) * U = (n + 1) * U + U := by ring
    have hUpos : 1 ≤ U := by dsimp only [U]; omega
    omega
  -- Stage 1: evaluate `bud`
  obtain ⟨sBud, hsBud_le, hsBud_ev⟩ := evalTo_polyEval_valSize (X := some A) (ans := []) B v []
  have hsBud_poly : sBud ≤ (Bpoly.comp BszN).eval (tupleLen n xs) :=
    le_trans hsBud_le (le_trans (Bpoly.mono hvBszN) (PolyBound.comp_le Bpoly BszN (tupleLen n xs)))
  -- Stage 2: inner `insFold` loop + outer tournament insertion sort over `v`
  let insTrue : OracleProg := .pair (.bit true) (.pair (.var 0) (.snd (.var 1)))
  let insHit : OracleProg := .pair (.bit true) (.pair (.var 0) (.pair (.var 2) (.snd (.var 1))))
  let insMiss : OracleProg := .pair (.bit false) (.pair (.var 0) (.snd (.var 1)))
  let insFalse : OracleProg :=
    .cond (.snd (.sim (OracleProg.constNat (encodeProg sel))
      (.pair (.snd (.var 2)) (.snd (.var 0))) .nil (.var 5))) insHit insMiss
  let insStep : OracleProg := .cond (.fst (.var 1)) insTrue insFalse
  obtain ⟨M, hMeq⟩ : ∃ M, M = (n + 2) * U := ⟨_, rfl⟩
  obtain ⟨M2, hM2eq⟩ : ∃ M2, M2 = (n + 2) * M := ⟨_, rfl⟩
  have h120 : 120 ≤ U := by dsimp only [U]; omega
  have hUleM : U ≤ M := by rw [hMeq]; exact Nat.le_mul_of_pos_left U (by omega)
  have hMleM2 : M ≤ M2 := by rw [hM2eq]; exact Nat.le_mul_of_pos_left M (by omega)
  have hUleM2 : U ≤ M2 := le_trans hUleM hMleM2
  have hInsLoop : ∀ (newItem : Nat × Word) (accVal : Val)
      (rem revOut : List (Nat × Word)) (ins : Bool),
      newItem.1 < n → newItem.2.length ≤ tupleLen n xs →
      rem.length + revOut.length + (if ins then 0 else 1) ≤ n + 1 →
      (∀ it ∈ rem, it.1 < n ∧ it.2.length ≤ tupleLen n xs) →
      (∀ it ∈ revOut, it.1 < n ∧ it.2.length ≤ tupleLen n xs) →
      ∃ s : Nat, s ≤ rem.length * (24 * M) ∧
        FoldListTo (some A) []
          [itemToVal newItem, wordToVal newItem.2, accVal, natToVal bud, v]
          insStep (rem.map itemToVal) (Val.pair (.bit ins) (itemsToVal revOut))
          (Val.pair (.bit (insFold selFn newItem ins revOut rem).1)
            (itemsToVal (insFold selFn newItem ins revOut rem).2)) s 0 [] := by
    intro newItem accVal rem
    induction rem with
    | nil => intro revOut ins _ _ _ _ _; exact ⟨0, by simp, by simpa [insFold] using FoldListTo.nil⟩
    | cons y ys ih =>
      intro revOut ins hni1 hni2 hlen hrem hrev
      have hy := hrem y List.mem_cons_self
      have hys : ∀ it ∈ ys, it.1 < n ∧ it.2.length ≤ tupleLen n xs :=
        fun it hit => hrem it (List.mem_cons_of_mem _ hit)
      let envI := itemToVal y :: Val.pair (.bit ins) (itemsToVal revOut) ::
        [itemToVal newItem, wordToVal newItem.2, accVal, natToVal bud, v]
      have hfst1 := EvalTo.unOp (op := .fst) (EvalTo.var (X := some A) (ans := []) (env := envI) (idx := 1))
      simp only [envI, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hfst1
      have hsnd1 := EvalTo.unOp (op := .snd) (EvalTo.var (X := some A) (ans := []) (env := envI) (idx := 1))
      simp only [envI, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hsnd1
      have hrevSz : (itemsToVal revOut).size ≤ M := by
        rw [hMeq]; exact hSmax revOut (by simp at hlen; omega) hrev
      have hySz : (itemToVal y).size ≤ U := by
        have := size_natToVal_le_linear y.1
        simp only [itemToVal, Val.size, size_wordToVal]; dsimp only [U]; omega
      have hniSz : (itemToVal newItem).size ≤ U := by
        have := size_natToVal_le_linear newItem.1
        simp only [itemToVal, Val.size, size_wordToVal]; dsimp only [U]; omega
      have hdist : (ys.length + 1) * (24 * M) = ys.length * (24 * M) + 24 * M := by ring
      cases ins with
      | true =>
        have hrev' : ∀ it ∈ y :: revOut, it.1 < n ∧ it.2.length ≤ tupleLen n xs := by
          intro it hit; rcases List.mem_cons.mp hit with rfl | h; exact hy; exact hrev it h
        obtain ⟨st, hst, htev⟩ := ih (y :: revOut) true hni1 hni2 (by simp at hlen ⊢; omega) hys hrev'
        have hpush := EvalTo.binOp (op := .pair) (EvalTo.bit (b := true))
          (EvalTo.binOp (op := .pair) (EvalTo.var (X := some A) (ans := []) (env := envI) (idx := 0)) hsnd1)
        simp only [envI, BinOp.apply, List.getD_cons_zero, Nat.add_zero] at hpush
        have hstep := EvalTo.cond (fBr := insFalse) hfst1 (by simpa [Val.isTrue] using hpush)
        simp only [Nat.add_zero] at hstep
        refine ⟨_, ?_, by simpa [insFold, itemsToVal, listToVal] using FoldListTo.cons hstep htev⟩
        dsimp only [itemsToVal] at hrevSz; simp only [List.length_cons, Val.size]; omega
      | false =>
        have hsnd2 := EvalTo.unOp (op := .snd) (EvalTo.var (X := some A) (ans := []) (env := envI) (idx := 2))
        simp only [envI, List.getD_cons_succ, List.getD_cons_zero] at hsnd2
        have h2eq : UnOp.apply .snd (itemToVal newItem) = wordToVal newItem.2 := rfl
        rw [h2eq] at hsnd2
        have hsnd0 := EvalTo.unOp (op := .snd) (EvalTo.var (X := some A) (ans := []) (env := envI) (idx := 0))
        simp only [envI, List.getD_cons_zero] at hsnd0
        have h0eq : UnOp.apply .snd (itemToVal y) = wordToVal y.2 := rfl
        rw [h0eq] at hsnd0
        have harg := EvalTo.binOp (op := .pair) hsnd2 hsnd0
        simp only [BinOp.apply, Nat.add_zero] at harg
        have hbudVar := EvalTo.var (X := some A) (ans := []) (env := envI) (idx := 5)
        simp only [envI, List.getD_cons_succ, List.getD_cons_zero] at hbudVar
        obtain ⟨rs, hrs, _⟩ := hselRun newItem.2 y.2
        have hrs_bud : evalCore none [] [Val.pair (wordToVal newItem.2) (wordToVal y.2)] sel bud = some rs :=
          evalCore_mono_le hrs (B.mono (by omega))
        have hselEq : selFn newItem.2 y.2 = rs.val.isTrue := by simp [selFn, hrs]
        have hsim := EvalTo.sim (EvalTo.constNat (encodeProg sel)) harg EvalTo.nil hbudVar
        simp only [valToNat_natToVal, decodeProg_encodeProg, valToWord, hrs_bud, Nat.add_zero] at hsim
        have hsndSim := EvalTo.unOp (op := .snd) hsim
        simp only [UnOp.apply] at hsndSim
        have hrsSz : rs.val.size ≤ bud := le_trans (evalCore_size_le_steps hrs_bud) (evalCore_steps_bounds hrs_bud).2
        have hbudSz : (natToVal bud).size ≤ 2 * bud + 1 := size_natToVal_le_linear bud
        have hw1Sz : (wordToVal newItem.2).size ≤ v.size := by simp [hvSz]; omega
        have hw2Sz : (wordToVal y.2).size ≤ v.size := by simp [hvSz]; omega
        have hUparts : bud + v.size + cCode + 120 ≤ U := by dsimp only [U]; omega
        cases hbs : rs.val.isTrue with
        | true =>
          have hrev' : ∀ it ∈ y :: newItem :: revOut, it.1 < n ∧ it.2.length ≤ tupleLen n xs := by
            intro it hit; rcases List.mem_cons.mp hit with rfl | h
            · exact hy
            · rcases List.mem_cons.mp h with rfl | h2; exact ⟨hni1, hni2⟩; exact hrev it h2
          obtain ⟨st, hst, htev⟩ := ih (y :: newItem :: revOut) true hni1 hni2 (by simp at hlen ⊢; omega) hys hrev'
          have hpush := EvalTo.binOp (op := .pair) (EvalTo.bit (b := true))
            (EvalTo.binOp (op := .pair) (EvalTo.var (X := some A) (ans := []) (env := envI) (idx := 0))
              (EvalTo.binOp (op := .pair) (EvalTo.var (X := some A) (ans := []) (env := envI) (idx := 2)) hsnd1))
          simp only [envI, BinOp.apply, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero] at hpush
          have hinner := EvalTo.cond (fBr := insMiss) hsndSim (by simpa [hbs] using hpush)
          simp only [Nat.add_zero] at hinner
          have hstep := EvalTo.cond (t := insTrue) hfst1 (by simpa [Val.isTrue] using hinner)
          simp only [Nat.add_zero] at hstep
          refine ⟨_, ?_, by simpa [insFold, hselEq, hbs, itemsToVal, listToVal] using FoldListTo.cons hstep htev⟩
          dsimp only [itemsToVal] at hrevSz; simp only [List.length_cons, Val.size]; omega
        | false =>
          have hrev' : ∀ it ∈ y :: revOut, it.1 < n ∧ it.2.length ≤ tupleLen n xs := by
            intro it hit; rcases List.mem_cons.mp hit with rfl | h; exact hy; exact hrev it h
          obtain ⟨st, hst, htev⟩ := ih (y :: revOut) false hni1 hni2 (by simp at hlen ⊢; omega) hys hrev'
          have hpush := EvalTo.binOp (op := .pair) (EvalTo.bit (b := false))
            (EvalTo.binOp (op := .pair) (EvalTo.var (X := some A) (ans := []) (env := envI) (idx := 0)) hsnd1)
          simp only [envI, BinOp.apply, List.getD_cons_zero, Nat.add_zero] at hpush
          have hinner := EvalTo.cond (t := insHit) hsndSim (by simpa [hbs] using hpush)
          simp only [Nat.add_zero] at hinner
          have hstep := EvalTo.cond (t := insTrue) hfst1 (by simpa [Val.isTrue] using hinner)
          simp only [Nat.add_zero] at hstep
          refine ⟨_, ?_, by simpa [insFold, hselEq, hbs, itemsToVal, listToVal] using FoldListTo.cons hstep htev⟩
          dsimp only [itemsToVal] at hrevSz; simp only [List.length_cons, Val.size]; omega
  let sortStep : OracleProg :=
    .letIn (.pair (.fst (.var 1)) (.var 0))
      (.letIn (.foldList (.snd (.var 2)) (.pair (.bit false) .nil) insStep)
        (.pair (.natAdd (.fst (.var 3)) (OracleProg.constNat 1))
          (revProg (.cond (.fst (.var 0)) (.snd (.var 0)) (.pair (.var 1) (.snd (.var 0)))))))
  have hSortLoop : ∀ (remIdx : List (Fin n)) (k : Nat) (cur : List (Nat × Word))
      (hk : k + remIdx.length = n),
      (∀ t (ht : t < remIdx.length), remIdx[t].val = k + t) →
      cur.length = k → HasLinearCut A cur →
      (∀ z, z ∈ cur ↔ ∃ (j : Nat) (hj : j < k), z = (j, xs ⟨j, by omega⟩)) →
      (cur.map Prod.fst).Nodup →
      ∃ (out : List (Nat × Word)) (s : Nat),
        s ≤ remIdx.length * (50 * M2) ∧
        out.length = n ∧ HasLinearCut A out ∧
        (∀ z, z ∈ out ↔ ∃ (j : Nat) (hj : j < n), z = (j, xs ⟨j, hj⟩)) ∧
        (out.map Prod.fst).Nodup ∧
        FoldListTo (some A) [] [natToVal bud, v] sortStep
          (remIdx.map (fun i => wordToVal (xs i)))
          (Val.pair (natToVal k) (itemsToVal cur))
          (Val.pair (natToVal n) (itemsToVal out)) s 0 [] := by
    intro remIdx
    induction remIdx with
    | nil =>
      intro k cur hk _ hcl hcut hmem hnd
      have hkn : k = n := by simp at hk; omega
      subst hkn
      exact ⟨cur, 0, by simp, hcl, hcut, hmem, hnd, FoldListTo.nil⟩
    | cons idx rest ih =>
      intro k cur hk hidx hcl hcut hmem hnd
      have hkLt : k < n := by simp at hk; omega
      have hidxEq : idx = ⟨k, hkLt⟩ := Fin.ext (by have := hidx 0 (by simp); simpa using this)
      let newItem : Nat × Word := (k, xs idx)
      let next := selInsert selFn newItem cur
      have hspec := selInsert_spec hselSound newItem cur hcut
      have hfresh : newItem.1 ∉ cur.map Prod.fst := fun h => by
        obtain ⟨z, hz, hzeq⟩ := List.mem_map.mp h
        obtain ⟨j, hj, rfl⟩ := (hmem z).mp hz; dsimp only [newItem] at hzeq; omega
      have hnextMem : ∀ z, z ∈ next ↔ ∃ (j : Nat) (hj : j < k + 1), z = (j, xs ⟨j, by omega⟩) := by
        intro z; rw [hspec.1, hmem]; constructor
        · rintro (rfl | ⟨j, hj, rfl⟩)
          · exact ⟨k, by omega, by simp [newItem, hidxEq]⟩
          · exact ⟨j, by omega, rfl⟩
        · rintro ⟨j, hj, rfl⟩; by_cases hjk : j = k
          · subst hjk; exact Or.inl (by simp [newItem, hidxEq])
          · exact Or.inr ⟨j, by omega, rfl⟩
      obtain ⟨out, st, hst, houtLen, houtCut, houtMem, houtNd, htev⟩ :=
        ih (k + 1) next (by simp at hk; omega)
          (fun t ht => by have := hidx (t + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this; omega)
          (by rw [hspec.2.1, hcl]) hspec.2.2 hnextMem (selInsert_nodup_fst selFn newItem cur hfresh hnd)
      let accVal := Val.pair (natToVal k) (itemsToVal cur)
      let env0 := [wordToVal (xs idx), accVal, natToVal bud, v]
      have hmkItem := EvalTo.binOp (op := .pair)
        (EvalTo.unOp (op := .fst) (EvalTo.var (X := some A) (ans := []) (env := env0) (idx := 1)))
        (EvalTo.var (idx := 0))
      simp only [env0, accVal, List.getD_cons_zero, List.getD_cons_succ, UnOp.apply, BinOp.apply,
        Nat.add_zero] at hmkItem
      let env1 := itemToVal newItem :: env0
      have hcurBound : ∀ it ∈ cur, it.1 < n ∧ it.2.length ≤ tupleLen n xs := fun it hit => by
        obtain ⟨j, hj, rfl⟩ := (hmem it).mp hit; exact ⟨by omega, length_le_tupleLen xs _⟩
      obtain ⟨sIns, hsIns_le, hsIns_ev⟩ := hInsLoop newItem accVal cur [] false hkLt
        (length_le_tupleLen xs idx) (by simp [hcl]; omega) hcurBound (by simp)
      have hsnd2 := EvalTo.unOp (op := .snd) (EvalTo.var (X := some A) (ans := []) (env := env1) (idx := 2))
      simp only [env1, env0, accVal, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hsnd2
      have hinitI := EvalTo.binOp (op := .pair)
        (EvalTo.bit (X := some A) (ans := []) (env := env1) (b := false)) EvalTo.nil
      simp only [BinOp.apply, Nat.add_zero] at hinitI
      have hfoldI := EvalTo.foldList hsnd2 hinitI
        (by simpa [itemsToVal, valToList_listToVal, listToVal, accVal, newItem] using hsIns_ev)
      simp only [Nat.add_zero] at hfoldI
      set rIns := insFold selFn newItem false [] cur
      let env2 := Val.pair (.bit rIns.1) (itemsToVal rIns.2) :: env1
      have hfst0 := EvalTo.unOp (op := .fst) (EvalTo.var (X := some A) (ans := []) (env := env2) (idx := 0))
      simp only [env2, List.getD_cons_zero, UnOp.apply] at hfst0
      have hsnd0 := EvalTo.unOp (op := .snd) (EvalTo.var (X := some A) (ans := []) (env := env2) (idx := 0))
      simp only [env2, List.getD_cons_zero, UnOp.apply] at hsnd0
      let revList := if rIns.1 then rIns.2 else newItem :: rIns.2
      have hrevEq : revList.reverse = next := by
        simpa [revList, rIns, next] using insFold_eq_selInsert selFn newItem cur []
      have hr2Bound : rIns.2.length ≤ n + 1 ∧ (∀ it ∈ rIns.2, it.1 < n ∧ it.2.length ≤ tupleLen n xs) := by
        have hsub : ∀ it ∈ rIns.2, it ∈ next := fun it hit => by
          rw [← hrevEq]; cases h1 : rIns.1 <;> simp [revList, h1, hit]
        have hle : rIns.2.length ≤ next.length := by
          have := congrArg List.length hrevEq
          cases h1 : rIns.1 <;> simp [revList, h1] at this <;> omega
        exact ⟨by rw [hspec.2.1, hcl] at hle; omega, fun it hit => by
          obtain ⟨j, hj, rfl⟩ := (hnextMem it).mp (hsub it hit); exact ⟨by omega, length_le_tupleLen xs _⟩⟩
      have hrevSz : (itemsToVal revList).size ≤ M := by
        rw [hMeq]
        exact hSmax revList (by rw [← List.length_reverse, hrevEq, hspec.2.1, hcl]; omega) (fun it hit => by
          have : it ∈ next := by rw [← hrevEq]; exact List.mem_reverse.mpr hit
          obtain ⟨j, hj, rfl⟩ := (hnextMem it).mp this; exact ⟨by omega, length_le_tupleLen xs _⟩)
      have hr2Sz : (itemsToVal rIns.2).size ≤ M := by rw [hMeq]; exact hSmax rIns.2 hr2Bound.1 hr2Bound.2
      have hniSz : (itemToVal newItem).size ≤ U := by
        have := size_natToVal_le_linear k; have := length_le_tupleLen xs idx
        simp only [itemToVal, newItem, Val.size, size_wordToVal]; dsimp only [U]; omega
      have hbrRev : ∃ sBr, sBr ≤ 6 * M ∧
          EvalTo (some A) [] env2
            (if (Val.bit rIns.1).isTrue then .snd (.var 0) else .pair (.var 1) (.snd (.var 0)))
            (itemsToVal revList) sBr 0 [] := by
        cases h1 : rIns.1 with
        | true =>
          simp only [Val.isTrue, ↓reduceIte, revList, h1]
          refine ⟨_, ?_, by simpa [env2, h1] using hsnd0⟩
          rw [h1] at hsnd0; simp only [Val.size]; omega
        | false =>
          simp only [Val.isTrue, Bool.false_eq_true, ↓reduceIte, revList, h1]
          have hp := EvalTo.binOp (op := .pair) (EvalTo.var (X := some A) (ans := []) (env := env2) (idx := 1)) hsnd0
          simp only [env2, env1, List.getD_cons_succ, List.getD_cons_zero, BinOp.apply, Nat.add_zero] at hp
          refine ⟨_, ?_, by simpa [env2, itemsToVal, listToVal, h1] using hp⟩
          rw [h1] at hp; dsimp only [itemsToVal] at hr2Sz; simp only [Val.size]; omega
      obtain ⟨sBr, hsBr_le, hsBr_ev⟩ := hbrRev
      have hcondRev := EvalTo.cond hfst0 hsBr_ev; simp only [Nat.add_zero] at hcondRev
      obtain ⟨sRev, hsRev_le, hsRev_ev⟩ := evalTo_revProg hcondRev
      have hrevOut : listToVal (revList.map itemToVal).reverse = itemsToVal next := by
        rw [← List.map_reverse, hrevEq]; rfl
      rw [hrevOut] at hsRev_ev
      have hfst3 := EvalTo.unOp (op := .fst) (EvalTo.var (X := some A) (ans := []) (env := env2) (idx := 3))
      simp only [env2, env1, env0, accVal, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hfst3
      have haddK := EvalTo.binOp (op := .natAdd) hfst3 (EvalTo.constNat 1)
      simp only [BinOp.apply, valToNat_natToVal, Nat.add_zero] at haddK
      have hresPair := EvalTo.binOp (op := .pair) haddK hsRev_ev; simp only [BinOp.apply, Nat.add_zero] at hresPair
      have hlet1 := EvalTo.letIn hmkItem (EvalTo.letIn hfoldI hresPair); simp only [Nat.add_zero] at hlet1
      refine ⟨out, _, ?_, houtLen, houtCut, houtMem, houtNd, FoldListTo.cons hlet1 htev⟩
      have hcurSz : (itemsToVal cur).size ≤ M := by rw [hMeq]; exact hSmax cur (by omega) hcurBound
      have hnextSz : (itemsToVal next).size ≤ M := by
        rw [hMeq]
        exact hSmax next (by rw [hspec.2.1, hcl]; omega) (fun it hit => by
          obtain ⟨j, hj, rfl⟩ := (hnextMem it).mp hit; exact ⟨by omega, length_le_tupleLen xs _⟩)
      have hkSz : (natToVal k).size ≤ 2 * n + 1 := le_trans (size_natToVal_le_linear k) (by omega)
      have hk1Sz : (natToVal (k + 1)).size ≤ 2 * n + 1 := le_trans (size_natToVal_le_linear (k + 1)) (by omega)
      have hwSz : (wordToVal (xs idx)).size ≤ v.size := by simp [hvSz]; have := length_le_tupleLen xs idx; omega
      have hrevLen : revList.length ≤ n + 1 := by rw [← List.length_reverse, hrevEq, hspec.2.1, hcl]; omega
      have hUparts : v.size + 40 * n + 120 ≤ U := by dsimp only [U]; omega
      have hsRev_b : sRev ≤ 14 * M2 := by
        have h1 : (revList.map itemToVal).length + 1 ≤ n + 2 := by simp; omega
        have h2 : 4 * (itemsToVal revList).size + 10 ≤ 5 * M := by omega
        have h3 := Nat.mul_le_mul h1 h2
        have : (n + 2) * (5 * M) = 5 * M2 := by rw [hM2eq]; ring
        dsimp only [itemsToVal] at hrevSz hr2Sz h2 h3 hsRev_le; simp only [Val.size] at hsRev_le; omega
      have hsIns_b : sIns ≤ 24 * M2 := by
        have := Nat.mul_le_mul_right (24 * M) (by omega : cur.length ≤ n + 2)
        have : (n + 2) * (24 * M) = 24 * M2 := by rw [hM2eq]; ring
        omega
      have hdist : (rest.length + 1) * (50 * M2) = rest.length * (50 * M2) + 50 * M2 := by ring
      simp only [List.length_cons, Val.size]; omega
  obtain ⟨sorted, sSort, hsSort_le, hsortedLen, hsortedCut, hsortedMem, hsortedNd, hSortEv⟩ :=
    hSortLoop (List.finRange n) 0 [] (by simp) (fun t ht => by simp) rfl
      (fun i j _ hi => by simp at hi) (fun z => by simp) (by simp)
  have hStage2 := EvalTo.unOp (op := .snd) (EvalTo.foldList
    (EvalTo.var (X := some A) (ans := []) (env := [natToVal bud, v]) (idx := 1))
    (EvalTo.binOp (op := .pair) EvalTo.nil EvalTo.nil)
    (by simpa [List.getD_cons_succ, List.getD_cons_zero, BinOp.apply, v, tupleToVal,
          valToList_listToVal, itemsToVal, listToVal, natToVal_zero] using hSortEv))
  simp only [Nat.add_zero, UnOp.apply] at hStage2
  have hsortedBound : ∀ it ∈ sorted, it.1 < n ∧ it.2.length ≤ tupleLen n xs := fun it hit => by
    obtain ⟨j, hj, rfl⟩ := (hsortedMem it).mp hit; exact ⟨hj, length_le_tupleLen xs _⟩
  have hsortedSz : (itemsToVal sorted).size ≤ M := by rw [hMeq]; exact hSmax sorted (by omega) hsortedBound
  -- Stage 3: binary search in `K := Nat.clog 2 (n + 1)` queries
  let K := Nat.clog 2 (n + 1)
  let bsHi : OracleProg := .pair (.natAdd (.var 0) (OracleProg.constNat 1)) (.snd (.var 2))
  let bsLo : OracleProg := .pair (.fst (.var 2)) (.var 0)
  let bsBody : OracleProg :=
    .letIn (.natDiv2 (.natAdd (.fst (.var 1)) (.snd (.var 1))))
      (.cond (.query (.snd (nthAtProg 3 0))) bsHi bsLo)
  let bsStep : OracleProg := .cond (.natLt (.fst (.var 1)) (.snd (.var 1))) bsBody (.var 1)
  have hBsLoop : ∀ c k (lo hi : Nat), lo ≤ hi → hi ≤ n →
      ∃ s q : Nat, s ≤ c * (20 * M2) ∧ q ≤ c ∧
        FoldNatTo (some A) [] [itemsToVal sorted, natToVal bud, v] bsStep k c
          (Val.pair (natToVal lo) (natToVal hi))
          (Val.pair (natToVal (cutSearchIter A sorted c (lo, hi)).1)
            (natToVal (cutSearchIter A sorted c (lo, hi)).2)) s q [] := by
    intro c; induction c with
    | zero => intro k lo hi _ _; exact ⟨0, 0, by simp, Nat.zero_le _, FoldNatTo.zero⟩
    | succ c ih =>
      intro k lo hi hle hhi
      let st' := cutSearchStep A sorted (lo, hi)
      have hst'B : st'.1 ≤ st'.2 ∧ st'.2 ≤ n := by
        dsimp only [st', cutSearchStep]; split; · split <;> omega
        · exact ⟨hle, hhi⟩
      obtain ⟨sc, qc, hsc_le, hqc_le, hsc_ev⟩ := ih (k + 1) st'.1 st'.2 hst'B.1 hst'B.2
      let envB := [natToVal k, Val.pair (natToVal lo) (natToVal hi), itemsToVal sorted, natToVal bud, v]
      have hfst1 := EvalTo.unOp (op := .fst) (EvalTo.var (X := some A) (ans := []) (env := envB) (idx := 1))
      simp only [envB, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hfst1
      have hsnd1 := EvalTo.unOp (op := .snd) (EvalTo.var (X := some A) (ans := []) (env := envB) (idx := 1))
      simp only [envB, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hsnd1
      have hlt := EvalTo.binOp (op := .natLt) hfst1 hsnd1
      simp only [BinOp.apply, valToNat_natToVal, Nat.add_zero] at hlt
      have hloSz : (natToVal lo).size ≤ 2 * n + 1 := le_trans (size_natToVal_le_linear lo) (by omega)
      have hhiSz : (natToVal hi).size ≤ 2 * n + 1 := le_trans (size_natToVal_le_linear hi) (by omega)
      have hUparts : v.size + 40 * n + 120 ≤ U := by dsimp only [U]; omega
      have hdist : (c + 1) * (20 * M2) = c * (20 * M2) + 20 * M2 := by ring
      by_cases hltC : lo < hi
      · have hmidLt : (lo + hi) / 2 < sorted.length := by rw [hsortedLen]; omega
        have hdiv := EvalTo.unOp (op := .natDiv2) (EvalTo.binOp (op := .natAdd) hfst1 hsnd1)
        simp only [BinOp.apply, UnOp.apply, valToNat_natToVal, Nat.add_zero] at hdiv
        let mid := (lo + hi) / 2
        let envM := natToVal mid :: envB
        obtain ⟨snth, hsnth_le, hsnth_ev⟩ := evalTo_nthAtProg (X := some A) (ans := []) (env := envM)
          (xsIdx := 3) (idxIdx := 0) sorted mid (by simp [envM, envB]) (by simp [envM]) hmidLt
        have hsndN := EvalTo.unOp (op := .snd) hsnth_ev
        have hsndEq : UnOp.apply .snd (itemToVal sorted[mid]) = wordToVal sorted[mid].2 := rfl
        rw [hsndEq] at hsndN
        have hq := EvalTo.query_oracle hsndN; simp only [valToWord_wordToVal] at hq
        have hget : (sorted.getD mid (0, [])).2 = sorted[mid].2 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmidLt]; rfl
        have hmidSz : (natToVal mid).size ≤ 2 * n + 1 := le_trans (size_natToVal_le_linear mid) (by omega)
        have hmid1Sz : (natToVal (mid + 1)).size ≤ 2 * n + 1 := le_trans (size_natToVal_le_linear (mid + 1)) (by omega)
        have hsumSz : (natToVal (lo + hi)).size ≤ 4 * n + 1 := le_trans (size_natToVal_le_linear (lo + hi)) (by omega)
        have hwordMLen : sorted[mid].2.length ≤ v.size := by
          have := (hsortedBound _ (List.getElem_mem hmidLt)).2; dsimp only [mid]; simp [hvSz]; omega
        have hwordMSz : (wordToVal sorted[mid].2).size ≤ v.size := by
          have := (hsortedBound _ (List.getElem_mem hmidLt)).2; dsimp only [mid]; simp [hvSz]; omega
        have hsnth_b : snth ≤ 10 * M2 := by
          rw [hsortedLen] at hsnth_le
          have h2 := Nat.mul_le_mul_left (n + 2) (by omega : 4 * (itemsToVal sorted).size + 10 ≤ 5 * M)
          have : (n + 2) * (5 * M) = 5 * M2 := by rw [hM2eq]; ring
          omega
        cases hAm : A sorted[mid].2 with
        | true =>
          have hstEq : st' = (mid + 1, hi) := by
            simp only [st', cutSearchStep, hltC, ↓reduceIte]
            rw [show (lo + hi) / 2 = mid from rfl, hget, hAm]; rfl
          have haddM := EvalTo.binOp (op := .natAdd) (EvalTo.var (X := some A) (ans := []) (env := envM) (idx := 0))
            (EvalTo.constNat 1)
          simp only [envM, BinOp.apply, List.getD_cons_zero, valToNat_natToVal, Nat.add_zero] at haddM
          have hsnd2 := EvalTo.unOp (op := .snd) (EvalTo.var (X := some A) (ans := []) (env := envM) (idx := 2))
          simp only [envM, envB, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hsnd2
          have hprM := EvalTo.binOp (op := .pair) haddM hsnd2; simp only [BinOp.apply, Nat.add_zero] at hprM
          have hcM := EvalTo.cond (fBr := bsLo) hq (by simpa [hAm, Val.isTrue] using hprM)
          have hstep := EvalTo.cond (fBr := .var 1) hlt
            (by simpa [hltC, Val.isTrue] using EvalTo.letIn hdiv hcM)
          simp only [Nat.zero_add] at hstep
          have hst1 : st'.1 = mid + 1 := congrArg Prod.fst hstEq
          have hst2 : st'.2 = hi := congrArg Prod.snd hstEq
          rw [hst1, hst2] at hsc_ev
          refine ⟨_, 1 + qc, ?_, by omega, by simpa [cutSearchIter, ← hstEq] using FoldNatTo.succ hstep hsc_ev⟩
          dsimp only [mid] at hmidSz hmid1Sz hwordMLen hwordMSz ⊢
          simp only [Val.size]; omega
        | false =>
          have hstEq : st' = (lo, mid) := by
            simp only [st', cutSearchStep, hltC, ↓reduceIte]
            rw [show (lo + hi) / 2 = mid from rfl, hget, hAm]; rfl
          have hfst2 := EvalTo.unOp (op := .fst) (EvalTo.var (X := some A) (ans := []) (env := envM) (idx := 2))
          simp only [envM, envB, List.getD_cons_succ, List.getD_cons_zero, UnOp.apply] at hfst2
          have hprM := EvalTo.binOp (op := .pair) hfst2 (EvalTo.var (X := some A) (ans := []) (env := envM) (idx := 0))
          simp only [envM, BinOp.apply, List.getD_cons_zero, Nat.add_zero] at hprM
          have hcM := EvalTo.cond (t := bsHi) hq (by simpa [hAm, Val.isTrue] using hprM)
          have hstep := EvalTo.cond (fBr := .var 1) hlt
            (by simpa [hltC, Val.isTrue] using EvalTo.letIn hdiv hcM)
          simp only [Nat.zero_add] at hstep
          have hst1 : st'.1 = lo := congrArg Prod.fst hstEq
          have hst2 : st'.2 = mid := congrArg Prod.snd hstEq
          rw [hst1, hst2] at hsc_ev
          refine ⟨_, 1 + qc, ?_, by omega, by simpa [cutSearchIter, ← hstEq] using FoldNatTo.succ hstep hsc_ev⟩
          dsimp only [mid] at hmidSz hmid1Sz hwordMLen hwordMSz ⊢
          simp only [Val.size]; omega
      · have hstEq : st' = (lo, hi) := by simp only [st', cutSearchStep, hltC, ↓reduceIte]
        have hkeep := EvalTo.var (X := some A) (ans := []) (env := envB) (idx := 1)
        simp only [envB, List.getD_cons_succ, List.getD_cons_zero] at hkeep
        have hstep := EvalTo.cond (t := bsBody) hlt (by simpa [hltC, Val.isTrue] using hkeep)
        simp only [Nat.add_zero] at hstep
        have hst1 : st'.1 = lo := congrArg Prod.fst hstEq
        have hst2 : st'.2 = hi := congrArg Prod.snd hstEq
        rw [hst1, hst2] at hsc_ev
        have hsucc : FoldNatTo (some A) [] [itemsToVal sorted, natToVal bud, v] bsStep k (c + 1)
            (Val.pair (natToVal lo) (natToVal hi))
            (Val.pair (natToVal (cutSearchIter A sorted c (lo, hi)).1)
              (natToVal (cutSearchIter A sorted c (lo, hi)).2)) _ (0 + qc) [] :=
          FoldNatTo.succ hstep hsc_ev
        refine ⟨_, qc, ?_, by omega, by
          simpa [cutSearchIter, show cutSearchStep A sorted (lo, hi) = (lo, hi) from hstEq, Nat.zero_add] using hsucc⟩
        simp only [Val.size]; omega
  obtain ⟨sBs, qBs, hsBs_le, hqBs_le, hBsEv⟩ := hBsLoop K 0 0 n (Nat.zero_le _) (le_refl _)
  have hCutSpec := cutSearchIter_spec hsortedCut K 0 n (Nat.zero_le _) (by omega)
    (by simpa [K] using Nat.le_pow_clog (by omega : 1 < 2) (n + 1))
    (fun i hi => by omega) (fun i hi hlt => by omega)
  let cut := (cutSearchIter A sorted K (0, n)).1
  have hcutLe : cut ≤ n := by rw [← hsortedLen]; exact hCutSpec.2.1
  have hStage3 := EvalTo.unOp (op := .fst) (EvalTo.foldNat (EvalTo.constNat K)
    (EvalTo.binOp (op := .pair) EvalTo.nil (EvalTo.constNat n))
    (by simpa [BinOp.apply, valToNat_natToVal, natToVal_zero] using hBsEv))
  simp only [Nat.zero_add, UnOp.apply] at hStage3
  -- Stage 4: reconstruct `vecToVal n (fun i => A (xs i))` in `0` queries
  let vecStep : OracleProg :=
    .letIn (.natSub (OracleProg.constNat (n - 1)) (.var 0)) (.pair (lookupBitAtProg 4 3 0) (.var 2))
  let sufVec (t : Nat) : Word :=
    (List.range t).map (fun i => if h : n - t + i < n then A (xs ⟨n - t + i, h⟩) else false)
  have hsufSucc : ∀ t, t < n → A (xs ⟨n - 1 - t, by omega⟩) :: sufVec t = sufVec (t + 1) := by
    intro t ht; apply List.ext_getElem; · simp [sufVec]
    · intro i h1 h2; cases i with
      | zero =>
        simp only [List.getElem_cons_zero, sufVec, List.getElem_map, List.getElem_range]
        have hlt : n - (t + 1) + 0 < n := by omega
        simp only [hlt, ↓reduceDIte]; exact congrArg (fun a => A (xs a)) (Fin.ext (by dsimp only; omega))
      | succ j =>
        simp only [List.getElem_cons_succ, sufVec, List.getElem_map, List.getElem_range]
        have hlt1 : n - t + j < n := by simp [sufVec] at h1; omega
        have hlt2 : n - (t + 1) + (j + 1) < n := by omega
        simp only [hlt1, hlt2, ↓reduceDIte]; exact congrArg (fun a => A (xs a)) (Fin.ext (by dsimp only; omega))
  have hVecLoop : ∀ c k, k + c = n →
      ∃ s : Nat, s ≤ c * (24 * M2) ∧
        FoldNatTo (some A) [] [natToVal cut, itemsToVal sorted, natToVal bud, v] vecStep k c
          (wordToVal (sufVec k)) (wordToVal (sufVec n)) s 0 [] := by
    intro c; induction c with
    | zero =>
      intro k hk; have hkn : k = n := (by omega)
      rw [hkn]; exact ⟨0, by simp, FoldNatTo.zero⟩
    | succ c ih =>
      intro k hk; have hkLt : k < n := by omega
      obtain ⟨sc, hsc_le, hsc_ev⟩ := ih (k + 1) (by omega)
      let j := n - 1 - k; have hjLt : j < n := by omega
      obtain ⟨pIdx, hpLt, hpEq⟩ := List.mem_iff_getElem.mp ((hsortedMem _).mpr ⟨j, hjLt, rfl⟩)
      let envV := [natToVal k, wordToVal (sufVec k), natToVal cut, itemsToVal sorted, natToVal bud, v]
      have hsub := EvalTo.binOp (op := .natSub) (EvalTo.constNat (n - 1))
        (EvalTo.var (X := some A) (ans := []) (env := envV) (idx := 0))
      simp only [envV, BinOp.apply, List.getD_cons_zero, valToNat_natToVal, Nat.add_zero] at hsub
      let envV1 := natToVal j :: envV
      obtain ⟨slk, hslk_le, hslk_ev⟩ := evalTo_lookupBitAtProg (X := some A) (ans := []) (env := envV1)
        (sortedIdx := 4) (cutIdx := 3) (jIdx := 0) sorted cut j pIdx
        (by simp [envV1, envV]) (by simp [envV1, envV]) (by simp [envV1])
        (by omega) (by omega) hpLt (by rw [hpEq])
        (fun q hq hq1 => nodup_fst_uniq hsortedNd hq hpLt (by rw [hq1, hpEq]))
      have hbitEq : decide (pIdx < cut) = A (xs ⟨j, hjLt⟩) := by
        have h := hCutSpec.2.2 pIdx hpLt; rw [hpEq] at h; exact h.symm
      rw [hbitEq] at hslk_ev
      have hprV := EvalTo.binOp (op := .pair) hslk_ev
        (EvalTo.var (X := some A) (ans := []) (env := envV1) (idx := 2))
      simp only [envV1, envV, BinOp.apply, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero] at hprV
      have hwordEq : Val.pair (.bit (A (xs ⟨j, hjLt⟩))) (wordToVal (sufVec k)) = wordToVal (sufVec (k + 1)) := by
        rw [← hsufSucc k hkLt]; rfl
      rw [hwordEq] at hprV
      have hstep := EvalTo.letIn hsub hprV; simp only [Nat.add_zero] at hstep
      refine ⟨_, ?_, FoldNatTo.succ hstep hsc_ev⟩
      have hslk_b : slk ≤ 20 * M2 := by
        rw [hsortedLen] at hslk_le
        have h2 := Nat.mul_le_mul_left (n + 2) (by omega : 16 * (itemsToVal sorted).size + 36 ≤ 18 * M)
        have : (n + 2) * (18 * M) = 18 * M2 := by rw [hM2eq]; ring
        omega
      have hkSz : (natToVal k).size ≤ 2 * n + 1 := le_trans (size_natToVal_le_linear k) (by omega)
      have hjSz : (natToVal j).size ≤ 2 * n + 1 := le_trans (size_natToVal_le_linear j) (by omega)
      have hsufSz : (wordToVal (sufVec k)).size ≤ 2 * n + 1 := by simp [sufVec]; omega
      have hsuf1Sz : (wordToVal (sufVec (k + 1))).size ≤ 2 * n + 1 := by simp [sufVec]; omega
      have hUparts : cN1 + 40 * n + 120 ≤ U := by dsimp only [U]; omega
      have hdist : (c + 1) * (24 * M2) = c * (24 * M2) + 24 * M2 := by ring
      dsimp only [j] at hjSz; omega
  obtain ⟨sVec, hsVec_le, hsVec_ev⟩ := hVecLoop n 0 (by omega)
  have hStage4 := EvalTo.foldNat (EvalTo.constNat n) EvalTo.nil
    (by simpa [valToNat_natToVal, sufVec, wordToVal] using hsVec_ev)
  have hAll := EvalTo.letIn hsBud_ev (EvalTo.letIn hStage2 (EvalTo.letIn hStage3 hStage4))
  simp only [Nat.zero_add, Nat.add_zero] at hAll
  have hKle : K ≤ n + 1 := Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  refine ⟨_, hAll (Btot.eval (tupleLen n xs)) ?_, hqBs_le, ?_⟩
  · obtain ⟨M3, hM3eq⟩ : ∃ M3, M3 = (n + 2) * M2 := ⟨_, rfl⟩
    obtain ⟨M4, hM4eq⟩ : ∃ M4, M4 = (n + 2) * M3 := ⟨_, rfl⟩
    have hM2leM3 : M2 ≤ M3 := by rw [hM3eq]; exact Nat.le_mul_of_pos_left M2 (by omega)
    have hM3leM4 : M3 ≤ M4 := by rw [hM4eq]; exact Nat.le_mul_of_pos_left M3 (by omega)
    have hM4pow : M4 = (n + 2) ^ 4 * U := by rw [hM4eq, hM3eq, hM2eq, hMeq]; ring
    have hSortB : sSort ≤ 50 * M3 := by
      rw [List.length_finRange] at hsSort_le
      have := Nat.mul_le_mul_right (50 * M2) (by omega : n ≤ n + 2)
      have : (n + 2) * (50 * M2) = 50 * M3 := by rw [hM3eq]; ring
      omega
    have hBsB : sBs ≤ 20 * M3 := by
      have := Nat.mul_le_mul_right (20 * M2) (by omega : K ≤ n + 2)
      have : (n + 2) * (20 * M2) = 20 * M3 := by rw [hM3eq]; ring
      omega
    have hVecB : sVec ≤ 24 * M3 := by
      have := Nat.mul_le_mul_right (24 * M2) (by omega : n ≤ n + 2)
      have : (n + 2) * (24 * M2) = 24 * M3 := by rw [hM3eq]; ring
      omega
    have hcutSz : (natToVal cut).size ≤ 2 * n + 1 := le_trans (size_natToVal_le_linear cut) (by omega)
    have hnSz : (natToVal n).size ≤ 2 * n + 1 := size_natToVal_le_linear n
    have hUparts : v.size + cN + cK + 40 * n + 120 ≤ U := by dsimp only [U]; omega
    have hsc : (200 * (n + 2) ^ 4 + 200) * U ≤
        (Bbase.scale (200 * (n + 2) ^ 4 + 200)).eval (tupleLen n xs) := by
      rw [← PolyBound.scale_eval]; exact Nat.mul_le_mul_left _ hU_le
    have hs1 := PolyBound.add_le (Bpoly.comp BszN) (Bbase.scale (200 * (n + 2) ^ 4 + 200)) (tupleLen n xs)
    have hs2 := PolyBound.add_le ((Bpoly.comp BszN).add (Bbase.scale (200 * (n + 2) ^ 4 + 200)))
      (PolyBound.const 400) (tupleLen n xs)
    have hc400 := PolyBound.le_const 400 (tupleLen n xs)
    have hmulU : (200 * (n + 2) ^ 4 + 200) * U = 200 * M4 + 200 * U := by rw [hM4pow]; ring
    dsimp only [Btot, itemsToVal, K, cut] at hsortedSz hcutSz ⊢
    rw [← PolyBound.scale_eval]
    simp only [Val.size, BinOp.apply, List.getD_cons_succ, List.getD_cons_zero]; omega
  · funext i
    simp only [valToVec, valToWord_wordToVal, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range, i.isLt, ↓reduceDIte,
      Option.map_some, Option.getD_some]

/-- Every `p`-verbose language fails to be `p`-terse (witnessed at `n = 3`, where
`Nat.clog 2 (3 + 1) = 2 = 3 - 1`). -/
theorem bggo93_pVerbose_implies_not_pTerse {A : Language} (hV : IsPVerbose A) :
    ¬ IsPTerse A := by
  intro hT
  obtain ⟨M, hM⟩ := hV 3 (by omega)
  have hclog : Nat.clog 2 (3 + 1) = 3 - 1 := by decide
  rw [hclog] at hM
  exact hT 3 (by omega) ⟨M, hM⟩

/-- Immediate corollary: no `p`-selective language is `p`-terse (nor `p`-superterse). -/
theorem bggo93_pSelective_implies_not_pTerse {A : Language} (hS : InPSelective A) :
    ¬ IsPTerse A :=
  bggo93_pVerbose_implies_not_pTerse (bggo93_pSelective_implies_pVerbose hS)

end PNP.BGGO93TerseSuperterseEnumCore
