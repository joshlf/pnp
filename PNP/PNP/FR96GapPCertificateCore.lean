/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `GapP` Witness-Table Algebra and Newman's Rational Sign Approximant

This module develops the counting-function algebra and rational sign-approximation primitives
underlying the theorem of Fortnow and Reingold (*`PP` Is Closed under Truth-Table Reductions*,
*Information and Computation* 124(1):1–6, 1996, `doi:10.1006/inco.1996.0001`):

1. **Section 1 — Witness-Table `GapP` and `PP` Primitives (`WitnessSign`, `GapFunc`, `BinaryPP`):**
   - A `GapFunc α` models a `GapP` witness table of bit-length `b` via a ternary witness outcome
     `WitnessSign` (`pos ↦ +1`, `neg ↦ -1`, `zero ↦ 0`), evaluating to
     `g.eval x = #accept(x) - #reject(x)` with `|g.eval x| ≤ 2 ^ g.bits`.
   - Proves exact equivalence with difference-of-`#P` predicates (`GapFunc.ofCountPair`) and with
     strictly binary `PP` witness tables (`BinaryPP.toGapFunc`, `GapFunc.toBinaryPP`), where every
     path strictly accepts or rejects (`2 * #accept > 2 ^ b ↔ g.eval x > 0`) at a `+1` witness-bit
     overhead.
2. **Section 2 — Bit-Vector Equivalences (`splitEquiv`, `consEquiv`, `bitsToNatEquiv`):**
   - Establishes computable bijections for splitting, prepending, and binary-indexing fixed-length
     bit-vectors `Fin k → Bool`, giving exact sum-splitting and cardinality lemmas.
3. **Section 3 — Complete Closure Algebra of `GapFunc`:**
   - Constructs computable closure combinators for `0`, `1`, `2 ^ k`, arbitrary integer constants
     `const c`, `{0, 1}` and `{±1}` Boolean indicators, negation, bit-length padding (`pad`,
     `padTo`), addition (`bits = max b₁ b₂ + 1`), subtraction, doubling, odd padding
     (`padOdd g`, evaluating to `2 * g.eval x - 1 ≠ 0` with `|(padOdd g).eval x| < 2 ^ (b + 2)`),
     multiplication (`bits = b₁ + b₂`), constant scaling, finite sums (`finSum`, logarithmic
     overhead `Nat.log 2 k + 1`), exponential bit-vector sums (`boolVecSum`, linear overhead
     `m + B`), finite products (`finProd`), powers (`pow`), polynomial evaluation (`evalPoly`),
     and exact-zero testing (`exactZeroPred`, realizing `C_=P ⊆ PP`).
4. **Section 4 — Newman's Rational Sign Approximant and `{0, 1}` Rational Indicator:**
   - Defines `newmanBasePoly d = ∏_{j < d} (X + 2^j)` and its even power
     `newmanSqPoly d t = (newmanBasePoly d) ^ (2 * t)` of degree `2 * t * d`, together with the
     odd numerator `A(y) = Q(y) - Q(-y)` (`newmanNumPoly`) and even denominator
     `B(y) = Q(y) + Q(-y)` (`newmanDenPoly`).
   - Because `Q(y) ≥ 0` everywhere, `|A(y)| ≤ B(y)` holds unconditionally and `B(y) > 0` on all
     nonzero integers with `|y| < 2 ^ d`. The rational sign approximant `R(y) = A(y) / B(y)`
     satisfies `|R(y) - sign(y)| ≤ 2 / (9 ^ t + 1) ≤ 2 / (3 ^ t - 1)` (for `t ≥ 1`).
   - The characteristic `{0, 1}` rational indicators
     `I_1(y) = (B(y) + A(y)) / (2 B(y)) = Q(y) / B(y)` and
     `I_0(y) = (B(y) - A(y)) / (2 B(y)) = Q(-y) / B(y)` share the same positive denominator
     `B(y)`, satisfy `I_0(y) + I_1(y) = 1` and `0 ≤ I_b(y) ≤ 1`, and concentrate within
     `ε = 1 / (9 ^ t + 1)` of `[y > 0]`.
   - Compiles both single-query numerators (`GapFunc.newmanIndNum`) and `m`-query vector-indicator
     numerators (`GapFunc.newmanVecIndNum`) as explicit `GapFunc` objects whose witness bit-length
     is completely independent of the target bit-vector `v : Fin m → Bool`.

## References

- Lance Fortnow and Nick Reingold, *`PP` Is Closed under Truth-Table Reductions*,
  *Information and Computation* 124(1):1–6, 1996, `doi:10.1006/inco.1996.0001`.
- Richard Beigel, Nick Reingold, and Daniel Spielman, *`PP` Is Closed under Intersection*,
  *Journal of Computer and System Sciences* 50(2):191–202, 1995.
- Donald J. Newman, *Rational Approximation to `|x|`*, *Michigan Mathematical Journal*
  11(1):11–14, 1964.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FR96GapPCertificateCore

open scoped BigOperators

/-! ## Section 1: Witness-Table `GapP` and `PP` Primitives -/

/-- Outcome of a single nondeterministic computation path in a `GapP` witness table: accepting
(`+1`), rejecting (`-1`), or neutral (`0`). -/
inductive WitnessSign : Type
  | pos
  | neg
  | zero
  deriving DecidableEq, Repr

/-- Integer value (`+1`, `-1`, or `0`) of a `WitnessSign`. -/
def WitnessSign.toInt : WitnessSign → ℤ
  | .pos => 1
  | .neg => -1
  | .zero => 0

/-- Negate a `WitnessSign`, swapping accepting and rejecting paths while preserving neutral paths. -/
def WitnessSign.negate : WitnessSign → WitnessSign
  | .pos => .neg
  | .neg => .pos
  | .zero => .zero

/-- Multiply two `WitnessSign` values (the sign of a paired computation path). -/
def WitnessSign.mul : WitnessSign → WitnessSign → WitnessSign
  | .pos, s => s
  | .neg, s => s.negate
  | .zero, _ => .zero

/-- `WitnessSign.toInt` commutes with negation. -/
@[simp] theorem WitnessSign.toInt_negate (s : WitnessSign) :
    s.negate.toInt = -s.toInt := by
  cases s <;> rfl

/-- `WitnessSign.toInt` commutes with multiplication. -/
@[simp] theorem WitnessSign.toInt_mul (s₁ s₂ : WitnessSign) :
    (s₁.mul s₂).toInt = s₁.toInt * s₂.toInt := by
  cases s₁ <;> cases s₂ <;> rfl

/-- Every `WitnessSign` has integer absolute value at most `1`. -/
theorem WitnessSign.abs_toInt_le_one (s : WitnessSign) : |s.toInt| ≤ 1 := by
  cases s <;> decide

/-- A `GapP` witness-table function on input domain `α` using `bits` nondeterministic witness bits.
On input `x`, each path `r : Fin bits → Bool` outputs a `WitnessSign`, and the gap value is the
sum over all `2 ^ bits` paths. -/
structure GapFunc (α : Type) : Type where
  -- Number of nondeterministic witness bits.
  bits : Nat
  -- Per-path ternary witness outcome.
  witness : α → (Fin bits → Bool) → WitnessSign

/-- Integer gap `g.eval x = #accept(x) - #reject(x)` of a `GapFunc` on input `x`. -/
def GapFunc.eval {α : Type} (g : GapFunc α) (x : α) : ℤ :=
  ∑ r : Fin g.bits → Bool, (g.witness x r).toInt

/-- Number of accepting (`.pos`) paths of `g` on input `x`. -/
def GapFunc.acceptCount {α : Type} (g : GapFunc α) (x : α) : Nat :=
  (Finset.univ.filter fun r : Fin g.bits → Bool => g.witness x r = .pos).card

/-- Number of rejecting (`.neg`) paths of `g` on input `x`. -/
def GapFunc.rejectCount {α : Type} (g : GapFunc α) (x : α) : Nat :=
  (Finset.univ.filter fun r : Fin g.bits → Bool => g.witness x r = .neg).card

/-- `g.eval x` equals `#accept(x) - #reject(x)` over all `2 ^ g.bits` witness paths. -/
theorem GapFunc.eval_eq_accept_sub_reject {α : Type} (g : GapFunc α) (x : α) :
    g.eval x = (g.acceptCount x : ℤ) - (g.rejectCount x : ℤ) := by
  unfold GapFunc.eval GapFunc.acceptCount GapFunc.rejectCount
  have hsplit : ∀ r : Fin g.bits → Bool,
      (g.witness x r).toInt =
        (if g.witness x r = .pos then (1 : ℤ) else 0) -
        (if g.witness x r = .neg then (1 : ℤ) else 0) := by
    intro r
    cases g.witness x r <;> rfl
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_boole]

/-- Cardinality of `Fin k → Bool` as a `Finset.univ` is `2 ^ k`. -/
@[simp] theorem card_finBool (k : Nat) :
    (Finset.univ : Finset (Fin k → Bool)).card = 2 ^ k := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The gap value of a `b`-bit `GapFunc` always satisfies `|g.eval x| ≤ 2 ^ b`. -/
theorem GapFunc.abs_eval_le {α : Type} (g : GapFunc α) (x : α) :
    |g.eval x| ≤ (2 : ℤ) ^ g.bits := by
  unfold GapFunc.eval
  calc |∑ r : Fin g.bits → Bool, (g.witness x r).toInt|
        ≤ ∑ r : Fin g.bits → Bool, |(g.witness x r).toInt| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r : Fin g.bits → Bool, (1 : ℤ) :=
        Finset.sum_le_sum fun r _ => (g.witness x r).abs_toInt_le_one
    _ = (2 : ℤ) ^ g.bits := by
        simp [card_finBool]

/-- Lower bound `-(2 ^ g.bits) ≤ g.eval x` from `abs_eval_le`. -/
theorem GapFunc.neg_two_pow_le_eval {α : Type} (g : GapFunc α) (x : α) :
    -((2 : ℤ) ^ g.bits) ≤ g.eval x :=
  (abs_le.mp (g.abs_eval_le x)).1

/-- Upper bound `g.eval x ≤ 2 ^ g.bits` from `abs_eval_le`. -/
theorem GapFunc.eval_le_two_pow {α : Type} (g : GapFunc α) (x : α) :
    g.eval x ≤ (2 : ℤ) ^ g.bits :=
  (abs_le.mp (g.abs_eval_le x)).2

/-- Construct a `GapFunc` realizing `#P - #P` from two `b`-bit `#P` witness predicates `acc` and
`rej`, using the same `b` witness bits. -/
def GapFunc.ofCountPair {α : Type} (b : Nat)
    (acc rej : α → (Fin b → Bool) → Bool) : GapFunc α where
  bits := b
  witness x r :=
    match acc x r, rej x r with
    | true, false => .pos
    | false, true => .neg
    | _, _ => .zero

/-- `GapFunc.ofCountPair` evaluates to `#{r | acc x r = true} - #{r | rej x r = true}`. -/
theorem GapFunc.eval_ofCountPair {α : Type} (b : Nat)
    (acc rej : α → (Fin b → Bool) → Bool) (x : α) :
    (GapFunc.ofCountPair b acc rej).eval x =
      ((Finset.univ.filter fun r => acc x r = true).card : ℤ) -
      ((Finset.univ.filter fun r => rej x r = true).card : ℤ) := by
  unfold GapFunc.eval GapFunc.ofCountPair
  have hpt : ∀ r : Fin b → Bool,
      (match acc x r, rej x r with
        | true, false => WitnessSign.pos
        | false, true => WitnessSign.neg
        | _, _ => WitnessSign.zero).toInt =
      (if acc x r = true then (1 : ℤ) else 0) - (if rej x r = true then (1 : ℤ) else 0) := by
    intro r
    cases acc x r <;> cases rej x r <;> rfl
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_boole]

/-- A strictly binary `PP` witness table on `α`: every computation path `r : Fin bits → Bool`
either accepts (`true`) or rejects (`false`), with no neutral paths. -/
structure BinaryPP (α : Type) : Type where
  -- Number of witness bits.
  bits : Nat
  -- Strict accept/reject outcome on each path.
  accept : α → (Fin bits → Bool) → Bool

/-- Number of accepting paths of a `BinaryPP` witness table on input `x`. -/
def BinaryPP.acceptCount {α : Type} (P : BinaryPP α) (x : α) : Nat :=
  (Finset.univ.filter fun r : Fin P.bits → Bool => P.accept x r = true).card

/-- Number of rejecting paths of a `BinaryPP` witness table on input `x`. -/
def BinaryPP.rejectCount {α : Type} (P : BinaryPP α) (x : α) : Nat :=
  (Finset.univ.filter fun r : Fin P.bits → Bool => P.accept x r = false).card

/-- Strict-majority decision of a `BinaryPP` witness table: `true` iff strictly more than half of
the `2 ^ P.bits` paths accept (`2 * #accept > 2 ^ P.bits`). -/
def BinaryPP.decides {α : Type} (P : BinaryPP α) (x : α) : Bool :=
  decide (2 ^ P.bits < 2 * P.acceptCount x)

/-- Accepting and rejecting counts of a `BinaryPP` sum to `2 ^ P.bits`. -/
theorem BinaryPP.acceptCount_add_rejectCount {α : Type} (P : BinaryPP α) (x : α) :
    P.acceptCount x + P.rejectCount x = 2 ^ P.bits := by
  unfold BinaryPP.acceptCount BinaryPP.rejectCount
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  have hpt : ∀ r : Fin P.bits → Bool,
      (if P.accept x r = true then 1 else 0) + (if P.accept x r = false then 1 else 0) = 1 := by
    intro r; cases P.accept x r <;> rfl
  simp_rw [hpt]
  simp [card_finBool]

/-- Convert a `BinaryPP` witness table to a `GapFunc` with the same number of witness bits. -/
def BinaryPP.toGapFunc {α : Type} (P : BinaryPP α) : GapFunc α where
  bits := P.bits
  witness x r := if P.accept x r then .pos else .neg

/-- `P.toGapFunc` evaluates to `P.acceptCount x - P.rejectCount x`. -/
theorem BinaryPP.eval_toGapFunc {α : Type} (P : BinaryPP α) (x : α) :
    P.toGapFunc.eval x = (P.acceptCount x : ℤ) - (P.rejectCount x : ℤ) := by
  rw [GapFunc.eval_eq_accept_sub_reject]
  unfold GapFunc.acceptCount GapFunc.rejectCount BinaryPP.toGapFunc
    BinaryPP.acceptCount BinaryPP.rejectCount
  congr 1
  · congr 1; congr 1; ext r; cases P.accept x r <;> simp
  · congr 1; congr 1; ext r; cases P.accept x r <;> simp

/-- A `BinaryPP` accepts input `x` iff its corresponding `GapFunc` has strictly positive gap. -/
theorem BinaryPP.decides_iff_pos_gap {α : Type} (P : BinaryPP α) (x : α) :
    P.decides x = true ↔ 0 < P.toGapFunc.eval x := by
  rw [P.eval_toGapFunc]
  unfold BinaryPP.decides
  have hsum := P.acceptCount_add_rejectCount x
  simp only [decide_eq_true_eq]
  omega

/-! ## Section 2: Bit-Vector Equivalences and Binary Indexing -/

/-- Left prefix of a bit-vector of length `a + b`. -/
def splitLeft (a b : Nat) (r : Fin (a + b) → Bool) : Fin a → Bool :=
  fun i => r (Fin.castAdd b i)

/-- Right suffix of a bit-vector of length `a + b`. -/
def splitRight (a b : Nat) (r : Fin (a + b) → Bool) : Fin b → Bool :=
  fun j => r (Fin.natAdd a j)

/-- Concatenate two bit-vectors of lengths `a` and `b`. -/
def joinBits {a b : Nat} (r₁ : Fin a → Bool) (r₂ : Fin b → Bool) : Fin (a + b) → Bool :=
  fun k => if h : k.val < a then r₁ ⟨k.val, h⟩ else r₂ ⟨k.val - a, by omega⟩

/-- Equivalence between `Fin (a + b) → Bool` and pairs `(Fin a → Bool) × (Fin b → Bool)`. -/
def splitEquiv (a b : Nat) :
    (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun r := (splitLeft a b r, splitRight a b r)
  invFun p := joinBits p.1 p.2
  left_inv r := by
    funext k
    dsimp only [joinBits, splitLeft, splitRight]
    split_ifs with h
    · congr 1
    · congr 1
      ext
      dsimp only [Fin.natAdd]
      omega
  right_inv p := by
    rcases p with ⟨r₁, r₂⟩
    ext i
    · dsimp only [splitLeft, joinBits, Fin.castAdd]
      simp [i.isLt]
    · dsimp only [splitRight, joinBits, Fin.natAdd]
      have h : ¬ (a + i.val < a) := by omega
      simp [h]

/-- Splitting a sum over `Fin (a + b) → Bool` into a double sum over `Fin a → Bool` and
`Fin b → Bool`. -/
theorem sum_splitBits {β : Type*} [AddCommMonoid β] (a b : Nat)
    (f : (Fin a → Bool) → (Fin b → Bool) → β) :
    (∑ r : Fin (a + b) → Bool, f (splitLeft a b r) (splitRight a b r)) =
      ∑ r₁ : Fin a → Bool, ∑ r₂ : Fin b → Bool, f r₁ r₂ := by
  have h := Fintype.sum_equiv (splitEquiv a b)
    (fun r => f (splitLeft a b r) (splitRight a b r))
    (fun p => f p.1 p.2)
    (fun _ => rfl)
  rw [h, Fintype.sum_prod_type]

/-- Equivalence splitting the leading bit off `Fin (b + 1) → Bool`. -/
def consEquiv (b : Nat) : (Fin (b + 1) → Bool) ≃ Bool × (Fin b → Bool) where
  toFun r := (r 0, fun i => r i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv r := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  right_inv p := by
    rcases p with ⟨c, r⟩
    ext
    · rfl
    · rfl

/-- Splitting a sum over `Fin (b + 1) → Bool` by its leading bit `r 0`. -/
theorem sum_consBits {β : Type*} [AddCommMonoid β] (b : Nat)
    (f : Bool → (Fin b → Bool) → β) :
    (∑ r : Fin (b + 1) → Bool, f (r 0) (fun i => r i.succ)) =
      (∑ r' : Fin b → Bool, f false r') + (∑ r' : Fin b → Bool, f true r') := by
  have h := Fintype.sum_equiv (consEquiv b)
    (fun r => f (r 0) (fun i => r i.succ))
    (fun p => f p.1 p.2)
    (fun _ => rfl)
  rw [h, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

/-- Convert a `GapFunc` (with ternary paths) into a strictly binary `BinaryPP` witness table using
`g.bits + 1` witness bits, preserving strict positivity of the gap. -/
def GapFunc.toBinaryPP {α : Type} (g : GapFunc α) : BinaryPP α where
  bits := g.bits + 1
  accept x r :=
    match g.witness x (fun i => r i.succ) with
    | .pos => true
    | .neg => false
    | .zero => r 0

/-- Exact path-count identity for `GapFunc.toBinaryPP`:
`#accept(x) = 2 ^ g.bits + g.eval x`. -/
theorem GapFunc.toBinaryPP_acceptCount_eq {α : Type} (g : GapFunc α) (x : α) :
    (g.toBinaryPP.acceptCount x : ℤ) = (2 : ℤ) ^ g.bits + g.eval x := by
  unfold BinaryPP.acceptCount GapFunc.toBinaryPP GapFunc.eval
  rw [← Finset.sum_boole]
  have hsplit := sum_consBits g.bits (fun c r' =>
    if (match g.witness x r' with
        | .pos => true
        | .neg => false
        | .zero => c) = true then (1 : ℤ) else 0)
  rw [hsplit, ← Finset.sum_add_distrib]
  have hpt : ∀ r' : Fin g.bits → Bool,
      (if (match g.witness x r' with | .pos => true | .neg => false | .zero => false) = true
        then (1 : ℤ) else 0) +
      (if (match g.witness x r' with | .pos => true | .neg => false | .zero => true) = true
        then (1 : ℤ) else 0) =
      1 + (g.witness x r').toInt := by
    intro r'
    cases g.witness x r' <;> rfl
  simp_rw [hpt, Finset.sum_add_distrib]
  have hcard : (∑ _r' : Fin g.bits → Bool, (1 : ℤ)) = (2 : ℤ) ^ g.bits := by
    simp [card_finBool]
  rw [hcard]

/-- `g.toBinaryPP` accepts `x` iff `0 < g.eval x`. -/
theorem GapFunc.toBinaryPP_decides_iff {α : Type} (g : GapFunc α) (x : α) :
    g.toBinaryPP.decides x = true ↔ 0 < g.eval x := by
  unfold BinaryPP.decides
  have hacc := g.toBinaryPP_acceptCount_eq x
  have hbits : g.toBinaryPP.bits = g.bits + 1 := rfl
  rw [hbits]
  simp only [decide_eq_true_eq]
  have hpow : ((2 : ℤ) ^ (g.bits + 1)) = 2 * (2 : ℤ) ^ g.bits := by ring
  constructor
  · intro h
    have hz : ((2 ^ (g.bits + 1) : Nat) : ℤ) < ((2 * g.toBinaryPP.acceptCount x : Nat) : ℤ) :=
      Int.ofNat_lt.mpr h
    push_cast at hz
    linarith
  · intro h
    have hz : ((2 ^ (g.bits + 1) : Nat) : ℤ) < ((2 * g.toBinaryPP.acceptCount x : Nat) : ℤ) := by
      push_cast
      linarith
    exact Int.ofNat_lt.mp hz

/-- Little-endian binary value of a bit-vector `r : Fin k → Bool`. -/
def bitsToNat : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | _ + 1, r => (if r 0 then 1 else 0) + 2 * bitsToNat (fun i => r i.succ)

/-- Little-endian `k`-bit representation of a natural number `n`. -/
def natToBits : (k : Nat) → Nat → (Fin k → Bool)
  | 0, _ => Fin.elim0
  | k + 1, n => Fin.cons (decide (n % 2 = 1)) (natToBits k (n / 2))

/-- `bitsToNat r` is strictly less than `2 ^ k`. -/
theorem bitsToNat_lt : ∀ {k : Nat} (r : Fin k → Bool), bitsToNat r < 2 ^ k
  | 0, _ => by simp [bitsToNat]
  | k + 1, r => by
      dsimp only [bitsToNat]
      have ih := bitsToNat_lt (fun i : Fin k => r i.succ)
      have h0 : (if r 0 then 1 else 0) ≤ 1 := by cases r 0 <;> decide
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega

/-- `bitsToNat` is a left inverse to `natToBits k` on `{0, …, 2 ^ k - 1}`. -/
theorem bitsToNat_natToBits : ∀ (k n : Nat), n < 2 ^ k → bitsToNat (natToBits k n) = n
  | 0, n, hn => by
      simp only [pow_zero] at hn
      simp [bitsToNat]
      omega
  | k + 1, n, hn => by
      dsimp only [natToBits, bitsToNat]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hdiv : n / 2 < 2 ^ k := by
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      rw [bitsToNat_natToBits k (n / 2) hdiv]
      have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- `natToBits k` is a left inverse to `bitsToNat`. -/
theorem natToBits_bitsToNat : ∀ {k : Nat} (r : Fin k → Bool), natToBits k (bitsToNat r) = r
  | 0, r => by funext i; exact Fin.elim0 i
  | k + 1, r => by
      dsimp only [bitsToNat, natToBits]
      have ih := natToBits_bitsToNat (fun i : Fin k => r i.succ)
      funext i
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero]
        cases hr : r 0 <;> simp
      · intro j
        simp only [Fin.cons_succ]
        have hdiv : ((if r 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin k => r i.succ)) / 2 =
            bitsToNat (fun i : Fin k => r i.succ) := by
          cases r 0
          · simp
          · simp; omega
        rw [hdiv, ih]

/-- Explicit bijection `(Fin k → Bool) ≃ Fin (2 ^ k)` given by `bitsToNat` and `natToBits`. -/
def bitsToNatEquiv (k : Nat) : (Fin k → Bool) ≃ Fin (2 ^ k) where
  toFun r := ⟨bitsToNat r, bitsToNat_lt r⟩
  invFun j := natToBits k j.val
  left_inv r := natToBits_bitsToNat r
  right_inv j := Fin.ext (bitsToNat_natToBits k j.val j.isLt)

/-- Summing a guarded function over `Fin s → Bool` via `bitsToNat` recovers the exact `Fin k` sum
whenever `k ≤ 2 ^ s`. -/
theorem sum_bitsToNat_fin {β : Type*} [AddCommMonoid β] {k s : Nat} (hks : k ≤ 2 ^ s)
    (f : Fin k → β) :
    (∑ r : Fin s → Bool, if h : bitsToNat r < k then f ⟨bitsToNat r, h⟩ else 0) =
      ∑ i : Fin k, f i := by
  have h1 := Fintype.sum_equiv (bitsToNatEquiv s)
    (fun r => if h : bitsToNat r < k then f ⟨bitsToNat r, h⟩ else 0)
    (fun j : Fin (2 ^ s) => if h : j.val < k then f ⟨j.val, h⟩ else 0)
    (fun _ => rfl)
  rw [h1]
  have hsub : (∑ j : Fin (2 ^ s), if h : j.val < k then f ⟨j.val, h⟩ else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ s) => j.val < k),
        if h : j.val < k then f ⟨j.val, h⟩ else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp [hj]
  rw [hsub]
  symm
  refine Finset.sum_nbij (fun i : Fin k => (⟨i.val, Nat.lt_of_lt_of_le i.isLt hks⟩ : Fin (2 ^ s)))
    ?_ ?_ ?_ ?_
  · intro i _
    simp [i.isLt]
  · intro i₁ _ i₂ _ h
    dsimp only at h
    exact Fin.ext (congrArg (Fin.val : Fin (2 ^ s) → Nat) h)
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.val, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
  · intro i _
    simp [i.isLt]

/-- Indicator sum over `Fin s → Bool` for `bitsToNat r < c` equals `c` whenever `c ≤ 2 ^ s`. -/
theorem sum_bitsToNat_const {c s : Nat} (hcs : c ≤ 2 ^ s) (v : ℤ) :
    (∑ r : Fin s → Bool, if bitsToNat r < c then v else 0) = (c : ℤ) * v := by
  have h := sum_bitsToNat_fin (k := c) (s := s) hcs (fun _ : Fin c => v)
  simpa using h

/-- `bitsToNat r = 0` iff every coordinate of `r` is `false`. -/
theorem bitsToNat_eq_zero_iff : ∀ {k : Nat} (r : Fin k → Bool),
    bitsToNat r = 0 ↔ ∀ i : Fin k, r i = false
  | 0, r => by simp [bitsToNat]
  | k + 1, r => by
      dsimp only [bitsToNat]
      have ih := bitsToNat_eq_zero_iff (fun i : Fin k => r i.succ)
      constructor
      · intro h i
        have h0 : r 0 = false := by cases hr : r 0 <;> simp_all
        have hrest : bitsToNat (fun i : Fin k => r i.succ) = 0 := by omega
        refine Fin.cases h0 (fun j => ih.mp hrest j) i
      · intro hall
        have h0 : r 0 = false := hall 0
        have hrest : bitsToNat (fun i : Fin k => r i.succ) = 0 :=
          ih.mpr (fun j => hall j.succ)
        simp [h0, hrest]

/-! ## Section 3: Complete Closure Algebra of `GapFunc` -/

section GapAlgebra

variable {α β : Type}

/-- Constant zero `GapFunc` using `0` witness bits. -/
def GapFunc.zero : GapFunc α where
  bits := 0
  witness _ _ := .zero

/-- `GapFunc.zero` evaluates to `0`. -/
@[simp] theorem GapFunc.eval_zero (x : α) : (GapFunc.zero : GapFunc α).eval x = 0 := by
  dsimp only [GapFunc.eval, GapFunc.zero, WitnessSign.toInt]
  simp

/-- `GapFunc.zero` uses `0` witness bits. -/
@[simp] theorem GapFunc.bits_zero : (GapFunc.zero : GapFunc α).bits = 0 := rfl

/-- Constant one `GapFunc` using `0` witness bits. -/
def GapFunc.one : GapFunc α where
  bits := 0
  witness _ _ := .pos

/-- `GapFunc.one` evaluates to `1`. -/
@[simp] theorem GapFunc.eval_one (x : α) : (GapFunc.one : GapFunc α).eval x = 1 := by
  dsimp only [GapFunc.eval, GapFunc.one, WitnessSign.toInt]
  simp [card_finBool]

/-- `GapFunc.one` uses `0` witness bits. -/
@[simp] theorem GapFunc.bits_one : (GapFunc.one : GapFunc α).bits = 0 := rfl

/-- Constant `2 ^ k` `GapFunc` using exactly `k` witness bits (every path accepts). -/
def GapFunc.pow2 (k : Nat) : GapFunc α where
  bits := k
  witness _ _ := .pos

/-- `GapFunc.pow2 k` evaluates to `(2 : ℤ) ^ k`. -/
@[simp] theorem GapFunc.eval_pow2 (k : Nat) (x : α) :
    (GapFunc.pow2 k : GapFunc α).eval x = (2 : ℤ) ^ k := by
  dsimp only [GapFunc.eval, GapFunc.pow2, WitnessSign.toInt]
  simp [card_finBool]

/-- `GapFunc.pow2 k` uses `k` witness bits. -/
@[simp] theorem GapFunc.bits_pow2 (k : Nat) : (GapFunc.pow2 k : GapFunc α).bits = k := rfl

/-- `{0, 1}` Boolean indicator `GapFunc` using `0` witness bits. -/
def GapFunc.ofBool (f : α → Bool) : GapFunc α where
  bits := 0
  witness x _ := if f x then .pos else .zero

/-- `GapFunc.ofBool f` evaluates to `1` if `f x = true` and `0` otherwise. -/
@[simp] theorem GapFunc.eval_ofBool (f : α → Bool) (x : α) :
    (GapFunc.ofBool f).eval x = if f x then 1 else 0 := by
  dsimp only [GapFunc.eval, GapFunc.ofBool]
  cases h : f x <;> simp [WitnessSign.toInt, card_finBool]

/-- `GapFunc.ofBool f` uses `0` witness bits. -/
@[simp] theorem GapFunc.bits_ofBool (f : α → Bool) : (GapFunc.ofBool f).bits = 0 := rfl

/-- `{±1}` Boolean sign `GapFunc` using `0` witness bits (`2 * [f x] - 1`). -/
def GapFunc.ofBoolSign (f : α → Bool) : GapFunc α where
  bits := 0
  witness x _ := if f x then .pos else .neg

/-- `GapFunc.ofBoolSign f` evaluates to `1` if `f x = true` and `-1` otherwise. -/
@[simp] theorem GapFunc.eval_ofBoolSign (f : α → Bool) (x : α) :
    (GapFunc.ofBoolSign f).eval x = if f x then 1 else -1 := by
  dsimp only [GapFunc.eval, GapFunc.ofBoolSign]
  cases h : f x <;> simp [WitnessSign.toInt, card_finBool]

/-- `GapFunc.ofBoolSign f` uses `0` witness bits. -/
@[simp] theorem GapFunc.bits_ofBoolSign (f : α → Bool) : (GapFunc.ofBoolSign f).bits = 0 := rfl

/-- Negation of a `GapFunc`, keeping the exact same witness bit-length. -/
def GapFunc.neg (g : GapFunc α) : GapFunc α where
  bits := g.bits
  witness x r := (g.witness x r).negate

/-- `g.neg` evaluates to `-g.eval x`. -/
@[simp] theorem GapFunc.eval_neg (g : GapFunc α) (x : α) :
    g.neg.eval x = -g.eval x := by
  dsimp only [GapFunc.eval, GapFunc.neg]
  simp [Finset.sum_neg_distrib]

/-- `g.neg` has the exact same bit-length as `g`. -/
@[simp] theorem GapFunc.bits_neg (g : GapFunc α) : g.neg.bits = g.bits := rfl

/-- Precompose a `GapFunc` with a deterministic input map `f : α → β`. -/
def GapFunc.precomp (g : GapFunc β) (f : α → β) : GapFunc α where
  bits := g.bits
  witness x r := g.witness (f x) r

/-- `g.precomp f` evaluates to `g.eval (f x)`. -/
@[simp] theorem GapFunc.eval_precomp (g : GapFunc β) (f : α → β) (x : α) :
    (g.precomp f).eval x = g.eval (f x) := rfl

/-- `g.precomp f` has the same bit-length as `g`. -/
@[simp] theorem GapFunc.bits_precomp (g : GapFunc β) (f : α → β) :
    (g.precomp f).bits = g.bits := rfl

/-- Reindex the witness bit-length of `g` along an equality `h : g.bits = B`. -/
def GapFunc.castBits (g : GapFunc α) {B : Nat} (h : g.bits = B) : GapFunc α where
  bits := B
  witness x r := g.witness x (fun i => r ⟨i.val, h ▸ i.isLt⟩)

/-- `g.castBits h` preserves `eval`. -/
@[simp] theorem GapFunc.eval_castBits (g : GapFunc α) {B : Nat} (h : g.bits = B) (x : α) :
    (g.castBits h).eval x = g.eval x := by
  subst h
  rfl

/-- `g.castBits h` has bit-length `B`. -/
@[simp] theorem GapFunc.bits_castBits (g : GapFunc α) {B : Nat} (h : g.bits = B) :
    (g.castBits h).bits = B := rfl

/-- Pad a `GapFunc` by `k` additional witness bits without changing its gap value: `g` runs on the
unique slice where the `k` padding bits are all zero, and all other slices output `.zero`. -/
def GapFunc.pad (g : GapFunc α) (k : Nat) : GapFunc α where
  bits := g.bits + k
  witness x r :=
    if bitsToNat (splitRight g.bits k r) = 0 then
      g.witness x (splitLeft g.bits k r)
    else
      .zero

/-- `g.pad k` evaluates to `g.eval x`. -/
@[simp] theorem GapFunc.eval_pad (g : GapFunc α) (k : Nat) (x : α) :
    (g.pad k).eval x = g.eval x := by
  dsimp only [GapFunc.eval, GapFunc.pad]
  have hsplit := sum_splitBits g.bits k (fun r₁ r₂ =>
    (if bitsToNat r₂ = 0 then g.witness x r₁ else WitnessSign.zero).toInt)
  rw [hsplit]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  have hzero : (∑ r₂ : Fin k → Bool,
      (if bitsToNat r₂ = 0 then g.witness x r₁ else WitnessSign.zero).toInt) =
      (g.witness x r₁).toInt := by
    have h1 := Fintype.sum_equiv (bitsToNatEquiv k)
      (fun r₂ => (if bitsToNat r₂ = 0 then g.witness x r₁ else WitnessSign.zero).toInt)
      (fun j : Fin (2 ^ k) => (if j.val = 0 then g.witness x r₁ else WitnessSign.zero).toInt)
      (fun _ => rfl)
    rw [h1]
    have hpos : 0 < 2 ^ k := by positivity
    rw [Finset.sum_eq_single (⟨0, hpos⟩ : Fin (2 ^ k))]
    · simp
    · intro j _ hj
      have hne : j.val ≠ 0 := fun hv => hj (Fin.ext hv)
      simp [hne, WitnessSign.toInt]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  exact hzero

/-- `g.pad k` has bit-length `g.bits + k`. -/
@[simp] theorem GapFunc.bits_pad (g : GapFunc α) (k : Nat) :
    (g.pad k).bits = g.bits + k := rfl

/-- Pad `g` to an exact target bit-length `B ≥ g.bits`. -/
def GapFunc.padTo (g : GapFunc α) (B : Nat) (h : g.bits ≤ B) : GapFunc α :=
  (g.pad (B - g.bits)).castBits (Nat.add_sub_cancel' h)

/-- `g.padTo B h` evaluates to `g.eval x`. -/
@[simp] theorem GapFunc.eval_padTo (g : GapFunc α) (B : Nat) (h : g.bits ≤ B) (x : α) :
    (g.padTo B h).eval x = g.eval x := by
  exact (GapFunc.eval_castBits (g.pad (B - g.bits)) (Nat.add_sub_cancel' h) x).trans
    (GapFunc.eval_pad g (B - g.bits) x)

/-- `g.padTo B h` has bit-length `B`. -/
@[simp] theorem GapFunc.bits_padTo (g : GapFunc α) (B : Nat) (h : g.bits ≤ B) :
    (g.padTo B h).bits = B := rfl

/-- Summing `(g.padTo B h).witness x r` over `r : Fin B → Bool` equals `g.eval x`. -/
theorem GapFunc.sum_padTo_witness (g : GapFunc α) (B : Nat) (h : g.bits ≤ B) (x : α) :
    (∑ r : Fin B → Bool, ((g.padTo B h).witness x r).toInt) = g.eval x :=
  g.eval_padTo B h x

/-- Sum of two `GapFunc`s using `max g₁.bits g₂.bits + 1` witness bits: the leading bit selects
between `g₁` (padded to `max`) and `g₂` (padded to `max`). -/
def GapFunc.add (g₁ g₂ : GapFunc α) : GapFunc α where
  bits := max g₁.bits g₂.bits + 1
  witness x r :=
    if r 0 then
      (g₂.padTo (max g₁.bits g₂.bits) (le_max_right _ _)).witness x
        (fun i : Fin (max g₁.bits g₂.bits) => r i.succ)
    else
      (g₁.padTo (max g₁.bits g₂.bits) (le_max_left _ _)).witness x
        (fun i : Fin (max g₁.bits g₂.bits) => r i.succ)

/-- `g₁.add g₂` evaluates to `g₁.eval x + g₂.eval x`. -/
@[simp] theorem GapFunc.eval_add (g₁ g₂ : GapFunc α) (x : α) :
    (g₁.add g₂).eval x = g₁.eval x + g₂.eval x := by
  dsimp only [GapFunc.eval, GapFunc.add]
  have hsplit := sum_consBits (max g₁.bits g₂.bits) (fun c (r' : Fin (max g₁.bits g₂.bits) → Bool) =>
    (if c then
      (g₂.padTo (max g₁.bits g₂.bits) (le_max_right _ _)).witness x r'
    else
      (g₁.padTo (max g₁.bits g₂.bits) (le_max_left _ _)).witness x r').toInt)
  rw [hsplit]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [g₁.sum_padTo_witness, g₂.sum_padTo_witness]
  rfl

/-- Exact bit-length of `g₁.add g₂`. -/
@[simp] theorem GapFunc.bits_add (g₁ g₂ : GapFunc α) :
    (g₁.add g₂).bits = max g₁.bits g₂.bits + 1 := rfl

/-- Difference `g₁ - g₂` of two `GapFunc`s using `max g₁.bits g₂.bits + 1` witness bits. -/
def GapFunc.sub (g₁ g₂ : GapFunc α) : GapFunc α :=
  g₁.add g₂.neg

/-- `g₁.sub g₂` evaluates to `g₁.eval x - g₂.eval x`. -/
@[simp] theorem GapFunc.eval_sub (g₁ g₂ : GapFunc α) (x : α) :
    (g₁.sub g₂).eval x = g₁.eval x - g₂.eval x := by
  simp [GapFunc.sub, sub_eq_add_neg]

/-- Exact bit-length of `g₁.sub g₂`. -/
@[simp] theorem GapFunc.bits_sub (g₁ g₂ : GapFunc α) :
    (g₁.sub g₂).bits = max g₁.bits g₂.bits + 1 := rfl

/-- Double a `GapFunc` (`2 * g.eval x`) by adding one unused witness bit (`bits = g.bits + 1`). -/
def GapFunc.double (g : GapFunc α) : GapFunc α where
  bits := g.bits + 1
  witness x r := g.witness x (fun i => r i.succ)

/-- `g.double` evaluates to `2 * g.eval x`. -/
@[simp] theorem GapFunc.eval_double (g : GapFunc α) (x : α) :
    g.double.eval x = 2 * g.eval x := by
  dsimp only [GapFunc.eval, GapFunc.double]
  have hsplit := sum_consBits g.bits (fun _ r' => (g.witness x r').toInt)
  rw [hsplit, two_mul]

/-- Exact bit-length of `g.double`. -/
@[simp] theorem GapFunc.bits_double (g : GapFunc α) : g.double.bits = g.bits + 1 := rfl

/-- Odd-padded gap `2 * g.eval x - 1` using `g.bits + 2` witness bits. This eliminates zero ties
while preserving strict positivity (`0 < (padOdd g).eval x ↔ 0 < g.eval x`) and guaranteeing the
strict magnitude bound `|(padOdd g).eval x| < 2 ^ (g.bits + 2)`. -/
def GapFunc.padOdd (g : GapFunc α) : GapFunc α :=
  g.double.sub GapFunc.one

/-- `g.padOdd` evaluates to `2 * g.eval x - 1`. -/
@[simp] theorem GapFunc.eval_padOdd (g : GapFunc α) (x : α) :
    g.padOdd.eval x = 2 * g.eval x - 1 := by
  simp [GapFunc.padOdd]

/-- `g.padOdd` uses `g.bits + 2` witness bits. -/
@[simp] theorem GapFunc.bits_padOdd (g : GapFunc α) :
    g.padOdd.bits = g.bits + 2 := by
  simp [GapFunc.padOdd]

/-- `g.padOdd` is always odd and therefore never zero. -/
theorem GapFunc.padOdd_eval_ne_zero (g : GapFunc α) (x : α) :
    g.padOdd.eval x ≠ 0 := by
  rw [GapFunc.eval_padOdd]
  omega

/-- `g.padOdd` preserves the strict-positivity `PP` predicate `0 < g.eval x`. -/
theorem GapFunc.padOdd_pos_iff (g : GapFunc α) (x : α) :
    0 < g.padOdd.eval x ↔ 0 < g.eval x := by
  rw [GapFunc.eval_padOdd]
  omega

/-- `g.padOdd` satisfies the strict magnitude bound `|g.padOdd.eval x| < 2 ^ (g.bits + 2)`. -/
theorem GapFunc.padOdd_abs_eval_lt (g : GapFunc α) (x : α) :
    |g.padOdd.eval x| < (2 : ℤ) ^ (g.bits + 2) := by
  rw [GapFunc.eval_padOdd]
  have hle := g.abs_eval_le x
  have h1 : -((2 : ℤ) ^ g.bits) ≤ g.eval x := (abs_le.mp hle).1
  have h2 : g.eval x ≤ (2 : ℤ) ^ g.bits := (abs_le.mp hle).2
  have hpos : (0 : ℤ) < (2 : ℤ) ^ g.bits := by positivity
  have hpow : (2 : ℤ) ^ (g.bits + 2) = 4 * (2 : ℤ) ^ g.bits := by ring
  rw [abs_lt]
  constructor <;> linarith

/-- Product of two `GapFunc`s using `g₁.bits + g₂.bits` witness bits: paired paths multiply their
`WitnessSign` values. -/
def GapFunc.mul (g₁ g₂ : GapFunc α) : GapFunc α where
  bits := g₁.bits + g₂.bits
  witness x r :=
    (g₁.witness x (splitLeft g₁.bits g₂.bits r)).mul
      (g₂.witness x (splitRight g₁.bits g₂.bits r))

/-- `g₁.mul g₂` evaluates to `g₁.eval x * g₂.eval x`. -/
@[simp] theorem GapFunc.eval_mul (g₁ g₂ : GapFunc α) (x : α) :
    (g₁.mul g₂).eval x = g₁.eval x * g₂.eval x := by
  dsimp only [GapFunc.eval, GapFunc.mul]
  have hsplit := sum_splitBits g₁.bits g₂.bits (fun r₁ r₂ =>
    ((g₁.witness x r₁).mul (g₂.witness x r₂)).toInt)
  rw [hsplit]
  simp_rw [WitnessSign.toInt_mul, ← Finset.mul_sum, ← Finset.sum_mul]

/-- Exact bit-length of `g₁.mul g₂`. -/
@[simp] theorem GapFunc.bits_mul (g₁ g₂ : GapFunc α) :
    (g₁.mul g₂).bits = g₁.bits + g₂.bits := rfl

/-- Constant integer `GapFunc` for any `c : ℤ`, using at most `Nat.log 2 c.natAbs + 1` witness
bits. -/
def GapFunc.const (c : ℤ) : GapFunc α where
  bits := if c = 0 then 0 else Nat.log 2 c.natAbs + 1
  witness _ r :=
    if bitsToNat r < c.natAbs then
      if 0 ≤ c then .pos else .neg
    else
      .zero

/-- `GapFunc.const c` evaluates to `c`. -/
@[simp] theorem GapFunc.eval_const (c : ℤ) (x : α) :
    (GapFunc.const c : GapFunc α).eval x = c := by
  dsimp only [GapFunc.eval, GapFunc.const]
  by_cases hc : c = 0
  · subst hc
    simp [WitnessSign.toInt]
  · have hlt : c.natAbs < 2 ^ (Nat.log 2 c.natAbs + 1) :=
      Nat.lt_pow_succ_log_self (by decide) c.natAbs
    have hpt : ∀ r : Fin (if c = 0 then 0 else Nat.log 2 c.natAbs + 1) → Bool,
        (if bitsToNat r < c.natAbs then
          if 0 ≤ c then WitnessSign.pos else WitnessSign.neg
        else WitnessSign.zero).toInt =
        if bitsToNat r < c.natAbs then (if 0 ≤ c then (1 : ℤ) else -1) else 0 := by
      intro r
      by_cases h1 : bitsToNat r < c.natAbs <;> by_cases h2 : 0 ≤ c <;> simp [h1, h2, WitnessSign.toInt]
    simp_rw [hpt]
    have hcs : c.natAbs ≤ 2 ^ (if c = 0 then 0 else Nat.log 2 c.natAbs + 1) := by
      simp only [hc, ↓reduceIte]
      exact Nat.le_of_lt hlt
    rw [sum_bitsToNat_const hcs]
    by_cases hnonneg : 0 ≤ c
    · simp only [hnonneg, ↓reduceIte, mul_one]
      omega
    · simp only [hnonneg, ↓reduceIte, mul_neg_one]
      omega

/-- Bit-length upper bound for `GapFunc.const c`. -/
theorem GapFunc.bits_const_le (c : ℤ) :
    (GapFunc.const c : GapFunc α).bits ≤ Nat.log 2 c.natAbs + 1 := by
  dsimp only [GapFunc.const]
  split_ifs <;> omega

/-- Constant scalar multiple `c * g` of a `GapFunc`. -/
def GapFunc.scale (c : ℤ) (g : GapFunc α) : GapFunc α :=
  (GapFunc.const c).mul g

/-- `GapFunc.scale c g` evaluates to `c * g.eval x`. -/
@[simp] theorem GapFunc.eval_scale (c : ℤ) (g : GapFunc α) (x : α) :
    (GapFunc.scale c g).eval x = c * g.eval x := by
  simp [GapFunc.scale]

/-- Exact bit-length of `GapFunc.scale c g`. -/
@[simp] theorem GapFunc.bits_scale (c : ℤ) (g : GapFunc α) :
    (GapFunc.scale c g).bits = (GapFunc.const c : GapFunc α).bits + g.bits := rfl

/-- Finite sum `∑ i : Fin k, gs i` using index-bit packing: only `Nat.log 2 k + 1 + B` witness
bits when every summand has bit-length at most `B`. -/
def GapFunc.finSum {k : Nat} (B : Nat) (gs : Fin k → GapFunc α)
    (hB : ∀ i, (gs i).bits ≤ B) : GapFunc α where
  bits := (Nat.log 2 k + 1) + B
  witness x r :=
    let idx := bitsToNat (splitLeft (Nat.log 2 k + 1) B r)
    if h : idx < k then
      ((gs ⟨idx, h⟩).padTo B (hB ⟨idx, h⟩)).witness x (splitRight (Nat.log 2 k + 1) B r)
    else
      .zero

/-- `GapFunc.finSum` evaluates to `∑ i : Fin k, (gs i).eval x`. -/
@[simp] theorem GapFunc.eval_finSum {k : Nat} (B : Nat) (gs : Fin k → GapFunc α)
    (hB : ∀ i, (gs i).bits ≤ B) (x : α) :
    (GapFunc.finSum B gs hB).eval x = ∑ i : Fin k, (gs i).eval x := by
  dsimp only [GapFunc.eval, GapFunc.finSum]
  have hsplit := sum_splitBits (Nat.log 2 k + 1) B (fun r₁ r₂ =>
    (if h : bitsToNat r₁ < k then
      ((gs ⟨bitsToNat r₁, h⟩).padTo B (hB ⟨bitsToNat r₁, h⟩)).witness x r₂
    else WitnessSign.zero).toInt)
  rw [hsplit]
  have hinner : ∀ r₁ : Fin (Nat.log 2 k + 1) → Bool,
      (∑ r₂ : Fin B → Bool,
        (if h : bitsToNat r₁ < k then
          ((gs ⟨bitsToNat r₁, h⟩).padTo B (hB ⟨bitsToNat r₁, h⟩)).witness x r₂
        else WitnessSign.zero).toInt) =
      if h : bitsToNat r₁ < k then (gs ⟨bitsToNat r₁, h⟩).eval x else 0 := by
    intro r₁
    split_ifs with h
    · exact (gs ⟨bitsToNat r₁, h⟩).sum_padTo_witness B (hB ⟨bitsToNat r₁, h⟩) x
    · simp [WitnessSign.toInt]
  simp_rw [hinner]
  have hks : k ≤ 2 ^ (Nat.log 2 k + 1) :=
    Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) k)
  exact sum_bitsToNat_fin hks (fun i => (gs i).eval x)

/-- Exact bit-length of `GapFunc.finSum`. -/
@[simp] theorem GapFunc.bits_finSum {k : Nat} (B : Nat) (gs : Fin k → GapFunc α)
    (hB : ∀ i, (gs i).bits ≤ B) :
    (GapFunc.finSum B gs hB).bits = (Nat.log 2 k + 1) + B := rfl

/-- Finite sum with automatically computed maximum summand bit-length. -/
def GapFunc.finSumAuto {k : Nat} (gs : Fin k → GapFunc α) : GapFunc α :=
  GapFunc.finSum (Finset.univ.sup fun i : Fin k => (gs i).bits) gs
    (fun i => Finset.le_sup (f := fun j : Fin k => (gs j).bits) (Finset.mem_univ i))

/-- `GapFunc.finSumAuto` evaluates to `∑ i : Fin k, (gs i).eval x`. -/
@[simp] theorem GapFunc.eval_finSumAuto {k : Nat} (gs : Fin k → GapFunc α) (x : α) :
    (GapFunc.finSumAuto gs).eval x = ∑ i : Fin k, (gs i).eval x :=
  GapFunc.eval_finSum _ gs _ x

/-- Bit-length upper bound for `GapFunc.finSumAuto` when every summand has bit-length `≤ B`. -/
theorem GapFunc.bits_finSumAuto_le {k : Nat} (B : Nat) (gs : Fin k → GapFunc α)
    (hB : ∀ i, (gs i).bits ≤ B) :
    (GapFunc.finSumAuto gs).bits ≤ (Nat.log 2 k + 1) + B := by
  unfold GapFunc.finSumAuto
  rw [GapFunc.bits_finSum]
  have hsup : (Finset.univ.sup fun i : Fin k => (gs i).bits) ≤ B :=
    Finset.sup_le fun i _ => hB i
  omega

/-- Exponential sum over all `2 ^ m` bit-vectors `v : Fin m → Bool`, costing only `m + B` witness
bits (nondeterministically guessing `v` in `m` bits and then running `gs v` padded to `B` bits).
This is the core `GapP` summation primitive used by Fortnow and Reingold (1996). -/
def GapFunc.boolVecSum (m B : Nat) (gs : (Fin m → Bool) → GapFunc α)
    (hB : ∀ v, (gs v).bits ≤ B) : GapFunc α where
  bits := m + B
  witness x r :=
    let v := splitLeft m B r
    ((gs v).padTo B (hB v)).witness x (splitRight m B r)

/-- `GapFunc.boolVecSum` evaluates to `∑ v : Fin m → Bool, (gs v).eval x`. -/
@[simp] theorem GapFunc.eval_boolVecSum (m B : Nat) (gs : (Fin m → Bool) → GapFunc α)
    (hB : ∀ v, (gs v).bits ≤ B) (x : α) :
    (GapFunc.boolVecSum m B gs hB).eval x = ∑ v : Fin m → Bool, (gs v).eval x := by
  dsimp only [GapFunc.eval, GapFunc.boolVecSum]
  have hsplit := sum_splitBits m B (fun v r₂ =>
    (((gs v).padTo B (hB v)).witness x r₂).toInt)
  rw [hsplit]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact (gs v).sum_padTo_witness B (hB v) x

/-- Exact bit-length of `GapFunc.boolVecSum`: strictly linear (`m + B`). -/
@[simp] theorem GapFunc.bits_boolVecSum (m B : Nat) (gs : (Fin m → Bool) → GapFunc α)
    (hB : ∀ v, (gs v).bits ≤ B) :
    (GapFunc.boolVecSum m B gs hB).bits = m + B := rfl

/-- Finite product `∏ i : Fin k, gs i` constructed by recursion using `GapFunc.mul`. -/
def GapFunc.finProd : {k : Nat} → (Fin k → GapFunc α) → GapFunc α
  | 0, _ => GapFunc.one
  | _ + 1, gs => (gs 0).mul (GapFunc.finProd fun i => gs i.succ)

/-- `GapFunc.finProd` evaluates to `∏ i : Fin k, (gs i).eval x`. -/
@[simp] theorem GapFunc.eval_finProd :
    ∀ {k : Nat} (gs : Fin k → GapFunc α) (x : α),
      (GapFunc.finProd gs).eval x = ∏ i : Fin k, (gs i).eval x
  | 0, gs, x => by simp [GapFunc.finProd]
  | k + 1, gs, x => by
      dsimp only [GapFunc.finProd]
      rw [GapFunc.eval_mul, GapFunc.eval_finProd, Fin.prod_univ_succ]

/-- Exact bit-length of `GapFunc.finProd`: the sum of the factor bit-lengths. -/
@[simp] theorem GapFunc.bits_finProd :
    ∀ {k : Nat} (gs : Fin k → GapFunc α),
      (GapFunc.finProd gs).bits = ∑ i : Fin k, (gs i).bits
  | 0, _ => by simp [GapFunc.finProd]
  | k + 1, gs => by
      dsimp only [GapFunc.finProd]
      rw [GapFunc.bits_mul, GapFunc.bits_finProd, Fin.sum_univ_succ]

/-- Uniform bit-length upper bound for `GapFunc.finProd`. -/
theorem GapFunc.bits_finProd_le {k : Nat} (B : Nat) (gs : Fin k → GapFunc α)
    (hB : ∀ i, (gs i).bits ≤ B) :
    (GapFunc.finProd gs).bits ≤ k * B := by
  rw [GapFunc.bits_finProd]
  calc ∑ i : Fin k, (gs i).bits
        ≤ ∑ _i : Fin k, B := Finset.sum_le_sum fun i _ => hB i
    _ = k * B := by simp

/-- Natural-number power `g ^ e` of a `GapFunc` using `e * g.bits` witness bits. -/
def GapFunc.pow (g : GapFunc α) : Nat → GapFunc α
  | 0 => GapFunc.one
  | e + 1 => g.mul (g.pow e)

/-- `g.pow e` evaluates to `(g.eval x) ^ e`. -/
@[simp] theorem GapFunc.eval_pow (g : GapFunc α) :
    ∀ (e : Nat) (x : α), (g.pow e).eval x = (g.eval x) ^ e
  | 0, x => by simp [GapFunc.pow]
  | e + 1, x => by
      dsimp only [GapFunc.pow]
      rw [GapFunc.eval_mul, GapFunc.eval_pow g e x, pow_succ']

/-- Exact bit-length of `g.pow e`: `e * g.bits`. -/
@[simp] theorem GapFunc.bits_pow (g : GapFunc α) :
    ∀ e : Nat, (g.pow e).bits = e * g.bits
  | 0 => by simp [GapFunc.pow]
  | e + 1 => by
      dsimp only [GapFunc.pow]
      rw [GapFunc.bits_mul, GapFunc.bits_pow g e]
      ring

/-- Evaluate an integer polynomial `P : Polynomial ℤ` on a `GapFunc` `g`. -/
noncomputable def GapFunc.evalPoly (P : Polynomial ℤ) (g : GapFunc α) : GapFunc α :=
  GapFunc.finSumAuto fun j : Fin (P.natDegree + 1) =>
    GapFunc.scale (P.coeff j.val) (g.pow j.val)

/-- `g.evalPoly P` evaluates to `P.eval (g.eval x)`. -/
@[simp] theorem GapFunc.eval_evalPoly (P : Polynomial ℤ) (g : GapFunc α) (x : α) :
    (g.evalPoly P).eval x = P.eval (g.eval x) := by
  unfold GapFunc.evalPoly
  rw [GapFunc.eval_finSumAuto]
  simp_rw [GapFunc.eval_scale, GapFunc.eval_pow]
  rw [Polynomial.eval_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun j => P.coeff j * g.eval x ^ j) (P.natDegree + 1)

/-- Bit-length bound for `g.evalPoly P` in terms of `P.natDegree`, `g.bits`, and a bound `C` on
the coefficient bit-lengths. -/
theorem GapFunc.bits_evalPoly_le (P : Polynomial ℤ) (g : GapFunc α) (C : Nat)
    (hC : ∀ j ≤ P.natDegree, (GapFunc.const (P.coeff j) : GapFunc α).bits ≤ C) :
    (g.evalPoly P).bits ≤ (Nat.log 2 (P.natDegree + 1) + 1) + (C + P.natDegree * g.bits) := by
  unfold GapFunc.evalPoly
  refine GapFunc.bits_finSumAuto_le (C + P.natDegree * g.bits) _ fun j => ?_
  rw [GapFunc.bits_scale, GapFunc.bits_pow]
  have hcj : (GapFunc.const (P.coeff j.val) : GapFunc α).bits ≤ C := hC j.val (Nat.lt_succ_iff.mp j.isLt)
  have hmul : j.val * g.bits ≤ P.natDegree * g.bits :=
    Nat.mul_le_mul_right g.bits (Nat.lt_succ_iff.mp j.isLt)
  omega

/-- Exact-zero predicate `1 - 2 * g(x)^2`, positive iff `g.eval x = 0` (`C_=P ⊆ PP` primitive). -/
def GapFunc.exactZeroPred (g : GapFunc α) : GapFunc α :=
  GapFunc.one.sub (g.pow 2).double

/-- `g.exactZeroPred` evaluates to `1 - 2 * (g.eval x) ^ 2`. -/
@[simp] theorem GapFunc.eval_exactZeroPred (g : GapFunc α) (x : α) :
    g.exactZeroPred.eval x = 1 - 2 * (g.eval x) ^ 2 := by
  simp [GapFunc.exactZeroPred]

/-- `0 < g.exactZeroPred.eval x` iff `g.eval x = 0`. -/
theorem GapFunc.exactZeroPred_pos_iff (g : GapFunc α) (x : α) :
    0 < g.exactZeroPred.eval x ↔ g.eval x = 0 := by
  rw [GapFunc.eval_exactZeroPred]
  constructor
  · intro h
    by_contra hne
    have hsq : 1 ≤ (g.eval x) ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    linarith
  · intro h
    rw [h]
    norm_num

/-- Exact bit-length of `g.exactZeroPred`: `2 * g.bits + 2`. -/
@[simp] theorem GapFunc.bits_exactZeroPred (g : GapFunc α) :
    g.exactZeroPred.bits = 2 * g.bits + 2 := by
  simp [GapFunc.exactZeroPred]

/-- Exact-nonzero predicate `2 * g(x)^2 - 1`, positive iff `g.eval x ≠ 0` (`coC_=P ⊆ PP`). -/
def GapFunc.exactNonzeroPred (g : GapFunc α) : GapFunc α :=
  (g.pow 2).double.sub GapFunc.one

/-- `g.exactNonzeroPred` evaluates to `2 * (g.eval x) ^ 2 - 1`. -/
@[simp] theorem GapFunc.eval_exactNonzeroPred (g : GapFunc α) (x : α) :
    g.exactNonzeroPred.eval x = 2 * (g.eval x) ^ 2 - 1 := by
  simp [GapFunc.exactNonzeroPred]

/-- `0 < g.exactNonzeroPred.eval x` iff `g.eval x ≠ 0`. -/
theorem GapFunc.exactNonzeroPred_pos_iff (g : GapFunc α) (x : α) :
    0 < g.exactNonzeroPred.eval x ↔ g.eval x ≠ 0 := by
  rw [GapFunc.eval_exactNonzeroPred]
  constructor
  · intro h hz
    rw [hz] at h
    norm_num at h
  · intro hne
    have hsq : 1 ≤ (g.eval x) ^ 2 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    linarith

/-- Exact bit-length of `g.exactNonzeroPred`: `2 * g.bits + 2`. -/
@[simp] theorem GapFunc.bits_exactNonzeroPred (g : GapFunc α) :
    g.exactNonzeroPred.bits = 2 * g.bits + 2 := by
  simp [GapFunc.exactNonzeroPred]

end GapAlgebra

/-! ## Section 4: Newman's Rational Sign Approximant and `{0, 1}` Rational Indicator -/

section Newman

/-- Base Newman polynomial `∏_{j < d} (X + 2 ^ j) ∈ ℤ[X]` of degree `d`. -/
noncomputable def newmanBasePoly (d : Nat) : Polynomial ℤ :=
  ∏ j : Fin d, (Polynomial.X + Polynomial.C ((2 : ℤ) ^ j.val))

/-- Evaluation of `newmanBasePoly d` at `y : ℤ`. -/
@[simp] theorem newmanBasePoly_eval (d : Nat) (y : ℤ) :
    (newmanBasePoly d).eval y = ∏ j : Fin d, (y + (2 : ℤ) ^ j.val) := by
  simp [newmanBasePoly, Polynomial.eval_prod]

/-- Degree bound `(newmanBasePoly d).natDegree ≤ d`. -/
theorem newmanBasePoly_natDegree_le (d : Nat) : (newmanBasePoly d).natDegree ≤ d := by
  unfold newmanBasePoly
  refine le_trans (Polynomial.natDegree_prod_le (s := (Finset.univ : Finset (Fin d)))
    (f := fun j : Fin d => Polynomial.X + Polynomial.C ((2 : ℤ) ^ j.val))) ?_
  have h1 : ∀ j : Fin d, (Polynomial.X + Polynomial.C ((2 : ℤ) ^ j.val)).natDegree = 1 :=
    fun j => Polynomial.natDegree_X_add_C ((2 : ℤ) ^ j.val)
  simp_rw [h1]
  simp

/-- Even-power Newman polynomial `Q_{d, t}(X) = (newmanBasePoly d) ^ (2 * t) ∈ ℤ[X]`.
Using the even exponent `2 * t` guarantees `Q_{d, t}(y) ≥ 0` everywhere on `ℤ`, which in turn
ensures `|A(y)| ≤ B(y)` and `0 ≤ I_b(y) ≤ 1` with no negative indicator weights. -/
noncomputable def newmanSqPoly (d t : Nat) : Polynomial ℤ :=
  (newmanBasePoly d) ^ (2 * t)

/-- Evaluation of `newmanSqPoly d t` at `y : ℤ`. -/
@[simp] theorem newmanSqPoly_eval (d t : Nat) (y : ℤ) :
    (newmanSqPoly d t).eval y = ((newmanBasePoly d).eval y) ^ (2 * t) := by
  simp [newmanSqPoly]

/-- Degree bound `(newmanSqPoly d t).natDegree ≤ 2 * t * d`. -/
theorem newmanSqPoly_natDegree_le (d t : Nat) :
    (newmanSqPoly d t).natDegree ≤ 2 * t * d := by
  unfold newmanSqPoly
  refine le_trans Polynomial.natDegree_pow_le ?_
  exact Nat.mul_le_mul_left (2 * t) (newmanBasePoly_natDegree_le d)

/-- `newmanSqPoly d t` is everywhere nonnegative on `ℤ`. -/
theorem newmanSqPoly_eval_nonneg (d t : Nat) (y : ℤ) :
    0 ≤ (newmanSqPoly d t).eval y := by
  rw [newmanSqPoly_eval, pow_mul]
  exact pow_nonneg (sq_nonneg _) t

/-- Odd numerator polynomial `A_{d, t}(X) = Q_{d, t}(X) - Q_{d, t}(-X)` of Newman's rational sign
approximant. -/
noncomputable def newmanNumPoly (d t : Nat) : Polynomial ℤ :=
  newmanSqPoly d t - (newmanSqPoly d t).comp (-Polynomial.X)

/-- Even denominator polynomial `B_{d, t}(X) = Q_{d, t}(X) + Q_{d, t}(-X)` of Newman's rational
sign approximant. -/
noncomputable def newmanDenPoly (d t : Nat) : Polynomial ℤ :=
  newmanSqPoly d t + (newmanSqPoly d t).comp (-Polynomial.X)

/-- Evaluation of `newmanNumPoly d t` at `y : ℤ`. -/
@[simp] theorem newmanNumPoly_eval (d t : Nat) (y : ℤ) :
    (newmanNumPoly d t).eval y =
      (newmanSqPoly d t).eval y - (newmanSqPoly d t).eval (-y) := by
  simp [newmanNumPoly, Polynomial.eval_comp]

/-- Evaluation of `newmanDenPoly d t` at `y : ℤ`. -/
@[simp] theorem newmanDenPoly_eval (d t : Nat) (y : ℤ) :
    (newmanDenPoly d t).eval y =
      (newmanSqPoly d t).eval y + (newmanSqPoly d t).eval (-y) := by
  simp [newmanDenPoly, Polynomial.eval_comp]

/-- Degree bound `(newmanNumPoly d t).natDegree ≤ 2 * t * d`. -/
theorem newmanNumPoly_natDegree_le (d t : Nat) :
    (newmanNumPoly d t).natDegree ≤ 2 * t * d := by
  unfold newmanNumPoly
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (newmanSqPoly_natDegree_le d t) ?_)
  refine le_trans Polynomial.natDegree_comp_le ?_
  have hneg : (-Polynomial.X : Polynomial ℤ).natDegree = 1 := by simp
  rw [hneg, mul_one]
  exact newmanSqPoly_natDegree_le d t

/-- Degree bound `(newmanDenPoly d t).natDegree ≤ 2 * t * d`. -/
theorem newmanDenPoly_natDegree_le (d t : Nat) :
    (newmanDenPoly d t).natDegree ≤ 2 * t * d := by
  unfold newmanDenPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (newmanSqPoly_natDegree_le d t) ?_)
  refine le_trans Polynomial.natDegree_comp_le ?_
  have hneg : (-Polynomial.X : Polynomial ℤ).natDegree = 1 := by simp
  rw [hneg, mul_one]
  exact newmanSqPoly_natDegree_le d t

/-- `newmanNumPoly` is odd: `A(-y) = -A(y)`. -/
theorem newmanNumPoly_eval_neg (d t : Nat) (y : ℤ) :
    (newmanNumPoly d t).eval (-y) = -(newmanNumPoly d t).eval y := by
  simp only [newmanNumPoly_eval, neg_neg]
  ring

/-- `newmanDenPoly` is even: `B(-y) = B(y)`. -/
theorem newmanDenPoly_eval_neg (d t : Nat) (y : ℤ) :
    (newmanDenPoly d t).eval (-y) = (newmanDenPoly d t).eval y := by
  simp only [newmanDenPoly_eval, neg_neg]
  ring

/-- Indicator numerator identity for bit `1`: `B(y) + A(y) = 2 * Q(y)`. -/
theorem newmanDen_add_num (d t : Nat) (y : ℤ) :
    (newmanDenPoly d t).eval y + (newmanNumPoly d t).eval y =
      2 * (newmanSqPoly d t).eval y := by
  simp only [newmanDenPoly_eval, newmanNumPoly_eval]
  ring

/-- Indicator numerator identity for bit `0`: `B(y) - A(y) = 2 * Q(-y)`. -/
theorem newmanDen_sub_num (d t : Nat) (y : ℤ) :
    (newmanDenPoly d t).eval y - (newmanNumPoly d t).eval y =
      2 * (newmanSqPoly d t).eval (-y) := by
  simp only [newmanDenPoly_eval, newmanNumPoly_eval]
  ring

/-- Unconditional domination `|A(y)| ≤ B(y)` for every integer `y`. -/
theorem abs_newmanNum_le_den (d t : Nat) (y : ℤ) :
    |(newmanNumPoly d t).eval y| ≤ (newmanDenPoly d t).eval y := by
  rw [newmanNumPoly_eval, newmanDenPoly_eval, abs_le]
  have h1 := newmanSqPoly_eval_nonneg d t y
  have h2 := newmanSqPoly_eval_nonneg d t (-y)
  constructor <;> linarith

/-- Monotonicity of finite integer products with nonnegative lower factors. -/
private theorem int_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℤ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hgs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga hgs hfs (le_trans hfa hfga)

/-- **Core Newman contraction (`newmanBasePoly_pos_contraction`):** for every integer `0 < y < 2 ^ d`,
the positive evaluation `newmanBasePoly d` is strictly positive and exceeds `3 * |P(-y)|`. -/
theorem newmanBasePoly_pos_contraction {d : Nat} {y : ℤ} (hy0 : 0 < y) (hyd : y < (2 : ℤ) ^ d) :
    0 < (newmanBasePoly d).eval y ∧
      3 * |(newmanBasePoly d).eval (-y)| < (newmanBasePoly d).eval y := by
  have hpos_factor : ∀ j : Fin d, 0 < y + (2 : ℤ) ^ j.val := fun j => by
    have h2 : (0 : ℤ) < (2 : ℤ) ^ j.val := by positivity
    linarith
  have hpos_prod : 0 < (newmanBasePoly d).eval y := by
    rw [newmanBasePoly_eval]
    exact Finset.prod_pos fun j _ => hpos_factor j
  refine ⟨hpos_prod, ?_⟩
  let n : Nat := y.toNat
  have hny : (n : ℤ) = y := Int.toNat_of_nonneg (le_of_lt hy0)
  have hn_pos : 0 < n := by omega
  have hnd : n < 2 ^ d := by
    have hz : ((n : ℤ)) < ((2 ^ d : Nat) : ℤ) := by
      push_cast
      omega
    exact Int.ofNat_lt.mp hz
  let k : Nat := Nat.log 2 n
  have hk_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos)
  have hk_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hkd : k < d := by
    have hpowlt : 2 ^ k < 2 ^ d := lt_of_le_of_lt hk_le hnd
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpowlt
  let j₀ : Fin d := ⟨k, hkd⟩
  have h2k_le : (2 : ℤ) ^ k ≤ y := by
    rw [← hny]
    exact_mod_cast hk_le
  have hy_lt_2k1 : y < 2 * (2 : ℤ) ^ k := by
    have h1 : y < (2 : ℤ) ^ (k + 1) := by
      rw [← hny]
      exact_mod_cast hk_lt
    have h2 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    linarith
  have hkey : 3 * |-y + (2 : ℤ) ^ j₀.val| < y + (2 : ℤ) ^ j₀.val := by
    have hj0 : j₀.val = k := rfl
    rw [hj0]
    have hneg : -y + (2 : ℤ) ^ k ≤ 0 := by linarith
    rw [abs_of_nonpos hneg]
    linarith
  have hfac_le : ∀ j : Fin d, |-y + (2 : ℤ) ^ j.val| ≤ y + (2 : ℤ) ^ j.val := fun j => by
    rw [abs_le]
    have h2 : (0 : ℤ) < (2 : ℤ) ^ j.val := by positivity
    constructor <;> linarith
  rw [newmanBasePoly_eval, newmanBasePoly_eval, Finset.abs_prod]
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin d => |-y + (2 : ℤ) ^ j.val|)
    (Finset.mem_univ j₀)]
  rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin d => y + (2 : ℤ) ^ j.val)
    (Finset.mem_univ j₀)]
  have hrest_nonneg :
      0 ≤ ∏ j ∈ Finset.univ.erase j₀, |-y + (2 : ℤ) ^ j.val| :=
    Finset.prod_nonneg fun j _ => abs_nonneg _
  have hrest_pos :
      0 < ∏ j ∈ Finset.univ.erase j₀, (y + (2 : ℤ) ^ j.val) :=
    Finset.prod_pos fun j _ => hpos_factor j
  have hrest_le :
      (∏ j ∈ Finset.univ.erase j₀, |-y + (2 : ℤ) ^ j.val|) ≤
        ∏ j ∈ Finset.univ.erase j₀, (y + (2 : ℤ) ^ j.val) :=
    int_prod_le_prod _ _ _ (fun j _ => abs_nonneg _) (fun j _ => hfac_le j)
  have hmul : 3 * |-y + (2 : ℤ) ^ j₀.val| *
      (∏ j ∈ Finset.univ.erase j₀, |-y + (2 : ℤ) ^ j.val|) ≤
      3 * |-y + (2 : ℤ) ^ j₀.val| *
      (∏ j ∈ Finset.univ.erase j₀, (y + (2 : ℤ) ^ j.val)) := by
    have h3nonneg : 0 ≤ 3 * |-y + (2 : ℤ) ^ j₀.val| := by positivity
    exact mul_le_mul_of_nonneg_left hrest_le h3nonneg
  have hstrict : 3 * |-y + (2 : ℤ) ^ j₀.val| *
      (∏ j ∈ Finset.univ.erase j₀, (y + (2 : ℤ) ^ j.val)) <
      (y + (2 : ℤ) ^ j₀.val) *
      (∏ j ∈ Finset.univ.erase j₀, (y + (2 : ℤ) ^ j.val)) :=
    mul_lt_mul_of_pos_right hkey hrest_pos
  linarith

/-- **Squared Newman contraction (`newmanSqPoly_pos_contraction`):** for `0 < y < 2 ^ d`,
`Q_{d, t}(y) > 0` and `9 ^ t * Q_{d, t}(-y) ≤ Q_{d, t}(y)`. -/
theorem newmanSqPoly_pos_contraction (d t : Nat) {y : ℤ} (hy0 : 0 < y) (hyd : y < (2 : ℤ) ^ d) :
    0 < (newmanSqPoly d t).eval y ∧
      (9 : ℤ) ^ t * (newmanSqPoly d t).eval (-y) ≤ (newmanSqPoly d t).eval y := by
  obtain ⟨hpos, h3⟩ := newmanBasePoly_pos_contraction hy0 hyd
  refine ⟨?_, ?_⟩
  · rw [newmanSqPoly_eval]
    exact pow_pos hpos (2 * t)
  · rw [newmanSqPoly_eval, newmanSqPoly_eval, pow_mul, pow_mul, ← mul_pow]
    have hsq : 9 * ((newmanBasePoly d).eval (-y)) ^ 2 ≤ ((newmanBasePoly d).eval y) ^ 2 := by
      have habs : (3 * |(newmanBasePoly d).eval (-y)|) ^ 2 ≤ ((newmanBasePoly d).eval y) ^ 2 := by
        nlinarith [abs_nonneg ((newmanBasePoly d).eval (-y))]
      have heq : (3 * |(newmanBasePoly d).eval (-y)|) ^ 2 = 9 * ((newmanBasePoly d).eval (-y)) ^ 2 := by
        rw [mul_pow, sq_abs]
        ring
      linarith
    have hnonneg : 0 ≤ 9 * ((newmanBasePoly d).eval (-y)) ^ 2 := by positivity
    exact pow_le_pow_left₀ hnonneg hsq t

/-- Denominator positivity: for every nonzero integer `y` with `|y| < 2 ^ d`, `B_{d, t}(y) > 0`. -/
theorem newmanDenPoly_pos (d t : Nat) {y : ℤ} (hne : y ≠ 0) (hyd : |y| < (2 : ℤ) ^ d) :
    0 < (newmanDenPoly d t).eval y := by
  rw [newmanDenPoly_eval]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos_ny : 0 < -y := by linarith
    have hlt_ny : -y < (2 : ℤ) ^ d := by
      rw [abs_of_neg hlt] at hyd
      exact hyd
    have hq_ny := (newmanSqPoly_pos_contraction d t hpos_ny hlt_ny).1
    have hq_y := newmanSqPoly_eval_nonneg d t y
    linarith
  · have hlt_y : y < (2 : ℤ) ^ d := by
      rw [abs_of_pos hgt] at hyd
      exact hyd
    have hq_y := (newmanSqPoly_pos_contraction d t hgt hlt_y).1
    have hq_ny := newmanSqPoly_eval_nonneg d t (-y)
    linarith

/-- Exact rational sign function (`+1` for `y > 0`, `-1` for `y < 0`, `0` for `y = 0`). -/
def signRat (y : ℤ) : ℚ :=
  if 0 < y then 1 else if y < 0 then -1 else 0

/-- Boolean positivity predicate `[y > 0]`. -/
def posBit (y : ℤ) : Bool :=
  decide (0 < y)

/-- Newman's rational sign approximant `R_{d, t}(y) = A_{d, t}(y) / B_{d, t}(y) ∈ ℚ`. -/
noncomputable def newmanSignRat (d t : Nat) (y : ℤ) : ℚ :=
  (((newmanNumPoly d t).eval y : ℤ) : ℚ) / (((newmanDenPoly d t).eval y : ℤ) : ℚ)

/-- Characteristic `{0, 1}` rational indicator for `y > 0`: `I_1(y) = (1 + R(y)) / 2`. -/
noncomputable def newmanInd1 (d t : Nat) (y : ℤ) : ℚ :=
  (1 + newmanSignRat d t y) / 2

/-- Characteristic `{0, 1}` rational indicator for `y < 0`: `I_0(y) = (1 - R(y)) / 2`. -/
noncomputable def newmanInd0 (d t : Nat) (y : ℤ) : ℚ :=
  (1 - newmanSignRat d t y) / 2

/-- Unified bit-indexed rational indicator `I_b(y)`: `I_1(y)` for `b = true`, `I_0(y)` for
`b = false`. -/
noncomputable def newmanInd (d t : Nat) (b : Bool) (y : ℤ) : ℚ :=
  if b then newmanInd1 d t y else newmanInd0 d t y

/-- `I_0(y) + I_1(y) = 1` unconditionally for every integer `y`. -/
theorem newmanInd0_add_newmanInd1 (d t : Nat) (y : ℤ) :
    newmanInd0 d t y + newmanInd1 d t y = 1 := by
  unfold newmanInd0 newmanInd1
  ring

/-- `newmanInd1` equals `(B(y) + A(y)) / (2 * B(y)) = Q(y) / B(y)` whenever `B(y) ≠ 0`. -/
theorem newmanInd1_eq_sq_div_den {d t : Nat} {y : ℤ} (hB : (newmanDenPoly d t).eval y ≠ 0) :
    newmanInd1 d t y =
      (((newmanSqPoly d t).eval y : ℤ) : ℚ) / (((newmanDenPoly d t).eval y : ℤ) : ℚ) := by
  unfold newmanInd1 newmanSignRat
  have hBq : (((newmanDenPoly d t).eval y : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hadd : (((newmanDenPoly d t).eval y : ℤ) : ℚ) +
      (((newmanNumPoly d t).eval y : ℤ) : ℚ) =
      2 * (((newmanSqPoly d t).eval y : ℤ) : ℚ) := by
    have h := congrArg (Int.cast : ℤ → ℚ) (newmanDen_add_num d t y)
    push_cast at h
    exact h
  field_simp [hBq]
  linarith

/-- `newmanInd0` equals `(B(y) - A(y)) / (2 * B(y)) = Q(-y) / B(y)` whenever `B(y) ≠ 0`. -/
theorem newmanInd0_eq_sq_div_den {d t : Nat} {y : ℤ} (hB : (newmanDenPoly d t).eval y ≠ 0) :
    newmanInd0 d t y =
      (((newmanSqPoly d t).eval (-y) : ℤ) : ℚ) / (((newmanDenPoly d t).eval y : ℤ) : ℚ) := by
  unfold newmanInd0 newmanSignRat
  have hBq : (((newmanDenPoly d t).eval y : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  have hsub : (((newmanDenPoly d t).eval y : ℤ) : ℚ) -
      (((newmanNumPoly d t).eval y : ℤ) : ℚ) =
      2 * (((newmanSqPoly d t).eval (-y) : ℤ) : ℚ) := by
    have h := congrArg (Int.cast : ℤ → ℚ) (newmanDen_sub_num d t y)
    push_cast at h
    exact h
  field_simp [hBq]
  linarith

/-- Unified indicator formula: `I_b(y) = Q(if b then y else -y) / B(y)` whenever `B(y) ≠ 0`. -/
theorem newmanInd_eq_sq_div_den {d t : Nat} {y : ℤ} (b : Bool)
    (hB : (newmanDenPoly d t).eval y ≠ 0) :
    newmanInd d t b y =
      (((newmanSqPoly d t).eval (if b then y else -y) : ℤ) : ℚ) /
        (((newmanDenPoly d t).eval y : ℤ) : ℚ) := by
  cases b
  · simpa [newmanInd] using newmanInd0_eq_sq_div_den hB
  · simpa [newmanInd] using newmanInd1_eq_sq_div_den hB

/-- Equivalent `(B ± A) / (2 B)` form of `newmanInd`: both `b = true` and `b = false` share the
exact same positive denominator `2 * B(y)`. -/
theorem newmanInd_eq_den_pm_num {d t : Nat} {y : ℤ} (b : Bool)
    (hB : (newmanDenPoly d t).eval y ≠ 0) :
    newmanInd d t b y =
      (((newmanDenPoly d t).eval y +
        (if b then (1 : ℤ) else -1) * (newmanNumPoly d t).eval y : ℤ) : ℚ) /
        (2 * (((newmanDenPoly d t).eval y : ℤ) : ℚ)) := by
  have hBq : (((newmanDenPoly d t).eval y : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hB
  cases b
  · unfold newmanInd newmanInd0 newmanSignRat
    simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    push_cast
    field_simp [hBq]
    ring
  · unfold newmanInd newmanInd1 newmanSignRat
    simp only [↓reduceIte, one_mul]
    push_cast
    field_simp [hBq]

/-- Every `{0, 1}` rational indicator is nonnegative on nonzero integers with `|y| < 2 ^ d`. -/
theorem newmanInd_nonneg (d t : Nat) {y : ℤ} (b : Bool) (hne : y ≠ 0) (hyd : |y| < (2 : ℤ) ^ d) :
    0 ≤ newmanInd d t b y := by
  have hBpos : 0 < (newmanDenPoly d t).eval y := newmanDenPoly_pos d t hne hyd
  rw [newmanInd_eq_sq_div_den b (ne_of_gt hBpos)]
  have hnum : (0 : ℚ) ≤ (((newmanSqPoly d t).eval (if b then y else -y) : ℤ) : ℚ) := by
    have hz := newmanSqPoly_eval_nonneg d t (if b then y else -y)
    simpa using (Int.cast_le (R := ℚ)).mpr hz
  have hden : (0 : ℚ) < (((newmanDenPoly d t).eval y : ℤ) : ℚ) :=
    Int.cast_pos.mpr hBpos
  exact div_nonneg hnum (le_of_lt hden)

/-- Every `{0, 1}` rational indicator is at most `1` on nonzero integers with `|y| < 2 ^ d`. -/
theorem newmanInd_le_one (d t : Nat) {y : ℤ} (b : Bool) (hne : y ≠ 0) (hyd : |y| < (2 : ℤ) ^ d) :
    newmanInd d t b y ≤ 1 := by
  have h0 := newmanInd_nonneg d t false hne hyd
  have h1 := newmanInd_nonneg d t true hne hyd
  have hsum := newmanInd0_add_newmanInd1 d t y
  simp only [newmanInd, Bool.false_eq_true, ↓reduceIte] at h0 h1
  cases b
  · simp only [newmanInd, Bool.false_eq_true, ↓reduceIte]
    linarith
  · simp only [newmanInd, ↓reduceIte]
    linarith

/-- Positive-argument bounds on `newmanInd0` and `newmanInd1`: for `0 < y < 2 ^ d`,
`0 ≤ I_0(y) ≤ 1 / (9 ^ t + 1)` and `1 - 1 / (9 ^ t + 1) ≤ I_1(y) ≤ 1`. -/
theorem newmanInd_pos_bounds (d t : Nat) {y : ℤ} (hy0 : 0 < y) (hyd : y < (2 : ℤ) ^ d) :
    (0 ≤ newmanInd0 d t y ∧ newmanInd0 d t y ≤ 1 / ((9 : ℚ) ^ t + 1)) ∧
    (1 - 1 / ((9 : ℚ) ^ t + 1) ≤ newmanInd1 d t y ∧ newmanInd1 d t y ≤ 1) := by
  have hne : y ≠ 0 := ne_of_gt hy0
  have habs : |y| < (2 : ℤ) ^ d := by rw [abs_of_pos hy0]; exact hyd
  have hBpos : 0 < (newmanDenPoly d t).eval y := newmanDenPoly_pos d t hne habs
  have hcon := (newmanSqPoly_pos_contraction d t hy0 hyd).2
  have h0_nn : 0 ≤ newmanInd0 d t y := by
    simpa [newmanInd] using newmanInd_nonneg d t false hne habs
  have h1_le : newmanInd1 d t y ≤ 1 := by
    simpa [newmanInd] using newmanInd_le_one d t true hne habs
  have h0_le : newmanInd0 d t y ≤ 1 / ((9 : ℚ) ^ t + 1) := by
    rw [newmanInd0_eq_sq_div_den (ne_of_gt hBpos)]
    have hBq : (0 : ℚ) < (((newmanDenPoly d t).eval y : ℤ) : ℚ) := Int.cast_pos.mpr hBpos
    have h9q : (0 : ℚ) < (9 : ℚ) ^ t + 1 := by positivity
    rw [div_le_div_iff₀ hBq h9q, one_mul]
    have hden_eq : (((newmanDenPoly d t).eval y : ℤ) : ℚ) =
        (((newmanSqPoly d t).eval y : ℤ) : ℚ) + (((newmanSqPoly d t).eval (-y) : ℤ) : ℚ) := by
      have h := congrArg (Int.cast : ℤ → ℚ) (newmanDenPoly_eval d t y)
      push_cast at h
      exact h
    have hcon_q : (9 : ℚ) ^ t * (((newmanSqPoly d t).eval (-y) : ℤ) : ℚ) ≤
        (((newmanSqPoly d t).eval y : ℤ) : ℚ) := by
      have h := Int.cast_le (R := ℚ).mpr hcon
      push_cast at h
      exact h
    linarith
  have hsum := newmanInd0_add_newmanInd1 d t y
  exact ⟨⟨h0_nn, h0_le⟩, ⟨by linarith, h1_le⟩⟩

/-- Negative-argument bounds on `newmanInd1` and `newmanInd0`: for `y < 0` with `-y < 2 ^ d`,
`0 ≤ I_1(y) ≤ 1 / (9 ^ t + 1)` and `1 - 1 / (9 ^ t + 1) ≤ I_0(y) ≤ 1`. -/
theorem newmanInd_neg_bounds (d t : Nat) {y : ℤ} (hy0 : y < 0) (hyd : -y < (2 : ℤ) ^ d) :
    (0 ≤ newmanInd1 d t y ∧ newmanInd1 d t y ≤ 1 / ((9 : ℚ) ^ t + 1)) ∧
    (1 - 1 / ((9 : ℚ) ^ t + 1) ≤ newmanInd0 d t y ∧ newmanInd0 d t y ≤ 1) := by
  have hpos_ny : 0 < -y := by linarith
  have hBpos_y : 0 < (newmanDenPoly d t).eval y :=
    newmanDenPoly_pos d t (ne_of_lt hy0) (by rw [abs_of_neg hy0]; exact hyd)
  have hBpos_ny : 0 < (newmanDenPoly d t).eval (-y) := by
    rw [newmanDenPoly_eval_neg]; exact hBpos_y
  have h1_eq : newmanInd1 d t y = newmanInd0 d t (-y) := by
    rw [newmanInd1_eq_sq_div_den (ne_of_gt hBpos_y),
      newmanInd0_eq_sq_div_den (ne_of_gt hBpos_ny), neg_neg y, newmanDenPoly_eval_neg]
  have h0_eq : newmanInd0 d t y = newmanInd1 d t (-y) := by
    rw [newmanInd0_eq_sq_div_den (ne_of_gt hBpos_y),
      newmanInd1_eq_sq_div_den (ne_of_gt hBpos_ny), newmanDenPoly_eval_neg]
  rw [h1_eq, h0_eq]
  exact newmanInd_pos_bounds d t hpos_ny hyd

/-- Unified true-bit concentration bound: for any nonzero `y` with `|y| < 2 ^ d`,
`1 - 1 / (9 ^ t + 1) ≤ I_{posBit y}(y)`. -/
theorem newmanInd_posBit_ge (d t : Nat) {y : ℤ} (hne : y ≠ 0) (hyd : |y| < (2 : ℤ) ^ d) :
    1 - 1 / ((9 : ℚ) ^ t + 1) ≤ newmanInd d t (posBit y) y := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb : posBit y = false := by
      unfold posBit; simp [not_lt.mpr (le_of_lt hlt)]
    rw [hb, newmanInd]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hny : -y < (2 : ℤ) ^ d := by rw [abs_of_neg hlt] at hyd; exact hyd
    exact (newmanInd_neg_bounds d t hlt hny).2.1
  · have hb : posBit y = true := by
      unfold posBit; simp [hgt]
    rw [hb, newmanInd]
    simp only [↓reduceIte]
    have hy : y < (2 : ℤ) ^ d := by rw [abs_of_pos hgt] at hyd; exact hyd
    exact (newmanInd_pos_bounds d t hgt hy).2.1

/-- **Newman's rational sign approximation bound (`newmanSignRat_approx_nine`):** for every nonzero
integer `y` with `|y| < 2 ^ d`, `|R_{d, t}(y) - sign(y)| ≤ 2 / (9 ^ t + 1)`. -/
theorem newmanSignRat_approx_nine (d t : Nat) {y : ℤ} (hne : y ≠ 0) (hyd : |y| < (2 : ℤ) ^ d) :
    |newmanSignRat d t y - signRat y| ≤ 2 / ((9 : ℚ) ^ t + 1) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hny : -y < (2 : ℤ) ^ d := by rw [abs_of_neg hlt] at hyd; exact hyd
    have hbd := (newmanInd_neg_bounds d t hlt hny).1
    have hsign : signRat y = -1 := by
      unfold signRat
      simp [not_lt.mpr (le_of_lt hlt), hlt]
    rw [hsign]
    have hdiff : newmanSignRat d t y - (-1) = 2 * newmanInd1 d t y := by
      unfold newmanInd1; ring
    have h2 : 2 * (1 / ((9 : ℚ) ^ t + 1)) = 2 / ((9 : ℚ) ^ t + 1) := by ring
    rw [hdiff, abs_of_nonneg (by linarith [hbd.1])]
    linarith [hbd.2]
  · have hy : y < (2 : ℤ) ^ d := by rw [abs_of_pos hgt] at hyd; exact hyd
    have hbd := (newmanInd_pos_bounds d t hgt hy).1
    have hsign : signRat y = 1 := by
      unfold signRat
      simp [hgt]
    rw [hsign]
    have hdiff : newmanSignRat d t y - 1 = -(2 * newmanInd0 d t y) := by
      unfold newmanInd0; ring
    have h2 : 2 * (1 / ((9 : ℚ) ^ t + 1)) = 2 / ((9 : ℚ) ^ t + 1) := by ring
    rw [hdiff, abs_neg, abs_of_nonneg (by linarith [hbd.1])]
    linarith [hbd.2]

/-- **Classic `2 / (3 ^ t - 1)` sign approximation bound (`newmanSignRat_approx_three`):** for
`1 ≤ t` and every nonzero `y` with `|y| < 2 ^ d`, `|R_{d, t}(y) - sign(y)| ≤ 2 / (3 ^ t - 1)`. -/
theorem newmanSignRat_approx_three (d t : Nat) {y : ℤ} (ht : 1 ≤ t)
    (hne : y ≠ 0) (hyd : |y| < (2 : ℤ) ^ d) :
    |newmanSignRat d t y - signRat y| ≤ 2 / ((3 : ℚ) ^ t - 1) := by
  refine le_trans (newmanSignRat_approx_nine d t hne hyd) ?_
  have h3_gt1 : (1 : ℚ) < (3 : ℚ) ^ t := by
    have h3 : (3 : ℚ) ≤ (3 : ℚ) ^ t := by
      calc (3 : ℚ) = (3 : ℚ) ^ 1 := (pow_one 3).symm
        _ ≤ (3 : ℚ) ^ t := pow_le_pow_right₀ (by norm_num) ht
    linarith
  have h3_le_9 : (3 : ℚ) ^ t ≤ (9 : ℚ) ^ t :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) t
  have hden_pos : (0 : ℚ) < (3 : ℚ) ^ t - 1 := by linarith
  have hden_le : (3 : ℚ) ^ t - 1 ≤ (9 : ℚ) ^ t + 1 := by linarith
  exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le

/-! ### `GapFunc` Compilation of Newman Indicators -/

/-- `GapFunc` realizing the base Newman product `∏_{j < d} (g(x) + 2 ^ j)`. -/
def GapFunc.newmanFactor {α : Type} (d : Nat) (g : GapFunc α) : GapFunc α :=
  GapFunc.finProd fun j : Fin d => g.add (GapFunc.pow2 j.val)

/-- `g.newmanFactor d` evaluates to `(newmanBasePoly d).eval (g.eval x)`. -/
@[simp] theorem GapFunc.eval_newmanFactor {α : Type} (d : Nat) (g : GapFunc α) (x : α) :
    (g.newmanFactor d).eval x = (newmanBasePoly d).eval (g.eval x) := by
  simp [GapFunc.newmanFactor, newmanBasePoly_eval]

/-- Exact bit-length of `g.newmanFactor d`. -/
theorem GapFunc.bits_newmanFactor {α : Type} (d : Nat) (g : GapFunc α) :
    (g.newmanFactor d).bits = ∑ j : Fin d, (max g.bits j.val + 1) := by
  simp [GapFunc.newmanFactor]

/-- Upper bound `(g.newmanFactor d).bits ≤ d * (max g.bits d + 1)`. -/
theorem GapFunc.bits_newmanFactor_le {α : Type} (d : Nat) (g : GapFunc α) :
    (g.newmanFactor d).bits ≤ d * (max g.bits d + 1) := by
  rw [GapFunc.bits_newmanFactor]
  calc ∑ j : Fin d, (max g.bits j.val + 1)
        ≤ ∑ _j : Fin d, (max g.bits d + 1) := Finset.sum_le_sum fun j _ => by
          have hj : j.val ≤ d := Nat.le_of_lt j.isLt
          omega
    _ = d * (max g.bits d + 1) := by simp

/-- `GapFunc` realizing `Q_{d, t}(g(x)) = (∏_{j < d} (g(x) + 2 ^ j)) ^ (2 * t)`. -/
def GapFunc.newmanSq {α : Type} (d t : Nat) (g : GapFunc α) : GapFunc α :=
  (g.newmanFactor d).pow (2 * t)

/-- `g.newmanSq d t` evaluates to `(newmanSqPoly d t).eval (g.eval x)`. -/
@[simp] theorem GapFunc.eval_newmanSq {α : Type} (d t : Nat) (g : GapFunc α) (x : α) :
    (g.newmanSq d t).eval x = (newmanSqPoly d t).eval (g.eval x) := by
  simp [GapFunc.newmanSq, newmanSqPoly_eval]

/-- Exact bit-length of `g.newmanSq d t`. -/
theorem GapFunc.bits_newmanSq {α : Type} (d t : Nat) (g : GapFunc α) :
    (g.newmanSq d t).bits = 2 * t * ∑ j : Fin d, (max g.bits j.val + 1) := by
  simp [GapFunc.newmanSq, GapFunc.bits_newmanFactor]

/-- Upper bound `(g.newmanSq d t).bits ≤ 2 * t * d * (max g.bits d + 1)`. -/
theorem GapFunc.bits_newmanSq_le {α : Type} (d t : Nat) (g : GapFunc α) :
    (g.newmanSq d t).bits ≤ 2 * t * d * (max g.bits d + 1) := by
  unfold GapFunc.newmanSq
  rw [GapFunc.bits_pow]
  calc 2 * t * (g.newmanFactor d).bits
        ≤ 2 * t * (d * (max g.bits d + 1)) :=
          Nat.mul_le_mul_left (2 * t) (g.bits_newmanFactor_le d)
    _ = 2 * t * d * (max g.bits d + 1) := by ring

/-- Single-query cleared indicator numerator `Q_{d, t}(if b then g else -g)` as a `GapFunc`.
Its bit-length is completely independent of the Boolean bit `b`. -/
def GapFunc.newmanIndNum {α : Type} (d t : Nat) (g : GapFunc α) (b : Bool) : GapFunc α :=
  GapFunc.newmanSq d t (if b then g else g.neg)

/-- `g.newmanIndNum d t b` evaluates to `(newmanSqPoly d t).eval (if b then g.eval x else -g.eval x)`. -/
@[simp] theorem GapFunc.eval_newmanIndNum {α : Type} (d t : Nat) (g : GapFunc α) (b : Bool) (x : α) :
    (g.newmanIndNum d t b).eval x =
      (newmanSqPoly d t).eval (if b then g.eval x else -g.eval x) := by
  cases b <;> simp [GapFunc.newmanIndNum]

/-- The bit-length of `g.newmanIndNum d t b` is independent of `b`. -/
theorem GapFunc.bits_newmanIndNum {α : Type} (d t : Nat) (g : GapFunc α) (b : Bool) :
    (g.newmanIndNum d t b).bits = 2 * t * ∑ j : Fin d, (max g.bits j.val + 1) := by
  cases b <;> simp [GapFunc.newmanIndNum, GapFunc.bits_newmanSq]

/-- Upper bound on the bit-length of `g.newmanIndNum d t b`, uniform in `b`. -/
theorem GapFunc.bits_newmanIndNum_le {α : Type} (d t : Nat) (g : GapFunc α) (b : Bool) :
    (g.newmanIndNum d t b).bits ≤ 2 * t * d * (max g.bits d + 1) := by
  cases b
  · simpa [GapFunc.newmanIndNum, GapFunc.bits_neg] using GapFunc.bits_newmanSq_le d t g.neg
  · simpa [GapFunc.newmanIndNum] using GapFunc.bits_newmanSq_le d t g

/-- `m`-query cleared vector-indicator numerator
`∏_{i < m} Q_{d, t}(if v i then g_i(x) else -g_i(x))` as a single `GapFunc`. -/
def GapFunc.newmanVecIndNum {α : Type} {m : Nat} (d t : Nat)
    (gs : Fin m → GapFunc α) (v : Fin m → Bool) : GapFunc α :=
  GapFunc.finProd fun i : Fin m => (gs i).newmanIndNum d t (v i)

/-- `newmanVecIndNum` evaluates to the product of the `m` Newman squared-polynomial numerators. -/
@[simp] theorem GapFunc.eval_newmanVecIndNum {α : Type} {m : Nat} (d t : Nat)
    (gs : Fin m → GapFunc α) (v : Fin m → Bool) (x : α) :
    (GapFunc.newmanVecIndNum d t gs v).eval x =
      ∏ i : Fin m, (newmanSqPoly d t).eval (if v i then (gs i).eval x else -(gs i).eval x) := by
  simp [GapFunc.newmanVecIndNum]

/-- The bit-length of `newmanVecIndNum d t gs v` is independent of `v : Fin m → Bool`. -/
theorem GapFunc.bits_newmanVecIndNum {α : Type} {m : Nat} (d t : Nat)
    (gs : Fin m → GapFunc α) (v : Fin m → Bool) :
    (GapFunc.newmanVecIndNum d t gs v).bits =
      ∑ i : Fin m, 2 * t * ∑ j : Fin d, (max (gs i).bits j.val + 1) := by
  simp [GapFunc.newmanVecIndNum, GapFunc.bits_newmanIndNum]

/-- Uniform bit-length upper bound on `newmanVecIndNum d t gs v` when every query has
`(gs i).bits ≤ b`. -/
theorem GapFunc.bits_newmanVecIndNum_le {α : Type} {m : Nat} (b d t : Nat)
    (gs : Fin m → GapFunc α) (hb : ∀ i, (gs i).bits ≤ b) (v : Fin m → Bool) :
    (GapFunc.newmanVecIndNum d t gs v).bits ≤ 2 * m * t * d * (max b d + 1) := by
  have hle : (GapFunc.newmanVecIndNum d t gs v).bits ≤ m * (2 * t * d * (max b d + 1)) := by
    refine GapFunc.bits_finProd_le (2 * t * d * (max b d + 1)) _ fun i => ?_
    refine le_trans ((gs i).bits_newmanIndNum_le d t (v i)) ?_
    have hi : (gs i).bits ≤ b := hb i
    have hmax : max (gs i).bits d + 1 ≤ max b d + 1 := by omega
    exact Nat.mul_le_mul_left (2 * t * d) hmax
  linarith

end Newman

end PNP.FR96GapPCertificateCore
