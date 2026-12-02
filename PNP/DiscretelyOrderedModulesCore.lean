/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedDepthFregeAndInterpolation
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Discretely Ordered Modules (`DOM`) and Semantic Soundness of Cutting Planes

This module formalizes the first-order model theory of **Discretely Ordered Modules** (`DOM` /
`DOM_R`) over a discretely ordered ring `R`, following Jan Krajíček, *Discretely Ordered Modules
as a First-Order Extension of the Cutting Planes Proof System*, *The Journal of Symbolic Logic*
63(4):1582–1596, 1998, together with John C. Shepherdson's (1964) non-standard polynomial model
construction:

1. **Discretely Ordered Rings and Modules (`Section 1`):**
   - `DiscretelyOrderedRing`: commutative linearly ordered ring with `0 < 1` and discreteness
     `∀ r > 0, 1 ≤ r`, equipped with the canonical strictly order-preserving integer homomorphism
     `DiscretelyOrderedRing.ofInt`.
   - `DOMModule R M`: Krajíček's first-order structure of a discretely ordered `R`-module
     `(M, +, 0, -, ≤, 1_M, •)` with least positive element `1_M > 0` (`∀ x > 0, 1_M ≤ x`) and
     scalar Chvátal–Gomory floor-division axioms
     `∀ x ∈ M, ∀ d ∈ R, 0 < d → ∃ q ∈ M, d • q ≤ x < d • (q + 1_M)`.
   - Proves positive-scalar strict monotonicity (`DOMModule.smul_lt_smul_of_pos_left`),
     cancellation, Boolean interval discreteness (`dom_zero_or_one`:
     `0 ≤ x ≤ 1_M ↔ x = 0 ∨ x = 1_M`), uniqueness of division quotients and remainders
     (`dom_quot_unique`, `dom_div_rem`), general module-valued Chvátal–Gomory rounding
     (`dom_general_cg_rounding`), and integer ceiling-division soundness (`dom_ceilDiv_sound`).

2. **Standard Model `ℤ` (`Section 2`):**
   - Instantiates `intDOMRing : DiscretelyOrderedRing Int` and
     `int_isDOM : DOMModule intDOMRing Int`, together with `int_has_sqrt` (every non-negative
     integer has an integer square root).

3. **Explicit Non-Standard Shepherdson Polynomial Model `ℤ + t · ℚ[t]` (`Section 3`):**
   - Constructs `ShepherdsonPoly` representing `ℤ + t · ℚ[t]` with lexicographic
     leading-coefficient order, proves it is a non-standard `DOMModule intDOMRing`
     (`shepherdsonPoly_isDOM`), and equips it with polynomial multiplication
     (`ShepherdsonPoly.mul`).
   - Proves that the indeterminate `t = ShepherdsonPoly.indet` is strictly above every standard
     integer (`shepherdson_t_infinite`), is divisible by every positive integer `d > 0`
     (`shepherdson_t_all_divisible`) and every power `2 ^ k` (`shepherdson_t_two_pow_divisible`),
     and fails the first-order integer square-root sentence (`shepherdson_no_sqrt_t`).

4. **Exact Semantic Soundness of Cutting Planes in Every `DOM` (`Section 4`):**
   - Evaluates any `CPLineq n` in any `DOMModule R M` (`cpLineqEvalDOM`), establishes exact
     soundness of `add`, `scale`, `div`, and contradiction detection on arbitrary module elements
     `ρ : Fin n → M`, proves the bijection between Boolean assignments and `[0, 1_M]`-valued
     module assignments (`dom_boolAssign_equiv`), and proves `cp_sound_in_every_dom`: every
     Cutting Planes refutation `π : CPProof cnf` is sound across all discretely ordered modules
     over all discretely ordered rings.

## References

- Jan Krajíček, *Discretely Ordered Modules as a First-Order Extension of the Cutting Planes Proof
  System*, J. Symbolic Logic 63(4):1582–1596, 1998 (`doi:10.2307/2586668`).
- Pavel Pudlák, *Lower Bounds for Resolution and Cutting Plane Proofs and Monotone Computations*,
  J. Symbolic Logic 62(3):981–998, 1997.
- John C. Shepherdson, *A Non-Standard Model for a Free Variable Fragment of Number Theory*,
  Bull. Acad. Polon. Sci. 12:79–86, 1964.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DiscretelyOrderedModulesCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_congr intSum_add
  intSum_const intSum_comm)

/-! ## Section 1: Discretely Ordered Rings and Krajíček's `DOM_R` Axioms -/

/-- A commutative linearly ordered ring with least positive element `1 > 0` (`∀ r > 0, 1 ≤ r`). -/
structure DiscretelyOrderedRing (α : Type*) where
  -- Additive identity `0`.
  zero : α
  -- Multiplicative identity `1`.
  one : α
  -- Ring addition.
  add : α → α → α
  -- Additive inverse.
  neg : α → α
  -- Ring multiplication.
  mul : α → α → α
  -- Total order relation `≤`.
  le : α → α → Prop
  -- Associativity of addition.
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  -- Commutativity of addition.
  add_comm : ∀ a b, add a b = add b a
  -- Left additive identity.
  zero_add : ∀ a, add zero a = a
  -- Right additive inverse.
  add_neg_cancel : ∀ a, add a (neg a) = zero
  -- Associativity of multiplication.
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  -- Commutativity of multiplication.
  mul_comm : ∀ a b, mul a b = mul b a
  -- Left multiplicative identity.
  one_mul : ∀ a, mul one a = a
  -- Left distributivity of multiplication over addition.
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  -- Reflexivity of `≤`.
  le_refl : ∀ a, le a a
  -- Transitivity of `≤`.
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  -- Antisymmetry of `≤`.
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  -- Totality of `≤`.
  le_total : ∀ a b, le a b ∨ le b a
  -- Translation invariance of `≤`.
  add_le_add_left : ∀ {a b}, le a b → ∀ c, le (add c a) (add c b)
  -- Closure of non-negative elements under multiplication.
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  -- `0 < 1`: `0 ≤ 1` and `0 ≠ 1`.
  zero_lt_one : le zero one ∧ zero ≠ one
  -- Discreteness: `1` is the least strictly positive element of the ring.
  discrete : ∀ r, (le zero r ∧ zero ≠ r) → le one r

namespace DiscretelyOrderedRing

variable {α : Type*} (R : DiscretelyOrderedRing α)

/-- Strict order `a < b` in a `DiscretelyOrderedRing`. -/
def lt (a b : α) : Prop := R.le a b ∧ a ≠ b

/-- Subtraction `a - b := a + (-b)` in a `DiscretelyOrderedRing`. -/
def sub (a b : α) : α := R.add a (R.neg b)

/-- Right additive identity `a + 0 = a`. -/
theorem add_zero (a : α) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

/-- Left additive inverse `(-a) + a = 0`. -/
theorem neg_add_cancel (a : α) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg_cancel]

/-- Right multiplicative identity `a * 1 = a`. -/
theorem mul_one (a : α) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

/-- Right distributivity `(a + b) * c = a * c + b * c`. -/
theorem right_distrib (a b c : α) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

/-- Left additive cancellation `c + a = c + b → a = b`. -/
theorem add_left_cancel {a b c : α} (h : R.add c a = R.add c b) : a = b := by
  have h1 := congrArg (R.add (R.neg c)) h
  simp only [← R.add_assoc, R.neg_add_cancel, R.zero_add] at h1
  exact h1

/-- Negation of `0` is `0`. -/
theorem neg_zero : R.neg R.zero = R.zero := by
  apply R.add_left_cancel (c := R.zero)
  rw [R.add_neg_cancel, R.zero_add]

/-- Double negation `-(-a) = a`. -/
theorem neg_neg (a : α) : R.neg (R.neg a) = a := by
  apply R.add_left_cancel (c := R.neg a)
  rw [R.add_neg_cancel, R.neg_add_cancel]

/-- Negation distributes over addition `-(a + b) = (-a) + (-b)`. -/
theorem neg_add (a b : α) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply R.add_left_cancel (c := R.add a b)
  rw [R.add_neg_cancel]
  symm
  calc
    R.add (R.add a b) (R.add (R.neg a) (R.neg b))
        = R.add a (R.add b (R.add (R.neg a) (R.neg b))) := R.add_assoc _ _ _
    _ = R.add a (R.add (R.neg a) (R.add b (R.neg b))) := by
        rw [← R.add_assoc b, R.add_comm b (R.neg a), R.add_assoc]
    _ = R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := (R.add_assoc _ _ _).symm
    _ = R.zero := by rw [R.add_neg_cancel, R.add_neg_cancel, R.zero_add]

/-- Multiplication by `0` on the right vanishes. -/
theorem mul_zero (a : α) : R.mul a R.zero = R.zero := by
  apply R.add_left_cancel (c := R.mul a R.zero)
  rw [← R.left_distrib, R.zero_add, R.add_zero]

/-- Multiplication by `0` on the left vanishes. -/
theorem zero_mul (a : α) : R.mul R.zero a = R.zero := by
  rw [R.mul_comm, R.mul_zero]

/-- Right negation pulls out of multiplication `a * (-b) = -(a * b)`. -/
theorem mul_neg (a b : α) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  apply R.add_left_cancel (c := R.mul a b)
  rw [← R.left_distrib, R.add_neg_cancel, R.mul_zero, R.add_neg_cancel]

/-- Left negation pulls out of multiplication `(-a) * b = -(a * b)`. -/
theorem neg_mul (a b : α) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, R.mul_neg, R.mul_comm]

/-- Right translation invariance of `≤`. -/
theorem add_le_add_right {a b : α} (h : R.le a b) (c : α) : R.le (R.add a c) (R.add b c) := by
  rw [R.add_comm a c, R.add_comm b c]
  exact R.add_le_add_left h c

/-- Monotonicity of addition in both arguments. -/
theorem add_le_add {a b c d : α} (h1 : R.le a b) (h2 : R.le c d) :
    R.le (R.add a c) (R.add b d) :=
  R.le_trans (R.add_le_add_right h1 c) (R.add_le_add_left h2 b)

/-- Strict transitivity `a ≤ b → b < c → a < c`. -/
theorem lt_of_le_of_lt {a b c : α} (h1 : R.le a b) (h2 : R.lt b c) : R.lt a c :=
  ⟨R.le_trans h1 h2.1, fun h => h2.2 (R.le_antisymm h2.1 (h ▸ h1))⟩

/-- Strict transitivity `a < b → b ≤ c → a < c`. -/
theorem lt_of_lt_of_le {a b c : α} (h1 : R.lt a b) (h2 : R.le b c) : R.lt a c :=
  ⟨R.le_trans h1.1 h2, fun h => h1.2 (R.le_antisymm h1.1 (h ▸ h2))⟩

/-- `0 ≤ b - a` iff `a ≤ b`. -/
theorem sub_nonneg_iff (a b : α) : R.le R.zero (R.sub b a) ↔ R.le a b := by
  constructor
  · intro h
    have h1 := R.add_le_add_right h a
    rw [R.zero_add, sub, R.add_assoc, R.neg_add_cancel, R.add_zero] at h1
    exact h1
  · intro h
    have h1 := R.add_le_add_right h (R.neg a)
    rw [R.add_neg_cancel] at h1
    exact h1

/-- Canonical natural-number embedding `ofNat : Nat → α`. -/
def ofNat : Nat → α
  | 0 => R.zero
  | n + 1 => R.add (ofNat n) R.one

/-- `ofNat 0 = 0`. -/
@[simp] theorem ofNat_zero : R.ofNat 0 = R.zero := rfl

/-- `ofNat (n + 1) = ofNat n + 1`. -/
@[simp] theorem ofNat_succ (n : Nat) : R.ofNat (n + 1) = R.add (R.ofNat n) R.one := rfl

/-- `ofNat` preserves addition. -/
theorem ofNat_add (m n : Nat) : R.ofNat (m + n) = R.add (R.ofNat m) (R.ofNat n) := by
  induction n with
  | zero => simp [R.add_zero]
  | succ n ih =>
      rw [Nat.add_succ, ofNat_succ, ih, ofNat_succ, R.add_assoc]

/-- `ofNat` preserves multiplication. -/
theorem ofNat_mul (m n : Nat) : R.ofNat (m * n) = R.mul (R.ofNat m) (R.ofNat n) := by
  induction n with
  | zero => simp [R.mul_zero]
  | succ n ih =>
      rw [Nat.mul_succ, R.ofNat_add, ih, ofNat_succ, R.left_distrib, R.mul_one]

/-- Every `ofNat n` is non-negative. -/
theorem ofNat_nonneg (n : Nat) : R.le R.zero (R.ofNat n) := by
  induction n with
  | zero => exact R.le_refl R.zero
  | succ n ih =>
      rw [ofNat_succ]
      have h1 := R.add_le_add ih R.zero_lt_one.1
      rw [R.zero_add] at h1
      exact h1

/-- Every positive natural embeds to a strictly positive ring element. -/
theorem ofNat_pos {n : Nat} (hn : 0 < n) : R.lt R.zero (R.ofNat n) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
      rw [ofNat_succ]
      have hk := R.ofNat_nonneg k
      have h1 : R.le R.one (R.add (R.ofNat k) R.one) := by
        simpa [R.zero_add] using R.add_le_add_right hk R.one
      exact R.lt_of_lt_of_le R.zero_lt_one h1

/-- Canonical integer ring homomorphism `ofInt : Int → α`. -/
def ofInt : Int → α
  | Int.ofNat n => R.ofNat n
  | Int.negSucc n => R.neg (R.ofNat (n + 1))

/-- `ofInt 0 = 0`. -/
@[simp] theorem ofInt_zero : R.ofInt 0 = R.zero := rfl

/-- `ofInt 1 = 1`. -/
@[simp] theorem ofInt_one : R.ofInt 1 = R.one := by
  change R.ofNat 1 = R.one
  rw [ofNat_succ, ofNat_zero, R.zero_add]

/-- `ofInt (-z) = -(ofInt z)`. -/
theorem ofInt_neg (z : Int) : R.ofInt (-z) = R.neg (R.ofInt z) := by
  cases z with
  | ofNat n =>
      cases n with
      | zero => exact R.neg_zero.symm
      | succ k => rfl
  | negSucc k =>
      change R.ofNat (k + 1) = R.neg (R.neg (R.ofNat (k + 1)))
      exact (R.neg_neg _).symm

/-- `ofInt (a + b) = ofInt a + ofInt b`. -/
theorem ofInt_add (a b : Int) : R.ofInt (a + b) = R.add (R.ofInt a) (R.ofInt b) := by
  have hsub : ∀ m n : Nat,
      R.ofInt ((m : Int) - (n : Int)) = R.add (R.ofNat m) (R.neg (R.ofNat n)) := by
    intro m n
    by_cases h : n ≤ m
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have heq : ((n + k : Nat) : Int) - (n : Int) = (k : Int) := by omega
      rw [heq]
      change R.ofNat k = R.add (R.ofNat (n + k)) (R.neg (R.ofNat n))
      rw [R.ofNat_add, R.add_comm (R.ofNat n), R.add_assoc, R.add_neg_cancel, R.add_zero]
    · have hlt : m < n := Nat.lt_of_not_ge h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have heq : (m : Int) - ((m + 1 + k : Nat) : Int) = Int.negSucc k := by omega
      rw [heq]
      change R.neg (R.ofNat (k + 1)) = R.add (R.ofNat m) (R.neg (R.ofNat (m + 1 + k)))
      have hcomm : m + 1 + k = m + (k + 1) := by omega
      rw [hcomm, R.ofNat_add m (k + 1), R.neg_add, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change R.ofNat (m + n) = R.add (R.ofNat m) (R.ofNat n)
          exact R.ofNat_add m n
      | negSucc n =>
          have heq : Int.ofNat m + Int.negSucc n = (m : Int) - ((n + 1 : Nat) : Int) := by
            change (m : Int) + Int.negSucc n = _; omega
          rw [heq]
          exact hsub m (n + 1)
  | negSucc m =>
      cases b with
      | ofNat n =>
          have heq : Int.negSucc m + Int.ofNat n = (n : Int) - ((m + 1 : Nat) : Int) := by
            change Int.negSucc m + (n : Int) = _; omega
          rw [heq, R.add_comm]
          exact hsub n (m + 1)
      | negSucc n =>
          have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by omega
          rw [heq]
          change R.neg (R.ofNat (m + n + 1 + 1)) =
            R.add (R.neg (R.ofNat (m + 1))) (R.neg (R.ofNat (n + 1)))
          have hidx : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
          rw [hidx, R.ofNat_add, R.neg_add]

/-- `ofInt (a - b) = ofInt a - ofInt b`. -/
theorem ofInt_sub (a b : Int) : R.ofInt (a - b) = R.sub (R.ofInt a) (R.ofInt b) := by
  rw [Int.sub_eq_add_neg, R.ofInt_add, R.ofInt_neg, sub]

/-- `ofInt (a * b) = ofInt a * ofInt b`. -/
theorem ofInt_mul (a b : Int) : R.ofInt (a * b) = R.mul (R.ofInt a) (R.ofInt b) := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat n =>
          change R.ofNat (m * n) = R.mul (R.ofNat m) (R.ofNat n)
          exact R.ofNat_mul m n
      | negSucc n =>
          have heq : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
            change (m : Int) * (-((n + 1 : Nat) : Int)) = -((m * (n + 1) : Nat) : Int)
            push_cast; ring
          rw [heq, R.ofInt_neg]
          change R.neg (R.ofNat (m * (n + 1))) = R.mul (R.ofNat m) (R.neg (R.ofNat (n + 1)))
          rw [R.ofNat_mul, R.mul_neg]
  | negSucc m =>
      cases b with
      | ofNat n =>
          have heq : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
            change (-((m + 1 : Nat) : Int)) * (n : Int) = -(((m + 1) * n : Nat) : Int)
            push_cast; ring
          rw [heq, R.ofInt_neg]
          change R.neg (R.ofNat ((m + 1) * n)) = R.mul (R.neg (R.ofNat (m + 1))) (R.ofNat n)
          rw [R.ofNat_mul, R.neg_mul]
      | negSucc n =>
          have heq : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
            change (-((m + 1 : Nat) : Int)) * (-((n + 1 : Nat) : Int)) =
              (((m + 1) * (n + 1) : Nat) : Int)
            push_cast; ring
          rw [heq]
          change R.ofNat ((m + 1) * (n + 1)) =
            R.mul (R.neg (R.ofNat (m + 1))) (R.neg (R.ofNat (n + 1)))
          rw [R.ofNat_mul, R.neg_mul, R.mul_neg, R.neg_neg]

/-- `ofInt` preserves non-negativity. -/
theorem ofInt_nonneg {z : Int} (hz : 0 ≤ z) : R.le R.zero (R.ofInt z) := by
  cases z with
  | ofNat n => exact R.ofNat_nonneg n
  | negSucc n => omega

/-- `ofInt` preserves strict positivity. -/
theorem ofInt_pos {z : Int} (hz : 0 < z) : R.lt R.zero (R.ofInt z) := by
  cases z with
  | ofNat n =>
      have hn : 0 < n := by change 0 < (n : Int) at hz; omega
      exact R.ofNat_pos hn
  | negSucc n => omega

/-- `ofInt` is monotone (`a ≤ b → ofInt a ≤ ofInt b`). -/
theorem ofInt_mono {a b : Int} (hab : a ≤ b) : R.le (R.ofInt a) (R.ofInt b) := by
  rw [← R.sub_nonneg_iff, ← R.ofInt_sub]
  exact R.ofInt_nonneg (by omega)

end DiscretelyOrderedRing

/-- **Krajíček (1998) Discretely Ordered `R`-Module (`DOM_R`)**:
an ordered `R`-module `(M, +, 0, -, ≤, 1_M, •)` over a discretely ordered ring `R` with least
positive element `1_M > 0` (`discrete`) and scalar Chvátal–Gomory floor-division (`div_axiom`). -/
structure DOMModule {α : Type*} (R : DiscretelyOrderedRing α) (M : Type*) where
  -- Module additive identity `0`.
  zero : M
  -- Distinguished least positive element `1_M`.
  one : M
  -- Module addition.
  add : M → M → M
  -- Module additive inverse.
  neg : M → M
  -- Scalar multiplication `r • x` by elements `r ∈ R`.
  smul : α → M → M
  -- Total order relation `≤` on `M`.
  le : M → M → Prop
  -- Associativity of addition.
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  -- Commutativity of addition.
  add_comm : ∀ x y, add x y = add y x
  -- Left additive identity.
  zero_add : ∀ x, add zero x = x
  -- Right additive inverse.
  add_neg_cancel : ∀ x, add x (neg x) = zero
  -- Reflexivity of `≤`.
  le_refl : ∀ x, le x x
  -- Transitivity of `≤`.
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  -- Antisymmetry of `≤`.
  le_antisymm : ∀ {x y}, le x y → le y x → x = y
  -- Totality of `≤`.
  le_total : ∀ x y, le x y ∨ le y x
  -- Translation invariance of `≤`.
  add_le_add_left : ∀ {x y}, le x y → ∀ z, le (add z x) (add z y)
  -- Scalar distributivity over module addition.
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  -- Ring-addition distributivity over scalar multiplication.
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  -- Associativity of scalar multiplication.
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  -- Unitality of scalar multiplication `1 • x = x`.
  one_smul : ∀ x, smul R.one x = x
  -- Order compatibility: non-negative scalars preserve non-negative module elements.
  smul_nonneg : ∀ {r x}, R.le R.zero r → le zero x → le zero (smul r x)
  -- `0 < 1_M`: `0 ≤ 1_M` and `0 ≠ 1_M`.
  zero_lt_one : le zero one ∧ zero ≠ one
  -- Discreteness axiom: `1_M` is the least strictly positive element of `M`.
  discrete : ∀ x, (le zero x ∧ zero ≠ x) → le one x
  -- Scalar floor-division / Chvátal–Gomory axiom: for every `x ∈ M` and positive scalar
  -- `d ∈ R`, there exists `q ∈ M` with `d • q ≤ x < d • (q + 1_M)`.
  div_axiom : ∀ (x : M) (d : α), R.lt R.zero d →
    ∃ q : M, le (smul d q) x ∧ (le x (smul d (add q one)) ∧ x ≠ smul d (add q one))

namespace DOMModule

variable {α M : Type*} {R : DiscretelyOrderedRing α} (D : DOMModule R M)

/-- Strict order `x < y` in a `DOMModule`. -/
def lt (x y : M) : Prop := D.le x y ∧ x ≠ y

/-- Subtraction `x - y := x + (-y)` in a `DOMModule`. -/
def sub (x y : M) : M := D.add x (D.neg y)

/-- Right additive identity `x + 0 = x`. -/
theorem add_zero (x : M) : D.add x D.zero = x := by
  rw [D.add_comm, D.zero_add]

/-- Left additive inverse `(-x) + x = 0`. -/
theorem neg_add_cancel (x : M) : D.add (D.neg x) x = D.zero := by
  rw [D.add_comm, D.add_neg_cancel]

/-- Left additive cancellation `z + x = z + y → x = y`. -/
theorem add_left_cancel {x y z : M} (h : D.add z x = D.add z y) : x = y := by
  have h1 := congrArg (D.add (D.neg z)) h
  simp only [← D.add_assoc, D.neg_add_cancel, D.zero_add] at h1
  exact h1

/-- Negation of `0` is `0`. -/
theorem neg_zero : D.neg D.zero = D.zero := by
  apply D.add_left_cancel (z := D.zero)
  rw [D.add_neg_cancel, D.zero_add]

/-- Double negation `-(-x) = x`. -/
theorem neg_neg (x : M) : D.neg (D.neg x) = x := by
  apply D.add_left_cancel (z := D.neg x)
  rw [D.add_neg_cancel, D.neg_add_cancel]

/-- Negation distributes over addition. -/
theorem neg_add (x y : M) : D.neg (D.add x y) = D.add (D.neg x) (D.neg y) := by
  apply D.add_left_cancel (z := D.add x y)
  rw [D.add_neg_cancel]
  symm
  calc
    D.add (D.add x y) (D.add (D.neg x) (D.neg y))
        = D.add x (D.add y (D.add (D.neg x) (D.neg y))) := D.add_assoc _ _ _
    _ = D.add x (D.add (D.neg x) (D.add y (D.neg y))) := by
        rw [← D.add_assoc y, D.add_comm y (D.neg x), D.add_assoc]
    _ = D.add (D.add x (D.neg x)) (D.add y (D.neg y)) := (D.add_assoc _ _ _).symm
    _ = D.zero := by rw [D.add_neg_cancel, D.add_neg_cancel, D.zero_add]

/-- Scalar multiplication by `0` vanishes. -/
theorem zero_smul (x : M) : D.smul R.zero x = D.zero := by
  apply D.add_left_cancel (z := D.smul R.zero x)
  rw [← D.add_smul, R.zero_add, D.add_zero]

/-- Scalar multiplication of `0` vanishes. -/
theorem smul_zero (r : α) : D.smul r D.zero = D.zero := by
  apply D.add_left_cancel (z := D.smul r D.zero)
  rw [← D.smul_add, D.zero_add, D.add_zero]

/-- Negation pulls out of scalar multiplication on the left. -/
theorem neg_smul (r : α) (x : M) : D.smul (R.neg r) x = D.neg (D.smul r x) := by
  apply D.add_left_cancel (z := D.smul r x)
  rw [← D.add_smul, R.add_neg_cancel, D.zero_smul, D.add_neg_cancel]

/-- Negation pulls out of scalar multiplication on the right. -/
theorem smul_neg (r : α) (x : M) : D.smul r (D.neg x) = D.neg (D.smul r x) := by
  apply D.add_left_cancel (z := D.smul r x)
  rw [← D.smul_add, D.add_neg_cancel, D.smul_zero, D.add_neg_cancel]

/-- Scalar multiplication distributes over subtraction in the module. -/
theorem smul_sub (r : α) (x y : M) : D.smul r (D.sub x y) = D.sub (D.smul r x) (D.smul r y) := by
  rw [sub, D.smul_add, D.smul_neg, sub]

/-- Scalar multiplication distributes over ring subtraction. -/
theorem sub_smul (r s : α) (x : M) : D.smul (R.sub r s) x = D.sub (D.smul r x) (D.smul s x) := by
  rw [DiscretelyOrderedRing.sub, D.add_smul, D.neg_smul, sub]

/-- Right translation invariance of `≤`. -/
theorem add_le_add_right {x y : M} (h : D.le x y) (z : M) : D.le (D.add x z) (D.add y z) := by
  rw [D.add_comm x z, D.add_comm y z]
  exact D.add_le_add_left h z

/-- Monotonicity of addition in both arguments. -/
theorem add_le_add {x₁ y₁ x₂ y₂ : M} (h1 : D.le x₁ y₁) (h2 : D.le x₂ y₂) :
    D.le (D.add x₁ x₂) (D.add y₁ y₂) :=
  D.le_trans (D.add_le_add_right h1 x₂) (D.add_le_add_left h2 y₁)

/-- Strict inequality implies non-strict inequality. -/
theorem le_of_lt {x y : M} (h : D.lt x y) : D.le x y := h.1

/-- Irreflexivity of `<`. -/
theorem lt_irrefl (x : M) : ¬ D.lt x x := fun h => h.2 rfl

/-- Strict transitivity `x ≤ y → y < z → x < z`. -/
theorem lt_of_le_of_lt {x y z : M} (h1 : D.le x y) (h2 : D.lt y z) : D.lt x z :=
  ⟨D.le_trans h1 h2.1, fun h => h2.2 (D.le_antisymm h2.1 (h ▸ h1))⟩

/-- Strict transitivity `x < y → y ≤ z → x < z`. -/
theorem lt_of_lt_of_le {x y z : M} (h1 : D.lt x y) (h2 : D.le y z) : D.lt x z :=
  ⟨D.le_trans h1.1 h2, fun h => h1.2 (D.le_antisymm h1.1 (h ▸ h2))⟩

/-- Strict transitivity `x < y → y < z → x < z`. -/
theorem lt_trans {x y z : M} (h1 : D.lt x y) (h2 : D.lt y z) : D.lt x z :=
  D.lt_of_lt_of_le h1 h2.1

/-- `x < y` implies `¬ (y ≤ x)`. -/
theorem not_le_of_lt {x y : M} (h : D.lt x y) : ¬ D.le y x :=
  fun hyx => h.2 (D.le_antisymm h.1 hyx)

/-- `¬ (y ≤ x)` implies `x < y`. -/
theorem lt_of_not_le {x y : M} (h : ¬ D.le y x) : D.lt x y :=
  match D.le_total x y with
  | Or.inl hxy => ⟨hxy, fun heq => h (heq ▸ D.le_refl y)⟩
  | Or.inr hyx => absurd hyx h

/-- `x ≤ y` iff `0 ≤ y - x`. -/
theorem sub_nonneg_iff (x y : M) : D.le D.zero (D.sub y x) ↔ D.le x y := by
  constructor
  · intro h
    have h1 := D.add_le_add_right h x
    rw [D.zero_add, sub, D.add_assoc, D.neg_add_cancel, D.add_zero] at h1
    exact h1
  · intro h
    have h1 := D.add_le_add_right h (D.neg x)
    rw [D.add_neg_cancel] at h1
    exact h1

/-- `x < y` iff `0 < y - x`. -/
theorem sub_pos_iff (x y : M) : D.lt D.zero (D.sub y x) ↔ D.lt x y := by
  constructor
  · intro ⟨hle, hne⟩
    refine ⟨(D.sub_nonneg_iff x y).mp hle, fun heq => hne ?_⟩
    rw [heq, sub, D.add_neg_cancel]
  · intro ⟨hle, hne⟩
    refine ⟨(D.sub_nonneg_iff x y).mpr hle, fun heq => hne ?_⟩
    have h1 := congrArg (fun z => D.add z x) heq
    rw [D.zero_add, sub, D.add_assoc, D.neg_add_cancel, D.add_zero] at h1
    exact h1

/-- Strict translation invariance `x < y → z + x < z + y`. -/
theorem add_lt_add_left {x y : M} (h : D.lt x y) (z : M) : D.lt (D.add z x) (D.add z y) :=
  ⟨D.add_le_add_left h.1 z, fun heq => h.2 (D.add_left_cancel heq)⟩

/-- Strict translation invariance on the right `x < y → x + z < y + z`. -/
theorem add_lt_add_right {x y : M} (h : D.lt x y) (z : M) : D.lt (D.add x z) (D.add y z) := by
  rw [D.add_comm x z, D.add_comm y z]
  exact D.add_lt_add_left h z

/-- Discreteness step: `x < y → x + 1_M ≤ y`. -/
theorem discrete_step {x y : M} (h : D.lt x y) : D.le (D.add x D.one) y := by
  have hpos : D.lt D.zero (D.sub y x) := (D.sub_pos_iff x y).mpr h
  have h1 : D.le D.one (D.sub y x) := D.discrete _ hpos
  have h2 := D.add_le_add_left h1 x
  rw [sub, D.add_comm y (D.neg x), ← D.add_assoc, D.add_neg_cancel, D.zero_add] at h2
  exact h2

/-- Non-negative scalar multiplication preserves `≤`. -/
theorem smul_le_smul_of_nonneg_left {r : α} (hr : R.le R.zero r) {x y : M} (hxy : D.le x y) :
    D.le (D.smul r x) (D.smul r y) := by
  rw [← D.sub_nonneg_iff, ← D.smul_sub]
  exact D.smul_nonneg hr ((D.sub_nonneg_iff x y).mpr hxy)

/-- Positive scalar multiplication strictly preserves `<` (using ring discreteness `1 ≤ r`). -/
theorem smul_lt_smul_of_pos_left {r : α} (hr : R.lt R.zero r) {x y : M} (hxy : D.lt x y) :
    D.lt (D.smul r x) (D.smul r y) := by
  have hr1 : R.le R.one r := R.discrete r hr
  have hrsub : R.le R.zero (R.sub r R.one) := (R.sub_nonneg_iff R.one r).mpr hr1
  have hdiff_pos : D.lt D.zero (D.sub y x) := (D.sub_pos_iff x y).mpr hxy
  have hnonneg : D.le D.zero (D.smul (R.sub r R.one) (D.sub y x)) :=
    D.smul_nonneg hrsub hdiff_pos.1
  have hdecomp : D.smul r (D.sub y x) =
      D.add (D.smul (R.sub r R.one) (D.sub y x)) (D.sub y x) := by
    have hr_eq : r = R.add (R.sub r R.one) R.one := by
      rw [DiscretelyOrderedRing.sub, R.add_assoc, R.neg_add_cancel, R.add_zero]
    conv_lhs => rw [hr_eq]
    rw [D.add_smul, D.one_smul]
  have hlt_diff : D.lt D.zero (D.smul r (D.sub y x)) := by
    rw [hdecomp]
    have hstep : D.le (D.sub y x) (D.add (D.smul (R.sub r R.one) (D.sub y x)) (D.sub y x)) := by
      simpa [D.zero_add] using D.add_le_add_right hnonneg (D.sub y x)
    exact D.lt_of_lt_of_le hdiff_pos hstep
  rw [D.smul_sub] at hlt_diff
  exact (D.sub_pos_iff _ _).mp hlt_diff

/-- Positive scalar cancellation: `0 < r → r • x ≤ r • y → x ≤ y`. -/
theorem le_of_smul_le_smul_of_pos_left {r : α} (hr : R.lt R.zero r) {x y : M}
    (h : D.le (D.smul r x) (D.smul r y)) : D.le x y := by
  by_contra hnot
  exact D.not_le_of_lt (D.smul_lt_smul_of_pos_left hr (D.lt_of_not_le hnot)) h

/-- **Boolean Discreteness Lemma (`dom_zero_or_one`):**
In EVERY discretely ordered module `M`, the closed interval `[0, 1_M]` contains only `{0, 1_M}`. -/
theorem dom_zero_or_one (x : M) :
    (D.le D.zero x ∧ D.le x D.one) ↔ (x = D.zero ∨ x = D.one) := by
  constructor
  · rintro ⟨h0, h1⟩
    by_cases hx0 : x = D.zero
    · exact Or.inl hx0
    · have hpos : D.lt D.zero x := ⟨h0, fun h => hx0 h.symm⟩
      exact Or.inr (D.le_antisymm h1 (D.discrete x hpos))
  · rintro (rfl | rfl)
    · exact ⟨D.le_refl D.zero, D.zero_lt_one.1⟩
    · exact ⟨D.zero_lt_one.1, D.le_refl D.one⟩

/-- Canonical integer embedding `ofInt z := R.ofInt z • 1_M` into any `DOMModule`. -/
def ofInt (z : Int) : M := D.smul (R.ofInt z) D.one

/-- `ofInt 0 = 0`. -/
@[simp] theorem ofInt_zero : D.ofInt 0 = D.zero := by
  simp [ofInt, D.zero_smul]

/-- `ofInt 1 = 1_M`. -/
@[simp] theorem ofInt_one : D.ofInt 1 = D.one := by
  simp [ofInt, D.one_smul]

/-- `ofInt` preserves addition. -/
theorem ofInt_add (a b : Int) : D.ofInt (a + b) = D.add (D.ofInt a) (D.ofInt b) := by
  simp [ofInt, R.ofInt_add, D.add_smul]

/-- `ofInt` preserves negation. -/
theorem ofInt_neg (a : Int) : D.ofInt (-a) = D.neg (D.ofInt a) := by
  simp [ofInt, R.ofInt_neg, D.neg_smul]

/-- `ofInt` turns integer multiplication into scalar multiplication. -/
theorem ofInt_mul (a b : Int) : D.ofInt (a * b) = D.smul (R.ofInt a) (D.ofInt b) := by
  simp [ofInt, R.ofInt_mul, D.mul_smul]

/-- `ofInt` is monotone on `ℤ`. -/
theorem ofInt_mono {a b : Int} (hab : a ≤ b) : D.le (D.ofInt a) (D.ofInt b) := by
  rw [← D.sub_nonneg_iff, sub, ← D.ofInt_neg, ← D.ofInt_add, ofInt]
  exact D.smul_nonneg (R.ofInt_nonneg (by omega)) D.zero_lt_one.1

/-- `ofInt` is strictly monotone on `ℤ`. -/
theorem ofInt_strictMono {a b : Int} (hab : a < b) : D.lt (D.ofInt a) (D.ofInt b) := by
  have h1 : D.le (D.ofInt (a + 1)) (D.ofInt b) := D.ofInt_mono (by omega)
  have hlt : D.lt (D.ofInt a) (D.ofInt (a + 1)) := by
    rw [D.ofInt_add, D.ofInt_one]
    have := D.add_lt_add_left D.zero_lt_one (D.ofInt a)
    rwa [D.add_zero] at this
  exact D.lt_of_lt_of_le hlt h1

/-- Exact order-reflection `ofInt a ≤ ofInt b ↔ a ≤ b`. -/
theorem ofInt_le_iff (a b : Int) : D.le (D.ofInt a) (D.ofInt b) ↔ a ≤ b := by
  constructor
  · intro h
    by_contra hnot
    exact D.not_le_of_lt (D.ofInt_strictMono (by omega : b < a)) h
  · exact D.ofInt_mono

/-- **Uniqueness of Scalar-Division Quotient (`dom_quot_unique`):**
If `d > 0` in `R`, any two `q₁, q₂ ∈ M` satisfying `d • q_i ≤ x < d • (q_i + 1_M)` are equal. -/
theorem dom_quot_unique {d : α} (hd : R.lt R.zero d) {x q₁ q₂ : M}
    (h1 : D.le (D.smul d q₁) x ∧ D.lt x (D.smul d (D.add q₁ D.one)))
    (h2 : D.le (D.smul d q₂) x ∧ D.lt x (D.smul d (D.add q₂ D.one))) :
    q₁ = q₂ := by
  have hle12 : D.le q₁ q₂ := by
    by_contra hnot
    have hstep : D.le (D.add q₂ D.one) q₁ := D.discrete_step (D.lt_of_not_le hnot)
    have hmul : D.le (D.smul d (D.add q₂ D.one)) (D.smul d q₁) :=
      D.smul_le_smul_of_nonneg_left hd.1 hstep
    exact D.not_le_of_lt (D.lt_of_lt_of_le h2.2 (D.le_trans hmul h1.1)) (D.le_refl x)
  have hle21 : D.le q₂ q₁ := by
    by_contra hnot
    have hstep : D.le (D.add q₁ D.one) q₂ := D.discrete_step (D.lt_of_not_le hnot)
    have hmul : D.le (D.smul d (D.add q₁ D.one)) (D.smul d q₂) :=
      D.smul_le_smul_of_nonneg_left hd.1 hstep
    exact D.not_le_of_lt (D.lt_of_lt_of_le h1.2 (D.le_trans hmul h2.1)) (D.le_refl x)
  exact D.le_antisymm hle12 hle21

/-- **Quotient-Remainder Decomposition (`dom_div_rem`):**
For every `x ∈ M` and positive `d ∈ R`, there exist unique `q, r ∈ M` such that
`x = d • q + r` and `0 ≤ r < d • 1_M`. -/
theorem dom_div_rem (x : M) {d : α} (hd : R.lt R.zero d) :
    ∃ q r : M, x = D.add (D.smul d q) r ∧ D.le D.zero r ∧ D.lt r (D.smul d D.one) := by
  obtain ⟨q, hlo, hhi⟩ := D.div_axiom x d hd
  refine ⟨q, D.sub x (D.smul d q), ?_, (D.sub_nonneg_iff _ _).mpr hlo, ?_⟩
  · rw [sub, D.add_comm x, ← D.add_assoc, D.add_neg_cancel, D.zero_add]
  · have hhi' : D.lt x (D.add (D.smul d q) (D.smul d D.one)) := by
      rwa [D.smul_add] at hhi
    have hsub := D.add_lt_add_right hhi' (D.neg (D.smul d q))
    rw [D.add_comm (D.smul d q) (D.smul d D.one), D.add_assoc, D.add_neg_cancel, D.add_zero] at hsub
    exact hsub

/-- **General Module-Valued Chvátal–Gomory Rounding (`dom_general_cg_rounding`):**
For any positive scalar `d ∈ R`, any module bound `b ∈ M` with floor quotient `q ∈ M`
(`d • q ≤ b < d • (q + 1_M)`), and any `s ∈ M` with `b ≤ d • s`:
(1) if `d • q = b`, then `q ≤ s`; (2) if `d • q < b`, then `q + 1_M ≤ s`. -/
theorem dom_general_cg_rounding {d : α} (hd : R.lt R.zero d) {b s q : M}
    (_hq : D.le (D.smul d q) b ∧ D.lt b (D.smul d (D.add q D.one))) (hbs : D.le b (D.smul d s)) :
    (D.smul d q = b → D.le q s) ∧ (D.lt (D.smul d q) b → D.le (D.add q D.one) s) := by
  constructor
  · intro heq
    exact D.le_of_smul_le_smul_of_pos_left hd (heq ▸ hbs)
  · intro hlt
    have hlt_ds : D.lt (D.smul d q) (D.smul d s) := D.lt_of_lt_of_le hlt hbs
    have hlt_qs : D.lt q s := by
      by_contra hnot
      have hsq : D.le s q := by
        cases D.le_total q s with
        | inl hqs =>
            have heq : q = s := by
              by_contra hne
              exact hnot ⟨hqs, hne⟩
            rw [heq]; exact D.le_refl s
        | inr hsq => exact hsq
      exact D.not_le_of_lt hlt_ds (D.smul_le_smul_of_nonneg_left hd.1 hsq)
    exact D.discrete_step hlt_qs

/-- **Integer Ceiling-Division Soundness in Every `DOM` (`dom_ceilDiv_sound`):**
For any `d > 0` (`d : Nat`), any integer `rhs`, and any `s ∈ M`,
`ofInt rhs ≤ (ofInt d) • s → ofInt (ceilDiv rhs d) ≤ s`. -/
theorem dom_ceilDiv_sound {d : Nat} (hd : 0 < d) (rhs : Int) {s : M}
    (h : D.le (D.ofInt rhs) (D.smul (R.ofInt (d : Int)) s)) :
    D.le (D.ofInt (ceilDiv rhs d)) s := by
  by_contra hnot
  have hlt : D.lt s (D.ofInt (ceilDiv rhs d)) := D.lt_of_not_le hnot
  have hstep : D.le (D.add s D.one) (D.ofInt (ceilDiv rhs d)) := D.discrete_step hlt
  have hs_le : D.le s (D.ofInt (ceilDiv rhs d - 1)) := by
    have h1 := D.add_le_add_right hstep (D.neg D.one)
    rw [D.add_assoc, D.add_neg_cancel, D.add_zero] at h1
    have hsub_eq : D.ofInt (ceilDiv rhs d - 1) = D.add (D.ofInt (ceilDiv rhs d)) (D.neg D.one) := by
      rw [Int.sub_eq_add_neg, D.ofInt_add, D.ofInt_neg, D.ofInt_one]
    rwa [hsub_eq]
  have hd_pos : R.lt R.zero (R.ofInt (d : Int)) := R.ofInt_pos (by omega)
  have hmul : D.le (D.smul (R.ofInt (d : Int)) s) (D.ofInt ((d : Int) * (ceilDiv rhs d - 1))) := by
    rw [D.ofInt_mul]
    exact D.smul_le_smul_of_nonneg_left hd_pos.1 hs_le
  have hlt_int : (d : Int) * (ceilDiv rhs d - 1) < rhs := by
    dsimp only [ceilDiv]
    have hd0 : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
    have hdiv := Int.mul_ediv_add_emod (-rhs) (d : Int)
    have hmod_lt : (-rhs) % (d : Int) < (d : Int) := Int.emod_lt_of_pos (-rhs) hd0
    have hmul_expand :
        (d : Int) * (-((-rhs) / (d : Int)) - 1) = -((d : Int) * ((-rhs) / (d : Int))) - (d : Int) := by
      ring
    omega
  have hstrict : D.lt (D.ofInt ((d : Int) * (ceilDiv rhs d - 1))) (D.ofInt rhs) :=
    D.ofInt_strictMono hlt_int
  exact D.not_le_of_lt (D.lt_of_le_of_lt (D.le_trans h hmul) hstrict) (D.le_refl _)

end DOMModule

/-! ## Section 2: Standard Model `ℤ` of `DOM` (`intDOMRing`, `int_isDOM`) -/

/-- The standard discretely ordered ring `(ℤ, +, ·, 0, 1, ≤)`. -/
def intDOMRing : DiscretelyOrderedRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  le := (· ≤ ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := fun h1 h2 => Int.le_trans h1 h2
  le_antisymm := fun h1 h2 => Int.le_antisymm h1 h2
  le_total := Int.le_total
  add_le_add_left := fun h c => Int.add_le_add_left h c
  mul_nonneg := fun ha hb => Int.mul_nonneg ha hb
  zero_lt_one := ⟨by omega, by omega⟩
  discrete := fun r hr => by omega

/-- `intDOMRing.ofInt` is the identity on `ℤ`. -/
theorem intDOMRing_ofInt (z : Int) : intDOMRing.ofInt z = z := by
  have hnat : ∀ n : Nat, intDOMRing.ofNat n = (n : Int) := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
        rw [DiscretelyOrderedRing.ofNat_succ, ih]
        change (k : Int) + 1 = ((k + 1 : Nat) : Int)
        omega
  cases z with
  | ofNat n => exact hnat n
  | negSucc n =>
      change -(intDOMRing.ofNat (n + 1)) = Int.negSucc n
      rw [hnat]; omega

/-- **Standard Model of `DOM` (`int_isDOM`):**
`ℤ` over `ℤ` satisfies every axiom of Krajíček's `DOM` theory, with Euclidean division `Int.ediv`
witnessing `div_axiom`. -/
def int_isDOM : DOMModule intDOMRing Int where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  le := (· ≤ ·)
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  le_refl := Int.le_refl
  le_trans := fun h1 h2 => Int.le_trans h1 h2
  le_antisymm := fun h1 h2 => Int.le_antisymm h1 h2
  le_total := Int.le_total
  add_le_add_left := fun h c => Int.add_le_add_left h c
  smul_add := Int.mul_add
  add_smul := Int.add_mul
  mul_smul := Int.mul_assoc
  one_smul := Int.one_mul
  smul_nonneg := fun ha hb => Int.mul_nonneg ha hb
  zero_lt_one := ⟨by omega, by omega⟩
  discrete := fun x hx => by omega
  div_axiom := fun x d hd => by
    have hd_pos : 0 < d := by
      have h1 : 0 ≤ d := hd.1
      have h2 : 0 ≠ d := hd.2
      omega
    refine ⟨x / d, ?_, ?_, ?_⟩
    · have hdiv := Int.mul_ediv_add_emod x d
      have hmod0 : 0 ≤ x % d := Int.emod_nonneg x (by omega)
      omega
    · have hdiv := Int.mul_ediv_add_emod x d
      have hmod_lt : x % d < d := Int.emod_lt_of_pos x hd_pos
      have hexp : d * (x / d + 1) = d * (x / d) + d := by ring
      omega
    · have hdiv := Int.mul_ediv_add_emod x d
      have hmod_lt : x % d < d := Int.emod_lt_of_pos x hd_pos
      have hexp : d * (x / d + 1) = d * (x / d) + d := by ring
      omega

/-- In the standard model `ℤ`, every non-negative element has an integer square root
`y ≥ 0` satisfying `y * y ≤ x < (y + 1) * (y + 1)`. -/
theorem int_has_sqrt (x : Int) (hx : 0 ≤ x) :
    ∃ y : Int, 0 ≤ y ∧ y * y ≤ x ∧ x < (y + 1) * (y + 1) := by
  cases x with
  | ofNat n =>
      refine ⟨(Nat.sqrt n : Int), Int.natCast_nonneg _, ?_, ?_⟩
      · change (Nat.sqrt n : Int) * (Nat.sqrt n : Int) ≤ (n : Int)
        exact_mod_cast Nat.sqrt_le n
      · change (n : Int) < ((Nat.sqrt n : Int) + 1) * ((Nat.sqrt n : Int) + 1)
        exact_mod_cast Nat.lt_succ_sqrt n
  | negSucc n => omega

/-! ## Section 3: Non-Standard Shepherdson Model `M_poly = ℤ + t · ℚ[t]` -/

/-- Elements of the Shepherdson polynomial module `ℤ + t · ℚ[t]`:
an integer constant term `const : Int` plus finitely supported rational coefficients `coeff k`
for `t ^ (k + 1)` (`k : Nat`). -/
structure ShepherdsonPoly where
  -- Integer constant term (coefficient of `t ^ 0`).
  const : Int
  -- Rational coefficient of `t ^ (k + 1)`.
  coeff : Nat → ℚ
  -- Finite-support witness: all coefficients vanish above some degree `N`.
  finSupp : ∃ N : Nat, ∀ k, N ≤ k → coeff k = 0

namespace ShepherdsonPoly

/-- Extensionality for `ShepherdsonPoly`. -/
@[ext] theorem ext {p q : ShepherdsonPoly}
    (hc : p.const = q.const) (hf : ∀ k, p.coeff k = q.coeff k) : p = q := by
  cases p
  cases q
  simp only [mk.injEq]
  exact ⟨hc, funext hf⟩

/-- Zero element `0 ∈ ℤ + t · ℚ[t]`. -/
def zero : ShepherdsonPoly :=
  ⟨0, fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

/-- Least positive unit `1 ∈ ℤ + t · ℚ[t]`. -/
def one : ShepherdsonPoly :=
  ⟨1, fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

/-- The non-standard indeterminate `t = 0 + 1 · t ∈ ℤ + t · ℚ[t]`. -/
def indet : ShepherdsonPoly :=
  ⟨0, fun k => if k = 0 then 1 else 0, ⟨1, fun k hk => by simp [show k ≠ 0 by omega]⟩⟩

/-- Pointwise addition in `ℤ + t · ℚ[t]`. -/
def add (p q : ShepherdsonPoly) : ShepherdsonPoly where
  const := p.const + q.const
  coeff k := p.coeff k + q.coeff k
  finSupp := by
    obtain ⟨Np, hNp⟩ := p.finSupp
    obtain ⟨Nq, hNq⟩ := q.finSupp
    exact ⟨max Np Nq, fun k hk => by
      rw [hNp k (le_trans (le_max_left _ _) hk), hNq k (le_trans (le_max_right _ _) hk), add_zero]⟩

/-- Pointwise negation in `ℤ + t · ℚ[t]`. -/
def neg (p : ShepherdsonPoly) : ShepherdsonPoly where
  const := -p.const
  coeff k := -p.coeff k
  finSupp := by
    obtain ⟨N, hN⟩ := p.finSupp
    exact ⟨N, fun k hk => by rw [hN k hk, neg_zero]⟩

/-- Subtraction `p - q := p + (-q)` in `ℤ + t · ℚ[t]`. -/
def sub (p q : ShepherdsonPoly) : ShepherdsonPoly :=
  add p (neg q)

/-- Integer scalar multiplication `a • p` in `ℤ + t · ℚ[t]`. -/
def smul (a : Int) (p : ShepherdsonPoly) : ShepherdsonPoly where
  const := a * p.const
  coeff k := (a : ℚ) * p.coeff k
  finSupp := by
    obtain ⟨N, hN⟩ := p.finSupp
    exact ⟨N, fun k hk => by rw [hN k hk, mul_zero]⟩

/-- Polynomial multiplication in `ℤ + t · ℚ[t]`:
`(c₁ + ∑ a_i t^{i+1})(c₂ + ∑ b_j t^{j+1}) = c₁ c₂ + ∑ (c₁ b_k + c₂ a_k + ∑_{i+j+1=k} a_i b_j) t^{k+1}`. -/
def mul (p q : ShepherdsonPoly) : ShepherdsonPoly where
  const := p.const * q.const
  coeff k :=
    (p.const : ℚ) * q.coeff k + (q.const : ℚ) * p.coeff k +
      ∑ i ∈ Finset.range k, p.coeff i * q.coeff (k - 1 - i)
  finSupp := by
    obtain ⟨Np, hNp⟩ := p.finSupp
    obtain ⟨Nq, hNq⟩ := q.finSupp
    refine ⟨Np + Nq + 1, fun k hk => ?_⟩
    have hp : p.coeff k = 0 := hNp k (by omega)
    have hq : q.coeff k = 0 := hNq k (by omega)
    have hsum : ∑ i ∈ Finset.range k, p.coeff i * q.coeff (k - 1 - i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hip : Np ≤ i
      · rw [hNp i hip, zero_mul]
      · have hiq : Nq ≤ k - 1 - i := by omega
        rw [hNq (k - 1 - i) hiq, mul_zero]
    rw [hp, hq, hsum]; ring

/-- Strict positivity predicate in the lexicographic leading-coefficient order on `ℤ + t · ℚ[t]`:
either all `t`-coefficients vanish and `0 < const`, or the highest nonzero `t`-coefficient is
strictly positive. -/
def IsPos (p : ShepherdsonPoly) : Prop :=
  ((∀ k, p.coeff k = 0) ∧ 0 < p.const) ∨
  (∃ d : Nat, 0 < p.coeff d ∧ ∀ k, d < k → p.coeff k = 0)

/-- Non-strict order `p ≤ q` in `ℤ + t · ℚ[t]`: `p = q ∨ IsPos (q - p)`. -/
def le (p q : ShepherdsonPoly) : Prop :=
  p = q ∨ IsPos (sub q p)

private theorem exists_top_nonzero {f : Nat → ℚ} (N : Nat) (hN : ∀ k, N ≤ k → f k = 0)
    (hne : ∃ k, f k ≠ 0) : ∃ d : Nat, f d ≠ 0 ∧ ∀ k, d < k → f k = 0 := by
  induction N with
  | zero =>
      obtain ⟨k, hk⟩ := hne
      exact absurd (hN k (Nat.zero_le k)) hk
  | succ n ih =>
      by_cases hn : f n = 0
      · apply ih
        intro k hk
        by_cases hkn : k = n
        · exact hkn ▸ hn
        · exact hN k (by omega)
      · refine ⟨n, hn, fun k hk => hN k (by omega)⟩

/-- Trichotomy of `IsPos`: every `p ∈ ℤ + t · ℚ[t]` is zero, strictly positive, or strictly
negative. -/
theorem isPos_trichotomy (p : ShepherdsonPoly) :
    p = zero ∨ IsPos p ∨ IsPos (neg p) := by
  by_cases hall : ∀ k, p.coeff k = 0
  · by_cases hc0 : p.const = 0
    · exact Or.inl (ext hc0 hall)
    · by_cases hpos : 0 < p.const
      · exact Or.inr (Or.inl (Or.inl ⟨hall, hpos⟩))
      · refine Or.inr (Or.inr (Or.inl ⟨fun k => ?_, by change 0 < -p.const; omega⟩))
        change -p.coeff k = 0
        rw [hall k, neg_zero]
  · push Not at hall
    obtain ⟨N, hN⟩ := p.finSupp
    obtain ⟨d, hdne, hdtop⟩ := exists_top_nonzero N hN hall
    rcases lt_or_gt_of_ne hdne with hlt | hgt
    · refine Or.inr (Or.inr (Or.inr ⟨d, ?_, fun k hk => ?_⟩))
      · change 0 < -p.coeff d; linarith
      · change -p.coeff k = 0; rw [hdtop k hk, neg_zero]
    · exact Or.inr (Or.inl (Or.inr ⟨d, hgt, hdtop⟩))

/-- `IsPos` and `IsPos (neg ·)` are mutually exclusive. -/
theorem not_isPos_and_neg {p : ShepherdsonPoly} (h1 : IsPos p) (h2 : IsPos (neg p)) : False := by
  rcases h1 with ⟨hz1, hc1⟩ | ⟨d1, hd1, htop1⟩
  · rcases h2 with ⟨_, hc2⟩ | ⟨d2, hd2, _⟩
    · change 0 < -p.const at hc2; omega
    · change 0 < -p.coeff d2 at hd2; rw [hz1 d2, neg_zero] at hd2; exact lt_irrefl 0 hd2
  · rcases h2 with ⟨hz2, _⟩ | ⟨d2, hd2, htop2⟩
    · have := hz2 d1; change -p.coeff d1 = 0 at this; linarith
    · change 0 < -p.coeff d2 at hd2
      rcases lt_trichotomy d1 d2 with hlt | rfl | hgt
      · have h0 := htop1 d2 hlt; linarith
      · linarith
      · have h0 := htop2 d1 hgt; change -p.coeff d1 = 0 at h0; linarith

/-- `IsPos` is closed under addition. -/
theorem isPos_add {p q : ShepherdsonPoly} (hp : IsPos p) (hq : IsPos q) : IsPos (add p q) := by
  rcases hp with ⟨hzp, hcp⟩ | ⟨dp, hdp, htopp⟩
  · rcases hq with ⟨hzq, hcq⟩ | ⟨dq, hdq, htopq⟩
    · refine Or.inl ⟨fun k => ?_, by change 0 < p.const + q.const; omega⟩
      change p.coeff k + q.coeff k = 0
      rw [hzp k, hzq k, add_zero]
    · refine Or.inr ⟨dq, ?_, fun k hk => ?_⟩
      · change 0 < p.coeff dq + q.coeff dq; rw [hzp dq, zero_add]; exact hdq
      · change p.coeff k + q.coeff k = 0; rw [hzp k, htopq k hk, add_zero]
  · rcases hq with ⟨hzq, _⟩ | ⟨dq, hdq, htopq⟩
    · refine Or.inr ⟨dp, ?_, fun k hk => ?_⟩
      · change 0 < p.coeff dp + q.coeff dp; rw [hzq dp, add_zero]; exact hdp
      · change p.coeff k + q.coeff k = 0; rw [htopp k hk, hzq k, add_zero]
    · rcases lt_trichotomy dp dq with hlt | rfl | hgt
      · refine Or.inr ⟨dq, ?_, fun k hk => ?_⟩
        · change 0 < p.coeff dq + q.coeff dq; rw [htopp dq hlt, zero_add]; exact hdq
        · change p.coeff k + q.coeff k = 0
          rw [htopp k (lt_trans hlt hk), htopq k hk, add_zero]
      · refine Or.inr ⟨dp, ?_, fun k hk => ?_⟩
        · change 0 < p.coeff dp + q.coeff dp; linarith
        · change p.coeff k + q.coeff k = 0; rw [htopp k hk, htopq k hk, add_zero]
      · refine Or.inr ⟨dp, ?_, fun k hk => ?_⟩
        · change 0 < p.coeff dp + q.coeff dp; rw [htopq dp hgt, add_zero]; exact hdp
        · change p.coeff k + q.coeff k = 0
          rw [htopp k hk, htopq k (lt_trans hgt hk), add_zero]

/-- `IsPos zero` is false. -/
theorem not_isPos_zero : ¬ IsPos zero := by
  rintro (⟨_, hc⟩ | ⟨d, hd, _⟩)
  · exact lt_irrefl (0 : Int) hc
  · exact lt_irrefl (0 : ℚ) hd

/-- **Non-Standard Shepherdson Model of `DOM` (`shepherdsonPoly_isDOM`):**
`M_poly = ℤ + t · ℚ[t]` over `ℤ` (`intDOMRing`) satisfies all axioms of Krajíček's `DOM` theory:
`1` is the least positive element, and every element divides by every positive integer `d > 0`
via exact rational division on the `t`-tail and Euclidean division on the integer constant term. -/
def shepherdsonPoly_isDOM : DOMModule intDOMRing ShepherdsonPoly where
  zero := zero
  one := one
  add := add
  neg := neg
  smul := smul
  le := le
  add_assoc := fun x y z => by
    ext
    · change (x.const + y.const) + z.const = x.const + (y.const + z.const); ring
    · change (x.coeff _ + y.coeff _) + z.coeff _ = x.coeff _ + (y.coeff _ + z.coeff _); ring
  add_comm := fun x y => by
    ext
    · change x.const + y.const = y.const + x.const; ring
    · change x.coeff _ + y.coeff _ = y.coeff _ + x.coeff _; ring
  zero_add := fun x => by
    ext
    · change 0 + x.const = x.const; ring
    · change 0 + x.coeff _ = x.coeff _; ring
  add_neg_cancel := fun x => by
    ext
    · change x.const + -x.const = 0; ring
    · change x.coeff _ + -x.coeff _ = 0; ring
  le_refl := fun x => Or.inl rfl
  le_trans := by
    intro x y z hxy hyz
    rcases hxy with rfl | h1
    · exact hyz
    · rcases hyz with rfl | h2
      · exact Or.inr h1
      · refine Or.inr ?_
        have hsum : add (sub z y) (sub y x) = sub z x := by
          ext
          · change (z.const + -y.const) + (y.const + -x.const) = z.const + -x.const; ring
          · change (z.coeff _ + -y.coeff _) + (y.coeff _ + -x.coeff _) = z.coeff _ + -x.coeff _
            ring
        rw [← hsum]
        exact isPos_add h2 h1
  le_antisymm := by
    intro x y hxy hyx
    rcases hxy with rfl | h1
    · rfl
    · rcases hyx with rfl | h2
      · rfl
      · have hneg : sub x y = neg (sub y x) := by
          ext
          · change x.const + -y.const = -(y.const + -x.const); ring
          · change x.coeff _ + -y.coeff _ = -(y.coeff _ + -x.coeff _); ring
        rw [hneg] at h2
        exact False.elim (not_isPos_and_neg h1 h2)
  le_total := by
    intro x y
    rcases isPos_trichotomy (sub y x) with hz | hp | hn
    · left; left
      ext k
      · have h := congrArg ShepherdsonPoly.const hz
        change y.const + -x.const = 0 at h; omega
      · have h := congrArg (fun p => p.coeff k) hz
        change y.coeff k + -x.coeff k = 0 at h; linarith
    · exact Or.inl (Or.inr hp)
    · refine Or.inr (Or.inr ?_)
      have hneg : neg (sub y x) = sub x y := by
        ext
        · change -(y.const + -x.const) = x.const + -y.const; ring
        · change -(y.coeff _ + -x.coeff _) = x.coeff _ + -y.coeff _; ring
      rwa [hneg] at hn
  add_le_add_left := by
    intro x y hxy z
    rcases hxy with rfl | h1
    · exact Or.inl rfl
    · refine Or.inr ?_
      have heq : sub (add z y) (add z x) = sub y x := by
        ext
        · change (z.const + y.const) + -(z.const + x.const) = y.const + -x.const; ring
        · change (z.coeff _ + y.coeff _) + -(z.coeff _ + x.coeff _) = y.coeff _ + -x.coeff _; ring
      rwa [heq]
  smul_add := fun r x y => by
    ext
    · change r * (x.const + y.const) = r * x.const + r * y.const; ring
    · change (r : ℚ) * (x.coeff _ + y.coeff _) = (r : ℚ) * x.coeff _ + (r : ℚ) * y.coeff _; ring
  add_smul := fun r s x => by
    ext
    · change (r + s) * x.const = r * x.const + s * x.const; ring
    · change ((r + s : Int) : ℚ) * x.coeff _ = (r : ℚ) * x.coeff _ + (s : ℚ) * x.coeff _
      push_cast; ring
  mul_smul := fun r s x => by
    ext
    · change (r * s) * x.const = r * (s * x.const); ring
    · change ((r * s : Int) : ℚ) * x.coeff _ = (r : ℚ) * ((s : ℚ) * x.coeff _)
      push_cast; ring
  one_smul := fun x => by
    ext
    · change 1 * x.const = x.const; ring
    · change ((1 : Int) : ℚ) * x.coeff _ = x.coeff _; simp
  smul_nonneg := by
    intro r x hr hx
    have hr0 : 0 ≤ r := hr
    by_cases hr_zero : r = 0
    · subst hr_zero
      left
      ext
      · change 0 = 0 * x.const; ring
      · change 0 = ((0 : Int) : ℚ) * x.coeff _; simp
    · have hr_pos : 0 < r := by omega
      have hrq_pos : (0 : ℚ) < (r : ℚ) := Int.cast_pos.mpr hr_pos
      rcases hx with rfl | hpos
      · left
        ext
        · change 0 = r * 0; ring
        · change 0 = (r : ℚ) * 0; ring
      · have hsub_x : sub x zero = x := by
          ext
          · change x.const + -0 = x.const; ring
          · change x.coeff _ + -0 = x.coeff _; ring
        rw [hsub_x] at hpos
        refine Or.inr ?_
        have hsub_rx : sub (smul r x) zero = smul r x := by
          ext
          · change r * x.const + -0 = r * x.const; ring
          · change (r : ℚ) * x.coeff _ + -0 = (r : ℚ) * x.coeff _; ring
        rw [hsub_rx]
        rcases hpos with ⟨hz, hc⟩ | ⟨d, hd, htop⟩
        · refine Or.inl ⟨fun k => ?_, Int.mul_pos hr_pos hc⟩
          change (r : ℚ) * x.coeff k = 0
          rw [hz k, mul_zero]
        · refine Or.inr ⟨d, mul_pos hrq_pos hd, fun k hk => ?_⟩
          change (r : ℚ) * x.coeff k = 0
          rw [htop k hk, mul_zero]
  zero_lt_one := by
    refine ⟨Or.inr (Or.inl ⟨fun _ => by change (0 : ℚ) + -0 = 0; ring,
      by change 0 < (1 : Int) + -0; omega⟩), fun h => ?_⟩
    have hc := congrArg ShepherdsonPoly.const h
    change (0 : Int) = 1 at hc; omega
  discrete := by
    intro x ⟨hle, hne⟩
    rcases hle with heq | hpos
    · exact absurd heq hne
    · have hsub_x : sub x zero = x := by
        ext
        · change x.const + -0 = x.const; ring
        · change x.coeff _ + -0 = x.coeff _; ring
      rw [hsub_x] at hpos
      rcases hpos with ⟨hz, hc⟩ | ⟨d, hd, htop⟩
      · by_cases hc1 : x.const = 1
        · exact Or.inl (ext hc1.symm (fun k => (hz k).symm))
        · refine Or.inr (Or.inl ⟨fun k => ?_, by change 0 < x.const + -1; omega⟩)
          change x.coeff k + -0 = 0
          rw [hz k]; ring
      · refine Or.inr (Or.inr ⟨d, ?_, fun k hk => ?_⟩)
        · change 0 < x.coeff d + -0; linarith
        · change x.coeff k + -0 = 0; rw [htop k hk]; ring
  div_axiom := by
    intro x d hd
    have hd_pos : 0 < d := by
      have h1 : 0 ≤ d := hd.1
      have h2 : 0 ≠ d := hd.2
      omega
    have hdq_ne : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    let q : ShepherdsonPoly :=
      { const := x.const / d
        coeff := fun k => x.coeff k / (d : ℚ)
        finSupp := by
          obtain ⟨N, hN⟩ := x.finSupp
          exact ⟨N, fun k hk => by rw [hN k hk, zero_div]⟩ }
    have hdiv := Int.mul_ediv_add_emod x.const d
    have hmod0 : 0 ≤ x.const % d := Int.emod_nonneg x.const (by omega)
    have hmod_lt : x.const % d < d := Int.emod_lt_of_pos x.const hd_pos
    refine ⟨q, ?_, ?_, ?_⟩
    · by_cases hrem : x.const % d = 0
      · left
        ext k
        · change d * (x.const / d) = x.const; omega
        · change (d : ℚ) * (x.coeff k / (d : ℚ)) = x.coeff k
          exact mul_div_cancel₀ _ hdq_ne
      · refine Or.inr (Or.inl ⟨fun k => ?_, by change 0 < x.const + -(d * (x.const / d)); omega⟩)
        change x.coeff k + -((d : ℚ) * (x.coeff k / (d : ℚ))) = 0
        rw [mul_div_cancel₀ _ hdq_ne]; ring
    · refine Or.inr (Or.inl ⟨fun k => ?_, ?_⟩)
      · change (d : ℚ) * (x.coeff k / (d : ℚ) + 0) + -x.coeff k = 0
        rw [add_zero, mul_div_cancel₀ _ hdq_ne]; ring
      · change 0 < d * (x.const / d + 1) + -x.const
        have hexp : d * (x.const / d + 1) = d * (x.const / d) + d := by ring
        omega
    · intro heq
      have hc := congrArg ShepherdsonPoly.const heq
      change x.const = d * (x.const / d + 1) at hc
      have hexp : d * (x.const / d + 1) = d * (x.const / d) + d := by ring
      omega

/-- Standard integer embedding into `ShepherdsonPoly` matches `(z, fun _ => 0)`. -/
theorem ofInt_eq (z : Int) :
    shepherdsonPoly_isDOM.ofInt z = ⟨z, fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩ := by
  ext
  · change intDOMRing.ofInt z * 1 = z
    rw [intDOMRing_ofInt]; ring
  · change (intDOMRing.ofInt z : ℚ) * 0 = 0
    ring

/-- **Non-standard infinity (`shepherdson_t_infinite`):**
In `ShepherdsonPoly`, the element `t` is strictly greater than every standard integer `z ∈ ℤ`. -/
theorem shepherdson_t_infinite (z : Int) :
    shepherdsonPoly_isDOM.lt (shepherdsonPoly_isDOM.ofInt z) indet := by
  constructor
  · refine Or.inr (Or.inr ⟨0, ?_, fun k hk => ?_⟩)
    · rw [ofInt_eq]
      change 0 < (1 : ℚ) + -0
      norm_num
    · rw [ofInt_eq]
      change (if k = 0 then (1 : ℚ) else 0) + -0 = 0
      simp [show k ≠ 0 by omega]
  · intro h
    have h0 := congrArg (fun p => p.coeff 0) h
    rw [ofInt_eq] at h0
    change (0 : ℚ) = 1 at h0
    norm_num at h0

/-- **Universal positive-integer divisibility (`shepherdson_t_all_divisible`):**
In `ShepherdsonPoly`, `t` is divisible by EVERY positive integer `d > 0`. -/
theorem shepherdson_t_all_divisible {d : Nat} (hd : 0 < d) :
    ∃ q : ShepherdsonPoly, shepherdsonPoly_isDOM.smul (d : Int) q = indet := by
  have hdq : ((d : Int) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  refine ⟨⟨0, fun k => if k = 0 then 1 / ((d : Int) : ℚ) else 0,
    ⟨1, fun k hk => by simp [show k ≠ 0 by omega]⟩⟩, ?_⟩
  ext k
  · change (d : Int) * 0 = 0; ring
  · change ((d : Int) : ℚ) * (if k = 0 then 1 / ((d : Int) : ℚ) else 0) =
      if k = 0 then 1 else 0
    split_ifs with h
    · exact mul_one_div_cancel hdq
    · ring

/-- **Infinite `2`-adic divisibility (`shepherdson_t_two_pow_divisible`):**
In `ShepherdsonPoly`, `t` is divisible by `2 ^ k` for EVERY `k : Nat`, violating finite
`2`-adic descent of standard integers. -/
theorem shepherdson_t_two_pow_divisible (k : Nat) :
    ∃ q : ShepherdsonPoly, shepherdsonPoly_isDOM.smul ((2 ^ k : Nat) : Int) q = indet :=
  shepherdson_t_all_divisible (Nat.two_pow_pos k)

/-- **Failure of Integer Square Root in `ℤ + t · ℚ[t]` (`shepherdson_no_sqrt_t`):**
Unlike `ℤ` (`int_has_sqrt`), the non-standard polynomial model `ℤ + t · ℚ[t]` has NO element `y`
satisfying `y * y ≤ t < (y + 1) * (y + 1)` — witnessing Shepherdson-style failure of `∀∃`
ring-induction principles. -/
theorem shepherdson_no_sqrt_t :
    ¬ ∃ y : ShepherdsonPoly,
      shepherdsonPoly_isDOM.le (mul y y) indet ∧
      shepherdsonPoly_isDOM.lt indet (mul (add y one) (add y one)) := by
  rintro ⟨y, hle, hlt⟩
  by_cases hall : ∀ k, y.coeff k = 0
  · have hsucc_zero : ∀ k, (mul (add y one) (add y one)).coeff k = 0 := by
      intro k
      have hy1 : ∀ j, (add y one).coeff j = 0 := fun j => by
        change y.coeff j + 0 = 0; rw [hall j, add_zero]
      change (((y.const + 1 : Int) : ℚ) * (add y one).coeff k) +
          (((y.const + 1 : Int) : ℚ) * (add y one).coeff k) +
          ∑ i ∈ Finset.range k, (add y one).coeff i * (add y one).coeff (k - 1 - i) = 0
      rw [hy1 k]
      have hsum : ∑ i ∈ Finset.range k, (add y one).coeff i * (add y one).coeff (k - 1 - i) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hy1 i, zero_mul]
      rw [hsum]; ring
    have hlt_t : shepherdsonPoly_isDOM.lt (mul (add y one) (add y one)) indet := by
      constructor
      · refine Or.inr (Or.inr ⟨0, ?_, fun k hk => ?_⟩)
        · change 0 < (1 : ℚ) + -(mul (add y one) (add y one)).coeff 0
          rw [hsucc_zero 0]; norm_num
        · change (if k = 0 then (1 : ℚ) else 0) + -(mul (add y one) (add y one)).coeff k = 0
          rw [hsucc_zero k]; simp [show k ≠ 0 by omega]
      · intro h
        have h0 := congrArg (fun p => p.coeff 0) h
        rw [hsucc_zero 0] at h0
        change (0 : ℚ) = 1 at h0
        norm_num at h0
    exact shepherdsonPoly_isDOM.not_le_of_lt (shepherdsonPoly_isDOM.lt_trans hlt hlt_t)
      (shepherdsonPoly_isDOM.le_refl _)
  · push Not at hall
    obtain ⟨N, hN⟩ := y.finSupp
    obtain ⟨d, hdne, hdtop⟩ := exists_top_nonzero N hN hall
    have hsq_top : (mul y y).coeff (2 * d + 1) = y.coeff d * y.coeff d := by
      change (y.const : ℚ) * y.coeff (2 * d + 1) + (y.const : ℚ) * y.coeff (2 * d + 1) +
        ∑ i ∈ Finset.range (2 * d + 1), y.coeff i * y.coeff (2 * d + 1 - 1 - i) =
        y.coeff d * y.coeff d
      rw [hdtop (2 * d + 1) (by omega), mul_zero, add_zero, zero_add]
      have hd_mem : d ∈ Finset.range (2 * d + 1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single d]
      · have hidx : 2 * d + 1 - 1 - d = d := by omega
        rw [hidx]
      · intro i hi hine
        by_cases hgt : d < i
        · rw [hdtop i hgt, zero_mul]
        · have hgt2 : d < 2 * d + 1 - 1 - i := by omega
          rw [hdtop (2 * d + 1 - 1 - i) hgt2, mul_zero]
      · intro hnot; exact absurd hd_mem hnot
    have hsq_above : ∀ k, 2 * d + 1 < k → (mul y y).coeff k = 0 := by
      intro k hk
      change (y.const : ℚ) * y.coeff k + (y.const : ℚ) * y.coeff k +
        ∑ i ∈ Finset.range k, y.coeff i * y.coeff (k - 1 - i) = 0
      rw [hdtop k (by omega)]
      have hsum : ∑ i ∈ Finset.range k, y.coeff i * y.coeff (k - 1 - i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        by_cases hgt : d < i
        · rw [hdtop i hgt, zero_mul]
        · have hgt2 : d < k - 1 - i := by omega
          rw [hdtop (k - 1 - i) hgt2, mul_zero]
      rw [hsum]; ring
    have hgt_t : shepherdsonPoly_isDOM.lt indet (mul y y) := by
      have h2d_ne : 2 * d + 1 ≠ 0 := by omega
      constructor
      · refine Or.inr (Or.inr ⟨2 * d + 1, ?_, fun k hk => ?_⟩)
        · change 0 < (mul y y).coeff (2 * d + 1) + -(if 2 * d + 1 = 0 then (1 : ℚ) else 0)
          simp only [hsq_top, h2d_ne, ↓reduceIte, neg_zero, add_zero]
          exact mul_self_pos.mpr hdne
        · change (mul y y).coeff k + -(if k = 0 then (1 : ℚ) else 0) = 0
          have hk_ne : k ≠ 0 := by omega
          simp only [hsq_above k hk, hk_ne, ↓reduceIte]; ring
      · intro h
        have hc := congrArg (fun p => p.coeff (2 * d + 1)) h
        rw [hsq_top] at hc
        change (if 2 * d + 1 = 0 then (1 : ℚ) else 0) = y.coeff d * y.coeff d at hc
        simp only [h2d_ne, ↓reduceIte] at hc
        have hpos : (0 : ℚ) < y.coeff d * y.coeff d := mul_self_pos.mpr hdne
        linarith
    exact shepherdsonPoly_isDOM.not_le_of_lt hgt_t hle

end ShepherdsonPoly

/-! ## Section 4: Exact Semantic Soundness of Cutting Planes in Every `DOM` -/

section DOMSoundness

variable {α M : Type*} {R : DiscretelyOrderedRing α} (D : DOMModule R M)

/-- Finite sum over a list in an arbitrary `DOMModule`. -/
def domSum {ι : Type*} : List ι → (ι → M) → M
  | [], _ => D.zero
  | a :: as, f => D.add (f a) (domSum as f)

/-- `domSum` over the empty list is `0`. -/
@[simp] theorem domSum_nil {ι : Type*} (f : ι → M) : domSum D ([] : List ι) f = D.zero := rfl

/-- `domSum` over `a :: as` splits off `f a`. -/
@[simp] theorem domSum_cons {ι : Type*} (a : ι) (as : List ι) (f : ι → M) :
    domSum D (a :: as) f = D.add (f a) (domSum D as f) := rfl

/-- Congruence for `domSum`. -/
theorem domSum_congr {ι : Type*} {l : List ι} {f g : ι → M} (h : ∀ x ∈ l, f x = g x) :
    domSum D l f = domSum D l g := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [domSum_cons, h a List.mem_cons_self]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

/-- `domSum` of the zero function is `0`. -/
theorem domSum_zero_of_forall {ι : Type*} {l : List ι} {f : ι → M}
    (hz : ∀ x ∈ l, f x = D.zero) : domSum D l f = D.zero := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [domSum_cons, hz a List.mem_cons_self, D.zero_add]
      exact ih (fun x hx => hz x (List.mem_cons_of_mem a hx))

/-- `domSum` distributes over pointwise addition. -/
theorem domSum_add {ι : Type*} (l : List ι) (f g : ι → M) :
    domSum D l (fun x => D.add (f x) (g x)) = D.add (domSum D l f) (domSum D l g) := by
  induction l with
  | nil => simp [D.zero_add]
  | cons a as ih =>
      simp only [domSum_cons, ih]
      calc
        D.add (D.add (f a) (g a)) (D.add (domSum D as f) (domSum D as g))
            = D.add (f a) (D.add (g a) (D.add (domSum D as f) (domSum D as g))) :=
              D.add_assoc _ _ _
        _ = D.add (f a) (D.add (domSum D as f) (D.add (g a) (domSum D as g))) := by
              rw [← D.add_assoc (g a), D.add_comm (g a) (domSum D as f), D.add_assoc]
        _ = D.add (D.add (f a) (domSum D as f)) (D.add (g a) (domSum D as g)) :=
              (D.add_assoc _ _ _).symm

/-- Scalar multiplication distributes across `domSum`. -/
theorem domSum_smul_left {ι : Type*} (r : α) (l : List ι) (f : ι → M) :
    D.smul r (domSum D l f) = domSum D l (fun x => D.smul r (f x)) := by
  induction l with
  | nil => exact D.smul_zero r
  | cons a as ih =>
      simp only [domSum_cons, D.smul_add, ih]

/-- `domSum` of a function supported on a single element of a duplicate-free list. -/
theorem domSum_single_of_nodup {ι : Type*} {l : List ι} (hnd : l.Nodup) {a : ι} (ha : a ∈ l)
    {f : ι → M} (hz : ∀ x ∈ l, x ≠ a → f x = D.zero) :
    domSum D l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hxNot, hndXs⟩
      rcases List.mem_cons.mp ha with rfl | hmem
      · rw [domSum_cons]
        have hxs : domSum D xs f = D.zero :=
          domSum_zero_of_forall D fun w hw =>
            hz w (List.mem_cons_of_mem _ hw) (fun heq => hxNot (heq ▸ hw))
        rw [hxs, D.add_zero]
      · rw [domSum_cons]
        have hfx : f x = D.zero :=
          hz x List.mem_cons_self (fun heq => hxNot (heq ▸ hmem))
        rw [hfx, D.zero_add]
        exact ih hndXs hmem (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)

/-- `domSum` of `ofInt ∘ f` equals `ofInt (intSum l f)`. -/
theorem domSum_ofInt {ι : Type} (l : List ι) (f : ι → Int) :
    domSum D l (fun x => D.ofInt (f x)) = D.ofInt (intSum l f) := by
  induction l with
  | nil => simp [intSum_nil]
  | cons a as ih =>
      rw [domSum_cons, intSum_cons, D.ofInt_add, ih]

/-- Evaluate the left-hand side `∑_v c_v • ρ(v)` of a `CPLineq n` in `D : DOMModule R M`. -/
def cpLineqLhsDOM {n : Nat} (l : CPLineq n) (ρ : Fin n → M) : M :=
  domSum D (List.finRange n) (fun v => D.smul (R.ofInt (l.coeffs v)) (ρ v))

/-- Semantic satisfaction of a `CPLineq n` at a module assignment `ρ : Fin n → M`:
`ofInt l.rhs ≤ ∑_v c_v • ρ(v)`. -/
def cpLineqEvalDOM {n : Nat} (l : CPLineq n) (ρ : Fin n → M) : Prop :=
  D.le (D.ofInt l.rhs) (cpLineqLhsDOM D l ρ)

/-- A `[0, 1_M]`-bounded (Boolean) module assignment `∀ v, 0 ≤ ρ(v) ≤ 1_M`. -/
def IsBooleanDOMAssign {n : Nat} (ρ : Fin n → M) : Prop :=
  ∀ v : Fin n, D.le D.zero (ρ v) ∧ D.le (ρ v) D.one

/-- Embed a Boolean `Assignment n` into `Fin n → M` via `false ↦ 0`, `true ↦ 1_M`. -/
def ofBoolAssign {n : Nat} (a : Assignment n) : Fin n → M :=
  fun v => if a v then D.one else D.zero

/-- `ofBoolAssign D a` is always a Boolean module assignment. -/
theorem ofBoolAssign_isBoolean {n : Nat} (a : Assignment n) :
    IsBooleanDOMAssign D (ofBoolAssign D a) := by
  intro v
  dsimp only [ofBoolAssign]
  cases a v
  · exact ⟨D.le_refl D.zero, D.zero_lt_one.1⟩
  · exact ⟨D.zero_lt_one.1, D.le_refl D.one⟩

/-- On `ofBoolAssign D a`, `cpLineqLhsDOM` equals `ofInt (l.lhs a)`. -/
theorem cpLineqLhsDOM_ofBoolAssign {n : Nat} (l : CPLineq n) (a : Assignment n) :
    cpLineqLhsDOM D l (ofBoolAssign D a) = D.ofInt (l.lhs a) := by
  dsimp only [cpLineqLhsDOM, CPLineq.lhs, ofBoolAssign]
  rw [← domSum_ofInt D]
  refine domSum_congr D fun v _ => ?_
  cases a v
  · simp [D.smul_zero]
  · rfl

/-- On `ofBoolAssign D a`, `cpLineqEvalDOM D l (ofBoolAssign D a) ↔ l.eval a = true`. -/
theorem cpLineqEvalDOM_ofBoolAssign_iff {n : Nat} (l : CPLineq n) (a : Assignment n) :
    cpLineqEvalDOM D l (ofBoolAssign D a) ↔ l.eval a = true := by
  rw [cpLineqEvalDOM, cpLineqLhsDOM_ofBoolAssign, D.ofInt_le_iff, CPLineq.eval_eq_true_iff]

/-- **Boolean Assignment Equivalence (`dom_boolAssign_equiv`):**
Every `[0, 1_M]`-bounded module assignment `ρ : Fin n → M` in ANY `DOMModule` is uniquely the
embedding `ofBoolAssign D a` of a standard Boolean assignment `a : Assignment n`. -/
theorem dom_boolAssign_equiv {n : Nat} {ρ : Fin n → M} (hρ : IsBooleanDOMAssign D ρ) :
    ∃ a : Assignment n, ρ = ofBoolAssign D a := by
  classical
  refine ⟨fun v => decide (ρ v = D.one), funext fun v => ?_⟩
  dsimp only [ofBoolAssign]
  rcases (D.dom_zero_or_one (ρ v)).mp (hρ v) with h0 | h1
  · have hne : ρ v ≠ D.one := fun heq => D.zero_lt_one.2 (h0.symm.trans heq)
    simp [hne, h0]
  · simp [h1]

/-- **Soundness of `CPLineq.add` on ALL module assignments `ρ : Fin n → M` (even non-standard).** -/
theorem cpLineq_add_sound_dom {n : Nat} {l₁ l₂ : CPLineq n} {ρ : Fin n → M}
    (h1 : cpLineqEvalDOM D l₁ ρ) (h2 : cpLineqEvalDOM D l₂ ρ) :
    cpLineqEvalDOM D (l₁.add l₂) ρ := by
  dsimp only [cpLineqEvalDOM, CPLineq.add] at h1 h2 ⊢
  have hlhs : cpLineqLhsDOM D (l₁.add l₂) ρ =
      D.add (cpLineqLhsDOM D l₁ ρ) (cpLineqLhsDOM D l₂ ρ) := by
    dsimp only [cpLineqLhsDOM, CPLineq.add]
    rw [← domSum_add D]
    refine domSum_congr D fun v _ => ?_
    rw [R.ofInt_add, D.add_smul]
  rw [D.ofInt_add]
  change D.le (D.add (D.ofInt l₁.rhs) (D.ofInt l₂.rhs)) (cpLineqLhsDOM D (l₁.add l₂) ρ)
  rw [hlhs]
  exact D.add_le_add h1 h2

/-- **Soundness of `CPLineq.scale` on ALL module assignments `ρ : Fin n → M`.** -/
theorem cpLineq_scale_sound_dom {n : Nat} (k : Nat) {l : CPLineq n} {ρ : Fin n → M}
    (h : cpLineqEvalDOM D l ρ) : cpLineqEvalDOM D (l.scale k) ρ := by
  dsimp only [cpLineqEvalDOM, CPLineq.scale] at h ⊢
  have hlhs : cpLineqLhsDOM D (l.scale k) ρ =
      D.smul (R.ofInt (k : Int)) (cpLineqLhsDOM D l ρ) := by
    dsimp only [cpLineqLhsDOM, CPLineq.scale]
    rw [domSum_smul_left D]
    refine domSum_congr D fun v _ => ?_
    rw [R.ofInt_mul, D.mul_smul]
  rw [D.ofInt_mul]
  change D.le (D.smul (R.ofInt (k : Int)) (D.ofInt l.rhs)) (cpLineqLhsDOM D (l.scale k) ρ)
  rw [hlhs]
  exact D.smul_le_smul_of_nonneg_left (R.ofInt_nonneg (Int.natCast_nonneg k)) h

/-- **Soundness of Chvátal–Gomory division `CPLineq.div` on ALL module assignments `ρ : Fin n → M`
(including non-standard module elements).** -/
theorem cpLineq_div_sound_dom {n : Nat} {d : Nat} (hd : 0 < d) {l : CPLineq n}
    (hdiv : ∀ v ∈ List.finRange n, l.coeffs v % (d : Int) = 0)
    {ρ : Fin n → M} (h : cpLineqEvalDOM D l ρ) : cpLineqEvalDOM D (l.div d) ρ := by
  dsimp only [cpLineqEvalDOM] at h ⊢
  have hlhs : cpLineqLhsDOM D l ρ =
      D.smul (R.ofInt (d : Int)) (cpLineqLhsDOM D (l.div d) ρ) := by
    dsimp only [cpLineqLhsDOM, CPLineq.div]
    rw [domSum_smul_left D]
    refine domSum_congr D fun v hv => ?_
    have hmod := hdiv v hv
    have hed := Int.mul_ediv_add_emod (l.coeffs v) (d : Int)
    rw [hmod, Int.add_zero] at hed
    rw [← D.mul_smul, ← R.ofInt_mul, hed]
  dsimp only [CPLineq.div]
  rw [hlhs] at h
  exact D.dom_ceilDiv_sound hd l.rhs h

/-- **Contradiction unsatisfiability on ALL module assignments `ρ : Fin n → M`.** -/
theorem cpLineq_isContradiction_unsat_dom {n : Nat} {l : CPLineq n}
    (hc : l.isContradiction = true) (ρ : Fin n → M) : ¬ cpLineqEvalDOM D l ρ := by
  dsimp only [CPLineq.isContradiction] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  intro hev
  dsimp only [cpLineqEvalDOM] at hev
  have hlhs0 : cpLineqLhsDOM D l ρ = D.zero := by
    dsimp only [cpLineqLhsDOM]
    exact domSum_zero_of_forall D fun v hv => by
      rw [hc.1 v hv, R.ofInt_zero, D.zero_smul]
  rw [hlhs0] at hev
  have h1 : D.le D.one (D.ofInt l.rhs) := by
    rw [← D.ofInt_one]
    exact D.ofInt_mono hc.2
  exact D.not_le_of_lt D.zero_lt_one (D.le_trans h1 hev)

/-- Stepwise soundness of any valid `CPStep` in an arbitrary `DOMModule`. -/
theorem cpStep_sound_in_dom {n : Nat} {cnf : CNF n} {prev : List (CPLineq n)} {s : CPStep n}
    (hs : s.isValid cnf prev = true) {ρ : Fin n → M} (hbool : IsBooleanDOMAssign D ρ)
    (hcnf : ∀ c ∈ cnf, cpLineqEvalDOM D (clauseToCPLineq c) ρ)
    (hprev : ∀ i < prev.length, cpLineqEvalDOM D (prev.getD i (.zero n)) ρ) :
    cpLineqEvalDOM D (s.ineq prev) ρ := by
  cases s with
  | axiomNonneg v =>
      dsimp only [CPStep.ineq, cpLineqEvalDOM, cpLineqLhsDOM]
      rw [D.ofInt_zero]
      have hsingle := domSum_single_of_nodup D (List.nodup_finRange n) (List.mem_finRange v)
        (f := fun w => D.smul (R.ofInt (if w == v then (1 : Int) else 0)) (ρ w))
        fun w _ hne => by
          have hbf : (w == v) = false := decide_eq_false hne
          simp [hbf, D.zero_smul]
      rw [hsingle]
      have hbself : (v == v) = true := decide_eq_true rfl
      simp only [hbself, ↓reduceIte, R.ofInt_one, D.one_smul]
      exact (hbool v).1
  | axiomUpper v =>
      dsimp only [CPStep.ineq, cpLineqEvalDOM, cpLineqLhsDOM]
      have hsingle := domSum_single_of_nodup D (List.nodup_finRange n) (List.mem_finRange v)
        (f := fun w => D.smul (R.ofInt (if w == v then (-1 : Int) else 0)) (ρ w))
        fun w _ hne => by
          have hbf : (w == v) = false := decide_eq_false hne
          simp [hbf, D.zero_smul]
      rw [hsingle]
      have hbself : (v == v) = true := decide_eq_true rfl
      simp only [hbself, ↓reduceIte, R.ofInt_neg, R.ofInt_one, D.neg_smul, D.one_smul,
        D.ofInt_neg, D.ofInt_one]
      have hle := D.add_le_add_right (hbool v).2 (D.add (D.neg D.one) (D.neg (ρ v)))
      have hlhs_eq : D.add (ρ v) (D.add (D.neg D.one) (D.neg (ρ v))) = D.neg D.one := by
        rw [D.add_comm (D.neg D.one) (D.neg (ρ v)), ← D.add_assoc, D.add_neg_cancel, D.zero_add]
      have hrhs_eq : D.add D.one (D.add (D.neg D.one) (D.neg (ρ v))) = D.neg (ρ v) := by
        rw [← D.add_assoc, D.add_neg_cancel, D.zero_add]
      rwa [hlhs_eq, hrhs_eq] at hle
  | axiomClause c =>
      exact hcnf c (of_decide_eq_true hs)
  | add i j =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact cpLineq_add_sound_dom D (hprev i hs.1) (hprev j hs.2)
  | scale k i =>
      exact cpLineq_scale_sound_dom D k (hprev i (of_decide_eq_true hs))
  | div d i =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hs
      exact cpLineq_div_sound_dom D hs.1.2 hs.2 (hprev i hs.1.1)

private theorem cpSteps_sound_in_dom_inv {n : Nat} (cnf : CNF n) (steps : List (CPStep n)) :
    ∀ (prev : List (CPLineq n)) (ρ : Fin n → M),
      IsBooleanDOMAssign D ρ →
      (∀ c ∈ cnf, cpLineqEvalDOM D (clauseToCPLineq c) ρ) →
      cpStepsValid cnf prev steps = true →
      (∀ i < prev.length, cpLineqEvalDOM D (prev.getD i (.zero n)) ρ) →
      ∀ i < (cpRun prev steps).length, cpLineqEvalDOM D ((cpRun prev steps).getD i (.zero n)) ρ := by
  induction steps with
  | nil =>
      intro prev ρ _ _ _ hprev i hi
      exact hprev i hi
  | cons s ss ih =>
      intro prev ρ hbool hcnf hval hprev
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      apply ih (prev ++ [s.ineq prev]) ρ hbool hcnf hval.2
      intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < prev.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hprev i hlt
      · have heq : i = prev.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl prev.length), Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
        exact cpStep_sound_in_dom D hval.1 hbool hcnf hprev

/-- **Exact Semantic Soundness of Cutting Planes in Every `DOM` (`cp_sound_in_every_dom`):**
For EVERY discretely ordered ring `R`, EVERY discretely ordered `R`-module `D : DOMModule R M`,
and EVERY Cutting Planes refutation `π : CPProof cnf`, no `[0, 1_M]`-bounded module assignment
`ρ : Fin n → M` can satisfy all clause inequalities of `cnf` in `D`. -/
theorem cp_sound_in_every_dom {n : Nat} {cnf : CNF n} (π : CPProof cnf)
    {ρ : Fin n → M} (hbool : IsBooleanDOMAssign D ρ) :
    ¬ (∀ c ∈ cnf, cpLineqEvalDOM D (clauseToCPLineq c) ρ) := by
  intro hcnf
  have hall := cpSteps_sound_in_dom_inv D cnf π.steps [] ρ hbool hcnf π.valid
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hidx : π.steps.length - 1 < (cpRun [] π.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]; omega
  exact cpLineq_isContradiction_unsat_dom D π.last_contra ρ (hall _ hidx)

end DOMSoundness

end PNP.DiscretelyOrderedModulesCore
