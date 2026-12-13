/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MonotoneAlgebraicCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.NNRat.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generic Laurent Polynomials, Property `(*)`, & Reciprocal Input Elimination (`TR20-178`)

This module formalizes the unified semiring framework and syntactic reciprocal-elimination lemmas
from Stasys Jukna, Hannes Seiwert, and Igor Sergeev, *Reciprocal Inputs in Arithmetic and Tropical
Circuits* (*ECCC* `TR20-178`, `https://eccc.weizmann.ac.il/report/2020/178/` , Keldysh preprint
DOI `10.20948/mvk-2022-61`):

1. **Ordered Positivity Semirings (`IsPosZeroSemiring`) & Laurent Exponents (`Section 1`):**
   - Multivariate Laurent exponent tuples `LaurentMonom N` (`Fin N → ℤ`) with componentwise order
     `monomLe`, minimum `monomMin`, non-negativity predicate `IsNonNegMonom`, and conversions to
     `MonotoneAlgebraicCore.Monomial N`.
   - Zero-sum-free and zero-divisor-free class `IsPosZeroSemiring S`, instantiated for `Nat`,
     `NNRat`, tropical minimization `TropMinRat` (`min`, `+`), and tropical maximization
     `TropMaxRat` (`max`, `+`).

2. **`LaurentPoly S N`, Contraction `[P]`, & Unconditional Property `(*)` (`Section 2`):**
   - Formal multivariate Laurent polynomials `LaurentPoly S N` with finite support `supp`,
     semiring operations `add` and `mul`, non-Laurent predicate `IsNonLaurent`, `greatestFactor`,
     and contraction `contract P` (`[P]`), proving `P = [P] · greatestFactor P` and
     `[P₁ · P₂] = [P₁] · [P₂]`.
   - Unconditional **Property `(*)`** across `Nat`, `NNRat`, `TropMinRat`, and `TropMaxRat`,
     paired with the explicit integer subtraction counterexample `(x + y) + (x - y) = 2x`.

3. **Reciprocal & Non-Reciprocal Circuits + Syntactic Lemmas `1–3` (`Sections 3–4`):**
   - Straight-line `(+, ·, x_i⁻¹)` circuits `RecipCirc S N` and `(+, ·)` circuits
     `PlusMulCirc S N` with formal polynomial soundness against `eval` and `evalNonNeg`.
   - **Lemma 1** (`lemma1_recip_to_pair`, size `≤ 4 * s`, `P = P₁ * P₂` at multiplication gates),
     **Lemma 2** (`lemma2_contract_circuit`, size `≤ 4 * N * s ^ 2 + 3 * s` with `0` at `s = 0`,
     explicit zero-factor `Option` guards, and shared repeated-squaring table), and **Lemma 3**
     (`lemma3_nonLaurent_elim`, size `≤ 85 * N * s ^ 2 + 12 * s`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ReciprocalLaurentElimCore

open scoped BigOperators
open PNP.MonotoneAlgebraicCore (Monomial Monomial.eval MonoAlgWire MonoAlgGate MonotoneAlgCirc
  evalMonotone evalMonoAlgGates)

/-! ## Section 1: Laurent Monomials & Zero-Sum-Free Semirings -/

/-- Multivariate Laurent exponent tuple `exp : Fin N → ℤ`. -/
@[ext]
structure LaurentMonom (N : Nat) where
  -- Integer exponent of each variable `i : Fin N`.
  exp : Fin N → Int

namespace LaurentMonom

/-- Constructive decidable equality on `Fin N → Int`. -/
def decEqExp : ∀ {N : Nat} (f g : Fin N → Int), Decidable (f = g)
  | 0, _, _ => isTrue (funext fun i => Fin.elim0 i)
  | N + 1, f, g =>
      if h0 : f 0 = g 0 then
        match decEqExp (fun i : Fin N => f i.succ) (fun i : Fin N => g i.succ) with
        | isTrue ht => isTrue (funext (Fin.cases h0 (fun i => congrFun ht i)))
        | isFalse ht => isFalse (fun h => ht (funext fun i => congrFun h i.succ))
      else isFalse (fun h => h0 (congrFun h 0))

instance instDecidableEq (N : Nat) : DecidableEq (LaurentMonom N) := fun a b =>
  match decEqExp a.exp b.exp with
  | isTrue h => isTrue (LaurentMonom.ext h)
  | isFalse h => isFalse (fun hab => h (congrArg LaurentMonom.exp hab))

/-- Constant unit monomial `X^0`. -/
def zeroMonom (N : Nat) : LaurentMonom N := ⟨fun _ => 0⟩

/-- Componentwise addition of Laurent exponent tuples. -/
def addMonom {N : Nat} (a b : LaurentMonom N) : LaurentMonom N := ⟨fun i => a.exp i + b.exp i⟩

/-- Componentwise negation of a Laurent exponent tuple. -/
def negMonom {N : Nat} (a : LaurentMonom N) : LaurentMonom N := ⟨fun i => -a.exp i⟩

/-- Componentwise subtraction of Laurent exponent tuples. -/
def subMonom {N : Nat} (a b : LaurentMonom N) : LaurentMonom N := ⟨fun i => a.exp i - b.exp i⟩

instance instZero (N : Nat) : Zero (LaurentMonom N) := ⟨zeroMonom N⟩
instance instAdd (N : Nat) : Add (LaurentMonom N) := ⟨addMonom⟩
instance instNeg (N : Nat) : Neg (LaurentMonom N) := ⟨negMonom⟩
instance instSub (N : Nat) : Sub (LaurentMonom N) := ⟨subMonom⟩

/-- Coordinate extraction of `0 : LaurentMonom N`. -/
@[simp] theorem zero_exp {N : Nat} (i : Fin N) : (0 : LaurentMonom N).exp i = 0 := rfl

/-- Coordinate extraction of `a + b`. -/
@[simp] theorem add_exp {N : Nat} (a b : LaurentMonom N) (i : Fin N) :
    (a + b).exp i = a.exp i + b.exp i := rfl

/-- Coordinate extraction of `-a`. -/
@[simp] theorem neg_exp {N : Nat} (a : LaurentMonom N) (i : Fin N) : (-a).exp i = -a.exp i := rfl

/-- Coordinate extraction of `a - b`. -/
@[simp] theorem sub_exp {N : Nat} (a b : LaurentMonom N) (i : Fin N) :
    (a - b).exp i = a.exp i - b.exp i := rfl

/-- Commutativity of Laurent exponent addition. -/
theorem add_comm {N : Nat} (a b : LaurentMonom N) : a + b = b + a := by ext i; exact Int.add_comm _ _
/-- Associativity of Laurent exponent addition. -/
theorem add_assoc {N : Nat} (a b c : LaurentMonom N) : a + b + c = a + (b + c) := by ext i; exact Int.add_assoc _ _ _
/-- Left identity of Laurent exponent addition. -/
@[simp] theorem zero_add {N : Nat} (a : LaurentMonom N) : 0 + a = a := by ext i; exact Int.zero_add _
/-- Right identity of Laurent exponent addition. -/
@[simp] theorem add_zero {N : Nat} (a : LaurentMonom N) : a + 0 = a := by ext i; exact Int.add_zero _
/-- Cancellation `(a - b) + b = a`. -/
@[simp] theorem sub_add_cancel {N : Nat} (a b : LaurentMonom N) : (a - b) + b = a := by ext i; simp
/-- Cancellation `(a + b) - b = a`. -/
@[simp] theorem add_sub_cancel_right {N : Nat} (a b : LaurentMonom N) : (a + b) - b = a := by ext i; simp
/-- Right cancellation for Laurent exponent addition. -/
theorem add_right_cancel {N : Nat} {a b c : LaurentMonom N} (h : a + c = b + c) : a = b := by
  simpa [add_sub_cancel_right] using congrArg (fun x => x - c) h
/-- Componentwise order `a ≤ b` (divisibility of Laurent monomials). -/
def monomLe {N : Nat} (a b : LaurentMonom N) : Prop := ∀ i : Fin N, a.exp i ≤ b.exp i
/-- Componentwise minimum `min a b` of two Laurent exponent tuples. -/
def monomMin {N : Nat} (a b : LaurentMonom N) : LaurentMonom N := ⟨fun i => min (a.exp i) (b.exp i)⟩
/-- Total integer degree `∑ i, a.exp i`. -/
def totalDeg {N : Nat} (a : LaurentMonom N) : Int := ∑ i : Fin N, a.exp i
/-- Total degree adds under monomial multiplication. -/
theorem totalDeg_add {N : Nat} (a b : LaurentMonom N) :
    (a + b).totalDeg = a.totalDeg + b.totalDeg := by simp [totalDeg, Finset.sum_add_distrib]
/-- Total degree of `0` is `0`. -/
@[simp] theorem totalDeg_zero (N : Nat) : (0 : LaurentMonom N).totalDeg = 0 := by simp [totalDeg]
/-- A Laurent monomial is non-negative iff all exponents are `≥ 0`. -/
def IsNonNegMonom {N : Nat} (a : LaurentMonom N) : Prop := ∀ i : Fin N, 0 ≤ a.exp i
/-- Standard basis vector `e_i` for variable `x_i`. -/
def unitMonom {N : Nat} (i : Fin N) : LaurentMonom N := ⟨fun j => if j = i then 1 else 0⟩
/-- Negated basis vector `-e_i` for reciprocal `x_i⁻¹`. -/
def negUnitMonom {N : Nat} (i : Fin N) : LaurentMonom N := ⟨fun j => if j = i then -1 else 0⟩
/-- Lift `Monomial N` (`Fin N → Nat`) to `LaurentMonom N`. -/
def ofMonomial {N : Nat} (m : Monomial N) : LaurentMonom N := ⟨fun i => (m.exp i : Int)⟩
/-- Project `LaurentMonom N` to `Monomial N` via `Int.toNat`. -/
def toNonNegMonomial {N : Nat} (a : LaurentMonom N) : Monomial N := ⟨fun i => (a.exp i).toNat⟩
/-- `0` is non-negative. -/
theorem isNonNegMonom_zero (N : Nat) : IsNonNegMonom (0 : LaurentMonom N) := fun _ => le_refl 0
/-- `unitMonom i` is non-negative. -/
theorem isNonNegMonom_unit {N : Nat} (i : Fin N) : IsNonNegMonom (unitMonom i) := fun j => by
  dsimp [unitMonom]; split_ifs <;> omega
/-- `ofMonomial m` is always non-negative. -/
theorem isNonNegMonom_ofMonomial {N : Nat} (m : Monomial N) : IsNonNegMonom (ofMonomial m) :=
  fun i => Int.natCast_nonneg (m.exp i)
/-- Closure of `IsNonNegMonom` under `+`. -/
theorem isNonNegMonom_add {N : Nat} {a b : LaurentMonom N}
    (ha : IsNonNegMonom a) (hb : IsNonNegMonom b) : IsNonNegMonom (a + b) :=
  fun i => Int.add_nonneg (ha i) (hb i)
/-- Round-trip `ofMonomial (toNonNegMonomial a) = a` for non-negative `a`. -/
theorem ofMonomial_toNonNegMonomial {N : Nat} {a : LaurentMonom N} (ha : IsNonNegMonom a) :
    ofMonomial (toNonNegMonomial a) = a := by ext i; exact Int.toNat_of_nonneg (ha i)
/-- `toNonNegMonomial (ofMonomial m) = m`. -/
theorem toNonNegMonomial_ofMonomial {N : Nat} (m : Monomial N) :
    toNonNegMonomial (ofMonomial m) = m := by ext i; exact Int.toNat_natCast (m.exp i)
/-- `ofMonomial` preserves addition. -/
theorem ofMonomial_add {N : Nat} (a b : Monomial N) :
    ofMonomial (a + b) = ofMonomial a + ofMonomial b := by ext i; simp [ofMonomial, Monomial.add_exp]

end LaurentMonom

/-- A commutative semiring with zero-sum-freeness (`a + b = 0 → a = 0 ∧ b = 0`) and
no zero divisors (`a * b = 0 → a = 0 ∨ b = 0`). -/
class IsPosZeroSemiring (S : Type*) [CommSemiring S] : Prop where
  -- Zero-sum-freeness: a sum vanishes only if both summands vanish.
  zero_sum_free : ∀ a b : S, a + b = 0 → a = 0 ∧ b = 0
  -- Zero-divisor-freeness: a product vanishes only if a factor vanishes.
  no_zero_div : ∀ a b : S, a * b = 0 → a = 0 ∨ b = 0

/-- In any `IsPosZeroSemiring`, a finite sum is nonzero iff at least one summand is nonzero. -/
theorem finset_sum_ne_zero_iff {α S : Type*} [CommSemiring S] [IsPosZeroSemiring S]
    [DecidableEq α] (s : Finset α) (f : α → S) :
    (∑ x ∈ s, f x) ≠ 0 ↔ ∃ x ∈ s, f x ≠ 0 := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      constructor
      · intro hne
        by_cases hfa : f a = 0
        · rw [hfa, zero_add] at hne
          obtain ⟨x, hx, hfx⟩ := ih.mp hne
          exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩
        · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
      · rintro ⟨x, hx, hfx⟩ h0
        have hpair := IsPosZeroSemiring.zero_sum_free (f a) (∑ y ∈ s, f y) h0
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hfx hpair.1
        · exact (ih.mpr ⟨x, hxs, hfx⟩) hpair.2

instance instIsPosZeroSemiringNat : IsPosZeroSemiring Nat where
  zero_sum_free a b h := ⟨by omega, by omega⟩
  no_zero_div a b h := Nat.mul_eq_zero.mp h

instance instIsPosZeroSemiringNNRat : IsPosZeroSemiring NNRat where
  zero_sum_free a b h := by
    have ha : (0 : Rat) ≤ a := a.2
    have hb : (0 : Rat) ≤ b := b.2
    have hab : (a : Rat) + (b : Rat) = 0 := by exact_mod_cast h
    have ha0 : (a : Rat) = 0 := by linarith
    have hb0 : (b : Rat) = 0 := by linarith
    exact ⟨NNRat.coe_injective (by simpa using ha0), NNRat.coe_injective (by simpa using hb0)⟩
  no_zero_div a b h := by
    have hq : ((a * b : NNRat) : Rat) = (0 : Rat) := by simp [h]
    rw [NNRat.coe_mul] at hq
    rcases _root_.mul_eq_zero.mp hq with ha | hb
    · exact Or.inl (NNRat.coe_injective (by simpa using ha))
    · exact Or.inr (NNRat.coe_injective (by simpa using hb))

/-- Tropical `(min, +)` semiring over `ℚ` with `+∞` (`top`) and multiplicative identity `0`
(`fin 0`). -/
inductive TropMinRat where
  -- Additive identity `+∞`.
  | top
  -- Finite rational value `val : ℚ`.
  | fin (val : Rat)
  deriving DecidableEq, Repr

namespace TropMinRat

/-- Tropical `(min, +)` addition (`min`). -/
def add : TropMinRat → TropMinRat → TropMinRat
  | .top, b => b
  | a, .top => a
  | .fin x, .fin y => .fin (min x y)

/-- Tropical `(min, +)` multiplication (`+`). -/
def mul : TropMinRat → TropMinRat → TropMinRat
  | .top, _ => .top
  | _, .top => .top
  | .fin x, .fin y => .fin (x + y)

/-- Power by a natural exponent `n * x`. -/
def npow : Nat → TropMinRat → TropMinRat
  | 0, _ => .fin 0
  | n + 1, a => mul (npow n a) a

instance instZero : Zero TropMinRat := ⟨.top⟩
instance instOne : One TropMinRat := ⟨.fin 0⟩
instance instAdd : Add TropMinRat := ⟨add⟩
instance instMul : Mul TropMinRat := ⟨mul⟩

/-- Left distributivity of `x + min y z`. -/
theorem fin_add_min (x y z : Rat) : x + min y z = min (x + y) (x + z) := by
  rcases le_total y z with h | h
  · have h' : x + y ≤ x + z := by linarith
    rw [min_eq_left h, min_eq_left h']
  · have h' : x + z ≤ x + y := by linarith
    rw [min_eq_right h, min_eq_right h']

/-- Right distributivity of `min x y + z`. -/
theorem fin_min_add (x y z : Rat) : min x y + z = min (x + z) (y + z) := by
  simpa [_root_.add_comm] using fin_add_min z x y

instance instCommSemiring : CommSemiring TropMinRat where
  zero := .top; one := .fin 0; add := add; mul := mul
  nsmul := nsmulRec; nsmul_zero := fun _ => rfl; nsmul_succ := fun _ _ => rfl
  npow := npow; npow_zero := fun _ => rfl; npow_succ := fun _ _ => rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg fin (min_assoc _ _ _)
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> first | rfl | exact congrArg fin (min_comm _ _)
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg fin (_root_.add_assoc _ _ _)
  one_mul a := by cases a with | top => rfl | fin x => exact congrArg fin (_root_.zero_add x)
  mul_one a := by cases a with | top => rfl | fin x => exact congrArg fin (_root_.add_zero x)
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> first | rfl | exact congrArg fin (_root_.add_comm _ _)
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg fin (fin_add_min _ _ _)
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg fin (fin_min_add _ _ _)

instance instNontrivial : Nontrivial TropMinRat := ⟨⟨.fin 0, .top, fun h => by cases h⟩⟩

instance instIsPosZeroSemiring : IsPosZeroSemiring TropMinRat where
  zero_sum_free a b h := by cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h
  no_zero_div a b h := by
    cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

/-- Non-negativity predicate on `TropMinRat`: `top` or `fin q` with `0 ≤ q`. -/
def IsNonneg : TropMinRat → Prop
  | .top => True
  | .fin q => 0 ≤ q

end TropMinRat

/-- Tropical `(max, +)` semiring over `ℚ` with `-∞` (`bot`) and multiplicative identity `0`
(`fin 0`). -/
inductive TropMaxRat where
  -- Additive identity `-∞`.
  | bot
  -- Finite rational value `val : ℚ`.
  | fin (val : Rat)
  deriving DecidableEq, Repr

namespace TropMaxRat

/-- Tropical `(max, +)` addition (`max`). -/
def add : TropMaxRat → TropMaxRat → TropMaxRat
  | .bot, b => b
  | a, .bot => a
  | .fin x, .fin y => .fin (max x y)

/-- Tropical `(max, +)` multiplication (`+`). -/
def mul : TropMaxRat → TropMaxRat → TropMaxRat
  | .bot, _ => .bot
  | _, .bot => .bot
  | .fin x, .fin y => .fin (x + y)

/-- Power by a natural exponent `n * x`. -/
def npow : Nat → TropMaxRat → TropMaxRat
  | 0, _ => .fin 0
  | n + 1, a => mul (npow n a) a

instance instZero : Zero TropMaxRat := ⟨.bot⟩
instance instOne : One TropMaxRat := ⟨.fin 0⟩
instance instAdd : Add TropMaxRat := ⟨add⟩
instance instMul : Mul TropMaxRat := ⟨mul⟩

/-- Left distributivity of `x + max y z`. -/
theorem fin_add_max (x y z : Rat) : x + max y z = max (x + y) (x + z) := by
  rcases le_total y z with h | h
  · have h' : x + y ≤ x + z := by linarith
    rw [max_eq_right h, max_eq_right h']
  · have h' : x + z ≤ x + y := by linarith
    rw [max_eq_left h, max_eq_left h']

/-- Right distributivity of `max x y + z`. -/
theorem fin_max_add (x y z : Rat) : max x y + z = max (x + z) (y + z) := by
  simpa [_root_.add_comm] using fin_add_max z x y

instance instCommSemiring : CommSemiring TropMaxRat where
  zero := .bot; one := .fin 0; add := add; mul := mul
  nsmul := nsmulRec; nsmul_zero := fun _ => rfl; nsmul_succ := fun _ _ => rfl
  npow := npow; npow_zero := fun _ => rfl; npow_succ := fun _ _ => rfl
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg fin (max_assoc _ _ _)
  zero_add a := by cases a <;> rfl
  add_zero a := by cases a <;> rfl
  add_comm a b := by cases a <;> cases b <;> first | rfl | exact congrArg fin (max_comm _ _)
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg fin (_root_.add_assoc _ _ _)
  one_mul a := by cases a with | bot => rfl | fin x => exact congrArg fin (_root_.zero_add x)
  mul_one a := by cases a with | bot => rfl | fin x => exact congrArg fin (_root_.add_zero x)
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> first | rfl | exact congrArg fin (_root_.add_comm _ _)
  left_distrib a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg fin (fin_add_max _ _ _)
  right_distrib a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg fin (fin_max_add _ _ _)

instance instNontrivial : Nontrivial TropMaxRat := ⟨⟨.fin 0, .bot, fun h => by cases h⟩⟩

instance instIsPosZeroSemiring : IsPosZeroSemiring TropMaxRat where
  zero_sum_free a b h := by cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h
  no_zero_div a b h := by
    cases a <;> cases b <;> first | exact Or.inl rfl | exact Or.inr rfl | cases h

/-- Non-negativity predicate on `TropMaxRat`: `bot` or `fin q` with `0 ≤ q`. -/
def IsNonneg : TropMaxRat → Prop
  | .bot => True
  | .fin q => 0 ≤ q

end TropMaxRat

/-! ## Section 2: `LaurentPoly S N`, `greatestFactor`, `contract`, & Property `(*)` -/

/-- Formal multivariate Laurent polynomial over semiring `S` and `N` variables. -/
structure LaurentPoly (S : Type*) [Zero S] (N : Nat) where
  -- Finite active exponent support.
  supp : Finset (LaurentMonom N)
  -- Formal coefficient at each exponent tuple.
  coeff : LaurentMonom N → S
  -- Support invariant: `m ∈ supp ↔ coeff m ≠ 0`.
  mem_supp_iff : ∀ m : LaurentMonom N, m ∈ supp ↔ coeff m ≠ 0

namespace LaurentPoly

/-- Pointwise coefficient extensionality for `LaurentPoly`. -/
@[ext] theorem ext {S : Type*} [Zero S] {N : Nat} {P Q : LaurentPoly S N}
    (h : ∀ m : LaurentMonom N, P.coeff m = Q.coeff m) : P = Q := by
  cases P with | mk sP cP hP =>
  cases Q with | mk sQ cQ hQ =>
  have hc : cP = cQ := funext h
  subst hc
  have hs : sP = sQ := by ext m; rw [hP, hQ]
  subst hs; rfl

/-- Zero Laurent polynomial `0`. -/
def zero (S : Type*) [Zero S] (N : Nat) : LaurentPoly S N where
  supp := ∅
  coeff _ := 0
  mem_supp_iff m := by simp

/-- Constant Laurent polynomial `c · X^0`. -/
def const {S : Type*} [Zero S] [DecidableEq S] (N : Nat) (c : S) : LaurentPoly S N where
  supp := if c = 0 then ∅ else {0}
  coeff m := if m = 0 then c else 0
  mem_supp_iff m := by by_cases hc : c = 0 <;> by_cases hm : m = 0 <;> simp [hc, hm]

/-- Monomial Laurent polynomial `1 · X^a`. -/
def monom (S : Type*) [Zero S] [One S] [DecidableEq S] {N : Nat} (a : LaurentMonom N) :
    LaurentPoly S N where
  supp := if (1 : S) = 0 then ∅ else {a}
  coeff m := if m = a then 1 else 0
  mem_supp_iff m := by by_cases h1 : (1 : S) = 0 <;> by_cases hm : m = a <;> simp [h1, hm]

/-- Single variable `x_i`. -/
def var (S : Type*) [Zero S] [One S] [DecidableEq S] {N : Nat} (i : Fin N) : LaurentPoly S N :=
  monom S (LaurentMonom.unitMonom i)

/-- Reciprocal variable `x_i⁻¹`. -/
def recipVarPoly (S : Type*) [Zero S] [One S] [DecidableEq S] {N : Nat} (i : Fin N) :
    LaurentPoly S N :=
  monom S (LaurentMonom.negUnitMonom i)

/-- Addition of two Laurent polynomials over `IsPosZeroSemiring`. -/
def add {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S] {N : Nat}
    (P Q : LaurentPoly S N) : LaurentPoly S N where
  supp := P.supp ∪ Q.supp
  coeff m := P.coeff m + Q.coeff m
  mem_supp_iff m := by
    rw [Finset.mem_union, P.mem_supp_iff, Q.mem_supp_iff]
    constructor
    · rintro (hP | hQ) h0
      · exact hP (IsPosZeroSemiring.zero_sum_free _ _ h0).1
      · exact hQ (IsPosZeroSemiring.zero_sum_free _ _ h0).2
    · intro hne
      by_cases hP : P.coeff m = 0
      · right; intro hQ; exact hne (by rw [hP, hQ, _root_.add_zero])
      · exact Or.inl hP

/-- Multiplication of two Laurent polynomials over `IsPosZeroSemiring`. -/
def mul {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S] {N : Nat}
    (P Q : LaurentPoly S N) : LaurentPoly S N where
  supp := (P.supp ×ˢ Q.supp).image (fun pq => pq.1 + pq.2)
  coeff m := ∑ p ∈ P.supp, ∑ q ∈ Q.supp, if p + q = m then P.coeff p * Q.coeff q else 0
  mem_supp_iff m := by
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨p, q⟩, hpq, rfl⟩
      rw [Finset.mem_product] at hpq
      have hnz : P.coeff p * Q.coeff q ≠ 0 := by
        intro h0
        rcases IsPosZeroSemiring.no_zero_div _ _ h0 with hp0 | hq0
        · exact (P.mem_supp_iff p).mp hpq.1 hp0
        · exact (Q.mem_supp_iff q).mp hpq.2 hq0
      rw [finset_sum_ne_zero_iff]; refine ⟨p, hpq.1, ?_⟩
      rw [finset_sum_ne_zero_iff]; exact ⟨q, hpq.2, by simp [hnz]⟩
    · intro hne
      rw [finset_sum_ne_zero_iff] at hne
      obtain ⟨p, hp, hsum⟩ := hne
      rw [finset_sum_ne_zero_iff] at hsum
      obtain ⟨q, hq, hterm⟩ := hsum
      split_ifs at hterm with heq
      · exact ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, heq⟩
      · exact False.elim (hterm rfl)

/-- Membership in `supp` of `const`. -/
@[simp] theorem mem_supp_const {S : Type*} [Zero S] [DecidableEq S] {N : Nat} (c : S)
    (m : LaurentMonom N) : m ∈ (const N c).supp ↔ c ≠ 0 ∧ m = 0 := by
  dsimp [const]; by_cases hc : c = 0 <;> simp [hc]
/-- Coefficient of `const N c`. -/
@[simp] theorem coeff_const {S : Type*} [Zero S] [DecidableEq S] {N : Nat} (c : S)
    (m : LaurentMonom N) : (const N c).coeff m = if m = 0 then c else 0 := rfl
/-- Coefficient of `monom S a`. -/
@[simp] theorem coeff_monom {S : Type*} [Zero S] [One S] [DecidableEq S] {N : Nat}
    (a m : LaurentMonom N) : (monom S a).coeff m = if m = a then 1 else 0 := rfl
/-- Coefficient of `add P Q`. -/
@[simp] theorem coeff_add {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q : LaurentPoly S N) (m : LaurentMonom N) :
    (P.add Q).coeff m = P.coeff m + Q.coeff m := rfl
/-- Commutativity of `LaurentPoly.add`. -/
theorem add_comm {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q : LaurentPoly S N) : P.add Q = Q.add P := by ext m; simp [_root_.add_comm]
/-- Associativity of `LaurentPoly.add`. -/
theorem add_assoc {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q R : LaurentPoly S N) : (P.add Q).add R = P.add (Q.add R) := by
  ext m; simp [_root_.add_assoc]
/-- Left identity of `LaurentPoly.add`. -/
@[simp] theorem zero_add {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P : LaurentPoly S N) : (zero S N).add P = P := by ext m; simp [zero]
/-- Right identity of `LaurentPoly.add`. -/
@[simp] theorem add_zero {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P : LaurentPoly S N) : P.add (zero S N) = P := by ext m; simp [zero]
/-- `const N 0 = zero S N`. -/
@[simp] theorem const_zero (S : Type*) [Zero S] [DecidableEq S] (N : Nat) :
    const N (0 : S) = zero S N := by ext m; simp [const, zero]

/-- Coefficient formula for `P.mul Q` over arbitrary supersets `A ⊇ P.supp`, `B ⊇ Q.supp`. -/
theorem coeff_mul_subset {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q : LaurentPoly S N) {A B : Finset (LaurentMonom N)}
    (hA : P.supp ⊆ A) (hB : Q.supp ⊆ B) (m : LaurentMonom N) :
    (P.mul Q).coeff m = ∑ p ∈ A, ∑ q ∈ B, if p + q = m then P.coeff p * Q.coeff q else 0 := by
  dsimp [mul]
  rw [← Finset.sum_subset hA]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_subset hB]
    intro q _ hq
    have hq0 : Q.coeff q = 0 := not_not.mp (mt (Q.mem_supp_iff q).mpr hq)
    simp [hq0]
  · intro p _ hp
    have hp0 : P.coeff p = 0 := not_not.mp (mt (P.mem_supp_iff p).mpr hp)
    simp [hp0]

/-- Commutativity of `LaurentPoly.mul`. -/
theorem mul_comm {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q : LaurentPoly S N) : P.mul Q = Q.mul P := by
  ext m; dsimp [mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  rw [LaurentMonom.add_comm p q, _root_.mul_comm]

/-- Left zero absorption `zero.mul P = zero`. -/
@[simp] theorem zero_mul {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P : LaurentPoly S N) : (zero S N).mul P = zero S N := by ext m; simp [mul, zero]

/-- Right zero absorption `P.mul zero = zero`. -/
@[simp] theorem mul_zero {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P : LaurentPoly S N) : P.mul (zero S N) = zero S N := by rw [mul_comm, zero_mul]

/-- Left distributivity `P.mul (Q.add R) = (P.mul Q).add (P.mul R)`. -/
theorem left_distrib {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q R : LaurentPoly S N) :
    P.mul (Q.add R) = (P.mul Q).add (P.mul R) := by
  ext m
  have hQ := coeff_mul_subset P Q (Finset.Subset.refl P.supp)
    (Finset.subset_union_left : Q.supp ⊆ Q.supp ∪ R.supp) m
  have hR := coeff_mul_subset P R (Finset.Subset.refl P.supp)
    (Finset.subset_union_right : R.supp ⊆ Q.supp ∪ R.supp) m
  have hQR : (Q.add R).supp ⊆ Q.supp ∪ R.supp := Finset.Subset.refl _
  rw [coeff_add, hQ, hR, coeff_mul_subset P (Q.add R) (Finset.Subset.refl P.supp) hQR m,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases heq : p + q = m <;> simp [heq, _root_.left_distrib]

/-- Right distributivity `(P.add Q).mul R = (P.mul R).add (Q.mul R)`. -/
theorem right_distrib {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q R : LaurentPoly S N) :
    (P.add Q).mul R = (P.mul R).add (Q.mul R) := by
  rw [mul_comm, left_distrib, mul_comm P R, mul_comm Q R]

/-- Multiplication by a monomial `monom S a` shifts coefficients by `-a`. -/
theorem coeff_mul_monom {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P : LaurentPoly S N) (a m : LaurentMonom N) :
    (P.mul (monom S a)).coeff m = P.coeff (m - a) := by
  by_cases h1 : (1 : S) = 0
  · have hzero : ∀ x : S, x = 0 := fun x => by rw [← _root_.mul_one x, h1, MulZeroClass.mul_zero]
    rw [hzero ((P.mul (monom S a)).coeff m), hzero (P.coeff (m - a))]
  · have hsupp : (monom S a).supp = {a} := by simp [monom, h1]
    dsimp [mul]; rw [hsupp]
    simp only [Finset.sum_singleton, ↓reduceIte, _root_.mul_one]
    by_cases hm : m - a ∈ P.supp
    · rw [Finset.sum_eq_single (m - a)]
      · simp
      · intro p _ hp
        have hne : p + a ≠ m := fun h => hp (by rw [← h, LaurentMonom.add_sub_cancel_right])
        simp [hne]
      · intro hnot; exact False.elim (hnot hm)
    · have h0 : P.coeff (m - a) = 0 := not_not.mp (mt (P.mem_supp_iff (m - a)).mpr hm)
      rw [h0]
      refine Finset.sum_eq_zero fun p hp => ?_
      split_ifs with heq
      · exfalso; apply hm; rw [← heq, LaurentMonom.add_sub_cancel_right]; exact hp
      · rfl

/-- Right multiplication by `const N 1` is the identity. -/
@[simp] theorem mul_const_one {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P : LaurentPoly S N) : P.mul (const N (1 : S)) = P := by
  have heq : const N (1 : S) = monom S (0 : LaurentMonom N) := by ext m; simp [const, monom]
  rw [heq]; ext m; rw [coeff_mul_monom]
  have hm0 : m - (0 : LaurentMonom N) = m := by ext i; simp
  rw [hm0]

/-- Left multiplication by `const N 1` is the identity. -/
@[simp] theorem const_one_mul {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P : LaurentPoly S N) : (const N (1 : S)).mul P = P := by
  rw [mul_comm, mul_const_one]

/-- Cancellation of monomial multiplication: if `P * X^a = Q * X^a` then `P = Q`. -/
theorem eq_of_mul_monom_eq {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} {P Q : LaurentPoly S N} (a : LaurentMonom N)
    (h : P.mul (monom S a) = Q.mul (monom S a)) : P = Q := by
  ext m
  have := congrArg (fun R : LaurentPoly S N => R.coeff (m + a)) h
  simpa [coeff_mul_monom, LaurentMonom.add_sub_cancel_right] using this

/-- Monomial multiplication adds exponent vectors. -/
theorem monom_mul_monom {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (a b : LaurentMonom N) :
    (monom S a).mul (monom S b) = monom S (a + b) := by
  ext m; rw [coeff_mul_monom]; simp only [coeff_monom]
  by_cases h : m = a + b
  · have h' : m - b = a := by rw [h, LaurentMonom.add_sub_cancel_right]
    simp [h, h']
  · have h' : m - b ≠ a := fun hb => h (by rw [← hb, LaurentMonom.sub_add_cancel])
    simp [h, h']

/-- Associativity of `LaurentPoly.mul`. -/
theorem mul_assoc {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q R : LaurentPoly S N) : (P.mul Q).mul R = P.mul (Q.mul R) := by
  ext m
  let S₁ := (P.supp ×ˢ Q.supp).image (fun pq => pq.1 + pq.2)
  let S₂ := (Q.supp ×ˢ R.supp).image (fun qr => qr.1 + qr.2)
  change ∑ u ∈ S₁, ∑ r ∈ R.supp,
      (if u + r = m then (P.mul Q).coeff u * R.coeff r else 0) =
    ∑ p ∈ P.supp, ∑ v ∈ S₂,
      (if p + v = m then P.coeff p * (Q.mul R).coeff v else 0)
  have hL : (∑ u ∈ S₁, ∑ r ∈ R.supp, if u + r = m then (P.mul Q).coeff u * R.coeff r else 0) =
      ∑ p ∈ P.supp, ∑ q ∈ Q.supp, ∑ r ∈ R.supp,
        if (p + q) + r = m then (P.coeff p * Q.coeff q) * R.coeff r else 0 := by
    rw [Finset.sum_comm]
    have hswap : ∀ r ∈ R.supp,
        (∑ u ∈ S₁, if u + r = m then (P.mul Q).coeff u * R.coeff r else 0) =
        ∑ p ∈ P.supp, ∑ q ∈ Q.supp,
          if (p + q) + r = m then (P.coeff p * Q.coeff q) * R.coeff r else 0 := by
      intro r _
      have hPQ : ∀ u, (if u + r = m then (P.mul Q).coeff u * R.coeff r else 0) =
          ∑ p ∈ P.supp, ∑ q ∈ Q.supp,
            if p + q = u then
              (if u + r = m then (P.coeff p * Q.coeff q) * R.coeff r else 0) else 0 := by
        intro u
        by_cases hur : u + r = m
        · simp only [hur, ↓reduceIte, mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          split_ifs <;> simp
        · simp [hur]
      simp_rw [hPQ]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq => ?_
      have hmem : p + q ∈ S₁ := Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
      rw [Finset.sum_eq_single (p + q)]
      · simp
      · intro u _ hne; simp [Ne.symm hne]
      · intro hnot; exact False.elim (hnot hmem)
    rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
  have hR : (∑ p ∈ P.supp, ∑ v ∈ S₂, if p + v = m then P.coeff p * (Q.mul R).coeff v else 0) =
      ∑ p ∈ P.supp, ∑ q ∈ Q.supp, ∑ r ∈ R.supp,
        if p + (q + r) = m then P.coeff p * (Q.coeff q * R.coeff r) else 0 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hQR : ∀ v, (if p + v = m then P.coeff p * (Q.mul R).coeff v else 0) =
        ∑ q ∈ Q.supp, ∑ r ∈ R.supp,
          if q + r = v then
            (if p + v = m then P.coeff p * (Q.coeff q * R.coeff r) else 0) else 0 := by
      intro v
      by_cases hpv : p + v = m
      · simp only [hpv, ↓reduceIte, mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> simp
      · simp [hpv]
    simp_rw [hQR]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r hr => ?_
    have hmem : q + r ∈ S₂ := Finset.mem_image.mpr ⟨(q, r), Finset.mem_product.mpr ⟨hq, hr⟩, rfl⟩
    rw [Finset.sum_eq_single (q + r)]
    · simp
    · intro v _ hne; simp [Ne.symm hne]
    · intro hnot; exact False.elim (hnot hmem)
  rw [hL, hR]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  rw [LaurentMonom.add_assoc, _root_.mul_assoc]

/-- Non-Laurent predicate: every monomial in `P.supp` has all exponents `≥ 0`. -/
def IsNonLaurent {S : Type*} [Zero S] {N : Nat} (P : LaurentPoly S N) : Prop :=
  ∀ m ∈ P.supp, LaurentMonom.IsNonNegMonom m

/-- `zero` is non-Laurent. -/
theorem isNonLaurent_zero (S : Type*) [Zero S] (N : Nat) : (zero S N).IsNonLaurent :=
  fun _ h => False.elim (Finset.notMem_empty _ h)
/-- `const N c` is non-Laurent. -/
theorem isNonLaurent_const {S : Type*} [Zero S] [DecidableEq S] {N : Nat} (c : S) :
    (const N c).IsNonLaurent := fun m hm => by
  rw [mem_supp_const] at hm; rw [hm.2]; exact LaurentMonom.isNonNegMonom_zero N
/-- `monom S a` is non-Laurent whenever `IsNonNegMonom a`. -/
theorem isNonLaurent_monom {S : Type*} [Zero S] [One S] [DecidableEq S] {N : Nat}
    {a : LaurentMonom N} (ha : LaurentMonom.IsNonNegMonom a) : (monom S a).IsNonLaurent := by
  intro m hm; dsimp [monom] at hm; split_ifs at hm with h1
  · exact False.elim (Finset.notMem_empty _ hm)
  · rw [Finset.mem_singleton.mp hm]; exact ha
/-- Closure of `IsNonLaurent` under `add`. -/
theorem isNonLaurent_add {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} {P Q : LaurentPoly S N} (hP : P.IsNonLaurent) (hQ : Q.IsNonLaurent) :
    (P.add Q).IsNonLaurent := fun m hm => by
  rcases Finset.mem_union.mp hm with hmP | hmQ; exact hP m hmP; exact hQ m hmQ
/-- Closure of `IsNonLaurent` under `mul`. -/
theorem isNonLaurent_mul {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} {P Q : LaurentPoly S N} (hP : P.IsNonLaurent) (hQ : Q.IsNonLaurent) :
    (P.mul Q).IsNonLaurent := by
  intro m hm; dsimp [mul] at hm
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hm
  rw [Finset.mem_product] at hpq; exact LaurentMonom.isNonNegMonom_add (hP p hpq.1) (hQ q hpq.2)

/-- `DividesMonom a P` states `a ≤ m` componentwise for all `m ∈ P.supp`. -/
def DividesMonom {S : Type*} [Zero S] {N : Nat} (a : LaurentMonom N) (P : LaurentPoly S N) : Prop :=
  ∀ m ∈ P.supp, LaurentMonom.monomLe a m

/-- Greatest common monomial factor `X^b` of `P` (`0` when `P = 0`). -/
def greatestFactor {S : Type*} [Zero S] {N : Nat} (P : LaurentPoly S N) : LaurentMonom N :=
  if h : P.supp.Nonempty then
    ⟨fun i => (P.supp.image (fun m => m.exp i)).min' (h.image _)⟩
  else 0

/-- `greatestFactor` divides every monomial in `P.supp`. -/
theorem greatestFactor_le_of_mem {S : Type*} [Zero S] {N : Nat} {P : LaurentPoly S N}
    {m : LaurentMonom N} (hm : m ∈ P.supp) : LaurentMonom.monomLe (greatestFactor P) m := by
  have hne : P.supp.Nonempty := ⟨m, hm⟩
  intro i; simp only [greatestFactor, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hm)

/-- `greatestFactor` divides `P`. -/
theorem greatestFactor_divides {S : Type*} [Zero S] {N : Nat} (P : LaurentPoly S N) :
    DividesMonom (greatestFactor P) P := fun _ hm => greatestFactor_le_of_mem hm

/-- When `P.supp.Nonempty`, `greatestFactor P` is the unique greatest factor of `P`. -/
theorem greatestFactor_is_greatest {S : Type*} [Zero S] {N : Nat} {P : LaurentPoly S N}
    (hne : P.supp.Nonempty) :
    DividesMonom (greatestFactor P) P ∧
      ∀ a : LaurentMonom N, DividesMonom a P → LaurentMonom.monomLe a (greatestFactor P) := by
  refine ⟨greatestFactor_divides P, fun a ha i => ?_⟩
  simp only [greatestFactor, hne, ↓reduceDIte]
  refine Finset.le_min' _ _ _ fun e he => ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he
  exact ha m hm i

/-- If `P` is non-Laurent, then `greatestFactor P` is non-negative. -/
theorem isNonNegMonom_greatestFactor {S : Type*} [Zero S] {N : Nat} {P : LaurentPoly S N}
    (hP : P.IsNonLaurent) : LaurentMonom.IsNonNegMonom (greatestFactor P) := by
  by_cases hne : P.supp.Nonempty
  · intro i; simp only [greatestFactor, hne, ↓reduceDIte]
    refine Finset.le_min' _ _ _ fun e he => ?_
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp he; exact hP m hm i
  · simp [greatestFactor, hne, LaurentMonom.isNonNegMonom_zero]

/-- Contraction `[P] = P / greatestFactor P`. -/
def contract {S : Type*} [Zero S] {N : Nat} (P : LaurentPoly S N) : LaurentPoly S N where
  supp := P.supp.image (fun m => m - greatestFactor P)
  coeff k := P.coeff (k + greatestFactor P)
  mem_supp_iff k := by
    rw [Finset.mem_image, ← P.mem_supp_iff]
    constructor
    · rintro ⟨m, hm, rfl⟩; rwa [LaurentMonom.sub_add_cancel]
    · intro hmem; exact ⟨k + greatestFactor P, hmem, LaurentMonom.add_sub_cancel_right k _⟩

/-- Every contraction `[P]` is non-Laurent. -/
theorem contract_isNonLaurent {S : Type*} [Zero S] {N : Nat} (P : LaurentPoly S N) :
    (contract P).IsNonLaurent := by
  intro k hk i; dsimp [contract] at hk
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
  have hle := greatestFactor_le_of_mem hm i
  simp only [LaurentMonom.sub_exp]; omega

/-- `[zero] = zero`. -/
@[simp] theorem contract_zero (S : Type*) [Zero S] (N : Nat) :
    contract (zero S N) = zero S N := by
  ext m; rfl

/-- `[const N c] = const N c`. -/
@[simp] theorem contract_const {S : Type*} [Zero S] [DecidableEq S] (N : Nat) (c : S) :
    contract (const N c) = const N c := by
  by_cases hc : c = 0
  · subst hc; ext m; simp [contract, zero]
  · have hsupp : (const N c).supp = {0} := by simp [const, hc]
    have hgf : greatestFactor (const N c) = 0 := by
      ext i
      have hne : (const N c).supp.Nonempty := ⟨0, by simp [hsupp]⟩
      simp [greatestFactor, hne, hsupp]
    ext m; simp [contract, hgf]

/-- `[var S i] = const N 1`. -/
@[simp] theorem contract_var {S : Type*} [MonoidWithZero S] [DecidableEq S] [Nontrivial S]
    {N : Nat} (i : Fin N) : contract (var S i) = const N (1 : S) := by
  have h1 : (1 : S) ≠ 0 := one_ne_zero
  have hsupp : (var S i).supp = {LaurentMonom.unitMonom i} := by simp [var, monom, h1]
  have hgf : greatestFactor (var S i) = LaurentMonom.unitMonom i := by
    ext j
    have hne : (var S i).supp.Nonempty := ⟨LaurentMonom.unitMonom i, by simp [hsupp]⟩
    simp [greatestFactor, hne, hsupp]
  ext m; change (var S i).coeff (m + greatestFactor (var S i)) = (const N (1 : S)).coeff m
  rw [hgf]; simp only [var, coeff_monom, coeff_const]
  by_cases hm : m = 0
  · simp [hm]
  · have hne : m + LaurentMonom.unitMonom i ≠ LaurentMonom.unitMonom i := fun h =>
      hm (LaurentMonom.add_right_cancel (by simpa using h : m + LaurentMonom.unitMonom i =
        0 + LaurentMonom.unitMonom i))
    simp [hm, hne]

/-- Contraction preserves nonemptiness of `supp`. -/
theorem contract_nonempty_iff {S : Type*} [Zero S] {N : Nat} (P : LaurentPoly S N) :
    (contract P).supp.Nonempty ↔ P.supp.Nonempty := Finset.image_nonempty

/-- Fundamental contraction identity `P = [P] * greatestFactor P`. -/
theorem eq_contract_mul_greatestFactor {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (P : LaurentPoly S N) :
    P = (contract P).mul (monom S (greatestFactor P)) := by
  ext m; rw [coeff_mul_monom]; change P.coeff m = P.coeff ((m - greatestFactor P) + greatestFactor P)
  rw [LaurentMonom.sub_add_cancel]

/-- `greatestFactor` is additive on products of nonempty Laurent polynomials. -/
theorem greatestFactor_mul {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} {P₁ P₂ : LaurentPoly S N} (h₁ : P₁.supp.Nonempty) (h₂ : P₂.supp.Nonempty) :
    greatestFactor (P₁.mul P₂) = greatestFactor P₁ + greatestFactor P₂ := by
  have hprod : (P₁.mul P₂).supp.Nonempty := by
    obtain ⟨m₁, hm₁⟩ := h₁; obtain ⟨m₂, hm₂⟩ := h₂
    exact ⟨m₁ + m₂, Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_product.mpr ⟨hm₁, hm₂⟩, rfl⟩⟩
  have hdiv : DividesMonom (greatestFactor P₁ + greatestFactor P₂) (P₁.mul P₂) := by
    intro m hm i
    obtain ⟨⟨p, q⟩, hpq, hm_eq⟩ := Finset.mem_image.mp hm
    rw [Finset.mem_product] at hpq
    have hp := greatestFactor_le_of_mem hpq.1 i
    have hq := greatestFactor_le_of_mem hpq.2 i
    rw [← hm_eq, LaurentMonom.add_exp, LaurentMonom.add_exp]; omega
  have hle₁ := (greatestFactor_is_greatest hprod).2 _ hdiv
  have hle₂ : LaurentMonom.monomLe (greatestFactor (P₁.mul P₂))
      (greatestFactor P₁ + greatestFactor P₂) := by
    intro i; simp only [greatestFactor, h₁, h₂, hprod, ↓reduceDIte, LaurentMonom.add_exp]
    have he₁ := Finset.min'_mem (P₁.supp.image fun m => m.exp i) (h₁.image _)
    obtain ⟨m₁, hm₁, hmin₁⟩ := Finset.mem_image.mp he₁
    have he₂ := Finset.min'_mem (P₂.supp.image fun m => m.exp i) (h₂.image _)
    obtain ⟨m₂, hm₂, hmin₂⟩ := Finset.mem_image.mp he₂
    have hmem : m₁ + m₂ ∈ (P₁.mul P₂).supp :=
      Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_product.mpr ⟨hm₁, hm₂⟩, rfl⟩
    have hbound := greatestFactor_le_of_mem hmem i
    simp only [greatestFactor, hprod, ↓reduceDIte, LaurentMonom.add_exp] at hbound; omega
  ext i; have h1 := hle₁ i; have h2 := hle₂ i; omega

/-- Contraction commutes with multiplication: `[P₁ * P₂] = [P₁] * [P₂]`. -/
theorem contract_mul {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} {P₁ P₂ : LaurentPoly S N} (h₁ : P₁.supp.Nonempty) (h₂ : P₂.supp.Nonempty) :
    contract (P₁.mul P₂) = (contract P₁).mul (contract P₂) := by
  have hmul : P₁.mul P₂ =
      ((contract P₁).mul (contract P₂)).mul (monom S (greatestFactor P₁ + greatestFactor P₂)) := by
    conv_lhs => rw [eq_contract_mul_greatestFactor P₁, eq_contract_mul_greatestFactor P₂]
    rw [← monom_mul_monom, mul_assoc, mul_assoc]; congr 1
    rw [← mul_assoc (monom S (greatestFactor P₁)),
      mul_comm (monom S (greatestFactor P₁)) (contract P₂), mul_assoc]
  ext k; change (P₁.mul P₂).coeff (k + greatestFactor (P₁.mul P₂)) = _
  rw [greatestFactor_mul h₁ h₂]
  have hcoef := congrArg (fun R => R.coeff (k + (greatestFactor P₁ + greatestFactor P₂))) hmul
  simpa [coeff_mul_monom, LaurentMonom.add_sub_cancel_right] using hcoef

/-- `greatestFactor` of `P * X^a` shifts by `+ a` when `P.supp.Nonempty`. -/
theorem greatestFactor_mul_monom {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] [Nontrivial S] {N : Nat} {P : LaurentPoly S N}
    (hne : P.supp.Nonempty) (a : LaurentMonom N) :
    greatestFactor (P.mul (monom S a)) = greatestFactor P + a := by
  have h1 : (1 : S) ≠ 0 := one_ne_zero
  have hsupp : (monom S a).supp = {a} := by simp [monom, h1]
  have hm : (monom S a).supp.Nonempty := ⟨a, by simp [hsupp]⟩
  have hgf : greatestFactor (monom S a) = a := by
    ext i; simp only [greatestFactor, hm, ↓reduceDIte, hsupp]; simp
  rw [greatestFactor_mul hne hm, hgf]

/-- Contraction is invariant under multiplying by a single monomial (`[P * X^a] = [P]`). -/
theorem contract_mul_monom {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] [Nontrivial S] {N : Nat} (P : LaurentPoly S N) (a : LaurentMonom N) :
    contract (P.mul (monom S a)) = contract P := by
  by_cases hne : P.supp.Nonempty
  · ext k; change (P.mul (monom S a)).coeff (k + greatestFactor (P.mul (monom S a))) = _
    rw [greatestFactor_mul_monom hne a, ← LaurentMonom.add_assoc, coeff_mul_monom,
      LaurentMonom.add_sub_cancel_right]; rfl
  · have hP0 : P = zero S N := by
      ext m; have hm : m ∉ P.supp := fun h => hne ⟨m, h⟩
      rw [zero]; exact not_not.mp (mt (P.mem_supp_iff m).mpr hm)
    subst hP0; simp

/-- **Property `(*)` (Divisibility):** `X^a ∣ P₁ + P₂ ↔ X^a ∣ P₁ ∧ X^a ∣ P₂`. -/
theorem property_star_divides_add {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (a : LaurentMonom N) (P₁ P₂ : LaurentPoly S N) :
    DividesMonom a (P₁.add P₂) ↔ DividesMonom a P₁ ∧ DividesMonom a P₂ := by
  constructor
  · intro h; exact ⟨fun m hm => h m (Finset.mem_union_left _ hm),
      fun m hm => h m (Finset.mem_union_right _ hm)⟩
  · rintro ⟨h1, h2⟩ m hm; rcases Finset.mem_union.mp hm with hm1 | hm2
    · exact h1 m hm1
    · exact h2 m hm2

/-- **Property `(*)` (Greatest-Factor):** `greatestFactor (P₁ + P₂) = min (gf P₁) (gf P₂)`. -/
theorem property_star_greatestFactor_add {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} {P₁ P₂ : LaurentPoly S N}
    (h₁ : P₁.supp.Nonempty) (h₂ : P₂.supp.Nonempty) :
    LaurentMonom.monomLe (greatestFactor (P₁.add P₂)) (greatestFactor P₁) ∧
      LaurentMonom.monomLe (greatestFactor (P₁.add P₂)) (greatestFactor P₂) ∧
      greatestFactor (P₁.add P₂) =
        LaurentMonom.monomMin (greatestFactor P₁) (greatestFactor P₂) := by
  have h12 : (P₁.add P₂).supp.Nonempty := by
    obtain ⟨m, hm⟩ := h₁; exact ⟨m, Finset.mem_union_left _ hm⟩
  have ⟨hd₁, hd₂⟩ := (property_star_divides_add _ P₁ P₂).mp (greatestFactor_divides _)
  have hle₁ := (greatestFactor_is_greatest h₁).2 _ hd₁
  have hle₂ := (greatestFactor_is_greatest h₂).2 _ hd₂
  have hmin_div : DividesMonom
      (LaurentMonom.monomMin (greatestFactor P₁) (greatestFactor P₂)) (P₁.add P₂) := by
    rw [property_star_divides_add]
    exact ⟨fun m hm i => le_trans (min_le_left _ _) (greatestFactor_le_of_mem hm i),
      fun m hm i => le_trans (min_le_right _ _) (greatestFactor_le_of_mem hm i)⟩
  have hge := (greatestFactor_is_greatest h12).2 _ hmin_div
  refine ⟨hle₁, hle₂, ?_⟩; ext i
  have ha := hge i; dsimp [LaurentMonom.monomMin] at ha ⊢
  exact le_antisymm (le_min (hle₁ i) (hle₂ i)) ha

/-- Contraction identity for nonempty sums `[P₁ + P₂] = (M₁/M) * [P₁] + (M₂/M) * [P₂]`. -/
theorem contract_add_nonempty {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} {P₁ P₂ : LaurentPoly S N} (_h₁ : P₁.supp.Nonempty) (_h₂ : P₂.supp.Nonempty) :
    let M := greatestFactor (P₁.add P₂)
    contract (P₁.add P₂) =
      ((monom S (greatestFactor P₁ - M)).mul (contract P₁)).add
        ((monom S (greatestFactor P₂ - M)).mul (contract P₂)) := by
  intro M
  have h12 : P₁.add P₂ =
      (((monom S (greatestFactor P₁ - M)).mul (contract P₁)).add
        ((monom S (greatestFactor P₂ - M)).mul (contract P₂))).mul (monom S M) := by
    rw [right_distrib]
    have hA : ((monom S (greatestFactor P₁ - M)).mul (contract P₁)).mul (monom S M) = P₁ := by
      rw [mul_comm (monom S (greatestFactor P₁ - M)) (contract P₁), mul_assoc, monom_mul_monom,
        LaurentMonom.sub_add_cancel]
      exact (eq_contract_mul_greatestFactor P₁).symm
    have hB : ((monom S (greatestFactor P₂ - M)).mul (contract P₂)).mul (monom S M) = P₂ := by
      rw [mul_comm (monom S (greatestFactor P₂ - M)) (contract P₂), mul_assoc, monom_mul_monom,
        LaurentMonom.sub_add_cancel]
      exact (eq_contract_mul_greatestFactor P₂).symm
    rw [hA, hB]
  ext k; change (P₁.add P₂).coeff (k + M) = _
  have hcoef := congrArg (fun R => R.coeff (k + M)) h12
  simpa [coeff_mul_monom, LaurentMonom.add_sub_cancel_right] using hcoef

/-- Unconditional Property `(*)` across `Nat`, `NNRat`, `TropMinRat`, and `TropMaxRat`. -/
theorem property_star_unconditional_semirings {N : Nat} :
    (∀ (a : LaurentMonom N) (P₁ P₂ : LaurentPoly Nat N),
      DividesMonom a (P₁.add P₂) ↔ DividesMonom a P₁ ∧ DividesMonom a P₂) ∧
    (∀ (a : LaurentMonom N) (P₁ P₂ : LaurentPoly NNRat N),
      DividesMonom a (P₁.add P₂) ↔ DividesMonom a P₁ ∧ DividesMonom a P₂) ∧
    (∀ (a : LaurentMonom N) (P₁ P₂ : LaurentPoly TropMinRat N),
      DividesMonom a (P₁.add P₂) ↔ DividesMonom a P₁ ∧ DividesMonom a P₂) ∧
    (∀ (a : LaurentMonom N) (P₁ P₂ : LaurentPoly TropMaxRat N),
      DividesMonom a (P₁.add P₂) ↔ DividesMonom a P₁ ∧ DividesMonom a P₂) :=
  ⟨property_star_divides_add, property_star_divides_add,
   property_star_divides_add, property_star_divides_add⟩

/-- Subtraction counterexample for Property `(*)`: `(x + y) + (x - y) = 2x` in `ℤ[x, y]`. -/
theorem property_star_fails_with_subtraction :
    ∃ (c₁ c₂ cSum : LaurentMonom 2 → Int),
      let xM : LaurentMonom 2 := LaurentMonom.unitMonom 0
      let yM : LaurentMonom 2 := LaurentMonom.unitMonom 1
      (∀ m, cSum m = c₁ m + c₂ m) ∧
      (∀ m, cSum m ≠ 0 → LaurentMonom.monomLe xM m) ∧
      (c₁ yM ≠ 0 ∧ ¬ LaurentMonom.monomLe xM yM) ∧
      (c₂ yM ≠ 0 ∧ ¬ LaurentMonom.monomLe xM yM) := by
  let xM : LaurentMonom 2 := LaurentMonom.unitMonom 0
  let yM : LaurentMonom 2 := LaurentMonom.unitMonom 1
  let c₁ : LaurentMonom 2 → Int := fun m => if m = xM then 1 else if m = yM then 1 else 0
  let c₂ : LaurentMonom 2 → Int := fun m => if m = xM then 1 else if m = yM then -1 else 0
  refine ⟨c₁, c₂, fun m => c₁ m + c₂ m, fun _ => rfl, ?_, ?_, ?_⟩
  · intro m hm; dsimp [c₁, c₂] at hm
    by_cases hx : m = xM
    · rw [hx]; intro i; exact le_refl _
    · have hxy : yM ≠ xM := by decide
      by_cases hy : m = yM
      · subst hy; simp [hx, hxy] at hm
      · simp [hx, hy] at hm
  · exact ⟨by decide, fun h => by have := h 0; revert this; decide⟩
  · exact ⟨by decide, fun h => by have := h 0; revert this; decide⟩

/-- Evaluate a Laurent monomial at `(x, rx)`. -/
def evalLaurentMonom {S : Type*} [CommSemiring S] {N : Nat}
    (x rx : Fin N → S) (m : LaurentMonom N) : S :=
  ∏ i : Fin N, if 0 ≤ m.exp i then (x i) ^ (m.exp i).toNat else (rx i) ^ (-m.exp i).toNat

/-- Evaluate a non-negative monomial using only `x : Fin N → S`. -/
def evalNonNegMonom {S : Type*} [CommSemiring S] {N : Nat}
    (x : Fin N → S) (m : LaurentMonom N) : S :=
  ∏ i : Fin N, (x i) ^ (m.exp i).toNat

/-- Integer power split identity when `u * v = 1`. -/
theorem unit_pow_int_add {S : Type*} [CommSemiring S] {u v : S} (huv : u * v = 1) (a b : Int) :
    (if 0 ≤ a + b then u ^ (a + b).toNat else v ^ (-(a + b)).toNat) =
      (if 0 ≤ a then u ^ a.toNat else v ^ (-a).toNat) *
      (if 0 ≤ b then u ^ b.toNat else v ^ (-b).toNat) := by
  have cancel_pow : ∀ (p q : Nat), u ^ (p + q) * v ^ q = u ^ p ∧ u ^ q * v ^ (p + q) = v ^ p := by
    intro p q; induction q with
    | zero => simp
    | succ q ih =>
        have h1 : u ^ (p + (q + 1)) * v ^ (q + 1) = (u ^ (p + q) * v ^ q) * (u * v) := by
          rw [← Nat.add_assoc, pow_succ, pow_succ]; ring
        have h2 : u ^ (q + 1) * v ^ (p + (q + 1)) = (u ^ q * v ^ (p + q)) * (u * v) := by
          rw [← Nat.add_assoc, pow_succ, pow_succ]; ring
        rw [h1, ih.1, huv, _root_.mul_one, h2, ih.2, huv, _root_.mul_one]; exact ⟨rfl, rfl⟩
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a + b := by omega
    have hto : (a + b).toNat = a.toNat + b.toNat := by omega
    simp [ha, hb, hab, hto, pow_add]
  · by_cases hab : 0 ≤ a + b
    · have h1 : a.toNat = (a + b).toNat + (-b).toNat := by omega
      simp only [ha, hb, hab, ↓reduceIte, h1]; exact (cancel_pow _ _).1.symm
    · have h1 : (-b).toNat = (-(a + b)).toNat + a.toNat := by omega
      simp only [ha, hb, hab, ↓reduceIte, h1]; exact (cancel_pow _ _).2.symm
  · by_cases hab : 0 ≤ a + b
    · have h1 : b.toNat = (a + b).toNat + (-a).toNat := by omega
      simp only [ha, hb, hab, ↓reduceIte, h1, _root_.mul_comm (v ^ (-a).toNat)]
      exact (cancel_pow _ _).1.symm
    · have h1 : (-a).toNat = (-(a + b)).toNat + b.toNat := by omega
      simp only [ha, hb, hab, ↓reduceIte, h1, _root_.mul_comm (v ^ _)]
      exact (cancel_pow _ _).2.symm
  · have hab : ¬ (0 ≤ a + b) := by omega
    have hto : (-(a + b)).toNat = (-a).toNat + (-b).toNat := by omega
    simp only [ha, hb, hab, ↓reduceIte]
    rw [show (-(a + b)).toNat = (-a).toNat + (-b).toNat from hto, pow_add]

/-- Multiplicativity of `evalLaurentMonom` under `∀ i, x i * rx i = 1`. -/
theorem evalLaurentMonom_add {S : Type*} [CommSemiring S] {N : Nat}
    {x rx : Fin N → S} (hinv : ∀ i, x i * rx i = 1) (a b : LaurentMonom N) :
    evalLaurentMonom x rx (a + b) = evalLaurentMonom x rx a * evalLaurentMonom x rx b := by
  unfold evalLaurentMonom; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => unit_pow_int_add (hinv i) (a.exp i) (b.exp i)

/-- `evalNonNegMonom` agrees with `evalLaurentMonom` on non-negative monomials. -/
theorem evalNonNegMonom_eq_evalLaurentMonom {S : Type*} [CommSemiring S] {N : Nat}
    (x rx : Fin N → S) {m : LaurentMonom N} (hm : LaurentMonom.IsNonNegMonom m) :
    evalNonNegMonom x m = evalLaurentMonom x rx m :=
  Finset.prod_congr rfl fun i _ => by simp [evalNonNegMonom, evalLaurentMonom, hm i]

/-- Multiplicativity of `evalNonNegMonom` on non-negative monomials. -/
theorem evalNonNegMonom_add {S : Type*} [CommSemiring S] {N : Nat} (x : Fin N → S)
    {a b : LaurentMonom N} (ha : LaurentMonom.IsNonNegMonom a) (hb : LaurentMonom.IsNonNegMonom b) :
    evalNonNegMonom x (a + b) = evalNonNegMonom x a * evalNonNegMonom x b := by
  unfold evalNonNegMonom; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hto : ((a + b).exp i).toNat = (a.exp i).toNat + (b.exp i).toNat := by
    have := ha i; have := hb i; simp; omega
  rw [hto, pow_add]

/-- Evaluate `LaurentPoly S N` at `(x, rx)`. -/
def eval {S : Type*} [CommSemiring S] {N : Nat} (P : LaurentPoly S N) (x rx : Fin N → S) : S :=
  ∑ m ∈ P.supp, P.coeff m * evalLaurentMonom x rx m

/-- Evaluate `LaurentPoly S N` using only `x : Fin N → S`. -/
def evalNonNeg {S : Type*} [CommSemiring S] {N : Nat} (P : LaurentPoly S N) (x : Fin N → S) : S :=
  ∑ m ∈ P.supp, P.coeff m * evalNonNegMonom x m

/-- Shared evaluation helper over any monomial evaluator `φ : LaurentMonom N → S`. -/
theorem sum_coeff_mul_subset {S : Type*} [CommSemiring S] {N : Nat}
    (P : LaurentPoly S N) {A : Finset (LaurentMonom N)} (hA : P.supp ⊆ A) (φ : LaurentMonom N → S) :
    ∑ m ∈ P.supp, P.coeff m * φ m = ∑ m ∈ A, P.coeff m * φ m := by
  rw [← Finset.sum_subset hA]
  intro m _ hm; have h0 : P.coeff m = 0 := not_not.mp (mt (P.mem_supp_iff m).mpr hm); simp [h0]

/-- Shared multiplication evaluation lemma whenever `φ` is multiplicative on `P.supp × Q.supp`. -/
theorem sum_coeff_mul_prod {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q : LaurentPoly S N) (φ : LaurentMonom N → S)
    (hφ : ∀ p ∈ P.supp, ∀ q ∈ Q.supp, φ (p + q) = φ p * φ q) :
    (∑ m ∈ (P.mul Q).supp, (P.mul Q).coeff m * φ m) =
      (∑ p ∈ P.supp, P.coeff p * φ p) * (∑ q ∈ Q.supp, Q.coeff q * φ q) := by
  have hL : (∑ m ∈ (P.mul Q).supp, (P.mul Q).coeff m * φ m) =
      ∑ p ∈ P.supp, ∑ q ∈ Q.supp, (P.coeff p * Q.coeff q) * φ (p + q) := by
    have hsplit : ∀ m ∈ (P.mul Q).supp,
        (P.mul Q).coeff m * φ m =
          ∑ p ∈ P.supp, ∑ q ∈ Q.supp,
            if p + q = m then (P.coeff p * Q.coeff q) * φ (p + q) else 0 := by
      intro m _
      change (∑ p ∈ P.supp, ∑ q ∈ Q.supp,
          if p + q = m then P.coeff p * Q.coeff q else 0) * φ m = _
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => by
        split_ifs with heq <;> simp [heq]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hp => ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hmem : p + q ∈ (P.mul Q).supp :=
      Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩
    rw [Finset.sum_eq_single (p + q)]
    · simp
    · intro m _ hne; simp [Ne.symm hne]
    · intro hnot; exact False.elim (hnot hmem)
  rw [hL, Finset.sum_mul]; refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q hq => ?_
  rw [hφ p hp q hq]; ring

/-- `eval` commutes with `add`. -/
theorem eval_add {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q : LaurentPoly S N) (x rx : Fin N → S) :
    (P.add Q).eval x rx = P.eval x rx + Q.eval x rx := by
  unfold eval
  rw [sum_coeff_mul_subset (P.add Q) (Finset.Subset.refl (P.add Q).supp),
    sum_coeff_mul_subset P (Finset.subset_union_left : P.supp ⊆ P.supp ∪ Q.supp),
    sum_coeff_mul_subset Q (Finset.subset_union_right : Q.supp ⊆ P.supp ∪ Q.supp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by simp [_root_.add_mul]

/-- `eval` commutes with `mul` whenever `∀ i, x i * rx i = 1`. -/
theorem eval_mul {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q : LaurentPoly S N) {x rx : Fin N → S} (hinv : ∀ i, x i * rx i = 1) :
    (P.mul Q).eval x rx = P.eval x rx * Q.eval x rx :=
  sum_coeff_mul_prod P Q (evalLaurentMonom x rx) fun p _ q _ => evalLaurentMonom_add hinv p q

/-- `evalNonNeg` agrees with `eval` on non-Laurent polynomials. -/
theorem evalNonNeg_eq_eval {S : Type*} [CommSemiring S] {N : Nat}
    {P : LaurentPoly S N} (hP : P.IsNonLaurent) (x rx : Fin N → S) :
    P.evalNonNeg x = P.eval x rx :=
  Finset.sum_congr rfl fun m hm => by rw [evalNonNegMonom_eq_evalLaurentMonom x rx (hP m hm)]

/-- Evaluating `const N c` via `eval` gives `c`. -/
@[simp] theorem eval_const {S : Type*} [CommSemiring S] [DecidableEq S] {N : Nat}
    (c : S) (x rx : Fin N → S) : (const N c).eval x rx = c := by
  unfold eval; by_cases hc : c = 0 <;> simp [const, hc, evalLaurentMonom]
/-- Evaluating `const N c` via `evalNonNeg` gives `c`. -/
@[simp] theorem evalNonNeg_const {S : Type*} [CommSemiring S] [DecidableEq S] {N : Nat}
    (c : S) (x : Fin N → S) : (const N c).evalNonNeg x = c := by
  rw [evalNonNeg_eq_eval (isNonLaurent_const c) x x, eval_const]
/-- Evaluating `monom S a` via `eval` gives `evalLaurentMonom x rx a`. -/
@[simp] theorem eval_monom {S : Type*} [CommSemiring S] [DecidableEq S] {N : Nat}
    (a : LaurentMonom N) (x rx : Fin N → S) : (monom S a).eval x rx = evalLaurentMonom x rx a := by
  unfold eval; by_cases h1 : (1 : S) = 0
  · have hzero : ∀ y : S, y = 0 := fun y => by rw [← _root_.mul_one y, h1, MulZeroClass.mul_zero]
    simp [monom, h1]; exact (hzero _).symm
  · simp [monom, h1]
/-- Evaluating `monom S a` via `evalNonNeg` gives `evalNonNegMonom x a`. -/
@[simp] theorem evalNonNeg_monom {S : Type*} [CommSemiring S] [DecidableEq S] {N : Nat}
    (a : LaurentMonom N) (x : Fin N → S) : (monom S a).evalNonNeg x = evalNonNegMonom x a := by
  unfold evalNonNeg; by_cases h1 : (1 : S) = 0
  · have hzero : ∀ y : S, y = 0 := fun y => by rw [← _root_.mul_one y, h1, MulZeroClass.mul_zero]
    simp [monom, h1]; exact (hzero _).symm
  · simp [monom, h1]
/-- `evalNonNeg` commutes with `add`. -/
theorem evalNonNeg_add {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (P Q : LaurentPoly S N) (x : Fin N → S) :
    (P.add Q).evalNonNeg x = P.evalNonNeg x + Q.evalNonNeg x := by
  unfold evalNonNeg
  rw [sum_coeff_mul_subset (P.add Q) (Finset.Subset.refl (P.add Q).supp),
    sum_coeff_mul_subset P (Finset.subset_union_left : P.supp ⊆ P.supp ∪ Q.supp),
    sum_coeff_mul_subset Q (Finset.subset_union_right : Q.supp ⊆ P.supp ∪ Q.supp),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => by simp [_root_.add_mul]
/-- `evalNonNeg` commutes with `mul` on non-Laurent polynomials. -/
theorem evalNonNeg_mul {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} {P Q : LaurentPoly S N} (hP : P.IsNonLaurent) (hQ : Q.IsNonLaurent)
    (x : Fin N → S) : (P.mul Q).evalNonNeg x = P.evalNonNeg x * Q.evalNonNeg x :=
  sum_coeff_mul_prod P Q (evalNonNegMonom x) fun p hp q hq =>
    evalNonNegMonom_add x (hP p hp) (hQ q hq)

end LaurentPoly

/-! ## Section 3: Reciprocal & Non-Reciprocal Straight-Line Circuits -/

/-- Input or internal gate wire in a `(+, ·, x_i⁻¹)` circuit `RecipCirc S N`. -/
inductive RecipWire (S : Type*) (N : Nat) where
  -- Constant input `c : S`.
  | const (c : S)
  -- Variable input `x_i`.
  | var (i : Fin N)
  -- Reciprocal variable input `x_i⁻¹`.
  | recipVar (i : Fin N)
  -- Internal gate wire at topological index `idx`.
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Binary gate (`add` or `mul`) in a `(+, ·, x_i⁻¹)` circuit. -/
inductive RecipGate (S : Type*) (N : Nat) where
  -- Semiring addition gate.
  | add (l r : RecipWire S N)
  -- Semiring multiplication gate.
  | mul (l r : RecipWire S N)
  deriving DecidableEq, Repr

/-- Straight-line `(+, ·, x_i⁻¹)` circuit over semiring `S` and `N` variables. -/
structure RecipCirc (S : Type*) (N : Nat) where
  -- Topologically ordered list of binary gates.
  gates : List (RecipGate S N)
  -- Designated output wire.
  output : RecipWire S N
  deriving DecidableEq, Repr

/-- Gate count (`C.gates.length`) of a `RecipCirc`. -/
def RecipCirc.size {S : Type*} {N : Nat} (C : RecipCirc S N) : Nat := C.gates.length

/-- Wire index validity check against `bound`. -/
def RecipWire.valid {S : Type*} {N : Nat} (bound : Nat) : RecipWire S N → Bool
  | .const _ => true | .var _ => true | .recipVar _ => true | .gate idx => decide (idx < bound)
/-- Gate input validity check against `bound`. -/
def RecipGate.valid {S : Type*} {N : Nat} (bound : Nat) : RecipGate S N → Bool
  | .add l r => l.valid bound && r.valid bound | .mul l r => l.valid bound && r.valid bound
/-- Topological acyclicity well-formedness of a `RecipCirc`. -/
def RecipCirc.WellFormed {S : Type*} {N : Nat} (C : RecipCirc S N) : Prop :=
  C.output.valid C.gates.length = true ∧
    ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true
/-- Predicate asserting every constant in a `RecipWire` satisfies `P`. -/
def RecipWire.ConstsSatisfy {S : Type*} {N : Nat} (P : S → Prop) : RecipWire S N → Prop
  | .const c => P c | .var _ => True | .recipVar _ => True | .gate _ => True
/-- Predicate asserting every constant in a `RecipGate` satisfies `P`. -/
def RecipGate.ConstsSatisfy {S : Type*} {N : Nat} (P : S → Prop) : RecipGate S N → Prop
  | .add l r => l.ConstsSatisfy P ∧ r.ConstsSatisfy P
  | .mul l r => l.ConstsSatisfy P ∧ r.ConstsSatisfy P
/-- Predicate asserting every constant in a `RecipCirc` satisfies `P`. -/
def RecipCirc.ConstsSatisfy {S : Type*} {N : Nat} (P : S → Prop) (C : RecipCirc S N) : Prop :=
  C.output.ConstsSatisfy P ∧ ∀ g ∈ C.gates, g.ConstsSatisfy P
/-- Evaluate a `RecipWire` at `(x, rx)` given prior gate values `vals`. -/
def RecipWire.eval {S : Type*} [CommSemiring S] {N : Nat}
    (x rx : Fin N → S) (vals : List S) : RecipWire S N → S
  | .const c => c | .var i => x i | .recipVar i => rx i | .gate idx => vals.getD idx 0
/-- Evaluate a `RecipGate` at `(x, rx)` given prior gate values `vals`. -/
def RecipGate.eval {S : Type*} [CommSemiring S] {N : Nat}
    (x rx : Fin N → S) (vals : List S) : RecipGate S N → S
  | .add l r => l.eval x rx vals + r.eval x rx vals
  | .mul l r => l.eval x rx vals * r.eval x rx vals
/-- Fold-evaluate a `List (RecipGate S N)`. -/
def evalRecipGates {S : Type*} [CommSemiring S] {N : Nat}
    (x rx : Fin N → S) (gs : List (RecipGate S N)) (acc : List S) : List S :=
  gs.foldl (fun vals g => vals ++ [g.eval x rx vals]) acc
/-- Evaluate a `RecipCirc` at `(x, rx)`. -/
def evalRecipCirc {S : Type*} [CommSemiring S] {N : Nat}
    (C : RecipCirc S N) (x rx : Fin N → S) : S :=
  C.output.eval x rx (evalRecipGates x rx C.gates [])
/-- Formal `LaurentPoly` computed at a `RecipWire`. -/
def RecipWire.formalPoly {S : Type*} [CommSemiring S] [DecidableEq S] {N : Nat}
    (polys : List (LaurentPoly S N)) : RecipWire S N → LaurentPoly S N
  | .const c => LaurentPoly.const N c | .var i => LaurentPoly.var S i
  | .recipVar i => LaurentPoly.recipVarPoly S i | .gate idx => polys.getD idx (LaurentPoly.zero S N)
/-- Formal `LaurentPoly` computed at a `RecipGate`. -/
def RecipGate.formalPoly {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (polys : List (LaurentPoly S N)) : RecipGate S N → LaurentPoly S N
  | .add l r => (l.formalPoly polys).add (r.formalPoly polys)
  | .mul l r => (l.formalPoly polys).mul (r.formalPoly polys)

/-- Fold formal `LaurentPoly`s along a `RecipGate` list. -/
def formalPolyRecipGates {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (gs : List (RecipGate S N)) (acc : List (LaurentPoly S N)) :
    List (LaurentPoly S N) :=
  gs.foldl (fun polys g => polys ++ [g.formalPoly polys]) acc

/-- Formal `LaurentPoly` produced by a `RecipCirc`. -/
def RecipCirc.formalPoly {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (C : RecipCirc S N) : LaurentPoly S N :=
  C.output.formalPoly (formalPolyRecipGates C.gates [])

/-- Length of `formalPolyRecipGates gs acc`. -/
theorem formalPolyRecipGates_length {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} :
    ∀ (gs : List (RecipGate S N)) (acc : List (LaurentPoly S N)),
      (formalPolyRecipGates gs acc).length = acc.length + gs.length
  | [], _ => rfl
  | g :: gs, acc => by
      change (formalPolyRecipGates gs (acc ++ [g.formalPoly acc])).length = _
      rw [formalPolyRecipGates_length gs (acc ++ [g.formalPoly acc]),
        List.length_append, List.length_singleton]; simp only [List.length_cons]; omega
/-- Prefix invariance for `formalPolyRecipGates`. -/
theorem formalPolyRecipGates_getElem?_prefix {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} :
    ∀ (gs : List (RecipGate S N)) (acc : List (LaurentPoly S N)) (i : Nat),
      i < acc.length → (formalPolyRecipGates gs acc)[i]? = acc[i]?
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      have hi' : i < (acc ++ [g.formalPoly acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      change (formalPolyRecipGates gs (acc ++ [g.formalPoly acc]))[i]? = acc[i]?
      rw [formalPolyRecipGates_getElem?_prefix gs (acc ++ [g.formalPoly acc]) i hi',
        List.getElem?_append_left hi]
/-- `formalPolyRecipGates` commutes with append. -/
theorem formalPolyRecipGates_append {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (gs₁ gs₂ : List (RecipGate S N))
    (acc : List (LaurentPoly S N)) :
    formalPolyRecipGates (gs₁ ++ gs₂) acc =
      formalPolyRecipGates gs₂ (formalPolyRecipGates gs₁ acc) :=
  List.foldl_append
/-- Reading index `gs.length` after appending `[g]` gives `g.formalPoly (formalPolyRecipGates gs [])`. -/
theorem formalPolyRecipGates_snoc_getD {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (gs : List (RecipGate S N)) (g : RecipGate S N) :
    (formalPolyRecipGates (gs ++ [g]) []).getD gs.length (LaurentPoly.zero S N) =
      g.formalPoly (formalPolyRecipGates gs []) := by
  rw [formalPolyRecipGates_append]
  have hlen : (formalPolyRecipGates gs []).length = gs.length := by
    rw [formalPolyRecipGates_length, List.length_nil, Nat.zero_add]
  change (formalPolyRecipGates gs [] ++ [g.formalPoly (formalPolyRecipGates gs [])]).getD
    gs.length _ = _
  simp [List.getD_eq_getElem?_getD, hlen]
/-- Prefix invariance for `RecipWire.formalPoly` under appending `gs₂`. -/
theorem RecipWire.formalPoly_append {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (gs₁ gs₂ : List (RecipGate S N))
    {w : RecipWire S N} (hw : w.valid gs₁.length = true) :
    w.formalPoly (formalPolyRecipGates (gs₁ ++ gs₂) []) =
      w.formalPoly (formalPolyRecipGates gs₁ []) := by
  rw [formalPolyRecipGates_append]
  cases w with
  | const _ => rfl | var _ => rfl | recipVar _ => rfl
  | gate idx =>
      have hidx : idx < (formalPolyRecipGates gs₁ []).length := by
        rw [formalPolyRecipGates_length, List.length_nil, Nat.zero_add]
        exact of_decide_eq_true hw
      simp only [RecipWire.formalPoly, List.getD_eq_getElem?_getD]
      rw [formalPolyRecipGates_getElem?_prefix gs₂ _ idx hidx]
/-- `RecipWire.formalPoly` evaluates identically to `RecipWire.eval`. -/
theorem recipWire_formalPoly_eval {S : Type*} [CommSemiring S] [DecidableEq S] {N : Nat}
    (x rx : Fin N → S) (polys : List (LaurentPoly S N)) (w : RecipWire S N) :
    (w.formalPoly polys).eval x rx = w.eval x rx (polys.map fun P => P.eval x rx) := by
  cases w with
  | const c => simp [RecipWire.formalPoly, RecipWire.eval]
  | var i =>
      simp only [RecipWire.formalPoly, LaurentPoly.var, LaurentPoly.eval_monom,
        RecipWire.eval, LaurentPoly.evalLaurentMonom, LaurentMonom.unitMonom]
      rw [Finset.prod_eq_single i] <;> simp_all
  | recipVar i =>
      simp only [RecipWire.formalPoly, LaurentPoly.recipVarPoly, LaurentPoly.eval_monom,
        RecipWire.eval, LaurentPoly.evalLaurentMonom, LaurentMonom.negUnitMonom]
      rw [Finset.prod_eq_single i] <;> simp_all
  | gate idx =>
      simp only [RecipWire.formalPoly, RecipWire.eval]
      induction polys generalizing idx with
      | nil => simp [List.getD, LaurentPoly.zero, LaurentPoly.eval]
      | cons P Ps ih =>
          cases idx with | zero => simp [List.getD] | succ k => simpa [List.getD] using ih k

/-- `formalPolyRecipGates` commutes with evaluation when `∀ i, x i * rx i = 1`. -/
theorem formalPolyRecipGates_eval {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} {x rx : Fin N → S} (hinv : ∀ i, x i * rx i = 1) :
    ∀ (gs : List (RecipGate S N)) (acc : List (LaurentPoly S N)),
      (formalPolyRecipGates gs acc).map (fun P => P.eval x rx) =
        evalRecipGates x rx gs (acc.map fun P => P.eval x rx)
  | [], _ => rfl
  | g :: gs, acc => by
      have hg : (g.formalPoly acc).eval x rx = g.eval x rx (acc.map fun P => P.eval x rx) := by
        cases g with
        | add l r =>
            simp only [RecipGate.formalPoly, RecipGate.eval]
            rw [LaurentPoly.eval_add, recipWire_formalPoly_eval, recipWire_formalPoly_eval]
        | mul l r =>
            simp only [RecipGate.formalPoly, RecipGate.eval]
            rw [LaurentPoly.eval_mul _ _ hinv, recipWire_formalPoly_eval,
              recipWire_formalPoly_eval]
      change (formalPolyRecipGates gs (acc ++ [g.formalPoly acc])).map _ =
        evalRecipGates x rx gs ((acc.map _) ++ [g.eval x rx (acc.map _)])
      rw [formalPolyRecipGates_eval hinv gs (acc ++ [g.formalPoly acc]),
        List.map_append, List.map_singleton, hg]

/-- **Reciprocal Circuit Evaluation Soundness:** `evalRecipCirc C x rx = C.formalPoly.eval x rx`
when `∀ i, x i * rx i = 1`. -/
theorem evalRecipCirc_eq_formalPoly_eval {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (C : RecipCirc S N) {x rx : Fin N → S}
    (hinv : ∀ i, x i * rx i = 1) :
    evalRecipCirc C x rx = C.formalPoly.eval x rx := by
  unfold evalRecipCirc RecipCirc.formalPoly
  rw [recipWire_formalPoly_eval, formalPolyRecipGates_eval hinv C.gates []]; rfl

/-- Input or internal gate wire in a reciprocal-free `(+, ·)` circuit `PlusMulCirc S N`. -/
inductive PlusMulWire (S : Type*) (N : Nat) where
  -- Constant input `c : S`.
  | const (c : S)
  -- Variable input `x_i`.
  | var (i : Fin N)
  -- Internal gate wire at topological index `idx`.
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Binary gate (`add` or `mul`) in a reciprocal-free `(+, ·)` circuit. -/
inductive PlusMulGate (S : Type*) (N : Nat) where
  -- Semiring addition gate.
  | add (l r : PlusMulWire S N)
  -- Semiring multiplication gate.
  | mul (l r : PlusMulWire S N)
  deriving DecidableEq, Repr

/-- Reciprocal-free straight-line `(+, ·)` circuit over semiring `S` and `N` variables. -/
structure PlusMulCirc (S : Type*) (N : Nat) where
  -- Topologically ordered list of binary gates.
  gates : List (PlusMulGate S N)
  -- Designated output wire.
  output : PlusMulWire S N
  deriving DecidableEq, Repr

/-- Two-output `(+, ·)` circuit producing a pair `(P, M)`. -/
structure PlusMulPairCirc (S : Type*) (N : Nat) where
  -- Shared topologically ordered list of binary gates.
  gates : List (PlusMulGate S N)
  -- Numerator output wire (`P`).
  outP : PlusMulWire S N
  -- Monomial denominator output wire (`M`).
  outM : PlusMulWire S N
  deriving DecidableEq, Repr

/-- Gate count of a `PlusMulCirc`. -/
def PlusMulCirc.size {S : Type*} {N : Nat} (C : PlusMulCirc S N) : Nat := C.gates.length

/-- Wire index validity check against `bound`. -/
def PlusMulWire.valid {S : Type*} {N : Nat} (bound : Nat) : PlusMulWire S N → Bool
  | .const _ => true | .var _ => true | .gate idx => decide (idx < bound)
/-- Gate input validity check against `bound`. -/
def PlusMulGate.valid {S : Type*} {N : Nat} (bound : Nat) : PlusMulGate S N → Bool
  | .add l r => l.valid bound && r.valid bound | .mul l r => l.valid bound && r.valid bound
/-- Topological acyclicity well-formedness of a `PlusMulCirc`. -/
def PlusMulCirc.WellFormed {S : Type*} {N : Nat} (C : PlusMulCirc S N) : Prop :=
  C.output.valid C.gates.length = true ∧
    ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true
/-- Topological acyclicity well-formedness of a `PlusMulPairCirc`. -/
def PlusMulPairCirc.WellFormed {S : Type*} {N : Nat} (C : PlusMulPairCirc S N) : Prop :=
  C.outP.valid C.gates.length = true ∧ C.outM.valid C.gates.length = true ∧
    ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true
/-- Local validity invariant starting at index offset `base`. -/
def GatesValidFrom {S : Type*} {N : Nat} (base : Nat) (gs : List (PlusMulGate S N)) : Prop :=
  ∀ (j : Nat) (hj : j < gs.length), gs[j].valid (base + j) = true
/-- Monotonicity of `PlusMulWire.valid`. -/
theorem PlusMulWire.valid_mono {S : Type*} {N : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {w : PlusMulWire S N}, w.valid b₁ = true → w.valid b₂ = true
  | .const _, h => h | .var _, h => h
  | .gate _, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hle)
/-- Monotonicity of `PlusMulGate.valid`. -/
theorem PlusMulGate.valid_mono {S : Type*} {N : Nat} {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) :
    ∀ {g : PlusMulGate S N}, g.valid b₁ = true → g.valid b₂ = true
  | .add l r, h => by simp only [valid, Bool.and_eq_true] at h ⊢; exact ⟨l.valid_mono hle h.1, r.valid_mono hle h.2⟩
  | .mul l r, h => by simp only [valid, Bool.and_eq_true] at h ⊢; exact ⟨l.valid_mono hle h.1, r.valid_mono hle h.2⟩
/-- `GatesValidFrom` composes cleanly under list append. -/
theorem gatesValidFrom_append {S : Type*} {N : Nat} {b : Nat}
    {g₁ g₂ : List (PlusMulGate S N)} (h₁ : GatesValidFrom b g₁)
    (h₂ : GatesValidFrom (b + g₁.length) g₂) : GatesValidFrom b (g₁ ++ g₂) := by
  intro j hj
  by_cases hlt : j < g₁.length
  · rw [List.getElem_append_left hlt]; exact h₁ j hlt
  · have hge : g₁.length ≤ j := Nat.le_of_not_lt hlt
    have hj2 : j - g₁.length < g₂.length := by rw [List.length_append] at hj; omega
    rw [List.getElem_append_right hge]
    have hidx : b + g₁.length + (j - g₁.length) = b + j := by omega
    simpa [hidx] using h₂ (j - g₁.length) hj2
/-- Constant predicate for `PlusMulWire`. -/
def PlusMulWire.ConstsSatisfy {S : Type*} {N : Nat} (P : S → Prop) : PlusMulWire S N → Prop
  | .const c => P c | .var _ => True | .gate _ => True
/-- Constant predicate for `PlusMulGate`. -/
def PlusMulGate.ConstsSatisfy {S : Type*} {N : Nat} (P : S → Prop) : PlusMulGate S N → Prop
  | .add l r => l.ConstsSatisfy P ∧ r.ConstsSatisfy P
  | .mul l r => l.ConstsSatisfy P ∧ r.ConstsSatisfy P
/-- Constant predicate for `PlusMulCirc`. -/
def PlusMulCirc.ConstsSatisfy {S : Type*} {N : Nat} (P : S → Prop) (C : PlusMulCirc S N) : Prop :=
  C.output.ConstsSatisfy P ∧ ∀ g ∈ C.gates, g.ConstsSatisfy P
/-- Constant predicate for `PlusMulPairCirc`. -/
def PlusMulPairCirc.ConstsSatisfy {S : Type*} {N : Nat} (P : S → Prop)
    (C : PlusMulPairCirc S N) : Prop :=
  C.outP.ConstsSatisfy P ∧ C.outM.ConstsSatisfy P ∧ ∀ g ∈ C.gates, g.ConstsSatisfy P
/-- Evaluate a `PlusMulWire` on `x : Fin N → S`. -/
def PlusMulWire.eval {S : Type*} [CommSemiring S] {N : Nat}
    (x : Fin N → S) (vals : List S) : PlusMulWire S N → S
  | .const c => c | .var i => x i | .gate idx => vals.getD idx 0
/-- Evaluate a `PlusMulGate` on `x : Fin N → S`. -/
def PlusMulGate.eval {S : Type*} [CommSemiring S] {N : Nat}
    (x : Fin N → S) (vals : List S) : PlusMulGate S N → S
  | .add l r => l.eval x vals + r.eval x vals | .mul l r => l.eval x vals * r.eval x vals
/-- Fold-evaluate a `List (PlusMulGate S N)`. -/
def evalPlusMulGates {S : Type*} [CommSemiring S] {N : Nat}
    (x : Fin N → S) (gs : List (PlusMulGate S N)) (acc : List S) : List S :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc
/-- Evaluate a `PlusMulCirc` on `x : Fin N → S`. -/
def evalPlusMulCirc {S : Type*} [CommSemiring S] {N : Nat}
    (C : PlusMulCirc S N) (x : Fin N → S) : S :=
  C.output.eval x (evalPlusMulGates x C.gates [])
/-- Formal `LaurentPoly` computed at a `PlusMulWire`. -/
def PlusMulWire.formalPoly {S : Type*} [CommSemiring S] [DecidableEq S] {N : Nat}
    (polys : List (LaurentPoly S N)) : PlusMulWire S N → LaurentPoly S N
  | .const c => LaurentPoly.const N c | .var i => LaurentPoly.var S i
  | .gate idx => polys.getD idx (LaurentPoly.zero S N)
/-- Formal `LaurentPoly` computed at a `PlusMulGate`. -/
def PlusMulGate.formalPoly {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (polys : List (LaurentPoly S N)) : PlusMulGate S N → LaurentPoly S N
  | .add l r => (l.formalPoly polys).add (r.formalPoly polys)
  | .mul l r => (l.formalPoly polys).mul (r.formalPoly polys)

/-- Fold formal `LaurentPoly`s along a `PlusMulGate` list. -/
def formalPolyPlusMulGates {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (gs : List (PlusMulGate S N)) (acc : List (LaurentPoly S N)) :
    List (LaurentPoly S N) :=
  gs.foldl (fun polys g => polys ++ [g.formalPoly polys]) acc

/-- Formal `LaurentPoly` produced by a `PlusMulCirc`. -/
def PlusMulCirc.formalPoly {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (C : PlusMulCirc S N) : LaurentPoly S N :=
  C.output.formalPoly (formalPolyPlusMulGates C.gates [])

/-- Length of `formalPolyPlusMulGates gs acc`. -/
theorem formalPolyPlusMulGates_length {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} :
    ∀ (gs : List (PlusMulGate S N)) (acc : List (LaurentPoly S N)),
      (formalPolyPlusMulGates gs acc).length = acc.length + gs.length
  | [], _ => rfl
  | g :: gs, acc => by
      change (formalPolyPlusMulGates gs (acc ++ [g.formalPoly acc])).length = _
      rw [formalPolyPlusMulGates_length gs (acc ++ [g.formalPoly acc]),
        List.length_append, List.length_singleton]; simp only [List.length_cons]; omega

/-- `formalPolyPlusMulGates` distributes over append. -/
theorem formalPolyPlusMulGates_append {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (gs₁ gs₂ : List (PlusMulGate S N))
    (acc : List (LaurentPoly S N)) :
    formalPolyPlusMulGates (gs₁ ++ gs₂) acc =
      formalPolyPlusMulGates gs₂ (formalPolyPlusMulGates gs₁ acc) :=
  List.foldl_append

/-- Prefix invariance for `formalPolyPlusMulGates`. -/
theorem formalPolyPlusMulGates_getElem?_prefix {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} :
    ∀ (gs : List (PlusMulGate S N)) (acc : List (LaurentPoly S N)) (i : Nat),
      i < acc.length → (formalPolyPlusMulGates gs acc)[i]? = acc[i]?
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
      have hi' : i < (acc ++ [g.formalPoly acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      change (formalPolyPlusMulGates gs (acc ++ [g.formalPoly acc]))[i]? = acc[i]?
      rw [formalPolyPlusMulGates_getElem?_prefix gs (acc ++ [g.formalPoly acc]) i hi',
        List.getElem?_append_left hi]

/-- Any `PlusMulWire` valid for `gs₁.length` preserves its `formalPoly` after appending `gs₂`. -/
theorem PlusMulWire.formalPoly_append {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (gs₁ gs₂ : List (PlusMulGate S N))
    {w : PlusMulWire S N} (hw : w.valid gs₁.length = true) :
    w.formalPoly (formalPolyPlusMulGates (gs₁ ++ gs₂) []) =
      w.formalPoly (formalPolyPlusMulGates gs₁ []) := by
  rw [formalPolyPlusMulGates_append]
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      have hidx : idx < (formalPolyPlusMulGates gs₁ []).length := by
        rw [formalPolyPlusMulGates_length, List.length_nil, Nat.zero_add]
        exact of_decide_eq_true hw
      simp only [PlusMulWire.formalPoly, List.getD_eq_getElem?_getD]
      rw [formalPolyPlusMulGates_getElem?_prefix gs₂ _ idx hidx]

/-- Reading index `gs.length` after appending `[g]` returns `g.formalPoly (formalPolyPlusMulGates gs [])`. -/
theorem formalPolyPlusMulGates_snoc_getD {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (gs : List (PlusMulGate S N)) (g : PlusMulGate S N) :
    (formalPolyPlusMulGates (gs ++ [g]) []).getD gs.length (LaurentPoly.zero S N) =
      g.formalPoly (formalPolyPlusMulGates gs []) := by
  rw [formalPolyPlusMulGates_append]
  have hlen : (formalPolyPlusMulGates gs []).length = gs.length := by
    rw [formalPolyPlusMulGates_length, List.length_nil, Nat.zero_add]
  change (formalPolyPlusMulGates gs [] ++ [g.formalPoly (formalPolyPlusMulGates gs [])]).getD
    gs.length _ = _
  simp [List.getD_eq_getElem?_getD, hlen]

/-- Reading index `gs₁.length` inside `gs₁ ++ g :: tail` evaluates `g` on `gs₁`. -/
theorem formalPolyPlusMulGates_append_cons_getD {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (gs₁ tail : List (PlusMulGate S N)) (g : PlusMulGate S N) :
    (formalPolyPlusMulGates (gs₁ ++ g :: tail) []).getD gs₁.length (LaurentPoly.zero S N) =
      g.formalPoly (formalPolyPlusMulGates gs₁ []) := by
  have hsplit : gs₁ ++ g :: tail = (gs₁ ++ [g]) ++ tail := by simp
  rw [hsplit]
  have hw : (PlusMulWire.gate gs₁.length : PlusMulWire S N).valid (gs₁ ++ [g]).length = true := by
    simp [PlusMulWire.valid]
  exact (PlusMulWire.formalPoly_append (gs₁ ++ [g]) tail hw).trans
    (formalPolyPlusMulGates_snoc_getD gs₁ g)

/-- Reading index `pre.length + k` inside `pre ++ mid ++ tail` evaluates `mid[k]` on `pre ++ mid.take k`. -/
theorem formalPolyPlusMulGates_block_getD {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (pre mid tail : List (PlusMulGate S N))
    (k : Nat) (hk : k < mid.length) :
    (formalPolyPlusMulGates (pre ++ mid ++ tail) []).getD (pre.length + k)
      (LaurentPoly.zero S N) =
      (mid[k]'hk).formalPoly (formalPolyPlusMulGates (pre ++ mid.take k) []) := by
  have htake : mid = mid.take k ++ (mid[k]'hk) :: mid.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k mid, List.drop_eq_getElem_cons hk]
  have hlen : (pre ++ mid.take k).length = pre.length + k := by
    rw [List.length_append, List.length_take_of_le (Nat.le_of_lt hk)]
  have hsplit : pre ++ mid ++ tail =
      (pre ++ mid.take k) ++ (mid[k]'hk) :: (mid.drop (k + 1) ++ tail) := by
    conv_lhs => rw [htake]
    simp only [List.append_assoc, List.cons_append]
  rw [hsplit, ← hlen]
  exact formalPolyPlusMulGates_append_cons_getD (pre ++ mid.take k) (mid.drop (k + 1) ++ tail) _

/-- All `PlusMulWire` formal polynomials are non-Laurent when `acc` entries are non-Laurent. -/
theorem plusMulWire_isNonLaurent {S : Type*} [CommSemiring S] [DecidableEq S] {N : Nat}
    (acc : List (LaurentPoly S N)) (hacc : ∀ P ∈ acc, P.IsNonLaurent) (w : PlusMulWire S N) :
    (w.formalPoly acc).IsNonLaurent := by
  cases w with
  | const c => exact LaurentPoly.isNonLaurent_const c
  | var i => exact LaurentPoly.isNonLaurent_monom (LaurentMonom.isNonNegMonom_unit i)
  | gate idx =>
      induction acc generalizing idx with
      | nil => exact LaurentPoly.isNonLaurent_zero S N
      | cons P Ps ih => cases idx with
          | zero => exact hacc P List.mem_cons_self
          | succ k => exact ih (fun Q hQ => hacc Q (List.mem_cons_of_mem _ hQ)) k

/-- Every `PlusMulGate` sequence preserves `IsNonLaurent` across all wires. -/
theorem formalPolyPlusMulGates_isNonLaurent {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} :
    ∀ (gs : List (PlusMulGate S N)) (acc : List (LaurentPoly S N)),
      (∀ P ∈ acc, P.IsNonLaurent) → ∀ P ∈ formalPolyPlusMulGates gs acc, P.IsNonLaurent
  | [], _, hacc => hacc
  | g :: gs, acc, hacc => by
      have hg : (g.formalPoly acc).IsNonLaurent := by
        cases g with
        | add l r =>
            exact LaurentPoly.isNonLaurent_add (plusMulWire_isNonLaurent acc hacc l)
              (plusMulWire_isNonLaurent acc hacc r)
        | mul l r =>
            exact LaurentPoly.isNonLaurent_mul (plusMulWire_isNonLaurent acc hacc l)
              (plusMulWire_isNonLaurent acc hacc r)
      refine formalPolyPlusMulGates_isNonLaurent gs (acc ++ [g.formalPoly acc]) fun P hP => ?_
      rcases List.mem_append.mp hP with h1 | h2
      · exact hacc P h1
      · rw [List.mem_singleton.mp h2]; exact hg

/-- Every `PlusMulCirc` produces a non-Laurent formal polynomial. -/
theorem PlusMulCirc.formalPoly_isNonLaurent {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (C : PlusMulCirc S N) : C.formalPoly.IsNonLaurent :=
  plusMulWire_isNonLaurent _ (formalPolyPlusMulGates_isNonLaurent C.gates [] (fun _ h => by cases h))
    C.output

/-- `PlusMulWire.formalPoly` evaluates via `evalNonNeg` identically to `PlusMulWire.eval`. -/
theorem plusMulWire_formalPoly_evalNonNeg {S : Type*} [CommSemiring S] [DecidableEq S] {N : Nat}
    (x : Fin N → S) (polys : List (LaurentPoly S N)) (w : PlusMulWire S N) :
    (w.formalPoly polys).evalNonNeg x = w.eval x (polys.map fun P => P.evalNonNeg x) := by
  cases w with
  | const c => simp [PlusMulWire.formalPoly, PlusMulWire.eval]
  | var i =>
      simp only [PlusMulWire.formalPoly, LaurentPoly.var, LaurentPoly.evalNonNeg_monom,
        PlusMulWire.eval, LaurentPoly.evalNonNegMonom, LaurentMonom.unitMonom]
      rw [Finset.prod_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · intro hi; exact False.elim (hi (Finset.mem_univ _))
  | gate idx =>
      simp only [PlusMulWire.formalPoly, PlusMulWire.eval]
      induction polys generalizing idx with
      | nil => simp [List.getD, LaurentPoly.zero, LaurentPoly.evalNonNeg]
      | cons P Ps ih => cases idx with | zero => simp [List.getD] | succ k => simpa [List.getD] using ih k

/-- `formalPolyPlusMulGates` commutes with `evalNonNeg`. -/
theorem formalPolyPlusMulGates_evalNonNeg {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (x : Fin N → S) :
    ∀ (gs : List (PlusMulGate S N)) (acc : List (LaurentPoly S N)),
      (∀ P ∈ acc, P.IsNonLaurent) →
      (formalPolyPlusMulGates gs acc).map (fun P => P.evalNonNeg x) =
        evalPlusMulGates x gs (acc.map fun P => P.evalNonNeg x)
  | [], _, _ => rfl
  | g :: gs, acc, hacc => by
      have hg_nl : (g.formalPoly acc).IsNonLaurent := by
        cases g with
        | add l r =>
            exact LaurentPoly.isNonLaurent_add (plusMulWire_isNonLaurent acc hacc l)
              (plusMulWire_isNonLaurent acc hacc r)
        | mul l r =>
            exact LaurentPoly.isNonLaurent_mul (plusMulWire_isNonLaurent acc hacc l)
              (plusMulWire_isNonLaurent acc hacc r)
      have hg : (g.formalPoly acc).evalNonNeg x = g.eval x (acc.map fun P => P.evalNonNeg x) := by
        cases g with
        | add l r =>
            simp only [PlusMulGate.formalPoly, PlusMulGate.eval]
            rw [LaurentPoly.evalNonNeg_add, plusMulWire_formalPoly_evalNonNeg,
              plusMulWire_formalPoly_evalNonNeg]
        | mul l r =>
            simp only [PlusMulGate.formalPoly, PlusMulGate.eval]
            rw [LaurentPoly.evalNonNeg_mul (plusMulWire_isNonLaurent acc hacc l)
              (plusMulWire_isNonLaurent acc hacc r), plusMulWire_formalPoly_evalNonNeg,
              plusMulWire_formalPoly_evalNonNeg]
      have hacc' : ∀ P ∈ acc ++ [g.formalPoly acc], P.IsNonLaurent := fun P hP => by
        rcases List.mem_append.mp hP with h1 | h2
        · exact hacc P h1
        · rw [List.mem_singleton.mp h2]; exact hg_nl
      change (formalPolyPlusMulGates gs (acc ++ [g.formalPoly acc])).map _ =
        evalPlusMulGates x gs ((acc.map _) ++ [g.eval x (acc.map _)])
      rw [formalPolyPlusMulGates_evalNonNeg x gs _ hacc', List.map_append, List.map_singleton, hg]

/-- **Reciprocal-Free Circuit Soundness:** `evalPlusMulCirc C x = C.formalPoly.evalNonNeg x`. -/
theorem evalPlusMulCirc_eq_formalPoly_evalNonNeg {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} (C : PlusMulCirc S N) (x : Fin N → S) :
    evalPlusMulCirc C x = C.formalPoly.evalNonNeg x := by
  unfold evalPlusMulCirc PlusMulCirc.formalPoly
  rw [plusMulWire_formalPoly_evalNonNeg,
    formalPolyPlusMulGates_evalNonNeg x C.gates [] (fun _ h => by cases h)]; rfl

/-- Convert a `PlusMulWire Nat N` into `MonoAlgWire N`. -/
def PlusMulWire.toMono {N : Nat} : PlusMulWire Nat N → MonoAlgWire N
  | .const c => .const c
  | .var i => .var i
  | .gate k => .gate k

/-- Convert a `PlusMulGate Nat N` into `MonoAlgGate N`. -/
def PlusMulGate.toMono {N : Nat} : PlusMulGate Nat N → MonoAlgGate N
  | .add l r => .add l.toMono r.toMono
  | .mul l r => .mul l.toMono r.toMono

/-- Direct conversion of `PlusMulCirc Nat N` into `MonotoneAlgebraicCore.MonotoneAlgCirc N`. -/
def PlusMulCirc.toMonotoneAlgCirc {N : Nat} (C : PlusMulCirc Nat N) : MonotoneAlgCirc N where
  gates := C.gates.map PlusMulGate.toMono
  output := C.output.toMono

/-- Gate evaluation of `C.toMonotoneAlgCirc` matches `evalPlusMulGates` cast via `Nat.cast`. -/
theorem toMono_eval_gates {N : Nat} {R : Type*} [CommSemiring R] (x : Fin N → Nat) :
    ∀ (gs : List (PlusMulGate Nat N)) (acc : List Nat),
      evalMonoAlgGates (fun i => (x i : R)) (gs.map PlusMulGate.toMono) (acc.map Nat.cast) =
        (evalPlusMulGates x gs acc).map Nat.cast
  | [], _ => rfl
  | g :: gs, acc => by
      have hw : ∀ w : PlusMulWire Nat N,
          w.toMono.eval (fun i => (x i : R)) (acc.map Nat.cast) =
            (PlusMulWire.eval (S := Nat) x acc w : R) := by
        intro w; cases w with
        | const c => rfl
        | var i => rfl
        | gate idx =>
            simp only [PlusMulWire.toMono, MonoAlgWire.eval, PlusMulWire.eval]
            induction acc generalizing idx with
            | nil => simp [List.getD]
            | cons a as ih => cases idx with | zero => simp [List.getD] | succ k => simpa [List.getD] using ih k
      have hg : g.toMono.eval (fun i => (x i : R)) (acc.map Nat.cast) =
          (PlusMulGate.eval (S := Nat) x acc g : R) := by
        cases g with
        | add l r => simp [PlusMulGate.toMono, MonoAlgGate.eval, PlusMulGate.eval, hw]
        | mul l r => simp [PlusMulGate.toMono, MonoAlgGate.eval, PlusMulGate.eval, hw]
      change evalMonoAlgGates (fun i => (x i : R)) (gs.map PlusMulGate.toMono)
        (acc.map Nat.cast ++ [g.toMono.eval (fun i => (x i : R)) (acc.map Nat.cast)]) =
        (evalPlusMulGates x gs (acc ++ [PlusMulGate.eval (S := Nat) x acc g])).map Nat.cast
      rw [hg, ← List.map_singleton (f := Nat.cast) (a := PlusMulGate.eval (S := Nat) x acc g),
        ← List.map_append]
      exact toMono_eval_gates x gs (acc ++ [PlusMulGate.eval (S := Nat) x acc g])

/-- `PlusMulCirc.toMonotoneAlgCirc` preserves size, well-formedness, and `Nat` evaluation. -/
theorem PlusMulCirc.toMonotoneAlgCirc_spec {N : Nat} (C : PlusMulCirc Nat N) (hWF : C.WellFormed) :
    C.toMonotoneAlgCirc.size = C.size ∧ C.toMonotoneAlgCirc.WellFormed ∧
      ∀ (x : Fin N → Nat), evalMonotone C.toMonotoneAlgCirc x = C.formalPoly.evalNonNeg x := by
  have hvalidW : ∀ b (w : PlusMulWire Nat N), w.toMono.valid b = w.valid b := fun b w => by
    cases w <;> rfl
  have hWF' : C.toMonotoneAlgCirc.WellFormed := by
    refine ⟨?_, ?_⟩
    · simpa [PlusMulCirc.toMonotoneAlgCirc, List.length_map, hvalidW] using hWF.1
    · intro i hi
      rw [PlusMulCirc.toMonotoneAlgCirc, List.length_map] at hi
      have hg := hWF.2 i hi
      cases hgi : C.gates[i] <;>
        simp [PlusMulCirc.toMonotoneAlgCirc, hgi, MonoAlgGate.valid, PlusMulGate.valid,
          PlusMulGate.toMono, hvalidW] at hg ⊢ <;> exact hg
  refine ⟨by simp [PlusMulCirc.toMonotoneAlgCirc, MonotoneAlgCirc.size, PlusMulCirc.size], hWF',
    fun x => ?_⟩
  rw [← evalPlusMulCirc_eq_formalPoly_evalNonNeg C x]
  unfold evalMonotone evalPlusMulCirc PlusMulCirc.toMonotoneAlgCirc
  dsimp only
  have hgs := toMono_eval_gates (R := Nat) x C.gates []
  have hcast : ∀ L : List Nat, List.map (Nat.cast : Nat → Nat) L = L := fun L => by
    induction L with | nil => rfl | cons a as ih => simp [ih]
  simp only [List.map_nil, hcast] at hgs
  change evalMonoAlgGates x (List.map PlusMulGate.toMono C.gates) [] =
    evalPlusMulGates x C.gates [] at hgs
  rw [hgs]
  cases C.output with
  | const c => rfl
  | var i => rfl
  | gate idx => simp [PlusMulWire.toMono, MonoAlgWire.eval, PlusMulWire.eval]

/-! ## Section 4: Syntactic Reciprocal Elimination (`Lemmas 1–3`, `[TR20-E1, E2]`) -/

/-- Resolve a `RecipWire S N` to a pair `(wP, wM)` using `outMap`. -/
def resolveRecipPair {S : Type*} [CommSemiring S] {N : Nat}
    (outMap : List (PlusMulWire S N × PlusMulWire S N)) :
    RecipWire S N → PlusMulWire S N × PlusMulWire S N
  | .const c => (.const c, .const 1)
  | .var i => (.var i, .const 1)
  | .recipVar i => (.const 1, .var i)
  | .gate idx => outMap.getD idx (.const 0, .const 1)

/-- Invariant for Lemma 1 pair simulation. -/
def PairCircInv {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S] {N : Nat}
    (P : S → Prop) (proc : List (RecipGate S N)) (accG : List (PlusMulGate S N))
    (outMap : List (PlusMulWire S N × PlusMulWire S N)) : Prop :=
  outMap.length = proc.length ∧
    ∀ (k : Nat) (hk : k < outMap.length),
      let wP := (outMap[k]'hk).1
      let wM := (outMap[k]'hk).2
      let Q := (formalPolyRecipGates proc []).getD k (LaurentPoly.zero S N)
      wP.valid accG.length = true ∧ wM.valid accG.length = true ∧
        wP.ConstsSatisfy P ∧ wM.ConstsSatisfy P ∧
        ∃ m : LaurentMonom N, LaurentMonom.IsNonNegMonom m ∧
          wM.formalPoly (formalPolyPlusMulGates accG []) = LaurentPoly.monom S m ∧
          wP.formalPoly (formalPolyPlusMulGates accG []) = Q.mul (LaurentPoly.monom S m)

/-- Resolving a valid `RecipWire` under `PairCircInv` produces a valid `(P, M)` pair. -/
theorem resolveRecipPair_spec {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    [Nontrivial S] {N : Nat} {P : S → Prop} (hP1 : P 1)
    {proc : List (RecipGate S N)} {accG : List (PlusMulGate S N)}
    {outMap : List (PlusMulWire S N × PlusMulWire S N)} (hinv : PairCircInv P proc accG outMap)
    {w : RecipWire S N} (hw_v : w.valid proc.length = true) (hw_P : w.ConstsSatisfy P) :
    let pair := resolveRecipPair outMap w
    let Q := w.formalPoly (formalPolyRecipGates proc [])
    pair.1.valid accG.length = true ∧ pair.2.valid accG.length = true ∧
      pair.1.ConstsSatisfy P ∧ pair.2.ConstsSatisfy P ∧
      ∃ m : LaurentMonom N, LaurentMonom.IsNonNegMonom m ∧
        pair.2.formalPoly (formalPolyPlusMulGates accG []) = LaurentPoly.monom S m ∧
        pair.1.formalPoly (formalPolyPlusMulGates accG []) = Q.mul (LaurentPoly.monom S m) := by
  have h1m : LaurentPoly.const N (1 : S) = LaurentPoly.monom S (0 : LaurentMonom N) := by
    ext k; simp [LaurentPoly.const, LaurentPoly.monom]
  cases w with
  | const c =>
      refine ⟨rfl, rfl, hw_P, hP1, 0, LaurentMonom.isNonNegMonom_zero N, ?_, ?_⟩
      · simp [resolveRecipPair, PlusMulWire.formalPoly, h1m]
      · simp only [resolveRecipPair, PlusMulWire.formalPoly, RecipWire.formalPoly]
        rw [← h1m, LaurentPoly.mul_const_one]
  | var i =>
      refine ⟨rfl, rfl, trivial, hP1, 0, LaurentMonom.isNonNegMonom_zero N, ?_, ?_⟩
      · simp [resolveRecipPair, PlusMulWire.formalPoly, h1m]
      · simp only [resolveRecipPair, PlusMulWire.formalPoly, RecipWire.formalPoly]
        rw [← h1m, LaurentPoly.mul_const_one]
  | recipVar i =>
      refine ⟨rfl, rfl, hP1, trivial, LaurentMonom.unitMonom i, LaurentMonom.isNonNegMonom_unit i,
        rfl, ?_⟩
      have hsum : LaurentMonom.negUnitMonom i + LaurentMonom.unitMonom i = 0 := by
        ext j; by_cases hji : j = i <;> simp [LaurentMonom.negUnitMonom, LaurentMonom.unitMonom, hji]
      simp [resolveRecipPair, PlusMulWire.formalPoly, RecipWire.formalPoly,
        LaurentPoly.recipVarPoly, h1m, LaurentPoly.monom_mul_monom, hsum]
  | gate idx =>
      have hidx : idx < outMap.length := by
        rw [hinv.1]; exact of_decide_eq_true hw_v
      simpa [resolveRecipPair, List.getD_eq_getElem?_getD, hidx, RecipWire.formalPoly] using
        hinv.2 idx hidx

/-- Lifting `PairCircInv` when extending `accG` with `tailG` and appending one new gate `g`. -/
theorem pairCircInv_snoc {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} {P : S → Prop} {proc : List (RecipGate S N)} {accG tailG : List (PlusMulGate S N)}
    {outMap : List (PlusMulWire S N × PlusMulWire S N)} (hinv : PairCircInv P proc accG outMap)
    (g : RecipGate S N) (newPair : PlusMulWire S N × PlusMulWire S N)
    (hne : newPair.1.valid (accG ++ tailG).length = true ∧
      newPair.2.valid (accG ++ tailG).length = true ∧
      newPair.1.ConstsSatisfy P ∧ newPair.2.ConstsSatisfy P ∧
      ∃ m : LaurentMonom N, LaurentMonom.IsNonNegMonom m ∧
        newPair.2.formalPoly (formalPolyPlusMulGates (accG ++ tailG) []) = LaurentPoly.monom S m ∧
        newPair.1.formalPoly (formalPolyPlusMulGates (accG ++ tailG) []) =
          (g.formalPoly (formalPolyRecipGates proc [])).mul (LaurentPoly.monom S m)) :
    PairCircInv P (proc ++ [g]) (accG ++ tailG) (outMap ++ [newPair]) := by
  refine ⟨by simp [hinv.1], fun k hk => ?_⟩
  by_cases hlt : k < outMap.length
  · obtain ⟨hpv, hmv, hpP, hmP, m, hm_nn, hm_eq, hp_eq⟩ := hinv.2 k hlt
    have hk_eq : (outMap ++ [newPair])[k]'hk = outMap[k]'hlt := List.getElem_append_left hlt
    have hq_eq : (formalPolyRecipGates (proc ++ [g]) []).getD k (LaurentPoly.zero S N) =
        (formalPolyRecipGates proc []).getD k (LaurentPoly.zero S N) := by
      have hk_p : k < (formalPolyRecipGates proc []).length := by
        rw [formalPolyRecipGates_length, List.length_nil, Nat.zero_add, ← hinv.1]; exact hlt
      simp only [List.getD_eq_getElem?_getD, formalPolyRecipGates_append]
      rw [formalPolyRecipGates_getElem?_prefix [g] _ k hk_p]
    have hle : accG.length ≤ (accG ++ tailG).length := by simp
    refine ⟨?_, ?_, ?_, ?_, m, hm_nn, ?_, ?_⟩
    · rw [hk_eq]; exact PlusMulWire.valid_mono hle hpv
    · rw [hk_eq]; exact PlusMulWire.valid_mono hle hmv
    · rw [hk_eq]; exact hpP
    · rw [hk_eq]; exact hmP
    · rw [hk_eq, PlusMulWire.formalPoly_append accG tailG hmv]; exact hm_eq
    · rw [hk_eq, hq_eq, PlusMulWire.formalPoly_append accG tailG hpv]; exact hp_eq
  · have hkeq : k = outMap.length := by rw [List.length_append, List.length_singleton] at hk; omega
    subst hkeq
    have hk_eq : (outMap ++ [newPair])[outMap.length]'hk = newPair := by simp
    have hq_eq : (formalPolyRecipGates (proc ++ [g]) [])[outMap.length]?.getD
        (LaurentPoly.zero S N) = g.formalPoly (formalPolyRecipGates proc []) := by
      rw [← List.getD_eq_getElem?_getD, hinv.1]; exact formalPolyRecipGates_snoc_getD proc g
    simpa [hk_eq, hq_eq] using hne

/-- Recursive builder for **Lemma 1** (`[TR20-E1]`): `mul` computes `(P₁*P₂, M₁*M₂)`. -/
def buildLemma1Loop {S : Type*} [CommSemiring S] {N : Nat} :
    List (RecipGate S N) → List (PlusMulGate S N) →
      List (PlusMulWire S N × PlusMulWire S N) →
      List (PlusMulGate S N) × List (PlusMulWire S N × PlusMulWire S N)
  | [], accG, outMap => (accG, outMap)
  | .mul l r :: gs, accG, outMap =>
      let (lP, lM) := resolveRecipPair outMap l
      let (rP, rM) := resolveRecipPair outMap r
      let b := accG.length
      buildLemma1Loop gs (accG ++ [.mul lP rP, .mul lM rM])
        (outMap ++ [(.gate b, .gate (b + 1))])
  | .add l r :: gs, accG, outMap =>
      let (lP, lM) := resolveRecipPair outMap l
      let (rP, rM) := resolveRecipPair outMap r
      let b := accG.length
      buildLemma1Loop gs
        (accG ++ [.mul lP rM, .mul rP lM, .add (.gate b) (.gate (b + 1)), .mul lM rM])
        (outMap ++ [(.gate (b + 2), .gate (b + 3))])

/-- Step invariant for `buildLemma1Loop`. -/
theorem buildLemma1Loop_spec {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    [Nontrivial S] {N : Nat} (P : S → Prop) (hP1 : P 1) :
    ∀ (gs proc : List (RecipGate S N)) (accG : List (PlusMulGate S N))
      (outMap : List (PlusMulWire S N × PlusMulWire S N)),
      (∀ g ∈ gs, g.ConstsSatisfy P) →
      (∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).valid (proc.length + i) = true) →
      GatesValidFrom 0 accG → (∀ g ∈ accG, g.ConstsSatisfy P) → PairCircInv P proc accG outMap →
      let res := buildLemma1Loop gs accG outMap
      res.1.length ≤ accG.length + 4 * gs.length ∧
      GatesValidFrom 0 res.1 ∧ (∀ g ∈ res.1, g.ConstsSatisfy P) ∧
      PairCircInv P (proc ++ gs) res.1 res.2
  | [], proc, accG, outMap, _, _, hWF_G, hP_G, hinv => by
      refine ⟨le_refl _, hWF_G, hP_G, by simpa [buildLemma1Loop] using hinv⟩
  | g :: gs, proc, accG, outMap, hP_gs, hWF_gs, hWF_G, hP_G, hinv => by
      have hg_P := hP_gs g List.mem_cons_self
      have hg_v : g.valid proc.length = true := by
        simpa using hWF_gs 0 (Nat.zero_lt_succ _)
      have hgs_P : ∀ g' ∈ gs, g'.ConstsSatisfy P := fun g' hg' => hP_gs g' (List.mem_cons_of_mem _ hg')
      have hgs_v : ∀ i (hi : i < gs.length), gs[i].valid ((proc ++ [g]).length + i) = true := by
        intro i hi
        simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 i] using
          hWF_gs (i + 1) (Nat.succ_lt_succ hi)
      let b := accG.length
      cases g with
      | mul l r =>
          simp only [RecipGate.ConstsSatisfy] at hg_P
          simp only [RecipGate.valid, Bool.and_eq_true] at hg_v
          obtain ⟨lPv, lMv, lPP, lMP, ml, hml_nn, hml_eq, hlp_eq⟩ :=
            resolveRecipPair_spec hP1 hinv hg_v.1 hg_P.1
          obtain ⟨rPv, rMv, rPP, rMP, mr, hmr_nn, hmr_eq, hrp_eq⟩ :=
            resolveRecipPair_spec hP1 hinv hg_v.2 hg_P.2
          let lPair := resolveRecipPair outMap l
          let rPair := resolveRecipPair outMap r
          let tailG : List (PlusMulGate S N) := [.mul lPair.1 rPair.1, .mul lPair.2 rPair.2]
          have htail_WF : GatesValidFrom accG.length tailG := fun j hj => by
            cases j with
            | zero =>
                simpa [tailG, PlusMulGate.valid] using ⟨lPv, rPv⟩
            | succ j' =>
                have hj0 : j' = 0 := by simp [tailG] at hj; omega
                subst hj0
                simpa [tailG, PlusMulGate.valid] using
                  ⟨PlusMulWire.valid_mono (Nat.le_add_right _ 1) lMv,
                   PlusMulWire.valid_mono (Nat.le_add_right _ 1) rMv⟩
          have htail_P : ∀ g' ∈ accG ++ tailG, g'.ConstsSatisfy P := fun g' hg' => by
            rcases List.mem_append.mp hg' with h1 | h2
            · exact hP_G g' h1
            · simp only [tailG, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl
              · exact ⟨lPP, rPP⟩
              · exact ⟨lMP, rMP⟩
          have hv0 : (accG ++ tailG).length = b + 2 := by simp [tailG, b]
          have h0 : PlusMulWire.formalPoly (formalPolyPlusMulGates (accG ++ tailG) [])
              (.gate b) = (lPair.1.formalPoly (formalPolyPlusMulGates accG [])).mul
              (rPair.1.formalPoly (formalPolyPlusMulGates accG [])) := by
            have hd := formalPolyPlusMulGates_block_getD accG tailG [] 0 (by simp [tailG])
            simpa [tailG, PlusMulWire.formalPoly, b, PlusMulGate.formalPoly] using hd
          have h1 : PlusMulWire.formalPoly (formalPolyPlusMulGates (accG ++ tailG) [])
              (.gate (b + 1)) = (lPair.2.formalPoly (formalPolyPlusMulGates accG [])).mul
              (rPair.2.formalPoly (formalPolyPlusMulGates accG [])) := by
            have hd := formalPolyPlusMulGates_block_getD accG tailG [] 1 (by simp [tailG])
            have hL := PlusMulWire.formalPoly_append accG [PlusMulGate.mul lPair.1 rPair.1] lMv
            have hR := PlusMulWire.formalPoly_append accG [PlusMulGate.mul lPair.1 rPair.1] rMv
            change (formalPolyPlusMulGates (accG ++ tailG) []).getD (b + 1) _ = _
            simpa [tailG, b, PlusMulGate.formalPoly, lPair, rPair, hL, hR] using hd
          have hinv' : PairCircInv P (proc ++ [.mul l r]) (accG ++ tailG)
              (outMap ++ [(.gate b, .gate (b + 1))]) := by
            refine pairCircInv_snoc hinv (.mul l r) (.gate b, .gate (b + 1))
              ⟨by simp [PlusMulWire.valid, hv0], by simp [PlusMulWire.valid, hv0], trivial, trivial,
                ml + mr, LaurentMonom.isNonNegMonom_add hml_nn hmr_nn, ?_, ?_⟩
            · rw [h1, hml_eq, hmr_eq, LaurentPoly.monom_mul_monom]
            · rw [h0, hlp_eq, hrp_eq, ← LaurentPoly.monom_mul_monom]
              simp only [RecipGate.formalPoly]
              rw [LaurentPoly.mul_assoc, LaurentPoly.mul_assoc]; congr 1
              rw [← LaurentPoly.mul_assoc (LaurentPoly.monom S ml),
                LaurentPoly.mul_comm (LaurentPoly.monom S ml), LaurentPoly.mul_assoc]
          have hrec := buildLemma1Loop_spec P hP1 gs (proc ++ [.mul l r]) (accG ++ tailG)
            (outMap ++ [(.gate b, .gate (b + 1))]) hgs_P hgs_v
            (gatesValidFrom_append hWF_G (by simpa using htail_WF)) htail_P hinv'
          have : (accG ++ tailG).length + 4 * gs.length ≤
              accG.length + 4 * (RecipGate.mul l r :: gs).length := by
            simp [tailG]; omega
          refine ⟨le_trans hrec.1 this, hrec.2.1, hrec.2.2.1, ?_⟩
          simpa [buildLemma1Loop, tailG, b, List.append_assoc] using hrec.2.2.2
      | add l r =>
          simp only [RecipGate.ConstsSatisfy] at hg_P
          simp only [RecipGate.valid, Bool.and_eq_true] at hg_v
          obtain ⟨lPv, lMv, lPP, lMP, ml, hml_nn, hml_eq, hlp_eq⟩ :=
            resolveRecipPair_spec hP1 hinv hg_v.1 hg_P.1
          obtain ⟨rPv, rMv, rPP, rMP, mr, hmr_nn, hmr_eq, hrp_eq⟩ :=
            resolveRecipPair_spec hP1 hinv hg_v.2 hg_P.2
          let lPair := resolveRecipPair outMap l
          let rPair := resolveRecipPair outMap r
          let tailG : List (PlusMulGate S N) :=
            [.mul lPair.1 rPair.2, .mul rPair.1 lPair.2, .add (.gate b) (.gate (b + 1)),
             .mul lPair.2 rPair.2]
          have htail_WF : GatesValidFrom accG.length tailG := fun j hj => by
            rcases (by simp [tailG] at hj; omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
            · simpa [tailG, PlusMulGate.valid] using ⟨lPv, rMv⟩
            · simpa [tailG, PlusMulGate.valid] using
                ⟨PlusMulWire.valid_mono (Nat.le_add_right _ 1) rPv,
                 PlusMulWire.valid_mono (Nat.le_add_right _ 1) lMv⟩
            · simp [tailG, PlusMulGate.valid, PlusMulWire.valid, b]
            · simpa [tailG, PlusMulGate.valid] using
                ⟨PlusMulWire.valid_mono (Nat.le_add_right _ 3) lMv,
                 PlusMulWire.valid_mono (Nat.le_add_right _ 3) rMv⟩
          have htail_P : ∀ g' ∈ accG ++ tailG, g'.ConstsSatisfy P := fun g' hg' => by
            rcases List.mem_append.mp hg' with h1 | h2
            · exact hP_G g' h1
            · simp only [tailG, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h2
              rcases h2 with rfl | rfl | rfl | rfl
              · exact ⟨lPP, rMP⟩
              · exact ⟨rPP, lMP⟩
              · exact ⟨trivial, trivial⟩
              · exact ⟨lMP, rMP⟩
          have hv0 : (accG ++ tailG).length = b + 4 := by simp [tailG, b]
          let gsPre := formalPolyPlusMulGates accG []
          have h0 : PlusMulWire.formalPoly (formalPolyPlusMulGates (accG ++ tailG) []) (.gate b) =
              (lPair.1.formalPoly gsPre).mul (rPair.2.formalPoly gsPre) := by
            have hd := formalPolyPlusMulGates_block_getD accG tailG [] 0 (by simp [tailG])
            simpa [tailG, PlusMulWire.formalPoly, b, PlusMulGate.formalPoly, gsPre] using hd
          have h1 : PlusMulWire.formalPoly (formalPolyPlusMulGates (accG ++ tailG) []) (.gate (b + 1)) =
              (rPair.1.formalPoly gsPre).mul (lPair.2.formalPoly gsPre) := by
            have hd := formalPolyPlusMulGates_block_getD accG tailG [] 1 (by simp [tailG])
            have hL := PlusMulWire.formalPoly_append accG [PlusMulGate.mul lPair.1 rPair.2] rPv
            have hR := PlusMulWire.formalPoly_append accG [PlusMulGate.mul lPair.1 rPair.2] lMv
            change (formalPolyPlusMulGates (accG ++ tailG) []).getD (b + 1) _ = _
            simpa [tailG, b, PlusMulGate.formalPoly, gsPre, lPair, rPair, hL, hR] using hd
          have h2 : PlusMulWire.formalPoly (formalPolyPlusMulGates (accG ++ tailG) []) (.gate (b + 2)) =
              ((lPair.1.formalPoly gsPre).mul (rPair.2.formalPoly gsPre)).add
                ((rPair.1.formalPoly gsPre).mul (lPair.2.formalPoly gsPre)) := by
            have hd := formalPolyPlusMulGates_block_getD accG tailG [] 2 (by simp [tailG])
            have hb0 : PlusMulWire.formalPoly (formalPolyPlusMulGates (accG ++ tailG.take 2) [])
                (.gate b) = (lPair.1.formalPoly gsPre).mul (rPair.2.formalPoly gsPre) := by
              have hvb : (PlusMulWire.gate b : PlusMulWire S N).valid (accG ++ tailG.take 2).length = true := by
                simp [PlusMulWire.valid, tailG, b]
              simpa [tailG, List.take_succ_cons, ← h0] using
                (PlusMulWire.formalPoly_append (accG ++ tailG.take 2) (tailG.drop 2) hvb).symm
            have hb1 : PlusMulWire.formalPoly (formalPolyPlusMulGates (accG ++ tailG.take 2) [])
                (.gate (b + 1)) = (rPair.1.formalPoly gsPre).mul (lPair.2.formalPoly gsPre) := by
              have hvb : (PlusMulWire.gate (b + 1) : PlusMulWire S N).valid (accG ++ tailG.take 2).length = true := by
                simp [PlusMulWire.valid, tailG, b]
              simpa [tailG, List.take_succ_cons, ← h1] using
                (PlusMulWire.formalPoly_append (accG ++ tailG.take 2) (tailG.drop 2) hvb).symm
            change (formalPolyPlusMulGates (accG ++ tailG) []).getD (b + 2) (LaurentPoly.zero S N) = _
            have hd' : (formalPolyPlusMulGates (accG ++ tailG) []).getD (b + 2) (LaurentPoly.zero S N) =
                (PlusMulGate.add (.gate b) (.gate (b + 1))).formalPoly
                  (formalPolyPlusMulGates (accG ++ tailG.take 2) []) := by
              simpa [tailG, b] using hd
            simpa [b, PlusMulGate.formalPoly, hb0, hb1] using hd'
          have h3 : PlusMulWire.formalPoly (formalPolyPlusMulGates (accG ++ tailG) []) (.gate (b + 3)) =
              (lPair.2.formalPoly gsPre).mul (rPair.2.formalPoly gsPre) := by
            have hd := formalPolyPlusMulGates_block_getD accG tailG [] 3 (by simp [tailG])
            have hL := PlusMulWire.formalPoly_append accG (tailG.take 3) lMv
            have hR := PlusMulWire.formalPoly_append accG (tailG.take 3) rMv
            dsimp only [tailG, List.take_succ_cons, List.take_zero] at hL hR
            change (formalPolyPlusMulGates (accG ++ tailG) []).getD (b + 3) (LaurentPoly.zero S N) = _
            simpa [tailG, b, PlusMulGate.formalPoly, gsPre, lPair, rPair, hL, hR] using hd
          have hinv' : PairCircInv P (proc ++ [.add l r]) (accG ++ tailG)
              (outMap ++ [(.gate (b + 2), .gate (b + 3))]) := by
            refine pairCircInv_snoc hinv (.add l r) (.gate (b + 2), .gate (b + 3))
              ⟨by simp [PlusMulWire.valid, hv0], by simp [PlusMulWire.valid, hv0], trivial, trivial,
                ml + mr, LaurentMonom.isNonNegMonom_add hml_nn hmr_nn, ?_, ?_⟩
            · rw [h3, hml_eq, hmr_eq, LaurentPoly.monom_mul_monom]
            · rw [h2, hlp_eq, hrp_eq, hml_eq, hmr_eq]
              simp only [RecipGate.formalPoly]
              rw [LaurentPoly.right_distrib, LaurentPoly.mul_assoc, LaurentPoly.mul_assoc,
                LaurentPoly.monom_mul_monom]
              congr 1; rw [LaurentPoly.monom_mul_monom, LaurentMonom.add_comm mr ml]
          have hrec := buildLemma1Loop_spec P hP1 gs (proc ++ [.add l r]) (accG ++ tailG)
            (outMap ++ [(.gate (b + 2), .gate (b + 3))]) hgs_P hgs_v
            (gatesValidFrom_append hWF_G (by simpa using htail_WF)) htail_P hinv'
          have : (accG ++ tailG).length + 4 * gs.length ≤
              accG.length + 4 * (RecipGate.add l r :: gs).length := by
            simp [tailG]; omega
          refine ⟨le_trans hrec.1 this, hrec.2.1, hrec.2.2.1, ?_⟩
          simpa [buildLemma1Loop, tailG, b, List.append_assoc] using hrec.2.2.2

/-- **TR20-178 Lemma 1 (`lemma1_recip_to_pair`, `[TR20-E1]`):**
Every well-formed `(+, ·, x_i⁻¹)` circuit `Φ` of size `s` compiles to a well-formed
reciprocal-free `PlusMulPairCirc` of size `≤ 4 * s` producing `(P, M)` with `P = Φ.formalPoly * M`. -/
theorem lemma1_recip_to_pair {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] [Nontrivial S] {N : Nat} (Φ : RecipCirc S N)
    (hWF : Φ.WellFormed) (P : S → Prop) (hP1 : P 1) (hPΦ : Φ.ConstsSatisfy P) :
    ∃ (Ψ : PlusMulPairCirc S N) (m : LaurentMonom N),
      Ψ.WellFormed ∧ Ψ.gates.length ≤ 4 * Φ.size ∧ Ψ.ConstsSatisfy P ∧
      LaurentMonom.IsNonNegMonom m ∧
      Ψ.outM.formalPoly (formalPolyPlusMulGates Ψ.gates []) = LaurentPoly.monom S m ∧
      Ψ.outP.formalPoly (formalPolyPlusMulGates Ψ.gates []) =
        Φ.formalPoly.mul (LaurentPoly.monom S m) := by
  have hspec := buildLemma1Loop_spec P hP1 Φ.gates [] [] [] hPΦ.2
    (fun i hi => by simpa using hWF.2 i hi)
    (fun _ hi => False.elim (Nat.not_lt_zero _ hi)) (fun _ h => by cases h)
    ⟨rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
  dsimp only at hspec
  obtain ⟨hlen_G, hWF_G, hP_G, hinv⟩ := hspec
  rw [List.length_nil, Nat.zero_add] at hlen_G
  rw [List.nil_append] at hinv
  let res := buildLemma1Loop Φ.gates [] []
  obtain ⟨hpv, hmv, hpp, hmp, m, hm_nn, hm_eq, hp_eq⟩ :=
    resolveRecipPair_spec hP1 hinv hWF.1 hPΦ.1
  let pair := resolveRecipPair res.2 Φ.output
  refine ⟨⟨res.1, pair.1, pair.2⟩, m, ⟨hpv, hmv, fun i hi => by simpa using hWF_G i hi⟩,
    hlen_G, ⟨hpp, hmp, hP_G⟩, hm_nn, hm_eq, hp_eq⟩

/-- Exponent upper bound `∀ m ∈ P.supp, ∀ i, m.exp i ≤ 2 ^ k` on a `PlusMulCirc`. -/
def PolyExpLe {S : Type*} [Zero S] {N : Nat} (k : Nat) (P : LaurentPoly S N) : Prop :=
  ∀ m ∈ P.supp, ∀ i : Fin N, m.exp i ≤ (2 ^ k : Int)

/-- `PolyExpLe` is monotone in `k`. -/
theorem polyExpLe_mono {S : Type*} [Zero S] {N : Nat} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂)
    {P : LaurentPoly S N} (h : PolyExpLe k₁ P) : PolyExpLe k₂ P := by
  intro m hm i
  have h1 := h m hm i
  have hpow : (2 ^ k₁ : Int) ≤ 2 ^ k₂ := by exact_mod_cast Nat.pow_le_pow_right (by decide) hle
  omega

/-- Inductive exponent bound `m.exp i ≤ 2 ^ s` across `PlusMulGate` lists. -/
theorem formalPolyPlusMulGates_exp_bound {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} :
    ∀ (gs : List (PlusMulGate S N)) (acc : List (LaurentPoly S N)),
      (∀ k, k < acc.length → PolyExpLe acc.length (acc.getD k (LaurentPoly.zero S N))) →
      ∀ k, k < (formalPolyPlusMulGates gs acc).length →
        PolyExpLe (acc.length + gs.length)
          ((formalPolyPlusMulGates gs acc).getD k (LaurentPoly.zero S N))
  | [], acc, hacc, k, hk => by simpa [formalPolyPlusMulGates] using hacc k hk
  | g :: gs, acc, hacc, k, hk => by
      have hwire : ∀ w : PlusMulWire S N, PolyExpLe acc.length (w.formalPoly acc) := by
        intro w m hm j; cases w with
        | const c =>
            rw [PlusMulWire.formalPoly, LaurentPoly.mem_supp_const] at hm
            rw [hm.2]; simp
        | var i =>
            dsimp [PlusMulWire.formalPoly, LaurentPoly.var, LaurentPoly.monom] at hm
            split_ifs at hm with h1
            · exact False.elim (Finset.notMem_empty _ hm)
            · rw [Finset.mem_singleton.mp hm]; dsimp [LaurentMonom.unitMonom]
              split_ifs
              · exact_mod_cast Nat.one_le_two_pow
              · exact_mod_cast Nat.zero_le (2 ^ acc.length)
        | gate idx =>
            by_cases hidx : idx < acc.length
            · exact hacc idx hidx m hm j
            · have hnone : acc.getD idx (LaurentPoly.zero S N) = LaurentPoly.zero S N := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx)]
              rw [PlusMulWire.formalPoly, hnone] at hm
              exact False.elim (Finset.notMem_empty _ hm)
      have hg_le : PolyExpLe (acc.length + 1) (g.formalPoly acc) := by
        cases g with
        | add l r =>
            intro m hm j; rcases Finset.mem_union.mp hm with h1 | h2
            · exact polyExpLe_mono (Nat.le_succ _) (hwire l) m h1 j
            · exact polyExpLe_mono (Nat.le_succ _) (hwire r) m h2 j
        | mul l r =>
            intro m hm j; dsimp [PlusMulGate.formalPoly, LaurentPoly.mul] at hm
            obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hm
            rw [Finset.mem_product] at hpq
            have hp := hwire l p hpq.1 j; have hq := hwire r q hpq.2 j
            simp only [LaurentMonom.add_exp, pow_succ]; omega
      have hacc' : ∀ idx, idx < (acc ++ [g.formalPoly acc]).length →
          PolyExpLe (acc ++ [g.formalPoly acc]).length
            ((acc ++ [g.formalPoly acc]).getD idx (LaurentPoly.zero S N)) := by
        intro idx hidx
        rw [List.length_append, List.length_singleton] at hidx ⊢
        by_cases hlt : idx < acc.length
        · have hget : (acc ++ [g.formalPoly acc]).getD idx (LaurentPoly.zero S N) =
              acc.getD idx (LaurentPoly.zero S N) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hget]; exact polyExpLe_mono (Nat.le_succ _) (hacc idx hlt)
        · have heq : idx = acc.length := by omega
          subst heq
          have hget : (acc ++ [g.formalPoly acc]).getD acc.length (LaurentPoly.zero S N) =
              g.formalPoly acc := by simp [List.getD_eq_getElem?_getD]
          rw [hget]; exact hg_le
      have hrec := formalPolyPlusMulGates_exp_bound gs (acc ++ [g.formalPoly acc]) hacc' k (by
        simpa [formalPolyPlusMulGates] using hk)
      simpa [formalPolyPlusMulGates, List.length_append, Nat.add_assoc, Nat.add_comm 1 gs.length] using hrec

/-- Shared repeated-squaring gates for variable `i`, computing `x_i^{2^1}, ..., x_i^{2^s}`. -/
def emitVarPow2 {S : Type*} {N : Nat} (i : Fin N) (s base : Nat) : List (PlusMulGate S N) :=
  (List.range s).map fun k =>
    if k = 0 then .mul (.var i) (.var i)
    else .mul (.gate (base + k - 1)) (.gate (base + k - 1))

/-- Wire referencing `x_i^{2^k}` (`0 ≤ k ≤ s`) inside the shared table at `base`. -/
def pow2Wire {S : Type*} {N : Nat} (s base : Nat) (i : Fin N) (k : Nat) : PlusMulWire S N :=
  if k = 0 then .var i else .gate (base + i.val * s + (k - 1))

/-- Prefix builder emitting `emitVarPow2` blocks for variables `0 .. m - 1` (`hm : m ≤ N`). -/
def emitPow2Prefix {S : Type*} {N : Nat} (s base : Nat) : (m : Nat) → m ≤ N → List (PlusMulGate S N)
  | 0, _ => []
  | m + 1, hm => emitPow2Prefix s base m (Nat.le_of_lt hm) ++ emitVarPow2 ⟨m, hm⟩ s (base + m * s)

/-- Shared repeated-squaring table for all `N` variables, emitting `N * s` gates. -/
def emitAllPow2 {S : Type*} {N : Nat} (s base : Nat) : List (PlusMulGate S N) :=
  emitPow2Prefix s base N (le_refl N)

/-- Exact length `m * s` of `emitPow2Prefix`. -/
theorem emitPow2Prefix_length {S : Type*} {N : Nat} (s base : Nat) :
    ∀ (m : Nat) (hm : m ≤ N), (emitPow2Prefix (S := S) (N := N) s base m hm).length = m * s
  | 0, _ => by simp [emitPow2Prefix]
  | m + 1, hm => by
      simp [emitPow2Prefix, emitVarPow2, emitPow2Prefix_length s base m (Nat.le_of_lt hm),
        Nat.succ_mul]

/-- Exact length `N * s` of `emitAllPow2`. -/
theorem emitAllPow2_length {S : Type*} {N : Nat} (s base : Nat) :
    (emitAllPow2 (S := S) (N := N) s base).length = N * s :=
  emitPow2Prefix_length s base N (le_refl N)

/-- `emitPow2Prefix` satisfies `ConstsSatisfy P` and `GatesValidFrom base`. -/
theorem emitPow2Prefix_spec {S : Type*} {N : Nat} (s base : Nat) (P : S → Prop) :
    ∀ (m : Nat) (hm : m ≤ N),
      (∀ g ∈ emitPow2Prefix (S := S) (N := N) s base m hm, g.ConstsSatisfy P) ∧
      GatesValidFrom base (emitPow2Prefix (S := S) (N := N) s base m hm) := by
  intro m; induction m with
  | zero =>
      intro _
      refine ⟨(fun _ h => by cases h), (fun _ hj => False.elim (Nat.not_lt_zero _ hj))⟩
  | succ m ih =>
      intro hm
      obtain ⟨ihP, ihV⟩ := ih (Nat.le_of_lt hm)
      let blk := emitVarPow2 (S := S) (N := N) ⟨m, hm⟩ s (base + m * s)
      have hblkP : ∀ g ∈ blk, g.ConstsSatisfy P := by
        intro g hg; simp only [blk, emitVarPow2, List.mem_map] at hg
        obtain ⟨k, _, rfl⟩ := hg
        split_ifs <;> simp [PlusMulGate.ConstsSatisfy, PlusMulWire.ConstsSatisfy]
      have hblkV : GatesValidFrom
          (base + (emitPow2Prefix (S := S) (N := N) s base m (Nat.le_of_lt hm)).length) blk := by
        intro j hj
        rw [emitPow2Prefix_length]
        have hjs : j < s := by simpa [blk, emitVarPow2] using hj
        have hget : blk[j]'hj = if j = 0 then .mul (.var ⟨m, hm⟩) (.var ⟨m, hm⟩)
            else .mul (.gate (base + m * s + j - 1)) (.gate (base + m * s + j - 1)) := by
          simp [blk, emitVarPow2]
        rw [hget]; split_ifs <;> simp [PlusMulGate.valid, PlusMulWire.valid]; omega
      refine ⟨fun g hg => ?_, gatesValidFrom_append ihV hblkV⟩
      rcases List.mem_append.mp hg with h1 | h2
      · exact ihP g h1
      · exact hblkP g h2

/-- Correctness of `emitPow2Prefix`: `pow2Wire` computes `x_i ^ (2 ^ k)` for `i < m, k ≤ s`. -/
theorem emitPow2Prefix_formalPoly {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] [Nontrivial S] {N : Nat}
    (gs_pre : List (PlusMulGate S N)) (s : Nat) :
    ∀ (m : Nat) (hm : m ≤ N) (tail : List (PlusMulGate S N)) (i : Fin N),
      i.val < m → ∀ k : Nat, k ≤ s →
        (pow2Wire s gs_pre.length i k).formalPoly
          (formalPolyPlusMulGates (gs_pre ++ emitPow2Prefix s gs_pre.length m hm ++ tail) []) =
          LaurentPoly.monom S ⟨fun j => if j = i then (2 ^ k : Int) else 0⟩ := by
  intro m; induction m with
  | zero => intro _ _ _ hi; exact False.elim (Nat.not_lt_zero _ hi)
  | succ m ihm =>
      intro hm tail i hi k hk
      let blk := emitVarPow2 (S := S) (N := N) ⟨m, hm⟩ s (gs_pre.length + m * s)
      have hsplit : gs_pre ++ emitPow2Prefix s gs_pre.length (m + 1) hm ++ tail =
          gs_pre ++ emitPow2Prefix s gs_pre.length m (Nat.le_of_lt hm) ++ (blk ++ tail) := by
        simp [emitPow2Prefix, blk, List.append_assoc]
      rw [hsplit]
      by_cases hil : i.val < m
      · exact ihm (Nat.le_of_lt hm) (blk ++ tail) i hil k hk
      · have hieq : i.val = m := by omega
        have hi_fin : i = ⟨m, hm⟩ := Fin.ext hieq
        subst hi_fin
        induction k with
        | zero => simp [pow2Wire, PlusMulWire.formalPoly, LaurentPoly.var, LaurentMonom.unitMonom]
        | succ k ih =>
            have hks : k < s := hk
            let pre := gs_pre ++ emitPow2Prefix s gs_pre.length m (Nat.le_of_lt hm)
            have hpre_len : pre.length = gs_pre.length + m * s := by
              simp [pre, emitPow2Prefix_length]
            have hg0 := formalPolyPlusMulGates_block_getD pre blk tail k
              (by simpa [blk, emitVarPow2] using hks)
            have hg : (PlusMulWire.gate (gs_pre.length + m * s + k) : PlusMulWire S N).formalPoly
                (formalPolyPlusMulGates (pre ++ blk ++ tail) []) =
                (blk[k]'(by simpa [blk, emitVarPow2] using hks)).formalPoly
                  (formalPolyPlusMulGates (pre ++ blk.take k) []) := by
              change (formalPolyPlusMulGates (pre ++ blk ++ tail) []).getD
                (gs_pre.length + m * s + k) (LaurentPoly.zero S N) = _
              have hid : gs_pre.length + m * s + k = pre.length + k := by omega
              rw [hid]; exact hg0
            have hwire_eq : pow2Wire (S := S) s gs_pre.length ⟨m, hm⟩ (k + 1) =
                .gate (gs_pre.length + m * s + k) := by
              simp [pow2Wire, Nat.add_assoc]
            have hblk_k : blk[k]'(by simpa [blk, emitVarPow2] using hks) =
                if k = 0 then .mul (.var ⟨m, hm⟩) (.var ⟨m, hm⟩)
                else .mul (.gate (gs_pre.length + m * s + k - 1))
                  (.gate (gs_pre.length + m * s + k - 1)) := by
              simp [blk, emitVarPow2]
            have hprev_eq : (pow2Wire s gs_pre.length ⟨m, hm⟩ k).formalPoly
                (formalPolyPlusMulGates (pre ++ blk.take k) []) =
                LaurentPoly.monom S ⟨fun j => if j = ⟨m, hm⟩ then (2 ^ k : Int) else 0⟩ := by
              have htake_tail : pre ++ blk.take k ++ (blk.drop k ++ tail) = pre ++ blk ++ tail := by
                rw [List.append_assoc, ← List.append_assoc (blk.take k), List.take_append_drop,
                  ← List.append_assoc]
              have hvalid_k : (pow2Wire (S := S) s gs_pre.length ⟨m, hm⟩ k).valid
                  (pre ++ blk.take k).length = true := by
                rw [List.length_append,
                  List.length_take_of_le (Nat.le_of_lt (by simpa [blk, emitVarPow2] using hks)),
                  hpre_len]
                cases k with
                | zero => simp [pow2Wire, PlusMulWire.valid]
                | succ k' => simp [pow2Wire, PlusMulWire.valid]
              rw [← PlusMulWire.formalPoly_append (pre ++ blk.take k) (blk.drop k ++ tail) hvalid_k,
                htake_tail]
              simpa [pre, List.append_assoc] using ih (Nat.le_of_lt hks)
            have hwire_prev : (if k = 0 then (PlusMulWire.var ⟨m, hm⟩ : PlusMulWire S N)
                else PlusMulWire.gate (gs_pre.length + m * s + k - 1)) =
                pow2Wire (S := S) s gs_pre.length ⟨m, hm⟩ k := by
              cases k with
              | zero => simp [pow2Wire]
              | succ k' =>
                  simp only [pow2Wire, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
                  congr 1
            have hgoal_eq : gs_pre ++ emitPow2Prefix s gs_pre.length m (Nat.le_of_lt hm) ++
                (blk ++ tail) = pre ++ blk ++ tail := by simp [pre, List.append_assoc]
            rw [hwire_eq, hgoal_eq, hg, hblk_k]
            cases hk0 : k with
            | zero =>
                subst hk0
                simp only [↓reduceIte, PlusMulGate.formalPoly, PlusMulWire.formalPoly,
                  LaurentPoly.var, LaurentPoly.monom_mul_monom]
                congr 1; ext j; simp only [LaurentMonom.add_exp, LaurentMonom.unitMonom]
                split_ifs <;> simp
            | succ k' =>
                subst hk0
                simp only [Nat.succ_ne_zero, ↓reduceIte, PlusMulGate.formalPoly]
                have hcast : (PlusMulWire.gate (gs_pre.length + m * s + (k' + 1) - 1) :
                    PlusMulWire S N) = pow2Wire (S := S) s gs_pre.length ⟨m, hm⟩ (k' + 1) := by
                  rw [← hwire_prev]; simp [Nat.succ_ne_zero]
                rw [hcast, hprev_eq, LaurentPoly.monom_mul_monom]
                congr 1; ext j; simp only [LaurentMonom.add_exp]
                split_ifs <;> simp [pow_succ]; ring

/-- `pow2Wire` produces `x_i ^ (2 ^ k)` inside `emitAllPow2`. -/
theorem emitAllPow2_formalPoly {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] [Nontrivial S] {N : Nat}
    (gs_pre : List (PlusMulGate S N)) (s : Nat) (tail : List (PlusMulGate S N))
    (i : Fin N) (k : Nat) (hk : k ≤ s) :
    (pow2Wire s gs_pre.length i k).formalPoly
        (formalPolyPlusMulGates (gs_pre ++ emitAllPow2 s gs_pre.length ++ tail) []) =
      LaurentPoly.monom S ⟨fun j => if j = i then (2 ^ k : Int) else 0⟩ :=
  emitPow2Prefix_formalPoly gs_pre s N (le_refl N) tail i i.isLt k hk

/-- Active binary-expansion wires for coordinate `i` with exponent `e ≤ 2 ^ s`. -/
def coordWires {S : Type*} {N : Nat} (s base : Nat) (i : Fin N) (e : Nat) :
    List (PlusMulWire S N) :=
  (List.range (s + 1)).filterMap fun k => if e.testBit k then some (pow2Wire s base i k) else none

/-- For `1 ≤ s` and `e ≤ 2 ^ s`, `coordWires` has at most `s` elements. -/
theorem coordWires_length_le {S : Type*} {N : Nat} {s : Nat} (hs : 1 ≤ s) (base : Nat)
    (i : Fin N) {e : Nat} (he : e ≤ 2 ^ s) :
    (coordWires (S := S) s base i e).length ≤ s := by
  unfold coordWires
  have hle_filter : ∀ (L : List Nat),
      (L.filterMap fun k => if e.testBit k then some (pow2Wire (S := S) s base i k) else none).length ≤
      (L.filter fun k => e.testBit k).length := by
    intro L; induction L with
    | nil => simp
    | cons a as ih =>
        by_cases hb : e.testBit a <;> simp [hb] <;> omega
  refine le_trans (hle_filter (List.range (s + 1))) ?_
  by_cases heq : e = 2 ^ s
  · subst heq
    have hsub : (List.range (s + 1)).filter (fun k => (2 ^ s).testBit k) = [s] := by
      have hbit : ∀ k, (2 ^ s).testBit k = decide (k = s) := by
        intro k
        by_cases hks : k = s
        · subst hks; simp [Nat.testBit_two_pow]
        · simp [Nat.testBit_two_pow, hks, Ne.symm hks]
      simp_rw [hbit]
      rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
      have h0 : (List.range s).filter (fun k => decide (k = s)) = [] := by
        rw [List.filter_eq_nil_iff]; intro k hk; simp only [List.mem_range] at hk
        simp [Nat.ne_of_lt hk]
      simp [h0]
    rw [hsub]; simp [hs]
  · have hlt : e < 2 ^ s := Nat.lt_of_le_of_ne he heq
    have hlast : e.testBit s = false := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil, hlast]
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact le_trans (List.length_filter_le _ _) (by simp)

/-- Product of `w ∈ ws` emitted starting at gate index `gbase`. -/
def emitProdList {S : Type*} {N : Nat} (gbase : Nat) (acc : PlusMulWire S N) :
    List (PlusMulWire S N) → List (PlusMulGate S N) × PlusMulWire S N
  | [] => ([], acc)
  | w :: ws =>
      let res := emitProdList (gbase + 1) (.gate gbase) ws
      (.mul acc w :: res.1, res.2)

/-- Specification of `emitProdList`: exact length `ws.length`, validity, constants, and product. -/
theorem emitProdList_spec {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    [Nontrivial S] {N : Nat} (P : S → Prop) :
    ∀ (ws : List (PlusMulWire S N)) (gbase : Nat) (acc : PlusMulWire S N),
      acc.valid gbase = true → acc.ConstsSatisfy P →
      (∀ w ∈ ws, w.valid gbase = true ∧ w.ConstsSatisfy P) →
      let res := emitProdList gbase acc ws
      res.1.length = ws.length ∧ GatesValidFrom gbase res.1 ∧ (∀ g ∈ res.1, g.ConstsSatisfy P) ∧
      res.2.valid (gbase + ws.length) = true ∧ res.2.ConstsSatisfy P ∧
      ∀ (gs_pre tail : List (PlusMulGate S N)), gs_pre.length = gbase →
        res.2.formalPoly (formalPolyPlusMulGates (gs_pre ++ res.1 ++ tail) []) =
          (acc.formalPoly (formalPolyPlusMulGates gs_pre [])).mul
            ((ws.map fun w => w.formalPoly (formalPolyPlusMulGates gs_pre [])).foldl
              LaurentPoly.mul (LaurentPoly.const N 1)) := by
  intro ws; induction ws with
  | nil =>
      intro gbase acc ha_v ha_P _
      refine ⟨rfl, (fun _ hj => False.elim (Nat.not_lt_zero _ hj)), (fun _ h => by cases h),
        ha_v, ha_P, fun gs_pre tail hlen => ?_⟩
      simp only [emitProdList, List.append_nil, List.map_nil, List.foldl_nil, LaurentPoly.mul_const_one]
      rw [← hlen] at ha_v; exact PlusMulWire.formalPoly_append gs_pre tail ha_v
  | cons w ws ih_ws =>
      intro gbase acc ha_v ha_P hws
      have hw := hws w List.mem_cons_self
      have hws' : ∀ w' ∈ ws, w'.valid (gbase + 1) = true ∧ w'.ConstsSatisfy P := fun w' hw' =>
        have h := hws w' (List.mem_cons_of_mem _ hw')
        ⟨PlusMulWire.valid_mono (Nat.le_add_right _ 1) h.1, h.2⟩
      obtain ⟨hlen, hV, hP, hout_v, hout_P, hfp⟩ :=
        ih_ws (gbase + 1) (.gate gbase) (by simp [PlusMulWire.valid]) trivial hws'
      let res := emitProdList (gbase + 1) (.gate gbase) ws
      refine ⟨by simp [emitProdList, hlen], fun j hj => ?_, fun g hg => ?_,
        by simpa [emitProdList, Nat.add_assoc, Nat.add_comm 1 ws.length] using hout_v, hout_P,
        fun gs_pre tail hlen_pre => ?_⟩
      · cases j with
        | zero => simp [emitProdList, PlusMulGate.valid, ha_v, hw.1]
        | succ j' =>
            have hj' : j' < res.1.length := by simp [emitProdList] at hj; omega
            simpa [emitProdList, Nat.add_assoc, Nat.add_comm 1 j'] using hV j' hj'
      · simp only [emitProdList, List.mem_cons] at hg
        rcases hg with rfl | hg'; · exact ⟨ha_P, hw.2⟩
        · exact hP g hg'
      · have heq1 : (emitProdList gbase acc (w :: ws)).1 = .mul acc w :: res.1 := rfl
        have heq2 : (emitProdList gbase acc (w :: ws)).2 = res.2 := rfl
        have hsplit : gs_pre ++ (.mul acc w :: res.1) ++ tail =
            (gs_pre ++ [.mul acc w]) ++ res.1 ++ tail := by simp [List.append_assoc]
        have hfp' := hfp (gs_pre ++ [.mul acc w]) tail (by simp [hlen_pre])
        rw [heq1, heq2, hsplit, hfp']
        have hgate : PlusMulWire.formalPoly (formalPolyPlusMulGates (gs_pre ++ [.mul acc w]) [])
            (.gate gbase) = (acc.formalPoly (formalPolyPlusMulGates gs_pre [])).mul
              (w.formalPoly (formalPolyPlusMulGates gs_pre [])) := by
          rw [← hlen_pre]
          simpa [PlusMulWire.formalPoly, PlusMulGate.formalPoly] using
            formalPolyPlusMulGates_snoc_getD gs_pre (.mul acc w)
        have hw_app : ∀ w' ∈ ws, w'.formalPoly (formalPolyPlusMulGates (gs_pre ++ [.mul acc w]) []) =
            w'.formalPoly (formalPolyPlusMulGates gs_pre []) := fun w' hw' =>
          PlusMulWire.formalPoly_append gs_pre [.mul acc w]
            (by rw [hlen_pre]; exact (hws w' (List.mem_cons_of_mem _ hw')).1)
        rw [hgate, List.map_congr_left hw_app]
        have hfold_assoc : ∀ (L : List (LaurentPoly S N)) (A B : LaurentPoly S N),
            L.foldl LaurentPoly.mul (A.mul B) = A.mul (L.foldl LaurentPoly.mul B) := by
          intro L; induction L with
          | nil => intro _ _; rfl
          | cons X Xs ihL =>
              intro A B; simp only [List.foldl_cons, LaurentPoly.mul_assoc]; exact ihL A (B.mul X)
        simp only [List.map_cons, List.foldl_cons, LaurentPoly.const_one_mul]
        have hfold_w : (ws.map fun w' => w'.formalPoly (formalPolyPlusMulGates gs_pre [])).foldl
            LaurentPoly.mul (w.formalPoly (formalPolyPlusMulGates gs_pre [])) =
            (w.formalPoly (formalPolyPlusMulGates gs_pre [])).mul
              ((ws.map fun w' => w'.formalPoly (formalPolyPlusMulGates gs_pre [])).foldl
                LaurentPoly.mul (LaurentPoly.const N 1)) := by
          conv_lhs => rw [← LaurentPoly.mul_const_one (w.formalPoly (formalPolyPlusMulGates gs_pre []))]
          exact hfold_assoc _ _ _
        rw [hfold_w, LaurentPoly.mul_assoc]

/-- Build all wires for non-negative monomial `d` (`∀ i, 0 ≤ d.exp i ≤ 2^s`) using `powBase`. -/
def monomWires {S : Type*} {N : Nat} (s powBase : Nat) (d : LaurentMonom N) :
    List (PlusMulWire S N) :=
  (List.finRange N).flatMap fun i => coordWires s powBase i (d.exp i).toNat

/-- Emit a monomial `X^d` using shared `emitAllPow2 s powBase` starting at `gbase`. -/
def emitSmallMonom {S : Type*} [One S] {N : Nat} (s powBase gbase : Nat) (d : LaurentMonom N) :
    List (PlusMulGate S N) × PlusMulWire S N :=
  emitProdList gbase (.const 1) (monomWires s powBase d)

/-- Specification of `emitSmallMonom`: emits `≤ N * s` gates and produces `monom S d`. -/
theorem emitSmallMonom_spec {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    [Nontrivial S] {N : Nat} (P : S → Prop) (hP1 : P 1) {s : Nat} (hs : 1 ≤ s)
    (powBase gbase : Nat) (hle_base : powBase + N * s ≤ gbase) (d : LaurentMonom N)
    (hd_nn : LaurentMonom.IsNonNegMonom d) (hd_le : ∀ i : Fin N, d.exp i ≤ (2 ^ s : Int)) :
    let res := emitSmallMonom (S := S) s powBase gbase d
    res.1.length ≤ N * s ∧
    GatesValidFrom gbase res.1 ∧ (∀ g ∈ res.1, g.ConstsSatisfy P) ∧
    res.2.valid (gbase + res.1.length) = true ∧ res.2.ConstsSatisfy P ∧
    ∀ (gs_pre tail : List (PlusMulGate S N)),
      gs_pre.length = gbase →
      gs_pre = gs_pre.take powBase ++ emitAllPow2 s powBase ++ gs_pre.drop (powBase + N * s) →
      res.2.formalPoly (formalPolyPlusMulGates (gs_pre ++ res.1 ++ tail) []) =
        LaurentPoly.monom S d := by
  let ws := monomWires (S := S) s powBase d
  have hws_len : ws.length ≤ N * s := by
    have hfm : ∀ (L : List (Fin N)),
        (L.flatMap fun i => coordWires (S := S) s powBase i (d.exp i).toNat).length ≤ L.length * s := by
      intro L; induction L with
      | nil => simp
      | cons a as ih =>
          have hnn := hd_nn a; have hle := hd_le a
          have hnat : (d.exp a).toNat ≤ 2 ^ s := by
            have : ((d.exp a).toNat : Int) = d.exp a := Int.toNat_of_nonneg hnn
            have hpow_c : ((2 ^ s : Nat) : Int) = (2 ^ s : Int) := by push_cast; rfl
            exact_mod_cast (by omega : ((d.exp a).toNat : Int) ≤ ((2 ^ s : Nat) : Int))
          have hci := coordWires_length_le (S := S) hs powBase a hnat
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
    simpa [ws, monomWires, List.length_finRange] using hfm (List.finRange N)
  have hws_valid : ∀ w ∈ ws, w.valid gbase = true ∧ w.ConstsSatisfy P := by
    intro w hw; simp only [ws, monomWires, List.mem_flatMap] at hw
    obtain ⟨i, _, hw'⟩ := hw; simp only [coordWires, List.mem_filterMap, List.mem_range] at hw'
    obtain ⟨k, _, hite⟩ := hw'
    split_ifs at hite
    injection hite with hweq; rw [← hweq]
    cases k with
    | zero => simp [pow2Wire, PlusMulWire.valid, PlusMulWire.ConstsSatisfy]
    | succ k' =>
        have hlt : i.val * s + k' < N * s := by
          have hk_lt : k' + 1 < s + 1 := by assumption
          calc i.val * s + k' < i.val * s + s := by omega
            _ = (i.val + 1) * s := by rw [Nat.succ_mul]
            _ ≤ N * s := Nat.mul_le_mul_right s i.isLt
        exact ⟨by simp [pow2Wire, PlusMulWire.valid]; omega,
          by simp [pow2Wire, PlusMulWire.ConstsSatisfy]⟩
  obtain ⟨hlen, hV, hP, hout_v, hout_P, hfp⟩ :=
    emitProdList_spec P ws gbase (.const 1) rfl hP1 hws_valid
  have hm1 : (emitSmallMonom (S := S) s powBase gbase d).1 = (emitProdList gbase (.const 1) ws).1 := rfl
  have hm2 : (emitSmallMonom (S := S) s powBase gbase d).2 = (emitProdList gbase (.const 1) ws).2 := rfl
  refine ⟨by rw [hm1, hlen]; exact hws_len, by rw [hm1]; exact hV,
    by rw [hm1]; exact hP, by rw [hm1, hm2, hlen]; exact hout_v,
    by rw [hm2]; exact hout_P, fun gs_pre tail hlen_pre htake => ?_⟩
  rw [hm1, hm2, hfp gs_pre tail hlen_pre]
  simp only [PlusMulWire.formalPoly, LaurentPoly.const_one_mul]
  have hbit_sum : ∀ (L : List (Fin N)), L.Nodup →
      ((L.flatMap fun i => coordWires (S := S) s powBase i (d.exp i).toNat).map
        fun w => w.formalPoly (formalPolyPlusMulGates gs_pre [])).foldl
          LaurentPoly.mul (LaurentPoly.const N 1) =
        LaurentPoly.monom S ⟨fun j => if j ∈ L then d.exp j else 0⟩ := by
    intro L; induction L with
    | nil =>
        intro _; simp only [List.flatMap_nil, List.map_nil, List.foldl_nil]
        have hz : (⟨fun j => if j ∈ ([] : List (Fin N)) then d.exp j else 0⟩ :
            LaurentMonom N) = 0 := by ext; simp
        rw [hz]; ext m; simp [LaurentPoly.const, LaurentPoly.monom, one_ne_zero]
    | cons a as ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        rw [List.flatMap_cons, List.map_append, List.foldl_append]
        have hfold_mul : ∀ (M : List (LaurentPoly S N)) (A : LaurentPoly S N),
            M.foldl LaurentPoly.mul A = A.mul (M.foldl LaurentPoly.mul (LaurentPoly.const N 1)) := by
          intro M; induction M with
          | nil => intro A; simp
          | cons X Xs ihM =>
              intro A; simp only [List.foldl_cons, LaurentPoly.const_one_mul]
              rw [ihM (A.mul X), ihM X, LaurentPoly.mul_assoc]
        have hcoord : ((coordWires (S := S) s powBase a (d.exp a).toNat).map
            fun w => w.formalPoly (formalPolyPlusMulGates gs_pre [])).foldl
              LaurentPoly.mul (LaurentPoly.const N 1) =
            LaurentPoly.monom S ⟨fun j => if j = a then d.exp a else 0⟩ := by
          have hpow_pre : ∀ k ≤ s,
              (pow2Wire (S := S) s powBase a k).formalPoly (formalPolyPlusMulGates gs_pre []) =
                LaurentPoly.monom S ⟨fun j => if j = a then (2 ^ k : Int) else 0⟩ := by
            intro k hk
            have h1 := emitAllPow2_formalPoly (gs_pre.take powBase) s
              (gs_pre.drop (powBase + N * s)) a k hk
            have hpow_len : (gs_pre.take powBase).length = powBase :=
              List.length_take_of_le (by omega)
            rw [hpow_len, ← htake] at h1; exact h1
          have hfold_bits : ∀ (K : List Nat) (hK : ∀ k ∈ K, k ≤ s),
              ((K.filterMap fun k =>
                  if (d.exp a).toNat.testBit k then some (pow2Wire s powBase a k) else none).map
                fun w => w.formalPoly (formalPolyPlusMulGates gs_pre [])).foldl
                  LaurentPoly.mul (LaurentPoly.const N 1) =
                LaurentPoly.monom S ⟨fun j => if j = a then
                  ((K.map fun k =>
                    if (d.exp a).toNat.testBit k then (2 ^ k : Nat) else (0 : Nat)).sum : Int)
                  else 0⟩ := by
            intro K; induction K with
            | nil =>
                intro _; simp only [List.filterMap_nil, List.map_nil, List.foldl_nil,
                  List.sum_nil, Nat.cast_zero]
                have hz : (⟨fun j => if j = a then (0 : Int) else 0⟩ : LaurentMonom N) = 0 := by
                  ext; simp
                rw [hz]; ext m; simp [LaurentPoly.const, LaurentPoly.monom, one_ne_zero]
            | cons k ks ihK =>
                intro hK
                have ih_ks := ihK fun x hx => hK x (List.mem_cons_of_mem _ hx)
                have hk_s : k ≤ s := hK k List.mem_cons_self
                by_cases hbit : (d.exp a).toNat.testBit k
                · simp only [List.filterMap_cons, hbit, ↓reduceIte, List.map_cons,
                    List.foldl_cons, LaurentPoly.const_one_mul]
                  rw [hfold_mul, ih_ks, hpow_pre k hk_s, LaurentPoly.monom_mul_monom]
                  congr 1; ext j
                  simp only [LaurentMonom.add_exp, List.map_cons, List.sum_cons, hbit, ↓reduceIte]
                  split_ifs
                  · push_cast; rw [Int.add_comm]
                  · simp
                · simp [hbit, ih_ks]
          have hsum_nat : ∀ (n m : Nat),
              ((List.range m).map fun k =>
                if n.testBit k then (2 ^ k : Nat) else (0 : Nat)).sum = n % 2 ^ m := by
            intro n m; induction m with
            | zero => simp [Nat.mod_one]
            | succ m ihm =>
                rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton, ihm]
                have hdiv : n / 2 ^ m % 2 = if n.testBit m then 1 else 0 := by
                  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
                  cases Nat.mod_two_eq_zero_or_one (n / 2 ^ m) with
                  | inl h0 => simp [h0]
                  | inr h1 => simp [h1]
                have hr : n % 2 ^ m < 2 ^ m := Nat.mod_lt _ (Nat.two_pow_pos m)
                have hq : n / 2 ^ m = 2 * (n / 2 ^ m / 2) + n / 2 ^ m % 2 :=
                  (Nat.div_add_mod _ 2).symm
                have hn_eq : n = (2 ^ m * (n / 2 ^ m % 2) + n % 2 ^ m) +
                    2 ^ (m + 1) * (n / 2 ^ m / 2) := by
                  have hdm := Nat.div_add_mod n (2 ^ m); rw [hq] at hdm; rw [pow_succ]; linarith
                have hlt_bnd : 2 ^ m * (n / 2 ^ m % 2) + n % 2 ^ m < 2 ^ (m + 1) := by
                  have hm2 : n / 2 ^ m % 2 ≤ 1 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
                  rw [pow_succ]; nlinarith [Nat.two_pow_pos m]
                have hmod : n % 2 ^ (m + 1) = 2 ^ m * (n / 2 ^ m % 2) + n % 2 ^ m := by
                  calc n % 2 ^ (m + 1)
                      = (2 ^ m * (n / 2 ^ m % 2) + n % 2 ^ m +
                          2 ^ (m + 1) * (n / 2 ^ m / 2)) % 2 ^ (m + 1) := by rw [← hn_eq]
                    _ = 2 ^ m * (n / 2 ^ m % 2) + n % 2 ^ m := by
                        rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod,
                          Nat.mod_eq_of_lt hlt_bnd]
                rw [hmod, hdiv]; split_ifs <;> omega
          have hres := hfold_bits (List.range (s + 1)) fun k hk => by
            simp only [List.mem_range] at hk; omega
          rw [hsum_nat (d.exp a).toNat (s + 1)] at hres
          have hlt2 : (d.exp a).toNat < 2 ^ (s + 1) := by
            have hle_s : (d.exp a).toNat ≤ 2 ^ s := by
              rw [← Int.ofNat_le, Int.toNat_of_nonneg (hd_nn a), Int.natCast_pow]; exact hd_le a
            have h2p : 0 < 2 ^ s := Nat.two_pow_pos s; rw [pow_succ]; omega
          rw [Nat.mod_eq_of_lt hlt2, Int.toNat_of_nonneg (hd_nn a)] at hres
          exact hres
        rw [hcoord, hfold_mul, ih hnd.2, LaurentPoly.monom_mul_monom]
        congr 1; ext j; simp only [LaurentMonom.add_exp, List.mem_cons]
        by_cases hja : j = a
        · subst hja; simp [hnd.1]
        · simp [hja]
  have hfin := hbit_sum (List.finRange N) (List.nodup_finRange N)
  refine hfin.trans ?_; congr 1; ext j; simp [List.mem_finRange]

/-- Contraction invariant for **Lemma 2** (`[TR20-E2]`): `none` tracks `0`, `some w` tracks `[P_k]`. -/
def ContractInv {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S] {N : Nat}
    (P : S → Prop) (proc : List (PlusMulGate S N)) (accG : List (PlusMulGate S N))
    (outMap : List (Option (PlusMulWire S N))) : Prop :=
  outMap.length = proc.length ∧
    ∀ (k : Nat) (hk : k < outMap.length),
      let P_k := (formalPolyPlusMulGates proc []).getD k (LaurentPoly.zero S N)
      match outMap[k]'hk with
      | none => P_k = LaurentPoly.zero S N
      | some w =>
          P_k.supp.Nonempty ∧ w.valid accG.length = true ∧ w.ConstsSatisfy P ∧
          w.formalPoly (formalPolyPlusMulGates accG []) = LaurentPoly.contract P_k

/-- Resolve a `PlusMulWire` against `ContractInv` into an `Option (PlusMulWire S N)` and formal poly. -/
def resolveContractWire {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} (outMap : List (Option (PlusMulWire S N))) (polys : List (LaurentPoly S N)) :
    PlusMulWire S N → Option (PlusMulWire S N) × LaurentPoly S N
  | .const c => (if c = 0 then none else some (.const c), LaurentPoly.const N c)
  | .var i => (some (.const 1), LaurentPoly.var S i)
  | .gate idx => (outMap.getD idx none, polys.getD idx (LaurentPoly.zero S N))

/-- Soundness of `resolveContractWire` under `ContractInv`. -/
theorem resolveContractWire_spec {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    [Nontrivial S] {N : Nat} {P : S → Prop} (hP1 : P 1)
    {proc : List (PlusMulGate S N)} {accG : List (PlusMulGate S N)}
    {outMap : List (Option (PlusMulWire S N))} (hinv : ContractInv P proc accG outMap)
    {w : PlusMulWire S N} (hw_v : w.valid proc.length = true) (hw_P : w.ConstsSatisfy P) :
    let res := resolveContractWire outMap (formalPolyPlusMulGates proc []) w
    res.2 = w.formalPoly (formalPolyPlusMulGates proc []) ∧
      match res.1 with
      | none => res.2 = LaurentPoly.zero S N
      | some w' =>
          res.2.supp.Nonempty ∧ w'.valid accG.length = true ∧ w'.ConstsSatisfy P ∧
          w'.formalPoly (formalPolyPlusMulGates accG []) = LaurentPoly.contract res.2 := by
  cases w with
  | const c =>
      by_cases hc : c = 0
      · subst hc; simp [resolveContractWire, PlusMulWire.formalPoly]
      · refine ⟨rfl, ?_⟩
        simp only [resolveContractWire, hc, ↓reduceIte, PlusMulWire.formalPoly]
        refine ⟨⟨0, by simp [LaurentPoly.const, hc]⟩, rfl, hw_P, ?_⟩
        simp [PlusMulWire.formalPoly, LaurentPoly.contract_const]
  | var i =>
      refine ⟨rfl, ?_⟩
      simp only [resolveContractWire, PlusMulWire.formalPoly]
      have h1 : (1 : S) ≠ 0 := one_ne_zero
      refine ⟨⟨LaurentMonom.unitMonom i, by simp [LaurentPoly.var, LaurentPoly.monom, h1]⟩,
        rfl, hP1, ?_⟩
      simp [PlusMulWire.formalPoly, LaurentPoly.contract_var]
  | gate idx =>
      have hidx : idx < outMap.length := by rw [hinv.1]; exact of_decide_eq_true hw_v
      refine ⟨rfl, ?_⟩
      simpa [resolveContractWire, List.getD_eq_getElem?_getD, hidx, PlusMulWire.formalPoly] using
        hinv.2 idx hidx

/-- Lift `ContractInv` across `accG ++ tailG` and `proc ++ [g]`. -/
theorem contractInv_snoc {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    {N : Nat} {P : S → Prop} {proc : List (PlusMulGate S N)} {accG tailG : List (PlusMulGate S N)}
    {outMap : List (Option (PlusMulWire S N))} (hinv : ContractInv P proc accG outMap)
    (g : PlusMulGate S N) (newW? : Option (PlusMulWire S N))
    (hne : let Q := g.formalPoly (formalPolyPlusMulGates proc [])
      match newW? with
      | none => Q = LaurentPoly.zero S N
      | some w => Q.supp.Nonempty ∧ w.valid (accG ++ tailG).length = true ∧ w.ConstsSatisfy P ∧
          w.formalPoly (formalPolyPlusMulGates (accG ++ tailG) []) = LaurentPoly.contract Q) :
    ContractInv P (proc ++ [g]) (accG ++ tailG) (outMap ++ [newW?]) := by
  refine ⟨by simp [hinv.1], fun k hk => ?_⟩
  by_cases hlt : k < outMap.length
  · have h_old := hinv.2 k hlt
    have hk_eq : (outMap ++ [newW?])[k]'hk = outMap[k]'hlt := List.getElem_append_left hlt
    have hq_eq : (formalPolyPlusMulGates (proc ++ [g]) []).getD k (LaurentPoly.zero S N) =
        (formalPolyPlusMulGates proc []).getD k (LaurentPoly.zero S N) := by
      have hk_p : k < (formalPolyPlusMulGates proc []).length := by
        rw [formalPolyPlusMulGates_length, List.length_nil, Nat.zero_add, ← hinv.1]; exact hlt
      simp only [List.getD_eq_getElem?_getD, formalPolyPlusMulGates_append]
      rw [formalPolyPlusMulGates_getElem?_prefix [g] _ k hk_p]
    rw [hk_eq, hq_eq]
    cases hok : outMap[k]'hlt with
    | none => rw [hok] at h_old; exact h_old
    | some w =>
        rw [hok] at h_old
        obtain ⟨hne_p, hw_v, hw_P, hw_fp⟩ := h_old
        exact ⟨hne_p, PlusMulWire.valid_mono (by simp : accG.length ≤ (accG ++ tailG).length) hw_v,
          hw_P, (PlusMulWire.formalPoly_append accG tailG hw_v).trans hw_fp⟩
  · have hkeq : k = outMap.length := by rw [List.length_append, List.length_singleton] at hk; omega
    subst hkeq
    have hk_eq : (outMap ++ [newW?])[outMap.length]'hk = newW? := by simp
    have hq_eq : (formalPolyPlusMulGates (proc ++ [g]) [])[outMap.length]?.getD
        (LaurentPoly.zero S N) = g.formalPoly (formalPolyPlusMulGates proc []) := by
      rw [← List.getD_eq_getElem?_getD, hinv.1]; exact formalPolyPlusMulGates_snoc_getD proc g
    simpa [hk_eq, hq_eq] using hne

/-- Recursive builder for **Lemma 2** (`[TR20-E2]`). -/
def buildLemma2Loop {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    [Nontrivial S] {N : Nat} (s : Nat) :
    List (PlusMulGate S N) → List (PlusMulGate S N) → List (LaurentPoly S N) →
      List (PlusMulGate S N) → List (Option (PlusMulWire S N)) →
      List (PlusMulGate S N) × List (Option (PlusMulWire S N))
  | [], _, _, accG, outMap => (accG, outMap)
  | g :: gs, proc, polys, accG, outMap =>
      let polys' := polys ++ [g.formalPoly polys]
      let proc' := proc ++ [g]
      match g with
      | .mul l r =>
          let (w1?, _) := resolveContractWire outMap polys l
          let (w2?, _) := resolveContractWire outMap polys r
          match w1?, w2? with
          | some w1, some w2 =>
              let b := accG.length
              buildLemma2Loop s gs proc' polys' (accG ++ [.mul w1 w2]) (outMap ++ [some (.gate b)])
          | _, _ =>
              buildLemma2Loop s gs proc' polys' accG (outMap ++ [none])
      | .add l r =>
          let (w1?, P1) := resolveContractWire outMap polys l
          let (w2?, P2) := resolveContractWire outMap polys r
          match w1?, w2? with
          | none, _ => buildLemma2Loop s gs proc' polys' accG (outMap ++ [w2?])
          | some _, none => buildLemma2Loop s gs proc' polys' accG (outMap ++ [w1?])
          | some w1, some w2 =>
              let M := LaurentPoly.greatestFactor (P1.add P2)
              let d1 := LaurentPoly.greatestFactor P1 - M
              let d2 := LaurentPoly.greatestFactor P2 - M
              let m1 := emitSmallMonom s 0 accG.length d1
              let b1 := accG.length + m1.1.length
              let m2 := emitSmallMonom s 0 b1 d2
              let b2 := b1 + m2.1.length
              let tailG : List (PlusMulGate S N) :=
                m1.1 ++ m2.1 ++ [.mul m1.2 w1, .mul m2.2 w2, .add (.gate b2) (.gate (b2 + 1))]
              buildLemma2Loop s gs proc' polys' (accG ++ tailG) (outMap ++ [some (.gate (b2 + 2))])

/-- Step-by-step invariant for `buildLemma2Loop` (`[TR20-E2]`). -/
theorem buildLemma2Loop_spec {S : Type*} [CommSemiring S] [DecidableEq S] [IsPosZeroSemiring S]
    [Nontrivial S] {N : Nat} (P : S → Prop) (hP1 : P 1) (s : Nat) (hs : 1 ≤ s) :
    ∀ (gs proc accG : List (PlusMulGate S N)) (outMap : List (Option (PlusMulWire S N))),
      proc.length + gs.length = s →
      (∀ (i : Nat) (hi : i < gs.length), (gs[i]'hi).valid (proc.length + i) = true) →
      (∀ g ∈ gs, g.ConstsSatisfy P) →
      (∃ rest : List (PlusMulGate S N), accG = emitAllPow2 s 0 ++ rest) →
      GatesValidFrom 0 accG → (∀ g ∈ accG, g.ConstsSatisfy P) →
      ContractInv P proc accG outMap →
      let res := buildLemma2Loop s gs proc (formalPolyPlusMulGates proc []) accG outMap
      res.1.length ≤ accG.length + gs.length * (2 * N * s + 3) ∧
      GatesValidFrom 0 res.1 ∧ (∀ g ∈ res.1, g.ConstsSatisfy P) ∧
      ContractInv P (proc ++ gs) res.1 res.2
  | [], proc, accG, outMap, _, _, _, _, hWF_G, hP_G, hinv => by
      refine ⟨by simp [buildLemma2Loop], by simpa [buildLemma2Loop] using hWF_G,
        by simpa [buildLemma2Loop] using hP_G, by simpa [buildLemma2Loop] using hinv⟩
  | g :: gs, proc, accG, outMap, hlen_sum, hWF_gs, hP_gs, hpow, hWF_G, hP_G, hinv => by
      simp only [List.length_cons] at hlen_sum
      have hg_P := hP_gs g List.mem_cons_self
      have hg_v : g.valid proc.length = true := by simpa using hWF_gs 0 (Nat.zero_lt_succ _)
      have hgs_P : ∀ g' ∈ gs, g'.ConstsSatisfy P := fun g' hg' => hP_gs g' (List.mem_cons_of_mem _ hg')
      have hgs_v : ∀ i (hi : i < gs.length), gs[i].valid ((proc ++ [g]).length + i) = true := fun i hi => by
        simpa [List.length_append, Nat.add_assoc, Nat.add_comm 1 i] using hWF_gs (i + 1) (Nat.succ_lt_succ hi)
      have hpow_len : N * s ≤ accG.length := by obtain ⟨rest, rfl⟩ := hpow; simp [emitAllPow2_length]
      have hpoly_exp : ∀ (w : PlusMulWire S N), w.valid proc.length = true →
          PolyExpLe s (w.formalPoly (formalPolyPlusMulGates proc [])) := by
        intro w hw
        have hb := formalPolyPlusMulGates_exp_bound proc []
          (fun _ h => False.elim (Nat.not_lt_zero _ h))
        rw [List.length_nil, Nat.zero_add, formalPolyPlusMulGates_length, List.length_nil,
          Nat.zero_add] at hb
        cases w with
        | const c =>
            intro m hm j; rw [PlusMulWire.formalPoly, LaurentPoly.mem_supp_const] at hm
            rw [hm.2]; simp
        | var i =>
            intro m hm j; dsimp [PlusMulWire.formalPoly, LaurentPoly.var, LaurentPoly.monom] at hm
            split_ifs at hm with h1
            · exact False.elim (Finset.notMem_empty _ hm)
            · rw [Finset.mem_singleton.mp hm]; dsimp [LaurentMonom.unitMonom]
              have h1le : (1 : Int) ≤ 2 ^ s := by exact_mod_cast @Nat.one_le_two_pow s
              have h0le : (0 : Int) ≤ 2 ^ s := by exact_mod_cast Nat.zero_le (2 ^ s)
              split_ifs <;> assumption
        | gate idx =>
            exact polyExpLe_mono (by omega : proc.length ≤ s) (hb idx (of_decide_eq_true hw))
      have hpoly_nl : ∀ (w : PlusMulWire S N),
          (w.formalPoly (formalPolyPlusMulGates proc [])).IsNonLaurent := fun w =>
        plusMulWire_isNonLaurent _
          (formalPolyPlusMulGates_isNonLaurent proc [] (fun _ h => by cases h)) w
      let polys := formalPolyPlusMulGates proc []
      cases g with
      | mul l r =>
          simp only [PlusMulGate.ConstsSatisfy] at hg_P
          simp only [PlusMulGate.valid, Bool.and_eq_true] at hg_v
          let r1 := resolveContractWire outMap polys l
          let r2 := resolveContractWire outMap polys r
          obtain ⟨hP1_eq, h1_spec⟩ := resolveContractWire_spec hP1 hinv hg_v.1 hg_P.1
          obtain ⟨hP2_eq, h2_spec⟩ := resolveContractWire_spec hP1 hinv hg_v.2 hg_P.2
          have hP1_eq' : r1.2 = l.formalPoly polys := hP1_eq
          have hP2_eq' : r2.2 = r.formalPoly polys := hP2_eq
          have hpolys_eq : formalPolyPlusMulGates proc [] ++
              [PlusMulGate.formalPoly (formalPolyPlusMulGates proc []) (.mul l r)] =
              formalPolyPlusMulGates (proc ++ [.mul l r]) [] := by
            rw [formalPolyPlusMulGates_append]; rfl
          dsimp only [buildLemma2Loop]; rw [hpolys_eq]
          cases hw1 : r1.1 with
          | none =>
              have h1z : r1.2 = LaurentPoly.zero S N := by simpa [r1, polys, hw1] using h1_spec
              have hprod0 : (PlusMulGate.mul l r).formalPoly polys = LaurentPoly.zero S N := by
                simp only [PlusMulGate.formalPoly, ← hP1_eq', h1z, LaurentPoly.zero_mul]
              have hrec := buildLemma2Loop_spec P hP1 s hs gs (proc ++ [.mul l r]) accG
                (outMap ++ [none]) (by simp; omega) hgs_v hgs_P hpow hWF_G hP_G
                (by simpa using contractInv_snoc (tailG := []) hinv (.mul l r) none hprod0)
              have hlen_le : accG.length + gs.length * (2 * N * s + 3) ≤
                  accG.length + (PlusMulGate.mul l r :: gs).length * (2 * N * s + 3) := by
                simp [Nat.succ_mul]
              dsimp only; refine ⟨le_trans hrec.1 hlen_le, hrec.2.1, hrec.2.2.1, ?_⟩
              simpa [List.append_assoc] using hrec.2.2.2
          | some w1 =>
              obtain ⟨hne1, hv1, hP1_w, hfp1⟩ : r1.2.supp.Nonempty ∧
                  w1.valid accG.length = true ∧ w1.ConstsSatisfy P ∧
                  w1.formalPoly (formalPolyPlusMulGates accG []) = r1.2.contract := by
                simpa [r1, polys, hw1] using h1_spec
              cases hw2 : r2.1 with
              | none =>
                  have h2z : r2.2 = LaurentPoly.zero S N := by simpa [r2, polys, hw2] using h2_spec
                  have hprod0 : (PlusMulGate.mul l r).formalPoly polys = LaurentPoly.zero S N := by
                    simp only [PlusMulGate.formalPoly, ← hP2_eq', h2z, LaurentPoly.mul_zero]
                  have hrec := buildLemma2Loop_spec P hP1 s hs gs (proc ++ [.mul l r]) accG
                    (outMap ++ [none]) (by simp; omega) hgs_v hgs_P hpow hWF_G hP_G
                    (by simpa using contractInv_snoc (tailG := []) hinv (.mul l r) none hprod0)
                  have hlen_le : accG.length + gs.length * (2 * N * s + 3) ≤
                      accG.length + (PlusMulGate.mul l r :: gs).length * (2 * N * s + 3) := by
                    simp [Nat.succ_mul]
                  dsimp only; refine ⟨le_trans hrec.1 hlen_le, hrec.2.1, hrec.2.2.1, ?_⟩
                  simpa [List.append_assoc] using hrec.2.2.2
              | some w2 =>
                  obtain ⟨hne2, hv2, hP2_w, hfp2⟩ : r2.2.supp.Nonempty ∧
                      w2.valid accG.length = true ∧ w2.ConstsSatisfy P ∧
                      w2.formalPoly (formalPolyPlusMulGates accG []) = r2.2.contract := by
                    simpa [r2, polys, hw2] using h2_spec
                  let b := accG.length; let tailG : List (PlusMulGate S N) := [.mul w1 w2]
                  have htail_V : GatesValidFrom accG.length tailG := fun j hj => by
                    have : j = 0 := by simp [tailG] at hj; omega
                    subst this; simp [tailG, PlusMulGate.valid, hv1, hv2]
                  have htail_P : ∀ g' ∈ accG ++ tailG, g'.ConstsSatisfy P := fun g' hg' => by
                    rcases List.mem_append.mp hg' with h1 | h2
                    · exact hP_G g' h1
                    · rw [List.mem_singleton.mp h2]; exact ⟨hP1_w, hP2_w⟩
                  have hne_prod : ((PlusMulGate.mul l r).formalPoly polys).supp.Nonempty := by
                    obtain ⟨p, hp⟩ := hne1; obtain ⟨q, hq⟩ := hne2
                    exact ⟨p + q, Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr
                      ⟨by rwa [← hP1_eq'], by rwa [← hP2_eq']⟩, rfl⟩⟩
                  have hgate_fp : (PlusMulWire.gate b : PlusMulWire S N).formalPoly
                      (formalPolyPlusMulGates (accG ++ tailG) []) =
                      LaurentPoly.contract ((PlusMulGate.mul l r).formalPoly polys) := by
                    simp only [PlusMulWire.formalPoly, tailG, b]
                    rw [formalPolyPlusMulGates_snoc_getD accG (.mul w1 w2), PlusMulGate.formalPoly,
                      hfp1, hfp2, PlusMulGate.formalPoly, ← hP1_eq', ← hP2_eq',
                      LaurentPoly.contract_mul hne1 hne2]
                  have hpow' : ∃ rest, accG ++ tailG = emitAllPow2 s 0 ++ rest := by
                    obtain ⟨rest, rfl⟩ := hpow; exact ⟨rest ++ tailG, by simp [List.append_assoc]⟩
                  have hrec := buildLemma2Loop_spec P hP1 s hs gs (proc ++ [.mul l r])
                    (accG ++ tailG) (outMap ++ [some (.gate b)]) (by simp; omega) hgs_v hgs_P
                    hpow' (gatesValidFrom_append hWF_G (by simpa only [Nat.zero_add] using htail_V))
                    htail_P (contractInv_snoc hinv (.mul l r) (some (.gate b))
                      ⟨hne_prod, by simp [PlusMulWire.valid, tailG, b], trivial, hgate_fp⟩)
                  have hlen_le : (accG ++ tailG).length + gs.length * (2 * N * s + 3) ≤
                      accG.length + (PlusMulGate.mul l r :: gs).length * (2 * N * s + 3) := by
                    simp [tailG, Nat.succ_mul]; omega
                  dsimp only [tailG, b] at hrec hlen_le ⊢
                  refine ⟨le_trans hrec.1 hlen_le, hrec.2.1, hrec.2.2.1, ?_⟩
                  simpa [List.append_assoc] using hrec.2.2.2
      | add l r =>
          simp only [PlusMulGate.ConstsSatisfy] at hg_P
          simp only [PlusMulGate.valid, Bool.and_eq_true] at hg_v
          let r1 := resolveContractWire outMap polys l
          let r2 := resolveContractWire outMap polys r
          obtain ⟨hP1_eq, h1_spec⟩ := resolveContractWire_spec hP1 hinv hg_v.1 hg_P.1
          obtain ⟨hP2_eq, h2_spec⟩ := resolveContractWire_spec hP1 hinv hg_v.2 hg_P.2
          have hP1_eq' : r1.2 = l.formalPoly polys := hP1_eq
          have hP2_eq' : r2.2 = r.formalPoly polys := hP2_eq
          have hpolys_eq : formalPolyPlusMulGates proc [] ++
              [PlusMulGate.formalPoly (formalPolyPlusMulGates proc []) (.add l r)] =
              formalPolyPlusMulGates (proc ++ [.add l r]) [] := by
            rw [formalPolyPlusMulGates_append]; rfl
          dsimp only [buildLemma2Loop]; rw [hpolys_eq]
          cases hw1 : r1.1 with
          | none =>
              have h1z : r1.2 = LaurentPoly.zero S N := by simpa [r1, polys, hw1] using h1_spec
              have hsum : (PlusMulGate.add l r).formalPoly polys = r2.2 := by
                simp only [PlusMulGate.formalPoly, ← hP1_eq', ← hP2_eq', h1z, LaurentPoly.zero_add]
              cases hw2 : r2.1 with
              | none =>
                  have h2z0 : r2.2 = LaurentPoly.zero S N := by simpa [r2, polys, hw2] using h2_spec
                  have h2z : (PlusMulGate.add l r).formalPoly polys = LaurentPoly.zero S N :=
                    hsum.trans h2z0
                  have hinv' : ContractInv P (proc ++ [.add l r]) accG (outMap ++ [none]) := by
                    simpa using contractInv_snoc (tailG := []) hinv (.add l r) none h2z
                  have hrec := buildLemma2Loop_spec P hP1 s hs gs (proc ++ [.add l r]) accG
                    (outMap ++ [none]) (by simp; omega) hgs_v hgs_P hpow hWF_G hP_G hinv'
                  have hlen_le : accG.length + gs.length * (2 * N * s + 3) ≤
                      accG.length + (PlusMulGate.add l r :: gs).length * (2 * N * s + 3) := by
                    simp [Nat.succ_mul]
                  dsimp only; refine ⟨le_trans hrec.1 hlen_le, hrec.2.1, hrec.2.2.1, ?_⟩
                  simpa [List.append_assoc] using hrec.2.2.2
              | some w2 =>
                  obtain ⟨hne2, hv2, hP2_w, hfp2⟩ : r2.2.supp.Nonempty ∧
                      w2.valid accG.length = true ∧ w2.ConstsSatisfy P ∧
                      w2.formalPoly (formalPolyPlusMulGates accG []) = r2.2.contract := by
                    simpa [r2, polys, hw2] using h2_spec
                  have hinv' : ContractInv P (proc ++ [.add l r]) accG (outMap ++ [some w2]) := by
                    simpa using contractInv_snoc (tailG := []) hinv (.add l r) (some w2)
                      (by rw [hsum]; exact ⟨hne2, by simpa using hv2, hP2_w, by simpa using hfp2⟩)
                  have hrec := buildLemma2Loop_spec P hP1 s hs gs (proc ++ [.add l r]) accG
                    (outMap ++ [some w2]) (by simp; omega) hgs_v hgs_P hpow hWF_G hP_G hinv'
                  have hlen_le : accG.length + gs.length * (2 * N * s + 3) ≤
                      accG.length + (PlusMulGate.add l r :: gs).length * (2 * N * s + 3) := by
                    simp [Nat.succ_mul]
                  dsimp only; refine ⟨le_trans hrec.1 hlen_le, hrec.2.1, hrec.2.2.1, ?_⟩
                  simpa [List.append_assoc] using hrec.2.2.2
          | some w1 =>
              obtain ⟨hne1, hv1, hP1_w, hfp1⟩ : r1.2.supp.Nonempty ∧
                  w1.valid accG.length = true ∧ w1.ConstsSatisfy P ∧
                  w1.formalPoly (formalPolyPlusMulGates accG []) = r1.2.contract := by
                simpa [r1, polys, hw1] using h1_spec
              cases hw2 : r2.1 with
              | none =>
                  have h2z : r2.2 = LaurentPoly.zero S N := by simpa [r2, polys, hw2] using h2_spec
                  have hsum : (PlusMulGate.add l r).formalPoly polys = r1.2 := by
                    simp only [PlusMulGate.formalPoly, ← hP1_eq', ← hP2_eq', h2z, LaurentPoly.add_zero]
                  have hinv' : ContractInv P (proc ++ [.add l r]) accG (outMap ++ [some w1]) := by
                    simpa using contractInv_snoc (tailG := []) hinv (.add l r) (some w1)
                      (by rw [hsum]; exact ⟨hne1, by simpa using hv1, hP1_w, by simpa using hfp1⟩)
                  have hrec := buildLemma2Loop_spec P hP1 s hs gs (proc ++ [.add l r]) accG
                    (outMap ++ [some w1]) (by simp; omega) hgs_v hgs_P hpow hWF_G hP_G hinv'
                  have hlen_le : accG.length + gs.length * (2 * N * s + 3) ≤
                      accG.length + (PlusMulGate.add l r :: gs).length * (2 * N * s + 3) := by
                    simp [Nat.succ_mul]
                  dsimp only; refine ⟨le_trans hrec.1 hlen_le, hrec.2.1, hrec.2.2.1, ?_⟩
                  simpa [List.append_assoc] using hrec.2.2.2
              | some w2 =>
                  obtain ⟨hne2, hv2, hP2_w, hfp2⟩ : r2.2.supp.Nonempty ∧
                      w2.valid accG.length = true ∧ w2.ConstsSatisfy P ∧
                      w2.formalPoly (formalPolyPlusMulGates accG []) = r2.2.contract := by
                    simpa [r2, polys, hw2] using h2_spec
                  let M := LaurentPoly.greatestFactor (r1.2.add r2.2)
                  let d1 := LaurentPoly.greatestFactor r1.2 - M
                  let d2 := LaurentPoly.greatestFactor r2.2 - M
                  have hgf := LaurentPoly.property_star_greatestFactor_add hne1 hne2
                  have hd1_nn : LaurentMonom.IsNonNegMonom d1 := fun i => by
                    have := hgf.1 i; simp only [d1, M, LaurentMonom.sub_exp]; omega
                  have hd2_nn : LaurentMonom.IsNonNegMonom d2 := fun i => by
                    have := hgf.2.1 i; simp only [d2, M, LaurentMonom.sub_exp]; omega
                  have hM_nn : LaurentMonom.IsNonNegMonom M :=
                    LaurentPoly.isNonNegMonom_greatestFactor
                      (LaurentPoly.isNonLaurent_add (by rw [hP1_eq']; exact hpoly_nl l)
                        (by rw [hP2_eq']; exact hpoly_nl r))
                  have hd1_le : ∀ i : Fin N, d1.exp i ≤ (2 ^ s : Int) := fun i => by
                    obtain ⟨m₁, hm₁⟩ := hne1
                    have hg1 := LaurentPoly.greatestFactor_le_of_mem hm₁ i
                    have he1 := hpoly_exp l hg_v.1 m₁ (by rwa [← hP1_eq']) i
                    have hm := hM_nn i; simp only [d1, LaurentMonom.sub_exp]; omega
                  have hd2_le : ∀ i : Fin N, d2.exp i ≤ (2 ^ s : Int) := fun i => by
                    obtain ⟨m₂, hm₂⟩ := hne2
                    have hg2 := LaurentPoly.greatestFactor_le_of_mem hm₂ i
                    have he2 := hpoly_exp r hg_v.2 m₂ (by rwa [← hP2_eq']) i
                    have hm := hM_nn i; simp only [d2, LaurentMonom.sub_exp]; omega
                  let m1 := emitSmallMonom (S := S) s 0 accG.length d1
                  let b1 := accG.length + m1.1.length
                  let m2 := emitSmallMonom (S := S) s 0 b1 d2
                  let b2 := b1 + m2.1.length
                  let tail3 : List (PlusMulGate S N) :=
                    [.mul m1.2 w1, .mul m2.2 w2, .add (.gate b2) (.gate (b2 + 1))]
                  let tailG := m1.1 ++ m2.1 ++ tail3
                  obtain ⟨hm1_len, hm1_V, hm1_P, hm1_ov, hm1_oP, hm1_fp⟩ :=
                    emitSmallMonom_spec P hP1 hs 0 accG.length (by omega) d1 hd1_nn hd1_le
                  obtain ⟨hm2_len, hm2_V, hm2_P, hm2_ov, hm2_oP, hm2_fp⟩ :=
                    emitSmallMonom_spec P hP1 hs 0 b1 (by omega) d2 hd2_nn hd2_le
                  have htail3_V : GatesValidFrom b2 tail3 := fun j hj => by
                    rcases (by simp [tail3] at hj; omega : j = 0 ∨ j = 1 ∨ j = 2) with
                      rfl | rfl | rfl
                    · simp only [tail3, List.getElem_cons_zero, PlusMulGate.valid, Bool.and_eq_true]
                      exact ⟨PlusMulWire.valid_mono (by dsimp [b1, b2, m1, m2]; omega) hm1_ov,
                        PlusMulWire.valid_mono (by dsimp [b1, b2, m1, m2]; omega) hv1⟩
                    · simp only [tail3, List.getElem_cons_succ, List.getElem_cons_zero,
                        PlusMulGate.valid, Bool.and_eq_true]
                      exact ⟨PlusMulWire.valid_mono (by dsimp [b2, m2]; omega) hm2_ov,
                        PlusMulWire.valid_mono (by dsimp [b1, b2, m1, m2]; omega) hv2⟩
                    · simp [tail3, PlusMulGate.valid, PlusMulWire.valid]
                  have htail_V : GatesValidFrom accG.length tailG :=
                    gatesValidFrom_append (gatesValidFrom_append hm1_V (by simpa [b1] using hm2_V))
                      (by simpa [List.length_append, b1, b2, Nat.add_assoc] using htail3_V)
                  have htail_P : ∀ g' ∈ accG ++ tailG, g'.ConstsSatisfy P := fun g' hg' => by
                    rcases List.mem_append.mp hg' with h0 | h1
                    · exact hP_G g' h0
                    · rcases List.mem_append.mp h1 with h12 | h3
                      · rcases List.mem_append.mp h12 with ha | hb
                        · exact hm1_P g' ha
                        · exact hm2_P g' hb
                      · simp only [tail3, List.mem_cons, List.mem_singleton, List.not_mem_nil,
                          or_false] at h3
                        rcases h3 with rfl | rfl | rfl
                        · exact ⟨hm1_oP, hP1_w⟩
                        · exact ⟨hm2_oP, hP2_w⟩
                        · exact ⟨trivial, trivial⟩
                  have htake_accG : accG = accG.take 0 ++ emitAllPow2 s 0 ++
                      accG.drop (0 + N * s) := by
                    obtain ⟨rest, hrest⟩ := hpow
                    rw [hrest, List.take_zero, List.nil_append, Nat.zero_add,
                      ← emitAllPow2_length (S := S) (N := N) s 0, List.drop_left]
                  have htake_accG1 : accG ++ m1.1 = (accG ++ m1.1).take 0 ++
                      emitAllPow2 s 0 ++ (accG ++ m1.1).drop (0 + N * s) := by
                    obtain ⟨rest, hrest⟩ := hpow
                    have hsplit : accG ++ m1.1 = emitAllPow2 s 0 ++ (rest ++ m1.1) := by
                      rw [hrest, List.append_assoc]
                    rw [hsplit, List.take_zero, List.nil_append, Nat.zero_add,
                      ← emitAllPow2_length (S := S) (N := N) s 0, List.drop_left]
                  let pre0 := accG ++ m1.1 ++ m2.1
                  have hlen_b2 : pre0.length = b2 := by
                    simp [pre0, b1, b2, List.length_append, Nat.add_assoc]
                  have hsplit0 : accG ++ tailG = pre0 ++ tail3 ++ [] := by
                    simp [pre0, tailG, List.append_assoc]
                  have hblk0 : (PlusMulWire.gate b2 : PlusMulWire S N).formalPoly
                      (formalPolyPlusMulGates (accG ++ tailG) []) =
                      (LaurentPoly.monom S d1).mul (LaurentPoly.contract r1.2) := by
                    have hd := formalPolyPlusMulGates_block_getD pre0 tail3 [] 0 (by simp [tail3])
                    rw [hlen_b2, Nat.add_zero] at hd
                    have hm1_v := hm1_fp accG m2.1 rfl htake_accG
                    have hw1_v : w1.formalPoly (formalPolyPlusMulGates pre0 []) =
                        LaurentPoly.contract r1.2 := by
                      rw [← hfp1]; simpa [pre0, List.append_assoc] using
                        PlusMulWire.formalPoly_append accG (m1.1 ++ m2.1) hv1
                    rw [hsplit0]
                    change (formalPolyPlusMulGates (pre0 ++ tail3 ++ []) []).getD b2
                      (LaurentPoly.zero S N) = _
                    rw [hd]; simp only [tail3, List.take_zero, List.getElem_cons_zero,
                      List.append_nil, PlusMulGate.formalPoly]
                    change (m1.2.formalPoly (formalPolyPlusMulGates (accG ++ m1.1 ++ m2.1) [])).mul
                      (w1.formalPoly (formalPolyPlusMulGates pre0 [])) = _
                    rw [hm1_v, hw1_v]
                  have hblk1 : (PlusMulWire.gate (b2 + 1) : PlusMulWire S N).formalPoly
                      (formalPolyPlusMulGates (accG ++ tailG) []) =
                      (LaurentPoly.monom S d2).mul (LaurentPoly.contract r2.2) := by
                    have hd := formalPolyPlusMulGates_block_getD pre0 tail3 [] 1 (by simp [tail3])
                    rw [hlen_b2] at hd
                    have hm2_v := hm2_fp (accG ++ m1.1) [.mul m1.2 w1] (by simp [b1]) htake_accG1
                    have hpre1 : pre0 ++ tail3.take 1 =
                        accG ++ (m1.1 ++ m2.1 ++ [.mul m1.2 w1]) := by
                      simp [pre0, tail3, List.append_assoc]
                    have hw2_v : w2.formalPoly
                        (formalPolyPlusMulGates (pre0 ++ tail3.take 1) []) =
                        LaurentPoly.contract r2.2 := by
                      rw [← hfp2, hpre1]
                      exact PlusMulWire.formalPoly_append accG
                        (m1.1 ++ m2.1 ++ [.mul m1.2 w1]) hv2
                    rw [hsplit0]
                    change (formalPolyPlusMulGates (pre0 ++ tail3 ++ []) []).getD (b2 + 1)
                      (LaurentPoly.zero S N) = _
                    rw [hd]; simp only [tail3, List.take_succ_cons, List.take_zero,
                      List.getElem_cons_succ, List.getElem_cons_zero, PlusMulGate.formalPoly]
                    rw [show pre0 ++ [.mul m1.2 w1] = (accG ++ m1.1) ++ m2.1 ++ [.mul m1.2 w1]
                      from by simp [pre0, List.append_assoc], hm2_v]
                    rw [show (accG ++ m1.1) ++ m2.1 ++ [.mul m1.2 w1] =
                      pre0 ++ tail3.take 1 from by simp [pre0, tail3, List.append_assoc], hw2_v]
                  have hblk2 : (PlusMulWire.gate (b2 + 2) : PlusMulWire S N).formalPoly
                      (formalPolyPlusMulGates (accG ++ tailG) []) =
                      LaurentPoly.contract ((PlusMulGate.add l r).formalPoly polys) := by
                    have hd := formalPolyPlusMulGates_block_getD pre0 tail3 [] 2 (by simp [tail3])
                    rw [hlen_b2] at hd
                    let pre2 := pre0 ++ tail3.take 2
                    have hlen_pre2 : pre2.length = b2 + 2 := by simp [pre2, hlen_b2, tail3]
                    have hfull : pre2 ++ tail3.drop 2 = accG ++ tailG := by
                      simp [pre2, pre0, tailG, List.append_assoc, List.take_append_drop]
                    have h0v : (PlusMulWire.gate b2 : PlusMulWire S N).valid pre2.length = true :=
                      by simp [PlusMulWire.valid, hlen_pre2]
                    have h1v : (PlusMulWire.gate (b2 + 1) : PlusMulWire S N).valid pre2.length =
                        true := by simp [PlusMulWire.valid, hlen_pre2]
                    have h0_eq : (PlusMulWire.gate b2 : PlusMulWire S N).formalPoly
                        (formalPolyPlusMulGates pre2 []) =
                        (LaurentPoly.monom S d1).mul (LaurentPoly.contract r1.2) := by
                      have ha := PlusMulWire.formalPoly_append pre2 (tail3.drop 2) h0v
                      rw [hfull] at ha; rw [← ha, hblk0]
                    have h1_eq : (PlusMulWire.gate (b2 + 1) : PlusMulWire S N).formalPoly
                        (formalPolyPlusMulGates pre2 []) =
                        (LaurentPoly.monom S d2).mul (LaurentPoly.contract r2.2) := by
                      have ha := PlusMulWire.formalPoly_append pre2 (tail3.drop 2) h1v
                      rw [hfull] at ha; rw [← ha, hblk1]
                    rw [hsplit0]
                    change (formalPolyPlusMulGates (pre0 ++ tail3 ++ []) []).getD (b2 + 2)
                      (LaurentPoly.zero S N) = _
                    rw [hd]; simp only [tail3, List.getElem_cons_succ, List.getElem_cons_zero,
                      PlusMulGate.formalPoly]
                    change ((PlusMulWire.gate b2 : PlusMulWire S N).formalPoly
                      (formalPolyPlusMulGates pre2 [])).add
                      ((PlusMulWire.gate (b2 + 1) : PlusMulWire S N).formalPoly
                        (formalPolyPlusMulGates pre2 [])) = _
                    rw [h0_eq, h1_eq, ← LaurentPoly.contract_add_nonempty hne1 hne2]
                    congr 1; simp [PlusMulGate.formalPoly, hP1_eq', hP2_eq']
                  have hne_sum :
                      ((PlusMulGate.add l r).formalPoly polys).supp.Nonempty := by
                    obtain ⟨p, hp⟩ := hne1; exact ⟨p, Finset.mem_union_left _ (by rwa [← hP1_eq'])⟩
                  have hpow' : ∃ rest, accG ++ tailG = emitAllPow2 s 0 ++ rest := by
                    obtain ⟨rest, rfl⟩ := hpow; exact ⟨rest ++ tailG, by simp [List.append_assoc]⟩
                  have hrec := buildLemma2Loop_spec P hP1 s hs gs (proc ++ [.add l r])
                    (accG ++ tailG) (outMap ++ [some (.gate (b2 + 2))]) (by simp; omega)
                    hgs_v hgs_P hpow'
                    (gatesValidFrom_append hWF_G (by simpa only [Nat.zero_add] using htail_V))
                    htail_P (contractInv_snoc hinv (.add l r) (some (.gate (b2 + 2)))
                      ⟨hne_sum, by simp [PlusMulWire.valid, tailG, tail3, b1, b2]; omega, trivial,
                        hblk2⟩)
                  have htail_len : tailG.length ≤ 2 * N * s + 3 := by
                    have h1 : m1.1.length ≤ N * s := hm1_len
                    have h2 : m2.1.length ≤ N * s := hm2_len
                    have hl : tailG.length = m1.1.length + m2.1.length + 3 := by
                      simp [tailG, tail3, List.length_append, Nat.add_assoc]
                    have hr : N * s + N * s = 2 * N * s := by ring
                    omega
                  have hlen_le : (accG ++ tailG).length + gs.length * (2 * N * s + 3) ≤
                      accG.length + (PlusMulGate.add l r :: gs).length * (2 * N * s + 3) := by
                    calc (accG ++ tailG).length + gs.length * (2 * N * s + 3)
                        = accG.length + (tailG.length + gs.length * (2 * N * s + 3)) := by
                            rw [List.length_append, Nat.add_assoc]
                      _ ≤ accG.length + ((2 * N * s + 3) + gs.length * (2 * N * s + 3)) :=
                            Nat.add_le_add_left (Nat.add_le_add_right htail_len _) accG.length
                      _ = accG.length + (PlusMulGate.add l r :: gs).length * (2 * N * s + 3) := by
                            simp only [List.length_cons, Nat.succ_mul]; ring
                  dsimp only [tailG, tail3, b2, b1, m1, m2, d1, d2, M, r1, r2, polys]
                    at hrec hlen_le ⊢
                  refine ⟨le_trans hrec.1 hlen_le, hrec.2.1, hrec.2.2.1, ?_⟩
                  simpa [List.append_assoc] using hrec.2.2.2

/-- **TR20-178 Lemma 2 (`lemma2_contract_circuit`, `[TR20-E2]`):**
Every well-formed `(+, ·)` circuit `Φ` of size `s` admits a well-formed `(+, ·)` circuit `Ψ`
producing `[Φ.formalPoly]` of size `≤ 4 * N * s ^ 2 + 3 * s` (`0` when `s = 0`). -/
theorem lemma2_contract_circuit {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] [Nontrivial S] {N : Nat} (Φ : PlusMulCirc S N)
    (hWF : Φ.WellFormed) (P : S → Prop) (hP0 : P 0) (hP1 : P 1) (hPΦ : Φ.ConstsSatisfy P) :
    ∃ Ψ : PlusMulCirc S N,
      Ψ.WellFormed ∧ Ψ.size ≤ 4 * N * Φ.size ^ 2 + 3 * Φ.size ∧
      (Φ.size = 0 → Ψ.size = 0) ∧ Ψ.ConstsSatisfy P ∧
      Ψ.formalPoly = LaurentPoly.contract Φ.formalPoly := by
  by_cases hs0 : Φ.size = 0
  · have hnil : Φ.gates = [] := List.eq_nil_of_length_eq_zero hs0
    cases hout : Φ.output with
    | const c =>
        refine ⟨⟨[], .const c⟩, ⟨rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩,
          by simp [PlusMulCirc.size, hs0], fun _ => rfl,
          ⟨by simpa [hout] using hPΦ.1, fun _ h => by cases h⟩, ?_⟩
        simp [PlusMulCirc.formalPoly, hnil, hout, PlusMulWire.formalPoly, formalPolyPlusMulGates]
    | var i =>
        refine ⟨⟨[], .const 1⟩, ⟨rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩,
          by simp [PlusMulCirc.size, hs0], fun _ => rfl,
          ⟨hP1, fun _ h => by cases h⟩, ?_⟩
        simp [PlusMulCirc.formalPoly, hnil, hout, PlusMulWire.formalPoly, formalPolyPlusMulGates]
    | gate idx =>
        have hv := hWF.1; rw [hout, hnil] at hv; simp [PlusMulWire.valid] at hv
  · have hs : 1 ≤ Φ.size := Nat.pos_of_ne_zero hs0
    let s := Φ.size
    let initG : List (PlusMulGate S N) := emitAllPow2 s 0
    have hinit_len : initG.length = N * s := emitAllPow2_length s 0
    have hinit_spec := emitPow2Prefix_spec (S := S) (N := N) s 0 P N (le_refl N)
    have hspec := buildLemma2Loop_spec P hP1 s hs Φ.gates [] initG []
      (by simp [s, PlusMulCirc.size]) (fun i hi => by simpa using hWF.2 i hi) hPΦ.2
      ⟨[], by simp [initG]⟩ hinit_spec.2 hinit_spec.1
      ⟨rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
    dsimp only at hspec
    obtain ⟨hlen_G, hWF_G, hP_G, hinv⟩ := hspec
    rw [hinit_len] at hlen_G; rw [List.nil_append] at hinv
    let res := buildLemma2Loop s Φ.gates [] (formalPolyPlusMulGates [] []) initG []
    have hquad : N * s + s * (2 * N * s + 3) ≤ 4 * N * s ^ 2 + 3 * s := by
      have hns : N * s ≤ N * s ^ 2 := by
        rw [pow_two]; exact Nat.mul_le_mul_left N (Nat.le_mul_of_pos_right s hs)
      calc N * s + s * (2 * N * s + 3) = 2 * (N * s ^ 2) + N * s + 3 * s := by rw [pow_two]; ring
        _ ≤ 2 * (N * s ^ 2) + N * s ^ 2 + 3 * s := by omega
        _ ≤ 4 * (N * s ^ 2) + 3 * s := by omega
        _ = 4 * N * s ^ 2 + 3 * s := by ring
    obtain ⟨hres_eq, hres_spec⟩ := resolveContractWire_spec hP1 hinv hWF.1 hPΦ.1
    cases hok : (resolveContractWire res.2 (formalPolyPlusMulGates Φ.gates []) Φ.output).1 with
    | none =>
        rw [hok] at hres_spec
        refine ⟨⟨res.1, .const 0⟩,
          ⟨rfl, fun i hi => by simpa only [Nat.zero_add] using hWF_G i hi⟩,
          le_trans hlen_G hquad, fun h => absurd h hs0, ⟨hP0, hP_G⟩, ?_⟩
        have hfp : Φ.formalPoly = LaurentPoly.zero S N := by
          simpa [PlusMulCirc.formalPoly, ← hres_eq] using hres_spec
        rw [hfp]; simp [PlusMulCirc.formalPoly, PlusMulWire.formalPoly]
    | some w =>
        rw [hok] at hres_spec
        obtain ⟨_, hw_v, hw_P, hw_fp⟩ := hres_spec
        refine ⟨⟨res.1, w⟩,
          ⟨hw_v, fun i hi => by simpa only [Nat.zero_add] using hWF_G i hi⟩,
          le_trans hlen_G hquad, fun h => absurd h hs0, ⟨hw_P, hP_G⟩, ?_⟩
        simpa [PlusMulCirc.formalPoly, ← hres_eq] using hw_fp

/-- Inductive exponent upper bound `m.exp i ≤ 2 ^ k` for `RecipCirc` gates. -/
theorem formalPolyRecipGates_exp_bound {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] {N : Nat} :
    ∀ (gs : List (RecipGate S N)) (acc : List (LaurentPoly S N)),
      (∀ k, k < acc.length → PolyExpLe acc.length (acc.getD k (LaurentPoly.zero S N))) →
      ∀ k, k < (formalPolyRecipGates gs acc).length →
        PolyExpLe (acc.length + gs.length)
          ((formalPolyRecipGates gs acc).getD k (LaurentPoly.zero S N))
  | [], acc, hacc, k, hk => by simpa [formalPolyRecipGates] using hacc k hk
  | g :: gs, acc, hacc, k, hk => by
      have hwire : ∀ w : RecipWire S N, PolyExpLe acc.length (w.formalPoly acc) := by
        intro w m hm j; cases w with
        | const c =>
            rw [RecipWire.formalPoly, LaurentPoly.mem_supp_const] at hm
            rw [hm.2]; simp
        | var i =>
            dsimp [RecipWire.formalPoly, LaurentPoly.var, LaurentPoly.monom] at hm
            split_ifs at hm with h1
            · exact False.elim (Finset.notMem_empty _ hm)
            · rw [Finset.mem_singleton.mp hm]; dsimp [LaurentMonom.unitMonom]
              split_ifs
              · exact_mod_cast Nat.one_le_two_pow
              · exact_mod_cast Nat.zero_le (2 ^ acc.length)
        | recipVar i =>
            dsimp [RecipWire.formalPoly, LaurentPoly.recipVarPoly, LaurentPoly.monom] at hm
            split_ifs at hm with h1
            · exact False.elim (Finset.notMem_empty _ hm)
            · rw [Finset.mem_singleton.mp hm]; dsimp [LaurentMonom.negUnitMonom]
              split_ifs <;> exact_mod_cast (by have := @Nat.one_le_two_pow acc.length; omega)
        | gate idx =>
            by_cases hidx : idx < acc.length
            · exact hacc idx hidx m hm j
            · have hnone : acc.getD idx (LaurentPoly.zero S N) = LaurentPoly.zero S N := by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx)]
              rw [RecipWire.formalPoly, hnone] at hm; exact False.elim (Finset.notMem_empty _ hm)
      have hg_le : PolyExpLe (acc.length + 1) (g.formalPoly acc) := by
        cases g with
        | add l r =>
            intro m hm j; rcases Finset.mem_union.mp hm with h1 | h2
            · exact polyExpLe_mono (Nat.le_succ _) (hwire l) m h1 j
            · exact polyExpLe_mono (Nat.le_succ _) (hwire r) m h2 j
        | mul l r =>
            intro m hm j; dsimp [RecipGate.formalPoly, LaurentPoly.mul] at hm
            obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hm
            rw [Finset.mem_product] at hpq
            have hp := hwire l p hpq.1 j; have hq := hwire r q hpq.2 j
            simp only [LaurentMonom.add_exp, pow_succ]; omega
      have hacc' : ∀ idx, idx < (acc ++ [g.formalPoly acc]).length →
          PolyExpLe (acc ++ [g.formalPoly acc]).length
            ((acc ++ [g.formalPoly acc]).getD idx (LaurentPoly.zero S N)) := by
        intro idx hidx
        rw [List.length_append, List.length_singleton] at hidx ⊢
        by_cases hlt : idx < acc.length
        · have hget : (acc ++ [g.formalPoly acc]).getD idx (LaurentPoly.zero S N) =
              acc.getD idx (LaurentPoly.zero S N) := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          rw [hget]; exact polyExpLe_mono (Nat.le_succ _) (hacc idx hlt)
        · have heq : idx = acc.length := by omega
          subst heq
          have hget : (acc ++ [g.formalPoly acc]).getD acc.length (LaurentPoly.zero S N) =
              g.formalPoly acc := by simp [List.getD_eq_getElem?_getD]
          rw [hget]; exact hg_le
      have hrec := formalPolyRecipGates_exp_bound gs (acc ++ [g.formalPoly acc]) hacc' k (by
        simpa [formalPolyRecipGates] using hk)
      simpa [formalPolyRecipGates, List.length_append, Nat.add_assoc, Nat.add_comm 1 gs.length] using hrec

/-- **TR20-178 Lemma 3 (`lemma3_nonLaurent_elim`):**
Every well-formed `(+, ·, x_i⁻¹)` circuit `Φ` of size `s` computing a non-Laurent formal
polynomial admits a well-formed `(+, ·)` circuit `Ψ` with `Ψ.formalPoly = Φ.formalPoly`,
`Ψ.size ≤ 85 * N * s ^ 2 + 12 * s` (`1 ≤ N → Ψ.size ≤ 85 * N * s ^ 2`, `s = 0 → Ψ.size = 0`),
preserving constants (`P 0`, `P 1`, `Φ.ConstsSatisfy P`). -/
theorem lemma3_nonLaurent_elim {S : Type*} [CommSemiring S] [DecidableEq S]
    [IsPosZeroSemiring S] [Nontrivial S] {N : Nat} (Φ : RecipCirc S N)
    (hWF : Φ.WellFormed) (hNL : Φ.formalPoly.IsNonLaurent)
    (P : S → Prop) (hP0 : P 0) (hP1 : P 1) (hPΦ : Φ.ConstsSatisfy P) :
    ∃ Ψ : PlusMulCirc S N,
      Ψ.WellFormed ∧ Ψ.size ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size ∧
      (1 ≤ N → Ψ.size ≤ 85 * N * Φ.size ^ 2) ∧
      (Φ.size = 0 → Ψ.size = 0) ∧
      Ψ.ConstsSatisfy P ∧ Ψ.formalPoly = Φ.formalPoly := by
  by_cases hs0 : Φ.size = 0
  · have hnil : Φ.gates = [] := List.eq_nil_of_length_eq_zero hs0
    cases hout : Φ.output with
    | const c =>
        have hpc : P c := by have := hPΦ.1; rw [hout] at this; exact this
        refine ⟨⟨[], .const c⟩, ⟨rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩,
          by simp [PlusMulCirc.size, hs0], fun _ => by simp [PlusMulCirc.size, hs0],
          fun _ => rfl, ⟨hpc, fun _ h => by cases h⟩, ?_⟩
        simp [PlusMulCirc.formalPoly, RecipCirc.formalPoly, hnil, hout, PlusMulWire.formalPoly,
          RecipWire.formalPoly, formalPolyPlusMulGates, formalPolyRecipGates]
    | var i =>
        refine ⟨⟨[], .var i⟩, ⟨rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩,
          by simp [PlusMulCirc.size, hs0], fun _ => by simp [PlusMulCirc.size, hs0],
          fun _ => rfl, ⟨trivial, fun _ h => by cases h⟩, ?_⟩
        simp [PlusMulCirc.formalPoly, RecipCirc.formalPoly, hnil, hout,
          PlusMulWire.formalPoly, RecipWire.formalPoly, formalPolyPlusMulGates, formalPolyRecipGates]
    | recipVar i =>
        exfalso
        have h1 : (1 : S) ≠ 0 := one_ne_zero
        have hmem : LaurentMonom.negUnitMonom i ∈ Φ.formalPoly.supp := by
          simp [RecipCirc.formalPoly, hnil, hout, RecipWire.formalPoly, LaurentPoly.recipVarPoly,
            LaurentPoly.monom, h1]
        have hnn := hNL _ hmem i
        simp [LaurentMonom.negUnitMonom] at hnn
    | gate idx =>
        have hv := hWF.1; rw [hout, hnil] at hv; simp [RecipWire.valid] at hv
  · have hs : 1 ≤ Φ.size := Nat.pos_of_ne_zero hs0
    obtain ⟨Ψpair, m₀, hpair_WF, hpair_len, hpair_P, _, _, hP_eq⟩ :=
      lemma1_recip_to_pair Φ hWF P hP1 hPΦ
    let C_P : PlusMulCirc S N := ⟨Ψpair.gates, Ψpair.outP⟩
    have hCP_WF : C_P.WellFormed := ⟨hpair_WF.1, hpair_WF.2.2⟩
    have hCP_P : C_P.ConstsSatisfy P := ⟨hpair_P.1, hpair_P.2.2⟩
    obtain ⟨C_contr, hc_WF, hc_size, _, hc_P, hc_fp⟩ :=
      lemma2_contract_circuit C_P hCP_WF P hP0 hP1 hCP_P
    have hc_eq_contrQ : C_contr.formalPoly = LaurentPoly.contract Φ.formalPoly := by
      rw [hc_fp]; change LaurentPoly.contract (Ψpair.outP.formalPoly _) = _
      rw [hP_eq, LaurentPoly.contract_mul_monom]
    have hsz64 : C_contr.size ≤ 64 * N * Φ.size ^ 2 + 12 * Φ.size := by
      have h1 : C_P.size ≤ 4 * Φ.size := hpair_len
      have hpow : C_P.size ^ 2 ≤ 16 * Φ.size ^ 2 := by
        rw [pow_two, pow_two]; have := Nat.mul_le_mul h1 h1; linarith
      calc C_contr.size ≤ 4 * N * C_P.size ^ 2 + 3 * C_P.size := hc_size
        _ ≤ 4 * N * (16 * Φ.size ^ 2) + 3 * (4 * Φ.size) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hpow) (Nat.mul_le_mul_left _ h1)
        _ = 64 * N * Φ.size ^ 2 + 12 * Φ.size := by ring
    let a := LaurentPoly.greatestFactor Φ.formalPoly
    have ha_nn : LaurentMonom.IsNonNegMonom a := LaurentPoly.isNonNegMonom_greatestFactor hNL
    by_cases ha0 : a = 0
    · have hQ_eq : Φ.formalPoly = C_contr.formalPoly := by
        rw [hc_eq_contrQ]
        conv_lhs => rw [LaurentPoly.eq_contract_mul_greatestFactor Φ.formalPoly]
        change (LaurentPoly.contract Φ.formalPoly).mul (LaurentPoly.monom S a) = _
        rw [ha0]
        have h1m : LaurentPoly.monom S (0 : LaurentMonom N) = LaurentPoly.const N (1 : S) := by
          ext k; simp [LaurentPoly.monom, LaurentPoly.const]
        rw [h1m, LaurentPoly.mul_const_one]
      have hsz_N : 1 ≤ N → C_contr.size ≤ 85 * N * Φ.size ^ 2 := fun hN => by
        have hns : 12 * Φ.size ≤ 12 * (N * Φ.size ^ 2) := Nat.mul_le_mul_left 12
          (le_trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hs) (Nat.le_mul_of_pos_left _ hN))
        have h76 : 64 * (N * Φ.size ^ 2) + 12 * (N * Φ.size ^ 2) ≤ 85 * N * Φ.size ^ 2 := by
          have : 64 * (N * Φ.size ^ 2) + 12 * (N * Φ.size ^ 2) = 76 * (N * Φ.size ^ 2) := by ring
          have hle := Nat.mul_le_mul_right (N * Φ.size ^ 2) (by decide : 76 ≤ 85)
          have hr : 85 * (N * Φ.size ^ 2) = 85 * N * Φ.size ^ 2 := by ring
          omega
        have h64 : C_contr.size ≤ 64 * (N * Φ.size ^ 2) + 12 * Φ.size := by
          have hr : 64 * N * Φ.size ^ 2 = 64 * (N * Φ.size ^ 2) := by ring
          omega
        omega
      refine ⟨C_contr, hc_WF, ?_, hsz_N, fun h => absurd h hs0, hc_P, hQ_eq.symm⟩
      calc C_contr.size ≤ 64 * N * Φ.size ^ 2 + 12 * Φ.size := hsz64
        _ ≤ 85 * N * Φ.size ^ 2 + 12 * Φ.size := by
            have := Nat.mul_le_mul_right (N * Φ.size ^ 2) (by decide : 64 ≤ 85)
            have h1 : 64 * (N * Φ.size ^ 2) = 64 * N * Φ.size ^ 2 := by ring
            have h2 : 85 * (N * Φ.size ^ 2) = 85 * N * Φ.size ^ 2 := by ring
            omega
    · have hsupp_ne : Φ.formalPoly.supp.Nonempty := by
        by_contra hne; apply ha0; simp [a, LaurentPoly.greatestFactor, hne]
      have hN1 : 1 ≤ N := by
        by_contra hN0; have h0 : N = 0 := by omega
        subst h0; apply ha0; ext i; exact Fin.elim0 i
      have ha_le : ∀ i : Fin N, a.exp i ≤ (2 ^ Φ.size : Int) := by
        intro i; obtain ⟨m₀', hm₀'⟩ := hsupp_ne
        have h1 := LaurentPoly.greatestFactor_le_of_mem hm₀' i
        have h2 : PolyExpLe Φ.size Φ.formalPoly := by
          have hb := formalPolyRecipGates_exp_bound Φ.gates []
            (fun _ h => False.elim (Nat.not_lt_zero _ h))
          rw [List.length_nil, Nat.zero_add, formalPolyRecipGates_length, List.length_nil,
            Nat.zero_add] at hb
          have h1le : (1 : Int) ≤ 2 ^ Φ.size := by exact_mod_cast @Nat.one_le_two_pow Φ.size
          have h0le : (0 : Int) ≤ 2 ^ Φ.size := by exact_mod_cast Nat.zero_le (2 ^ Φ.size)
          cases hout : Φ.output with
          | const c =>
              intro m hm j; simp [RecipCirc.formalPoly, hout, RecipWire.formalPoly,
                LaurentPoly.mem_supp_const] at hm; rw [hm.2]; simp
          | var k =>
              intro m hm j; simp only [RecipCirc.formalPoly, hout, RecipWire.formalPoly,
                LaurentPoly.var, LaurentPoly.monom] at hm
              split_ifs at hm with h1'; · exact False.elim (Finset.notMem_empty _ hm)
              · rw [Finset.mem_singleton.mp hm]; dsimp [LaurentMonom.unitMonom]
                split_ifs <;> assumption
          | recipVar k =>
              intro m hm j; simp only [RecipCirc.formalPoly, hout, RecipWire.formalPoly,
                LaurentPoly.recipVarPoly, LaurentPoly.monom] at hm
              split_ifs at hm with h1'; · exact False.elim (Finset.notMem_empty _ hm)
              · rw [Finset.mem_singleton.mp hm]; dsimp [LaurentMonom.negUnitMonom]
                split_ifs <;> omega
          | gate idx =>
              have hidx : idx < Φ.gates.length := by
                have hv := hWF.1; rw [hout] at hv; exact of_decide_eq_true hv
              simpa [RecipCirc.formalPoly, hout, RecipWire.formalPoly, RecipCirc.size]
                using hb idx hidx
        exact le_trans h1 (h2 m₀' hm₀' i)
      let s := Φ.size; let base := C_contr.gates.length
      let powG := emitAllPow2 (S := S) (N := N) s base
      let mA := emitSmallMonom (S := S) s base (base + powG.length) a
      let bA := base + powG.length + mA.1.length
      let tailG : List (PlusMulGate S N) := powG ++ mA.1 ++ [.mul C_contr.output mA.2]
      have hpow_spec := emitPow2Prefix_spec (S := S) (N := N) s base P N (le_refl N)
      obtain ⟨hmA_len, hmA_V, hmA_P, hmA_ov, hmA_oP, hmA_fp⟩ := emitSmallMonom_spec P hP1 hs base
        (base + powG.length) (by rw [emitAllPow2_length]) a ha_nn ha_le
      have hmul_V : GatesValidFrom bA [.mul C_contr.output mA.2] := fun j hj => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0; simp only [List.getElem_cons_zero, PlusMulGate.valid, Bool.and_eq_true]
        exact ⟨PlusMulWire.valid_mono (by dsimp [bA, base]; omega) hc_WF.1,
          PlusMulWire.valid_mono (by dsimp [bA, base]; exact le_refl _) hmA_ov⟩
      have htail_V : GatesValidFrom base tailG := by
        have h1 : GatesValidFrom base (powG ++ mA.1) := gatesValidFrom_append hpow_spec.2 hmA_V
        have hmul' : GatesValidFrom (base + (powG ++ mA.1).length)
            [.mul C_contr.output mA.2] := by
          simpa [List.length_append, Nat.add_assoc, bA] using hmul_V
        simpa [tailG] using gatesValidFrom_append h1 hmul'
      have hC_WF_from : GatesValidFrom 0 C_contr.gates := fun i hi => by simpa using hc_WF.2 i hi
      let Ψ : PlusMulCirc S N := ⟨C_contr.gates ++ tailG, .gate bA⟩
      have hΨ_WF : Ψ.WellFormed :=
        ⟨by simp [Ψ, PlusMulWire.valid, tailG, bA, base, Nat.add_assoc],
          fun i hi => by
            simpa only [Nat.zero_add] using
              gatesValidFrom_append hC_WF_from (by simpa [base] using htail_V) i hi⟩
      have hΨ_P : Ψ.ConstsSatisfy P := by
        refine ⟨trivial, fun g hg => ?_⟩
        rcases List.mem_append.mp hg with h0 | h1
        · exact hc_P.2 g h0
        · rcases List.mem_append.mp h1 with h12 | h3
          · rcases List.mem_append.mp h12 with hp | hm
            · exact hpow_spec.1 g hp
            · exact hmA_P g hm
          · rw [List.mem_singleton.mp h3]; exact ⟨hc_P.1, hmA_oP⟩
      have hΨ_fp : Ψ.formalPoly = Φ.formalPoly := by
        have htake_pre : (C_contr.gates ++ powG) = (C_contr.gates ++ powG).take base ++
            emitAllPow2 s base ++ (C_contr.gates ++ powG).drop (base + N * s) := by
          have hd : (C_contr.gates ++ powG).drop (base + N * s) = [] :=
            List.drop_of_length_le (by simp [base, powG, emitAllPow2_length])
          simp [base, powG, hd]
        have hsplit : C_contr.gates ++ tailG =
            (C_contr.gates ++ powG ++ mA.1) ++ [.mul C_contr.output mA.2] := by
          simp [tailG, List.append_assoc]
        have hlen_bA : (C_contr.gates ++ powG ++ mA.1).length = bA := by
          simp [bA, base, List.length_append, Nat.add_assoc]
        have hsn := formalPolyPlusMulGates_snoc_getD
          (C_contr.gates ++ powG ++ mA.1) (.mul C_contr.output mA.2)
        have hc_pre : C_contr.output.formalPoly
            (formalPolyPlusMulGates (C_contr.gates ++ powG ++ mA.1) []) = C_contr.formalPoly := by
          rw [List.append_assoc]
          exact PlusMulWire.formalPoly_append C_contr.gates (powG ++ mA.1) hc_WF.1
        have hmA_pre : mA.2.formalPoly
            (formalPolyPlusMulGates (C_contr.gates ++ powG ++ mA.1) []) =
            LaurentPoly.monom S a := by
          simpa [List.append_assoc] using hmA_fp (C_contr.gates ++ powG) [] (by simp [base])
            htake_pre
        have hout_eq : Ψ.formalPoly = C_contr.formalPoly.mul (LaurentPoly.monom S a) := by
          change (PlusMulWire.gate bA : PlusMulWire S N).formalPoly
            (formalPolyPlusMulGates (C_contr.gates ++ tailG) []) = _
          rw [hsplit, PlusMulWire.formalPoly, ← hlen_bA, hsn, PlusMulGate.formalPoly, hc_pre,
            hmA_pre]
        rw [hout_eq, hc_eq_contrQ]
        exact (LaurentPoly.eq_contract_mul_greatestFactor Φ.formalPoly).symm
      have hp_len : powG.length = N * s := emitAllPow2_length s base
      have htail_len : tailG.length ≤ 2 * N * s + 1 := by
        simp only [tailG, List.length_append, List.length_singleton, hp_len]
        have h1 : N * s + mA.1.length ≤ N * s + N * s := Nat.add_le_add_left hmA_len (N * s)
        have h2 : N * s + N * s = 2 * N * s := by ring
        omega
      have hextra : 2 * N * s + 1 ≤ 3 * (N * s ^ 2) := by
        have hns : N * s ≤ N * s ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_left N (Nat.le_mul_of_pos_right s hs)
        have h1le : 1 ≤ N * s ^ 2 := Nat.mul_pos hN1 (by rw [pow_two]; exact Nat.mul_pos hs hs)
        have h2 : 2 * (N * s) = 2 * N * s := by ring
        omega
      have hsz_85 : Ψ.size ≤ 85 * N * Φ.size ^ 2 := by
        have hns : 12 * s ≤ 12 * (N * s ^ 2) := Nat.mul_le_mul_left 12
          (le_trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hs) (Nat.le_mul_of_pos_left _ hN1))
        have hc64 : C_contr.size ≤ 64 * (N * s ^ 2) + 12 * s := by
          have hr : 64 * N * Φ.size ^ 2 = 64 * (N * s ^ 2) := by dsimp [s]; ring
          linarith [hsz64]
        calc Ψ.size = C_contr.size + tailG.length := by simp [Ψ, PlusMulCirc.size]
          _ ≤ 64 * (N * s ^ 2) + 12 * s + (2 * N * s + 1) := by omega
          _ ≤ 64 * (N * s ^ 2) + 12 * (N * s ^ 2) + 3 * (N * s ^ 2) := by omega
          _ = 79 * (N * s ^ 2) := by ring
          _ ≤ 85 * (N * s ^ 2) := Nat.mul_le_mul_right _ (by decide)
          _ = 85 * N * Φ.size ^ 2 := by dsimp [s]; ring
      refine ⟨Ψ, hΨ_WF, le_trans hsz_85 (Nat.le_add_right _ _), fun _ => hsz_85,
        fun h => absurd h hs0, hΨ_P, hΨ_fp⟩

end PNP.ReciprocalLaurentElimCore

