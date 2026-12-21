/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.SaitoHirokawa24TermsAndSemLabCore
import PNP.Zantema12DistinctDiamondCore
import PNP.Zantema12OrthogonalTRSCore

/-!
# Zantema (2012) Module 3: Binary Arithmetic TRSs, Complexity, and Separations

This module formalizes Section 3 of Hans Zantema, *"Strategy Independent Reduction Lengths
in Rewriting and Binary Arithmetic"* (*WRS 2011 / EPTCS* Vol. 82, pp. 69-76, 2012,
`doi:10.4204/EPTCS.82.5`, `arXiv:1204.5545`), built strictly over
`PNP.Huet80AbstractRewritingCore`, `PNP.SaitoHirokawa24TermsAndSemLabCore`,
`PNP.Zantema12DistinctDiamondCore`, and `PNP.Zantema12OrthogonalTRSCore` with zero external
library imports.

## Contents

1. **Positive Binary Integers (`PosBin`) and Bijection:**
   - Binary arithmetic signature `BinSym` (`one, d0, d1, succ, plus, mult`) and inductive
     constructor representation `PosBin` (`1`, `.0 x`, `.1 x`) in bijection with positive
     natural numbers `n >= 1`, verified on Zantema's example `29 = .1(.0(.1(.1(1))))`.
   - Bit-length `PosBin.bitLen`, trailing-ones potential `PosBin.tz1`, value bounds
     `2^(|a|-1) <= val(a) < 2^|a|`, and canonical operations `PosBin.{succ,add,mul,pow2}`.
2. **Binary Systems 1 (13 Rules) and 2 (19 Rules):**
   - Exact rewrite rule sets from Zantema (2012) Section 3: `binSuccRules` (3 rules),
     `binPlusRules` (7 rules), `binMult1Rules` (3 rules, System 1 total 13), and
     `binMult2Rules` (9 symmetric rules, System 2 total 19).
   - Value preservation under `evalBinVal`, exact ground normal-form characterization
     (ground normal forms are precisely `PosBin.toTerm`), certified orthogonality and
     Theorem 3 separation with `S' = {mult}`, and a unified pure-`Nat` exponential
     termination algebra (`binArithAlgebra`) proving `Noetherian` on all open and ground
     terms for both systems.
3. **Self-Contained Linear Addition and Quadratic Multiplication Bounds:**
   - Exact successor length `succStepLen a = a.tz1 + 1 <= a.bitLen`.
   - Exact carry-potential invariant `plusStepLen a b + (a.add b).tz1 <= a.bitLen + b.bitLen`,
     yielding linear addition `plusStepLen a b <= a.bitLen + b.bitLen` (tight at `1 + 1`).
   - Exact multiplication lengths `mult1StepLen` and `mult2StepLen`, both satisfying the
     quadratic bound `<= |a| * (|a| + 2 * |b| + 1)` across every reduction strategy by
     Theorem 3.
4. **Powers-of-Two Asymmetry vs. Symmetry and Binary Non-Basic Separations:**
   - System 1 computes `2^n * m` in exact `n + 1` steps independent of `m`, whereas
     `31 * 2^10` takes `49` steps.
   - System 2 computes both `2^n * m` and `m * 2^n` in at most `n + 1` steps independent
     of `m` (`min n k + 1` for `m = 2^k`, exact `n + 1` when `m` is not a power of 2, and
     `11` steps for `31 * 2^10`).
   - Non-basic separation witnesses: `mult(3, plus(1, 1))` has lengths `6` and `8` in
     System 1 yet remains uniform of length `4` in System 2, while
     `mult(3, .1(plus(1, 1)))` has lengths `7` and `9` in System 2.
-/

set_option autoImplicit false

namespace PNP.Zantema12BinaryArithmeticTheorem

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.Zantema12DistinctDiamondCore
open PNP.Zantema12OrthogonalTRSCore

/-! ## Section 1: Positive Binary Integer Representation and Arithmetic -/

/-- Function signature for Zantema's binary positive-integer arithmetic TRSs. -/
inductive BinSym : Type where
  -- Constant `1` representing positive integer `1`.
  | one : BinSym
  -- Unary constructor `.0` mapping `x` to `2 * x`.
  | d0 : BinSym
  -- Unary constructor `.1` mapping `x` to `2 * x + 1`.
  | d1 : BinSym
  -- Unary defined symbol `succ` mapping `x` to `x + 1`.
  | succ : BinSym
  -- Binary defined symbol `plus` mapping `(x, y)` to `x + y`.
  | plus : BinSym
  -- Binary defined symbol `mult` mapping `(x, y)` to `x * y`.
  | mult : BinSym
  deriving DecidableEq

/-- Standard arity function for `BinSym`. -/
def binArity : BinSym -> Nat
  | .one => 0
  | .d0 => 1
  | .d1 => 1
  | .succ => 1
  | .plus => 2
  | .mult => 2

/-- Inductive representation of positive binary integers over `{1, .0, .1}`. -/
inductive PosBin : Type where
  -- Base digit `1`.
  | one : PosBin
  -- Append binary digit `0` (value `2 * x`).
  | d0 : PosBin -> PosBin
  -- Append binary digit `1` (value `2 * x + 1`).
  | d1 : PosBin -> PosBin
  deriving DecidableEq

/-- Embed a `PosBin` value as a ground constructor term over `BinSym`. -/
def PosBin.toTerm : PosBin -> Term BinSym Nat
  | .one => .app .one []
  | .d0 x => .app .d0 [x.toTerm]
  | .d1 x => .app .d1 [x.toTerm]

/-- Numeric value of a `PosBin` representation. -/
def PosBin.val : PosBin -> Nat
  | .one => 1
  | .d0 x => 2 * x.val
  | .d1 x => 2 * x.val + 1

/-- Every `PosBin` represents a positive integer (`>= 1`). -/
theorem PosBin.val_pos (b : PosBin) : 1 <= b.val := by
  induction b with
  | one => exact Nat.le_refl 1
  | d0 x ih => simp only [PosBin.val]; omega
  | d1 x ih => simp only [PosBin.val]; omega

/-- Canonical encoder from positive natural numbers (`n >= 1`) to `PosBin`. -/
def PosBin.ofNatPos (n : Nat) : PosBin :=
  if h : n <= 1 then
    .one
  else
    have _ : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
    if n % 2 = 0 then .d0 (PosBin.ofNatPos (n / 2)) else .d1 (PosBin.ofNatPos (n / 2))
termination_by n

/-- Right inverse: `PosBin.val (PosBin.ofNatPos n) = n` for every positive `n >= 1`. -/
theorem PosBin.val_ofNatPos : forall n, 1 <= n -> (PosBin.ofNatPos n).val = n := by
  intro n
  have hstrong : forall m, forall k, k <= m -> 1 <= k -> (PosBin.ofNatPos k).val = k := by
    intro m
    induction m with
    | zero => intro k hk h1; omega
    | succ m ih =>
      intro k hk h1
      unfold PosBin.ofNatPos
      by_cases hle : k <= 1
      . simp only [hle, dite_true, PosBin.val]; omega
      . simp only [hle, dite_false]
        have hhalf_le : k / 2 <= m := by omega
        have hhalf_pos : 1 <= k / 2 := by omega
        have hrec := ih (k / 2) hhalf_le hhalf_pos
        by_cases heven : k % 2 = 0
        . simp only [heven, ite_true, PosBin.val, hrec]; omega
        . simp only [heven, ite_false, PosBin.val, hrec]; omega
  exact fun h1 => hstrong n n (Nat.le_refl n) h1

/-- Left inverse: `PosBin.ofNatPos b.val = b` for every `PosBin`. -/
theorem PosBin.ofNatPos_val (b : PosBin) : PosBin.ofNatPos b.val = b := by
  induction b with
  | one => unfold PosBin.ofNatPos; simp [PosBin.val]
  | d0 x ih =>
    have hx := x.val_pos
    unfold PosBin.ofNatPos
    have hgt : Not (2 * x.val <= 1) := by omega
    have hmod : (2 * x.val) % 2 = 0 := by omega
    have hdiv : (2 * x.val) / 2 = x.val := by omega
    simp only [PosBin.val, hgt, dite_false, hmod, ite_true, hdiv, ih]
  | d1 x ih =>
    have hx := x.val_pos
    unfold PosBin.ofNatPos
    have hgt : Not (2 * x.val + 1 <= 1) := by omega
    have hmod : Not ((2 * x.val + 1) % 2 = 0) := by omega
    have hdiv : (2 * x.val + 1) / 2 = x.val := by omega
    simp only [PosBin.val, hgt, dite_false, hmod, ite_false, hdiv, ih]

/-- Injectivity of `PosBin.val`: positive binary representations are unique. -/
theorem PosBin.val_injective {a b : PosBin} (h : a.val = b.val) : a = b := by
  rw [<- PosBin.ofNatPos_val a, <- PosBin.ofNatPos_val b, h]

/-- Injectivity of `PosBin.toTerm`. -/
theorem PosBin.toTerm_injective {a b : PosBin} (h : a.toTerm = b.toTerm) : a = b := by
  induction a generalizing b with
  | one =>
    cases b with
    | one => rfl
    | d0 _ => simp [PosBin.toTerm] at h
    | d1 _ => simp [PosBin.toTerm] at h
  | d0 x ih =>
    cases b with
    | one => simp [PosBin.toTerm] at h
    | d0 y =>
      simp only [PosBin.toTerm, Term.app.injEq, List.cons.injEq, and_true, true_and] at h
      rw [ih h]
    | d1 _ => simp [PosBin.toTerm] at h
  | d1 x ih =>
    cases b with
    | one => simp [PosBin.toTerm] at h
    | d0 _ => simp [PosBin.toTerm] at h
    | d1 y =>
      simp only [PosBin.toTerm, Term.app.injEq, List.cons.injEq, and_true, true_and] at h
      rw [ih h]

/-- Every `PosBin.toTerm` is ground. -/
theorem PosBin.toTerm_ground (b : PosBin) : b.toTerm.Ground := by
  induction b with
  | one => simp [PosBin.toTerm, Term.Ground]
  | d0 x ih => simp [PosBin.toTerm, Term.Ground] at ih |-; exact ih
  | d1 x ih => simp [PosBin.toTerm, Term.Ground] at ih |-; exact ih

/-- Every `PosBin.toTerm` is well-arity under `binArity`. -/
theorem PosBin.toTerm_wellArity (b : PosBin) : b.toTerm.WellArity binArity := by
  induction b with
  | one => exact Term.WellArity.app rfl (fun _ h => by cases h)
  | d0 x ih =>
    refine Term.WellArity.app rfl (fun u hu => ?_)
    simp only [List.mem_singleton] at hu; rw [hu]; exact ih
  | d1 x ih =>
    refine Term.WellArity.app rfl (fun u hu => ?_)
    simp only [List.mem_singleton] at hu; rw [hu]; exact ih

/-- Zantema (2012) Section 3 example (p. 73): `29 = .1(.0(.1(.1(1))))`. -/
theorem zantema12_example_29 :
    (PosBin.d1 (.d0 (.d1 (.d1 .one)))).val = 29 /\
      PosBin.ofNatPos 29 = PosBin.d1 (.d0 (.d1 (.d1 .one))) := by
  refine And.intro rfl ?_
  have h := PosBin.ofNatPos_val (PosBin.d1 (.d0 (.d1 (.d1 .one))))
  exact h

/-- Canonical successor on `PosBin`. -/
def PosBin.succ : PosBin -> PosBin
  | .one => .d0 .one
  | .d0 x => .d1 x
  | .d1 x => .d0 x.succ

/-- Value correctness of `PosBin.succ`. -/
theorem PosBin.val_succ (a : PosBin) : a.succ.val = a.val + 1 := by
  induction a with
  | one => rfl
  | d0 x _ => simp only [PosBin.succ, PosBin.val]
  | d1 x ih => simp only [PosBin.succ, PosBin.val, ih]; omega

/-- Canonical addition on `PosBin`. -/
def PosBin.add : PosBin -> PosBin -> PosBin
  | .one, y => y.succ
  | .d0 x, .one => .d1 x
  | .d1 x, .one => .d0 x.succ
  | .d0 x, .d0 y => .d0 (x.add y)
  | .d0 x, .d1 y => .d1 (x.add y)
  | .d1 x, .d0 y => .d1 (x.add y)
  | .d1 x, .d1 y => .d0 (x.add y).succ

/-- Value correctness of `PosBin.add`. -/
theorem PosBin.val_add (a b : PosBin) : (a.add b).val = a.val + b.val := by
  induction a generalizing b with
  | one =>
    simp only [PosBin.add, PosBin.val, PosBin.val_succ]; omega
  | d0 x ih =>
    cases b with
    | one => simp only [PosBin.add, PosBin.val]
    | d0 y => simp only [PosBin.add, PosBin.val, ih y]; omega
    | d1 y => simp only [PosBin.add, PosBin.val, ih y]; omega
  | d1 x ih =>
    cases b with
    | one => simp only [PosBin.add, PosBin.val, PosBin.val_succ]; omega
    | d0 y => simp only [PosBin.add, PosBin.val, ih y]; omega
    | d1 y => simp only [PosBin.add, PosBin.val, PosBin.val_succ, ih y]; omega

/-- Canonical multiplication on `PosBin`. -/
def PosBin.mul : PosBin -> PosBin -> PosBin
  | .one, y => y
  | .d0 x, y => .d0 (x.mul y)
  | .d1 x, y => (PosBin.d0 (x.mul y)).add y

/-- Value correctness of `PosBin.mul`. -/
theorem PosBin.val_mul (a b : PosBin) : (a.mul b).val = a.val * b.val := by
  induction a with
  | one => simp only [PosBin.mul, PosBin.val, Nat.one_mul]
  | d0 x ih =>
    simp only [PosBin.mul, PosBin.val, ih]
    rw [Nat.mul_assoc]
  | d1 x ih =>
    simp only [PosBin.mul, PosBin.val_add, PosBin.val, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

/-- Right-unit identity for `PosBin.mul`. -/
theorem PosBin.mul_one_right (a : PosBin) : a.mul .one = a :=
  PosBin.val_injective (by simp only [PosBin.val_mul, PosBin.val, Nat.mul_one])

/-- Right-doubling identity for `PosBin.mul`. -/
theorem PosBin.mul_d0_right (a b : PosBin) : a.mul (.d0 b) = .d0 (a.mul b) := by
  refine PosBin.val_injective ?_
  simp only [PosBin.val_mul, PosBin.val]
  rw [Nat.mul_left_comm]

/-- Double-even identity for `PosBin.mul`. -/
theorem PosBin.mul_d0_d0 (a b : PosBin) : (PosBin.d0 a).mul (.d0 b) = .d0 (.d0 (a.mul b)) := by
  refine PosBin.val_injective ?_
  simp only [PosBin.val_mul, PosBin.val]
  have h1 : 2 * a.val * (2 * b.val) = 2 * (2 * (a.val * b.val)) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm a.val 2 b.val]
  exact h1

/-- Power-of-two constructor `2^n` in `PosBin`. -/
def PosBin.pow2 : Nat -> PosBin
  | 0 => .one
  | n + 1 => .d0 (PosBin.pow2 n)

/-- Value correctness of `PosBin.pow2`. -/
theorem PosBin.val_pow2 (n : Nat) : (PosBin.pow2 n).val = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PosBin.pow2, PosBin.val, ih, Nat.pow_succ]
    rw [Nat.mul_comm]

/-- Bit-length `|a|` (number of binary digits, at least `1`). -/
def PosBin.bitLen : PosBin -> Nat
  | .one => 1
  | .d0 x => x.bitLen + 1
  | .d1 x => x.bitLen + 1

/-- Trailing-ones carry potential `tz1(a)` (with `tz1(1) = 0`, `tz1(.0 x) = 0`, `tz1(.1 x) = tz1(x) + 1`). -/
def PosBin.tz1 : PosBin -> Nat
  | .one => 0
  | .d0 _ => 0
  | .d1 x => x.tz1 + 1

/-- Every `PosBin` has positive bit-length (`>= 1`). -/
theorem PosBin.bitLen_pos (a : PosBin) : 1 <= a.bitLen := by
  cases a <;> simp only [PosBin.bitLen] <;> omega

/-- Strict bound `a.tz1 + 1 <= a.bitLen` for every `PosBin`. -/
theorem PosBin.tz1_lt_bitLen (a : PosBin) : a.tz1 + 1 <= a.bitLen := by
  induction a with
  | one => simp only [PosBin.tz1, PosBin.bitLen]; omega
  | d0 x _ => simp only [PosBin.tz1, PosBin.bitLen]; have := x.bitLen_pos; omega
  | d1 x ih => simp only [PosBin.tz1, PosBin.bitLen]; omega

/-- Joint carry-potential bound `a.tz1 + a.succ.tz1 + 1 <= a.bitLen`. -/
theorem PosBin.tz1_add_succ_tz1_le (a : PosBin) : a.tz1 + a.succ.tz1 + 1 <= a.bitLen := by
  cases a with
  | one => simp only [PosBin.succ, PosBin.tz1, PosBin.bitLen]; omega
  | d0 x =>
    simp only [PosBin.succ, PosBin.tz1, PosBin.bitLen]
    have hx := x.tz1_lt_bitLen
    omega
  | d1 x =>
    simp only [PosBin.succ, PosBin.tz1, PosBin.bitLen]
    have hx := x.tz1_lt_bitLen
    omega

/-- Bit-length of `2^n` is `n + 1`. -/
theorem PosBin.bitLen_pow2 (n : Nat) : (PosBin.pow2 n).bitLen = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [PosBin.pow2, PosBin.bitLen, ih]

/-- Standard binary magnitude bounds `2 ^ (a.bitLen - 1) <= a.val < 2 ^ a.bitLen`. -/
theorem PosBin.val_bounds (a : PosBin) :
    2 ^ (a.bitLen - 1) <= a.val /\ a.val < 2 ^ a.bitLen := by
  induction a with
  | one => simp only [PosBin.bitLen, PosBin.val]; omega
  | d0 x ih =>
    have hx := x.bitLen_pos
    simp only [PosBin.bitLen, PosBin.val]
    have h1 : x.bitLen + 1 - 1 = x.bitLen - 1 + 1 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_succ]
    omega
  | d1 x ih =>
    have hx := x.bitLen_pos
    simp only [PosBin.bitLen, PosBin.val]
    have h1 : x.bitLen + 1 - 1 = x.bitLen - 1 + 1 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_succ]
    omega

/-- Strict monotonicity inverse for base-2 exponentiation. -/
theorem lt_of_two_pow_lt {x y : Nat} (h : 2 ^ x < 2 ^ y) : x < y := by
  cases Nat.lt_or_ge x y with
  | inl hlt => exact hlt
  | inr hge =>
    have hpow : 2 ^ y <= 2 ^ x := Nat.pow_le_pow_right (by omega) hge
    omega

/-- Elementary strict inequality `n < 2 ^ n` for all natural numbers `n`. -/
theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    have hp : 1 <= 2 ^ n := Nat.one_le_two_pow
    omega

/-- Product bit-length bound `(a.mul b).bitLen <= a.bitLen + b.bitLen`. -/
theorem PosBin.bitLen_mul_le (a b : PosBin) : (a.mul b).bitLen <= a.bitLen + b.bitLen := by
  have hab := (a.mul b).val_bounds.1
  have ha := a.val_bounds.2
  have hb := b.val_bounds.2
  have hmul_lt : a.val * b.val < 2 ^ (a.bitLen + b.bitLen) := by
    rw [Nat.pow_add]
    have h1 : a.val * b.val < 2 ^ a.bitLen * b.val :=
      Nat.mul_lt_mul_of_pos_right ha b.val_pos
    have h2 : 2 ^ a.bitLen * b.val < 2 ^ a.bitLen * 2 ^ b.bitLen :=
      Nat.mul_lt_mul_of_pos_left hb (Nat.two_pow_pos a.bitLen)
    exact Nat.lt_trans h1 h2
  rw [PosBin.val_mul] at hab
  have hlt := lt_of_two_pow_lt (Nat.lt_of_le_of_lt hab hmul_lt)
  have hpos := (a.mul b).bitLen_pos
  omega

/-- Predicate characterizing whether a `PosBin` contains at least one `.1` digit (equivalently,
is not a power of two). -/
def PosBin.hasD1 : PosBin -> Bool
  | .one => false
  | .d0 x => x.hasD1
  | .d1 _ => true

/-- Exact characterization: `m.hasD1 = false` iff `m = PosBin.pow2 k` for some `k`. -/
theorem PosBin.hasD1_eq_false_iff (m : PosBin) :
    m.hasD1 = false <-> exists k, m = PosBin.pow2 k := by
  induction m with
  | one =>
    refine Iff.intro (fun _ => Exists.intro 0 rfl) (fun _ => rfl)
  | d0 x ih =>
    simp only [PosBin.hasD1]
    refine Iff.intro ?_ ?_
    . intro hx
      cases ih.mp hx with
      | intro k hk => exact Exists.intro (k + 1) (by rw [hk]; rfl)
    . intro hex
      cases hex with
      | intro k hk =>
        cases k with
        | zero => simp [PosBin.pow2] at hk
        | succ k' =>
          simp only [PosBin.pow2, PosBin.d0.injEq] at hk
          exact ih.mpr (Exists.intro k' hk)
  | d1 x _ =>
    simp only [PosBin.hasD1]
    refine Iff.intro (fun h => by cases h) ?_
    intro hex
    cases hex with
    | intro k hk => cases k <;> simp [PosBin.pow2] at hk

/-! ## Section 2: Binary Systems 1 (13 Rules) and 2 (19 Rules), Semantics, and Termination -/

/-- Successor rule `succ(1) -> .0(1)`. -/
abbrev rSuccOne : Rule BinSym Nat :=
  Rule.mk (.app .succ [.app .one []]) (.app .d0 [.app .one []])

/-- Successor rule `succ(.0(x)) -> .1(x)`. -/
abbrev rSuccD0 : Rule BinSym Nat :=
  Rule.mk (.app .succ [.app .d0 [.var 0]]) (.app .d1 [.var 0])

/-- Successor rule `succ(.1(x)) -> .0(succ(x))`. -/
abbrev rSuccD1 : Rule BinSym Nat :=
  Rule.mk (.app .succ [.app .d1 [.var 0]]) (.app .d0 [.app .succ [.var 0]])

/-- The 3 successor rules for binary positive integers (Zantema 2012, Section 3, p. 73). -/
def binSuccRules : List (Rule BinSym Nat) :=
  [rSuccOne, rSuccD0, rSuccD1]

/-- Addition rule `plus(1, x) -> succ(x)`. -/
abbrev rPlusOneL : Rule BinSym Nat :=
  Rule.mk (.app .plus [.app .one [], .var 0]) (.app .succ [.var 0])

/-- Addition rule `plus(.0(x), 1) -> .1(x)`. -/
abbrev rPlusD0One : Rule BinSym Nat :=
  Rule.mk (.app .plus [.app .d0 [.var 0], .app .one []]) (.app .d1 [.var 0])

/-- Addition rule `plus(.1(x), 1) -> .0(succ(x))`. -/
abbrev rPlusD1One : Rule BinSym Nat :=
  Rule.mk (.app .plus [.app .d1 [.var 0], .app .one []]) (.app .d0 [.app .succ [.var 0]])

/-- Addition rule `plus(.0(x), .0(y)) -> .0(plus(x, y))`. -/
abbrev rPlusD0D0 : Rule BinSym Nat :=
  Rule.mk (.app .plus [.app .d0 [.var 0], .app .d0 [.var 1]])
    (.app .d0 [.app .plus [.var 0, .var 1]])

/-- Addition rule `plus(.0(x), .1(y)) -> .1(plus(x, y))`. -/
abbrev rPlusD0D1 : Rule BinSym Nat :=
  Rule.mk (.app .plus [.app .d0 [.var 0], .app .d1 [.var 1]])
    (.app .d1 [.app .plus [.var 0, .var 1]])

/-- Addition rule `plus(.1(x), .0(y)) -> .1(plus(x, y))`. -/
abbrev rPlusD1D0 : Rule BinSym Nat :=
  Rule.mk (.app .plus [.app .d1 [.var 0], .app .d0 [.var 1]])
    (.app .d1 [.app .plus [.var 0, .var 1]])

/-- Addition rule `plus(.1(x), .1(y)) -> .0(succ(plus(x, y)))`. -/
abbrev rPlusD1D1 : Rule BinSym Nat :=
  Rule.mk (.app .plus [.app .d1 [.var 0], .app .d1 [.var 1]])
    (.app .d0 [.app .succ [.app .plus [.var 0, .var 1]]])

/-- The 7 addition rules for binary positive integers (Zantema 2012, Section 3, p. 73). -/
def binPlusRules : List (Rule BinSym Nat) :=
  [rPlusOneL, rPlusD0One, rPlusD1One, rPlusD0D0, rPlusD0D1, rPlusD1D0, rPlusD1D1]

/-- System 1 multiplication rule `mult(1, x) -> x`. -/
abbrev rMult1One : Rule BinSym Nat :=
  Rule.mk (.app .mult [.app .one [], .var 0]) (.var 0)

/-- System 1 multiplication rule `mult(.0(x), y) -> .0(mult(x, y))`. -/
abbrev rMult1D0 : Rule BinSym Nat :=
  Rule.mk (.app .mult [.app .d0 [.var 0], .var 1])
    (.app .d0 [.app .mult [.var 0, .var 1]])

/-- System 1 multiplication rule `mult(.1(x), y) -> plus(.0(mult(x, y)), y)`. -/
abbrev rMult1D1 : Rule BinSym Nat :=
  Rule.mk (.app .mult [.app .d1 [.var 0], .var 1])
    (.app .plus [.app .d0 [.app .mult [.var 0, .var 1]], .var 1])

/-- The 3 multiplication rules of Binary System 1 (Zantema 2012, Section 3, p. 74). -/
def binMult1Rules : List (Rule BinSym Nat) :=
  [rMult1One, rMult1D0, rMult1D1]

/-- System 2 multiplication rule `mult(1, 1) -> 1`. -/
abbrev rMult2OneOne : Rule BinSym Nat :=
  Rule.mk (.app .mult [.app .one [], .app .one []]) (.app .one [])

/-- System 2 multiplication rule `mult(.0(x), 1) -> .0(x)`. -/
abbrev rMult2D0One : Rule BinSym Nat :=
  Rule.mk (.app .mult [.app .d0 [.var 0], .app .one []]) (.app .d0 [.var 0])

/-- System 2 multiplication rule `mult(.1(x), 1) -> .1(x)`. -/
abbrev rMult2D1One : Rule BinSym Nat :=
  Rule.mk (.app .mult [.app .d1 [.var 0], .app .one []]) (.app .d1 [.var 0])

/-- System 2 multiplication rule `mult(1, .0(x)) -> .0(x)`. -/
abbrev rMult2OneD0 : Rule BinSym Nat :=
  Rule.mk (.app .mult [.app .one [], .app .d0 [.var 0]]) (.app .d0 [.var 0])

/-- System 2 multiplication rule `mult(1, .1(x)) -> .1(x)`. -/
abbrev rMult2OneD1 : Rule BinSym Nat :=
  Rule.mk (.app .mult [.app .one [], .app .d1 [.var 0]]) (.app .d1 [.var 0])

/-- System 2 multiplication rule `mult(.0(x), .0(y)) -> .0(.0(mult(x, y)))`. -/
abbrev rMult2D0D0 : Rule BinSym Nat :=
  Rule.mk (.app .mult [.app .d0 [.var 0], .app .d0 [.var 1]])
    (.app .d0 [.app .d0 [.app .mult [.var 0, .var 1]]])

/-- System 2 multiplication rule `mult(.0(x), .1(y)) -> .0(mult(x, .1(y)))`. -/
abbrev rMult2D0D1 : Rule BinSym Nat :=
  Rule.mk (.app .mult [.app .d0 [.var 0], .app .d1 [.var 1]])
    (.app .d0 [.app .mult [.var 0, .app .d1 [.var 1]]])

/-- System 2 multiplication rule `mult(.1(x), .0(y)) -> .0(mult(.1(x), y))`. -/
abbrev rMult2D1D0 : Rule BinSym Nat :=
  Rule.mk (.app .mult [.app .d1 [.var 0], .app .d0 [.var 1]])
    (.app .d0 [.app .mult [.app .d1 [.var 0], .var 1]])

/-- System 2 multiplication rule `mult(.1(x), .1(y)) -> plus(.0(mult(x, .1(y))), .1(y))`. -/
abbrev rMult2D1D1 : Rule BinSym Nat :=
  Rule.mk (.app .mult [.app .d1 [.var 0], .app .d1 [.var 1]])
    (.app .plus [.app .d0 [.app .mult [.var 0, .app .d1 [.var 1]]], .app .d1 [.var 1]])

/-- The 9 symmetric multiplication rules of Binary System 2 (Zantema 2012, Section 3, p. 75). -/
def binMult2Rules : List (Rule BinSym Nat) :=
  [rMult2OneOne, rMult2D0One, rMult2D1One, rMult2OneD0, rMult2OneD1,
   rMult2D0D0, rMult2D0D1, rMult2D1D0, rMult2D1D1]

/-- Full 13-rule list for Binary System 1. -/
def binSys1Rules : List (Rule BinSym Nat) :=
  binSuccRules ++ binPlusRules ++ binMult1Rules

/-- Full 19-rule list for Binary System 2. -/
def binSys2Rules : List (Rule BinSym Nat) :=
  binSuccRules ++ binPlusRules ++ binMult2Rules

/-- Binary System 1 TRS (`13` rules). -/
def binSys1TRS : TRS BinSym Nat := trsOfList binSys1Rules

/-- Binary System 2 TRS (`19` rules). -/
def binSys2TRS : TRS BinSym Nat := trsOfList binSys2Rules

/-- Exact rule counts: `13` rules in Binary System 1 and `19` rules in Binary System 2. -/
theorem binSys_rule_counts : binSys1Rules.length = 13 /\ binSys2Rules.length = 19 :=
  And.intro rfl rfl

/-- Symbol-wise numeric interpretation for `BinSym` terms. -/
def binValInterp : BinSym -> List Nat -> Nat
  | .one, [] => 1
  | .d0, [x] => 2 * x
  | .d1, [x] => 2 * x + 1
  | .succ, [x] => x + 1
  | .plus, [x, y] => x + y
  | .mult, [x, y] => x * y
  | _, _ => 0

/-- Numeric value evaluation of any `Term BinSym Nat` under variable assignment `alpha`. -/
def evalBinVal (alpha : Nat -> Nat) : Term BinSym Nat -> Nat
  | .var x => alpha x
  | .app f args => binValInterp f (args.map (evalBinVal alpha))

/-- Evaluation of `PosBin.toTerm` equals `PosBin.val` under any assignment `alpha`. -/
theorem evalBinVal_toTerm (alpha : Nat -> Nat) (b : PosBin) :
    evalBinVal alpha b.toTerm = b.val := by
  induction b with
  | one => simp only [PosBin.toTerm, evalBinVal, List.map, binValInterp, PosBin.val]
  | d0 x ih => simp only [PosBin.toTerm, evalBinVal, List.map, binValInterp, PosBin.val, ih]
  | d1 x ih => simp only [PosBin.toTerm, evalBinVal, List.map, binValInterp, PosBin.val, ih]

/-- Substitution lemma for `evalBinVal`. -/
theorem evalBinVal_subst (alpha : Nat -> Nat) (sigma : Subst BinSym Nat) (t : Term BinSym Nat) :
    evalBinVal alpha (t.subst sigma) =
      evalBinVal (fun x => evalBinVal alpha (sigma x)) t := by
  induction t using Term.ind with
  | hvar x => simp only [Term.subst_var, evalBinVal]
  | happ f args ih =>
    simp only [Term.subst_app, evalBinVal, List.map_map]
    exact congrArg (binValInterp f) (List.map_congr_left (fun u hu => ih u hu))

/-- Context congruence for `evalBinVal`. -/
theorem evalBinVal_ctx (alpha : Nat -> Nat) (c : Ctx BinSym Nat) {s t : Term BinSym Nat}
    (heq : evalBinVal alpha s = evalBinVal alpha t) :
    evalBinVal alpha (c.fill s) = evalBinVal alpha (c.fill t) := by
  induction c with
  | hole => exact heq
  | app f l c' r ih =>
    simp only [Ctx.fill, evalBinVal, List.map_append, List.map_cons, ih]

/-- General value preservation: if every rule of `R` preserves `evalBinVal`, then `Step R`
and `RedStar (Step R)` preserve `evalBinVal`. -/
theorem redStar_preserves_evalBinVal {R : TRS BinSym Nat}
    (hrule : forall rl, R rl -> forall alpha, evalBinVal alpha rl.lhs = evalBinVal alpha rl.rhs)
    (alpha : Nat -> Nat) {s t : Term BinSym Nat} (h : RedStar (Step R) s t) :
    evalBinVal alpha s = evalBinVal alpha t := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    cases hstep with
    | intro rl h1 =>
      cases h1 with
      | intro c h1 =>
        cases h1 with
        | intro sigma h1 =>
          have hstep_eq : evalBinVal alpha (c.fill (rl.lhs.subst sigma)) =
              evalBinVal alpha (c.fill (rl.rhs.subst sigma)) := by
            refine evalBinVal_ctx alpha c ?_
            rw [evalBinVal_subst, evalBinVal_subst]
            exact hrule rl h1.1 _
          rw [<- h1.2.1, <- h1.2.2] at hstep_eq
          exact Eq.trans ih hstep_eq

/-- Every rule of `binSuccRules` preserves `evalBinVal`. -/
theorem binSuccRules_preserves_val {rl : Rule BinSym Nat} (hrl : Membership.mem binSuccRules rl)
    (alpha : Nat -> Nat) : evalBinVal alpha rl.lhs = evalBinVal alpha rl.rhs := by
  unfold binSuccRules at hrl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl <;>
    (simp only [evalBinVal, List.map, binValInterp]; try omega)

/-- Every rule of `binPlusRules` preserves `evalBinVal`. -/
theorem binPlusRules_preserves_val {rl : Rule BinSym Nat} (hrl : Membership.mem binPlusRules rl)
    (alpha : Nat -> Nat) : evalBinVal alpha rl.lhs = evalBinVal alpha rl.rhs := by
  unfold binPlusRules at hrl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [evalBinVal, List.map, binValInterp]; try omega)

/-- Every rule of `binMult1Rules` preserves `evalBinVal`. -/
theorem binMult1Rules_preserves_val {rl : Rule BinSym Nat} (hrl : Membership.mem binMult1Rules rl)
    (alpha : Nat -> Nat) : evalBinVal alpha rl.lhs = evalBinVal alpha rl.rhs := by
  unfold binMult1Rules at hrl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl
  . simp only [evalBinVal, List.map, binValInterp, Nat.one_mul]
  . simp only [evalBinVal, List.map, binValInterp, Nat.mul_assoc]
  . simp only [evalBinVal, List.map, binValInterp]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

/-- Every rule of `binMult2Rules` preserves `evalBinVal`. -/
theorem binMult2Rules_preserves_val {rl : Rule BinSym Nat} (hrl : Membership.mem binMult2Rules rl)
    (alpha : Nat -> Nat) : evalBinVal alpha rl.lhs = evalBinVal alpha rl.rhs := by
  unfold binMult2Rules at hrl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  . simp only [evalBinVal, List.map, binValInterp]
  . simp only [evalBinVal, List.map, binValInterp, Nat.mul_one]
  . simp only [evalBinVal, List.map, binValInterp, Nat.mul_one]
  . simp only [evalBinVal, List.map, binValInterp, Nat.one_mul]
  . simp only [evalBinVal, List.map, binValInterp, Nat.one_mul]
  . simp only [evalBinVal, List.map, binValInterp]
    rw [Nat.mul_assoc, Nat.mul_left_comm (alpha 0) 2 (alpha 1)]
  . simp only [evalBinVal, List.map, binValInterp, Nat.mul_assoc]
  . simp only [evalBinVal, List.map, binValInterp]
    rw [Nat.mul_left_comm]
  . simp only [evalBinVal, List.map, binValInterp]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]

/-- Binary System 1 preserves `evalBinVal` across arbitrary reduction sequences. -/
theorem binSys1_redStar_preserves_val (alpha : Nat -> Nat) {s t : Term BinSym Nat}
    (h : RedStar (Step binSys1TRS) s t) : evalBinVal alpha s = evalBinVal alpha t := by
  refine redStar_preserves_evalBinVal (fun rl hrl a => ?_) alpha h
  unfold binSys1TRS trsOfList binSys1Rules at hrl
  rw [List.mem_append, List.mem_append] at hrl
  rcases hrl with (hs | hp) | hm
  . exact binSuccRules_preserves_val hs a
  . exact binPlusRules_preserves_val hp a
  . exact binMult1Rules_preserves_val hm a

/-- Binary System 2 preserves `evalBinVal` across arbitrary reduction sequences. -/
theorem binSys2_redStar_preserves_val (alpha : Nat -> Nat) {s t : Term BinSym Nat}
    (h : RedStar (Step binSys2TRS) s t) : evalBinVal alpha s = evalBinVal alpha t := by
  refine redStar_preserves_evalBinVal (fun rl hrl a => ?_) alpha h
  unfold binSys2TRS trsOfList binSys2Rules at hrl
  rw [List.mem_append, List.mem_append] at hrl
  rcases hrl with (hs | hp) | hm
  . exact binSuccRules_preserves_val hs a
  . exact binPlusRules_preserves_val hp a
  . exact binMult2Rules_preserves_val hm a

/-- Certified orthogonality and Theorem 3 separation (`S' = {mult}`) for Binary System 1. -/
theorem binSys1_theorem3_hypotheses :
    IsOrthogonal binSys1TRS /\
      SigmaPrimeSeparated binSys1TRS (fun f => decide (f = BinSym.mult) = true) :=
  And.intro
    (checkOrthogonalConstructorTRS_sound (by decide))
    (checkSigmaPrimeSeparated_sound (by decide))

/-- Certified orthogonality and Theorem 3 separation (`S' = {mult}`) for Binary System 2. -/
theorem binSys2_theorem3_hypotheses :
    IsOrthogonal binSys2TRS /\
      SigmaPrimeSeparated binSys2TRS (fun f => decide (f = BinSym.mult) = true) :=
  And.intro
    (checkOrthogonalConstructorTRS_sound (by decide))
    (checkSigmaPrimeSeparated_sound (by decide))

/-- Unified pure-`Nat` exponential strictly monotone algebra certifying termination of BOTH
Binary System 1 (13 rules) and Binary System 2 (19 rules) on all open and ground terms:
`w(1) = 1`, `w(.0 x) = x + 1`, `w(.1 x) = x + 2`, `w(succ x) = x + 2`,
`w(plus x y) = 2 * (x + y)`, `w(mult x y) = 2 ^ (x + y)`. -/
def binArithAlgebra : PosStrictNatAlgebra BinSym where
  interp
    | .one => interpConst 1
    | .d0 => interpUnary (fun x => x + 1)
    | .d1 => interpUnary (fun x => x + 2)
    | .succ => interpUnary (fun x => x + 2)
    | .plus => interpBinary (fun x y => 2 * (x + y))
    | .mult => interpBinary (fun x y => 2 ^ (x + y))
  pos := by
    intro f xs hxs
    cases f with
    | one => exact interpConst_pos (Nat.le_refl 1) xs
    | d0 => exact interpUnary_pos (fun _ _ => by omega) xs hxs
    | d1 => exact interpUnary_pos (fun _ _ => by omega) xs hxs
    | succ => exact interpUnary_pos (fun _ _ => by omega) xs hxs
    | plus => exact interpBinary_pos (fun _ _ hx hy => by omega) xs hxs
    | mult => exact interpBinary_pos (fun _ _ _ _ => Nat.one_le_two_pow) xs hxs
  strictMono := by
    intro f l r a b hl hr ha1 hlt
    cases f with
    | one => exact interpConst_strictMono 1 l r a b hlt
    | d0 => exact interpUnary_strictMono (fun x => x + 1) (fun _ _ _ h => by omega) l r a b ha1 hlt
    | d1 => exact interpUnary_strictMono (fun x => x + 2) (fun _ _ _ h => by omega) l r a b ha1 hlt
    | succ => exact interpUnary_strictMono (fun x => x + 2) (fun _ _ _ h => by omega) l r a b ha1 hlt
    | plus =>
      exact interpBinary_strictMono (fun x y => 2 * (x + y))
        (fun _ _ _ _ _ h => by omega) (fun _ _ _ _ _ h => by omega) l r a b hl hr ha1 hlt
    | mult =>
      exact interpBinary_strictMono (fun x y => 2 ^ (x + y))
        (fun _ _ _ _ _ h => Nat.pow_lt_pow_right (by omega) (by omega))
        (fun _ _ _ _ _ h => Nat.pow_lt_pow_right (by omega) (by omega))
        l r a b hl hr ha1 hlt

/-- Every rule of `binSuccRules` strictly decreases under `binArithAlgebra`. -/
theorem binSuccRules_strict_decrease {rl : Rule BinSym Nat} (hrl : Membership.mem binSuccRules rl)
    (alpha : Nat -> Nat) (_ : forall x, 1 <= alpha x) :
    evalPosNat binArithAlgebra alpha rl.rhs < evalPosNat binArithAlgebra alpha rl.lhs := by
  unfold binSuccRules at hrl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl <;>
    (simp only [evalPosNat, binArithAlgebra, interpConst, interpUnary, List.map]; omega)

/-- Every rule of `binPlusRules` strictly decreases under `binArithAlgebra`. -/
theorem binPlusRules_strict_decrease {rl : Rule BinSym Nat} (hrl : Membership.mem binPlusRules rl)
    (alpha : Nat -> Nat) (halpha : forall x, 1 <= alpha x) :
    evalPosNat binArithAlgebra alpha rl.rhs < evalPosNat binArithAlgebra alpha rl.lhs := by
  have ha0 := halpha 0
  unfold binPlusRules at hrl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [evalPosNat, binArithAlgebra, interpConst, interpUnary, interpBinary, List.map];
     omega)

/-- Every rule of `binMult1Rules` strictly decreases under `binArithAlgebra`. -/
theorem binMult1Rules_strict_decrease {rl : Rule BinSym Nat} (hrl : Membership.mem binMult1Rules rl)
    (alpha : Nat -> Nat) (halpha : forall x, 1 <= alpha x) :
    evalPosNat binArithAlgebra alpha rl.rhs < evalPosNat binArithAlgebra alpha rl.lhs := by
  have ha0 := halpha 0
  have ha1 := halpha 1
  unfold binMult1Rules at hrl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl
  . simp only [evalPosNat, binArithAlgebra, interpConst, interpBinary, List.map]
    have hlt := nat_lt_two_pow (alpha 0)
    have hp : 2 ^ (1 + alpha 0) = 2 * 2 ^ alpha 0 := by rw [Nat.add_comm, Nat.pow_succ]; omega
    omega
  . simp only [evalPosNat, binArithAlgebra, interpUnary, interpBinary, List.map]
    have hp : 2 ^ (alpha 0 + 1 + alpha 1) = 2 * 2 ^ (alpha 0 + alpha 1) := by
      have he : alpha 0 + 1 + alpha 1 = alpha 0 + alpha 1 + 1 := by omega
      rw [he, Nat.pow_succ]; omega
    have hge : 4 <= 2 ^ (alpha 0 + alpha 1) := by
      have h2 : 2 <= alpha 0 + alpha 1 := by omega
      have hle : 2 ^ 2 <= 2 ^ (alpha 0 + alpha 1) := Nat.pow_le_pow_right (by omega) h2
      omega
    omega
  . simp only [evalPosNat, binArithAlgebra, interpUnary, interpBinary, List.map]
    have hp : 2 ^ (alpha 0 + 2 + alpha 1) = 4 * 2 ^ (alpha 0 + alpha 1) := by
      have he : alpha 0 + 2 + alpha 1 = alpha 0 + alpha 1 + 2 := by omega
      rw [he, Nat.pow_add]; omega
    have hge : 2 * 2 ^ alpha 1 <= 2 ^ (alpha 0 + alpha 1) := by
      have h1 : alpha 1 + 1 <= alpha 0 + alpha 1 := by omega
      have hle : 2 ^ (alpha 1 + 1) <= 2 ^ (alpha 0 + alpha 1) := Nat.pow_le_pow_right (by omega) h1
      rw [Nat.pow_succ] at hle
      omega
    have hlt := nat_lt_two_pow (alpha 1)
    omega

/-- Every rule of `binMult2Rules` strictly decreases under `binArithAlgebra`. -/
theorem binMult2Rules_strict_decrease {rl : Rule BinSym Nat} (hrl : Membership.mem binMult2Rules rl)
    (alpha : Nat -> Nat) (halpha : forall x, 1 <= alpha x) :
    evalPosNat binArithAlgebra alpha rl.rhs < evalPosNat binArithAlgebra alpha rl.lhs := by
  have ha0 := halpha 0
  have ha1 := halpha 1
  unfold binMult2Rules at hrl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrl
  rcases hrl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  . simp only [evalPosNat, binArithAlgebra, interpConst, interpBinary, List.map]; decide
  . simp only [evalPosNat, binArithAlgebra, interpConst, interpUnary, interpBinary, List.map]
    have hlt := nat_lt_two_pow (alpha 0 + 1)
    have hp : 2 ^ (alpha 0 + 1 + 1) = 2 * 2 ^ (alpha 0 + 1) := by rw [Nat.pow_succ]; omega
    omega
  . simp only [evalPosNat, binArithAlgebra, interpConst, interpUnary, interpBinary, List.map]
    have hlt := nat_lt_two_pow (alpha 0 + 2)
    have hp : 2 ^ (alpha 0 + 2 + 1) = 2 * 2 ^ (alpha 0 + 2) := by rw [Nat.pow_succ]; omega
    omega
  . simp only [evalPosNat, binArithAlgebra, interpConst, interpUnary, interpBinary, List.map]
    have hlt := nat_lt_two_pow (alpha 0 + 1)
    have hp : 2 ^ (1 + (alpha 0 + 1)) = 2 * 2 ^ (alpha 0 + 1) := by
      rw [Nat.add_comm, Nat.pow_succ]; omega
    omega
  . simp only [evalPosNat, binArithAlgebra, interpConst, interpUnary, interpBinary, List.map]
    have hlt := nat_lt_two_pow (alpha 0 + 2)
    have hp : 2 ^ (1 + (alpha 0 + 2)) = 2 * 2 ^ (alpha 0 + 2) := by
      rw [Nat.add_comm, Nat.pow_succ]; omega
    omega
  . simp only [evalPosNat, binArithAlgebra, interpUnary, interpBinary, List.map]
    have hp : 2 ^ (alpha 0 + 1 + (alpha 1 + 1)) = 4 * 2 ^ (alpha 0 + alpha 1) := by
      have he : alpha 0 + 1 + (alpha 1 + 1) = alpha 0 + alpha 1 + 2 := by omega
      rw [he, Nat.pow_add]; omega
    have hge : 1 <= 2 ^ (alpha 0 + alpha 1) := Nat.one_le_two_pow
    omega
  . simp only [evalPosNat, binArithAlgebra, interpUnary, interpBinary, List.map]
    have hp : 2 ^ (alpha 0 + 1 + (alpha 1 + 2)) = 2 * 2 ^ (alpha 0 + (alpha 1 + 2)) := by
      have he : alpha 0 + 1 + (alpha 1 + 2) = alpha 0 + (alpha 1 + 2) + 1 := by omega
      rw [he, Nat.pow_succ]; omega
    have hge : 2 <= 2 ^ (alpha 0 + (alpha 1 + 2)) := by
      have h1 : 1 <= alpha 0 + (alpha 1 + 2) := by omega
      have hle : 2 ^ 1 <= 2 ^ (alpha 0 + (alpha 1 + 2)) := Nat.pow_le_pow_right (by omega) h1
      omega
    omega
  . simp only [evalPosNat, binArithAlgebra, interpUnary, interpBinary, List.map]
    have hp : 2 ^ (alpha 0 + 2 + (alpha 1 + 1)) = 2 * 2 ^ (alpha 0 + 2 + alpha 1) := by
      have he : alpha 0 + 2 + (alpha 1 + 1) = alpha 0 + 2 + alpha 1 + 1 := by omega
      rw [he, Nat.pow_succ]; omega
    have hge : 2 <= 2 ^ (alpha 0 + 2 + alpha 1) := by
      have h1 : 1 <= alpha 0 + 2 + alpha 1 := by omega
      have hle : 2 ^ 1 <= 2 ^ (alpha 0 + 2 + alpha 1) := Nat.pow_le_pow_right (by omega) h1
      omega
    omega
  . simp only [evalPosNat, binArithAlgebra, interpUnary, interpBinary, List.map]
    have hp : 2 ^ (alpha 0 + 2 + (alpha 1 + 2)) = 4 * 2 ^ (alpha 0 + (alpha 1 + 2)) := by
      have he : alpha 0 + 2 + (alpha 1 + 2) = alpha 0 + (alpha 1 + 2) + 2 := by omega
      rw [he, Nat.pow_add]; omega
    have hge : 2 * 2 ^ (alpha 1 + 2) <= 2 ^ (alpha 0 + (alpha 1 + 2)) := by
      have h1 : alpha 1 + 2 + 1 <= alpha 0 + (alpha 1 + 2) := by omega
      have hle : 2 ^ (alpha 1 + 2 + 1) <= 2 ^ (alpha 0 + (alpha 1 + 2)) :=
        Nat.pow_le_pow_right (by omega) h1
      rw [Nat.pow_succ] at hle
      omega
    have hlt := nat_lt_two_pow (alpha 1 + 2)
    omega

/-- Full termination (`Noetherian`) of Binary System 1 on all open and ground terms. -/
theorem binSys1_terminating : Noetherian (Step binSys1TRS) := by
  refine terminating_of_posStrictNatAlgebra binArithAlgebra ?_
  intro rl hrl alpha halpha
  unfold binSys1TRS trsOfList binSys1Rules at hrl
  rw [List.mem_append, List.mem_append] at hrl
  rcases hrl with (hs | hp) | hm
  . exact binSuccRules_strict_decrease hs alpha halpha
  . exact binPlusRules_strict_decrease hp alpha halpha
  . exact binMult1Rules_strict_decrease hm alpha halpha

/-- Full termination (`Noetherian`) of Binary System 2 on all open and ground terms. -/
theorem binSys2_terminating : Noetherian (Step binSys2TRS) := by
  refine terminating_of_posStrictNatAlgebra binArithAlgebra ?_
  intro rl hrl alpha halpha
  unfold binSys2TRS trsOfList binSys2Rules at hrl
  rw [List.mem_append, List.mem_append] at hrl
  rcases hrl with (hs | hp) | hm
  . exact binSuccRules_strict_decrease hs alpha halpha
  . exact binPlusRules_strict_decrease hp alpha halpha
  . exact binMult2Rules_strict_decrease hm alpha halpha

/-- Every `PosBin.toTerm` contains no defined symbols of Binary System 1. -/
theorem PosBin.toTerm_noDefinedSym_sys1 (b : PosBin) : termNoDefinedSym binSys1TRS b.toTerm := by
  induction b with
  | one =>
    intro f hf hdef
    have hd := (isDefBool_eq_true_iff binSys1Rules f).mpr hdef
    cases hf with
    | root => revert hd; decide
    | arg hm _ => cases hm
  | d0 x ih =>
    intro f hf hdef
    have hd := (isDefBool_eq_true_iff binSys1Rules f).mpr hdef
    cases hf with
    | root => revert hd; decide
    | arg hm hsub => simp only [List.mem_singleton] at hm; subst hm; exact ih f hsub hdef
  | d1 x ih =>
    intro f hf hdef
    have hd := (isDefBool_eq_true_iff binSys1Rules f).mpr hdef
    cases hf with
    | root => revert hd; decide
    | arg hm hsub => simp only [List.mem_singleton] at hm; subst hm; exact ih f hsub hdef

/-- Every `PosBin.toTerm` contains no defined symbols of Binary System 2. -/
theorem PosBin.toTerm_noDefinedSym_sys2 (b : PosBin) : termNoDefinedSym binSys2TRS b.toTerm := by
  induction b with
  | one =>
    intro f hf hdef
    have hd := (isDefBool_eq_true_iff binSys2Rules f).mpr hdef
    cases hf with
    | root => revert hd; decide
    | arg hm _ => cases hm
  | d0 x ih =>
    intro f hf hdef
    have hd := (isDefBool_eq_true_iff binSys2Rules f).mpr hdef
    cases hf with
    | root => revert hd; decide
    | arg hm hsub => simp only [List.mem_singleton] at hm; subst hm; exact ih f hsub hdef
  | d1 x ih =>
    intro f hf hdef
    have hd := (isDefBool_eq_true_iff binSys2Rules f).mpr hdef
    cases hf with
    | root => revert hd; decide
    | arg hm hsub => simp only [List.mem_singleton] at hm; subst hm; exact ih f hsub hdef

/-- Every `PosBin.toTerm` is a normal form in Binary System 1. -/
theorem PosBin.toTerm_isNormalForm_sys1 (b : PosBin) : IsNormalForm (Step binSys1TRS) b.toTerm :=
  isNormalForm_of_noDefinedSym binSys1_theorem3_hypotheses.1.1 b.toTerm_noDefinedSym_sys1

/-- Every `PosBin.toTerm` is a normal form in Binary System 2. -/
theorem PosBin.toTerm_isNormalForm_sys2 (b : PosBin) : IsNormalForm (Step binSys2TRS) b.toTerm :=
  isNormalForm_of_noDefinedSym binSys2_theorem3_hypotheses.1.1 b.toTerm_noDefinedSym_sys2

/-- Helper constructing a root `Step R` from a rule membership and substitution match. -/
theorem mkRootStep {R : TRS BinSym Nat} (rl : Rule BinSym Nat) (sigma : Subst BinSym Nat)
    {s t : Term BinSym Nat} (hrl : R rl) (hs : s = rl.lhs.subst sigma) (ht : t = rl.rhs.subst sigma) :
    Step R s t :=
  Exists.intro rl (Exists.intro .hole (Exists.intro sigma (And.intro hrl (And.intro hs ht))))

/-- Every `succ(a)` reduces in one root step under any TRS containing `binSuccRules`. -/
theorem bin_succ_root_step_exists {R : TRS BinSym Nat}
    (hs : forall rl, Membership.mem binSuccRules rl -> R rl) (a : PosBin) :
    exists t, Step R (.app .succ [a.toTerm]) t := by
  cases a with
  | one =>
    refine Exists.intro (.app .d0 [.app .one []]) (mkRootStep rSuccOne Term.var
      (hs _ (by simp [binSuccRules])) (by simp [PosBin.toTerm]) (by simp))
  | d0 x =>
    refine Exists.intro (.app .d1 [x.toTerm]) (mkRootStep rSuccD0 (fun _ => x.toTerm)
      (hs _ (by simp [binSuccRules])) (by simp [PosBin.toTerm]) (by simp))
  | d1 x =>
    refine Exists.intro (.app .d0 [.app .succ [x.toTerm]]) (mkRootStep rSuccD1 (fun _ => x.toTerm)
      (hs _ (by simp [binSuccRules])) (by simp [PosBin.toTerm]) (by simp))

/-- Every `plus(a, b)` reduces in one root step under any TRS containing `binPlusRules`. -/
theorem bin_plus_root_step_exists {R : TRS BinSym Nat}
    (hp : forall rl, Membership.mem binPlusRules rl -> R rl) (a b : PosBin) :
    exists t, Step R (.app .plus [a.toTerm, b.toTerm]) t := by
  cases a with
  | one =>
    refine Exists.intro (.app .succ [b.toTerm]) (mkRootStep rPlusOneL (fun _ => b.toTerm)
      (hp _ (by simp [binPlusRules])) (by simp [PosBin.toTerm]) (by simp))
  | d0 x =>
    cases b with
    | one =>
      refine Exists.intro (.app .d1 [x.toTerm]) (mkRootStep rPlusD0One (fun _ => x.toTerm)
        (hp _ (by simp [binPlusRules])) (by simp [PosBin.toTerm]) (by simp))
    | d0 y =>
      refine Exists.intro (.app .d0 [.app .plus [x.toTerm, y.toTerm]])
        (mkRootStep rPlusD0D0 (fun i => if i = 0 then x.toTerm else y.toTerm)
          (hp _ (by simp [binPlusRules])) (by simp [PosBin.toTerm]) (by simp))
    | d1 y =>
      refine Exists.intro (.app .d1 [.app .plus [x.toTerm, y.toTerm]])
        (mkRootStep rPlusD0D1 (fun i => if i = 0 then x.toTerm else y.toTerm)
          (hp _ (by simp [binPlusRules])) (by simp [PosBin.toTerm]) (by simp))
  | d1 x =>
    cases b with
    | one =>
      refine Exists.intro (.app .d0 [.app .succ [x.toTerm]]) (mkRootStep rPlusD1One (fun _ => x.toTerm)
        (hp _ (by simp [binPlusRules])) (by simp [PosBin.toTerm]) (by simp))
    | d0 y =>
      refine Exists.intro (.app .d1 [.app .plus [x.toTerm, y.toTerm]])
        (mkRootStep rPlusD1D0 (fun i => if i = 0 then x.toTerm else y.toTerm)
          (hp _ (by simp [binPlusRules])) (by simp [PosBin.toTerm]) (by simp))
    | d1 y =>
      refine Exists.intro (.app .d0 [.app .succ [.app .plus [x.toTerm, y.toTerm]]])
        (mkRootStep rPlusD1D1 (fun i => if i = 0 then x.toTerm else y.toTerm)
          (hp _ (by simp [binPlusRules])) (by simp [PosBin.toTerm]) (by simp))

/-- Every `mult(a, b)` reduces in one root step in Binary System 1. -/
theorem binSys1_mult_root_step_exists (a b : PosBin) :
    exists t, Step binSys1TRS (.app .mult [a.toTerm, b.toTerm]) t := by
  have hm : forall rl, Membership.mem binMult1Rules rl -> binSys1TRS rl := fun rl h => by
    unfold binSys1TRS trsOfList binSys1Rules; rw [List.mem_append]; exact Or.inr h
  cases a with
  | one =>
    refine Exists.intro b.toTerm (mkRootStep rMult1One (fun _ => b.toTerm)
      (hm _ (by simp [binMult1Rules])) (by simp [PosBin.toTerm]) (by simp))
  | d0 x =>
    refine Exists.intro (.app .d0 [.app .mult [x.toTerm, b.toTerm]])
      (mkRootStep rMult1D0 (fun i => if i = 0 then x.toTerm else b.toTerm)
        (hm _ (by simp [binMult1Rules])) (by simp [PosBin.toTerm]) (by simp))
  | d1 x =>
    refine Exists.intro (.app .plus [.app .d0 [.app .mult [x.toTerm, b.toTerm]], b.toTerm])
      (mkRootStep rMult1D1 (fun i => if i = 0 then x.toTerm else b.toTerm)
        (hm _ (by simp [binMult1Rules])) (by simp [PosBin.toTerm]) (by simp))

/-- Every `mult(a, b)` reduces in one root step in Binary System 2. -/
theorem binSys2_mult_root_step_exists (a b : PosBin) :
    exists t, Step binSys2TRS (.app .mult [a.toTerm, b.toTerm]) t := by
  have hm : forall rl, Membership.mem binMult2Rules rl -> binSys2TRS rl := fun rl h => by
    unfold binSys2TRS trsOfList binSys2Rules; rw [List.mem_append]; exact Or.inr h
  cases a with
  | one =>
    cases b with
    | one =>
      refine Exists.intro (.app .one []) (mkRootStep rMult2OneOne Term.var
        (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp))
    | d0 y =>
      refine Exists.intro (.app .d0 [y.toTerm]) (mkRootStep rMult2OneD0 (fun _ => y.toTerm)
        (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp))
    | d1 y =>
      refine Exists.intro (.app .d1 [y.toTerm]) (mkRootStep rMult2OneD1 (fun _ => y.toTerm)
        (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp))
  | d0 x =>
    cases b with
    | one =>
      refine Exists.intro (.app .d0 [x.toTerm]) (mkRootStep rMult2D0One (fun _ => x.toTerm)
        (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp))
    | d0 y =>
      refine Exists.intro (.app .d0 [.app .d0 [.app .mult [x.toTerm, y.toTerm]]])
        (mkRootStep rMult2D0D0 (fun i => if i = 0 then x.toTerm else y.toTerm)
          (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp))
    | d1 y =>
      refine Exists.intro (.app .d0 [.app .mult [x.toTerm, .app .d1 [y.toTerm]]])
        (mkRootStep rMult2D0D1 (fun i => if i = 0 then x.toTerm else y.toTerm)
          (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp))
  | d1 x =>
    cases b with
    | one =>
      refine Exists.intro (.app .d1 [x.toTerm]) (mkRootStep rMult2D1One (fun _ => x.toTerm)
        (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp))
    | d0 y =>
      refine Exists.intro (.app .d0 [.app .mult [.app .d1 [x.toTerm], y.toTerm]])
        (mkRootStep rMult2D1D0 (fun i => if i = 0 then x.toTerm else y.toTerm)
          (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp))
    | d1 y =>
      refine Exists.intro (.app .plus
          [.app .d0 [.app .mult [x.toTerm, .app .d1 [y.toTerm]]], .app .d1 [y.toTerm]])
        (mkRootStep rMult2D1D1 (fun i => if i = 0 then x.toTerm else y.toTerm)
          (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp))

/-- Shared ground-NF characterization helper for any binary arithmetic TRS whose defined
symbols `{succ, plus, mult}` all reduce on `PosBin` arguments. -/
theorem bin_ground_nf_to_posBin {R : TRS BinSym Nat}
    (hs : forall a : PosBin, exists t, Step R (.app .succ [a.toTerm]) t)
    (hp : forall a b : PosBin, exists t, Step R (.app .plus [a.toTerm, b.toTerm]) t)
    (hm : forall a b : PosBin, exists t, Step R (.app .mult [a.toTerm, b.toTerm]) t)
    {t : Term BinSym Nat} (hg : t.Ground) (hwa : t.WellArity binArity)
    (hnf : IsNormalForm (Step R) t) : exists b : PosBin, t = b.toTerm := by
  induction t using Term.ind with
  | hvar _ => simp [Term.Ground] at hg
  | happ sym args ih =>
    cases hwa with
    | app hlen hargs =>
      have harg_pb : forall u, Membership.mem args u -> exists b : PosBin, u = b.toTerm := by
        intro u hu
        cases List.append_of_mem hu with
        | intro l hl =>
          cases hl with
          | intro r hlr =>
            have hu_g : u.Ground :=
              Subterm.ground hg (Exists.intro (Ctx.app sym l .hole r) (by rw [hlr]; rfl))
            have hu_nf : IsNormalForm (Step R) u := by
              intro v huv
              rw [hlr] at hnf
              exact hnf (.app sym (l ++ v :: r)) (Step.ctx (Ctx.app sym l .hole r) huv)
            exact ih u hu hu_g (hargs u hu) hu_nf
      cases sym with
      | one =>
        cases args with
        | nil => exact Exists.intro .one rfl
        | cons _ _ => simp [binArity] at hlen
      | d0 =>
        cases args with
        | nil => simp [binArity] at hlen
        | cons u rest =>
          cases rest with
          | nil =>
            cases harg_pb u (by simp) with
            | intro b hb => exact Exists.intro (.d0 b) (by rw [hb]; rfl)
          | cons _ _ => simp [binArity] at hlen
      | d1 =>
        cases args with
        | nil => simp [binArity] at hlen
        | cons u rest =>
          cases rest with
          | nil =>
            cases harg_pb u (by simp) with
            | intro b hb => exact Exists.intro (.d1 b) (by rw [hb]; rfl)
          | cons _ _ => simp [binArity] at hlen
      | succ =>
        cases args with
        | nil => simp [binArity] at hlen
        | cons u rest =>
          cases rest with
          | nil =>
            cases harg_pb u (by simp) with
            | intro b hb =>
              rw [hb] at hnf
              cases hs b with
              | intro v hv => exact False.elim (hnf v hv)
          | cons _ _ => simp [binArity] at hlen
      | plus =>
        cases args with
        | nil => simp [binArity] at hlen
        | cons u1 r1 =>
          cases r1 with
          | nil => simp [binArity] at hlen
          | cons u2 r2 =>
            cases r2 with
            | nil =>
              cases harg_pb u1 (by simp) with
              | intro b1 hb1 =>
                cases harg_pb u2 (by simp) with
                | intro b2 hb2 =>
                  rw [hb1, hb2] at hnf
                  cases hp b1 b2 with
                  | intro v hv => exact False.elim (hnf v hv)
            | cons _ _ => simp [binArity] at hlen
      | mult =>
        cases args with
        | nil => simp [binArity] at hlen
        | cons u1 r1 =>
          cases r1 with
          | nil => simp [binArity] at hlen
          | cons u2 r2 =>
            cases r2 with
            | nil =>
              cases harg_pb u1 (by simp) with
              | intro b1 hb1 =>
                cases harg_pb u2 (by simp) with
                | intro b2 hb2 =>
                  rw [hb1, hb2] at hnf
                  cases hm b1 b2 with
                  | intro v hv => exact False.elim (hnf v hv)
            | cons _ _ => simp [binArity] at hlen

/-- Exact ground normal-form characterization for Binary System 1: well-arity ground normal
forms are precisely the `PosBin` constructor representations. -/
theorem binSys1_ground_nf_iff {t : Term BinSym Nat} (hg : t.Ground) (hwa : t.WellArity binArity) :
    IsNormalForm (Step binSys1TRS) t <-> exists b : PosBin, t = b.toTerm := by
  refine Iff.intro ?_ ?_
  . intro hnf
    refine bin_ground_nf_to_posBin
      (bin_succ_root_step_exists (fun rl h => by
        unfold binSys1TRS trsOfList binSys1Rules
        rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inl h)))
      (bin_plus_root_step_exists (fun rl h => by
        unfold binSys1TRS trsOfList binSys1Rules
        rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inr h)))
      binSys1_mult_root_step_exists hg hwa hnf
  . intro hex
    cases hex with
    | intro b hb => rw [hb]; exact b.toTerm_isNormalForm_sys1

/-- Exact ground normal-form characterization for Binary System 2: well-arity ground normal
forms are precisely the `PosBin` constructor representations. -/
theorem binSys2_ground_nf_iff {t : Term BinSym Nat} (hg : t.Ground) (hwa : t.WellArity binArity) :
    IsNormalForm (Step binSys2TRS) t <-> exists b : PosBin, t = b.toTerm := by
  refine Iff.intro ?_ ?_
  . intro hnf
    refine bin_ground_nf_to_posBin
      (bin_succ_root_step_exists (fun rl h => by
        unfold binSys2TRS trsOfList binSys2Rules
        rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inl h)))
      (bin_plus_root_step_exists (fun rl h => by
        unfold binSys2TRS trsOfList binSys2Rules
        rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inr h)))
      binSys2_mult_root_step_exists hg hwa hnf
  . intro hex
    cases hex with
    | intro b hb => rw [hb]; exact b.toTerm_isNormalForm_sys2

/-- Every strongly normalizing ARS is weakly normalizing (every element reaches a normal form). -/
theorem exists_hasNormalForm_of_noetherian {A : Type} {R : ARS A} (hn : Noetherian R) (x : A) :
    exists nf, HasNormalForm R x nf := by
  refine Acc.rec (motive := fun a _ => exists nf, HasNormalForm R a nf) ?_ (hn.apply x)
  intro a _ ih
  cases Classical.em (IsNormalForm R a) with
  | inl hnf => exact Exists.intro a (And.intro (RedStar.refl a) hnf)
  | inr hnot =>
    have hex : exists b, R a b := by
      cases Classical.em (exists b, R a b) with
      | inl h => exact h
      | inr hno => exact False.elim (hnot (fun b hab => hno (Exists.intro b hab)))
    cases hex with
    | intro b hab =>
      cases ih b hab with
      | intro nf hnf =>
        exact Exists.intro nf (And.intro (RedStar.trans (RedStar.single hab) hnf.1) hnf.2)

/-- Valid TRS steps preserve groundness (`Term.Ground`). -/
theorem ground_of_step {F V : Type} {R : TRS F V} (hval : R.IsValid) {s t : Term F V}
    (hstep : Step R s t) (hg : s.Ground) : t.Ground := by
  cases hstep with
  | intro rl h1 =>
    cases h1 with
    | intro c h1 =>
      cases h1 with
      | intro sigma h1 =>
        rw [h1.2.1] at hg
        rw [h1.2.2]
        have hno : forall x, Not ((c.fill (rl.rhs.subst sigma)).hasVar x) := by
          intro x hx
          have hno_s : Not ((c.fill (rl.lhs.subst sigma)).hasVar x) := by
            unfold Term.Ground at hg
            simp only [Term.hasVar, hg]
            exact List.not_mem_nil
          cases (hasVar_fill_iff c (rl.rhs.subst sigma) x).mp hx with
          | inl hc => exact hno_s ((hasVar_fill_iff c _ x).mpr (Or.inl hc))
          | inr hr =>
            have hvar_sub : forall u : Term F V, (u.subst sigma).hasVar x ->
                exists y, u.hasVar y /\ (sigma y).hasVar x := by
              intro u
              induction u using Term.ind with
              | hvar y =>
                intro hy
                rw [Term.subst_var] at hy
                exact Exists.intro y (And.intro (by simp [Term.hasVar]) hy)
              | happ f args ih =>
                intro hu
                simp only [Term.subst_app, Term.hasVar, Term.varList_app, List.mem_flatMap,
                  List.mem_map] at hu
                cases hu with
                | intro a ha =>
                  cases ha.1 with
                  | intro u' hu' =>
                    rw [<- hu'.2] at ha
                    cases ih u' hu'.1 ha.2 with
                    | intro y hy =>
                      refine Exists.intro y (And.intro ?_ hy.2)
                      simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
                      exact Exists.intro u' (And.intro hu'.1 hy.1)
            cases hvar_sub rl.rhs hr with
            | intro y hy =>
              have hyl : rl.lhs.hasVar y := (hval rl h1.1).2 y hy.1
              have hls : (rl.lhs.subst sigma).hasVar x := by
                have hmem_sub : forall u : Term F V, u.hasVar y -> (sigma y).hasVar x ->
                    (u.subst sigma).hasVar x := by
                  intro u
                  induction u using Term.ind with
                  | hvar z =>
                    intro hz hsy
                    simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hz
                    rw [Term.subst_var, <- hz]
                    exact hsy
                  | happ f args ih =>
                    intro hu hsy
                    simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hu
                    cases hu with
                    | intro a ha =>
                      simp only [Term.subst_app, Term.hasVar, Term.varList_app, List.mem_flatMap]
                      exact Exists.intro (a.subst sigma)
                        (And.intro (List.mem_map.mpr (Exists.intro a (And.intro ha.1 rfl)))
                          (ih a ha.1 ha.2 hsy))
                exact hmem_sub rl.lhs hyl hy.2
              exact hno_s ((hasVar_fill_iff c _ x).mpr (Or.inr hls))
        cases hvl : (c.fill (rl.rhs.subst sigma)).varList with
        | nil => exact hvl
        | cons x _ =>
          exact False.elim (hno x (by simp only [Term.hasVar, hvl]; exact List.mem_cons_self))

/-- Substitution preserves `Term.WellArity` when substituted terms are well-arity. -/
theorem wellArity_subst {F V : Type} {ar : F -> Nat} {sigma : Subst F V} {t : Term F V}
    (ht : t.WellArity ar) (hsig : forall x, t.hasVar x -> (sigma x).WellArity ar) :
    (t.subst sigma).WellArity ar := by
  induction t using Term.ind with
  | hvar x => rw [Term.subst_var]; exact hsig x (by simp [Term.hasVar])
  | happ f args ih =>
    cases ht with
    | app hlen hargs =>
      rw [Term.subst_app]
      refine Term.WellArity.app (by simp [hlen]) (fun u hu => ?_)
      rw [List.mem_map] at hu
      cases hu with
      | intro a ha =>
        rw [<- ha.2]
        refine ih a ha.1 (hargs a ha.1) (fun x hx => hsig x ?_)
        simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
        exact Exists.intro a (And.intro ha.1 hx)

/-- Extracting well-arity of substituted variables from a well-arity instance `t.subst sigma`. -/
theorem wellArity_of_subst_var {F V : Type} {ar : F -> Nat} {sigma : Subst F V} {t : Term F V}
    (ht : (t.subst sigma).WellArity ar) : forall x, t.hasVar x -> (sigma x).WellArity ar := by
  induction t using Term.ind with
  | hvar y =>
    intro x hx
    simp only [Term.hasVar, Term.varList_var, List.mem_singleton] at hx
    rw [Term.subst_var] at ht
    rw [hx]; exact ht
  | happ f args ih =>
    intro x hx
    rw [Term.subst_app] at ht
    cases ht with
    | app _ hargs =>
      simp only [Term.hasVar, Term.varList_app, List.mem_flatMap] at hx
      cases hx with
      | intro a ha =>
        exact ih a ha.1 (hargs (a.subst sigma) (List.mem_map.mpr (Exists.intro a (And.intro ha.1 rfl))))
          x ha.2

/-- Extracting well-arity of the hole subterm from `(c.fill s).WellArity ar`. -/
theorem wellArity_of_fill {F V : Type} {ar : F -> Nat} (c : Ctx F V) {s : Term F V}
    (h : (c.fill s).WellArity ar) : s.WellArity ar := by
  induction c with
  | hole => exact h
  | app f l c' r ih =>
    cases h with
    | app _ hargs => exact ih (hargs (c'.fill s) (by simp))

/-- Replacing a well-arity hole subterm in a well-arity context preserves `Term.WellArity`. -/
theorem wellArity_ctx_replace {F V : Type} {ar : F -> Nat} (c : Ctx F V) {s t : Term F V}
    (hs : (c.fill s).WellArity ar) (ht : t.WellArity ar) : (c.fill t).WellArity ar := by
  induction c with
  | hole => exact ht
  | app f l c' r ih =>
    cases hs with
    | app hlen hargs =>
      refine Term.WellArity.app (by simp at hlen |-; omega) (fun u hu => ?_)
      simp only [List.mem_append, List.mem_cons] at hu
      cases hu with
      | inl hl => exact hargs u (by simp [hl])
      | inr hcr =>
        cases hcr with
        | inl heq => rw [heq]; exact ih (hargs (c'.fill s) (by simp))
        | inr hr => exact hargs u (by simp [hr])

/-- Computable fuel-bounded arity well-formedness check for `Term F V`. -/
def checkWellArityFuel {F V : Type} (ar : F -> Nat) : Nat -> Term F V -> Bool
  | 0, _ => false
  | _ + 1, .var _ => true
  | k + 1, .app f args => decide (args.length = ar f) && args.all (checkWellArityFuel ar k)

/-- Soundness of `checkWellArityFuel`. -/
theorem checkWellArityFuel_sound {F V : Type} (ar : F -> Nat) :
    forall fuel (t : Term F V), checkWellArityFuel ar fuel t = true -> t.WellArity ar
  | 0, _, h => by cases h
  | _ + 1, .var x, _ => Term.WellArity.var x
  | k + 1, .app f args, h => by
      simp only [checkWellArityFuel, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      exact Term.WellArity.app h.1 (fun a ha => checkWellArityFuel_sound ar k a (h.2 a ha))

/-- Shared ground-term evaluation theorem: if a valid, terminating binary TRS has well-arity
RHSs, preserves `evalBinVal`, and its ground normal forms are `PosBin` terms, then every
well-arity ground term `t` reduces to a unique `PosBin` normal form `b.toTerm` with
`b.val = evalBinVal (fun _ => 1) t`. -/
theorem bin_ground_evaluation {R : TRS BinSym Nat}
    (hval : R.IsValid) (hterm : Noetherian (Step R))
    (hrhs_wa : forall rl, R rl -> rl.rhs.WellArity binArity)
    (hpres : forall alpha s t, RedStar (Step R) s t -> evalBinVal alpha s = evalBinVal alpha t)
    (hgnf : forall t, t.Ground -> t.WellArity binArity ->
      (IsNormalForm (Step R) t <-> exists b : PosBin, t = b.toTerm))
    (t : Term BinSym Nat) (hg : t.Ground) (hwa : t.WellArity binArity) :
    exists b : PosBin,
      HasNormalForm (Step R) t b.toTerm /\
      b.val = evalBinVal (fun _ => 1) t /\
      (forall b' : PosBin, HasNormalForm (Step R) t b'.toTerm -> b' = b) := by
  have hstep_pres : forall u v, Step R u v -> u.Ground -> u.WellArity binArity ->
      v.Ground /\ v.WellArity binArity := by
    intro u v huv hug huwa
    refine And.intro (ground_of_step hval huv hug) ?_
    cases huv with
    | intro rl h1 =>
      cases h1 with
      | intro c h1 =>
        cases h1 with
        | intro sigma h1 =>
          rw [h1.2.1] at huwa
          rw [h1.2.2]
          have hlhs_wa := wellArity_of_fill c huwa
          have hsig_wa := wellArity_of_subst_var hlhs_wa
          have hrhs_inst := wellArity_subst (hrhs_wa rl h1.1)
            (fun x hx => hsig_wa x ((hval rl h1.1).2 x hx))
          exact wellArity_ctx_replace c huwa hrhs_inst
  have hstar_pres : forall u v, RedStar (Step R) u v -> u.Ground -> u.WellArity binArity ->
      v.Ground /\ v.WellArity binArity := by
    intro u v hred hug huwa
    induction hred with
    | refl => exact And.intro hug huwa
    | tail _ hstep ih => exact hstep_pres _ _ hstep ih.1 ih.2
  cases exists_hasNormalForm_of_noetherian hterm t with
  | intro nf hnf =>
    have hgw := hstar_pres t nf hnf.1 hg hwa
    cases (hgnf nf hgw.1 hgw.2).mp hnf.2 with
    | intro b hb =>
      subst hb
      have hveq : b.val = evalBinVal (fun _ => 1) t := by
        rw [<- evalBinVal_toTerm (fun _ => 1) b]
        exact (hpres (fun _ => 1) t b.toTerm hnf.1).symm
      refine Exists.intro b (And.intro hnf (And.intro hveq (fun b' hb' => ?_)))
      refine PosBin.val_injective ?_
      rw [hveq, <- evalBinVal_toTerm (fun _ => 1) b']
      exact (hpres (fun _ => 1) t b'.toTerm hb'.1).symm

/-- **Binary System 1 Ground Evaluation Correctness (Zantema 2012, p. 74):**
Every ground well-arity term over `BinSym` reduces in Binary System 1 to a unique `PosBin`
normal form whose value equals `evalBinVal (fun _ => 1) t`. -/
theorem binSys1_ground_evaluation (t : Term BinSym Nat) (hg : t.Ground) (hwa : t.WellArity binArity) :
    exists b : PosBin,
      HasNormalForm (Step binSys1TRS) t b.toTerm /\
      b.val = evalBinVal (fun _ => 1) t /\
      (forall b' : PosBin, HasNormalForm (Step binSys1TRS) t b'.toTerm -> b' = b) := by
  have hrhs_wa : forall rl, binSys1TRS rl -> rl.rhs.WellArity binArity := by
    have hall : binSys1Rules.all (fun rl => checkWellArityFuel binArity 16 rl.rhs) = true := by decide
    intro rl hrl
    exact checkWellArityFuel_sound binArity 16 rl.rhs (List.all_eq_true.mp hall rl hrl)
  exact bin_ground_evaluation binSys1_theorem3_hypotheses.1.1 binSys1_terminating hrhs_wa
    (fun alpha _ _ h => binSys1_redStar_preserves_val alpha h)
    (fun _ hg' hwa' => binSys1_ground_nf_iff hg' hwa') t hg hwa

/-- **Binary System 2 Ground Evaluation Correctness (Zantema 2012, p. 75):**
Every ground well-arity term over `BinSym` reduces in Binary System 2 to a unique `PosBin`
normal form whose value equals `evalBinVal (fun _ => 1) t`. -/
theorem binSys2_ground_evaluation (t : Term BinSym Nat) (hg : t.Ground) (hwa : t.WellArity binArity) :
    exists b : PosBin,
      HasNormalForm (Step binSys2TRS) t b.toTerm /\
      b.val = evalBinVal (fun _ => 1) t /\
      (forall b' : PosBin, HasNormalForm (Step binSys2TRS) t b'.toTerm -> b' = b) := by
  have hrhs_wa : forall rl, binSys2TRS rl -> rl.rhs.WellArity binArity := by
    have hall : binSys2Rules.all (fun rl => checkWellArityFuel binArity 16 rl.rhs) = true := by decide
    intro rl hrl
    exact checkWellArityFuel_sound binArity 16 rl.rhs (List.all_eq_true.mp hall rl hrl)
  exact bin_ground_evaluation binSys2_theorem3_hypotheses.1.1 binSys2_terminating hrhs_wa
    (fun alpha _ _ h => binSys2_redStar_preserves_val alpha h)
    (fun _ hg' hwa' => binSys2_ground_nf_iff hg' hwa') t hg hwa

/-! ## Section 3: Exact Linear Addition and Quadratic Multiplication Complexity Bounds -/

/-- Exact reduction length of `succ(a)` (`a.tz1 + 1`). -/
def succStepLen (a : PosBin) : Nat := a.tz1 + 1

/-- Linear upper bound `succStepLen a <= a.bitLen`. -/
theorem succStepLen_le_bitLen (a : PosBin) : succStepLen a <= a.bitLen :=
  a.tz1_lt_bitLen

/-- Exact `succStepLen a`-step reduction `succ(a) ->^{a.tz1 + 1} a.succ` in any TRS
containing `binSuccRules`. -/
theorem bin_succ_steps {R : TRS BinSym Nat}
    (hs : forall rl, Membership.mem binSuccRules rl -> R rl) (a : PosBin) :
    StepsN (Step R) (succStepLen a) (.app .succ [a.toTerm]) a.succ.toTerm := by
  induction a with
  | one =>
    refine StepsN.single (mkRootStep rSuccOne Term.var
      (hs _ (by simp [binSuccRules])) (by simp [PosBin.toTerm]) (by simp [PosBin.succ, PosBin.toTerm]))
  | d0 x _ =>
    refine StepsN.single (mkRootStep rSuccD0 (fun _ => x.toTerm)
      (hs _ (by simp [binSuccRules])) (by simp [PosBin.toTerm]) (by simp [PosBin.succ, PosBin.toTerm]))
  | d1 x ih =>
    have hstep : Step R (.app .succ [(PosBin.d1 x).toTerm]) (.app .d0 [.app .succ [x.toTerm]]) :=
      mkRootStep rSuccD1 (fun _ => x.toTerm) (hs _ (by simp [binSuccRules]))
        (by simp [PosBin.toTerm]) (by simp)
    have hrest := stepsN_step_ctx (Ctx.app BinSym.d0 [] .hole []) ih
    simp only [succStepLen, PosBin.tz1, PosBin.succ, PosBin.toTerm] at hrest |-
    exact StepsN.succ hstep hrest

/-- Exact reduction length of `plus(a, b)` in both Binary Systems 1 and 2. -/
def plusStepLen : PosBin -> PosBin -> Nat
  | .one, y => 1 + succStepLen y
  | .d0 _, .one => 1
  | .d1 x, .one => 1 + succStepLen x
  | .d0 x, .d0 y => 1 + plusStepLen x y
  | .d0 x, .d1 y => 1 + plusStepLen x y
  | .d1 x, .d0 y => 1 + plusStepLen x y
  | .d1 x, .d1 y => 1 + plusStepLen x y + succStepLen (x.add y)

/-- **Carry-Potential Invariant for Binary Addition:**
`plusStepLen a b + (a.add b).tz1 <= a.bitLen + b.bitLen` for all `a, b : PosBin`. -/
theorem plusStepLen_carry_potential (a b : PosBin) :
    plusStepLen a b + (a.add b).tz1 <= a.bitLen + b.bitLen := by
  induction a generalizing b with
  | one =>
    simp only [plusStepLen, succStepLen, PosBin.add, PosBin.bitLen]
    have hb := b.tz1_add_succ_tz1_le
    omega
  | d0 x ih =>
    cases b with
    | one =>
      simp only [plusStepLen, PosBin.add, PosBin.tz1, PosBin.bitLen]
      have hx := x.tz1_lt_bitLen
      omega
    | d0 y =>
      simp only [plusStepLen, PosBin.add, PosBin.tz1, PosBin.bitLen]
      have hxy := ih y
      omega
    | d1 y =>
      simp only [plusStepLen, PosBin.add, PosBin.tz1, PosBin.bitLen]
      have hxy := ih y
      omega
  | d1 x ih =>
    cases b with
    | one =>
      simp only [plusStepLen, succStepLen, PosBin.add, PosBin.tz1, PosBin.bitLen]
      have hx := x.tz1_lt_bitLen
      omega
    | d0 y =>
      simp only [plusStepLen, PosBin.add, PosBin.tz1, PosBin.bitLen]
      have hxy := ih y
      omega
    | d1 y =>
      simp only [plusStepLen, succStepLen, PosBin.add, PosBin.tz1, PosBin.bitLen]
      have hxy := ih y
      omega

/-- **Linear Binary Addition Bound (replacing external citation `[7]`):**
`plusStepLen a b <= a.bitLen + b.bitLen` for all `a, b : PosBin`, tight at `a = b = 1`. -/
theorem plusStepLen_le_linear (a b : PosBin) :
    plusStepLen a b <= a.bitLen + b.bitLen /\
      plusStepLen .one .one = PosBin.one.bitLen + PosBin.one.bitLen := by
  have hpot := plusStepLen_carry_potential a b
  exact And.intro (by omega) rfl

/-- Exact `plusStepLen a b`-step derivation `plus(a, b) ->* (a.add b)` in any TRS containing
`binSuccRules` and `binPlusRules`. -/
theorem bin_plus_steps {R : TRS BinSym Nat}
    (hs : forall rl, Membership.mem binSuccRules rl -> R rl)
    (hp : forall rl, Membership.mem binPlusRules rl -> R rl) (a b : PosBin) :
    StepsN (Step R) (plusStepLen a b) (.app .plus [a.toTerm, b.toTerm]) (a.add b).toTerm := by
  induction a generalizing b with
  | one =>
    have hstep : Step R (.app .plus [PosBin.one.toTerm, b.toTerm]) (.app .succ [b.toTerm]) :=
      mkRootStep rPlusOneL (fun _ => b.toTerm) (hp _ (by simp [binPlusRules]))
        (by simp [PosBin.toTerm]) (by simp)
    have hrest := bin_succ_steps hs b
    have hlen : succStepLen b + 1 = plusStepLen .one b := by simp only [plusStepLen]; omega
    rw [<- hlen]
    exact StepsN.succ hstep hrest
  | d0 x ih =>
    cases b with
    | one =>
      refine StepsN.single (mkRootStep rPlusD0One (fun _ => x.toTerm)
        (hp _ (by simp [binPlusRules])) (by simp [PosBin.toTerm]) (by simp [PosBin.add, PosBin.toTerm]))
    | d0 y =>
      have hstep : Step R (.app .plus [(PosBin.d0 x).toTerm, (PosBin.d0 y).toTerm])
          (.app .d0 [.app .plus [x.toTerm, y.toTerm]]) :=
        mkRootStep rPlusD0D0 (fun i => if i = 0 then x.toTerm else y.toTerm)
          (hp _ (by simp [binPlusRules])) (by simp [PosBin.toTerm]) (by simp)
      have hrest := stepsN_step_ctx (Ctx.app BinSym.d0 [] .hole []) (ih y)
      have hlen : plusStepLen x y + 1 = plusStepLen (.d0 x) (.d0 y) := by simp only [plusStepLen]; omega
      rw [<- hlen]
      exact StepsN.succ hstep hrest
    | d1 y =>
      have hstep : Step R (.app .plus [(PosBin.d0 x).toTerm, (PosBin.d1 y).toTerm])
          (.app .d1 [.app .plus [x.toTerm, y.toTerm]]) :=
        mkRootStep rPlusD0D1 (fun i => if i = 0 then x.toTerm else y.toTerm)
          (hp _ (by simp [binPlusRules])) (by simp [PosBin.toTerm]) (by simp)
      have hrest := stepsN_step_ctx (Ctx.app BinSym.d1 [] .hole []) (ih y)
      have hlen : plusStepLen x y + 1 = plusStepLen (.d0 x) (.d1 y) := by simp only [plusStepLen]; omega
      rw [<- hlen]
      exact StepsN.succ hstep hrest
  | d1 x ih =>
    cases b with
    | one =>
      have hstep : Step R (.app .plus [(PosBin.d1 x).toTerm, PosBin.one.toTerm])
          (.app .d0 [.app .succ [x.toTerm]]) :=
        mkRootStep rPlusD1One (fun _ => x.toTerm) (hp _ (by simp [binPlusRules]))
          (by simp [PosBin.toTerm]) (by simp)
      have hrest := stepsN_step_ctx (Ctx.app BinSym.d0 [] .hole []) (bin_succ_steps hs x)
      have hlen : succStepLen x + 1 = plusStepLen (.d1 x) .one := by simp only [plusStepLen]; omega
      rw [<- hlen]
      exact StepsN.succ hstep hrest
    | d0 y =>
      have hstep : Step R (.app .plus [(PosBin.d1 x).toTerm, (PosBin.d0 y).toTerm])
          (.app .d1 [.app .plus [x.toTerm, y.toTerm]]) :=
        mkRootStep rPlusD1D0 (fun i => if i = 0 then x.toTerm else y.toTerm)
          (hp _ (by simp [binPlusRules])) (by simp [PosBin.toTerm]) (by simp)
      have hrest := stepsN_step_ctx (Ctx.app BinSym.d1 [] .hole []) (ih y)
      have hlen : plusStepLen x y + 1 = plusStepLen (.d1 x) (.d0 y) := by simp only [plusStepLen]; omega
      rw [<- hlen]
      exact StepsN.succ hstep hrest
    | d1 y =>
      have hstep : Step R (.app .plus [(PosBin.d1 x).toTerm, (PosBin.d1 y).toTerm])
          (.app .d0 [.app .succ [.app .plus [x.toTerm, y.toTerm]]]) :=
        mkRootStep rPlusD1D1 (fun i => if i = 0 then x.toTerm else y.toTerm)
          (hp _ (by simp [binPlusRules])) (by simp [PosBin.toTerm]) (by simp)
      have hr1 := stepsN_step_ctx
        (Ctx.app BinSym.d0 [] (Ctx.app BinSym.succ [] .hole []) []) (ih y)
      have hr2 := stepsN_step_ctx (Ctx.app BinSym.d0 [] .hole [])
        (bin_succ_steps hs (x.add y))
      have hcomb := StepsN.succ hstep (StepsN.trans hr1 hr2)
      have hlen : plusStepLen x y + succStepLen (x.add y) + 1 = plusStepLen (.d1 x) (.d1 y) := by
        simp only [plusStepLen]; omega
      rw [<- hlen]
      exact hcomb

/-- Exact reduction length of `mult(a, b)` in Binary System 1. -/
def mult1StepLen : PosBin -> PosBin -> Nat
  | .one, _ => 1
  | .d0 x, y => 1 + mult1StepLen x y
  | .d1 x, y => 1 + mult1StepLen x y + plusStepLen (.d0 (x.mul y)) y

/-- **Quadratic Binary System 1 Multiplication Bound:**
`mult1StepLen a b <= a.bitLen * (a.bitLen + 2 * b.bitLen + 1)` for all `a, b : PosBin`. -/
theorem mult1StepLen_quadratic (a b : PosBin) :
    mult1StepLen a b <= a.bitLen * (a.bitLen + 2 * b.bitLen + 1) := by
  induction a with
  | one =>
    simp only [mult1StepLen, PosBin.bitLen]
    omega
  | d0 x ih =>
    simp only [mult1StepLen, PosBin.bitLen]
    have hexp : (x.bitLen + 1) * (x.bitLen + 1 + 2 * b.bitLen + 1) =
        x.bitLen * (x.bitLen + 2 * b.bitLen + 1) + 2 * x.bitLen + 2 * b.bitLen + 2 := by
      have hinner : x.bitLen + 1 + 2 * b.bitLen + 1 = (x.bitLen + 2 * b.bitLen + 1) + 1 := by omega
      rw [hinner, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    omega
  | d1 x ih =>
    simp only [mult1StepLen, PosBin.bitLen]
    have hplus := (plusStepLen_le_linear (.d0 (x.mul b)) b).1
    have hmul := PosBin.bitLen_mul_le x b
    simp only [PosBin.bitLen] at hplus
    have hexp : (x.bitLen + 1) * (x.bitLen + 1 + 2 * b.bitLen + 1) =
        x.bitLen * (x.bitLen + 2 * b.bitLen + 1) + 2 * x.bitLen + 2 * b.bitLen + 2 := by
      have hinner : x.bitLen + 1 + 2 * b.bitLen + 1 = (x.bitLen + 2 * b.bitLen + 1) + 1 := by omega
      rw [hinner, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega
    omega

/-- Exact `mult1StepLen a b`-step derivation of `mult(a, b)` to `(a.mul b).toTerm` in
Binary System 1. -/
theorem binSys1_mult_steps (a b : PosBin) :
    HasNormalFormOfLen (Step binSys1TRS)
      (.app .mult [a.toTerm, b.toTerm]) (a.mul b).toTerm (mult1StepLen a b) := by
  have hs : forall rl, Membership.mem binSuccRules rl -> binSys1TRS rl := fun rl h => by
    unfold binSys1TRS trsOfList binSys1Rules
    rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inl h)
  have hp : forall rl, Membership.mem binPlusRules rl -> binSys1TRS rl := fun rl h => by
    unfold binSys1TRS trsOfList binSys1Rules
    rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inr h)
  have hm : forall rl, Membership.mem binMult1Rules rl -> binSys1TRS rl := fun rl h => by
    unfold binSys1TRS trsOfList binSys1Rules
    rw [List.mem_append]; exact Or.inr h
  refine And.intro ?_ (a.mul b).toTerm_isNormalForm_sys1
  induction a with
  | one =>
    refine StepsN.single (mkRootStep rMult1One (fun _ => b.toTerm)
      (hm _ (by simp [binMult1Rules])) (by simp [PosBin.toTerm]) (by simp [PosBin.mul]))
  | d0 x ih =>
    have hstep : Step binSys1TRS (.app .mult [(PosBin.d0 x).toTerm, b.toTerm])
        (.app .d0 [.app .mult [x.toTerm, b.toTerm]]) :=
      mkRootStep rMult1D0 (fun i => if i = 0 then x.toTerm else b.toTerm)
        (hm _ (by simp [binMult1Rules])) (by simp [PosBin.toTerm]) (by simp)
    have hrest := stepsN_step_ctx (Ctx.app BinSym.d0 [] .hole []) ih
    have hlen : mult1StepLen x b + 1 = mult1StepLen (.d0 x) b := by simp only [mult1StepLen]; omega
    rw [<- hlen]
    exact StepsN.succ hstep hrest
  | d1 x ih =>
    have hstep : Step binSys1TRS (.app .mult [(PosBin.d1 x).toTerm, b.toTerm])
        (.app .plus [.app .d0 [.app .mult [x.toTerm, b.toTerm]], b.toTerm]) :=
      mkRootStep rMult1D1 (fun i => if i = 0 then x.toTerm else b.toTerm)
        (hm _ (by simp [binMult1Rules])) (by simp [PosBin.toTerm]) (by simp)
    have hr1 := stepsN_step_ctx
      (Ctx.app BinSym.plus [] (Ctx.app BinSym.d0 [] .hole []) [b.toTerm]) ih
    have hr2 := bin_plus_steps hs hp (.d0 (x.mul b)) b
    have hcomb := StepsN.succ hstep (StepsN.trans hr1 hr2)
    have hlen : mult1StepLen x b + plusStepLen (.d0 (x.mul b)) b + 1 = mult1StepLen (.d1 x) b := by
      simp only [mult1StepLen]; omega
    rw [<- hlen]
    exact hcomb

/-- Exact reduction length of `mult(a, b)` in Binary System 2. -/
def mult2StepLen : PosBin -> PosBin -> Nat
  | .one, .one => 1
  | .d0 _, .one => 1
  | .d1 _, .one => 1
  | .one, .d0 _ => 1
  | .one, .d1 _ => 1
  | .d0 x, .d0 y => 1 + mult2StepLen x y
  | .d0 x, .d1 y => 1 + mult2StepLen x (.d1 y)
  | .d1 x, .d0 y => 1 + mult2StepLen (.d1 x) y
  | .d1 x, .d1 y => 1 + mult2StepLen x (.d1 y) + plusStepLen (.d0 (x.mul (.d1 y))) (.d1 y)
termination_by a b => a.bitLen + b.bitLen
decreasing_by
  all_goals simp only [PosBin.bitLen]; omega

/-- **Quadratic Binary System 2 Multiplication Bound:**
`mult2StepLen a b <= a.bitLen * (a.bitLen + 2 * b.bitLen + 1)` for all `a, b : PosBin`. -/
theorem mult2StepLen_quadratic (a b : PosBin) :
    mult2StepLen a b <= a.bitLen * (a.bitLen + 2 * b.bitLen + 1) := by
  have hstrong : forall n, forall x y : PosBin, x.bitLen + y.bitLen <= n ->
      mult2StepLen x y <= x.bitLen * (x.bitLen + 2 * y.bitLen + 1) := by
    intro n
    induction n with
    | zero => intro x y h; have := x.bitLen_pos; omega
    | succ n ih =>
      intro x y hxy
      cases x with
      | one =>
        cases y <;> (simp only [mult2StepLen, PosBin.bitLen]; omega)
      | d0 x' =>
        cases y with
        | one =>
          simp only [mult2StepLen, PosBin.bitLen]
          have h1 : 1 <= x'.bitLen + 1 := by omega
          have h2 : 1 <= x'.bitLen + 1 + 2 * 1 + 1 := by omega
          exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ h2)
        | d0 y' =>
          simp only [mult2StepLen, PosBin.bitLen] at hxy |-
          have hrec := ih x' y' (by omega)
          have h1 : x'.bitLen * (x'.bitLen + 2 * y'.bitLen + 1) <=
              x'.bitLen * (x'.bitLen + 1 + 2 * (y'.bitLen + 1) + 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have h2 : (x'.bitLen + 1) * (x'.bitLen + 1 + 2 * (y'.bitLen + 1) + 1) =
              x'.bitLen * (x'.bitLen + 1 + 2 * (y'.bitLen + 1) + 1) +
              (x'.bitLen + 1 + 2 * (y'.bitLen + 1) + 1) := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        | d1 y' =>
          simp only [mult2StepLen]
          have hrec := ih x' (.d1 y') (by simp only [PosBin.bitLen] at hxy |-; omega)
          simp only [PosBin.bitLen] at hrec |-
          have hexp : (x'.bitLen + 1) * (x'.bitLen + 1 + 2 * (y'.bitLen + 1) + 1) =
              x'.bitLen * (x'.bitLen + 2 * (y'.bitLen + 1) + 1) +
              2 * x'.bitLen + 2 * (y'.bitLen + 1) + 2 := by
            have hinner : x'.bitLen + 1 + 2 * (y'.bitLen + 1) + 1 =
                (x'.bitLen + 2 * (y'.bitLen + 1) + 1) + 1 := by omega
            rw [hinner, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
            omega
          omega
      | d1 x' =>
        cases y with
        | one =>
          simp only [mult2StepLen, PosBin.bitLen]
          have h1 : 1 <= x'.bitLen + 1 := by omega
          have h2 : 1 <= x'.bitLen + 1 + 2 * 1 + 1 := by omega
          exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ h2)
        | d0 y' =>
          simp only [mult2StepLen]
          have hrec := ih (.d1 x') y' (by simp only [PosBin.bitLen] at hxy |-; omega)
          simp only [PosBin.bitLen] at hrec |-
          have hexp : (x'.bitLen + 1) * (x'.bitLen + 1 + 2 * (y'.bitLen + 1) + 1) =
              (x'.bitLen + 1) * (x'.bitLen + 1 + 2 * y'.bitLen + 1) + 2 * (x'.bitLen + 1) := by
            have hinner : x'.bitLen + 1 + 2 * (y'.bitLen + 1) + 1 =
                (x'.bitLen + 1 + 2 * y'.bitLen + 1) + 2 := by omega
            rw [hinner, Nat.mul_add, Nat.mul_comm (x'.bitLen + 1) 2]
          omega
        | d1 y' =>
          simp only [mult2StepLen]
          have hrec := ih x' (.d1 y') (by simp only [PosBin.bitLen] at hxy |-; omega)
          have hplus := (plusStepLen_le_linear (.d0 (x'.mul (.d1 y'))) (.d1 y')).1
          have hmul := PosBin.bitLen_mul_le x' (.d1 y')
          simp only [PosBin.bitLen] at hrec hplus hmul |-
          have hexp : (x'.bitLen + 1) * (x'.bitLen + 1 + 2 * (y'.bitLen + 1) + 1) =
              x'.bitLen * (x'.bitLen + 2 * (y'.bitLen + 1) + 1) +
              2 * x'.bitLen + 2 * (y'.bitLen + 1) + 2 := by
            have hinner : x'.bitLen + 1 + 2 * (y'.bitLen + 1) + 1 =
                (x'.bitLen + 2 * (y'.bitLen + 1) + 1) + 1 := by omega
            rw [hinner, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
            omega
          omega
  exact hstrong (a.bitLen + b.bitLen) a b (Nat.le_refl _)

/-- Exact `mult2StepLen a b`-step derivation of `mult(a, b)` to `(a.mul b).toTerm` in
Binary System 2. -/
theorem binSys2_mult_steps (a b : PosBin) :
    HasNormalFormOfLen (Step binSys2TRS)
      (.app .mult [a.toTerm, b.toTerm]) (a.mul b).toTerm (mult2StepLen a b) := by
  have hs : forall rl, Membership.mem binSuccRules rl -> binSys2TRS rl := fun rl h => by
    unfold binSys2TRS trsOfList binSys2Rules
    rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inl h)
  have hp : forall rl, Membership.mem binPlusRules rl -> binSys2TRS rl := fun rl h => by
    unfold binSys2TRS trsOfList binSys2Rules
    rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inr h)
  have hm : forall rl, Membership.mem binMult2Rules rl -> binSys2TRS rl := fun rl h => by
    unfold binSys2TRS trsOfList binSys2Rules
    rw [List.mem_append]; exact Or.inr h
  refine And.intro ?_ (a.mul b).toTerm_isNormalForm_sys2
  have hstrong : forall n, forall x y : PosBin, x.bitLen + y.bitLen <= n ->
      StepsN (Step binSys2TRS) (mult2StepLen x y)
        (.app .mult [x.toTerm, y.toTerm]) (x.mul y).toTerm := by
    intro n
    induction n with
    | zero => intro x y h; have := x.bitLen_pos; omega
    | succ n ih =>
      intro x y hxy
      cases x with
      | one =>
        cases y with
        | one =>
          simp only [mult2StepLen]
          refine StepsN.single (mkRootStep rMult2OneOne Term.var
            (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp [PosBin.mul, PosBin.toTerm]))
        | d0 y' =>
          simp only [mult2StepLen]
          refine StepsN.single (mkRootStep rMult2OneD0 (fun _ => y'.toTerm)
            (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp [PosBin.mul, PosBin.toTerm]))
        | d1 y' =>
          simp only [mult2StepLen]
          refine StepsN.single (mkRootStep rMult2OneD1 (fun _ => y'.toTerm)
            (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp [PosBin.mul, PosBin.toTerm]))
      | d0 x' =>
        cases y with
        | one =>
          simp only [mult2StepLen]
          rw [PosBin.mul_one_right]
          refine StepsN.single (mkRootStep rMult2D0One (fun _ => x'.toTerm)
            (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp [PosBin.toTerm]))
        | d0 y' =>
          rw [PosBin.mul_d0_d0]
          have hstep : Step binSys2TRS (.app .mult [(PosBin.d0 x').toTerm, (PosBin.d0 y').toTerm])
              (.app .d0 [.app .d0 [.app .mult [x'.toTerm, y'.toTerm]]]) :=
            mkRootStep rMult2D0D0 (fun i => if i = 0 then x'.toTerm else y'.toTerm)
              (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp)
          have hrec := ih x' y' (by simp only [PosBin.bitLen] at hxy; omega)
          have hrest := stepsN_step_ctx
            (Ctx.app BinSym.d0 [] (Ctx.app BinSym.d0 [] .hole []) []) hrec
          have hlen : mult2StepLen x' y' + 1 = mult2StepLen (.d0 x') (.d0 y') := by
            simp only [mult2StepLen]; omega
          rw [<- hlen]
          exact StepsN.succ hstep hrest
        | d1 y' =>
          have hstep : Step binSys2TRS (.app .mult [(PosBin.d0 x').toTerm, (PosBin.d1 y').toTerm])
              (.app .d0 [.app .mult [x'.toTerm, (PosBin.d1 y').toTerm]]) :=
            mkRootStep rMult2D0D1 (fun i => if i = 0 then x'.toTerm else y'.toTerm)
              (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp [PosBin.toTerm])
          have hrec := ih x' (.d1 y') (by simp only [PosBin.bitLen] at hxy |-; omega)
          have hrest := stepsN_step_ctx (Ctx.app BinSym.d0 [] .hole []) hrec
          have hlen : mult2StepLen x' (.d1 y') + 1 = mult2StepLen (.d0 x') (.d1 y') := by
            simp only [mult2StepLen]; omega
          rw [<- hlen]
          exact StepsN.succ hstep hrest
      | d1 x' =>
        cases y with
        | one =>
          simp only [mult2StepLen]
          rw [PosBin.mul_one_right]
          refine StepsN.single (mkRootStep rMult2D1One (fun _ => x'.toTerm)
            (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp [PosBin.toTerm]))
        | d0 y' =>
          rw [PosBin.mul_d0_right]
          have hstep : Step binSys2TRS (.app .mult [(PosBin.d1 x').toTerm, (PosBin.d0 y').toTerm])
              (.app .d0 [.app .mult [(PosBin.d1 x').toTerm, y'.toTerm]]) :=
            mkRootStep rMult2D1D0 (fun i => if i = 0 then x'.toTerm else y'.toTerm)
              (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp [PosBin.toTerm])
          have hrec := ih (.d1 x') y' (by simp only [PosBin.bitLen] at hxy |-; omega)
          have hrest := stepsN_step_ctx (Ctx.app BinSym.d0 [] .hole []) hrec
          have hlen : mult2StepLen (.d1 x') y' + 1 = mult2StepLen (.d1 x') (.d0 y') := by
            simp only [mult2StepLen]; omega
          rw [<- hlen]
          exact StepsN.succ hstep hrest
        | d1 y' =>
          have hstep : Step binSys2TRS (.app .mult [(PosBin.d1 x').toTerm, (PosBin.d1 y').toTerm])
              (.app .plus [.app .d0 [.app .mult [x'.toTerm, (PosBin.d1 y').toTerm]],
                (PosBin.d1 y').toTerm]) :=
            mkRootStep rMult2D1D1 (fun i => if i = 0 then x'.toTerm else y'.toTerm)
              (hm _ (by simp [binMult2Rules])) (by simp [PosBin.toTerm]) (by simp [PosBin.toTerm])
          have hrec := ih x' (.d1 y') (by simp only [PosBin.bitLen] at hxy |-; omega)
          have hr1 := stepsN_step_ctx
            (Ctx.app BinSym.plus [] (Ctx.app BinSym.d0 [] .hole []) [(PosBin.d1 y').toTerm]) hrec
          have hr2 := bin_plus_steps hs hp (.d0 (x'.mul (.d1 y'))) (.d1 y')
          have hcomb := StepsN.succ hstep (StepsN.trans hr1 hr2)
          have hlen : mult2StepLen x' (.d1 y') + plusStepLen (.d0 (x'.mul (.d1 y'))) (.d1 y') + 1 =
              mult2StepLen (.d1 x') (.d1 y') := by
            simp only [mult2StepLen]; omega
          rw [<- hlen]
          exact hcomb
  exact hstrong (a.bitLen + b.bitLen) a b (Nat.le_refl _)

/-- **Binary System 1 Strategy-Independent Arithmetic Theorem (Zantema 2012, Section 3, p. 74):**
For all positive binary integers `a, b`, every reduction to normal form of `succ(a)`, `plus(a, b)`,
and `mult(a, b)` in Binary System 1 reaches the exact canonical binary result in exact lengths
`succStepLen a <= |a|`, `plusStepLen a b <= |a| + |b|`, and
`mult1StepLen a b <= |a| * (|a| + 2 * |b| + 1)`, independent of reduction strategy. -/
theorem binSys1_strategy_independent_all_ops (a b : PosBin) :
    (forall nf k, HasNormalFormOfLen (Step binSys1TRS) (.app .succ [a.toTerm]) nf k ->
      nf = a.succ.toTerm /\ k = succStepLen a /\ k <= a.bitLen) /\
    (forall nf k, HasNormalFormOfLen (Step binSys1TRS) (.app .plus [a.toTerm, b.toTerm]) nf k ->
      nf = (a.add b).toTerm /\ k = plusStepLen a b /\ k <= a.bitLen + b.bitLen) /\
    (forall nf k, HasNormalFormOfLen (Step binSys1TRS) (.app .mult [a.toTerm, b.toTerm]) nf k ->
      nf = (a.mul b).toTerm /\ k = mult1StepLen a b /\
        k <= a.bitLen * (a.bitLen + 2 * b.bitLen + 1)) := by
  have hs : forall rl, Membership.mem binSuccRules rl -> binSys1TRS rl := fun rl h => by
    unfold binSys1TRS trsOfList binSys1Rules
    rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inl h)
  have hp : forall rl, Membership.mem binPlusRules rl -> binSys1TRS rl := fun rl h => by
    unfold binSys1TRS trsOfList binSys1Rules
    rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inr h)
  have hbas_s : IsBasic binSys1TRS (.app .succ [a.toTerm]) := by
    refine And.intro ((isDefBool_eq_true_iff binSys1Rules .succ).mp (by decide)) ?_
    intro u hu; simp only [List.mem_singleton] at hu; rw [hu]; exact a.toTerm_noDefinedSym_sys1
  have hbas_p : IsBasic binSys1TRS (.app .plus [a.toTerm, b.toTerm]) := by
    refine And.intro ((isDefBool_eq_true_iff binSys1Rules .plus).mp (by decide)) ?_
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    cases hu with
    | inl h => rw [h]; exact a.toTerm_noDefinedSym_sys1
    | inr h => rw [h]; exact b.toTerm_noDefinedSym_sys1
  have hbas_m : IsBasic binSys1TRS (.app .mult [a.toTerm, b.toTerm]) := by
    refine And.intro ((isDefBool_eq_true_iff binSys1Rules .mult).mp (by decide)) ?_
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    cases hu with
    | inl h => rw [h]; exact a.toTerm_noDefinedSym_sys1
    | inr h => rw [h]; exact b.toTerm_noDefinedSym_sys1
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro nf k hnf
    have hres := (theorem3_strategy_independent_basic
      binSys1_theorem3_hypotheses.1 binSys1_theorem3_hypotheses.2 hbas_s).1
      nf a.succ.toTerm k (succStepLen a) hnf
      (And.intro (bin_succ_steps hs a) a.succ.toTerm_isNormalForm_sys1)
    exact And.intro hres.1 (And.intro hres.2 (by rw [hres.2]; exact succStepLen_le_bitLen a))
  . intro nf k hnf
    have hres := (theorem3_strategy_independent_basic
      binSys1_theorem3_hypotheses.1 binSys1_theorem3_hypotheses.2 hbas_p).1
      nf (a.add b).toTerm k (plusStepLen a b) hnf
      (And.intro (bin_plus_steps hs hp a b) (a.add b).toTerm_isNormalForm_sys1)
    exact And.intro hres.1 (And.intro hres.2 (by rw [hres.2]; exact (plusStepLen_le_linear a b).1))
  . intro nf k hnf
    have hres := (theorem3_strategy_independent_basic
      binSys1_theorem3_hypotheses.1 binSys1_theorem3_hypotheses.2 hbas_m).1
      nf (a.mul b).toTerm k (mult1StepLen a b) hnf (binSys1_mult_steps a b)
    exact And.intro hres.1 (And.intro hres.2 (by rw [hres.2]; exact mult1StepLen_quadratic a b))

/-- **Binary System 2 Strategy-Independent Arithmetic Theorem (Zantema 2012, Section 3, p. 75):**
For all positive binary integers `a, b`, every reduction to normal form of `succ(a)`, `plus(a, b)`,
and `mult(a, b)` in Binary System 2 reaches the exact canonical binary result in exact lengths
`succStepLen a <= |a|`, `plusStepLen a b <= |a| + |b|`, and
`mult2StepLen a b <= |a| * (|a| + 2 * |b| + 1)`, independent of reduction strategy. -/
theorem binSys2_strategy_independent_all_ops (a b : PosBin) :
    (forall nf k, HasNormalFormOfLen (Step binSys2TRS) (.app .succ [a.toTerm]) nf k ->
      nf = a.succ.toTerm /\ k = succStepLen a /\ k <= a.bitLen) /\
    (forall nf k, HasNormalFormOfLen (Step binSys2TRS) (.app .plus [a.toTerm, b.toTerm]) nf k ->
      nf = (a.add b).toTerm /\ k = plusStepLen a b /\ k <= a.bitLen + b.bitLen) /\
    (forall nf k, HasNormalFormOfLen (Step binSys2TRS) (.app .mult [a.toTerm, b.toTerm]) nf k ->
      nf = (a.mul b).toTerm /\ k = mult2StepLen a b /\
        k <= a.bitLen * (a.bitLen + 2 * b.bitLen + 1)) := by
  have hs : forall rl, Membership.mem binSuccRules rl -> binSys2TRS rl := fun rl h => by
    unfold binSys2TRS trsOfList binSys2Rules
    rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inl h)
  have hp : forall rl, Membership.mem binPlusRules rl -> binSys2TRS rl := fun rl h => by
    unfold binSys2TRS trsOfList binSys2Rules
    rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inr h)
  have hbas_s : IsBasic binSys2TRS (.app .succ [a.toTerm]) := by
    refine And.intro ((isDefBool_eq_true_iff binSys2Rules .succ).mp (by decide)) ?_
    intro u hu; simp only [List.mem_singleton] at hu; rw [hu]; exact a.toTerm_noDefinedSym_sys2
  have hbas_p : IsBasic binSys2TRS (.app .plus [a.toTerm, b.toTerm]) := by
    refine And.intro ((isDefBool_eq_true_iff binSys2Rules .plus).mp (by decide)) ?_
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    cases hu with
    | inl h => rw [h]; exact a.toTerm_noDefinedSym_sys2
    | inr h => rw [h]; exact b.toTerm_noDefinedSym_sys2
  have hbas_m : IsBasic binSys2TRS (.app .mult [a.toTerm, b.toTerm]) := by
    refine And.intro ((isDefBool_eq_true_iff binSys2Rules .mult).mp (by decide)) ?_
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    cases hu with
    | inl h => rw [h]; exact a.toTerm_noDefinedSym_sys2
    | inr h => rw [h]; exact b.toTerm_noDefinedSym_sys2
  refine And.intro ?_ (And.intro ?_ ?_)
  . intro nf k hnf
    have hres := (theorem3_strategy_independent_basic
      binSys2_theorem3_hypotheses.1 binSys2_theorem3_hypotheses.2 hbas_s).1
      nf a.succ.toTerm k (succStepLen a) hnf
      (And.intro (bin_succ_steps hs a) a.succ.toTerm_isNormalForm_sys2)
    exact And.intro hres.1 (And.intro hres.2 (by rw [hres.2]; exact succStepLen_le_bitLen a))
  . intro nf k hnf
    have hres := (theorem3_strategy_independent_basic
      binSys2_theorem3_hypotheses.1 binSys2_theorem3_hypotheses.2 hbas_p).1
      nf (a.add b).toTerm k (plusStepLen a b) hnf
      (And.intro (bin_plus_steps hs hp a b) (a.add b).toTerm_isNormalForm_sys2)
    exact And.intro hres.1 (And.intro hres.2 (by rw [hres.2]; exact (plusStepLen_le_linear a b).1))
  . intro nf k hnf
    have hres := (theorem3_strategy_independent_basic
      binSys2_theorem3_hypotheses.1 binSys2_theorem3_hypotheses.2 hbas_m).1
      nf (a.mul b).toTerm k (mult2StepLen a b) hnf (binSys2_mult_steps a b)
    exact And.intro hres.1 (And.intro hres.2 (by rw [hres.2]; exact mult2StepLen_quadratic a b))

/-! ## Section 4: `2^n * m` vs. `m * 2^n` Formulas and Binary Non-Basic Separations -/

/-- Exact `2^n * m` step count in Binary System 1: `mult1StepLen (2^n) m = n + 1` (independent of `m`). -/
theorem mult1StepLen_pow2_left (n : Nat) (m : PosBin) :
    mult1StepLen (PosBin.pow2 n) m = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [PosBin.pow2, mult1StepLen, ih]
    omega

/-- Exact `2^n * 2^k` step count in Binary System 2: `min n k + 1` (in particular `1` step at `k = 0`). -/
theorem mult2StepLen_pow2_pow2 (n k : Nat) :
    mult2StepLen (PosBin.pow2 n) (PosBin.pow2 k) = min n k + 1 := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp only [PosBin.pow2, mult2StepLen] <;> omega
  | succ n ih =>
    cases k with
    | zero => simp only [PosBin.pow2, mult2StepLen]; omega
    | succ k' =>
      simp only [PosBin.pow2, mult2StepLen, ih k']
      omega

/-- Exact `2^n * m` step count in Binary System 2 when `m` is not a power of 2 (`m.hasD1 = true`):
`mult2StepLen (2^n) m = n + 1`. -/
theorem mult2StepLen_pow2_left_nonPow2 (n : Nat) (m : PosBin) (hm : m.hasD1 = true) :
    mult2StepLen (PosBin.pow2 n) m = n + 1 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | one => cases hm
    | d0 _ => simp only [PosBin.pow2, mult2StepLen]
    | d1 _ => simp only [PosBin.pow2, mult2StepLen]
  | succ n ih =>
    cases m with
    | one => cases hm
    | d0 y =>
      simp only [PosBin.hasD1] at hm
      simp only [PosBin.pow2, mult2StepLen, ih y hm]
      omega
    | d1 y =>
      simp only [PosBin.pow2, mult2StepLen, ih (.d1 y) rfl]
      omega

/-- Exact `m * 2^n` step count in Binary System 2 when `m` is not a power of 2 (`m.hasD1 = true`):
`mult2StepLen m (2^n) = n + 1`. -/
theorem mult2StepLen_pow2_right_nonPow2 (n : Nat) (m : PosBin) (hm : m.hasD1 = true) :
    mult2StepLen m (PosBin.pow2 n) = n + 1 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | one => cases hm
    | d0 _ => simp only [PosBin.pow2, mult2StepLen]
    | d1 _ => simp only [PosBin.pow2, mult2StepLen]
  | succ n ih =>
    cases m with
    | one => cases hm
    | d0 y =>
      simp only [PosBin.hasD1] at hm
      simp only [PosBin.pow2, mult2StepLen, ih y hm]
      omega
    | d1 y =>
      simp only [PosBin.pow2, mult2StepLen, ih (.d1 y) rfl]
      omega

/-- **Exact Symmetric `O(n)` Multiplication by `2^n` in Binary System 2 (Zantema 2012, p. 75):**
For EVERY `n : Nat` and EVERY `m : PosBin`, both `2^n * m` and `m * 2^n` have identical
strategy-independent step counts `<= n + 1`, completely independent of `m`, whereas in
Binary System 1 `31 * 2^10` requires `49` steps (vs. `11` in System 2). -/
theorem binSys_pow2_symmetry_and_asymmetry :
    (forall n m, mult1StepLen (PosBin.pow2 n) m = n + 1) /\
    (forall n m,
      mult2StepLen (PosBin.pow2 n) m = mult2StepLen m (PosBin.pow2 n) /\
      mult2StepLen (PosBin.pow2 n) m <= n + 1 /\
      mult2StepLen m (PosBin.pow2 n) <= n + 1) /\
    mult1StepLen (.d1 (.d1 (.d1 (.d1 .one)))) (PosBin.pow2 10) = 49 /\
    mult2StepLen (.d1 (.d1 (.d1 (.d1 .one)))) (PosBin.pow2 10) = 11 /\
    (PosBin.d1 (.d1 (.d1 (.d1 .one)))).val = 31 := by
  refine And.intro mult1StepLen_pow2_left (And.intro ?_ (And.intro ?_ (And.intro ?_ rfl)))
  . intro n m
    cases h : m.hasD1 with
    | false =>
      cases (PosBin.hasD1_eq_false_iff m).mp h with
      | intro k hk =>
        rw [hk, mult2StepLen_pow2_pow2 n k, mult2StepLen_pow2_pow2 k n]
        omega
    | true =>
      rw [mult2StepLen_pow2_left_nonPow2 n m h, mult2StepLen_pow2_right_nonPow2 n m h]
      exact And.intro rfl (And.intro (Nat.le_refl _) (Nat.le_refl _))
  . decide
  . exact mult2StepLen_pow2_right_nonPow2 10 (.d1 (.d1 (.d1 (.d1 .one)))) rfl

/-- Helper: in Binary System 2, the only outgoing step from `mult(.1(1), plus(1, 1))` reduces
`plus(1, 1)` to `succ(1)`. -/
theorem binSys2_mult3_plus11_step1 {v : Term BinSym Nat}
    (h : Step binSys2TRS (.app .mult [.app .d1 [.app .one []],
      .app .plus [.app .one [], .app .one []]]) v) :
    v = .app .mult [.app .d1 [.app .one []], .app .succ [.app .one []]] := by
  let pat0 : Term BinSym Nat :=
    .app .mult [.app .d1 [.app .one []], .app .plus [.app .one [], .app .one []]]
  let patP : Term BinSym Nat := .app .plus [.app .one [], .app .one []]
  let rlP1 : Rule BinSym Nat := Rule.mk (.app .plus [.app .one [], .var 0]) (.app .succ [.var 0])
  have hclash0 : binSys2Rules.all (fun rl => patternsClash pat0 rl.lhs) = true := by decide
  have honlyP : binSys2Rules.all (fun rl => ruleBeq rl rlP1 || patternsClash patP rl.lhs) = true := by
    decide
  cases h with
  | intro rl h1 =>
    cases h1 with
    | intro c h1 =>
      cases h1 with
      | intro sigma h1 =>
        cases c with
        | hole =>
          simp only [Ctx.fill] at h1
          have hcl := List.all_eq_true.mp hclash0 rl h1.1
          have hneq := patternsClash_sound pat0 rl.lhs hcl Term.var sigma
          have hp0 : pat0.subst Term.var = pat0 := by simp [pat0]
          rw [hp0] at hneq
          exact False.elim (hneq h1.2.1)
        | app sym l c' r =>
          simp only [Ctx.fill] at h1
          have hinj := Term.app.inj h1.2.1
          have hsym : BinSym.mult = sym := hinj.1
          subst hsym
          cases l with
          | nil =>
            cases r with
            | nil =>
              have hlen := congrArg List.length hinj.2; simp at hlen
            | cons r0 rs =>
              cases rs with
              | nil =>
                have h3 : Term.app BinSym.d1 [.app .one []] = c'.fill (rl.lhs.subst sigma) :=
                  (List.cons.inj hinj.2).1
                have hstep3 : Step binSys2TRS (PosBin.d1 .one).toTerm (c'.fill (rl.rhs.subst sigma)) :=
                  Exists.intro rl (Exists.intro c' (Exists.intro sigma (And.intro h1.1 (And.intro h3 rfl))))
                exact False.elim ((PosBin.d1 .one).toTerm_isNormalForm_sys2 _ hstep3)
              | cons _ _ => have hlen := congrArg List.length hinj.2; simp at hlen
          | cons l0 ls =>
            cases ls with
            | nil =>
              cases r with
              | nil =>
                have hl0 : l0 = .app .d1 [.app .one []] := (List.cons.inj hinj.2).1.symm
                subst hl0
                have hpl : patP = c'.fill (rl.lhs.subst sigma) :=
                  (List.cons.inj (List.cons.inj hinj.2).2).1
                cases c' with
                | hole =>
                  simp only [Ctx.fill] at hpl
                  have ho := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp honlyP rl h1.1)
                  cases ho with
                  | inl hbeq =>
                    have hreq := eq_of_ruleBeq hbeq
                    subst hreq
                    simp only [patP, rlP1, Term.subst_app, Term.subst_var, List.map] at hpl h1
                    have ha2 : Term.app BinSym.one [] = sigma 0 :=
                      (List.cons.inj (List.cons.inj (Term.app.inj hpl).2).2).1
                    rw [h1.2.2, <- ha2]; rfl
                  | inr hcl =>
                    have hneq := patternsClash_sound patP rl.lhs hcl Term.var sigma
                    have hpp : patP.subst Term.var = patP := by simp [patP]
                    rw [hpp] at hneq
                    exact False.elim (hneq hpl)
                | app sym2 l2 c'' r2 =>
                  simp only [Ctx.fill] at hpl
                  have hi2 := Term.app.inj hpl
                  have hmem : Membership.mem
                      [Term.app BinSym.one [], Term.app BinSym.one []]
                      (c''.fill (rl.lhs.subst sigma)) := by rw [hi2.2]; simp
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
                  have hone : PosBin.one.toTerm = c''.fill (rl.lhs.subst sigma) := by
                    cases hmem with | inl he => exact he.symm | inr he => exact he.symm
                  exact False.elim (PosBin.one.toTerm_isNormalForm_sys2 _
                    (Exists.intro rl (Exists.intro c'' (Exists.intro sigma
                      (And.intro h1.1 (And.intro hone rfl))))))
              | cons _ _ => have hlen := congrArg List.length hinj.2; simp at hlen
            | cons _ _ => have hlen := congrArg List.length hinj.2; simp at hlen

/-- Helper: in Binary System 2, the only outgoing step from `mult(.1(1), succ(1))` reduces
`succ(1)` to `.0(1)`. -/
theorem binSys2_mult3_succ1_step2 {v : Term BinSym Nat}
    (h : Step binSys2TRS (.app .mult [.app .d1 [.app .one []],
      .app .succ [.app .one []]]) v) :
    v = .app .mult [.app .d1 [.app .one []], .app .d0 [.app .one []]] := by
  let pat0 : Term BinSym Nat :=
    .app .mult [.app .d1 [.app .one []], .app .succ [.app .one []]]
  let patS : Term BinSym Nat := .app .succ [.app .one []]
  let rlS1 : Rule BinSym Nat := Rule.mk (.app .succ [.app .one []]) (.app .d0 [.app .one []])
  have hclash0 : binSys2Rules.all (fun rl => patternsClash pat0 rl.lhs) = true := by decide
  have honlyS : binSys2Rules.all (fun rl => ruleBeq rl rlS1 || patternsClash patS rl.lhs) = true := by
    decide
  cases h with
  | intro rl h1 =>
    cases h1 with
    | intro c h1 =>
      cases h1 with
      | intro sigma h1 =>
        cases c with
        | hole =>
          simp only [Ctx.fill] at h1
          have hcl := List.all_eq_true.mp hclash0 rl h1.1
          have hneq := patternsClash_sound pat0 rl.lhs hcl Term.var sigma
          have hp0 : pat0.subst Term.var = pat0 := by simp [pat0]
          rw [hp0] at hneq
          exact False.elim (hneq h1.2.1)
        | app sym l c' r =>
          simp only [Ctx.fill] at h1
          have hinj := Term.app.inj h1.2.1
          have hsym : BinSym.mult = sym := hinj.1
          subst hsym
          cases l with
          | nil =>
            cases r with
            | nil => have hlen := congrArg List.length hinj.2; simp at hlen
            | cons r0 rs =>
              cases rs with
              | nil =>
                have h3 : Term.app BinSym.d1 [.app .one []] = c'.fill (rl.lhs.subst sigma) :=
                  (List.cons.inj hinj.2).1
                have hstep3 : Step binSys2TRS (PosBin.d1 .one).toTerm (c'.fill (rl.rhs.subst sigma)) :=
                  Exists.intro rl (Exists.intro c' (Exists.intro sigma (And.intro h1.1 (And.intro h3 rfl))))
                exact False.elim ((PosBin.d1 .one).toTerm_isNormalForm_sys2 _ hstep3)
              | cons _ _ => have hlen := congrArg List.length hinj.2; simp at hlen
          | cons l0 ls =>
            cases ls with
            | nil =>
              cases r with
              | nil =>
                have hl0 : l0 = .app .d1 [.app .one []] := (List.cons.inj hinj.2).1.symm
                subst hl0
                have hsc : patS = c'.fill (rl.lhs.subst sigma) :=
                  (List.cons.inj (List.cons.inj hinj.2).2).1
                cases c' with
                | hole =>
                  simp only [Ctx.fill] at hsc
                  have ho := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp honlyS rl h1.1)
                  cases ho with
                  | inl hbeq =>
                    have hreq := eq_of_ruleBeq hbeq
                    subst hreq
                    simp only [rlS1, Term.subst_app, List.map] at h1
                    exact h1.2.2
                  | inr hcl =>
                    have hneq := patternsClash_sound patS rl.lhs hcl Term.var sigma
                    have hps : patS.subst Term.var = patS := by simp [patS]
                    rw [hps] at hneq
                    exact False.elim (hneq hsc)
                | app sym2 l2 c'' r2 =>
                  simp only [Ctx.fill] at hsc
                  have hi2 := Term.app.inj hsc
                  have hmem : Membership.mem [Term.app BinSym.one []]
                      (c''.fill (rl.lhs.subst sigma)) := by rw [hi2.2]; simp
                  simp only [List.mem_singleton] at hmem
                  exact False.elim (PosBin.one.toTerm_isNormalForm_sys2 _
                    (Exists.intro rl (Exists.intro c'' (Exists.intro sigma
                      (And.intro h1.1 (And.intro hmem.symm rfl))))))
              | cons _ _ => have hlen := congrArg List.length hinj.2; simp at hlen
            | cons _ _ => have hlen := congrArg List.length hinj.2; simp at hlen

/-- **Binary Non-Basic Separation Witnesses (Zantema 2012, Section 3):**
1. For the non-basic term `t1 = mult(3, plus(1, 1))`, Binary System 1 admits normal-form
   reductions to `6 = .0(.1(1))` of BOTH length `6` and length `8` (violating
   `UniformReductionLength`), whereas Binary System 2 remains uniform on `t1` (every normal-form
   reduction reaches `6` in exact length `4` because arg2 must reduce to a constructor first).
2. For the non-basic term `t2 = mult(3, .1(plus(1, 1)))`, Binary System 2 admits normal-form
   reductions to `15 = .1(.1(.1(1)))` of BOTH length `7` and length `9` (violating
   `UniformReductionLength`). -/
theorem binary_nonbasic_separation_witnesses :
    let t1 : Term BinSym Nat :=
      .app .mult [.app .d1 [.app .one []], .app .plus [.app .one [], .app .one []]]
    let nf6 : Term BinSym Nat := (PosBin.d0 (.d1 .one)).toTerm
    let t2 : Term BinSym Nat :=
      .app .mult [.app .d1 [.app .one []], .app .d1 [.app .plus [.app .one [], .app .one []]]]
    let nf15 : Term BinSym Nat := (PosBin.d1 (.d1 (.d1 .one))).toTerm
    Not (IsBasic binSys1TRS t1) /\
      HasNormalFormOfLen (Step binSys1TRS) t1 nf6 6 /\
      HasNormalFormOfLen (Step binSys1TRS) t1 nf6 8 /\
      Not (UniformReductionLength (Step binSys1TRS) t1) /\
      Not (IsBasic binSys2TRS t1) /\
      (forall nf k, HasNormalFormOfLen (Step binSys2TRS) t1 nf k -> nf = nf6 /\ k = 4) /\
      UniformReductionLength (Step binSys2TRS) t1 /\
      Not (IsBasic binSys2TRS t2) /\
      HasNormalFormOfLen (Step binSys2TRS) t2 nf15 7 /\
      HasNormalFormOfLen (Step binSys2TRS) t2 nf15 9 /\
      Not (UniformReductionLength (Step binSys2TRS) t2) := by
  intro t1 nf6 t2 nf15
  have h1_s : forall rl, Membership.mem binSuccRules rl -> binSys1TRS rl := fun rl h => by
    unfold binSys1TRS trsOfList binSys1Rules
    rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inl h)
  have h1_p : forall rl, Membership.mem binPlusRules rl -> binSys1TRS rl := fun rl h => by
    unfold binSys1TRS trsOfList binSys1Rules
    rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inr h)
  have h1_m : forall rl, Membership.mem binMult1Rules rl -> binSys1TRS rl := fun rl h => by
    unfold binSys1TRS trsOfList binSys1Rules
    rw [List.mem_append]; exact Or.inr h
  have h2_s : forall rl, Membership.mem binSuccRules rl -> binSys2TRS rl := fun rl h => by
    unfold binSys2TRS trsOfList binSys2Rules
    rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inl h)
  have h2_p : forall rl, Membership.mem binPlusRules rl -> binSys2TRS rl := fun rl h => by
    unfold binSys2TRS trsOfList binSys2Rules
    rw [List.mem_append, List.mem_append]; exact Or.inl (Or.inr h)
  have h2_m : forall rl, Membership.mem binMult2Rules rl -> binSys2TRS rl := fun rl h => by
    unfold binSys2TRS trsOfList binSys2Rules
    rw [List.mem_append]; exact Or.inr h
  -- Non-basicness of `t1` and `t2`.
  have hnb1_1 : Not (IsBasic binSys1TRS t1) := fun hb =>
    hb.2 (.app .plus [.app .one [], .app .one []]) (by simp) .plus (Term.HasFun.root _)
      ((isDefBool_eq_true_iff binSys1Rules .plus).mp (by decide))
  have hnb1_2 : Not (IsBasic binSys2TRS t1) := fun hb =>
    hb.2 (.app .plus [.app .one [], .app .one []]) (by simp) .plus (Term.HasFun.root _)
      ((isDefBool_eq_true_iff binSys2Rules .plus).mp (by decide))
  have hnb2_2 : Not (IsBasic binSys2TRS t2) := fun hb =>
    hb.2 (.app .d1 [.app .plus [.app .one [], .app .one []]]) (by simp) .plus
      (Term.HasFun.arg (by simp) (Term.HasFun.root [.app .one [], .app .one []]))
      ((isDefBool_eq_true_iff binSys2Rules .plus).mp (by decide))
  -- Common `plus(1, 1) -> succ(1) -> .0(1)` steps in Sys 1 and Sys 2.
  have hp11_1 : Step binSys1TRS (.app .plus [.app .one [], .app .one []]) (.app .succ [.app .one []]) :=
    mkRootStep rPlusOneL (fun _ => .app .one []) (h1_p _ (by simp [binPlusRules])) (by simp) (by simp)
  have hs1_1 : Step binSys1TRS (.app .succ [.app .one []]) (.app .d0 [.app .one []]) :=
    mkRootStep rSuccOne Term.var (h1_s _ (by simp [binSuccRules])) (by simp) (by simp)
  have hp11_2 : Step binSys2TRS (.app .plus [.app .one [], .app .one []]) (.app .succ [.app .one []]) :=
    mkRootStep rPlusOneL (fun _ => .app .one []) (h2_p _ (by simp [binPlusRules])) (by simp) (by simp)
  have hs1_2 : Step binSys2TRS (.app .succ [.app .one []]) (.app .d0 [.app .one []]) :=
    mkRootStep rSuccOne Term.var (h2_s _ (by simp [binSuccRules])) (by simp) (by simp)
  -- System 1 length-6 path for `t1 = mult(3, plus(1, 1))`.
  have h1_len6 : HasNormalFormOfLen (Step binSys1TRS) t1 nf6 6 := by
    have ha1 := Step.ctx (Ctx.app BinSym.mult [.app .d1 [.app .one []]] .hole []) hp11_1
    have ha2 := Step.ctx (Ctx.app BinSym.mult [.app .d1 [.app .one []]] .hole []) hs1_1
    have ha3456 := (binSys1_mult_steps (.d1 .one) (.d0 .one)).1
    have hnf_eq : ((PosBin.d1 .one).mul (.d0 .one)).toTerm = nf6 := rfl
    have hlen_eq : mult1StepLen (.d1 .one) (.d0 .one) = 4 := by decide
    rw [hnf_eq, hlen_eq] at ha3456
    exact And.intro (StepsN.succ ha1 (StepsN.succ ha2 ha3456)) (PosBin.d0 (.d1 .one)).toTerm_isNormalForm_sys1
  -- System 1 length-8 path for `t1 = mult(3, plus(1, 1))`.
  have h1_len8 : HasNormalFormOfLen (Step binSys1TRS) t1 nf6 8 := by
    let p11 : Term BinSym Nat := .app .plus [.app .one [], .app .one []]
    have hb1 : Step binSys1TRS t1 (.app .plus [.app .d0 [.app .mult [.app .one [], p11]], p11]) :=
      mkRootStep rMult1D1 (fun i => if i = 0 then .app .one [] else p11)
        (h1_m _ (by simp [binMult1Rules])) (by dsimp only [t1, p11]; simp) (by simp)
    have hb2 : Step binSys1TRS (.app .plus [.app .d0 [.app .mult [.app .one [], p11]], p11])
        (.app .plus [.app .d0 [p11], p11]) :=
      Step.ctx (Ctx.app BinSym.plus [] (Ctx.app BinSym.d0 [] .hole []) [p11])
        (mkRootStep rMult1One (fun _ => p11) (h1_m _ (by simp [binMult1Rules]))
          (by dsimp only [p11]; simp) (by dsimp only [p11]; simp))
    have hb3 := Step.ctx (Ctx.app BinSym.plus [] (Ctx.app BinSym.d0 [] .hole []) [p11]) hp11_1
    have hb4 := Step.ctx (Ctx.app BinSym.plus [] (Ctx.app BinSym.d0 [] .hole []) [p11]) hs1_1
    have hb5 := Step.ctx (Ctx.app BinSym.plus [.app .d0 [.app .d0 [.app .one []]]] .hole []) hp11_1
    have hb6 := Step.ctx (Ctx.app BinSym.plus [.app .d0 [.app .d0 [.app .one []]]] .hole []) hs1_1
    have hb78 := bin_plus_steps h1_s h1_p (.d0 (.d0 .one)) (.d0 .one)
    have hnf_eq : ((PosBin.d0 (.d0 .one)).add (.d0 .one)).toTerm = nf6 := rfl
    have hlen_eq : plusStepLen (.d0 (.d0 .one)) (.d0 .one) = 2 := by decide
    rw [hnf_eq, hlen_eq] at hb78
    exact And.intro
      (StepsN.succ hb1 (StepsN.succ hb2 (StepsN.succ hb3 (StepsN.succ hb4
        (StepsN.succ hb5 (StepsN.succ hb6 hb78))))))
      (PosBin.d0 (.d1 .one)).toTerm_isNormalForm_sys1
  have h1_notunif : Not (UniformReductionLength (Step binSys1TRS) t1) := by
    intro hu; have h := hu _ _ 6 8 h1_len6 h1_len8; omega
  -- System 2 uniformity of length 4 on `t1 = mult(3, plus(1, 1))`.
  have h2_t1_all : forall nf k, HasNormalFormOfLen (Step binSys2TRS) t1 nf k -> nf = nf6 /\ k = 4 := by
    intro nf k hnf
    cases hnf.1 with
    | zero =>
      exact False.elim (hnf.2 _ (Step.ctx (Ctx.app BinSym.mult [.app .d1 [.app .one []]] .hole []) hp11_2))
    | succ hs1 hrest1 =>
      have hu1 := binSys2_mult3_plus11_step1 hs1
      subst hu1
      cases hrest1 with
      | zero =>
        exact False.elim (hnf.2 _ (Step.ctx (Ctx.app BinSym.mult [.app .d1 [.app .one []]] .hole []) hs1_2))
      | succ hs2 hrest2 =>
        have hu2 := binSys2_mult3_succ1_step2 hs2
        subst hu2
        have hres := (binSys2_strategy_independent_all_ops (.d1 .one) (.d0 .one)).2.2 nf _
          (And.intro hrest2 hnf.2)
        have hnf_eq : ((PosBin.d1 .one).mul (.d0 .one)).toTerm = nf6 := rfl
        have hlen_eq : mult2StepLen (.d1 .one) (.d0 .one) = 2 :=
          mult2StepLen_pow2_right_nonPow2 1 (.d1 .one) rfl
        rw [hnf_eq] at hres
        rw [hlen_eq] at hres
        exact And.intro hres.1 (by omega)
  have h2_t1_unif : UniformReductionLength (Step binSys2TRS) t1 := by
    intro y1 y2 m n h1 h2
    rw [(h2_t1_all y1 m h1).2, (h2_t1_all y2 n h2).2]
  -- System 2 length-7 path for `t2 = mult(3, .1(plus(1, 1)))`.
  have h2_len7 : HasNormalFormOfLen (Step binSys2TRS) t2 nf15 7 := by
    have hc1 := Step.ctx
      (Ctx.app BinSym.mult [.app .d1 [.app .one []]] (Ctx.app BinSym.d1 [] .hole []) []) hp11_2
    have hc2 := Step.ctx
      (Ctx.app BinSym.mult [.app .d1 [.app .one []]] (Ctx.app BinSym.d1 [] .hole []) []) hs1_2
    have hc3to7 := (binSys2_mult_steps (.d1 .one) (.d1 (.d0 .one))).1
    have hnf_eq : ((PosBin.d1 .one).mul (.d1 (.d0 .one))).toTerm = nf15 := rfl
    have hlen_eq : mult2StepLen (.d1 .one) (.d1 (.d0 .one)) = 5 := by
      simp [mult2StepLen, plusStepLen, PosBin.mul]
    rw [hnf_eq, hlen_eq] at hc3to7
    exact And.intro (StepsN.succ hc1 (StepsN.succ hc2 hc3to7))
      (PosBin.d1 (.d1 (.d1 .one))).toTerm_isNormalForm_sys2
  -- System 2 length-9 path for `t2 = mult(3, .1(plus(1, 1)))`.
  have h2_len9 : HasNormalFormOfLen (Step binSys2TRS) t2 nf15 9 := by
    let p11 : Term BinSym Nat := .app .plus [.app .one [], .app .one []]
    let d1p : Term BinSym Nat := .app .d1 [p11]
    have hd1 : Step binSys2TRS t2 (.app .plus [.app .d0 [.app .mult [.app .one [], d1p]], d1p]) :=
      mkRootStep rMult2D1D1 (fun i => if i = 0 then .app .one [] else p11)
        (h2_m _ (by simp [binMult2Rules])) (by dsimp only [t2, p11]; simp) (by dsimp only [d1p]; simp)
    have hd2 : Step binSys2TRS (.app .plus [.app .d0 [.app .mult [.app .one [], d1p]], d1p])
        (.app .plus [.app .d0 [d1p], d1p]) :=
      Step.ctx (Ctx.app BinSym.plus [] (Ctx.app BinSym.d0 [] .hole []) [d1p])
        (mkRootStep rMult2OneD1 (fun _ => p11) (h2_m _ (by simp [binMult2Rules]))
          (by dsimp only [d1p]; simp) (by dsimp only [d1p]; simp))
    have hd3 := Step.ctx
      (Ctx.app BinSym.plus [] (Ctx.app BinSym.d0 [] (Ctx.app BinSym.d1 [] .hole []) []) [d1p]) hp11_2
    have hd4 := Step.ctx
      (Ctx.app BinSym.plus [] (Ctx.app BinSym.d0 [] (Ctx.app BinSym.d1 [] .hole []) []) [d1p]) hs1_2
    have hd5 := Step.ctx
      (Ctx.app BinSym.plus [.app .d0 [.app .d1 [.app .d0 [.app .one []]]]]
        (Ctx.app BinSym.d1 [] .hole []) []) hp11_2
    have hd6 := Step.ctx
      (Ctx.app BinSym.plus [.app .d0 [.app .d1 [.app .d0 [.app .one []]]]]
        (Ctx.app BinSym.d1 [] .hole []) []) hs1_2
    have hd789 := bin_plus_steps h2_s h2_p (.d0 (.d1 (.d0 .one))) (.d1 (.d0 .one))
    have hnf_eq : ((PosBin.d0 (.d1 (.d0 .one))).add (.d1 (.d0 .one))).toTerm = nf15 := rfl
    have hlen_eq : plusStepLen (.d0 (.d1 (.d0 .one))) (.d1 (.d0 .one)) = 3 := by decide
    rw [hnf_eq, hlen_eq] at hd789
    exact And.intro
      (StepsN.succ hd1 (StepsN.succ hd2 (StepsN.succ hd3 (StepsN.succ hd4
        (StepsN.succ hd5 (StepsN.succ hd6 hd789))))))
      (PosBin.d1 (.d1 (.d1 .one))).toTerm_isNormalForm_sys2
  have h2_notunif : Not (UniformReductionLength (Step binSys2TRS) t2) := by
    intro hu; have h := hu _ _ 7 9 h2_len7 h2_len9; omega
  exact And.intro hnb1_1 (And.intro h1_len6 (And.intro h1_len8 (And.intro h1_notunif
    (And.intro hnb1_2 (And.intro h2_t1_all (And.intro h2_t1_unif
      (And.intro hnb2_2 (And.intro h2_len7 (And.intro h2_len9 h2_notunif)))))))))

end PNP.Zantema12BinaryArithmeticTheorem
