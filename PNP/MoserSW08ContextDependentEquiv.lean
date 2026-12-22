/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Huet80AbstractRewritingCore
import PNP.SaitoHirokawa24TermsAndSemLabCore
import PNP.MoserSW08MatrixAndTMICore

/-!
# Context Dependent Interpretations and 2D Matrix Equivalence

This module formalizes Section 4 and the Conclusion correspondence diagram of Georg Moser,
Andreas Schnabl, and Johannes Waldmann, *"Complexity Analysis of Term Rewriting Based on Matrix
and Context Dependent Interpretations"*, FSTTCS 2008, LIPIcs Vol. 2, pp. 304-315
(`doi:10.4230/LIPIcs.FSTTCS.2008.1762`), using pure Lean 4 Core with zero external library
dependencies.

## Contents

1. **Exact Non-Negative and Positive Rationals (`NonnegRat`, `QNN`, `QPos`):**
   - Pure-core fraction pairs and quotient `QNN` with subtype `QPos` of strictly positive
     rationals, replacing the real carrier `(R_{0+}, R_+)` with exact rational arithmetic.
   - Strict `Delta`-order `deltaGt`, linear form `qLin a b Delta = a + b * Delta`, exact
     inequality characterization `qLin_le_iff` and `qLin_deltaGt_iff`, and the rational
     cancellation step `qLin_delta2_step`.
2. **Context Dependent Algebras, Definition 9, Lemma 10, and Negative Controls:**
   - Context dependent `F`-algebras (`CDA`), recursive term evaluation `evalCDA`, list-context
     `Delta`-monotonicity `CDA.IsDeltaMonotone`, full compatibility `CDA.Compatible`, and
     linear-assignment compatibility `CDA.LinearCompatible`.
   - `Delta^2`-interpretations (`Delta2Interp`) with both denominator positivity
     (`a > 0 \/ b > 0`) and numerator positivity (`c > 0 \/ d > 0`), monotonicity guard
     `HasMonoGuard` (`1 <= d`), `Delta`-linear and `Delta`-restricted subclasses, and
     **Lemma 10** (`lemma10_delta2_monotone`).
   - Formal negative controls showing necessity of numerator positivity, necessity of `d >= 1`
     for Lemma 10, and necessity of `d >= 1` for Theorem 16.
3. **Correspondence, Lemma 14, Repaired Theorem 16, Corollary 17, Examples 15/18/20, Lemma 21,
   and Theorem 22:**
   - Per-variable assignment correspondence (Definition 13) and linear `Delta`-assignments
     (Definition 19), plus a counterexample showing that a single variable-independent `(a, b)`
     breaks Theorem 22 soundness.
   - Exact bijection between guarded `Delta^2`-interpretations and no-zero-column 2D matrix
     interpretations (`Delta2Interp.toMatrixInterp`, `matrixInterp2_toDelta2`), equivalence
     `deltaRestricted_iff_tmi2` between `Delta`-restricted interpretations and 2D TMIs, and a
     non-triangular `Delta^2`-interpretation witness.
   - Full inductive proof of **Lemma 14** (`lemma14_delta2_matrix_eval`, `lemma14_iff`),
     **Example 15** (`ex15_corresponds`), repaired **Theorem 16**
     (`theorem16_delta2_implies_matrix2_compat`), **Corollary 17** with exact quadratic and
     exponential tightness witnesses, **Example 18** (`5/6 < 1` refutation), **Example 20**,
     **Lemma 21** (`lemma21_ground_subst_linear`), and **Theorem 22** with a zero-column
     necessity witness.
-/

namespace PNP.MoserSW08ContextDependentEquiv

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore
open PNP.MoserSW08MatrixAndTMICore

/-! ## Section 1: Pure-Core Non-Negative and Positive Rationals -/

/-- Representative fraction `num / den` for a non-negative rational number (`den > 0`). -/
structure NonnegRat where
  -- Numerator in `Nat`.
  num : Nat
  -- Denominator in `Nat`.
  den : Nat
  -- Strict positivity of the denominator.
  den_pos : 0 < den

/-- Cross-multiplication equivalence of non-negative rational representatives. -/
def NonnegRat.equiv (p q : NonnegRat) : Prop := p.num * q.den = q.num * p.den

/-- Reflexivity of `NonnegRat.equiv`. -/
theorem NonnegRat.equiv_refl (p : NonnegRat) : NonnegRat.equiv p p := rfl

/-- Symmetry of `NonnegRat.equiv`. -/
theorem NonnegRat.equiv_symm {p q : NonnegRat} (h : NonnegRat.equiv p q) :
    NonnegRat.equiv q p := h.symm

/-- Transitivity of `NonnegRat.equiv`. -/
theorem NonnegRat.equiv_trans {p q r : NonnegRat}
    (hpq : NonnegRat.equiv p q) (hqr : NonnegRat.equiv q r) : NonnegRat.equiv p r := by
  unfold NonnegRat.equiv at hpq hqr |-
  apply Nat.eq_of_mul_eq_mul_right q.den_pos
  calc p.num * r.den * q.den = p.num * q.den * r.den := by ac_rfl
    _ = q.num * p.den * r.den := by rw [hpq]
    _ = q.num * r.den * p.den := by ac_rfl
    _ = r.num * q.den * p.den := by rw [hqr]
    _ = r.num * p.den * q.den := by ac_rfl

/-- Equivalence instance on `NonnegRat`. -/
def nonnegRatSetoid : Setoid NonnegRat where
  r := NonnegRat.equiv
  iseqv := Equivalence.mk NonnegRat.equiv_refl NonnegRat.equiv_symm NonnegRat.equiv_trans

/-- Addition of representative non-negative fractions. -/
def NonnegRat.add (p q : NonnegRat) : NonnegRat where
  num := p.num * q.den + q.num * p.den
  den := p.den * q.den
  den_pos := Nat.mul_pos p.den_pos q.den_pos

/-- Multiplication of representative non-negative fractions. -/
def NonnegRat.mul (p q : NonnegRat) : NonnegRat where
  num := p.num * q.num
  den := p.den * q.den
  den_pos := Nat.mul_pos p.den_pos q.den_pos

/-- Totalized multiplicative inverse on `NonnegRat` (mapping zero to zero). -/
def NonnegRat.inv (p : NonnegRat) : NonnegRat :=
  match p.num with
  | 0 => NonnegRat.mk 0 1 Nat.zero_lt_one
  | k + 1 => NonnegRat.mk p.den (k + 1) (Nat.succ_pos k)

/-- Weak order `p <= q` on representative non-negative fractions. -/
def NonnegRat.le (p q : NonnegRat) : Prop := p.num * q.den <= q.num * p.den

/-- Strict positivity `0 < p` on representative non-negative fractions. -/
def NonnegRat.pos (p : NonnegRat) : Prop := 0 < p.num

/-- Well-definedness of `NonnegRat.add` under `NonnegRat.equiv`. -/
theorem NonnegRat.add_congr {p1 p2 q1 q2 : NonnegRat}
    (hp : NonnegRat.equiv p1 p2) (hq : NonnegRat.equiv q1 q2) :
    NonnegRat.equiv (NonnegRat.add p1 q1) (NonnegRat.add p2 q2) := by
  unfold NonnegRat.equiv at hp hq |-
  unfold NonnegRat.add
  simp only [Nat.add_mul]
  have h1 : p1.num * q1.den * (p2.den * q2.den) = p2.num * q2.den * (p1.den * q1.den) := by
    calc p1.num * q1.den * (p2.den * q2.den) = (p1.num * p2.den) * (q1.den * q2.den) := by ac_rfl
      _ = (p2.num * p1.den) * (q1.den * q2.den) := by rw [hp]
      _ = p2.num * q2.den * (p1.den * q1.den) := by ac_rfl
  have h2 : q1.num * p1.den * (p2.den * q2.den) = q2.num * p2.den * (p1.den * q1.den) := by
    calc q1.num * p1.den * (p2.den * q2.den) = (q1.num * q2.den) * (p1.den * p2.den) := by ac_rfl
      _ = (q2.num * q1.den) * (p1.den * p2.den) := by rw [hq]
      _ = q2.num * p2.den * (p1.den * q1.den) := by ac_rfl
  rw [h1, h2]

/-- Well-definedness of `NonnegRat.mul` under `NonnegRat.equiv`. -/
theorem NonnegRat.mul_congr {p1 p2 q1 q2 : NonnegRat}
    (hp : NonnegRat.equiv p1 p2) (hq : NonnegRat.equiv q1 q2) :
    NonnegRat.equiv (NonnegRat.mul p1 q1) (NonnegRat.mul p2 q2) := by
  unfold NonnegRat.equiv at hp hq |-
  unfold NonnegRat.mul
  calc p1.num * q1.num * (p2.den * q2.den) = (p1.num * p2.den) * (q1.num * q2.den) := by ac_rfl
    _ = (p2.num * p1.den) * (q2.num * q1.den) := by rw [hp, hq]
    _ = p2.num * q2.num * (p1.den * q1.den) := by ac_rfl

/-- Well-definedness of `NonnegRat.pos` under `NonnegRat.equiv`. -/
theorem NonnegRat.pos_congr {p q : NonnegRat} (hpq : NonnegRat.equiv p q) :
    NonnegRat.pos p <-> NonnegRat.pos q := by
  unfold NonnegRat.equiv at hpq
  unfold NonnegRat.pos
  constructor
  . intro hp
    have hmul : 0 < q.num * p.den := by rw [<- hpq]; exact Nat.mul_pos hp q.den_pos
    cases Nat.eq_zero_or_pos q.num with
    | inl hz => rw [hz, Nat.zero_mul] at hmul; exact absurd hmul (Nat.lt_irrefl 0)
    | inr hpos => exact hpos
  . intro hq
    have hmul : 0 < p.num * q.den := by rw [hpq]; exact Nat.mul_pos hq p.den_pos
    cases Nat.eq_zero_or_pos p.num with
    | inl hz => rw [hz, Nat.zero_mul] at hmul; exact absurd hmul (Nat.lt_irrefl 0)
    | inr hpos => exact hpos

/-- Well-definedness of `NonnegRat.inv` under `NonnegRat.equiv`. -/
theorem NonnegRat.inv_congr {p q : NonnegRat} (hpq : NonnegRat.equiv p q) :
    NonnegRat.equiv (NonnegRat.inv p) (NonnegRat.inv q) := by
  unfold NonnegRat.inv
  cases hp : p.num with
  | zero =>
    cases hq : q.num with
    | zero => rfl
    | succ k =>
      have hbad : 0 = (k + 1) * p.den := by
        have h := hpq; unfold NonnegRat.equiv at h; rw [hp, hq, Nat.zero_mul] at h; exact h
      have hpos : 0 < (k + 1) * p.den := Nat.mul_pos (Nat.succ_pos k) p.den_pos
      rw [<- hbad] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
  | succ j =>
    cases hq : q.num with
    | zero =>
      have hbad : (j + 1) * q.den = 0 := by
        have h := hpq; unfold NonnegRat.equiv at h; rw [hp, hq, Nat.zero_mul] at h; exact h
      have hpos : 0 < (j + 1) * q.den := Nat.mul_pos (Nat.succ_pos j) q.den_pos
      rw [hbad] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
    | succ k =>
      unfold NonnegRat.equiv at hpq |-
      simp only [hp, hq] at hpq
      simp only [Nat.mul_comm p.den (k + 1), Nat.mul_comm q.den (j + 1)]
      exact hpq.symm

/-- Well-definedness of `NonnegRat.le` under `NonnegRat.equiv`. -/
theorem NonnegRat.le_congr_aux {p1 p2 q1 q2 : NonnegRat}
    (hp : NonnegRat.equiv p1 p2) (hq : NonnegRat.equiv q1 q2)
    (hle : NonnegRat.le p1 q1) : NonnegRat.le p2 q2 := by
  unfold NonnegRat.equiv at hp hq
  unfold NonnegRat.le at hle |-
  have hpos : 0 < p1.den * q1.den := Nat.mul_pos p1.den_pos q1.den_pos
  have hscaled : p2.num * q2.den * (p1.den * q1.den) <= q2.num * p2.den * (p1.den * q1.den) := by
    calc p2.num * q2.den * (p1.den * q1.den) = (p2.num * p1.den) * (q1.den * q2.den) := by ac_rfl
      _ = (p1.num * p2.den) * (q1.den * q2.den) := by rw [<- hp]
      _ = (p1.num * q1.den) * (p2.den * q2.den) := by ac_rfl
      _ <= (q1.num * p1.den) * (p2.den * q2.den) := Nat.mul_le_mul_right _ hle
      _ = (q1.num * q2.den) * (p1.den * p2.den) := by ac_rfl
      _ = (q2.num * q1.den) * (p1.den * p2.den) := by rw [hq]
      _ = q2.num * p2.den * (p1.den * q1.den) := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hscaled hpos

/-- Quotient type `QNN` of exact non-negative rationals. -/
abbrev QNN : Type := Quotient nonnegRatSetoid

/-- Construct a non-negative rational from numerator and positive denominator. -/
def QNN.mk (n d : Nat) (hd : 0 < d) : QNN :=
  Quotient.mk nonnegRatSetoid (NonnegRat.mk n d hd)

/-- Embed a natural number into `QNN`. -/
def QNN.ofNat (n : Nat) : QNN := QNN.mk n 1 Nat.zero_lt_one

/-- Binary lift helper on `QNN` using nested `Quotient.liftOn`. -/
def QNN.lift2.{u} {B : Sort u} (f : NonnegRat -> NonnegRat -> B)
    (hc : forall p1 p2 q1 q2, NonnegRat.equiv p1 p2 -> NonnegRat.equiv q1 q2 -> f p1 q1 = f p2 q2)
    (x y : QNN) : B :=
  Quotient.liftOn x (fun p => Quotient.liftOn y (f p) (fun _ _ hq => hc p p _ _ rfl hq))
    (fun p1 p2 hp => Quotient.inductionOn y (fun q => hc p1 p2 q q hp rfl))

/-- Addition on `QNN`. -/
def QNN.add (x y : QNN) : QNN :=
  QNN.lift2 (fun p q => Quotient.mk nonnegRatSetoid (NonnegRat.add p q))
    (fun _ _ _ _ hp hq => Quotient.sound (NonnegRat.add_congr hp hq)) x y

/-- Multiplication on `QNN`. -/
def QNN.mul (x y : QNN) : QNN :=
  QNN.lift2 (fun p q => Quotient.mk nonnegRatSetoid (NonnegRat.mul p q))
    (fun _ _ _ _ hp hq => Quotient.sound (NonnegRat.mul_congr hp hq)) x y

/-- Multiplicative inverse on `QNN` (sending `0` to `0`). -/
def QNN.inv (x : QNN) : QNN :=
  Quotient.liftOn x (fun p => Quotient.mk nonnegRatSetoid (NonnegRat.inv p))
    (fun _ _ hp => Quotient.sound (NonnegRat.inv_congr hp))

/-- Division `x / y := x * y^{-1}` on `QNN`. -/
def QNN.div (x y : QNN) : QNN := QNN.mul x (QNN.inv y)

/-- Weak order `x <= y` on `QNN`. -/
def QNN.le (x y : QNN) : Prop :=
  QNN.lift2 NonnegRat.le (fun _ _ _ _ hp hq =>
    propext (Iff.intro (NonnegRat.le_congr_aux hp hq)
      (NonnegRat.le_congr_aux (NonnegRat.equiv_symm hp) (NonnegRat.equiv_symm hq)))) x y

/-- Strict positivity `0 < x` on `QNN`. -/
def QNN.pos (x : QNN) : Prop :=
  Quotient.liftOn x NonnegRat.pos (fun _ _ hp => propext (NonnegRat.pos_congr hp))

/-- Subtype `QPos` of strictly positive rationals. -/
abbrev QPos : Type := { q : QNN // QNN.pos q }

/-- Equality criterion for `QNN.mk`. -/
theorem QNN.mk_eq_iff {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    QNN.mk a b hb = QNN.mk c d hd <-> a * d = c * b :=
  Iff.intro (fun h => Quotient.exact h) (fun h => Quotient.sound h)

/-- Weak order criterion for `QNN.mk`. -/
theorem QNN.mk_le_iff {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    QNN.le (QNN.mk a b hb) (QNN.mk c d hd) <-> a * d <= c * b := Iff.rfl

/-- Positivity criterion for `QNN.mk`. -/
theorem QNN.mk_pos_iff {a b : Nat} (hb : 0 < b) : QNN.pos (QNN.mk a b hb) <-> 0 < a := Iff.rfl

/-- Positivity of `QNN.ofNat n` iff `0 < n`. -/
theorem QNN.ofNat_pos_iff (n : Nat) : QNN.pos (QNN.ofNat n) <-> 0 < n := Iff.rfl

/-- Commutativity of `QNN.add`. -/
theorem QNN.add_comm (x y : QNN) : QNN.add x y = QNN.add y x := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  apply Quotient.sound
  change (p.num * q.den + q.num * p.den) * (q.den * p.den) =
    (q.num * p.den + p.num * q.den) * (p.den * q.den)
  rw [Nat.add_comm (p.num * q.den), Nat.mul_comm p.den q.den]

/-- Associativity of `QNN.add`. -/
theorem QNN.add_assoc (x y z : QNN) : QNN.add (QNN.add x y) z = QNN.add x (QNN.add y z) := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  induction z using Quotient.ind with | _ r =>
  apply Quotient.sound
  change ((p.num * q.den + q.num * p.den) * r.den + r.num * (p.den * q.den)) *
      (p.den * (q.den * r.den)) =
    (p.num * (q.den * r.den) + (q.num * r.den + r.num * q.den) * p.den) *
      (p.den * q.den * r.den)
  simp only [Nat.add_mul]
  have h1 : p.num * q.den * r.den * (p.den * (q.den * r.den)) =
      p.num * (q.den * r.den) * (p.den * q.den * r.den) := by ac_rfl
  have h2 : q.num * p.den * r.den * (p.den * (q.den * r.den)) =
      q.num * r.den * p.den * (p.den * q.den * r.den) := by ac_rfl
  have h3 : r.num * (p.den * q.den) * (p.den * (q.den * r.den)) =
      r.num * q.den * p.den * (p.den * q.den * r.den) := by ac_rfl
  rw [h1, h2, h3]; omega

/-- Right additive identity for `QNN.add`. -/
theorem QNN.add_zero (x : QNN) : QNN.add x (QNN.ofNat 0) = x :=
  Quotient.inductionOn x (fun p => Quotient.sound (by
    change (p.num * 1 + 0 * p.den) * p.den = p.num * (p.den * 1); simp))

/-- Left additive identity for `QNN.add`. -/
theorem QNN.zero_add (x : QNN) : QNN.add (QNN.ofNat 0) x = x := by
  rw [QNN.add_comm, QNN.add_zero]

/-- Commutativity of `QNN.mul`. -/
theorem QNN.mul_comm (x y : QNN) : QNN.mul x y = QNN.mul y x := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  apply Quotient.sound
  change p.num * q.num * (q.den * p.den) = q.num * p.num * (p.den * q.den); ac_rfl

/-- Associativity of `QNN.mul`. -/
theorem QNN.mul_assoc (x y z : QNN) : QNN.mul (QNN.mul x y) z = QNN.mul x (QNN.mul y z) := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  induction z using Quotient.ind with | _ r =>
  apply Quotient.sound
  change p.num * q.num * r.num * (p.den * (q.den * r.den)) =
    p.num * (q.num * r.num) * (p.den * q.den * r.den); ac_rfl

/-- Right multiplicative identity for `QNN.mul`. -/
theorem QNN.mul_one (x : QNN) : QNN.mul x (QNN.ofNat 1) = x :=
  Quotient.inductionOn x (fun p => Quotient.sound (by
    change p.num * 1 * p.den = p.num * (p.den * 1); simp))

/-- Left multiplicative identity for `QNN.mul`. -/
theorem QNN.one_mul (x : QNN) : QNN.mul (QNN.ofNat 1) x = x := by
  rw [QNN.mul_comm, QNN.mul_one]

/-- Right annihilation by zero for `QNN.mul`. -/
theorem QNN.mul_zero (x : QNN) : QNN.mul x (QNN.ofNat 0) = QNN.ofNat 0 :=
  Quotient.inductionOn x (fun p => Quotient.sound (by
    change p.num * 0 * 1 = 0 * (p.den * 1); simp))

/-- Left annihilation by zero for `QNN.mul`. -/
theorem QNN.zero_mul (x : QNN) : QNN.mul (QNN.ofNat 0) x = QNN.ofNat 0 := by
  rw [QNN.mul_comm, QNN.mul_zero]

/-- Left distributivity of `QNN.mul` over `QNN.add`. -/
theorem QNN.mul_add (x y z : QNN) :
    QNN.mul x (QNN.add y z) = QNN.add (QNN.mul x y) (QNN.mul x z) := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  induction z using Quotient.ind with | _ r =>
  apply Quotient.sound
  change p.num * (q.num * r.den + r.num * q.den) * (p.den * q.den * (p.den * r.den)) =
    (p.num * q.num * (p.den * r.den) + p.num * r.num * (p.den * q.den)) *
      (p.den * (q.den * r.den))
  simp only [Nat.mul_add, Nat.add_mul]
  have h1 : p.num * (q.num * r.den) * (p.den * q.den * (p.den * r.den)) =
      p.num * q.num * (p.den * r.den) * (p.den * (q.den * r.den)) := by ac_rfl
  have h2 : p.num * (r.num * q.den) * (p.den * q.den * (p.den * r.den)) =
      p.num * r.num * (p.den * q.den) * (p.den * (q.den * r.den)) := by ac_rfl
  rw [h1, h2]

/-- Right distributivity of `QNN.mul` over `QNN.add`. -/
theorem QNN.add_mul (x y z : QNN) :
    QNN.mul (QNN.add x y) z = QNN.add (QNN.mul x z) (QNN.mul y z) := by
  rw [QNN.mul_comm, QNN.mul_add, QNN.mul_comm z x, QNN.mul_comm z y]

/-- `QNN.ofNat` preserves addition. -/
theorem QNN.ofNat_add (a b : Nat) : QNN.ofNat (a + b) = QNN.add (QNN.ofNat a) (QNN.ofNat b) :=
  Quotient.sound (by change (a + b) * (1 * 1) = (a * 1 + b * 1) * 1; simp)

/-- `QNN.ofNat` preserves multiplication. -/
theorem QNN.ofNat_mul (a b : Nat) : QNN.ofNat (a * b) = QNN.mul (QNN.ofNat a) (QNN.ofNat b) :=
  Quotient.sound (by change (a * b) * (1 * 1) = (a * b) * 1; simp)

/-- `QNN.ofNat` reflects weak order. -/
theorem QNN.ofNat_le_iff (a b : Nat) : QNN.le (QNN.ofNat a) (QNN.ofNat b) <-> a <= b := by
  change a * 1 <= b * 1 <-> a <= b; simp

/-- Reflexivity of `QNN.le`. -/
theorem QNN.le_refl (x : QNN) : QNN.le x x :=
  Quotient.inductionOn x (fun p => Nat.le_refl (p.num * p.den))

/-- Transitivity of `QNN.le`. -/
theorem QNN.le_trans {x y z : QNN} (h1 : QNN.le x y) (h2 : QNN.le y z) : QNN.le x z := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  induction z using Quotient.ind with | _ r =>
  change p.num * q.den <= q.num * p.den at h1
  change q.num * r.den <= r.num * q.den at h2
  change p.num * r.den <= r.num * p.den
  have hscaled : p.num * r.den * q.den <= r.num * p.den * q.den := by
    calc p.num * r.den * q.den = (p.num * q.den) * r.den := by ac_rfl
      _ <= (q.num * p.den) * r.den := Nat.mul_le_mul_right r.den h1
      _ = (q.num * r.den) * p.den := by ac_rfl
      _ <= (r.num * q.den) * p.den := Nat.mul_le_mul_right p.den h2
      _ = r.num * p.den * q.den := by ac_rfl
  exact Nat.le_of_mul_le_mul_right hscaled q.den_pos

/-- Zero is the minimum element of `QNN`. -/
theorem QNN.zero_le (x : QNN) : QNN.le (QNN.ofNat 0) x :=
  Quotient.inductionOn x (fun p => by change 0 * p.den <= p.num * 1; simp)

/-- Monotonicity of `QNN.add` with respect to `QNN.le`. -/
theorem QNN.add_le_add {x1 x2 y1 y2 : QNN}
    (hx : QNN.le x1 x2) (hy : QNN.le y1 y2) : QNN.le (QNN.add x1 y1) (QNN.add x2 y2) := by
  induction x1 using Quotient.ind with | _ p1 =>
  induction x2 using Quotient.ind with | _ p2 =>
  induction y1 using Quotient.ind with | _ q1 =>
  induction y2 using Quotient.ind with | _ q2 =>
  change p1.num * p2.den <= p2.num * p1.den at hx
  change q1.num * q2.den <= q2.num * q1.den at hy
  change (p1.num * q1.den + q1.num * p1.den) * (p2.den * q2.den) <=
    (p2.num * q2.den + q2.num * p2.den) * (p1.den * q1.den)
  simp only [Nat.add_mul]
  have h1 : p1.num * q1.den * (p2.den * q2.den) <= p2.num * q2.den * (p1.den * q1.den) := by
    calc p1.num * q1.den * (p2.den * q2.den) = (p1.num * p2.den) * (q1.den * q2.den) := by ac_rfl
      _ <= (p2.num * p1.den) * (q1.den * q2.den) := Nat.mul_le_mul_right _ hx
      _ = p2.num * q2.den * (p1.den * q1.den) := by ac_rfl
  have h2 : q1.num * p1.den * (p2.den * q2.den) <= q2.num * p2.den * (p1.den * q1.den) := by
    calc q1.num * p1.den * (p2.den * q2.den) = (q1.num * q2.den) * (p1.den * p2.den) := by ac_rfl
      _ <= (q2.num * q1.den) * (p1.den * p2.den) := Nat.mul_le_mul_right _ hy
      _ = q2.num * p2.den * (p1.den * q1.den) := by ac_rfl
  exact Nat.add_le_add h1 h2

/-- Adding any non-negative rational increases a value weakly. -/
theorem QNN.le_add_right (x y : QNN) : QNN.le x (QNN.add x y) := by
  have h := QNN.add_le_add (QNN.le_refl x) (QNN.zero_le y)
  rw [QNN.add_zero] at h; exact h

/-- Adding any non-negative rational on the left increases a value weakly. -/
theorem QNN.le_add_left (x y : QNN) : QNN.le y (QNN.add x y) := by
  rw [QNN.add_comm]; exact QNN.le_add_right y x

/-- Monotonicity of `QNN.mul` with respect to `QNN.le`. -/
theorem QNN.mul_le_mul {x1 x2 y1 y2 : QNN}
    (hx : QNN.le x1 x2) (hy : QNN.le y1 y2) : QNN.le (QNN.mul x1 y1) (QNN.mul x2 y2) := by
  induction x1 using Quotient.ind with | _ p1 =>
  induction x2 using Quotient.ind with | _ p2 =>
  induction y1 using Quotient.ind with | _ q1 =>
  induction y2 using Quotient.ind with | _ q2 =>
  change p1.num * p2.den <= p2.num * p1.den at hx
  change q1.num * q2.den <= q2.num * q1.den at hy
  change (p1.num * q1.num) * (p2.den * q2.den) <= (p2.num * q2.num) * (p1.den * q1.den)
  calc (p1.num * q1.num) * (p2.den * q2.den) = (p1.num * p2.den) * (q1.num * q2.den) := by ac_rfl
    _ <= (p2.num * p1.den) * (q2.num * q1.den) := Nat.mul_le_mul hx hy
    _ = (p2.num * q2.num) * (p1.den * q1.den) := by ac_rfl

/-- Left multiplication preserves `QNN.le`. -/
theorem QNN.mul_le_mul_left (c : QNN) {x y : QNN} (h : QNN.le x y) :
    QNN.le (QNN.mul c x) (QNN.mul c y) := QNN.mul_le_mul (QNN.le_refl c) h

/-- Right multiplication preserves `QNN.le`. -/
theorem QNN.mul_le_mul_right (c : QNN) {x y : QNN} (h : QNN.le x y) :
    QNN.le (QNN.mul x c) (QNN.mul y c) := QNN.mul_le_mul h (QNN.le_refl c)

/-- Positivity is preserved under left addition. -/
theorem QNN.pos_add_left {x : QNN} (hx : QNN.pos x) (y : QNN) : QNN.pos (QNN.add x y) := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  change 0 < p.num at hx
  change 0 < p.num * q.den + q.num * p.den
  exact Nat.lt_of_lt_of_le (Nat.mul_pos hx q.den_pos) (Nat.le_add_right _ _)

/-- Positivity is preserved under right addition. -/
theorem QNN.pos_add_right (x : QNN) {y : QNN} (hy : QNN.pos y) : QNN.pos (QNN.add x y) := by
  rw [QNN.add_comm]; exact QNN.pos_add_left hy x

/-- Positivity is preserved under multiplication. -/
theorem QNN.pos_mul {x y : QNN} (hx : QNN.pos x) (hy : QNN.pos y) : QNN.pos (QNN.mul x y) := by
  induction x using Quotient.ind with | _ p =>
  induction y using Quotient.ind with | _ q =>
  exact Nat.mul_pos hx hy

/-- Positivity is preserved under `QNN.inv`. -/
theorem QNN.pos_inv {x : QNN} (hx : QNN.pos x) : QNN.pos (QNN.inv x) := by
  induction x using Quotient.ind with | _ p =>
  change 0 < p.num at hx
  change 0 < (NonnegRat.inv p).num
  unfold NonnegRat.inv
  cases hp : p.num with
  | zero => rw [hp] at hx; exact absurd hx (Nat.lt_irrefl 0)
  | succ _ => exact p.den_pos

/-- Positivity is preserved under division of positive rationals. -/
theorem QNN.pos_div {x y : QNN} (hx : QNN.pos x) (hy : QNN.pos y) : QNN.pos (QNN.div x y) :=
  QNN.pos_mul hx (QNN.pos_inv hy)

/-- Right inverse cancellation `x * x^{-1} = 1` for positive `x`. -/
theorem QNN.mul_inv_cancel {x : QNN} (hx : QNN.pos x) : QNN.mul x (QNN.inv x) = QNN.ofNat 1 := by
  induction x using Quotient.ind with | _ p =>
  change 0 < p.num at hx
  apply Quotient.sound
  change (p.num * (NonnegRat.inv p).num) * 1 = 1 * (p.den * (NonnegRat.inv p).den)
  unfold NonnegRat.inv
  cases hp : p.num with
  | zero => rw [hp] at hx; exact absurd hx (Nat.lt_irrefl 0)
  | succ k => simp [Nat.mul_comm]

/-- Left division cancellation `y * (x / y) = x` for positive `y`. -/
theorem QNN.mul_div_cancel_left (x : QNN) {y : QNN} (hy : QNN.pos y) :
    QNN.mul y (QNN.div x y) = x := by
  unfold QNN.div
  rw [QNN.mul_comm x (QNN.inv y), <- QNN.mul_assoc, QNN.mul_inv_cancel hy, QNN.one_mul]

/-- Right division cancellation `(x / y) * y = x` for positive `y`. -/
theorem QNN.div_mul_cancel (x : QNN) {y : QNN} (hy : QNN.pos y) :
    QNN.mul (QNN.div x y) y = x := by
  rw [QNN.mul_comm, QNN.mul_div_cancel_left x hy]

/-- Dividing by `1` leaves every `x : QNN` unchanged. -/
theorem QNN.div_one (x : QNN) : QNN.div x (QNN.ofNat 1) = x := by
  unfold QNN.div
  have h1 : QNN.inv (QNN.ofNat 1) = QNN.ofNat 1 := rfl
  rw [h1, QNN.mul_one]

/-- Strict `Delta`-order `z >_Delta z'`, defined by `z' + Delta <= z` (Section 4, p. 309). -/
def deltaGt (Delta : QPos) (z z' : QNN) : Prop := QNN.le (QNN.add z' Delta.val) z

/-- Linear rational form `qLin a b Delta := a + b * Delta` for natural coefficients `a, b`. -/
def qLin (a b : Nat) (Delta : QPos) : QNN :=
  QNN.add (QNN.ofNat a) (QNN.mul (QNN.ofNat b) Delta.val)

/-- Sum of two `qLin` forms adds coefficients componentwise. -/
theorem qLin_add (a1 b1 a2 b2 : Nat) (Delta : QPos) :
    QNN.add (qLin a1 b1 Delta) (qLin a2 b2 Delta) = qLin (a1 + a2) (b1 + b2) Delta := by
  unfold qLin
  rw [QNN.ofNat_add a1 a2, QNN.ofNat_add b1 b2, QNN.add_mul]
  rw [QNN.add_assoc, <- QNN.add_assoc (QNN.mul (QNN.ofNat b1) Delta.val),
    QNN.add_comm (QNN.mul (QNN.ofNat b1) Delta.val) (QNN.ofNat a2),
    QNN.add_assoc (QNN.ofNat a2), <- QNN.add_assoc]

/-- Scaling a `qLin` form on the left by a natural number scales both coefficients. -/
theorem qLin_mul_nat_left (k a b : Nat) (Delta : QPos) :
    QNN.mul (QNN.ofNat k) (qLin a b Delta) = qLin (k * a) (k * b) Delta := by
  unfold qLin
  rw [QNN.mul_add, <- QNN.mul_assoc, <- QNN.ofNat_mul, <- QNN.ofNat_mul]

/-- Scaling a `qLin` form on the right by a natural number scales both coefficients. -/
theorem qLin_mul_nat_right (a b k : Nat) (Delta : QPos) :
    QNN.mul (qLin a b Delta) (QNN.ofNat k) = qLin (a * k) (b * k) Delta := by
  rw [QNN.mul_comm, qLin_mul_nat_left, Nat.mul_comm k a, Nat.mul_comm k b]

/-- If `a > 0 \/ b > 0`, then `qLin a b Delta` is strictly positive for every `Delta : QPos`. -/
theorem qLin_pos_of_or {a b : Nat} (h : 0 < a \/ 0 < b) (Delta : QPos) :
    QNN.pos (qLin a b Delta) := by
  cases h with
  | inl ha => exact QNN.pos_add_left ((QNN.ofNat_pos_iff a).mpr ha) _
  | inr hb => exact QNN.pos_add_right _ (QNN.pos_mul ((QNN.ofNat_pos_iff b).mpr hb) Delta.property)

/-- Exact coefficient characterization of linear inequalities over `QPos`:
`a1 + b1 * Delta <= a2 + b2 * Delta` for all `Delta : QPos` iff `a1 <= a2 /\ b1 <= b2`. -/
theorem qLin_le_iff (a1 b1 a2 b2 : Nat) :
    (forall Delta : QPos, QNN.le (qLin a1 b1 Delta) (qLin a2 b2 Delta)) <->
      (a1 <= a2 /\ b1 <= b2) := by
  constructor
  . intro h
    refine And.intro ?_ ?_
    . let eps : QPos := Subtype.mk (QNN.mk 1 (b2 + 1) (Nat.succ_pos b2))
        ((QNN.mk_pos_iff (Nat.succ_pos b2)).mpr Nat.zero_lt_one)
      have heps := QNN.le_trans (QNN.le_add_right (QNN.ofNat a1) _) (h eps)
      change a1 * (1 * (1 * (b2 + 1))) <=
        (a2 * (1 * (b2 + 1)) + b2 * 1 * 1) * 1 at heps
      simp only [Nat.one_mul, Nat.mul_one] at heps
      cases Nat.lt_or_ge a2 a1 with
      | inl hgt =>
        have hstep : (a2 + 1) * (b2 + 1) <= a1 * (b2 + 1) := Nat.mul_le_mul_right (b2 + 1) hgt
        rw [Nat.add_mul, Nat.one_mul] at hstep; omega
      | inr hle => exact hle
    . let big : QPos := Subtype.mk (QNN.ofNat (a2 + 1))
        ((QNN.ofNat_pos_iff (a2 + 1)).mpr (Nat.succ_pos a2))
      have hbig := QNN.le_trans (QNN.le_add_left (QNN.ofNat a1) _) (h big)
      change (b1 * (a2 + 1)) * 1 <= (a2 * 1 + b2 * (a2 + 1) * 1) * 1 at hbig
      simp only [Nat.mul_one] at hbig
      cases Nat.lt_or_ge b2 b1 with
      | inl hgt =>
        have hstep : (b2 + 1) * (a2 + 1) <= b1 * (a2 + 1) := Nat.mul_le_mul_right (a2 + 1) hgt
        rw [Nat.add_mul, Nat.one_mul] at hstep; omega
      | inr hle => exact hle
  . intro hab Delta
    exact QNN.add_le_add ((QNN.ofNat_le_iff a1 a2).mpr hab.1)
      (QNN.mul_le_mul_right Delta.val ((QNN.ofNat_le_iff b1 b2).mpr hab.2))

/-- Exact coefficient characterization of `deltaGt` between linear forms over `QPos`:
`qLin l1 l2 Delta >_Delta qLin r1 r2 Delta` for all `Delta : QPos` iff `r1 <= l1 /\ r2 + 1 <= l2`. -/
theorem qLin_deltaGt_iff (r1 r2 l1 l2 : Nat) :
    (forall Delta : QPos, deltaGt Delta (qLin l1 l2 Delta) (qLin r1 r2 Delta)) <->
      (r1 <= l1 /\ r2 + 1 <= l2) := by
  have hshift : forall Delta : QPos,
      QNN.add (qLin r1 r2 Delta) Delta.val = qLin r1 (r2 + 1) Delta := by
    intro Delta; unfold qLin
    rw [QNN.add_assoc, QNN.ofNat_add r2 1, QNN.add_mul, QNN.one_mul]
  constructor
  . intro h
    exact (qLin_le_iff r1 (r2 + 1) l1 l2).mp (fun Delta => by rw [<- hshift Delta]; exact h Delta)
  . intro h Delta
    unfold deltaGt; rw [hshift Delta]; exact (qLin_le_iff r1 (r2 + 1) l1 l2).mpr h Delta

/-- Uniqueness of natural coefficients of `qLin` over `QPos`. -/
theorem qLin_inj {a1 b1 a2 b2 : Nat}
    (h : forall Delta : QPos, qLin a1 b1 Delta = qLin a2 b2 Delta) : a1 = a2 /\ b1 = b2 := by
  have hle1 := (qLin_le_iff a1 b1 a2 b2).mp (fun Delta => by rw [h Delta]; exact QNN.le_refl _)
  have hle2 := (qLin_le_iff a2 b2 a1 b1).mp (fun Delta => by rw [h Delta]; exact QNN.le_refl _)
  exact And.intro (Nat.le_antisymm hle1.1 hle2.1) (Nat.le_antisymm hle1.2 hle2.2)

/-- Key rational cancellation step for Lemma 14:
`(a + b * Delta) * (s1 + s2 * (c + d * Delta) / (a + b * Delta)) =
 (c * s2 + a * s1) + (d * s2 + b * s1) * Delta`. -/
theorem qLin_delta2_step (a b c d s1 s2 : Nat) (Delta : QPos)
    (hden : QNN.pos (qLin a b Delta)) (hnum : QNN.pos (qLin c d Delta)) :
    let d' : QPos := Subtype.mk (QNN.div (qLin c d Delta) (qLin a b Delta)) (QNN.pos_div hnum hden)
    QNN.mul (qLin a b Delta) (qLin s1 s2 d') =
      qLin (c * s2 + a * s1) (d * s2 + b * s1) Delta := by
  intro d'
  change QNN.mul (qLin a b Delta)
    (QNN.add (QNN.ofNat s1) (QNN.mul (QNN.ofNat s2) (QNN.div (qLin c d Delta) (qLin a b Delta)))) = _
  rw [QNN.mul_add, qLin_mul_nat_right,
    <- QNN.mul_assoc, QNN.mul_comm (qLin a b Delta) (QNN.ofNat s2), QNN.mul_assoc,
    QNN.mul_div_cancel_left (qLin c d Delta) hden,
    qLin_mul_nat_left, qLin_add,
    Nat.add_comm (a * s1) (s2 * c), Nat.add_comm (b * s1) (s2 * d),
    Nat.mul_comm s2 c, Nat.mul_comm s2 d]

/-! ## Section 2: Context Dependent Algebras, Definition 9, and Lemma 10 -/

/-- A context dependent `F`-algebra (CDA; Moser-Schnabl-Waldmann 2008, Section 4) over `(QNN, QPos)`. -/
structure CDA (F : Type) (ar : F -> Nat) where
  -- Interpretation function `f_C[Delta](z_1, ..., z_n)` for each symbol `f`.
  interp : F -> QPos -> List QNN -> QNN
  -- Parameter functions `f_C^i : QPos -> QPos` for each argument position `i < ar f`.
  param : (f : F) -> Fin (ar f) -> QPos -> QPos

/-- A `Delta`-assignment maps `(Delta, x)` to a non-negative rational in `QNN`. -/
abbrev DeltaAssign (V : Type) : Type := QPos -> V -> QNN

/-- Ordered list of parameter functions `[f_C^0, ..., f_C^{n-1}]` for symbol `f`. -/
def CDA.paramList {F : Type} {ar : F -> Nat} (C : CDA F ar) (f : F) : List (QPos -> QPos) :=
  (List.finRange (ar f)).map (C.param f)

/-- Term evaluation `[alpha, Delta]_C(t)` in a context dependent algebra `C`. -/
def evalCDA {F V : Type} {ar : F -> Nat} (C : CDA F ar) (alpha : DeltaAssign V) :
    Term F V -> QPos -> QNN
  | .var x, Delta => alpha Delta x
  | .app f ts, Delta => C.interp f Delta (evalCDAList C alpha (C.paramList f) ts Delta)
where
  evalCDAList (C : CDA F ar) (alpha : DeltaAssign V) :
      List (QPos -> QPos) -> List (Term F V) -> QPos -> List QNN
    | p :: ps, t :: ts, Delta => evalCDA C alpha t (p Delta) :: evalCDAList C alpha ps ts Delta
    | _, _, _ => []

/-- Simplification equation for `evalCDA` on variables. -/
theorem evalCDA_var {F V : Type} {ar : F -> Nat} (C : CDA F ar) (alpha : DeltaAssign V)
    (x : V) (Delta : QPos) : evalCDA C alpha (.var x) Delta = alpha Delta x := rfl

/-- Simplification equation for `evalCDA` on applications. -/
theorem evalCDA_app {F V : Type} {ar : F -> Nat} (C : CDA F ar) (alpha : DeltaAssign V)
    (f : F) (ts : List (Term F V)) (Delta : QPos) :
    evalCDA C alpha (.app f ts) Delta =
      C.interp f Delta (evalCDA.evalCDAList C alpha (C.paramList f) ts Delta) := rfl

/-- `evalCDA` depends only on the values of `alpha` at variables occurring in `t`. -/
theorem evalCDA_congr {F V : Type} {ar : F -> Nat} (C : CDA F ar)
    {alpha1 alpha2 : DeltaAssign V} :
    forall (t : Term F V), (forall x, t.hasVar x -> forall Delta, alpha1 Delta x = alpha2 Delta x) ->
      forall Delta : QPos, evalCDA C alpha1 t Delta = evalCDA C alpha2 t Delta := by
  intro t
  induction t using Term.ind with
  | hvar x => intro h Delta; exact h x (by simp [Term.hasVar]) Delta
  | happ f ts ih =>
    intro h Delta; simp only [evalCDA_app]
    have haux : forall (ps : List (QPos -> QPos)) (us : List (Term F V)),
        (forall u, Membership.mem us u -> forall D', evalCDA C alpha1 u D' = evalCDA C alpha2 u D') ->
        evalCDA.evalCDAList C alpha1 ps us Delta = evalCDA.evalCDAList C alpha2 ps us Delta := by
      intro ps us; induction ps generalizing us with
      | nil => intro _; cases us <;> rfl
      | cons p ps ihp =>
        intro hus; cases us with
        | nil => rfl
        | cons u us =>
          simp only [evalCDA.evalCDAList, hus u (by simp),
            ihp us (fun v hv => hus v (by simp [hv]))]
    rw [haux (C.paramList f) ts (fun u hu => ih u hu (fun x hx => h x (by
      simp only [Term.hasVar, Term.varList_app, List.mem_flatMap]
      exact Exists.intro u (And.intro hu hx))))]

/-- Evaluation of a ground term in a CDA is independent of the `Delta`-assignment. -/
theorem evalCDA_ground_indep {F V : Type} {ar : F -> Nat} (C : CDA F ar)
    (alpha1 alpha2 : DeltaAssign V) {t : Term F V} (hg : t.Ground) (Delta : QPos) :
    evalCDA C alpha1 t Delta = evalCDA C alpha2 t Delta :=
  evalCDA_congr C t (fun x hx => by
    unfold Term.hasVar at hx; rw [hg] at hx; simp at hx) Delta

/-- Substitution lemma for CDA evaluation:
`[alpha, Delta]_C(t sigma) = [fun D x => [alpha, D]_C(sigma x), Delta]_C(t)`. -/
theorem evalCDA_subst {F V : Type} {ar : F -> Nat} (C : CDA F ar)
    (alpha : DeltaAssign V) (sigma : Subst F V) :
    forall (t : Term F V) (Delta : QPos),
      evalCDA C alpha (t.subst sigma) Delta =
        evalCDA C (fun D x => evalCDA C alpha (sigma x) D) t Delta := by
  intro t
  induction t using Term.ind with
  | hvar x => intro Delta; simp only [Term.subst_var, evalCDA_var]
  | happ f ts ih =>
    intro Delta; simp only [Term.subst_app, evalCDA_app]
    have haux : forall (ps : List (QPos -> QPos)) (us : List (Term F V)),
        (forall u, Membership.mem us u -> forall D',
          evalCDA C alpha (u.subst sigma) D' =
            evalCDA C (fun D x => evalCDA C alpha (sigma x) D) u D') ->
        evalCDA.evalCDAList C alpha ps (us.map (Term.subst sigma)) Delta =
          evalCDA.evalCDAList C (fun D x => evalCDA C alpha (sigma x) D) ps us Delta := by
      intro ps us; induction ps generalizing us with
      | nil => intro _; cases us <;> rfl
      | cons p ps ihp =>
        intro hus; cases us with
        | nil => rfl
        | cons u us =>
          simp only [List.map_cons, evalCDA.evalCDAList, hus u (by simp),
            ihp us (fun v hv => hus v (by simp [hv]))]
    rw [haux (C.paramList f) ts (fun u hu => ih u hu)]

/-- `Delta`-monotonicity of a CDA `C` (Section 4, p. 310): increasing argument `i` by at least
`f_C^i(Delta)` increases `f_C[Delta]` by at least `Delta`. -/
def CDA.IsDeltaMonotone {F : Type} {ar : F -> Nat} (C : CDA F ar) : Prop :=
  forall (f : F) (Delta : QPos) (i : Fin (ar f)) (l r : List QNN) (a b : QNN),
    l.length = i.val ->
    l.length + 1 + r.length = ar f ->
    deltaGt (C.param f i Delta) a b ->
    deltaGt Delta (C.interp f Delta (l ++ a :: r)) (C.interp f Delta (l ++ b :: r))

/-- Full CDA compatibility with a TRS `R` (Section 4, p. 310): every rule `l -> r` satisfies
`[alpha, Delta]_C(l) >_Delta [alpha, Delta]_C(r)` for all `Delta`-assignments `alpha` and
all `Delta : QPos`. -/
def CDA.Compatible {F V : Type} {ar : F -> Nat} (C : CDA F ar) (R : TRS F V) : Prop :=
  forall rl, R rl -> forall (alpha : DeltaAssign V) (Delta : QPos),
    deltaGt Delta (evalCDA C alpha rl.lhs Delta) (evalCDA C alpha rl.rhs Delta)

/-- **Definition 9 (Moser-Schnabl-Waldmann 2008, Section 4, with explicit numerator positivity):**
A `Delta^2`-interpretation specifies natural coefficients `a, b, c, d, g, h` such that both
`a_{(f,i)} + b_{(f,i)} * Delta` and `c_{(f,i)} + d_{(f,i)} * Delta` are strictly positive for
every `Delta : QPos`. -/
structure Delta2Interp (F : Type) (ar : F -> Nat) where
  -- Linear coefficient `a_{(f,i)}` of argument `z_i`.
  a : (f : F) -> Fin (ar f) -> Nat
  -- Bilinear coefficient `b_{(f,i)}` of `z_i * Delta`.
  b : (f : F) -> Fin (ar f) -> Nat
  -- Constant numerator coefficient `c_{(f,i)}` of parameter function `f_C^i(Delta)`.
  c : (f : F) -> Fin (ar f) -> Nat
  -- Linear numerator coefficient `d_{(f,i)}` of parameter function `f_C^i(Delta)`.
  d : (f : F) -> Fin (ar f) -> Nat
  -- Constant additive term `g_f`.
  g : F -> Nat
  -- Linear additive `Delta`-coefficient `h_f`.
  h : F -> Nat
  -- Denominator positivity `a_{(f,i)} > 0 \/ b_{(f,i)} > 0`.
  den_pos : forall (f : F) (i : Fin (ar f)), 0 < a f i \/ 0 < b f i
  -- Numerator positivity `c_{(f,i)} > 0 \/ d_{(f,i)} > 0` ensuring `f_C^i(Delta) in QPos`.
  num_pos : forall (f : F) (i : Fin (ar f)), 0 < c f i \/ 0 < d f i

/-- Monotonicity guard `d_{(f,i)} >= 1` required by Lemma 10, Lemma 14, and Theorem 16. -/
def Delta2Interp.HasMonoGuard {F : Type} {ar : F -> Nat} (D : Delta2Interp F ar) : Prop :=
  forall (f : F) (i : Fin (ar f)), 1 <= D.d f i

/-- `Delta`-linear subclass of `Delta^2`-interpretations (`c_{(f,i)} = 0` and `d_{(f,i)} = 1`). -/
def Delta2Interp.IsDeltaLinear {F : Type} {ar : F -> Nat} (D : Delta2Interp F ar) : Prop :=
  forall (f : F) (i : Fin (ar f)), D.c f i = 0 /\ D.d f i = 1

/-- `Delta`-restricted subclass (`Delta`-linear with `a_{(f,i)} in {0, 1}`). -/
def Delta2Interp.IsDeltaRestricted {F : Type} {ar : F -> Nat} (D : Delta2Interp F ar) : Prop :=
  D.IsDeltaLinear /\ forall (f : F) (i : Fin (ar f)), D.a f i <= 1

/-- Every `Delta`-linear interpretation satisfies the monotonicity guard `d_{(f,i)} >= 1`. -/
theorem Delta2Interp.IsDeltaLinear.hasMonoGuard {F : Type} {ar : F -> Nat}
    {D : Delta2Interp F ar} (hlin : D.IsDeltaLinear) : D.HasMonoGuard :=
  fun f i => by rw [(hlin f i).2]; exact Nat.le_refl 1

/-- Every `Delta`-restricted interpretation satisfies the monotonicity guard `d_{(f,i)} >= 1`. -/
theorem Delta2Interp.IsDeltaRestricted.hasMonoGuard {F : Type} {ar : F -> Nat}
    {D : Delta2Interp F ar} (hres : D.IsDeltaRestricted) : D.HasMonoGuard :=
  hres.1.hasMonoGuard

/-- Linear combination `sum_i (a_i + b_i * Delta) * z_i` over parallel coefficient and argument lists. -/
def evalDelta2List (Delta : QPos) : List (Prod Nat Nat) -> List QNN -> QNN
  | (ai, bi) :: ps, z :: zs =>
      QNN.add (QNN.mul (qLin ai bi Delta) z) (evalDelta2List Delta ps zs)
  | _, _ => QNN.ofNat 0

/-- Coefficient pair list `[(a_{(f,0)}, b_{(f,0)}), ...]` for symbol `f`. -/
def Delta2Interp.coeffList {F : Type} {ar : F -> Nat} (D : Delta2Interp F ar) (f : F) :
    List (Prod Nat Nat) :=
  (List.finRange (ar f)).map (fun i => (D.a f i, D.b f i))

/-- Induced context dependent algebra `C` of a `Delta^2`-interpretation `D` (Definition 9). -/
def Delta2Interp.toCDA {F : Type} {ar : F -> Nat} (D : Delta2Interp F ar) : CDA F ar where
  interp := fun f Delta zs =>
    QNN.add (evalDelta2List Delta (D.coeffList f) zs) (qLin (D.g f) (D.h f) Delta)
  param := fun f i Delta =>
    Subtype.mk
      (QNN.div (qLin (D.c f i) (D.d f i) Delta) (qLin (D.a f i) (D.b f i) Delta))
      (QNN.pos_div (qLin_pos_of_or (D.num_pos f i) Delta)
                   (qLin_pos_of_or (D.den_pos f i) Delta))

/-- Evaluation equation for `Delta2Interp.toCDA` on function applications without unfolding `D`. -/
theorem Delta2Interp.evalCDA_app {F V : Type} {ar : F -> Nat} (D : Delta2Interp F ar)
    (alpha : DeltaAssign V) (f : F) (ts : List (Term F V)) (Delta : QPos) :
    evalCDA D.toCDA alpha (.app f ts) Delta =
      QNN.add (evalDelta2List Delta (D.coeffList f)
        (evalCDA.evalCDAList D.toCDA alpha (D.toCDA.paramList f) ts Delta))
        (qLin (D.g f) (D.h f) Delta) := rfl

/-- Helper for Lemma 10: strictly increasing one slot `l.length` of `evalDelta2List` by the
corresponding `f_C^i(Delta)` increases `evalDelta2List` by at least `Delta`. -/
theorem evalDelta2List_mono_slot {F : Type} {ar : F -> Nat} (D : Delta2Interp F ar)
    (f : F) (Delta : QPos) :
    forall (is : List (Fin (ar f))) (l r : List QNN) (i : Fin (ar f)) (a b : QNN),
      (forall k, Membership.mem is k -> 1 <= D.d f k) ->
      (hlt : l.length < is.length) ->
      is[l.length]'hlt = i ->
      deltaGt (D.toCDA.param f i Delta) a b ->
      deltaGt Delta
        (evalDelta2List Delta (is.map (fun k => (D.a f k, D.b f k))) (l ++ a :: r))
        (evalDelta2List Delta (is.map (fun k => (D.a f k, D.b f k))) (l ++ b :: r)) := by
  intro is
  induction is with
  | nil => intro l _ _ _ _ _ hlt; simp at hlt
  | cons k is ih =>
    intro l r i a b hd hlt hget hab
    cases l with
    | nil =>
      simp only [List.length_nil, List.getElem_cons_zero] at hget
      subst hget
      simp only [List.nil_append, List.map_cons, evalDelta2List]
      unfold deltaGt at hab |-
      have hden : QNN.pos (qLin (D.a f k) (D.b f k) Delta) :=
        qLin_pos_of_or (D.den_pos f k) Delta
      have hmul := QNN.mul_le_mul_left (qLin (D.a f k) (D.b f k) Delta) hab
      rw [QNN.mul_add] at hmul
      change QNN.le
        (QNN.add (QNN.mul (qLin (D.a f k) (D.b f k) Delta) b)
          (QNN.mul (qLin (D.a f k) (D.b f k) Delta)
            (QNN.div (qLin (D.c f k) (D.d f k) Delta) (qLin (D.a f k) (D.b f k) Delta))))
        (QNN.mul (qLin (D.a f k) (D.b f k) Delta) a) at hmul
      rw [QNN.mul_div_cancel_left (qLin (D.c f k) (D.d f k) Delta) hden] at hmul
      have hDelta_le : QNN.le Delta.val (qLin (D.c f k) (D.d f k) Delta) := by
        have h1 : QNN.le (qLin 0 1 Delta) (qLin (D.c f k) (D.d f k) Delta) :=
          (qLin_le_iff 0 1 (D.c f k) (D.d f k)).mpr (And.intro (Nat.zero_le _) (hd k (by simp))) Delta
        unfold qLin at h1; rw [QNN.zero_add, QNN.one_mul] at h1; exact h1
      have hhead : QNN.le
          (QNN.add (QNN.mul (qLin (D.a f k) (D.b f k) Delta) b) Delta.val)
          (QNN.mul (qLin (D.a f k) (D.b f k) Delta) a) :=
        QNN.le_trans (QNN.add_le_add (QNN.le_refl _) hDelta_le) hmul
      have hcomb := QNN.add_le_add hhead
        (QNN.le_refl (evalDelta2List Delta (is.map (fun k' => (D.a f k', D.b f k'))) r))
      rw [QNN.add_assoc, QNN.add_comm Delta.val, <- QNN.add_assoc] at hcomb
      exact hcomb
    | cons x l' =>
      simp only [List.length_cons, List.getElem_cons_succ] at hlt hget
      have ih' := ih l' r i a b (fun k' hk' => hd k' (by simp [hk'])) (by omega) hget hab
      simp only [List.cons_append, List.map_cons, evalDelta2List]
      unfold deltaGt at ih' |-
      have hcomb := QNN.add_le_add (QNN.le_refl (QNN.mul (qLin (D.a f k) (D.b f k) Delta) x)) ih'
      rw [<- QNN.add_assoc] at hcomb; exact hcomb

/-- **Lemma 10 (Moser-Schnabl-Waldmann 2008, Section 4):**
Every `Delta^2`-interpretation satisfying `d_{(f,i)} >= 1` for all `f, i` is `Delta`-monotone. -/
theorem lemma10_delta2_monotone {F : Type} {ar : F -> Nat} (D : Delta2Interp F ar)
    (hmono : D.HasMonoGuard) : D.toCDA.IsDeltaMonotone := by
  intro f Delta i l r a b hl _ hab
  have hlt : l.length < (List.finRange (ar f)).length := by
    rw [List.length_finRange, hl]; exact i.isLt
  have hget : (List.finRange (ar f))[l.length]'hlt = i := by
    rw [List.getElem_finRange]; exact Fin.ext hl
  have hcore := evalDelta2List_mono_slot D f Delta (List.finRange (ar f)) l r i a b
    (fun k _ => hmono f k) hlt hget hab
  unfold deltaGt at hcore |-
  dsimp only [Delta2Interp.toCDA, Delta2Interp.coeffList]
  have hcomb := QNN.add_le_add hcore (QNN.le_refl (qLin (D.g f) (D.h f) Delta))
  rw [QNN.add_assoc, QNN.add_comm Delta.val, <- QNN.add_assoc] at hcomb; exact hcomb

/-! ### Negative Controls for Definition 9, Lemma 10, and Unguarded Theorem 16 -/

/-- Negative control for Definition 9: when `c = d = 0` with `a = 1, b = 0`, the denominator
condition `a > 0 \/ b > 0` holds, yet the parameter ratio `(c + d * Delta) / (a + b * Delta)`
equals `0` and fails positivity for every `Delta : QPos`. -/
theorem def9_missing_num_pos_counterexample :
    (0 < 1 \/ 0 < 0) /\
    forall Delta : QPos,
      Not (QNN.pos (QNN.div (qLin 0 0 Delta) (qLin 1 0 Delta))) := by
  refine And.intro (Or.inl Nat.zero_lt_one) (fun Delta hpos => ?_)
  have hz : qLin 0 0 Delta = QNN.ofNat 0 := by
    unfold qLin; rw [QNN.zero_mul, QNN.add_zero]
  rw [hz] at hpos
  unfold QNN.div at hpos; rw [QNN.zero_mul] at hpos
  exact Nat.lt_irrefl 0 ((QNN.ofNat_pos_iff 0).mp hpos)

/-- Unary signature for the Lemma 10 negative control. -/
inductive Lem10Sym : Type where | f : Lem10Sym deriving DecidableEq

/-- Arity map for `Lem10Sym`. -/
def lem10Ar : Lem10Sym -> Nat := fun _ => 1

/-- Valid `Delta^2`-interpretation with `c = 1, d = 0, a = 1, b = 0` (`f_C^0(Delta) = 1`). -/
def lem10BadDelta2 : Delta2Interp Lem10Sym lem10Ar where
  a := fun _ _ => 1
  b := fun _ _ => 0
  c := fun _ _ => 1
  d := fun _ _ => 0
  g := fun _ => 0
  h := fun _ => 0
  den_pos := fun _ _ => Or.inl Nat.zero_lt_one
  num_pos := fun _ _ => Or.inl Nat.zero_lt_one

/-- Negative control for Lemma 10: without `d_{(f,i)} >= 1`, a valid `Delta^2`-interpretation
(`c = 1, d = 0, a = 1, b = 0`) fails `Delta`-monotonicity at `Delta = 2, a = 1, b = 0`. -/
theorem lemma10_requires_d_ge_one_counterexample :
    Not lem10BadDelta2.toCDA.IsDeltaMonotone := by
  intro hmono
  let d2 : QPos := Subtype.mk (QNN.ofNat 2) ((QNN.ofNat_pos_iff 2).mpr (by omega))
  have hpar : lem10BadDelta2.toCDA.param .f (Fin.mk 0 Nat.zero_lt_one) d2 =
      Subtype.mk (QNN.ofNat 1) ((QNN.ofNat_pos_iff 1).mpr Nat.zero_lt_one) := by
    apply Subtype.ext
    change QNN.div (qLin 1 0 d2) (qLin 1 0 d2) = QNN.ofNat 1
    have hq : qLin 1 0 d2 = QNN.ofNat 1 := by unfold qLin; rw [QNN.zero_mul, QNN.add_zero]
    rw [hq, QNN.div_one]
  have hab : deltaGt (lem10BadDelta2.toCDA.param .f (Fin.mk 0 Nat.zero_lt_one) d2)
      (QNN.ofNat 1) (QNN.ofNat 0) := by
    rw [hpar]; unfold deltaGt; change QNN.le (QNN.add (QNN.ofNat 0) (QNN.ofNat 1)) (QNN.ofNat 1)
    rw [QNN.zero_add]; exact QNN.le_refl _
  have hres := hmono .f d2 (Fin.mk 0 Nat.zero_lt_one) [] [] (QNN.ofNat 1) (QNN.ofNat 0)
    rfl rfl hab
  have hcl : lem10BadDelta2.coeffList .f = [(1, 0)] := rfl
  unfold deltaGt at hres
  dsimp only [Delta2Interp.toCDA] at hres
  rw [hcl] at hres
  have hlhs : QNN.add (evalDelta2List d2 [(1, 0)] [QNN.ofNat 1]) (qLin 0 0 d2) = QNN.ofNat 1 := by
    simp only [evalDelta2List, qLin, QNN.zero_mul, QNN.add_zero, QNN.mul_one]
  have hrhs : QNN.add (evalDelta2List d2 [(1, 0)] [QNN.ofNat 0]) (qLin 0 0 d2) = QNN.ofNat 0 := by
    simp only [evalDelta2List, qLin, QNN.zero_mul, QNN.add_zero, QNN.mul_zero]
  simp only [List.nil_append] at hres
  change QNN.le (QNN.add (QNN.add (evalDelta2List d2 [(1, 0)] [QNN.ofNat 0]) (qLin 0 0 d2)) d2.val)
    (QNN.add (evalDelta2List d2 [(1, 0)] [QNN.ofNat 1]) (qLin 0 0 d2)) at hres
  rw [hlhs, hrhs, QNN.zero_add] at hres
  have hbad : 2 <= 1 := (QNN.ofNat_le_iff 2 1).mp hres
  omega

/-- Signature `{f, c, d}` for the unguarded Theorem 16 negative control. -/
inductive Thm16BadSym : Type where | f | c | d deriving DecidableEq

/-- Arity map for `Thm16BadSym` (`f` unary, `c` and `d` constants). -/
def thm16BadAr : Thm16BadSym -> Nat | .f => 1 | .c => 0 | .d => 0

/-- Two-rule TRS `{ c -> d, f(c) -> c }` witnessing failure of Theorem 16 without `d_{(f,i)} >= 1`. -/
def thm16BadTRS : TRS Thm16BadSym Nat := fun rl =>
  rl = { lhs := .app .c [], rhs := .app .d [] } \/
  rl = { lhs := .app .f [.app .c []], rhs := .app .c [] }

/-- Valid `Delta^2`-interpretation with `f_C(Delta, z) = z + 2 * Delta`, `f_C^0(Delta) = 1`,
`c_C(Delta) = Delta`, `d_C(Delta) = 0`, violating `d_{(f,0)} >= 1`. -/
def thm16BadDelta2 : Delta2Interp Thm16BadSym thm16BadAr where
  a := fun _ _ => 1
  b := fun _ _ => 0
  c := fun _ _ => 1
  d := fun _ _ => 0
  g := fun _ => 0
  h := fun s => match s with | .f => 2 | .c => 1 | .d => 0
  den_pos := fun _ _ => Or.inl Nat.zero_lt_one
  num_pos := fun _ _ => Or.inl Nat.zero_lt_one

/-- Negative control for unguarded Theorem 16: `thm16BadDelta2` is a valid `Delta^2`-interpretation
compatible with `{ c -> d, f(c) -> c }` for all `Delta`-assignments, yet its induced 2D matrix
`F_1 = [[0, 0], [1, 1]]` has top-left entry `0 < 1` and fails strict monotonicity `f(c) > f(d)`. -/
theorem theorem16_unguarded_counterexample :
    thm16BadDelta2.toCDA.Compatible thm16BadTRS /\
    Not (1 <= mat2 0 0 1 1 (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega))) /\
    Not (vecGt (by omega)
      (vecAdd (matVec (mat2 0 0 1 1) (vec2 1 0)) (vec2 2 0))
      (vecAdd (matVec (mat2 0 0 1 1) (vec2 0 0)) (vec2 2 0))) := by
  refine And.intro ?_ (And.intro (by simp [mat2]) ?_)
  . intro rl hrl alpha Delta
    have hcl_c : thm16BadDelta2.coeffList .c = [] := rfl
    have hcl_d : thm16BadDelta2.coeffList .d = [] := rfl
    have hcl_f : thm16BadDelta2.coeffList .f = [(1, 0)] := rfl
    have hpl_f : thm16BadDelta2.toCDA.paramList .f =
        [thm16BadDelta2.toCDA.param .f (Fin.mk 0 Nat.zero_lt_one)] := rfl
    have heval_c : forall D' : QPos, evalCDA thm16BadDelta2.toCDA alpha (.app .c []) D' = D'.val := by
      intro D'; rw [Delta2Interp.evalCDA_app, hcl_c]
      change QNN.add (QNN.ofNat 0) (qLin 0 1 D') = D'.val
      unfold qLin; rw [QNN.zero_add, QNN.zero_add, QNN.one_mul]
    have heval_d : forall D' : QPos,
        evalCDA thm16BadDelta2.toCDA alpha (.app .d []) D' = QNN.ofNat 0 := by
      intro D'; rw [Delta2Interp.evalCDA_app, hcl_d]
      change QNN.add (QNN.ofNat 0) (qLin 0 0 D') = QNN.ofNat 0
      unfold qLin; rw [QNN.zero_mul, QNN.zero_add, QNN.zero_add]
    have hpar_f : (thm16BadDelta2.toCDA.param .f (Fin.mk 0 Nat.zero_lt_one) Delta).val =
        QNN.ofNat 1 := by
      change QNN.div (qLin 1 0 Delta) (qLin 1 0 Delta) = QNN.ofNat 1
      have hq : qLin 1 0 Delta = QNN.ofNat 1 := by unfold qLin; rw [QNN.zero_mul, QNN.add_zero]
      rw [hq, QNN.div_one]
    rcases hrl with rfl | rfl
    . unfold deltaGt; rw [heval_c Delta, heval_d Delta, QNN.zero_add]; exact QNN.le_refl _
    . unfold deltaGt; rw [heval_c Delta]
      have hlhs : evalCDA thm16BadDelta2.toCDA alpha (.app .f [.app .c []]) Delta =
          QNN.add (QNN.ofNat 1) (QNN.mul (QNN.ofNat 2) Delta.val) := by
        rw [Delta2Interp.evalCDA_app, hpl_f, hcl_f]
        simp only [evalCDA.evalCDAList, heval_c, hpar_f, evalDelta2List]
        change QNN.add (QNN.add (QNN.mul (qLin 1 0 Delta) (QNN.ofNat 1)) (QNN.ofNat 0))
          (qLin 0 2 Delta) = _
        unfold qLin; rw [QNN.zero_mul, QNN.add_zero, QNN.mul_one, QNN.add_zero, QNN.zero_add]
      rw [hlhs]
      have h2D : QNN.add Delta.val Delta.val = QNN.mul (QNN.ofNat 2) Delta.val := by
        rw [show (2 : Nat) = 1 + 1 from rfl, QNN.ofNat_add 1 1, QNN.add_mul, QNN.one_mul]
      rw [h2D]; exact QNN.le_add_left _ _
  . intro hgt
    have h0 := hgt.1
    simp only [vecAdd, matVec, finSum_two, mat2, vec2] at h0; omega

/-! ## Section 3: Correspondence, Lemma 14, Theorem 16, Corollary 17, Lemma 21, and Theorem 22 -/

/-- **Definition 13 (Moser-Schnabl-Waldmann 2008, Section 4):**
A `Delta`-assignment `alpha : QPos -> V -> QNN` and a 2D vector assignment `alpha' : V -> Vec 2`
correspond when for every variable `x` and every `Delta : QPos`,
`alpha Delta x = (alpha' x)_1 + (alpha' x)_0 * Delta`. -/
def CorrespondsAssign {V : Type} (alpha : DeltaAssign V) (alpha' : V -> Vec 2) : Prop :=
  forall (x : V) (Delta : QPos),
    alpha Delta x = qLin (alpha' x (Fin.mk 1 (by omega))) (alpha' x (Fin.mk 0 (by omega))) Delta

/-- Biconditional restatement of Definition 13: for corresponding assignments,
`alpha(Delta, x) = a + b * Delta` for all `Delta` iff `alpha'(x) = [b, a]^T`. -/
theorem correspondsAssign_iff {V : Type} {alpha : DeltaAssign V} {alpha' : V -> Vec 2}
    (hcorr : CorrespondsAssign alpha alpha') (x : V) (a b : Nat) :
    (forall Delta : QPos, alpha Delta x = qLin a b Delta) <-> alpha' x = vec2 b a := by
  constructor
  . intro h
    have hpair := qLin_inj (fun Delta => (hcorr x Delta).symm.trans (h Delta))
    funext i; cases i with | mk iv hi =>
      match iv with | 0 => exact hpair.2 | 1 => exact hpair.1
  . intro heq Delta
    rw [hcorr x Delta, heq]; rfl

/-- Canonical linear `Delta`-assignment corresponding to a 2D vector assignment `alpha'`. -/
def deltaAssignOfVec2 {V : Type} (alpha' : V -> Vec 2) : DeltaAssign V :=
  fun Delta x => qLin (alpha' x (Fin.mk 1 (by omega))) (alpha' x (Fin.mk 0 (by omega))) Delta

/-- `deltaAssignOfVec2 alpha'` corresponds to `alpha'`. -/
theorem deltaAssignOfVec2_corresponds {V : Type} (alpha' : V -> Vec 2) :
    CorrespondsAssign (deltaAssignOfVec2 alpha') alpha' := fun _ _ => rfl

/-- **Definition 19 (repaired per-variable scope; Moser-Schnabl-Waldmann 2008, Section 4):**
A `Delta`-assignment `alpha : QPos -> V -> QNN` is linear if for every variable `x` there exist
natural numbers `a_x, b_x : Nat` such that `alpha Delta x = a_x + b_x * Delta` for all `Delta`. -/
def IsLinearDeltaAssign {V : Type} (alpha : DeltaAssign V) : Prop :=
  forall x : V, exists a b : Nat, forall Delta : QPos, alpha Delta x = qLin a b Delta

/-- Every `deltaAssignOfVec2 alpha'` is a linear `Delta`-assignment. -/
theorem deltaAssignOfVec2_isLinear {V : Type} (alpha' : V -> Vec 2) :
    IsLinearDeltaAssign (deltaAssignOfVec2 alpha') :=
  fun x => Exists.intro (alpha' x (Fin.mk 1 (by omega)))
    (Exists.intro (alpha' x (Fin.mk 0 (by omega))) (fun _ => rfl))

/-- Linear-assignment CDA compatibility with a TRS `R` (Theorem 22). -/
def CDA.LinearCompatible {F V : Type} {ar : F -> Nat} (C : CDA F ar) (R : TRS F V) : Prop :=
  forall rl, R rl -> forall (alpha : DeltaAssign V), IsLinearDeltaAssign alpha ->
    forall Delta : QPos, deltaGt Delta (evalCDA C alpha rl.lhs Delta) (evalCDA C alpha rl.rhs Delta)

/-- Full CDA compatibility implies linear-assignment CDA compatibility. -/
theorem CDA.Compatible.toLinear {F V : Type} {ar : F -> Nat} {C : CDA F ar} {R : TRS F V}
    (hcomp : C.Compatible R) : C.LinearCompatible R :=
  fun rl hrl alpha _ Delta => hcomp rl hrl alpha Delta

/-- Choice-free finite-list extraction of a 2D vector assignment agreeing with a linear
`Delta`-assignment on every variable in `xs`. -/
theorem exists_vec2Assign_on_list {V : Type} [DecidableEq V] {alpha : DeltaAssign V}
    (hlin : IsLinearDeltaAssign alpha) :
    forall xs : List V, exists alpha' : V -> Vec 2,
      forall x, Membership.mem xs x -> forall Delta : QPos,
        alpha Delta x = qLin (alpha' x (Fin.mk 1 (by omega))) (alpha' x (Fin.mk 0 (by omega))) Delta
  | [] => Exists.intro (fun _ => vecZero 2) (fun _ h => by simp at h)
  | y :: ys => by
    cases hlin y with
    | intro a ha =>
      cases ha with
      | intro b hab =>
        cases exists_vec2Assign_on_list hlin ys with
        | intro alpha' hrest =>
          refine Exists.intro (fun z => match decEq z y with
            | isTrue _ => vec2 b a
            | isFalse _ => alpha' z) (fun x hx Delta => ?_)
          simp only [List.mem_cons] at hx
          dsimp only
          cases decEq x y with
          | isTrue heq => subst heq; exact hab Delta
          | isFalse hne =>
            cases hx with
            | inl heq => exact absurd heq hne
            | inr hm => exact hrest x hm Delta

/-! ### Correspondence Between `Delta^2`-Interpretations and 2D Matrix Interpretations -/

/-- No-zero-column guard on a 2D matrix interpretation (Theorem 22). -/
def NoZeroColumn {F : Type} {ar : F -> Nat} (A : MatrixInterp F ar 2 (by omega)) : Prop :=
  forall (f : F) (i : Fin (ar f)) (col : Fin 2),
    0 < A.mat f i (Fin.mk 0 (by omega)) col \/ 0 < A.mat f i (Fin.mk 1 (by omega)) col

/-- 2D matrix interpretation corresponding to a guarded `Delta^2`-interpretation `D` (Lemma 14):
`F_i = [[d_{(f,i)}, b_{(f,i)}], [c_{(f,i)}, a_{(f,i)}]]` and `f_vec = [h_f, g_f]^T`. -/
def Delta2Interp.toMatrixInterp {F : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (hmono : D.HasMonoGuard) : MatrixInterp F ar 2 (by omega) where
  mat := fun f i => mat2 (D.d f i) (D.b f i) (D.c f i) (D.a f i)
  const := fun f => vec2 (D.h f) (D.g f)
  topLeft_pos := hmono

/-- Every 2D matrix interpretation arising from a guarded `Delta^2`-interpretation has no zero column. -/
theorem delta2_toMatrixInterp_noZeroCol {F : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (hmono : D.HasMonoGuard) :
    NoZeroColumn (D.toMatrixInterp hmono) := by
  intro f i col
  cases col with | mk cv hcv =>
    match cv with
    | 0 => exact Or.inl (hmono f i)
    | 1 => exact (D.den_pos f i).symm

/-- Inverse construction (Theorem 22): every no-zero-column 2D matrix interpretation `A`
induces a corresponding `Delta^2`-interpretation. -/
def matrixInterp2_toDelta2 {F : Type} {ar : F -> Nat}
    (A : MatrixInterp F ar 2 (by omega)) (hnz : NoZeroColumn A) : Delta2Interp F ar where
  a := fun f i => A.mat f i (Fin.mk 1 (by omega)) (Fin.mk 1 (by omega))
  b := fun f i => A.mat f i (Fin.mk 0 (by omega)) (Fin.mk 1 (by omega))
  c := fun f i => A.mat f i (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega))
  d := fun f i => A.mat f i (Fin.mk 0 (by omega)) (Fin.mk 0 (by omega))
  g := fun f => A.const f (Fin.mk 1 (by omega))
  h := fun f => A.const f (Fin.mk 0 (by omega))
  den_pos := fun f i => (hnz f i (Fin.mk 1 (by omega))).symm
  num_pos := fun f i => Or.inr (A.topLeft_pos f i)

/-- The `Delta^2`-interpretation induced by any no-zero-column 2D matrix interpretation satisfies
the monotonicity guard `d_{(f,i)} >= 1`. -/
theorem matrixInterp2_toDelta2_hasMonoGuard {F : Type} {ar : F -> Nat}
    (A : MatrixInterp F ar 2 (by omega)) (hnz : NoZeroColumn A) :
    (matrixInterp2_toDelta2 A hnz).HasMonoGuard := A.topLeft_pos

/-- Round-trip identity: `toMatrixInterp` after `matrixInterp2_toDelta2` recovers `A`. -/
theorem toMatrixInterp_matrixInterp2_toDelta2 {F : Type} {ar : F -> Nat}
    (A : MatrixInterp F ar 2 (by omega)) (hnz : NoZeroColumn A) :
    (matrixInterp2_toDelta2 A hnz).toMatrixInterp (matrixInterp2_toDelta2_hasMonoGuard A hnz) = A := by
  cases A with
  | mk mat const topLeft_pos =>
    simp only [Delta2Interp.toMatrixInterp, matrixInterp2_toDelta2]
    congr 1
    . funext f i r c
      cases r with | mk rv hrv => cases c with | mk cv hcv =>
        match rv, cv with | 0, 0 | 0, 1 | 1, 0 | 1, 1 => rfl
    . funext f r
      cases r with | mk rv hrv => match rv with | 0 | 1 => rfl

/-- Round-trip identity: `matrixInterp2_toDelta2` after `toMatrixInterp` recovers `D`. -/
theorem matrixInterp2_toDelta2_toMatrixInterp {F : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (hmono : D.HasMonoGuard) :
    matrixInterp2_toDelta2 (D.toMatrixInterp hmono) (delta2_toMatrixInterp_noZeroCol D hmono) = D := by
  cases D; rfl

/-- Exact correspondence between `Delta`-restricted interpretations and 2D triangular matrix
interpretations (Section 4 and Conclusion diagram). -/
theorem deltaRestricted_iff_tmi2 {F : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (hmono : D.HasMonoGuard) :
    D.IsDeltaRestricted <-> (D.toMatrixInterp hmono).IsTMI := by
  constructor
  . intro hres f i
    exact isUpperTriangular_mat2 (hres.1 f i).1 (by rw [(hres.1 f i).2]; exact Nat.le_refl 1)
      (hres.2 f i)
  . intro htmi
    refine And.intro (fun f i => ?_) (fun f i => ?_)
    . have htri := htmi f i
      have hc : D.c f i = 0 := by
        simpa [Delta2Interp.toMatrixInterp, mat2] using
          htri.1 (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega)) Nat.zero_lt_one
      have hd_le : D.d f i <= 1 := by
        simpa [Delta2Interp.toMatrixInterp, mat2] using htri.2 (Fin.mk 0 (by omega))
      have hd_ge : 1 <= D.d f i := hmono f i
      exact And.intro hc (Nat.le_antisymm hd_le hd_ge)
    . simpa [Delta2Interp.toMatrixInterp, mat2] using (htmi f i).2 (Fin.mk 1 (by omega))

/-- Witness clarifying the Conclusion correspondence: a general guarded `Delta^2`-interpretation
corresponds to a general 2D monotone matrix interpretation, NOT necessarily a 2D TMI. -/
theorem delta2_general_not_tmi_witness :
    let D : Delta2Interp Lem10Sym lem10Ar :=
      { a := fun _ _ => 1, b := fun _ _ => 0, c := fun _ _ => 1, d := fun _ _ => 1,
        g := fun _ => 0, h := fun _ => 0,
        den_pos := fun _ _ => Or.inl Nat.zero_lt_one,
        num_pos := fun _ _ => Or.inr Nat.zero_lt_one }
    let hmono : D.HasMonoGuard := fun _ _ => Nat.le_refl 1
    Not (D.toMatrixInterp hmono).IsTMI := by
  intro D hmono htmi
  have hzero := (htmi .f (Fin.mk 0 Nat.zero_lt_one)).1
    (Fin.mk 1 (by omega)) (Fin.mk 0 (by omega)) Nat.zero_lt_one
  exact Nat.one_ne_zero hzero

/-! ### Lemma 14, Example 15, and Repaired Theorem 16 -/

/-- **Lemma 14 (Evaluation Form; Moser-Schnabl-Waldmann 2008, Section 4):**
For any guarded `Delta^2`-interpretation `D`, corresponding 2D matrix interpretation
`A = D.toMatrixInterp hmono`, and corresponding assignments `(alpha, alpha')`, every term `t`
satisfies `[alpha, Delta]_C(t) = ([alpha']_A(t))_1 + ([alpha']_A(t))_0 * Delta`. -/
theorem lemma14_delta2_matrix_eval {F V : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (hmono : D.HasMonoGuard)
    {alpha : DeltaAssign V} {alpha' : V -> Vec 2} (hcorr : CorrespondsAssign alpha alpha') :
    forall (t : Term F V) (Delta : QPos),
      evalCDA D.toCDA alpha t Delta =
        qLin (eval (D.toMatrixInterp hmono).toOrderedAlgebra alpha' t (Fin.mk 1 (by omega)))
             (eval (D.toMatrixInterp hmono).toOrderedAlgebra alpha' t (Fin.mk 0 (by omega)))
             Delta := by
  let A := D.toMatrixInterp hmono
  intro t
  induction t using Term.ind with
  | hvar x => intro Delta; simp only [evalCDA_var, eval_var]; exact hcorr x Delta
  | happ f ts ih =>
    intro Delta
    rw [evalCDA_app, MatrixInterp.eval_app_eq]
    have haux : forall (is : List (Fin (ar f))) (us : List (Term F V)),
        (forall u, Membership.mem us u -> forall D',
          evalCDA D.toCDA alpha u D' =
            qLin (eval A.toOrderedAlgebra alpha' u (Fin.mk 1 (by omega)))
                 (eval A.toOrderedAlgebra alpha' u (Fin.mk 0 (by omega))) D') ->
        evalDelta2List Delta (is.map (fun i => (D.a f i, D.b f i)))
          (evalCDA.evalCDAList D.toCDA alpha (is.map (D.toCDA.param f)) us Delta) =
        qLin (evalMatList (is.map (A.mat f)) (us.map (eval A.toOrderedAlgebra alpha'))
                (Fin.mk 1 (by omega)))
             (evalMatList (is.map (A.mat f)) (us.map (eval A.toOrderedAlgebra alpha'))
                (Fin.mk 0 (by omega))) Delta := by
      intro is us
      induction is generalizing us with
      | nil =>
        intro _; cases us <;>
          simp [evalDelta2List, evalMatList, vecZero, qLin, QNN.zero_mul, QNN.add_zero]
      | cons i is ihi =>
        intro hus
        cases us with
        | nil =>
          simp [evalCDA.evalCDAList, evalDelta2List, evalMatList, vecZero, qLin,
            QNN.zero_mul, QNN.add_zero]
        | cons u us =>
          simp only [List.map_cons, evalCDA.evalCDAList, evalDelta2List, evalMatList, vecAdd]
          rw [hus u (by simp) (D.toCDA.param f i Delta),
            ihi us (fun v hv => hus v (by simp [hv]))]
          have hstep := qLin_delta2_step (D.a f i) (D.b f i) (D.c f i) (D.d f i)
            (eval A.toOrderedAlgebra alpha' u (Fin.mk 1 (by omega)))
            (eval A.toOrderedAlgebra alpha' u (Fin.mk 0 (by omega)))
            Delta (qLin_pos_of_or (D.den_pos f i) Delta) (qLin_pos_of_or (D.num_pos f i) Delta)
          change QNN.add (QNN.mul (qLin (D.a f i) (D.b f i) Delta)
            (qLin (eval A.toOrderedAlgebra alpha' u (Fin.mk 1 (by omega)))
                  (eval A.toOrderedAlgebra alpha' u (Fin.mk 0 (by omega)))
                  (Subtype.mk (QNN.div (qLin (D.c f i) (D.d f i) Delta)
                    (qLin (D.a f i) (D.b f i) Delta))
                    (QNN.pos_div (qLin_pos_of_or (D.num_pos f i) Delta)
                      (qLin_pos_of_or (D.den_pos f i) Delta))))) _ = _
          rw [hstep, qLin_add]
          have hm0 : matVec (A.mat f i) (eval A.toOrderedAlgebra alpha' u) (Fin.mk 0 (by omega)) =
              D.d f i * eval A.toOrderedAlgebra alpha' u (Fin.mk 0 (by omega)) +
              D.b f i * eval A.toOrderedAlgebra alpha' u (Fin.mk 1 (by omega)) := by
            simp only [matVec, finSum_two, A, Delta2Interp.toMatrixInterp, mat2]
          have hm1 : matVec (A.mat f i) (eval A.toOrderedAlgebra alpha' u) (Fin.mk 1 (by omega)) =
              D.c f i * eval A.toOrderedAlgebra alpha' u (Fin.mk 0 (by omega)) +
              D.a f i * eval A.toOrderedAlgebra alpha' u (Fin.mk 1 (by omega)) := by
            simp only [matVec, finSum_two, A, Delta2Interp.toMatrixInterp, mat2]
          rw [hm0, hm1]
    change QNN.add (evalDelta2List Delta (D.coeffList f)
      (evalCDA.evalCDAList D.toCDA alpha (D.toCDA.paramList f) ts Delta))
      (qLin (D.g f) (D.h f) Delta) = _
    unfold Delta2Interp.coeffList CDA.paramList MatrixInterp.matList
    rw [haux (List.finRange (ar f)) ts (fun u hu => ih u hu), qLin_add]
    simp only [vecAdd, A, Delta2Interp.toMatrixInterp, vec2]

/-- **Lemma 14 (Biconditional Form; Moser-Schnabl-Waldmann 2008, Section 4):**
Under corresponding assignments `(alpha, alpha')`, `[alpha, Delta]_C(t) = s1 + s2 * Delta` for
all `Delta : QPos` iff `[alpha']_A(t) = [s2, s1]^T`. -/
theorem lemma14_iff {F V : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (hmono : D.HasMonoGuard)
    {alpha : DeltaAssign V} {alpha' : V -> Vec 2} (hcorr : CorrespondsAssign alpha alpha')
    (t : Term F V) (s1 s2 : Nat) :
    (forall Delta : QPos, evalCDA D.toCDA alpha t Delta = qLin s1 s2 Delta) <->
      eval (D.toMatrixInterp hmono).toOrderedAlgebra alpha' t = vec2 s2 s1 := by
  constructor
  . intro h
    have hpair := qLin_inj (fun Delta =>
      (lemma14_delta2_matrix_eval D hmono hcorr t Delta).symm.trans (h Delta))
    funext i; cases i with | mk iv hi =>
      match iv with | 0 => exact hpair.2 | 1 => exact hpair.1
  . intro heq Delta
    rw [lemma14_delta2_matrix_eval D hmono hcorr t Delta, heq]; rfl

/-- `Delta`-restricted interpretation `C` of Examples 11 and 12 (p. 310):
`op_C[Delta](x, y) = (1 + Delta) * x + y + 1`, `op_C^1(Delta) = Delta / (1 + Delta)`,
`op_C^2(Delta) = Delta`, `c_C[Delta] = 0`. -/
def ex11Delta2 : Delta2Interp Ex4Sym ex4Ar where
  a := fun _ _ => 1
  b := fun f i => match f, i.val with | .op, 0 => 1 | _, _ => 0
  c := fun _ _ => 0
  d := fun _ _ => 1
  g := fun f => match f with | .op => 1 | .c => 0
  h := fun _ => 0
  den_pos := fun _ _ => Or.inl Nat.zero_lt_one
  num_pos := fun _ _ => Or.inr Nat.zero_lt_one

/-- **Example 12:** `ex11Delta2` is a `Delta`-restricted interpretation. -/
theorem ex11Delta2_isDeltaRestricted : ex11Delta2.IsDeltaRestricted :=
  And.intro (fun _ _ => And.intro rfl rfl) (fun _ _ => Nat.le_refl 1)

/-- **Example 15 (Moser-Schnabl-Waldmann 2008, Section 4):**
The 2D matrix interpretation corresponding to `ex11Delta2` is literally `ex4TMI`. -/
theorem ex15_corresponds :
    ex11Delta2.toMatrixInterp ex11Delta2_isDeltaRestricted.hasMonoGuard = ex4TMI := by
  unfold Delta2Interp.toMatrixInterp ex11Delta2 ex4TMI
  congr 1
  . funext f i r c
    cases f with
    | op => cases i with | mk iv hiv => match iv with | 0 | 1 => rfl
    | c => exact absurd i.isLt (Nat.not_lt_zero _)
  . funext f r; cases f <;> rfl

/-- **Repaired Theorem 16 (Linear-Assignment Form; Moser-Schnabl-Waldmann 2008, Section 4):**
If a guarded `Delta^2`-interpretation `D` is compatible with a TRS `R` on all linear
`Delta`-assignments, then its corresponding 2D matrix interpretation `D.toMatrixInterp hmono`
is compatible with `R`. -/
theorem theorem16_linear_compat_implies_matrix2_compat {F V : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (hmono : D.HasMonoGuard) {R : TRS F V}
    (hcomp : D.toCDA.LinearCompatible R) :
    MatrixCompat (D.toMatrixInterp hmono) R := by
  intro rl hrl alpha'
  have hgt := fun Delta => hcomp rl hrl (deltaAssignOfVec2 alpha')
    (deltaAssignOfVec2_isLinear alpha') Delta
  have hlin : forall Delta : QPos,
      deltaGt Delta
        (qLin (eval (D.toMatrixInterp hmono).toOrderedAlgebra alpha' rl.lhs (Fin.mk 1 (by omega)))
              (eval (D.toMatrixInterp hmono).toOrderedAlgebra alpha' rl.lhs (Fin.mk 0 (by omega)))
              Delta)
        (qLin (eval (D.toMatrixInterp hmono).toOrderedAlgebra alpha' rl.rhs (Fin.mk 1 (by omega)))
              (eval (D.toMatrixInterp hmono).toOrderedAlgebra alpha' rl.rhs (Fin.mk 0 (by omega)))
              Delta) := by
    intro Delta
    rw [<- lemma14_delta2_matrix_eval D hmono (deltaAssignOfVec2_corresponds alpha') rl.lhs Delta,
        <- lemma14_delta2_matrix_eval D hmono (deltaAssignOfVec2_corresponds alpha') rl.rhs Delta]
    exact hgt Delta
  have hcoef := (qLin_deltaGt_iff _ _ _ _).mp hlin
  refine And.intro hcoef.2 (fun i => ?_)
  cases i with | mk iv hiv =>
    match iv with
    | 0 => exact Nat.le_of_lt hcoef.2
    | 1 => exact hcoef.1

/-- **Repaired Theorem 16 (Full Compatibility Form; Moser-Schnabl-Waldmann 2008, Section 4):**
If a guarded `Delta^2`-interpretation `D` is compatible with a TRS `R`, then its corresponding
2D matrix interpretation is compatible with `R`. -/
theorem theorem16_delta2_implies_matrix2_compat {F V : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (hmono : D.HasMonoGuard) {R : TRS F V}
    (hcomp : D.toCDA.Compatible R) :
    MatrixCompat (D.toMatrixInterp hmono) R :=
  theorem16_linear_compat_implies_matrix2_compat D hmono hcomp.toLinear

/-! ### Corollary 17 and Tightness Witnesses -/

/-- **Corollary 17 (Exponential Bound for `Delta`-Linear Interpretations):**
Every uniformly bounded `Delta`-linear interpretation compatible with `R` certifies termination
and an exponential derivational complexity bound `2^(K * n)`. -/
theorem corollary17_deltaLinear_exp {F V : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (hlin : D.IsDeltaLinear)
    (B : BoundedMatrixInterp (D.toMatrixInterp hlin.hasMonoGuard))
    {R : TRS F V} (hcomp : D.toCDA.Compatible R) :
    TerminatingWF ar R /\ exists K : Nat, DerivCompLe ar R (fun n => 2 ^ (K * n)) :=
  general_matrix_exp_derivational_complexity (D.toMatrixInterp hlin.hasMonoGuard) B
    (theorem16_delta2_implies_matrix2_compat D hlin.hasMonoGuard hcomp)

/-- **Corollary 17 (Quadratic Bound for `Delta`-Restricted Interpretations):**
Every uniformly bounded `Delta`-restricted interpretation compatible with `R` certifies
termination and a quadratic derivational complexity bound `C * n^2`. -/
theorem corollary17_deltaRestricted_quad {F V : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (hres : D.IsDeltaRestricted)
    (B : BoundedMatrixInterp (D.toMatrixInterp hres.hasMonoGuard))
    {R : TRS F V} (hcomp : D.toCDA.Compatible R) :
    TerminatingWF ar R /\ exists C : Nat, DerivCompLe ar R (fun n => C * n ^ 2) :=
  theorem6_tmi_poly_derivational_complexity (D.toMatrixInterp hres.hasMonoGuard)
    ((deltaRestricted_iff_tmi2 D hres.hasMonoGuard).mp hres) B
    (theorem16_delta2_implies_matrix2_compat D hres.hasMonoGuard hcomp)

/-- Signature `{a, b, c}` for the quadratic tightness witness of Corollary 17. -/
inductive QuadSym : Type where | a | b | c deriving DecidableEq

/-- Arity map for `QuadSym` (`a` and `b` unary, `c` constant). -/
def quadAr : QuadSym -> Nat | .a => 1 | .b => 1 | .c => 0

/-- Quadratic-tightness TRS `{ a(b(x)) -> b(a(x)) }`. -/
def quadTRS : TRS QuadSym Nat := fun rl =>
  rl = { lhs := .app .a [.app .b [.var 0]], rhs := .app .b [.app .a [.var 0]] }

/-- `Delta`-restricted interpretation for `quadTRS`:
`a_C(Delta, z) = (1 + Delta) * z`, `b_C(Delta, z) = z + 1`, `c_C(Delta) = 0`. -/
def quadDelta2 : Delta2Interp QuadSym quadAr where
  a := fun _ _ => 1
  b := fun f _ => match f with | .a => 1 | .b => 0 | .c => 0
  c := fun _ _ => 0
  d := fun _ _ => 1
  g := fun f => match f with | .b => 1 | _ => 0
  h := fun _ => 0
  den_pos := fun _ _ => Or.inl Nat.zero_lt_one
  num_pos := fun _ _ => Or.inr Nat.zero_lt_one

/-- `quadDelta2` is `Delta`-restricted. -/
theorem quadDelta2_isDeltaRestricted : quadDelta2.IsDeltaRestricted :=
  And.intro (fun _ _ => And.intro rfl rfl) (fun _ _ => Nat.le_refl 1)

/-- Full arbitrary-`alpha` CDA compatibility of `quadDelta2` with `quadTRS`. -/
theorem quadDelta2_compat : quadDelta2.toCDA.Compatible quadTRS := by
  intro rl hrl alpha Delta; subst hrl
  have hcl_a : quadDelta2.coeffList .a = [(1, 1)] := rfl
  have hcl_b : quadDelta2.coeffList .b = [(1, 0)] := rfl
  have hpl_a : quadDelta2.toCDA.paramList .a =
      [quadDelta2.toCDA.param .a (Fin.mk 0 Nat.zero_lt_one)] := rfl
  have hpl_b : quadDelta2.toCDA.paramList .b =
      [quadDelta2.toCDA.param .b (Fin.mk 0 Nat.zero_lt_one)] := rfl
  have hpar_b : forall D' : QPos,
      quadDelta2.toCDA.param .b (Fin.mk 0 Nat.zero_lt_one) D' = D' := by
    intro D'; apply Subtype.ext
    change QNN.div (qLin 0 1 D') (qLin 1 0 D') = D'.val
    unfold qLin; rw [QNN.zero_add, QNN.one_mul, QNN.zero_mul, QNN.add_zero, QNN.div_one]
  let d' := quadDelta2.toCDA.param .a (Fin.mk 0 Nat.zero_lt_one) Delta
  have hlhs : evalCDA quadDelta2.toCDA alpha (.app .a [.app .b [.var 0]]) Delta =
      QNN.add (QNN.mul (qLin 1 1 Delta) (alpha d' 0)) (qLin 1 1 Delta) := by
    rw [Delta2Interp.evalCDA_app, hpl_a, hcl_a]
    simp only [evalCDA.evalCDAList]
    rw [Delta2Interp.evalCDA_app, hpl_b, hcl_b]
    simp only [evalCDA.evalCDAList, evalCDA_var, hpar_b, evalDelta2List]
    change QNN.add (QNN.add (QNN.mul (qLin 1 1 Delta)
      (QNN.add (QNN.add (QNN.mul (qLin 1 0 d') (alpha d' 0)) (QNN.ofNat 0)) (qLin 1 0 d')))
      (QNN.ofNat 0)) (qLin 0 0 Delta) = _
    have hq00 : qLin 0 0 Delta = QNN.ofNat 0 := by unfold qLin; rw [QNN.zero_mul, QNN.add_zero]
    have hq10_d' : qLin 1 0 d' = QNN.ofNat 1 := by unfold qLin; rw [QNN.zero_mul, QNN.add_zero]
    rw [hq00, hq10_d', QNN.add_zero, QNN.add_zero, QNN.add_zero, QNN.one_mul, QNN.mul_add,
      QNN.mul_one]
  have hrhs : evalCDA quadDelta2.toCDA alpha (.app .b [.app .a [.var 0]]) Delta =
      QNN.add (QNN.mul (qLin 1 1 Delta) (alpha d' 0)) (QNN.ofNat 1) := by
    rw [Delta2Interp.evalCDA_app, hpl_b, hcl_b]
    simp only [evalCDA.evalCDAList, hpar_b]
    rw [Delta2Interp.evalCDA_app, hpl_a, hcl_a]
    simp only [evalCDA.evalCDAList, evalCDA_var, evalDelta2List]
    change QNN.add (QNN.add (QNN.mul (qLin 1 0 Delta)
      (QNN.add (QNN.add (QNN.mul (qLin 1 1 Delta) (alpha d' 0)) (QNN.ofNat 0)) (qLin 0 0 Delta)))
      (QNN.ofNat 0)) (qLin 1 0 Delta) = _
    have hq00 : qLin 0 0 Delta = QNN.ofNat 0 := by unfold qLin; rw [QNN.zero_mul, QNN.add_zero]
    have hq10 : qLin 1 0 Delta = QNN.ofNat 1 := by unfold qLin; rw [QNN.zero_mul, QNN.add_zero]
    rw [hq00, hq10, QNN.add_zero, QNN.add_zero, QNN.add_zero, QNN.one_mul]
  unfold deltaGt; rw [hlhs, hrhs]
  have h1D : QNN.add (QNN.ofNat 1) Delta.val = qLin 1 1 Delta := by
    unfold qLin; rw [QNN.one_mul]
  rw [QNN.add_assoc, h1D]; exact QNN.le_refl _

/-- Iterate a unary symbol `f` `k` times over a base term `t`. -/
def iterUnary {F V : Type} (f : F) : Nat -> Term F V -> Term F V
  | 0, t => t
  | k + 1, t => .app f [iterUnary f k t]

/-- Size of `iterUnary f k t` is `k + t.size`. -/
theorem iterUnary_size {F V : Type} (f : F) (t : Term F V) :
    forall k : Nat, (iterUnary f k t).size = k + t.size
  | 0 => by simp [iterUnary]
  | k + 1 => by
    simp only [iterUnary, Term.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      iterUnary_size f t k]; omega

/-- `iterUnary f k t` preserves `WellArity` when `ar f = 1`. -/
theorem iterUnary_wellArity {F V : Type} {ar : F -> Nat} {f : F} (hf : ar f = 1)
    {t : Term F V} (ht : t.WellArity ar) :
    forall k : Nat, (iterUnary f k t).WellArity ar
  | 0 => ht
  | k + 1 =>
    Term.WellArity.app (by simp [hf]) (fun u hu => by
      simp only [List.mem_singleton] at hu; rw [hu]; exact iterUnary_wellArity hf ht k)

/-- Single sweep: `a(b^k(t)) ->^k b^k(a(t))` in `quadTRS`. -/
theorem quad_sweep_one (t : Term QuadSym Nat) (ht : t.WellArity quadAr) :
    forall k : Nat,
      RedN (StepWF quadAr quadTRS) k (.app .a [iterUnary .b k t])
        (iterUnary .b k (.app .a [t]))
  | 0 => RedN.zero _
  | k + 1 => by
    have hwf_src : (Term.app .a [iterUnary .b (k + 1) t]).WellArity quadAr :=
      Term.WellArity.app rfl (fun u hu => by
        simp only [List.mem_singleton] at hu; rw [hu]
        exact iterUnary_wellArity (f := .b) rfl ht (k + 1))
    have hstep1 : StepWF quadAr quadTRS
        (.app .a [.app .b [iterUnary .b k t]]) (.app .b [.app .a [iterUnary .b k t]]) :=
      And.intro hwf_src
        (Exists.intro { lhs := .app .a [.app .b [.var 0]], rhs := .app .b [.app .a [.var 0]] }
          (Exists.intro .hole (Exists.intro (fun _ => iterUnary .b k t)
            (And.intro rfl (And.intro (by simp [Ctx.fill])
              (by simp [Ctx.fill]))))))
    have hctx : (Ctx.app .b [] .hole [] : Ctx QuadSym Nat).WellArity quadAr :=
      Ctx.WellArity.app rfl (fun _ h => by simp at h) Ctx.WellArity.hole (fun _ h => by simp at h)
    have hrest := RedN.stepWF_ctx hctx (quad_sweep_one t ht k)
    exact RedN.succ hstep1 hrest

/-- Full sweep: `a^m(b^k(t)) ->^(m * k) b^k(a^m(t))` in `quadTRS`. -/
theorem quad_sweep_many (k : Nat) (t : Term QuadSym Nat) (ht : t.WellArity quadAr) :
    forall m : Nat,
      RedN (StepWF quadAr quadTRS) (m * k) (iterUnary .a m (iterUnary .b k t))
        (iterUnary .b k (iterUnary .a m t))
  | 0 => by simp only [Nat.zero_mul, iterUnary]; exact RedN.zero _
  | m + 1 => by
    have hctx : (Ctx.app .a [] .hole [] : Ctx QuadSym Nat).WellArity quadAr :=
      Ctx.WellArity.app rfl (fun _ h => by simp at h) Ctx.WellArity.hole (fun _ h => by simp at h)
    have h1 := RedN.stepWF_ctx hctx (quad_sweep_many k t ht m)
    have h2 := quad_sweep_one (iterUnary .a m t) (iterUnary_wellArity (f := .a) rfl ht m) k
    have htot := RedN.trans h1 h2
    rw [Nat.succ_mul]; exact htot

/-- **Corollary 17 Quadratic Tightness:** `quadTRS` admits a `Delta`-restricted interpretation
(`dc(n) = O(n^2)`) and witnesses exact quadratic derivations of length `((n - 1) / 2)^2` for
all `n >= 3`. -/
theorem corollary17_quad_tight :
    quadDelta2.IsDeltaRestricted /\
    quadDelta2.toCDA.Compatible quadTRS /\
    (exists C : Nat, DerivCompLe quadAr quadTRS (fun n => C * n ^ 2)) /\
    DerivCompLower quadAr quadTRS 3 (fun n => ((n - 1) / 2) ^ 2) := by
  let B := boundedMatrixInterp_of_finiteSig
    (quadDelta2.toMatrixInterp quadDelta2_isDeltaRestricted.hasMonoGuard)
    [.a, .b, .c] (fun f => by cases f <;> simp)
  have hup := (corollary17_deltaRestricted_quad quadDelta2 quadDelta2_isDeltaRestricted B
    quadDelta2_compat).2
  refine And.intro quadDelta2_isDeltaRestricted (And.intro quadDelta2_compat (And.intro hup ?_))
  intro n hn
  let m : Nat := (n - 1) / 2
  have hc_wf : (Term.app .c [] : Term QuadSym Nat).WellArity quadAr :=
    Term.WellArity.app rfl (fun _ h => by simp at h)
  let s : Term QuadSym Nat := iterUnary .a m (iterUnary .b m (.app .c []))
  let t : Term QuadSym Nat := iterUnary .b m (iterUnary .a m (.app .c []))
  refine Exists.intro s (Exists.intro t (And.intro ?_ (And.intro ?_ ?_)))
  . exact iterUnary_wellArity (f := .a) rfl (iterUnary_wellArity (f := .b) rfl hc_wf m) m
  . simp only [s, iterUnary_size, Term.size, List.map_nil, List.sum_nil]; omega
  . dsimp only
    have hred := quad_sweep_many m (.app .c []) hc_wf m
    have hsq : ((n - 1) / 2) ^ 2 = m * m := by simp [m, Nat.pow_succ]
    rw [hsq]; exact hred

/-- Signature `{d, s, c}` for the exponential tightness witness of Corollary 17. -/
inductive ExpSym : Type where | d | s | c deriving DecidableEq

/-- Arity map for `ExpSym` (`d` and `s` unary, `c` constant). -/
def expAr : ExpSym -> Nat | .d => 1 | .s => 1 | .c => 0

/-- Exponential-tightness TRS `{ d(s(x)) -> s(s(d(x))) }`. -/
def expTRS : TRS ExpSym Nat := fun rl =>
  rl = { lhs := .app .d [.app .s [.var 0]], rhs := .app .s [.app .s [.app .d [.var 0]]] }

/-- `Delta`-linear interpretation for `expTRS`:
`d_C(Delta, z) = (2 + Delta) * z`, `s_C(Delta, z) = z + 1`, `c_C(Delta) = 0`. -/
def expDelta2 : Delta2Interp ExpSym expAr where
  a := fun f _ => match f with | .d => 2 | _ => 1
  b := fun f _ => match f with | .d => 1 | _ => 0
  c := fun _ _ => 0
  d := fun _ _ => 1
  g := fun f => match f with | .s => 1 | _ => 0
  h := fun _ => 0
  den_pos := fun f _ => by cases f <;> exact Or.inl (by dsimp; omega)
  num_pos := fun _ _ => Or.inr Nat.zero_lt_one

/-- `expDelta2` is `Delta`-linear. -/
theorem expDelta2_isDeltaLinear : expDelta2.IsDeltaLinear := fun _ _ => And.intro rfl rfl

/-- Full arbitrary-`alpha` CDA compatibility of `expDelta2` with `expTRS`. -/
theorem expDelta2_compat : expDelta2.toCDA.Compatible expTRS := by
  intro rl hrl alpha Delta; subst hrl
  have hcl_d : expDelta2.coeffList .d = [(2, 1)] := rfl
  have hcl_s : expDelta2.coeffList .s = [(1, 0)] := rfl
  have hpl_d : expDelta2.toCDA.paramList .d =
      [expDelta2.toCDA.param .d (Fin.mk 0 Nat.zero_lt_one)] := rfl
  have hpl_s : expDelta2.toCDA.paramList .s =
      [expDelta2.toCDA.param .s (Fin.mk 0 Nat.zero_lt_one)] := rfl
  have hpar_s : forall D' : QPos,
      expDelta2.toCDA.param .s (Fin.mk 0 Nat.zero_lt_one) D' = D' := by
    intro D'; apply Subtype.ext
    change QNN.div (qLin 0 1 D') (qLin 1 0 D') = D'.val
    unfold qLin; rw [QNN.zero_add, QNN.one_mul, QNN.zero_mul, QNN.add_zero, QNN.div_one]
  let d' := expDelta2.toCDA.param .d (Fin.mk 0 Nat.zero_lt_one) Delta
  have hlhs : evalCDA expDelta2.toCDA alpha (.app .d [.app .s [.var 0]]) Delta =
      QNN.add (QNN.mul (qLin 2 1 Delta) (alpha d' 0)) (qLin 2 1 Delta) := by
    rw [Delta2Interp.evalCDA_app, hpl_d, hcl_d]
    simp only [evalCDA.evalCDAList]
    rw [Delta2Interp.evalCDA_app, hpl_s, hcl_s]
    simp only [evalCDA.evalCDAList, evalCDA_var, hpar_s, evalDelta2List]
    change QNN.add (QNN.add (QNN.mul (qLin 2 1 Delta)
      (QNN.add (QNN.add (QNN.mul (qLin 1 0 d') (alpha d' 0)) (QNN.ofNat 0)) (qLin 1 0 d')))
      (QNN.ofNat 0)) (qLin 0 0 Delta) = _
    have hq00 : qLin 0 0 Delta = QNN.ofNat 0 := by unfold qLin; rw [QNN.zero_mul, QNN.add_zero]
    have hq10_d' : qLin 1 0 d' = QNN.ofNat 1 := by unfold qLin; rw [QNN.zero_mul, QNN.add_zero]
    rw [hq00, hq10_d', QNN.add_zero, QNN.add_zero, QNN.add_zero, QNN.one_mul, QNN.mul_add,
      QNN.mul_one]
  have hrhs : evalCDA expDelta2.toCDA alpha (.app .s [.app .s [.app .d [.var 0]]]) Delta =
      QNN.add (QNN.mul (qLin 2 1 Delta) (alpha d' 0)) (QNN.ofNat 2) := by
    rw [Delta2Interp.evalCDA_app, hpl_s, hcl_s]
    simp only [evalCDA.evalCDAList, hpar_s]
    rw [Delta2Interp.evalCDA_app, hpl_s, hcl_s]
    simp only [evalCDA.evalCDAList, hpar_s]
    rw [Delta2Interp.evalCDA_app, hpl_d, hcl_d]
    simp only [evalCDA.evalCDAList, evalCDA_var, evalDelta2List]
    change QNN.add (QNN.add (QNN.mul (qLin 1 0 Delta)
      (QNN.add (QNN.add (QNN.mul (qLin 1 0 Delta)
        (QNN.add (QNN.add (QNN.mul (qLin 2 1 Delta) (alpha d' 0)) (QNN.ofNat 0)) (qLin 0 0 Delta)))
        (QNN.ofNat 0)) (qLin 1 0 Delta))) (QNN.ofNat 0)) (qLin 1 0 Delta) = _
    have hq00 : qLin 0 0 Delta = QNN.ofNat 0 := by unfold qLin; rw [QNN.zero_mul, QNN.add_zero]
    have hq10 : qLin 1 0 Delta = QNN.ofNat 1 := by unfold qLin; rw [QNN.zero_mul, QNN.add_zero]
    rw [hq00, hq10, QNN.add_zero, QNN.add_zero, QNN.add_zero, QNN.add_zero, QNN.one_mul,
      QNN.one_mul, QNN.add_assoc, <- QNN.ofNat_add 1 1]
  unfold deltaGt; rw [hlhs, hrhs]
  have h2D : QNN.add (QNN.ofNat 2) Delta.val = qLin 2 1 Delta := by
    unfold qLin; rw [QNN.one_mul]
  rw [QNN.add_assoc, h2D]; exact QNN.le_refl _

/-- Single doubling pass: `d(s^k(t)) ->^k s^(2 * k)(d(t))` in `expTRS`. -/
theorem exp_pass_one (t : Term ExpSym Nat) (ht : t.WellArity expAr) :
    forall k : Nat,
      RedN (StepWF expAr expTRS) k (.app .d [iterUnary .s k t])
        (iterUnary .s (2 * k) (.app .d [t]))
  | 0 => RedN.zero _
  | k + 1 => by
    have hwf_src : (Term.app .d [iterUnary .s (k + 1) t]).WellArity expAr :=
      Term.WellArity.app rfl (fun u hu => by
        simp only [List.mem_singleton] at hu; rw [hu]
        exact iterUnary_wellArity (f := .s) rfl ht (k + 1))
    have hstep1 : StepWF expAr expTRS
        (.app .d [.app .s [iterUnary .s k t]])
        (.app .s [.app .s [.app .d [iterUnary .s k t]]]) :=
      And.intro hwf_src
        (Exists.intro
          { lhs := .app .d [.app .s [.var 0]], rhs := .app .s [.app .s [.app .d [.var 0]]] }
          (Exists.intro .hole (Exists.intro (fun _ => iterUnary .s k t)
            (And.intro rfl (And.intro (by simp [Ctx.fill])
              (by simp [Ctx.fill]))))))
    have hctx : (Ctx.app .s [] (.app .s [] .hole []) [] : Ctx ExpSym Nat).WellArity expAr :=
      Ctx.WellArity.app rfl (fun _ h => by simp at h)
        (Ctx.WellArity.app rfl (fun _ h => by simp at h) Ctx.WellArity.hole
          (fun _ h => by simp at h)) (fun _ h => by simp at h)
    have hrest := RedN.stepWF_ctx hctx (exp_pass_one t ht k)
    have htarget : (Ctx.app .s [] (.app .s [] .hole []) []).fill (iterUnary .s (2 * k) (.app .d [t])) =
        iterUnary .s (2 * (k + 1)) (.app .d [t]) := by
      simp only [Ctx.fill, List.nil_append]
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 from by omega]; rfl
    rw [htarget] at hrest
    exact RedN.succ hstep1 hrest

/-- Iterated doubling: `d^m(s^k(t)) ->^(k * (2^m - 1)) s^(k * 2^m)(d^m(t))` in `expTRS`. -/
theorem exp_doubling (k : Nat) (t : Term ExpSym Nat) (ht : t.WellArity expAr) :
    forall m : Nat,
      RedN (StepWF expAr expTRS) (k * (2 ^ m - 1)) (iterUnary .d m (iterUnary .s k t))
        (iterUnary .s (k * 2 ^ m) (iterUnary .d m t))
  | 0 => by simp only [Nat.pow_zero, Nat.sub_self, Nat.mul_zero, Nat.mul_one, iterUnary]; exact RedN.zero _
  | m + 1 => by
    have hctx : (Ctx.app .d [] .hole [] : Ctx ExpSym Nat).WellArity expAr :=
      Ctx.WellArity.app rfl (fun _ h => by simp at h) Ctx.WellArity.hole (fun _ h => by simp at h)
    have h1 := RedN.stepWF_ctx hctx (exp_doubling k t ht m)
    have h2 := exp_pass_one (iterUnary .d m t) (iterUnary_wellArity (f := .d) rfl ht m) (k * 2 ^ m)
    have htot := RedN.trans h1 h2
    have hlen : k * (2 ^ m - 1) + k * 2 ^ m = k * (2 ^ (m + 1) - 1) := by
      have hp : 1 <= 2 ^ m := Nat.one_le_pow m 2 (by omega)
      rw [<- Nat.mul_add, Nat.pow_succ]; congr 1; omega
    have hexp : 2 * (k * 2 ^ m) = k * 2 ^ (m + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [hlen, hexp] at htot; exact htot

/-- **Corollary 17 Exponential Tightness:** `expTRS` admits a `Delta`-linear interpretation
(`dc(n) = 2^(O(n))`) and witnesses exact exponential derivations of length `2^(n - 2) - 1`
for all `n >= 2`. -/
theorem corollary17_exp_tight :
    expDelta2.IsDeltaLinear /\
    expDelta2.toCDA.Compatible expTRS /\
    (exists K : Nat, DerivCompLe expAr expTRS (fun n => 2 ^ (K * n))) /\
    DerivCompLower expAr expTRS 2 (fun n => 2 ^ (n - 2) - 1) := by
  let B := boundedMatrixInterp_of_finiteSig
    (expDelta2.toMatrixInterp expDelta2_isDeltaLinear.hasMonoGuard)
    [.d, .s, .c] (fun f => by cases f <;> simp)
  have hup := (corollary17_deltaLinear_exp expDelta2 expDelta2_isDeltaLinear B expDelta2_compat).2
  refine And.intro expDelta2_isDeltaLinear (And.intro expDelta2_compat (And.intro hup ?_))
  intro n hn
  let m : Nat := n - 2
  have hc_wf : (Term.app .c [] : Term ExpSym Nat).WellArity expAr :=
    Term.WellArity.app rfl (fun _ h => by simp at h)
  let s : Term ExpSym Nat := iterUnary .d m (iterUnary .s 1 (.app .c []))
  let t : Term ExpSym Nat := iterUnary .s (2 ^ m) (iterUnary .d m (.app .c []))
  refine Exists.intro s (Exists.intro t (And.intro ?_ (And.intro ?_ ?_)))
  . exact iterUnary_wellArity (f := .d) rfl (iterUnary_wellArity (f := .s) rfl hc_wf 1) m
  . simp only [s, iterUnary_size, Term.size, List.map_nil, List.sum_nil]; omega
  . dsimp only; simpa [s, t, m] using exp_doubling 1 (.app .c []) hc_wf m

/-! ### Example 18, Per-Variable Scope Counterexample, Lemma 21, Theorem 22, and Example 20 -/

/-- Non-linear `Delta`-assignment of Example 18 (`alpha(Delta, 0) = Delta^2`, `0` elsewhere). -/
def ex18Assign : DeltaAssign Nat :=
  fun Delta x => match x with | 0 => QNN.mul Delta.val Delta.val | _ => QNN.ofNat 0

/-- **Example 18 (Moser-Schnabl-Waldmann 2008, Section 4):**
Under `ex18Assign` (`alpha(Delta, x) = Delta^2`) at `Delta = 1`, the `Delta`-restricted
interpretation `ex11Delta2` evaluates `(x o y) o z` to `10/3` and `x o (y o z)` to `5/2`,
yielding gap `5/6 < 1` and refuting full CDA compatibility with `ex4TRS`. -/
theorem ex18_nonlinear_counterexample :
    let d1 : QPos := Subtype.mk (QNN.ofNat 1) ((QNN.ofNat_pos_iff 1).mpr Nat.zero_lt_one)
    evalCDA ex11Delta2.toCDA ex18Assign ex4Rule.lhs d1 = QNN.mk 10 3 (by omega) /\
    evalCDA ex11Delta2.toCDA ex18Assign ex4Rule.rhs d1 = QNN.mk 5 2 (by omega) /\
    Not (ex11Delta2.toCDA.Compatible ex4TRS) := by
  let d1 : QPos := Subtype.mk (QNN.ofNat 1) ((QNN.ofNat_pos_iff 1).mpr Nat.zero_lt_one)
  let dHalf : QPos := Subtype.mk (QNN.mk 1 2 (by omega)) ((QNN.mk_pos_iff (by omega)).mpr Nat.zero_lt_one)
  let dThird : QPos := Subtype.mk (QNN.mk 1 3 (by omega)) ((QNN.mk_pos_iff (by omega)).mpr Nat.zero_lt_one)
  have hcl : ex11Delta2.coeffList .op = [(1, 1), (1, 0)] := rfl
  have hpl : ex11Delta2.toCDA.paramList .op =
      [ex11Delta2.toCDA.param .op (Fin.mk 0 (by decide)),
       ex11Delta2.toCDA.param .op (Fin.mk 1 (by decide))] := rfl
  have hpar1 : forall D' : QPos,
      ex11Delta2.toCDA.param .op (Fin.mk 1 (by decide)) D' = D' := by
    intro D'; apply Subtype.ext
    change QNN.div (qLin 0 1 D') (qLin 1 0 D') = D'.val
    unfold qLin; rw [QNN.zero_add, QNN.one_mul, QNN.zero_mul, QNN.add_zero, QNN.div_one]
  have hpar0_1 : ex11Delta2.toCDA.param .op (Fin.mk 0 (by decide)) d1 = dHalf := by
    apply Subtype.ext
    change QNN.div (qLin 0 1 d1) (qLin 1 1 d1) = QNN.mk 1 2 (by omega)
    exact Quotient.sound rfl
  have hpar0_half : ex11Delta2.toCDA.param .op (Fin.mk 0 (by decide)) dHalf = dThird := by
    apply Subtype.ext
    change QNN.div (qLin 0 1 dHalf) (qLin 1 1 dHalf) = QNN.mk 1 3 (by omega)
    exact Quotient.sound rfl
  have hlhs : evalCDA ex11Delta2.toCDA ex18Assign ex4Rule.lhs d1 = QNN.mk 10 3 (by omega) := by
    dsimp only [ex4Rule]
    rw [Delta2Interp.evalCDA_app, hpl, hcl]
    simp only [evalCDA.evalCDAList, evalCDA_var, hpar1, hpar0_1]
    rw [Delta2Interp.evalCDA_app, hpl, hcl]
    simp only [evalCDA.evalCDAList, evalCDA_var, hpar1, hpar0_half, evalDelta2List]
    exact Quotient.sound rfl
  have hrhs : evalCDA ex11Delta2.toCDA ex18Assign ex4Rule.rhs d1 = QNN.mk 5 2 (by omega) := by
    dsimp only [ex4Rule]
    rw [Delta2Interp.evalCDA_app, hpl, hcl]
    simp only [evalCDA.evalCDAList, evalCDA_var, hpar1, hpar0_1]
    rw [Delta2Interp.evalCDA_app, hpl, hcl]
    simp only [evalCDA.evalCDAList, evalCDA_var, hpar1, evalDelta2List]
    exact Quotient.sound rfl
  refine And.intro hlhs (And.intro hrhs (fun hcomp => ?_))
  have hgt := hcomp ex4Rule rfl ex18Assign d1
  unfold deltaGt at hgt; rw [hlhs, hrhs] at hgt
  have hsum : QNN.add (QNN.mk 5 2 (by omega)) d1.val = QNN.mk 7 2 (by omega) :=
    Quotient.sound rfl
  rw [hsum] at hgt
  have hbad : 7 * 3 <= 10 * 2 := (QNN.mk_le_iff (by omega) (by omega)).mp hgt
  omega

/-- Binary signature `{f, g}` for the Definition 19 quantifier-scope counterexample. -/
inductive Def19Sym : Type where | f | g deriving DecidableEq

/-- Arity map for `Def19Sym` (both symbols binary). -/
def def19Ar : Def19Sym -> Nat := fun _ => 2

/-- Single-rule TRS `{ f(x, y) -> g(x, y) }`. -/
def def19Rule : Rule Def19Sym Nat :=
  { lhs := .app .f [.var 0, .var 1], rhs := .app .g [.var 0, .var 1] }

/-- TRS containing `def19Rule`. -/
def def19TRS : TRS Def19Sym Nat := fun rl => rl = def19Rule

/-- Argument coefficient helper for `def19Delta2`. -/
def def19A (s : Def19Sym) (k : Nat) : Nat :=
  match s, k with | .f, 0 => 2 | .f, _ => 1 | .g, 0 => 1 | .g, _ => 2

/-- Guarded `Delta^2`-interpretation with `f_C(Delta, x, y) = 2*x + y + Delta`,
`f_C^0 = Delta/2`, `f_C^1 = Delta`, and `g_C(Delta, x, y) = x + 2*y`, `g_C^0 = Delta`,
`g_C^1 = Delta/2`. -/
def def19Delta2 : Delta2Interp Def19Sym def19Ar where
  a := fun s i => def19A s i.val
  b := fun _ _ => 0
  c := fun _ _ => 0
  d := fun _ _ => 1
  g := fun _ => 0
  h := fun s => match s with | .f => 1 | .g => 0
  den_pos := fun s i => by
    cases s <;> cases i.val <;> exact Or.inl (Nat.succ_pos _)
  num_pos := fun _ _ => Or.inr Nat.zero_lt_one

/-- Negative control for Definition 19 quantifier scope: `def19Delta2` satisfies strict
orientation of `f(x, y) -> g(x, y)` on every variable-independent linear assignment
`alpha(Delta, x) = a + b * Delta`, yet fails on the per-variable linear assignment
`x = [0, 0]^T, y = [0, 2]^T` and is NOT compatible as a 2D matrix interpretation. -/
theorem def19_global_quantifier_counterexample :
    let hmono : def19Delta2.HasMonoGuard := fun _ _ => Nat.le_refl 1
    (forall (a b : Nat) (Delta : QPos),
      let alpha : DeltaAssign Nat := fun D _ => qLin a b D
      deltaGt Delta (evalCDA def19Delta2.toCDA alpha def19Rule.lhs Delta)
        (evalCDA def19Delta2.toCDA alpha def19Rule.rhs Delta)) /\
    Not (def19Delta2.toCDA.LinearCompatible def19TRS) /\
    Not (MatrixCompat (def19Delta2.toMatrixInterp hmono) def19TRS) := by
  let hmono : def19Delta2.HasMonoGuard := fun _ _ => Nat.le_refl 1
  let A := def19Delta2.toMatrixInterp hmono
  have heval_f : forall (alpha' : Nat -> Vec 2),
      eval A.toOrderedAlgebra alpha' def19Rule.lhs =
        vec2 (alpha' 0 (Fin.mk 0 (by omega)) + alpha' 1 (Fin.mk 0 (by omega)) + 1)
             (2 * alpha' 0 (Fin.mk 1 (by omega)) + alpha' 1 (Fin.mk 1 (by omega))) := by
    intro alpha'
    rw [def19Rule, MatrixInterp.eval_app_eq]
    have hml : A.matList .f = [mat2 1 0 0 2, mat2 1 0 0 1] := rfl
    rw [hml]; funext i; cases i with | mk iv hi =>
      match iv with
      | 0 | 1 =>
        simp only [List.map_cons, List.map_nil, eval_var, evalMatList, vecAdd, vecZero, matVec,
          finSum_two, mat2, vec2, A, Delta2Interp.toMatrixInterp, def19Delta2]; omega
  have heval_g : forall (alpha' : Nat -> Vec 2),
      eval A.toOrderedAlgebra alpha' def19Rule.rhs =
        vec2 (alpha' 0 (Fin.mk 0 (by omega)) + alpha' 1 (Fin.mk 0 (by omega)))
             (alpha' 0 (Fin.mk 1 (by omega)) + 2 * alpha' 1 (Fin.mk 1 (by omega))) := by
    intro alpha'
    rw [def19Rule, MatrixInterp.eval_app_eq]
    have hml : A.matList .g = [mat2 1 0 0 1, mat2 1 0 0 2] := rfl
    rw [hml]; funext i; cases i with | mk iv hi =>
      match iv with
      | 0 | 1 =>
        simp only [List.map_cons, List.map_nil, eval_var, evalMatList, vecAdd, vecZero, matVec,
          finSum_two, mat2, vec2, A, Delta2Interp.toMatrixInterp, def19Delta2]; omega
  have hnot_mat : Not (MatrixCompat A def19TRS) := by
    intro hcomp
    let bad : Nat -> Vec 2 := fun x => match x with | 1 => vec2 0 2 | _ => vec2 0 0
    have hgt := (hcomp def19Rule rfl bad).2 (Fin.mk 1 (by omega))
    rw [heval_f bad, heval_g bad] at hgt
    simp only [bad, vec2] at hgt; omega
  refine And.intro ?_ (And.intro ?_ hnot_mat)
  . intro a b Delta
    dsimp only
    let alpha' : Nat -> Vec 2 := fun _ => vec2 b a
    have hcorr : CorrespondsAssign (fun D _ => qLin a b D) alpha' := fun _ _ => rfl
    rw [lemma14_delta2_matrix_eval def19Delta2 hmono hcorr def19Rule.lhs Delta,
        lemma14_delta2_matrix_eval def19Delta2 hmono hcorr def19Rule.rhs Delta,
        heval_f alpha', heval_g alpha']
    exact (qLin_deltaGt_iff _ _ _ _).mpr
      (And.intro (by simp [alpha', vec2]; omega) (by simp [alpha', vec2])) Delta
  . intro hlin
    exact hnot_mat (theorem16_linear_compat_implies_matrix2_compat def19Delta2 hmono hlin)

/-- Every ground term evaluates linearly in `Delta` under any `Delta^2`-interpretation. -/
theorem evalCDA_delta2_ground_linear {F V : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (alpha0 : DeltaAssign V) :
    forall t : Term F V, t.Ground ->
      exists s1 s2 : Nat, forall Delta : QPos, evalCDA D.toCDA alpha0 t Delta = qLin s1 s2 Delta := by
  intro t
  induction t using Term.ind with
  | hvar x => intro hg; unfold Term.Ground at hg; simp at hg
  | happ f ts ih =>
    intro hg
    have hts_g : forall u, Membership.mem ts u -> u.Ground := fun u hu => by
      unfold Term.Ground at hg |-
      simp only [Term.varList_app, List.flatMap_eq_nil_iff] at hg
      exact hg u hu
    have haux : forall (is : List (Fin (ar f))) (us : List (Term F V)),
        (forall u, Membership.mem us u ->
          exists s1 s2 : Nat, forall D' : QPos, evalCDA D.toCDA alpha0 u D' = qLin s1 s2 D') ->
        exists c1 c2 : Nat, forall Delta : QPos,
          evalDelta2List Delta (is.map (fun i => (D.a f i, D.b f i)))
            (evalCDA.evalCDAList D.toCDA alpha0 (is.map (D.toCDA.param f)) us Delta) =
            qLin c1 c2 Delta := by
      intro is us
      induction is generalizing us with
      | nil =>
        intro _
        refine Exists.intro 0 (Exists.intro 0 (fun Delta => ?_))
        cases us <;> simp [evalDelta2List, qLin, QNN.zero_mul, QNN.add_zero]
      | cons i is ihi =>
        intro hus
        cases us with
        | nil =>
          refine Exists.intro 0 (Exists.intro 0 (fun Delta => ?_))
          simp [evalCDA.evalCDAList, evalDelta2List, qLin, QNN.zero_mul, QNN.add_zero]
        | cons u us =>
          cases hus u (by simp) with
          | intro s1 hs1 =>
            cases hs1 with
            | intro s2 hu_eq =>
              cases ihi us (fun v hv => hus v (by simp [hv])) with
              | intro r1 hr1 =>
                cases hr1 with
                | intro r2 hrest =>
                  refine Exists.intro (D.c f i * s2 + D.a f i * s1 + r1)
                    (Exists.intro (D.d f i * s2 + D.b f i * s1 + r2) (fun Delta => ?_))
                  simp only [List.map_cons, evalCDA.evalCDAList, evalDelta2List]
                  rw [hu_eq (D.toCDA.param f i Delta), hrest Delta]
                  have hstep := qLin_delta2_step (D.a f i) (D.b f i) (D.c f i) (D.d f i) s1 s2
                    Delta (qLin_pos_of_or (D.den_pos f i) Delta)
                    (qLin_pos_of_or (D.num_pos f i) Delta)
                  change QNN.add (QNN.mul (qLin (D.a f i) (D.b f i) Delta)
                    (qLin s1 s2 (Subtype.mk (QNN.div (qLin (D.c f i) (D.d f i) Delta)
                      (qLin (D.a f i) (D.b f i) Delta))
                      (QNN.pos_div (qLin_pos_of_or (D.num_pos f i) Delta)
                        (qLin_pos_of_or (D.den_pos f i) Delta))))) _ = _
                  rw [hstep, qLin_add]
    cases haux (List.finRange (ar f)) ts (fun u hu => ih u hu (hts_g u hu)) with
    | intro c1 hc1 =>
      cases hc1 with
      | intro c2 hsum =>
        refine Exists.intro (c1 + D.g f) (Exists.intro (c2 + D.h f) (fun Delta => ?_))
        rw [evalCDA_app]
        change QNN.add (evalDelta2List Delta (D.coeffList f)
          (evalCDA.evalCDAList D.toCDA alpha0 (D.toCDA.paramList f) ts Delta))
          (qLin (D.g f) (D.h f) Delta) = _
        unfold Delta2Interp.coeffList CDA.paramList
        rw [hsum Delta, qLin_add]

/-- **Lemma 21 (Moser-Schnabl-Waldmann 2008, Section 4):**
For any ground substitution `sigma` and any `Delta^2`-interpretation `D`, there exists a
linear `Delta`-assignment `alpha` such that `[alpha_any, Delta]_C(t sigma) = [alpha, Delta]_C(t)`
for every term `t`, every `Delta : QPos`, and every ambient assignment `alpha_any`. -/
theorem lemma21_ground_subst_linear {F V : Type} {ar : F -> Nat}
    (D : Delta2Interp F ar) (sigma : Subst F V) (hg : forall x : V, (sigma x).Ground) :
    exists alpha : DeltaAssign V, IsLinearDeltaAssign alpha /\
      forall (alpha_any : DeltaAssign V) (t : Term F V) (Delta : QPos),
        evalCDA D.toCDA alpha_any (t.subst sigma) Delta = evalCDA D.toCDA alpha t Delta := by
  let alpha0 : DeltaAssign V := fun _ _ => QNN.ofNat 0
  let alpha : DeltaAssign V := fun Delta x => evalCDA D.toCDA alpha0 (sigma x) Delta
  refine Exists.intro alpha (And.intro ?_ ?_)
  . intro x; exact evalCDA_delta2_ground_linear D alpha0 (sigma x) (hg x)
  . intro alpha_any t Delta
    rw [evalCDA_subst]
    exact evalCDA_congr D.toCDA t
      (fun x _ D' => evalCDA_ground_indep D.toCDA alpha_any alpha0 (hg x) D') Delta

/-- **Theorem 22 (Matrix-Indexed Form; Moser-Schnabl-Waldmann 2008, Section 4):**
Let `A` be a 2D monotone matrix interpretation with no zero column and let
`D = matrixInterp2_toDelta2 A hnz` be the corresponding `Delta^2`-interpretation.
Then `A` is compatible with a TRS `R` if and only if `D.toCDA` is compatible with `R` on
all linear `Delta`-assignments. -/
theorem theorem22_matrix2_iff_delta2_linear_compat {F V : Type} [DecidableEq V] {ar : F -> Nat}
    (A : MatrixInterp F ar 2 (by omega)) (hnz : NoZeroColumn A) (R : TRS F V) :
    MatrixCompat A R <-> (matrixInterp2_toDelta2 A hnz).toCDA.LinearCompatible R := by
  let D := matrixInterp2_toDelta2 A hnz
  let hmono := matrixInterp2_toDelta2_hasMonoGuard A hnz
  have hrt : D.toMatrixInterp hmono = A := toMatrixInterp_matrixInterp2_toDelta2 A hnz
  constructor
  . intro hmat rl hrl alpha hlin Delta
    cases exists_vec2Assign_on_list hlin (rl.lhs.varList ++ rl.rhs.varList) with
    | intro alpha' hagree =>
      let alpha_lin := deltaAssignOfVec2 alpha'
      have hl_eq : evalCDA D.toCDA alpha rl.lhs Delta = evalCDA D.toCDA alpha_lin rl.lhs Delta :=
        evalCDA_congr D.toCDA rl.lhs (fun x hx D' =>
          hagree x (List.mem_append_left rl.rhs.varList hx) D') Delta
      have hr_eq : evalCDA D.toCDA alpha rl.rhs Delta = evalCDA D.toCDA alpha_lin rl.rhs Delta :=
        evalCDA_congr D.toCDA rl.rhs (fun x hx D' =>
          hagree x (List.mem_append_right rl.lhs.varList hx) D') Delta
      rw [hl_eq, hr_eq,
        lemma14_delta2_matrix_eval D hmono (deltaAssignOfVec2_corresponds alpha') rl.lhs Delta,
        lemma14_delta2_matrix_eval D hmono (deltaAssignOfVec2_corresponds alpha') rl.rhs Delta,
        hrt]
      have hstep := hmat rl hrl alpha'
      exact (qLin_deltaGt_iff _ _ _ _).mpr
        (And.intro (hstep.2 (Fin.mk 1 (by omega))) hstep.1) Delta
  . intro hlin
    have hcomp := theorem16_linear_compat_implies_matrix2_compat D hmono hlin
    rw [hrt] at hcomp; exact hcomp

/-- **Theorem 22 (`Delta^2`-Indexed Form):**
For any guarded `Delta^2`-interpretation `D`, its corresponding 2D matrix interpretation is
compatible with `R` if and only if `D.toCDA` is compatible with `R` on all linear
`Delta`-assignments. -/
theorem theorem22_delta2_linear_compat_iff_matrix2 {F V : Type} [DecidableEq V] {ar : F -> Nat}
    (D : Delta2Interp F ar) (hmono : D.HasMonoGuard) (R : TRS F V) :
    MatrixCompat (D.toMatrixInterp hmono) R <-> D.toCDA.LinearCompatible R := by
  have h := theorem22_matrix2_iff_delta2_linear_compat (D.toMatrixInterp hmono)
    (delta2_toMatrixInterp_noZeroCol D hmono) R
  rw [matrixInterp2_toDelta2_toMatrixInterp D hmono] at h; exact h

/-- **Theorem 22 (`Delta`-Restricted / 2D TMI Specialization):**
A no-zero-column 2D TMI `A` corresponds to a `Delta`-restricted interpretation `D`, and `A`
is compatible with `R` iff `D.toCDA` is compatible with `R` on all linear `Delta`-assignments. -/
theorem theorem22_tmi2_iff_deltaRestricted_linear_compat {F V : Type} [DecidableEq V]
    {ar : F -> Nat} (A : MatrixInterp F ar 2 (by omega)) (hnz : NoZeroColumn A) (htmi : A.IsTMI)
    (R : TRS F V) :
    (matrixInterp2_toDelta2 A hnz).IsDeltaRestricted /\
    (MatrixCompat A R <-> (matrixInterp2_toDelta2 A hnz).toCDA.LinearCompatible R) := by
  refine And.intro ?_ (theorem22_matrix2_iff_delta2_linear_compat A hnz R)
  have hiff := deltaRestricted_iff_tmi2 (matrixInterp2_toDelta2 A hnz)
    (matrixInterp2_toDelta2_hasMonoGuard A hnz)
  rw [toMatrixInterp_matrixInterp2_toDelta2 A hnz] at hiff
  exact hiff.mpr htmi

/-- **Example 20 (Moser-Schnabl-Waldmann 2008, Section 4):**
The `Delta`-restricted interpretation `ex11Delta2` is compatible with `ex4TRS` on all linear
`Delta`-assignments, immediately following from Example 4, Example 15, and Theorem 22. -/
theorem ex20_linear_compat : ex11Delta2.toCDA.LinearCompatible ex4TRS := by
  have hiff := theorem22_delta2_linear_compat_iff_matrix2 ex11Delta2
    ex11Delta2_isDeltaRestricted.hasMonoGuard ex4TRS
  rw [ex15_corresponds] at hiff
  exact hiff.mp ex4_tmi_compat

/-! ### Zero-Column Guard Necessity Witness for Theorem 22 -/

/-- Unary signature `{f, g}` for the Theorem 22 zero-column guard necessity witness. -/
inductive ZeroColSym : Type where | f | g deriving DecidableEq

/-- Arity map for `ZeroColSym` (both symbols unary). -/
def zeroColAr : ZeroColSym -> Nat := fun _ => 1

/-- Single-rule TRS `{ f(x) -> g(x) }` for the zero-column necessity witness. -/
def zeroColTRS : TRS ZeroColSym Nat := fun rl =>
  rl = { lhs := .app .f [.var 0], rhs := .app .g [.var 0] }

/-- Valid 2D triangular matrix interpretation with a zero second column `[[1, 0], [0, 0]]`,
`f_vec = [1, 0]^T`, `g_vec = [0, 0]^T`. -/
def zeroColMatrix : MatrixInterp ZeroColSym zeroColAr 2 (by omega) where
  mat := fun _ _ => mat2 1 0 0 0
  const := fun s => match s with | .f => vec2 1 0 | .g => vec2 0 0
  topLeft_pos := fun _ _ => Nat.le_refl 1

/-- **Zero-Column Guard Necessity (Theorem 22):**
`zeroColMatrix` is a valid 2D TMI compatible with `{ f(x) -> g(x) }`, yet it contains a zero
column and admits no corresponding `Delta^2`-interpretation. -/
theorem theorem22_zero_col_necessity :
    zeroColMatrix.IsTMI /\
    MatrixCompat zeroColMatrix zeroColTRS /\
    Not (NoZeroColumn zeroColMatrix) /\
    Not (exists (D : Delta2Interp ZeroColSym zeroColAr) (hmono : D.HasMonoGuard),
      D.toMatrixInterp hmono = zeroColMatrix) := by
  have htmi : zeroColMatrix.IsTMI := fun _ _ =>
    isUpperTriangular_mat2 rfl (Nat.le_refl 1) (Nat.zero_le 1)
  have hcompat : MatrixCompat zeroColMatrix zeroColTRS := by
    intro rl hrl alpha'; subst hrl
    have hml_f : zeroColMatrix.matList .f = [mat2 1 0 0 0] := rfl
    have hml_g : zeroColMatrix.matList .g = [mat2 1 0 0 0] := rfl
    rw [MatrixInterp.eval_app_eq, MatrixInterp.eval_app_eq, hml_f, hml_g]
    refine And.intro ?_ ?_
    . simp only [List.map_cons, List.map_nil, eval_var, evalMatList, vecAdd, vecZero, matVec,
        finSum_two, mat2, vec2, zeroColMatrix]; omega
    . intro i; cases i with | mk iv hiv =>
        match iv with
        | 0 | 1 =>
          simp only [List.map_cons, List.map_nil, eval_var, evalMatList, vecAdd, vecZero, matVec,
            finSum_two, mat2, vec2, zeroColMatrix]; omega
  have hnot_nz : Not (NoZeroColumn zeroColMatrix) := by
    intro hnz
    have hcol := hnz .f (Fin.mk 0 Nat.zero_lt_one) (Fin.mk 1 (by omega))
    cases hcol with
    | inl h0 => exact Nat.lt_irrefl 0 h0
    | inr h1 => exact Nat.lt_irrefl 0 h1
  refine And.intro htmi (And.intro hcompat (And.intro hnot_nz ?_))
  intro hex
  cases hex with
  | intro D hrest =>
    cases hrest with
    | intro hmono heq =>
      have hnz := delta2_toMatrixInterp_noZeroCol D hmono
      rw [heq] at hnz
      exact hnot_nz hnz

end PNP.MoserSW08ContextDependentEquiv
