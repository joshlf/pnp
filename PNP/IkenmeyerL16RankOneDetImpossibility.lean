/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.IkenmeyerL16DetComplexityCore
import PNP.IkenmeyerL16RankOneDetBaseCore

/-!
# Impossibility of Rank-One Regular Determinantal Expressions (Lemma 6.3, Lemma 6.2, Theorem 2.9)

This module completes the formalization of Section 6 and Theorem 2.9 of Christian Ikenmeyer and
J. M. Landsberg, *"On the complexity of the permanent in various computational models"*
(*J. Pure Appl. Algebra* 221(12):2911-2927, 2017; `arXiv:1610.00159v1`). Building on the
standard-form machinery, degree 0..3 expansions, Lemma 6.1(I)-(II), and repaired Lemma 6.4 in
`PNP.IkenmeyerL16RankOneDetBaseCore`, it proves that neither `permPoly F m` nor `detPoly F m`
admits a rank-1 (hence no read-once) regular determinantal representation for any `3 <= m` over
any field `F` whatsoever (including `ZMod 2` and arbitrary characteristic).

## Main Results

1. **Lemma 6.3 Over Every Field `F` and Counterexample Witnesses (`Section 1`):**
   - `lemma63_step15_rank_one_required_witness`: explicit `4 x 4` counterexample showing step (15)
     of Lemma 6.3 genuinely requires the rank-1 hypothesis.
   - `lemma63_elim_conj_zeroing_witness`: explicit `5 x 5` rank-1 pair over every field `F`
     showing that elimination conjugation in Cases 2.1 and 2.2 can annihilate the entire column
     containing the paired nonzero entry, motivating the repaired post-conjugation re-invocation
     of Lemma 6.4.
   - `lemma63_no_rankOne_regular_permOrDet3`, `lemma63_no_rankOne_regular_det3`, and
     `lemma63_no_rankOne_regular_perm3`: complete case analysis (Cases 1, 2.1, 2.2.1, and 2.2.2)
     over every field `F` with zero external black-box dependencies.
2. **Lemma 6.2(1)-(2), Scalar Extension, and Unconditional Theorem 2.9 (`Section 2`):**
   - `restrictDetRep` and `lemma62_part1`: specialization preserves rank-`k` determinantal
     representations over every field `F`.
   - `det_one_add_outer`: Matrix Determinant Lemma `det(1 + u * v^T) = 1 + sum_i u i * v i` over
     every field `F`.
   - `lemma62_part2_rankOne` (under the sharp cardinality condition `|F| >= 3`),
     `lemma62_part2_general` (general rank `k` over infinite fields), and
     `lemma62_part2_zmod2_sharpness_witness` (showing `|F| >= 3` is sharp via `ZMod 2`).
   - `mapDetRep`, `rank_map_fieldHom`, and `mapDetRep_preserves`: field-homomorphism scalar
     extension preserving regularity and rank bounds.
   - `thm29_no_rankOne_regular_permOrDet`, `thm29_no_rankOne_regular_permPoly`,
     `thm29_no_rankOne_regular_detPoly`, `thm29_no_readOnce_regular_permPoly`, and
     `thm29_no_readOnce_regular_detPoly`: unconditional Theorem 2.9 and its read-once corollary
     for all `3 <= m` over every field `F` via scalar extension to `FractionRing (Polynomial F)`.
-/

set_option autoImplicit false

namespace PNP.IkenmeyerL16RankOneDetImpossibility

open PNP.CaiChenLiCharNe2HessianCore
open PNP.IkenmeyerL16DetComplexityCore
open PNP.IkenmeyerL16RankOneDetBaseCore

private theorem ite_eq_left {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_eq_right {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : Not P) :
    (if P then a else b) = b := by simp [h]

private theorem dite_eq_left {P : Prop} [Decidable P] {alpha : Sort*}
    {a : P -> alpha} {b : Not P -> alpha} (h : P) :
    (if hp : P then a hp else b hp) = a h := by simp [h]

private theorem dite_eq_right {P : Prop} [Decidable P] {alpha : Sort*}
    {a : P -> alpha} {b : Not P -> alpha} (h : Not P) :
    (if hp : P then a hp else b hp) = b h := by simp [h]

private theorem field_mul_inv_cancel {F : Type*} [Field F] {c : F} (hc : Ne c 0) :
    c * Inv.inv c = 1 := by
  simpa using Units.mul_inv (Units.mk0 c hc)

private theorem field_inv_mul_cancel {F : Type*} [Field F] {c : F} (hc : Ne c 0) :
    Inv.inv c * c = 1 := by
  rw [mul_comm]
  exact field_mul_inv_cancel hc

private theorem add_neg_mul_inv_mul_eq_zero {F : Type*} [Field F] {a p : F} (hp : Ne p 0) :
    a + (- a * Inv.inv p) * p = 0 := by
  calc a + (- a * Inv.inv p) * p = a - a * (Inv.inv p * p) := by ring
    _ = 0 := by rw [field_inv_mul_cancel hp]; ring

private theorem add_mul_neg_mul_inv_eq_zero {F : Type*} [Field F] {a p : F} (hp : Ne p 0) :
    a + p * (- a * Inv.inv p) = 0 := by
  calc a + p * (- a * Inv.inv p) = a - a * (p * Inv.inv p) := by ring
    _ = 0 := by rw [field_mul_inv_cancel hp]; ring

private theorem lemma64_elim {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    [DecidableEq sigma] {f : MvPolynomial sigma R} {n : Nat}
    (hf : f.IsHomogeneous 3) {rep : AffineDetRep R f n} (hstd : IsStandardDetRep rep)
    {v1 v2 v3 : sigma} (h12 : Ne v1 v2) (h13 : Ne v1 v3) (h23 : Ne v2 v3)
    (hcoeff : Ne (f.coeff (mon3 v1 v2 v3)) 0) {P : Prop}
    (cont : forall (l k : Fin n), Ne l (Fin.mk 0 hstd.1) -> Ne k (Fin.mk 0 hstd.1) ->
      forall (a b c : sigma),
        ((a = v1 /\ b = v2 /\ c = v3) \/ (a = v1 /\ b = v3 /\ c = v2) \/
         (a = v2 /\ b = v1 /\ c = v3) \/ (a = v2 /\ b = v3 /\ c = v1) \/
         (a = v3 /\ b = v1 /\ c = v2) \/ (a = v3 /\ b = v2 /\ c = v1)) ->
        Ne (rep.linPart (Fin.mk 0 hstd.1, l) a) 0 ->
        Ne (rep.linPart (l, k) b) 0 ->
        Ne (rep.linPart (k, Fin.mk 0 hstd.1) c) 0 -> P) : P := by
  cases lemma64_repaired hf hstd h12 h13 h23 hcoeff with
  | intro l hl =>
    cases hl with
    | intro k hk =>
      cases hk with
      | intro hl0 hk2 =>
        cases hk2 with
        | intro hk0 hk3 =>
          cases hk3 with
          | intro a ha =>
            cases ha with
            | intro b hb =>
              cases hb with
              | intro c hc =>
                exact cont l k hl0 hk0 a b c hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

private theorem elimConjCol0_preserves_unique {F : Type*} [Field F] {sigma : Type*}
    [Fintype sigma] {f : MvPolynomial sigma F} {n : Nat} {rep : AffineDetRep F f n}
    {p r0 c0 : Fin n} {c : Fin n -> F} (hcp : c p = 0) (v : sigma)
    (huniq : forall i j : Fin n, Ne (rep.linPart (i, j) v) 0 <-> i = r0 /\ j = c0)
    (hp_ne : Ne p r0) (hc_c0 : c c0 = 0) :
    forall i j : Fin n, Ne ((elimConjCol0DetRep rep p c hcp).linPart (i, j) v) 0 <->
      i = r0 /\ j = c0 := by
  intro i j
  rw [elimConjCol0DetRep_linPart]
  have hp0 : forall b : Fin n, rep.linPart (p, b) v = 0 := fun b => by
    by_contra hne; exact hp_ne ((huniq p b).mp hne).1
  have hsum0 : Finset.sum Finset.univ (fun r : Fin n =>
      (rep.linPart (i, r) v + c i * rep.linPart (p, r) v) * c r) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hp0 r, mul_zero, add_zero]
    by_cases hr : r = c0
    . rw [hr, hc_c0, mul_zero]
    . have h0 : rep.linPart (i, r) v = 0 := by by_contra hne; exact hr ((huniq i r).mp hne).2
      rw [h0, zero_mul]
  rw [hp0 j, mul_zero, add_zero, hsum0, ite_self, sub_zero]
  exact huniq i j

private theorem elimConjCol0_preserves_colSupp {F : Type*} [Field F] {sigma : Type*}
    [Fintype sigma] {f : MvPolynomial sigma F} {n : Nat} {rep : AffineDetRep F f n}
    {p c0 : Fin n} {c : Fin n -> F} (hcp : c p = 0) (v : sigma)
    (hcol : forall i j : Fin n, Ne (rep.linPart (i, j) v) 0 -> j = c0)
    (hc_c0 : c c0 = 0) :
    forall i j : Fin n, Ne ((elimConjCol0DetRep rep p c hcp).linPart (i, j) v) 0 -> j = c0 := by
  intro i j hne; by_contra hj
  apply hne; rw [elimConjCol0DetRep_linPart]
  have h1 : rep.linPart (i, j) v = 0 := by by_contra h; exact hj (hcol i j h)
  have h2 : rep.linPart (p, j) v = 0 := by by_contra h; exact hj (hcol p j h)
  have hsum0 : Finset.sum Finset.univ (fun r : Fin n =>
      (rep.linPart (i, r) v + c i * rep.linPart (p, r) v) * c r) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r = c0
    . rw [hr, hc_c0, mul_zero]
    . have ha : rep.linPart (i, r) v = 0 := by by_contra h; exact hr (hcol i r h)
      have hb : rep.linPart (p, r) v = 0 := by by_contra h; exact hr (hcol p r h)
      rw [ha, hb, mul_zero, add_zero, zero_mul]
  rw [h1, h2, mul_zero, add_zero, hsum0, ite_self, sub_zero]

private theorem elimConjRow0_preserves_unique {F : Type*} [Field F] {sigma : Type*}
    [Fintype sigma] {f : MvPolynomial sigma F} {n : Nat} {rep : AffineDetRep F f n}
    {q r0 c0 : Fin n} {c : Fin n -> F} (hcq : c q = 0) (v : sigma)
    (huniq : forall i j : Fin n, Ne (rep.linPart (i, j) v) 0 <-> i = r0 /\ j = c0)
    (hq_ne : Ne q c0) (hc_r0 : c r0 = 0) :
    forall i j : Fin n, Ne ((elimConjRow0DetRep rep q c hcq).linPart (i, j) v) 0 <->
      i = r0 /\ j = c0 := by
  intro i j
  rw [elimConjRow0DetRep_linPart]
  have hq0 : forall a : Fin n, rep.linPart (a, q) v = 0 := fun a => by
    by_contra hne; exact hq_ne ((huniq a q).mp hne).2
  have hsum0 : Finset.sum Finset.univ (fun r : Fin n =>
      (rep.linPart (r, j) v + c j * rep.linPart (r, q) v) * c r) = 0 := by
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hq0 r, mul_zero, add_zero]
    by_cases hr : r = r0
    . rw [hr, hc_r0, mul_zero]
    . have h0 : rep.linPart (r, j) v = 0 := by by_contra hne; exact hr ((huniq r j).mp hne).1
      rw [h0, zero_mul]
  rw [hq0 i, mul_zero, add_zero, hsum0, ite_self, sub_zero]
  exact huniq i j

private theorem permConj_preserves_unique {F : Type*} [Field F] {sigma : Type*}
    [Fintype sigma] {f : MvPolynomial sigma F} {n : Nat} {rep : AffineDetRep F f n}
    (tau : Equiv.Perm (Fin n)) {r0 c0 : Fin n} (v : sigma)
    (huniq : forall i j : Fin n, Ne (rep.linPart (i, j) v) 0 <-> i = r0 /\ j = c0)
    (htau_r : tau r0 = r0) (htau_c : tau c0 = c0) :
    forall i j : Fin n, Ne ((permConjDetRep rep tau).linPart (i, j) v) 0 <->
      i = r0 /\ j = c0 := by
  intro i j
  rw [permConjDetRep_linPart, huniq]
  exact Iff.intro
    (fun h => And.intro (tau.injective (h.1.trans htau_r.symm))
      (tau.injective (h.2.trans htau_c.symm)))
    (fun h => by rw [h.1, h.2, htau_r, htau_c]; exact And.intro rfl rfl)

/-! ## Section 1: Lemma 6.3 Over Every Field `F` and Counterexample Witnesses -/

section Lemma63

/-- Counterexample showing step (15) of Lemma 6.3 genuinely requires rank-1: a `4 x 4` linear-form
matrix satisfying `L 0 0 = 0`, `L 0 1 = 0`, `sum_{k != 0} L 0 k * L k 0 = 0`, and unique column-0
occurrence of variable `0` at `(2, 0)`, yet `L 0 2 = X 1 != 0` because slice `X^0` has rank `2`. -/
theorem lemma63_step15_rank_one_required_witness (F : Type*) [Field F] :
    Exists fun L : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 2) F) =>
      L 0 0 = 0 /\ L 0 1 = 0 /\
      Finset.sum (Finset.univ.erase (0 : Fin 4)) (fun k : Fin 4 => L 0 k * L k 0) = 0 /\
      Ne (L 2 0) 0 /\ L 1 0 = 0 /\ L 3 0 = MvPolynomial.X 1 /\ Ne (L 0 2) 0 := by
  let L : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 2) F) := Matrix.of fun i j =>
    if (i, j) = (0, 2) then MvPolynomial.X (1 : Fin 2)
    else if (i, j) = (2, 0) then MvPolynomial.X 0
    else if (i, j) = (0, 3) then - MvPolynomial.X 0
    else if (i, j) = (3, 0) then MvPolynomial.X 1
    else 0
  have hX0 : Ne (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) F) 0 := fun h => by
    have hc := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff (Finsupp.single 0 1)) h
    simp [MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero] at hc
  have hX1 : Ne (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) F) 0 := fun h => by
    have hc := congrArg (fun p : MvPolynomial (Fin 2) F => p.coeff (Finsupp.single 1 1)) h
    simp [MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero] at hc
  refine Exists.intro L (And.intro (by simp [L]) (And.intro (by simp [L]) (And.intro ?_
    (And.intro (by simp [L, hX0]) (And.intro (by simp [L])
      (And.intro (by simp [L]) (by simp [L, hX1])))))))
  have her : (Finset.univ.erase (0 : Fin 4)) =
      Insert.insert (1 : Fin 4) (Insert.insert 2 (Singleton.singleton 3)) := by decide
  rw [her, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [L, Matrix.of_apply]
  have h01 : Not (((0 : Fin 4), (1 : Fin 4)) = (0, 2)) := by decide
  have h10 : Not (((1 : Fin 4), (0 : Fin 4)) = (0, 2)) := by decide
  simp [h01, h10]
  ring

/-- Counterexample showing elimination conjugation in Cases 2.1/2.2 can zero out the paired matrix
entry `(4, 2)` (indeed, the entire column `2` of `X2`): explicit `5 x 5` rank-1 pair `(X1, X2)`
over every field `F` where clearing `X1 3 0` via pivot `(2, 0)` annihilates column `2` of `X2`. -/
theorem lemma63_elim_conj_zeroing_witness (F : Type*) [Field F] :
    Exists fun X1 : Matrix (Fin 5) (Fin 5) F => Exists fun X2 : Matrix (Fin 5) (Fin 5) F =>
      Exists fun c : Fin 5 -> F =>
        X1.rank <= 1 /\ X2.rank <= 1 /\ c 0 = 0 /\ c 2 = 0 /\
        Ne (X1 2 0) 0 /\ Ne (X2 4 2) 0 /\
        (elimColMat 2 c * X1 * elimColMat 2 (fun a => -c a)) 3 0 = 0 /\
        forall i : Fin 5, (elimColMat 2 c * X2 * elimColMat 2 (fun a => -c a)) i 2 = 0 := by
  let X1 : Matrix (Fin 5) (Fin 5) F := Matrix.of fun i j =>
    (if i = 2 \/ i = 3 then (1 : F) else 0) * (if j = 0 then 1 else 0)
  let X2 : Matrix (Fin 5) (Fin 5) F := Matrix.of fun i j =>
    (if i = 4 then (1 : F) else 0) * (if j = 2 then 1 else if j = 3 then -1 else 0)
  let c : Fin 5 -> F := fun a => if a = 3 then (-1 : F) else 0
  have hr1 : X1.rank <= 1 := (matrix_rank_le_one_iff_outer X1).mpr
    (Exists.intro _ (Exists.intro _ fun _ _ => rfl))
  have hr2 : X2.rank <= 1 := (matrix_rank_le_one_iff_outer X2).mpr
    (Exists.intro _ (Exists.intro _ fun _ _ => rfl))
  refine Exists.intro X1 (Exists.intro X2 (Exists.intro c
    (And.intro hr1 (And.intro hr2 (And.intro (by simp [c]) (And.intro (by simp [c])
      (And.intro (by simp [X1]) (And.intro (by simp [X2]) (And.intro ?_ ?_)))))))))
  . simp only [Matrix.mul_apply, elimColMat, X1, c, Matrix.of_apply, Fin.sum_univ_five]
    simp
  . intro i
    simp only [Matrix.mul_apply, elimColMat, X2, c, Matrix.of_apply, Fin.sum_univ_five]
    by_cases hi : i = 4
    . subst hi; simp
    . simp [hi]

-- Helper: exact degree-3 coefficient when `v1` appears uniquely at `(0, l0)` and `v3` uniquely at `(k0, 0)`.
private theorem deg3_coeff_unique_row0_col0 {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma] {f : MvPolynomial sigma R} {n : Nat}
    (hf : f.IsHomogeneous 3) {rep : AffineDetRep R f n} (hstd : IsStandardDetRep rep)
    {v1 v2 v3 : sigma} (h12 : Ne v1 v2) (h13 : Ne v1 v3) (h23 : Ne v2 v3)
    {l0 k0 : Fin n} (hl0 : Ne l0 (Fin.mk 0 hstd.1)) (hk0 : Ne k0 (Fin.mk 0 hstd.1))
    (hv1 : forall i j : Fin n, Ne (rep.linPart (i, j) v1) 0 -> i = Fin.mk 0 hstd.1 /\ j = l0)
    (hv3 : forall i j : Fin n, Ne (rep.linPart (i, j) v3) 0 -> i = k0 /\ j = Fin.mk 0 hstd.1) :
    f.coeff (mon3 v1 v2 v3) =
      rep.linPart (Fin.mk 0 hstd.1, l0) v1 * rep.linPart (l0, k0) v2 *
        rep.linPart (k0, Fin.mk 0 hstd.1) v3 := by
  let z0 : Fin n := Fin.mk 0 hstd.1
  have hz1 : forall i j : Fin n, Not (i = z0 /\ j = l0) -> rep.linPart (i, j) v1 = 0 :=
    fun i j h => by by_contra hne; exact h (hv1 i j hne)
  have hz3 : forall i j : Fin n, Not (i = k0 /\ j = z0) -> rep.linPart (i, j) v3 = 0 :=
    fun i j h => by by_contra hne; exact h (hv3 i j hne)
  rw [det_standard_deg3_coeff_mon3 hf hstd h12 h13 h23]
  rw [Finset.sum_eq_single l0]
  . rw [Finset.sum_eq_single k0]
    . rw [hz3 l0 k0 (fun h => hk0 h.2), hz1 l0 k0 (fun h => hl0 h.1),
        hz1 k0 z0 (fun h => hk0 h.1), hz3 z0 l0 (fun h => hl0 h.2)]
      ring
    . intro k hk hkk
      have hk_ne0 : Ne k z0 := (Finset.mem_erase.mp hk).1
      rw [hz3 k z0 (fun h => hkk h.1), hz3 l0 k (fun h => hk_ne0 h.2),
        hz1 l0 k (fun h => hl0 h.1), hz1 k z0 (fun h => hk_ne0 h.1),
        hz3 z0 l0 (fun h => hl0 h.2)]
      ring
    . intro hm; exact False.elim (hm (Finset.mem_erase.mpr (And.intro hk0 (Finset.mem_univ k0))))
  . intro l hl hll
    have hl_ne0 : Ne l z0 := (Finset.mem_erase.mp hl).1
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_ne0 : Ne k z0 := (Finset.mem_erase.mp hk).1
    rw [hz1 z0 l (fun h => hll h.2), hz1 l k (fun h => hl_ne0 h.1),
      hz1 k z0 (fun h => hk_ne0 h.1)]
    ring
  . intro hm; exact False.elim (hm (Finset.mem_erase.mpr (And.intro hl0 (Finset.mem_univ l0))))

-- Helper: exact degree-3 coefficient when `v1` appears uniquely at `(0, l0)` and `v2` vanishes in col `0`.
private theorem deg3_coeff_unique_row0_zero_col0 {R : Type*} [CommRing R] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma] {f : MvPolynomial sigma R} {n : Nat}
    (hf : f.IsHomogeneous 3) {rep : AffineDetRep R f n} (hstd : IsStandardDetRep rep)
    {v1 v2 v3 : sigma} (h12 : Ne v1 v2) (h13 : Ne v1 v3) (h23 : Ne v2 v3)
    {l0 : Fin n} (hl0 : Ne l0 (Fin.mk 0 hstd.1))
    (hv1 : forall i j : Fin n, Ne (rep.linPart (i, j) v1) 0 -> i = Fin.mk 0 hstd.1 /\ j = l0)
    (hv2_col0 : forall i : Fin n, rep.linPart (i, Fin.mk 0 hstd.1) v2 = 0) :
    f.coeff (mon3 v1 v2 v3) =
      Finset.sum (Finset.univ.erase (Fin.mk 0 hstd.1)) (fun k : Fin n =>
        rep.linPart (Fin.mk 0 hstd.1, l0) v1 * rep.linPart (l0, k) v2 *
          rep.linPart (k, Fin.mk 0 hstd.1) v3) := by
  let z0 : Fin n := Fin.mk 0 hstd.1
  have hz1 : forall i j : Fin n, Not (i = z0 /\ j = l0) -> rep.linPart (i, j) v1 = 0 :=
    fun i j h => by by_contra hne; exact h (hv1 i j hne)
  rw [det_standard_deg3_coeff_mon3 hf hstd h12 h13 h23]
  rw [Finset.sum_eq_single l0]
  . refine Finset.sum_congr rfl fun k hk => ?_
    have hk_ne0 : Ne k z0 := (Finset.mem_erase.mp hk).1
    rw [hv2_col0 k, hz1 l0 k (fun h => hl0 h.1), hz1 k z0 (fun h => hk_ne0 h.1)]
    ring
  . intro l hl hll
    have hl_ne0 : Ne l z0 := (Finset.mem_erase.mp hl).1
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_ne0 : Ne k z0 := (Finset.mem_erase.mp hk).1
    rw [hz1 z0 l (fun h => hll h.2), hz1 l k (fun h => hl_ne0 h.1),
      hz1 k z0 (fun h => hk_ne0 h.1)]
    ring
  . intro hm; exact False.elim (hm (Finset.mem_erase.mpr (And.intro hl0 (Finset.mem_univ l0))))

-- Helper: deduce `(10d)` and `(10e)` from standard form + `(6)` + `(10b)`.
private theorem lemma63_step10de {F : Type*} [Field F] {n : Nat} {isDet : Bool}
    (hn3 : 3 <= n) {rep : AffineDetRep F (permOrDetPoly F 3 isDet) n}
    (hstd : IsStandardDetRep rep)
    (h6 : forall i j : Fin n,
      Ne (rep.linPart (i, j) (0, 0)) 0 <-> i = Fin.mk 1 (by omega) /\ j = Fin.mk 0 hstd.1)
    (h10b : forall i j : Fin n,
      Ne (rep.linPart (i, j) (2, 2)) 0 <-> i = Fin.mk 0 hstd.1 /\ j = Fin.mk (n - 1) (by omega)) :
    Ne (rep.linPart (Fin.mk (n - 1) (by omega), Fin.mk 1 (by omega)) (1, 1)) 0 /\
      forall s : Prod (Fin 3) (Fin 3), Ne s (1, 1) ->
        rep.linPart (Fin.mk (n - 1) (by omega), Fin.mk 1 (by omega)) s = 0 := by
  let z0 : Fin n := Fin.mk 0 hstd.1
  let i1 : Fin n := Fin.mk 1 (by omega)
  let ilast : Fin n := Fin.mk (n - 1) (by omega)
  have hlast0 : Ne ilast z0 := fun h => by
    have := congrArg Fin.val h; dsimp [ilast, z0] at this; omega
  have hi10 : Ne i1 z0 := fun h => by
    have := congrArg Fin.val h; dsimp [i1, z0] at this; omega
  have h10b_val : Ne (rep.linPart (z0, ilast) (2, 2)) 0 := (h10b z0 ilast).mpr (And.intro rfl rfl)
  have h6_val : Ne (rep.linPart (i1, z0) (0, 0)) 0 := (h6 i1 z0).mpr (And.intro rfl rfl)
  have hf := permOrDetPoly_isHomogeneous F 3 isDet
  refine And.intro ?_ ?_
  . have hc := deg3_coeff_unique_row0_col0 hf hstd
      (show Ne ((2, 2) : Prod (Fin 3) (Fin 3)) (1, 1) by decide)
      (show Ne ((2, 2) : Prod (Fin 3) (Fin 3)) (0, 0) by decide)
      (show Ne ((1, 1) : Prod (Fin 3) (Fin 3)) (0, 0) by decide)
      hlast0 hi10 (fun i j h => (h10b i j).mp h) (fun i j h => (h6 i j).mp h)
    have hperm : mon3 ((2, 2) : Prod (Fin 3) (Fin 3)) (1, 1) (0, 0) =
        mon3 (0, (1 : Equiv.Perm (Fin 3)) 0) (1, (1 : Equiv.Perm (Fin 3)) 1)
          (2, (1 : Equiv.Perm (Fin 3)) 2) := by simp only [mon3, Equiv.Perm.coe_one, id_eq]; abel
    have hne := permOrDetPoly_coeff_mon3_ne_zero F isDet (1 : Equiv.Perm (Fin 3))
    rw [<- hperm, hc] at hne
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hne)
  . intro s hs
    by_cases hs0 : s = (0, 0)
    . subst hs0; by_contra hne; exact hi10 ((h6 ilast i1).mp hne).2
    . by_cases hs2 : s = (2, 2)
      . subst hs2; by_contra hne; exact hlast0 ((h10b ilast i1).mp hne).1
      . have hc := deg3_coeff_unique_row0_col0 hf hstd (Ne.symm hs2)
          (show Ne ((2, 2) : Prod (Fin 3) (Fin 3)) (0, 0) by decide) hs0
          hlast0 hi10 (fun i j h => (h10b i j).mp h) (fun i j h => (h6 i j).mp h)
        have hbad : ((2, 2) : Prod (Fin 3) (Fin 3)).1 = s.1 \/
            ((2, 2) : Prod (Fin 3) (Fin 3)).1 = ((0, 0) : Prod (Fin 3) (Fin 3)).1 \/
            s.1 = ((0, 0) : Prod (Fin 3) (Fin 3)).1 \/
            ((2, 2) : Prod (Fin 3) (Fin 3)).2 = s.2 \/
            ((2, 2) : Prod (Fin 3) (Fin 3)).2 = ((0, 0) : Prod (Fin 3) (Fin 3)).2 \/
            s.2 = ((0, 0) : Prod (Fin 3) (Fin 3)).2 := by
          cases s with
          | mk r c =>
            by_cases hr1 : r = 1
            . subst hr1
              have hc1 : Ne c 1 := fun h => hs (Prod.ext rfl h)
              have hc_lt := c.isLt
              by_cases hc0 : c.val = 0
              . exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext hc0)))))
              . exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by
                  have : Ne c.val 1 := fun h => hc1 (Fin.ext h); dsimp; omega)))))
            . have hr_lt := r.isLt
              by_cases hr0 : r.val = 0
              . exact Or.inr (Or.inr (Or.inl (Fin.ext hr0)))
              . exact Or.inl (Fin.ext (by
                  have : Ne r.val 1 := fun h => hr1 (Fin.ext h); dsimp; omega))
        have hzero := permOrDetPoly_coeff_mon3_eq_zero_of_bad F isDet
          (v1 := (2, 2)) (v2 := s) (v3 := (0, 0)) hbad
        rw [hc] at hzero
        have hmul0 := (mul_eq_zero.mp hzero).resolve_right h6_val
        exact (mul_eq_zero.mp hmul0).resolve_left h10b_val

-- Helper: Case 2.1 of Lemma 6.3 (with full elimination-conjugation zeroing repair).
private theorem lemma63_case21 {F : Type*} [Field F] {n : Nat} {isDet : Bool}
    (hn5 : 5 <= n) {rep : AffineDetRep F (permOrDetPoly F 3 isDet) n}
    (hstd : IsStandardDetRep rep) (hrk : IsRankKDetRep rep 1)
    (h6 : forall i j : Fin n,
      Ne (rep.linPart (i, j) (0, 0)) 0 <-> i = Fin.mk 1 (by omega) /\ j = Fin.mk 0 hstd.1)
    (h10b : forall i j : Fin n,
      Ne (rep.linPart (i, j) (2, 2)) 0 <-> i = Fin.mk 0 hstd.1 /\ j = Fin.mk (n - 1) (by omega))
    (h14b : forall i j : Fin n,
      Ne (rep.linPart (i, j) (1, 2)) 0 -> j = Fin.mk (n - 2) (by omega))
    (h14c1 : Ne (rep.linPart (Fin.mk 0 hstd.1, Fin.mk (n - 2) (by omega)) (1, 2)) 0)
    (h14c2 : Ne (rep.linPart (Fin.mk (n - 2) (by omega), Fin.mk 1 (by omega)) (2, 1)) 0)
    (h21_a : Ne (rep.linPart (Fin.mk 2 (by omega), Fin.mk 0 hstd.1) (0, 1)) 0) :
    False := by
  let z0 : Fin n := Fin.mk 0 hstd.1
  let i1 : Fin n := Fin.mk 1 (by omega)
  let i2 : Fin n := Fin.mk 2 (by omega)
  let iprev : Fin n := Fin.mk (n - 2) (by omega)
  let ilast : Fin n := Fin.mk (n - 1) (by omega)
  let c : Fin n -> F := fun a =>
    if a = z0 \/ a = i1 \/ a = i2 \/ a = iprev \/ a = ilast then 0
    else - rep.linPart (a, z0) (0, 1) * Inv.inv (rep.linPart (i2, z0) (0, 1))
  have hc0 : c z0 = 0 := by simp [c]
  have hc2 : c i2 = 0 := by simp [c]
  have hcprev : c iprev = 0 := by simp [c]
  have hclast : c ilast = 0 := by simp [c]
  let rep' := elimConjCol0DetRep rep i2 c hc2
  have hpres := elimConjCol0DetRep_preserves hstd hrk i2 (by dsimp [i2]; omega) c hc0 hc2
  have hstd' := hpres.1; have hrk' := hpres.2
  have hf := permOrDetPoly_isHomogeneous F 3 isDet
  have h6' : forall i j : Fin n, Ne (rep'.linPart (i, j) (0, 0)) 0 <-> i = i1 /\ j = z0 :=
    elimConjCol0_preserves_unique hc2 (0, 0) h6
      (fun h => by have := congrArg Fin.val h; dsimp [i2, i1] at this; omega) hc0
  have h10b' : forall i j : Fin n, Ne (rep'.linPart (i, j) (2, 2)) 0 <-> i = z0 /\ j = ilast :=
    elimConjCol0_preserves_unique hc2 (2, 2) h10b
      (fun h => by have := congrArg Fin.val h; dsimp [i2, z0] at this; omega) hclast
  have h14b' : forall i j : Fin n, Ne (rep'.linPart (i, j) (1, 2)) 0 -> j = iprev :=
    elimConjCol0_preserves_colSupp hc2 (1, 2) h14b hcprev
  have h14c1' : Ne (rep'.linPart (z0, iprev) (1, 2)) 0 := by
    rw [elimConjCol0DetRep_linPart, hc0, zero_mul, add_zero,
      ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [iprev, i2] at this; omega),
      sub_zero]
    exact h14c1
  have h14c2' : Ne (rep'.linPart (iprev, i1) (2, 1)) 0 := by
    rw [elimConjCol0DetRep_linPart, hcprev, zero_mul, add_zero,
      ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega),
      sub_zero]
    exact h14c2
  have h6b' : forall t, rep'.linPart (z0, i1) t = 0 :=
    row0_entry_zero_of_col0_pivot_and_rankOne (le_refl 3) hf hstd' hrk'
      (fun h => by have := congrArg Fin.val h; dsimp [i1, z0] at this; omega)
      ((h6' i1 z0).mpr (And.intro rfl rfl))
      (fun k _ hki1 => Or.inl (by by_contra hne; exact hki1 ((h6' k z0).mp hne).1))
  have h10c' : forall t, rep'.linPart (ilast, z0) t = 0 :=
    col0_entry_zero_of_row0_pivot_and_rankOne (le_refl 3) hf hstd' hrk'
      (fun h => by have := congrArg Fin.val h; dsimp [ilast, z0] at this; omega)
      ((h10b' z0 ilast).mpr (And.intro rfl rfl))
      (fun l _ hll => Or.inl (by by_contra hne; exact hll ((h10b' z0 l).mp hne).2))
  have h14d' : forall t, rep'.linPart (iprev, z0) t = 0 :=
    col0_entry_zero_of_row0_pivot_and_rankOne (le_refl 3) hf hstd' hrk'
      (fun h => by have := congrArg Fin.val h; dsimp [iprev, z0] at this; omega)
      h14c1' (fun l _ hll => Or.inl (by by_contra hne; exact hll (h14b' z0 l hne)))
  have h10de' := lemma63_step10de (by omega) hstd' h6' h10b'
  have h21_a' : Ne (rep'.linPart (i2, z0) (0, 1)) 0 := by
    rw [elimConjCol0DetRep_linPart, hc2, zero_mul, add_zero,
      ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [z0, i2] at this; omega),
      sub_zero]
    exact h21_a
  have h01_clear : forall a : Fin n,
      Ne a z0 -> Ne a i1 -> Ne a i2 -> rep'.linPart (a, z0) (0, 1) = 0 := by
    intro a ha0 ha1 ha2
    by_cases hap : a = iprev
    . rw [hap]; exact h14d' (0, 1)
    . by_cases hal : a = ilast
      . rw [hal]; exact h10c' (0, 1)
      . rw [elimConjCol0DetRep_linPart,
          ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [z0, i2] at this; omega),
          sub_zero]
        have hcond : Not (a = z0 \/ a = i1 \/ a = i2 \/ a = iprev \/ a = ilast) := by
          intro h; rcases h with h | h | h | h | h
          . exact ha0 h
          . exact ha1 h
          . exact ha2 h
          . exact hap h
          . exact hal h
        dsimp only [c]; rw [ite_eq_right hcond]
        exact add_neg_mul_inv_mul_eq_zero h21_a
  -- Step (15): `A'_{0, 2} = 0` via rank-1 + `(5)(II)` + `(6b)`.
  have h15 : forall t, rep'.linPart (z0, i2) t = 0 :=
    row0_entry_zero_of_col0_pivot_and_rankOne (le_refl 3) hf hstd' hrk'
      (fun h => by have := congrArg Fin.val h; dsimp [i2, z0] at this; omega) h21_a'
      (fun k hk0 hki2 => by
        by_cases hk1 : k = i1
        . exact Or.inr (fun t => by rw [hk1]; exact h6b' t)
        . exact Or.inl (h01_clear k hk0 hk1 hki2))
  -- Elimination-conjugation zeroing repair: entire rows `iprev` and `ilast` of `X'^{0,1}` vanish.
  have h01_row_last : forall j : Fin n, rep'.linPart (ilast, j) (0, 1) = 0 :=
    rank_le_one_row_zero_of_entry_zero (hrk' (0, 1)) h21_a' (h10c' (0, 1))
  have h01_row_prev : forall j : Fin n, rep'.linPart (iprev, j) (0, 1) = 0 :=
    rank_le_one_row_zero_of_entry_zero (hrk' (0, 1)) h21_a' (h14d' (0, 1))
  -- Re-invoke repaired Lemma 6.4 on `y^{0,1} y^{1,0} y^{2,2}` after conjugation -> `X'^{1,0}_{ilast, 2} != 0`.
  have h10_last2 : Ne (rep'.linPart (ilast, i2) (1, 0)) 0 := by
    have hcoeff := permOrDetPoly_coeff_mon3_ne_zero F isDet (Equiv.swap (0 : Fin 3) 1)
    have hmon : mon3 ((0, 1) : Prod (Fin 3) (Fin 3)) (1, 0) (2, 2) =
        mon3 (0, Equiv.swap (0 : Fin 3) 1 0) (1, Equiv.swap (0 : Fin 3) 1 1)
          (2, Equiv.swap (0 : Fin 3) 1 2) := by
      simp [mon3, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
    rw [<- hmon] at hcoeff
    apply lemma64_elim hf hstd' (by decide) (by decide) (by decide) hcoeff
    intro l k hl0 hk0 a b c0 hperm ha hb hc_0
    have ha_eq : a = (2, 2) /\ l = ilast := by
      rcases hperm with h | h | h | h | h | h
      all_goals
        cases h with
        | intro ha0 hbc0 =>
          cases hbc0 with
          | intro hb0 hc00 =>
            subst ha0; subst hb0; subst hc00
            try exact False.elim (hl0 ((h10b' l k).mp hb).1)
            try exact False.elim (hk0 ((h10b' k z0).mp hc_0).1)
            try exact And.intro rfl ((h10b' z0 l).mp ha).2
    have hl_eq : l = ilast := ha_eq.2
    rw [hl_eq] at hb
    have hbc : b = (1, 0) /\ c0 = (0, 1) := by
      rcases hperm with h | h | h | h | h | h
      all_goals
        cases h with
        | intro ha0 hbc0 =>
          cases hbc0 with
          | intro hb0 hc00 =>
            subst ha0; subst hb0; subst hc00
            try exact False.elim ((by decide : Ne ((0, 1) : Prod (Fin 3) (Fin 3)) (2, 2)) ha_eq.1)
            try exact False.elim ((by decide : Ne ((1, 0) : Prod (Fin 3) (Fin 3)) (2, 2)) ha_eq.1)
            try exact False.elim (hb (h01_row_last k))
            try exact And.intro rfl rfl
    rw [hbc.1] at hb; rw [hbc.2] at hc_0
    have hk_ne1 : Ne k i1 := fun h => by
      rw [h] at hb; exact hb (h10de'.2 (1, 0) (by decide))
    have hk_eq2 : k = i2 := by
      by_contra hk2; exact hc_0 (h01_clear k hk0 hk_ne1 hk2)
    rw [<- hk_eq2]; exact hb
  -- Apply repaired Lemma 6.4 to `y^{0,1} y^{1,2} y^{2,0}` -> column `0` of `X'^{2,0}` vanishes.
  have h20_col0 : forall i : Fin n, rep'.linPart (i, z0) (2, 0) = 0 := by
    let cyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hcoeff := permOrDetPoly_coeff_mon3_ne_zero F isDet cyc
    have hmon : mon3 ((0, 1) : Prod (Fin 3) (Fin 3)) (1, 2) (2, 0) =
        mon3 (0, cyc 0) (1, cyc 1) (2, cyc 2) := by
      have h0 : cyc 0 = 1 := by decide
      have h1 : cyc 1 = 2 := by decide
      have h2 : cyc 2 = 0 := by decide
      rw [h0, h1, h2]
    rw [<- hmon] at hcoeff
    apply lemma64_elim hf hstd' (by decide) (by decide) (by decide) hcoeff
    intro l k _ _ a b c0 hperm ha hb hc_0
    have h12_col0 : forall i : Fin n, rep'.linPart (i, z0) (1, 2) = 0 := fun i => by
      by_contra hne
      have hv := congrArg Fin.val (h14b' i z0 hne); dsimp [z0, iprev] at hv; omega
    have hpos : a = (1, 2) /\ l = iprev /\ b = (2, 0) := by
      rcases hperm with h | h | h | h | h | h
      all_goals
        cases h with
        | intro ha0 hbc0 =>
          cases hbc0 with
          | intro hb0 hc00 =>
            subst ha0; subst hb0; subst hc00
            try exact False.elim (hc_0 (h12_col0 k))
            try (have hkprev := h14b' l k hb; rw [hkprev] at hc_0
                 exact False.elim (hc_0 (h14d' _)))
            try (have hlprev := h14b' z0 l ha; rw [hlprev] at hb
                 exact False.elim (hb (h01_row_prev k)))
            try exact And.intro rfl (And.intro (h14b' z0 l ha) rfl)
    rw [hpos.2.1, hpos.2.2] at hb
    exact rank_le_one_col_zero_of_entry_zero (hrk' (2, 0)) hb (h14d' (2, 0))
  -- Column `0` of `X'^{1,1}` vanishes by `(10d)` + `(10c)` + rank-1.
  have h11_col0 : forall i : Fin n, rep'.linPart (i, z0) (1, 1) = 0 :=
    rank_le_one_col_zero_of_entry_zero (hrk' (1, 1)) h10de'.1 (h10c' (1, 1))
  -- Apply repaired Lemma 6.4 to `y^{1,1} y^{0,2} y^{2,0}` -> `X'^{0,2}` appears in column `0`.
  have h02_col0 : Exists fun k1 : Fin n => Ne (rep'.linPart (k1, z0) (0, 2)) 0 := by
    have hcoeff := permOrDetPoly_coeff_mon3_ne_zero F isDet (Equiv.swap (0 : Fin 3) 2)
    have hmon : mon3 ((1, 1) : Prod (Fin 3) (Fin 3)) (0, 2) (2, 0) =
        mon3 (0, Equiv.swap (0 : Fin 3) 2 0) (1, Equiv.swap (0 : Fin 3) 2 1)
          (2, Equiv.swap (0 : Fin 3) 2 2) := by
      simp only [mon3, Equiv.swap_apply_left, Equiv.swap_apply_right,
        show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide]; abel
    rw [<- hmon] at hcoeff
    apply lemma64_elim hf hstd' (by decide) (by decide) (by decide) hcoeff
    intro _ k _ _ a b c0 hperm _ _ hc_0
    rcases hperm with h | h | h | h | h | h
    all_goals
      cases h with
      | intro ha0 hbc0 =>
        cases hbc0 with
        | intro hb0 hc00 =>
          subst ha0; subst hb0; subst hc00
          try exact False.elim (hc_0 (h20_col0 k))
          try exact False.elim (hc_0 (h11_col0 k))
          try exact Exists.intro k hc_0
  -- All three of `y^{0,2}, y^{2,1}, y^{1,0}` vanish on row `0`, contradicting Lemma 6.4.
  cases h02_col0 with
  | intro k1 hk1 =>
    have h02_row0 : forall j : Fin n, rep'.linPart (z0, j) (0, 2) = 0 :=
      rank_le_one_row_zero_of_entry_zero (hrk' (0, 2)) hk1
        ((lemma61_partI (by omega) hf hstd').2 (0, 2))
    have h21_row0 : forall j : Fin n, rep'.linPart (z0, j) (2, 1) = 0 :=
      rank_le_one_row_zero_of_entry_zero (hrk' (2, 1)) h14c2' (h6b' (2, 1))
    have h10_row0 : forall j : Fin n, rep'.linPart (z0, j) (1, 0) = 0 :=
      rank_le_one_row_zero_of_entry_zero (hrk' (1, 0)) h10_last2 (h15 (1, 0))
    let cyc2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
    have hcoeff := permOrDetPoly_coeff_mon3_ne_zero F isDet cyc2
    have hmon : mon3 ((0, 2) : Prod (Fin 3) (Fin 3)) (2, 1) (1, 0) =
        mon3 (0, cyc2 0) (1, cyc2 1) (2, cyc2 2) := by
      have h0 : cyc2 0 = 2 := by decide
      have h1 : cyc2 1 = 0 := by decide
      have h2 : cyc2 2 = 1 := by decide
      rw [h0, h1, h2]; simp only [mon3]; abel
    rw [<- hmon] at hcoeff
    apply lemma64_elim hf hstd' (by decide) (by decide) (by decide) hcoeff
    intro l _ _ _ a _ _ hperm ha _ _
    rcases hperm with h | h | h | h | h | h
    all_goals
      cases h with
      | intro ha0 hbc0 =>
        cases hbc0 with
        | intro hb0 hc00 =>
          subst ha0; subst hb0; subst hc00
          try exact ha (h02_row0 l)
          try exact ha (h21_row0 l)
          try exact ha (h10_row0 l)

-- Helper: Case 2.2 (Subcases 2.2.1 and 2.2.2) of Lemma 6.3 (with zeroing repair).
private theorem lemma63_case22 {F : Type*} [Field F] {n : Nat} {isDet : Bool}
    (hn5 : 5 <= n) {rep : AffineDetRep F (permOrDetPoly F 3 isDet) n}
    (hstd : IsStandardDetRep rep) (hrk : IsRankKDetRep rep 1)
    (h6 : forall i j : Fin n,
      Ne (rep.linPart (i, j) (0, 0)) 0 <-> i = Fin.mk 1 (by omega) /\ j = Fin.mk 0 hstd.1)
    (h10b : forall i j : Fin n,
      Ne (rep.linPart (i, j) (2, 2)) 0 <-> i = Fin.mk 0 hstd.1 /\ j = Fin.mk (n - 1) (by omega))
    (h14b : forall i j : Fin n,
      Ne (rep.linPart (i, j) (1, 2)) 0 -> j = Fin.mk (n - 2) (by omega))
    (h14c1 : Ne (rep.linPart (Fin.mk 0 hstd.1, Fin.mk (n - 2) (by omega)) (1, 2)) 0)
    (h22_a : Ne (rep.linPart (Fin.mk 2 (by omega), Fin.mk 0 hstd.1) (1, 0)) 0) :
    False := by
  let z0 : Fin n := Fin.mk 0 hstd.1
  let i1 : Fin n := Fin.mk 1 (by omega)
  let i2 : Fin n := Fin.mk 2 (by omega)
  let iprev : Fin n := Fin.mk (n - 2) (by omega)
  let ilast : Fin n := Fin.mk (n - 1) (by omega)
  let c : Fin n -> F := fun a =>
    if a = z0 \/ a = i1 \/ a = i2 \/ a = iprev \/ a = ilast then 0
    else - rep.linPart (a, z0) (1, 0) * Inv.inv (rep.linPart (i2, z0) (1, 0))
  have hc0 : c z0 = 0 := by simp [c]
  have hc2 : c i2 = 0 := by simp [c]
  have hcprev : c iprev = 0 := by simp [c]
  have hclast : c ilast = 0 := by simp [c]
  let rep' := elimConjCol0DetRep rep i2 c hc2
  have hpres := elimConjCol0DetRep_preserves hstd hrk i2 (by dsimp [i2]; omega) c hc0 hc2
  have hstd' := hpres.1; have hrk' := hpres.2
  have hf := permOrDetPoly_isHomogeneous F 3 isDet
  have h6' : forall i j : Fin n, Ne (rep'.linPart (i, j) (0, 0)) 0 <-> i = i1 /\ j = z0 :=
    elimConjCol0_preserves_unique hc2 (0, 0) h6
      (fun h => by have := congrArg Fin.val h; dsimp [i2, i1] at this; omega) hc0
  have h10b' : forall i j : Fin n, Ne (rep'.linPart (i, j) (2, 2)) 0 <-> i = z0 /\ j = ilast :=
    elimConjCol0_preserves_unique hc2 (2, 2) h10b
      (fun h => by have := congrArg Fin.val h; dsimp [i2, z0] at this; omega) hclast
  have h14b' : forall i j : Fin n, Ne (rep'.linPart (i, j) (1, 2)) 0 -> j = iprev :=
    elimConjCol0_preserves_colSupp hc2 (1, 2) h14b hcprev
  have h14c1' : Ne (rep'.linPart (z0, iprev) (1, 2)) 0 := by
    rw [elimConjCol0DetRep_linPart, hc0, zero_mul, add_zero,
      ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [iprev, i2] at this; omega),
      sub_zero]
    exact h14c1
  have h6b' : forall t, rep'.linPart (z0, i1) t = 0 :=
    row0_entry_zero_of_col0_pivot_and_rankOne (le_refl 3) hf hstd' hrk'
      (fun h => by have := congrArg Fin.val h; dsimp [i1, z0] at this; omega)
      ((h6' i1 z0).mpr (And.intro rfl rfl))
      (fun k _ hki1 => Or.inl (by by_contra hne; exact hki1 ((h6' k z0).mp hne).1))
  have h10c' : forall t, rep'.linPart (ilast, z0) t = 0 :=
    col0_entry_zero_of_row0_pivot_and_rankOne (le_refl 3) hf hstd' hrk'
      (fun h => by have := congrArg Fin.val h; dsimp [ilast, z0] at this; omega)
      ((h10b' z0 ilast).mpr (And.intro rfl rfl))
      (fun l _ hll => Or.inl (by by_contra hne; exact hll ((h10b' z0 l).mp hne).2))
  have h14d' : forall t, rep'.linPart (iprev, z0) t = 0 :=
    col0_entry_zero_of_row0_pivot_and_rankOne (le_refl 3) hf hstd' hrk'
      (fun h => by have := congrArg Fin.val h; dsimp [iprev, z0] at this; omega)
      h14c1' (fun l _ hll => Or.inl (by by_contra hne; exact hll (h14b' z0 l hne)))
  have h10de' := lemma63_step10de (by omega) hstd' h6' h10b'
  have h22_a' : Ne (rep'.linPart (i2, z0) (1, 0)) 0 := by
    rw [elimConjCol0DetRep_linPart, hc2, zero_mul, add_zero,
      ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [z0, i2] at this; omega),
      sub_zero]
    exact h22_a
  have h10_clear : forall a : Fin n,
      Ne a z0 -> Ne a i1 -> Ne a i2 -> rep'.linPart (a, z0) (1, 0) = 0 := by
    intro a ha0 ha1 ha2
    by_cases hap : a = iprev
    . rw [hap]; exact h14d' (1, 0)
    . by_cases hal : a = ilast
      . rw [hal]; exact h10c' (1, 0)
      . rw [elimConjCol0DetRep_linPart,
          ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [z0, i2] at this; omega),
          sub_zero]
        have hcond : Not (a = z0 \/ a = i1 \/ a = i2 \/ a = iprev \/ a = ilast) := by
          intro h; rcases h with h | h | h | h | h
          . exact ha0 h
          . exact ha1 h
          . exact ha2 h
          . exact hap h
          . exact hal h
        dsimp only [c]; rw [ite_eq_right hcond]
        exact add_neg_mul_inv_mul_eq_zero h22_a
  have h15b : forall t, rep'.linPart (z0, i2) t = 0 :=
    row0_entry_zero_of_col0_pivot_and_rankOne (le_refl 3) hf hstd' hrk'
      (fun h => by have := congrArg Fin.val h; dsimp [i2, z0] at this; omega) h22_a'
      (fun k hk0 hki2 => by
        by_cases hk1 : k = i1
        . exact Or.inr (fun t => by rw [hk1]; exact h6b' t)
        . exact Or.inl (h10_clear k hk0 hk1 hki2))
  -- Re-invoke repaired Lemma 6.4 on `y^{0,1} y^{1,0} y^{2,2}` -> `X'^{0,1}_{ilast, 2} != 0`.
  have h10_row_last : forall j : Fin n, rep'.linPart (ilast, j) (1, 0) = 0 :=
    rank_le_one_row_zero_of_entry_zero (hrk' (1, 0)) h22_a' (h10c' (1, 0))
  have h01_last2 : Ne (rep'.linPart (ilast, i2) (0, 1)) 0 := by
    have hcoeff := permOrDetPoly_coeff_mon3_ne_zero F isDet (Equiv.swap (0 : Fin 3) 1)
    have hmon : mon3 ((0, 1) : Prod (Fin 3) (Fin 3)) (1, 0) (2, 2) =
        mon3 (0, Equiv.swap (0 : Fin 3) 1 0) (1, Equiv.swap (0 : Fin 3) 1 1)
          (2, Equiv.swap (0 : Fin 3) 1 2) := by
      simp [mon3, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
    rw [<- hmon] at hcoeff
    apply lemma64_elim hf hstd' (by decide) (by decide) (by decide) hcoeff
    intro l k hl0 hk0 a b c0 hperm ha hb hc_0
    have ha_eq : a = (2, 2) /\ l = ilast := by
      rcases hperm with h | h | h | h | h | h
      all_goals
        cases h with
        | intro ha0 hbc0 =>
          cases hbc0 with
          | intro hb0 hc00 =>
            subst ha0; subst hb0; subst hc00
            try exact False.elim (hl0 ((h10b' l k).mp hb).1)
            try exact False.elim (hk0 ((h10b' k z0).mp hc_0).1)
            try exact And.intro rfl ((h10b' z0 l).mp ha).2
    rw [ha_eq.2] at hb
    have hbc : b = (0, 1) /\ c0 = (1, 0) := by
      rcases hperm with h | h | h | h | h | h
      all_goals
        cases h with
        | intro ha0 hbc0 =>
          cases hbc0 with
          | intro hb0 hc00 =>
            subst ha0; subst hb0; subst hc00
            try exact False.elim ((by decide : Ne ((0, 1) : Prod (Fin 3) (Fin 3)) (2, 2)) ha_eq.1)
            try exact False.elim ((by decide : Ne ((1, 0) : Prod (Fin 3) (Fin 3)) (2, 2)) ha_eq.1)
            try exact False.elim (hb (h10_row_last k))
            try exact And.intro rfl rfl
    rw [hbc.1] at hb; rw [hbc.2] at hc_0
    have hk_ne1 : Ne k i1 := fun h => by
      rw [h] at hb; exact hb (h10de'.2 (0, 1) (by decide))
    have hk_eq2 : k = i2 := by by_contra hk2; exact hc_0 (h10_clear k hk0 hk_ne1 hk2)
    rw [<- hk_eq2]; exact hb
  have h01_col0 : forall i : Fin n, rep'.linPart (i, z0) (0, 1) = 0 :=
    rank_le_one_col_zero_of_entry_zero (hrk' (0, 1)) h01_last2 (h10c' (0, 1))
  have h01_row0 : forall j : Fin n, rep'.linPart (z0, j) (0, 1) = 0 :=
    rank_le_one_row_zero_of_entry_zero (hrk' (0, 1)) h01_last2 (h15b (0, 1))
  have hforb : (permOrDetPoly F 3 isDet).coeff
      (mon3 ((2, 2) : Prod (Fin 3) (Fin 3)) (0, 1) (2, 0)) = 0 :=
    permOrDetPoly_coeff_mon3_eq_zero_of_bad F isDet (Or.inr (Or.inl rfl))
  -- Split into Case 2.2.1 (`exists j0 outside {0, 1, 2, n-2, n-1}`) vs Case 2.2.2.
  by_cases h221 : Exists fun j0 : Fin n =>
      Ne j0 z0 /\ Ne j0 i1 /\ Ne j0 i2 /\ Ne j0 iprev /\ Ne j0 ilast /\
        Ne (rep'.linPart (j0, z0) (2, 0)) 0
  . cases h221 with
    | intro j0 hj0 =>
      have hj0_z : Ne j0 z0 := hj0.1
      have hj0_2 : Ne j0 i2 := hj0.2.2.1
      have hj0_ne : Ne (rep'.linPart (j0, z0) (2, 0)) 0 := hj0.2.2.2.2.2
      let d : Fin n -> F := fun a =>
        if a = z0 \/ a = j0 \/ a = iprev \/ a = ilast then 0
        else - rep'.linPart (a, z0) (2, 0) * Inv.inv (rep'.linPart (j0, z0) (2, 0))
      have hd0 : d z0 = 0 := by simp [d]
      have hdj : d j0 = 0 := by simp [d]
      have hdp : d iprev = 0 := by simp [d]
      have hdl : d ilast = 0 := by simp [d]
      let rep2 := elimConjCol0DetRep rep' j0 d hdj
      have hpres2 := elimConjCol0DetRep_preserves hstd' hrk' j0
        (fun hz => hj0_z (Fin.ext hz)) d hd0 hdj
      have hstd2 := hpres2.1; have hrk2 := hpres2.2
      have h10b2 : forall i j : Fin n,
          Ne (rep2.linPart (i, j) (2, 2)) 0 <-> i = z0 /\ j = ilast :=
        elimConjCol0_preserves_unique hdj (2, 2) h10b' hj0_z hdl
      have h14b2 : forall i j : Fin n, Ne (rep2.linPart (i, j) (1, 2)) 0 -> j = iprev :=
        elimConjCol0_preserves_colSupp hdj (1, 2) h14b' hdp
      have h01_col0_2 : forall i : Fin n, rep2.linPart (i, z0) (0, 1) = 0 := fun i => by
        rw [elimConjCol0DetRep_linPart, h01_col0 i, h01_col0 j0, mul_zero, add_zero,
          ite_eq_right (Ne.symm hj0_z), sub_zero]
      have h01_row0_2 : forall j : Fin n, rep2.linPart (z0, j) (0, 1) = 0 := fun j => by
        rw [elimConjCol0DetRep_linPart, hd0, zero_mul, add_zero, h01_row0 j]
        have hs0 : Finset.sum Finset.univ (fun r : Fin n =>
            (rep'.linPart (z0, r) (0, 1) + 0 * rep'.linPart (j0, r) (0, 1)) * d r) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [h01_row0 r, zero_mul, add_zero, zero_mul]
        rw [hs0, ite_self, sub_zero]
      have h01_last2_2 : Ne (rep2.linPart (ilast, i2) (0, 1)) 0 := by
        rw [elimConjCol0DetRep_linPart, hdl, zero_mul, add_zero,
          ite_eq_right (Ne.symm hj0_2), sub_zero]
        exact h01_last2
      have h20_col0_2 : forall a : Fin n, Ne (rep2.linPart (a, z0) (2, 0)) 0 <-> a = j0 := by
        intro a
        rw [elimConjCol0DetRep_linPart, ite_eq_right (Ne.symm hj0_z), sub_zero]
        constructor
        . intro hne; by_contra haj
          by_cases haz : a = z0
          . rw [haz, hd0, zero_mul, add_zero] at hne
            exact hne ((lemma61_partI (by omega) hf hstd').2 (2, 0))
          . by_cases hap : a = iprev
            . rw [hap, hdp, zero_mul, add_zero] at hne; exact hne (h14d' (2, 0))
            . by_cases hal : a = ilast
              . rw [hal, hdl, zero_mul, add_zero] at hne; exact hne (h10c' (2, 0))
              . have hcond : Not (a = z0 \/ a = j0 \/ a = iprev \/ a = ilast) := by
                  intro h; rcases h with h | h | h | h
                  . exact haz h
                  . exact haj h
                  . exact hap h
                  . exact hal h
                dsimp only [d] at hne
                rw [ite_eq_right hcond] at hne
                exact hne (add_neg_mul_inv_mul_eq_zero hj0_ne)
        . intro ha; rw [ha, hdj, zero_mul, add_zero]; exact hj0_ne
      -- Apply repaired Lemma 6.4 to `y^{0,1} y^{1,2} y^{2,0}` on `rep2` -> `X2^{0,1}_{iprev, j0} != 0`.
      let cyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
      have hcoeff := permOrDetPoly_coeff_mon3_ne_zero F isDet cyc
      have hmon : mon3 ((0, 1) : Prod (Fin 3) (Fin 3)) (1, 2) (2, 0) =
          mon3 (0, cyc 0) (1, cyc 1) (2, cyc 2) := by
        have h0 : cyc 0 = 1 := by decide
        have h1 : cyc 1 = 2 := by decide
        have h2 : cyc 2 = 0 := by decide
        rw [h0, h1, h2]
      rw [<- hmon] at hcoeff
      have h01_prev_j0 : Ne (rep2.linPart (iprev, j0) (0, 1)) 0 := by
        apply lemma64_elim hf hstd2 (by decide) (by decide) (by decide) hcoeff
        intro l k _ _ a b c0 hperm ha hb hc_0
        have h12_col0_2 : forall i : Fin n, rep2.linPart (i, z0) (1, 2) = 0 := fun i => by
          by_contra hne
          have hv := congrArg Fin.val (h14b2 i z0 hne); dsimp [z0, iprev] at hv; omega
        rcases hperm with h | h | h | h | h | h
        all_goals
          cases h with
          | intro ha0 hbc0 =>
            cases hbc0 with
            | intro hb0 hc00 =>
              subst ha0; subst hb0; subst hc00
              try exact False.elim (ha (h01_row0_2 l))
              try exact False.elim (hc_0 (h01_col0_2 k))
              try exact False.elim (hc_0 (h12_col0_2 k))
              try (rw [h14b2 z0 l ha, (h20_col0_2 k).mp hc_0] at hb; exact hb)
      have h01_last_j0 : Ne (rep2.linPart (ilast, j0) (0, 1)) 0 :=
        (rank_le_one_rect_ne_zero (hrk2 (0, 1)) h01_last2_2 h01_prev_j0).1
      have hsum := deg3_coeff_unique_row0_zero_col0 hf hstd2
        (by decide : Ne ((2, 2) : Prod (Fin 3) (Fin 3)) (0, 1))
        (by decide : Ne ((2, 2) : Prod (Fin 3) (Fin 3)) (2, 0))
        (by decide : Ne ((0, 1) : Prod (Fin 3) (Fin 3)) (2, 0))
        (fun h => by have := congrArg Fin.val h; dsimp [ilast, z0] at this; omega)
        (fun i j h => (h10b2 i j).mp h) h01_col0_2
      rw [hforb] at hsum
      rw [Finset.sum_eq_single j0] at hsum
      . exact mul_ne_zero (mul_ne_zero ((h10b2 z0 ilast).mpr (And.intro rfl rfl)) h01_last_j0)
          ((h20_col0_2 j0).mpr rfl) hsum.symm
      . intro k _ hkj
        have hk0 : rep2.linPart (k, z0) (2, 0) = 0 := by
          by_contra hne; exact hkj ((h20_col0_2 k).mp hne)
        rw [hk0, mul_zero]
      . intro hm; exact False.elim (hm (Finset.mem_erase.mpr (And.intro hj0_z (Finset.mem_univ j0))))
  . -- Case 2.2.2: in col `0`, `y^{2,0}` appears only in rows `1` and/or `2`.
    have h20_only12 : forall k : Fin n, Ne k i1 -> Ne k i2 -> rep'.linPart (k, z0) (2, 0) = 0 := by
      intro k hk1 hk2; by_contra hne
      by_cases hk0 : k = z0
      . rw [hk0] at hne; exact hne ((lemma61_partI (by omega) hf hstd').2 (2, 0))
      . by_cases hkp : k = iprev
        . rw [hkp] at hne; exact hne (h14d' (2, 0))
        . by_cases hkl : k = ilast
          . rw [hkl] at hne; exact hne (h10c' (2, 0))
          . exact h221 (Exists.intro k (And.intro hk0 (And.intro hk1 (And.intro hk2
              (And.intro hkp (And.intro hkl hne))))))
    let cyc : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have hcoeff := permOrDetPoly_coeff_mon3_ne_zero F isDet cyc
    have hmon : mon3 ((0, 1) : Prod (Fin 3) (Fin 3)) (1, 2) (2, 0) =
        mon3 (0, cyc 0) (1, cyc 1) (2, cyc 2) := by
      have h0 : cyc 0 = 1 := by decide
      have h1 : cyc 1 = 2 := by decide
      have h2 : cyc 2 = 0 := by decide
      rw [h0, h1, h2]
    rw [<- hmon] at hcoeff
    apply lemma64_elim hf hstd' (by decide) (by decide) (by decide) hcoeff
    intro l k _ _ a b c0 hperm ha hb hc_0
    have h12_col0 : forall i : Fin n, rep'.linPart (i, z0) (1, 2) = 0 := fun i => by
      by_contra hne
      have hv := congrArg Fin.val (h14b' i z0 hne); dsimp [z0, iprev] at hv; omega
    have hstep : Ne (rep'.linPart (iprev, k) (0, 1)) 0 /\ Ne (rep'.linPart (k, z0) (2, 0)) 0 := by
      rcases hperm with h | h | h | h | h | h
      all_goals
        cases h with
        | intro ha0 hbc0 =>
          cases hbc0 with
          | intro hb0 hc00 =>
            subst ha0; subst hb0; subst hc00
            try exact False.elim (ha (h01_row0 l))
            try exact False.elim (hc_0 (h01_col0 k))
            try exact False.elim (hc_0 (h12_col0 k))
            try (rw [h14b' z0 l ha] at hb; exact And.intro hb hc_0)
    by_cases hk1 : k = i1
    . rw [hk1] at hstep
      have h01_last1 := (rank_le_one_rect_ne_zero (hrk' (0, 1)) h01_last2 hstep.1).1
      exact h01_last1 (h10de'.2 (0, 1) (by decide))
    . have hk2 : k = i2 := by by_contra hne2; exact hstep.2 (h20_only12 k hk1 hne2)
      rw [hk2] at hstep
      have hsum := deg3_coeff_unique_row0_zero_col0 hf hstd'
        (by decide : Ne ((2, 2) : Prod (Fin 3) (Fin 3)) (0, 1))
        (by decide : Ne ((2, 2) : Prod (Fin 3) (Fin 3)) (2, 0))
        (by decide : Ne ((0, 1) : Prod (Fin 3) (Fin 3)) (2, 0))
        (fun h => by have := congrArg Fin.val h; dsimp [ilast, z0] at this; omega)
        (fun i j h => (h10b' i j).mp h) h01_col0
      rw [hforb] at hsum
      rw [Finset.sum_eq_single i2] at hsum
      . exact mul_ne_zero (mul_ne_zero ((h10b' z0 ilast).mpr (And.intro rfl rfl)) h01_last2)
          hstep.2 hsum.symm
      . intro r _ hri2
        by_cases hr1 : r = i1
        . rw [hr1, h10de'.2 (0, 1) (by decide), mul_zero, zero_mul]
        . rw [h20_only12 r hr1 hri2, mul_zero]
      . intro hm
        exact False.elim (hm (Finset.mem_erase.mpr
          (And.intro (fun h => by have := congrArg Fin.val h; dsimp [i2, z0] at this; omega)
            (Finset.mem_univ i2))))

-- Stage 1 of Lemma 6.3: normalize a standard rank-1 rep so `y^{0,0}` occurs uniquely at `(1, 0)`.
private theorem lemma63_stage1_normalize_00 {F : Type*} [Field F] {n : Nat} {isDet : Bool}
    {rep0 : AffineDetRep F (permOrDetPoly F 3 isDet) n}
    (hstd0 : IsStandardDetRep rep0) (hrk0 : IsRankKDetRep rep0 1) :
    Exists fun hn2 : 2 <= n => Exists fun rep4 : AffineDetRep F (permOrDetPoly F 3 isDet) n =>
      IsStandardDetRep rep4 /\ IsRankKDetRep rep4 1 /\
        forall i j : Fin n, Ne (rep4.linPart (i, j) (0, 0)) 0 <->
          i = Fin.mk 1 (by omega) /\ j = Fin.mk 0 (by omega) := by
  have hf := permOrDetPoly_isHomogeneous F 3 isDet
  have hdiag := permOrDetPoly_coeff_mon3_ne_zero F isDet (1 : Equiv.Perm (Fin 3))
  simp only [Equiv.Perm.coe_one, id_eq] at hdiag
  apply lemma64_elim hf hstd0 (by decide) (by decide) (by decide) hdiag
  intro _ k0 _ hk0_ne _ _ c0 _ _ _ hc0_ne
  have hn2 : 2 <= n := by
    have hv : Ne k0.val 0 := fun h => hk0_ne (Fin.ext h)
    have := k0.isLt; omega
  let z0 : Fin n := Fin.mk 0 (by omega)
  let i1 : Fin n := Fin.mk 1 (by omega)
  let rep1 := varPermDetRep rep0 hstd0.1 (Equiv.swap 0 c0.1) (Equiv.swap 0 c0.2)
  have hp1 := varPermDetRep_preserves hstd0 hrk0 (Equiv.swap 0 c0.1) (Equiv.swap 0 c0.2)
  have hk0_00 : Ne (rep1.linPart (k0, z0) (0, 0)) 0 :=
    (hp1.2.2 k0 z0 0 0).mpr (by simpa using hc0_ne)
  let rep2 := permConjDetRep rep1 (Equiv.swap i1 k0)
  have hsw1_0 : Equiv.swap i1 k0 z0 = z0 :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp [z0, i1] at this; omega)
      (Ne.symm hk0_ne)
  have hp2 := permConjDetRep_preserves hp1.1 hp1.2.1 (Equiv.swap i1 k0) hsw1_0
  have h2_10 : Ne (rep2.linPart (i1, z0) (0, 0)) 0 := by
    rw [permConjDetRep_linPart, Equiv.swap_apply_left, hsw1_0]; exact hk0_00
  let cFC : Fin n -> F := fun b =>
    if b = z0 then 0 else - rep2.linPart (i1, b) (0, 0) * Inv.inv (rep2.linPart (i1, z0) (0, 0))
  let rep3 := firstColClearDetRep rep2 cFC
  have hp3 := firstColClearDetRep_preserves hp2.1 hp2.2 cFC
  have h3_10 : Ne (rep3.linPart (i1, z0) (0, 0)) 0 := by
    rw [firstColClearDetRep_linPart, dite_eq_right (by dsimp [z0]; omega), add_zero]; exact h2_10
  have h3_row1 : forall b : Fin n, Ne b z0 -> rep3.linPart (i1, b) (0, 0) = 0 := by
    intro b hb
    have hbv : Ne b.val 0 := fun h => hb (Fin.ext h)
    rw [firstColClearDetRep_linPart, dite_eq_left hbv]
    dsimp only [cFC]; rw [ite_eq_right hb]
    have heq0 : Fin.mk 0 (by omega : 0 < n) = z0 := rfl
    rw [heq0]
    exact add_mul_neg_mul_inv_eq_zero h2_10
  let cEC : Fin n -> F := fun a =>
    if a = z0 \/ a = i1 then 0
    else - rep3.linPart (a, z0) (0, 0) * Inv.inv (rep3.linPart (i1, z0) (0, 0))
  have hcEC0 : cEC z0 = 0 := by simp [cEC]
  have hcEC1 : cEC i1 = 0 := by simp [cEC]
  let rep4 := elimConjCol0DetRep rep3 i1 cEC hcEC1
  have hp4 := elimConjCol0DetRep_preserves hp3.1 hp3.2 i1 (by dsimp [i1]; omega) cEC hcEC0 hcEC1
  have h4_10 : Ne (rep4.linPart (i1, z0) (0, 0)) 0 := by
    rw [elimConjCol0DetRep_linPart, hcEC1, zero_mul, add_zero,
      ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [z0, i1] at this; omega), sub_zero]
    exact h3_10
  have h6 : forall i j : Fin n, Ne (rep4.linPart (i, j) (0, 0)) 0 <-> i = i1 /\ j = z0 := by
    have hcol0 : forall a : Fin n, Ne a i1 -> rep4.linPart (a, z0) (0, 0) = 0 := by
      intro a hai1
      rw [elimConjCol0DetRep_linPart,
        ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [z0, i1] at this; omega),
        sub_zero]
      by_cases haz : a = z0
      . rw [haz, hcEC0, zero_mul, add_zero]; exact (lemma61_partI (by omega) hf hp3.1).2 (0, 0)
      . dsimp only [cEC]; rw [ite_eq_right (fun h => Or.elim h haz hai1)]
        exact add_neg_mul_inv_mul_eq_zero h3_10
    have hrow1 : forall b : Fin n, Ne b z0 -> rep4.linPart (i1, b) (0, 0) = 0 := by
      intro b hb
      rw [elimConjCol0DetRep_linPart, hcEC1, zero_mul, add_zero, h3_row1 b hb]
      have hs0 : Finset.sum Finset.univ (fun r : Fin n =>
          (rep3.linPart (i1, r) (0, 0) + 0 * rep3.linPart (i1, r) (0, 0)) * cEC r) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases hr : r = z0
          . rw [hr, hcEC0, mul_zero]
          . rw [h3_row1 r hr, zero_mul, add_zero, zero_mul]
      rw [hs0, ite_self, sub_zero]
    intro i j; constructor
    . intro hne
      have hi : i = i1 := by
        by_contra hni
        exact hne (rank_le_one_row_zero_of_entry_zero (hp4.2 (0, 0)) h4_10 (hcol0 i hni) j)
      have hj : j = z0 := by
        by_contra hnj
        exact hne (rank_le_one_col_zero_of_entry_zero (hp4.2 (0, 0)) h4_10 (hrow1 j hnj) i)
      exact And.intro hi hj
    . intro h; rw [h.1, h.2]; exact h4_10
  exact Exists.intro hn2 (Exists.intro rep4 (And.intro hp4.1 (And.intro hp4.2 h6)))

-- Stage 2 of Lemma 6.3: normalize `y^{2,2}` uniquely to `(0, n - 1)` while preserving `(6)`.
private theorem lemma63_stage2_normalize_22 {F : Type*} [Field F] {n : Nat} {isDet : Bool}
    (hn2 : 2 <= n) {rep4 : AffineDetRep F (permOrDetPoly F 3 isDet) n}
    (hstd4 : IsStandardDetRep rep4) (hrk4 : IsRankKDetRep rep4 1)
    (h6 : forall i j : Fin n, Ne (rep4.linPart (i, j) (0, 0)) 0 <->
      i = Fin.mk 1 (by omega) /\ j = Fin.mk 0 (by omega)) :
    Exists fun hn3 : 3 <= n => Exists fun rep8 : AffineDetRep F (permOrDetPoly F 3 isDet) n =>
      IsStandardDetRep rep8 /\ IsRankKDetRep rep8 1 /\
        (forall i j : Fin n, Ne (rep8.linPart (i, j) (0, 0)) 0 <->
          i = Fin.mk 1 (by omega) /\ j = Fin.mk 0 (by omega)) /\
        (forall i j : Fin n, Ne (rep8.linPart (i, j) (2, 2)) 0 <->
          i = Fin.mk 0 (by omega) /\ j = Fin.mk (n - 1) (by omega)) := by
  have hf := permOrDetPoly_isHomogeneous F 3 isDet
  let z0 : Fin n := Fin.mk 0 (by omega)
  let i1 : Fin n := Fin.mk 1 (by omega)
  have h6b : forall t, rep4.linPart (z0, i1) t = 0 :=
    row0_entry_zero_of_col0_pivot_and_rankOne (le_refl 3) hf hstd4 hrk4
      (fun h => by have := congrArg Fin.val h; dsimp [i1, z0] at this; omega)
      ((h6 i1 z0).mpr (And.intro rfl rfl))
      (fun k _ hki1 => Or.inl (by by_contra hne; exact hki1 ((h6 k z0).mp hne).1))
  have hdiag := permOrDetPoly_coeff_mon3_ne_zero F isDet (1 : Equiv.Perm (Fin 3))
  simp only [Equiv.Perm.coe_one, id_eq] at hdiag
  apply lemma64_elim hf hstd4 (by decide) (by decide) (by decide) hdiag
  intro l1 _ hl1_0 _ a1 _ _ hperm1 ha1 _ _
  have hl1_ne1 : Ne l1 i1 := fun h => by rw [h] at ha1; exact ha1 (h6b a1)
  have hn3 : 3 <= n := by
    have hv0 : Ne l1.val 0 := fun h => hl1_0 (Fin.ext h)
    have hv1 : Ne l1.val 1 := fun h => hl1_ne1 (Fin.ext h)
    have := l1.isLt; omega
  let ilast : Fin n := Fin.mk (n - 1) (by omega)
  have ha1_ne00 : Ne a1 (0, 0) := fun h => by
    rw [h] at ha1
    have hv := congrArg Fin.val ((h6 z0 l1).mp ha1).1; dsimp [z0, i1] at hv; omega
  let tau2 : Equiv.Perm (Fin 3) := if a1 = (2, 2) then 1 else Equiv.swap 1 2
  let rep5 := varPermDetRep rep4 hstd4.1 tau2 tau2
  have hp5 := varPermDetRep_preserves hstd4 hrk4 tau2 tau2
  have htau2_0 : tau2.symm 0 = 0 := by
    by_cases h : a1 = (2, 2)
    . have h1 : tau2 = 1 := ite_eq_left h
      rw [h1]; exact show (1 : Equiv.Perm (Fin 3)).symm 0 = 0 by decide
    . have h2 : tau2 = Equiv.swap 1 2 := ite_eq_right h
      rw [h2]; exact show (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 by decide
  have h6_5 : forall i j : Fin n, Ne (rep5.linPart (i, j) (0, 0)) 0 <-> i = i1 /\ j = z0 := by
    intro i j; rw [hp5.2.2 i j 0 0, htau2_0]; exact h6 i j
  have h5_22 : Ne (rep5.linPart (z0, l1) (2, 2)) 0 := by
    rw [hp5.2.2 z0 l1 2 2]
    by_cases h : a1 = (2, 2)
    . have h1 : tau2 = 1 := ite_eq_left h
      rw [h1, show (1 : Equiv.Perm (Fin 3)).symm 2 = 2 by decide, <- h]; exact ha1
    . have ha11 : a1 = (1, 1) := by
        rcases hperm1 with h0 | h0 | h0 | h0 | h0 | h0
        all_goals
          cases h0 with
          | intro ha0 _ =>
            subst ha0
            try exact False.elim (ha1_ne00 rfl)
            try exact False.elim (h rfl)
            try rfl
      have h2 : tau2 = Equiv.swap 1 2 := ite_eq_right h
      rw [h2, show (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 by decide, <- ha11]; exact ha1
  let rep6 := permConjDetRep rep5 (Equiv.swap ilast l1)
  have hsw2_0 : Equiv.swap ilast l1 z0 = z0 :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp [z0, ilast] at this; omega)
      (Ne.symm hl1_0)
  have hsw2_1 : Equiv.swap ilast l1 i1 = i1 :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp [i1, ilast] at this; omega)
      (Ne.symm hl1_ne1)
  have hp6 := permConjDetRep_preserves hp5.1 hp5.2.1 (Equiv.swap ilast l1) hsw2_0
  have h6_6 : forall i j : Fin n, Ne (rep6.linPart (i, j) (0, 0)) 0 <-> i = i1 /\ j = z0 :=
    permConj_preserves_unique (Equiv.swap ilast l1) (0, 0) h6_5 hsw2_1 hsw2_0
  have h6_22 : Ne (rep6.linPart (z0, ilast) (2, 2)) 0 := by
    rw [permConjDetRep_linPart, hsw2_0, Equiv.swap_apply_left]; exact h5_22
  let cFR : Fin n -> F := fun a =>
    if a = z0 then 0 else - rep6.linPart (a, ilast) (2, 2) * Inv.inv (rep6.linPart (z0, ilast) (2, 2))
  let rep7 := firstRowClearDetRep rep6 cFR
  have hp7 := firstRowClearDetRep_preserves hp6.1 hp6.2 cFR
  have h6_7 : forall i j : Fin n, Ne (rep7.linPart (i, j) (0, 0)) 0 <-> i = i1 /\ j = z0 := by
    intro i j; rw [firstRowClearDetRep_linPart]
    have h00_row0 : rep6.linPart (Fin.mk 0 (by omega), j) (0, 0) = 0 := by
      by_contra hne
      have hv := congrArg Fin.val ((h6_6 _ j).mp hne).1; dsimp [i1] at hv; omega
    by_cases hi : Ne i.val 0
    . rw [dite_eq_left hi, h00_row0, mul_zero, add_zero]; exact h6_6 i j
    . rw [dite_eq_right hi, add_zero]; exact h6_6 i j
  have h7_22 : Ne (rep7.linPart (z0, ilast) (2, 2)) 0 := by
    rw [firstRowClearDetRep_linPart, dite_eq_right (by dsimp [z0]; omega), add_zero]; exact h6_22
  have h7_colLast : forall a : Fin n, Ne a z0 -> rep7.linPart (a, ilast) (2, 2) = 0 := by
    intro a ha
    have hav : Ne a.val 0 := fun h => ha (Fin.ext h)
    rw [firstRowClearDetRep_linPart, dite_eq_left hav]
    dsimp only [cFR]; rw [ite_eq_right ha]
    have heq0 : Fin.mk 0 (by omega : 0 < n) = z0 := rfl
    rw [heq0]
    exact add_neg_mul_inv_mul_eq_zero h6_22
  have h6b_7 : forall t, rep7.linPart (z0, i1) t = 0 :=
    row0_entry_zero_of_col0_pivot_and_rankOne (le_refl 3) hf hp7.1 hp7.2
      (fun h => by have := congrArg Fin.val h; dsimp [i1, z0] at this; omega)
      ((h6_7 i1 z0).mpr (And.intro rfl rfl))
      (fun k _ hki1 => Or.inl (by by_contra hne; exact hki1 ((h6_7 k z0).mp hne).1))
  let cER : Fin n -> F := fun b =>
    if b = z0 \/ b = i1 \/ b = ilast then 0
    else - rep7.linPart (z0, b) (2, 2) * Inv.inv (rep7.linPart (z0, ilast) (2, 2))
  have hcER0 : cER z0 = 0 := by simp [cER]
  have hcER1 : cER i1 = 0 := by simp [cER]
  have hcERl : cER ilast = 0 := by simp [cER]
  let rep8 := elimConjRow0DetRep rep7 ilast cER hcERl
  have hp8 := elimConjRow0DetRep_preserves hp7.1 hp7.2 ilast (by dsimp [ilast]; omega) cER hcER0 hcERl
  have h6_8 : forall i j : Fin n, Ne (rep8.linPart (i, j) (0, 0)) 0 <-> i = i1 /\ j = z0 :=
    elimConjRow0_preserves_unique hcERl (0, 0) h6_7
      (fun h => by have := congrArg Fin.val h; dsimp [ilast, z0] at this; omega) hcER1
  have h10b : forall i j : Fin n, Ne (rep8.linPart (i, j) (2, 2)) 0 <-> i = z0 /\ j = ilast := by
    have hrow0 : forall b : Fin n, Ne b ilast -> rep8.linPart (z0, b) (2, 2) = 0 := by
      intro b hbl
      rw [elimConjRow0DetRep_linPart,
        ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [z0, ilast] at this; omega),
        sub_zero]
      by_cases hb0 : b = z0
      . rw [hb0, hcER0, zero_mul, add_zero]; exact (lemma61_partI (by omega) hf hp7.1).2 (2, 2)
      . by_cases hb1 : b = i1
        . rw [hb1, hcER1, zero_mul, add_zero]; exact h6b_7 (2, 2)
        . have hcond : Not (b = z0 \/ b = i1 \/ b = ilast) := by
            intro h; rcases h with h | h | h
            . exact hb0 h
            . exact hb1 h
            . exact hbl h
          dsimp only [cER]; rw [ite_eq_right hcond]
          exact add_neg_mul_inv_mul_eq_zero h7_22
    have hcolL : forall a : Fin n, Ne a z0 -> rep8.linPart (a, ilast) (2, 2) = 0 := by
      intro a ha
      rw [elimConjRow0DetRep_linPart, hcERl, zero_mul, add_zero, h7_colLast a ha]
      have hs0 : Finset.sum Finset.univ (fun r : Fin n =>
          (rep7.linPart (r, ilast) (2, 2) + 0 * rep7.linPart (r, ilast) (2, 2)) * cER r) = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases hr : r = z0
          . rw [hr, hcER0, mul_zero]
          . rw [h7_colLast r hr, zero_mul, add_zero, zero_mul]
      rw [hs0, ite_self, sub_zero]
    have h8_22 : Ne (rep8.linPart (z0, ilast) (2, 2)) 0 := by
      rw [elimConjRow0DetRep_linPart, hcERl, zero_mul, add_zero,
        ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [z0, ilast] at this; omega),
        sub_zero]
      exact h7_22
    intro i j; constructor
    . intro hne
      have hi : i = z0 := by
        by_contra hni
        exact hne (rank_le_one_row_zero_of_entry_zero (hp8.2 (2, 2)) h8_22 (hcolL i hni) j)
      have hj : j = ilast := by
        by_contra hnj
        exact hne (rank_le_one_col_zero_of_entry_zero (hp8.2 (2, 2)) h8_22 (hrow0 j hnj) i)
      exact And.intro hi hj
    . intro h; rw [h.1, h.2]; exact h8_22
  exact Exists.intro hn3 (Exists.intro rep8 (And.intro hp8.1 (And.intro hp8.2 (And.intro h6_8 h10b))))

-- Stage 3a of Lemma 6.3: Case 2 normalization to `(14b)-(14d)` and dispatch into Cases 2.1 / 2.2.
private theorem lemma63_stage3_case2 {F : Type*} [Field F] {n : Nat} {isDet : Bool}
    (hn3 : 3 <= n) {rep9 : AffineDetRep F (permOrDetPoly F 3 isDet) n}
    (hstd9 : IsStandardDetRep rep9) (hrk9 : IsRankKDetRep rep9 1)
    (h6_9 : forall i j : Fin n, Ne (rep9.linPart (i, j) (0, 0)) 0 <->
      i = Fin.mk 1 (by omega) /\ j = Fin.mk 0 (by omega))
    (h10b_9 : forall i j : Fin n, Ne (rep9.linPart (i, j) (2, 2)) 0 <->
      i = Fin.mk 0 (by omega) /\ j = Fin.mk (n - 1) (by omega))
    (l0 : Fin n) (hl0_last : Ne l0 (Fin.mk (n - 1) (by omega)))
    (hl0_ne : Ne (rep9.linPart (Fin.mk 0 (by omega), l0) (1, 2)) 0) :
    False := by
  have hf := permOrDetPoly_isHomogeneous F 3 isDet
  let z0 : Fin n := Fin.mk 0 (by omega)
  let i1 : Fin n := Fin.mk 1 (by omega)
  let ilast : Fin n := Fin.mk (n - 1) (by omega)
  have h6b_9 : forall t, rep9.linPart (z0, i1) t = 0 :=
    row0_entry_zero_of_col0_pivot_and_rankOne (le_refl 3) hf hstd9 hrk9
      (fun h => by have := congrArg Fin.val h; dsimp [i1, z0] at this; omega)
      ((h6_9 i1 z0).mpr (And.intro rfl rfl))
      (fun k _ hki1 => Or.inl (by by_contra hne; exact hki1 ((h6_9 k z0).mp hne).1))
  have hl0_0 : Ne l0 z0 := fun h => by
    rw [h] at hl0_ne; exact hl0_ne ((lemma61_partI (by omega) hf hstd9).2 (1, 2))
  have hl0_1 : Ne l0 i1 := fun h => by rw [h] at hl0_ne; exact hl0_ne (h6b_9 (1, 2))
  have hn4 : 4 <= n := by
    have hv0 : Ne l0.val 0 := fun h => hl0_0 (Fin.ext h)
    have hv1 : Ne l0.val 1 := fun h => hl0_1 (Fin.ext h)
    have hvl : Ne l0.val (n - 1) := fun h => hl0_last (Fin.ext h)
    have := l0.isLt; omega
  let iprev : Fin n := Fin.mk (n - 2) (by omega)
  let rep10 := permConjDetRep rep9 (Equiv.swap iprev l0)
  have hsw3_0 : Equiv.swap iprev l0 z0 = z0 :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp [z0, iprev] at this; omega) (Ne.symm hl0_0)
  have hsw3_1 : Equiv.swap iprev l0 i1 = i1 :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp [i1, iprev] at this; omega) (Ne.symm hl0_1)
  have hsw3_l : Equiv.swap iprev l0 ilast = ilast :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp [ilast, iprev] at this; omega)
      (Ne.symm hl0_last)
  have hp10 := permConjDetRep_preserves hstd9 hrk9 (Equiv.swap iprev l0) hsw3_0
  have h6_10 : forall i j : Fin n, Ne (rep10.linPart (i, j) (0, 0)) 0 <-> i = i1 /\ j = z0 :=
    permConj_preserves_unique (Equiv.swap iprev l0) (0, 0) h6_9 hsw3_1 hsw3_0
  have h10b_10 : forall i j : Fin n, Ne (rep10.linPart (i, j) (2, 2)) 0 <-> i = z0 /\ j = ilast :=
    permConj_preserves_unique (Equiv.swap iprev l0) (2, 2) h10b_9 hsw3_0 hsw3_l
  have h6b_10 : forall t, rep10.linPart (z0, i1) t = 0 :=
    row0_entry_zero_of_col0_pivot_and_rankOne (le_refl 3) hf hp10.1 hp10.2
      (fun h => by have := congrArg Fin.val h; dsimp [i1, z0] at this; omega)
      ((h6_10 i1 z0).mpr (And.intro rfl rfl))
      (fun k _ hki1 => Or.inl (by by_contra hne; exact hki1 ((h6_10 k z0).mp hne).1))
  have h12 : Ne (rep10.linPart (z0, iprev) (1, 2)) 0 := by
    rw [permConjDetRep_linPart, hsw3_0, Equiv.swap_apply_left]; exact hl0_ne
  let cP : Fin n -> F := fun b =>
    if b = z0 \/ b = i1 \/ b = iprev then 0
    else - rep10.linPart (z0, b) (1, 2) * Inv.inv (rep10.linPart (z0, iprev) (1, 2))
  have hcP0 : cP z0 = 0 := by simp [cP]
  have hcP1 : cP i1 = 0 := by simp [cP]
  have hcPp : cP iprev = 0 := by simp [cP]
  let rep11 := elimConjRow0DetRep rep10 iprev cP hcPp
  have hp11 := elimConjRow0DetRep_preserves hp10.1 hp10.2 iprev (by dsimp [iprev]; omega) cP hcP0 hcPp
  have h6_11 : forall i j : Fin n, Ne (rep11.linPart (i, j) (0, 0)) 0 <-> i = i1 /\ j = z0 :=
    elimConjRow0_preserves_unique hcPp (0, 0) h6_10
      (fun h => by have := congrArg Fin.val h; dsimp [iprev, z0] at this; omega) hcP1
  have h10b_11 : forall i j : Fin n, Ne (rep11.linPart (i, j) (2, 2)) 0 <-> i = z0 /\ j = ilast :=
    elimConjRow0_preserves_unique hcPp (2, 2) h10b_10
      (fun h => by have := congrArg Fin.val h; dsimp [iprev, ilast] at this; omega) hcP0
  have h14c1 : Ne (rep11.linPart (z0, iprev) (1, 2)) 0 := by
    rw [elimConjRow0DetRep_linPart, hcPp, zero_mul, add_zero,
      ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [z0, iprev] at this; omega),
      sub_zero]
    exact h12
  have h14b : forall i j : Fin n, Ne (rep11.linPart (i, j) (1, 2)) 0 -> j = iprev := by
    intro i j hne; by_contra hjp
    have hrow0 : rep11.linPart (z0, j) (1, 2) = 0 := by
      rw [elimConjRow0DetRep_linPart,
        ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [z0, iprev] at this; omega),
        sub_zero]
      by_cases hj0 : j = z0
      . rw [hj0, hcP0, zero_mul, add_zero]; exact (lemma61_partI (by omega) hf hp10.1).2 (1, 2)
      . by_cases hj1 : j = i1
        . rw [hj1, hcP1, zero_mul, add_zero]; exact h6b_10 (1, 2)
        . have hcond : Not (j = z0 \/ j = i1 \/ j = iprev) := by
            intro h; rcases h with h | h | h
            . exact hj0 h
            . exact hj1 h
            . exact hjp h
          dsimp only [cP]; rw [ite_eq_right hcond]
          exact add_neg_mul_inv_mul_eq_zero h12
    exact hne (rank_le_one_col_zero_of_entry_zero (hp11.2 (1, 2)) h14c1 hrow0 i)
  have h10c_11 : forall t, rep11.linPart (ilast, z0) t = 0 :=
    col0_entry_zero_of_row0_pivot_and_rankOne (le_refl 3) hf hp11.1 hp11.2
      (fun h => by have := congrArg Fin.val h; dsimp [ilast, z0] at this; omega)
      ((h10b_11 z0 ilast).mpr (And.intro rfl rfl))
      (fun l _ hll => Or.inl (by by_contra hne; exact hll ((h10b_11 z0 l).mp hne).2))
  have h14d : forall t, rep11.linPart (iprev, z0) t = 0 :=
    col0_entry_zero_of_row0_pivot_and_rankOne (le_refl 3) hf hp11.1 hp11.2
      (fun h => by have := congrArg Fin.val h; dsimp [iprev, z0] at this; omega)
      h14c1 (fun l _ hll => Or.inl (by by_contra hne; exact hll (h14b z0 l hne)))
  have h10de_11 := lemma63_step10de (by omega) hp11.1 h6_11 h10b_11
  -- Derive `(14c2)`: `X^{2,1}_{iprev, 1} != 0` via repaired Lemma 6.4 on `y^{0,0} y^{1,2} y^{2,1}`.
  have h2c := permOrDetPoly_coeff_mon3_ne_zero F isDet (Equiv.swap (1 : Fin 3) 2)
  have hmon2c : mon3 ((0, 0) : Prod (Fin 3) (Fin 3)) (1, 2) (2, 1) =
      mon3 (0, Equiv.swap (1 : Fin 3) 2 0) (1, Equiv.swap (1 : Fin 3) 2 1)
        (2, Equiv.swap (1 : Fin 3) 2 2) := by
    simp [mon3, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]
  rw [<- hmon2c] at h2c
  have h14c2 : Ne (rep11.linPart (iprev, i1) (2, 1)) 0 := by
    apply lemma64_elim hf hp11.1 (by decide) (by decide) (by decide) h2c
    intro l k hl0 hk0 a b c0 hperm ha hb hc_0
    have h12_col1 : forall i : Fin n, rep11.linPart (i, i1) (1, 2) = 0 := fun i => by
      by_contra hne
      have hv := congrArg Fin.val (h14b i i1 hne); dsimp [i1, iprev] at hv; omega
    rcases hperm with h | h | h | h | h | h
    all_goals
      cases h with
      | intro ha0 hbc0 =>
        cases hbc0 with
        | intro hb0 hc00 =>
          subst ha0; subst hb0; subst hc00
          try exact False.elim (hl0 ((h6_11 z0 l).mp ha).2)
          try exact False.elim (hk0 ((h6_11 l k).mp hb).2)
          try (have hk1 := ((h6_11 k z0).mp hc_0).1; rw [hk1] at hb
               exact False.elim (hb (h12_col1 l)))
          try (have hk1 := ((h6_11 k z0).mp hc_0).1
               have hlp := h14b z0 l ha
               rw [hlp, hk1] at hb; exact hb)
  -- Apply repaired Lemma 6.4 to `y^{0,1} y^{1,0} y^{2,2}`, normalize `k3` to `2` (`5 <= n`).
  have hcoeff3 := permOrDetPoly_coeff_mon3_ne_zero F isDet (Equiv.swap (0 : Fin 3) 1)
  have hmon3 : mon3 ((0, 1) : Prod (Fin 3) (Fin 3)) (1, 0) (2, 2) =
      mon3 (0, Equiv.swap (0 : Fin 3) 1 0) (1, Equiv.swap (0 : Fin 3) 1 1)
        (2, Equiv.swap (0 : Fin 3) 1 2) := by
    simp [mon3, show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]
  rw [<- hmon3] at hcoeff3
  apply lemma64_elim hf hp11.1 (by decide) (by decide) (by decide) hcoeff3
  intro l3 k3 hl3_0 hk3_0 a3 b3 c3 hperm3 ha3 hb3 hc3
  have ha3_22 : a3 = (2, 2) /\ l3 = ilast := by
    rcases hperm3 with h | h | h | h | h | h
    all_goals
      cases h with
      | intro ha0 hbc0 =>
        cases hbc0 with
        | intro hb0 hc00 =>
          subst ha0; subst hb0; subst hc00
          try exact False.elim (hl3_0 ((h10b_11 l3 k3).mp hb3).1)
          try exact False.elim (hk3_0 ((h10b_11 k3 z0).mp hc3).1)
          try exact And.intro rfl ((h10b_11 z0 l3).mp ha3).2
  rw [ha3_22.2] at hb3
  have hk3_ne1 : Ne k3 i1 := fun h => by
    rw [h] at hb3
    have hb_ne11 : Ne b3 (1, 1) := by
      rcases hperm3 with h0 | h0 | h0 | h0 | h0 | h0
      all_goals
        cases h0 with
        | intro ha0 hbc0 =>
          cases hbc0 with
          | intro hb0 hc00 => subst hb0; decide
    exact hb3 (h10de_11.2 b3 hb_ne11)
  have hk3_nep : Ne k3 iprev := fun h => by rw [h] at hc3; exact hc3 (h14d c3)
  have hk3_nel : Ne k3 ilast := fun h => by rw [h] at hc3; exact hc3 (h10c_11 c3)
  have hn5 : 5 <= n := by
    have hv0 : Ne k3.val 0 := fun h => hk3_0 (Fin.ext h)
    have hv1 : Ne k3.val 1 := fun h => hk3_ne1 (Fin.ext h)
    have hvp : Ne k3.val (n - 2) := fun h => hk3_nep (Fin.ext h)
    have hvl : Ne k3.val (n - 1) := fun h => hk3_nel (Fin.ext h)
    have := k3.isLt; omega
  let i2 : Fin n := Fin.mk 2 (by omega)
  let rep12 := permConjDetRep rep11 (Equiv.swap i2 k3)
  have hsw4_0 : Equiv.swap i2 k3 z0 = z0 :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp [z0, i2] at this; omega) (Ne.symm hk3_0)
  have hsw4_1 : Equiv.swap i2 k3 i1 = i1 :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega) (Ne.symm hk3_ne1)
  have hsw4_p : Equiv.swap i2 k3 iprev = iprev :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp [iprev, i2] at this; omega) (Ne.symm hk3_nep)
  have hsw4_l : Equiv.swap i2 k3 ilast = ilast :=
    Equiv.swap_apply_of_ne_of_ne
      (fun h => by have := congrArg Fin.val h; dsimp [ilast, i2] at this; omega) (Ne.symm hk3_nel)
  have hp12 := permConjDetRep_preserves hp11.1 hp11.2 (Equiv.swap i2 k3) hsw4_0
  have h6_12 : forall i j : Fin n, Ne (rep12.linPart (i, j) (0, 0)) 0 <-> i = i1 /\ j = z0 :=
    permConj_preserves_unique (Equiv.swap i2 k3) (0, 0) h6_11 hsw4_1 hsw4_0
  have h10b_12 : forall i j : Fin n, Ne (rep12.linPart (i, j) (2, 2)) 0 <-> i = z0 /\ j = ilast :=
    permConj_preserves_unique (Equiv.swap i2 k3) (2, 2) h10b_11 hsw4_0 hsw4_l
  have h14b_12 : forall i j : Fin n, Ne (rep12.linPart (i, j) (1, 2)) 0 -> j = iprev := by
    intro i j hne; rw [permConjDetRep_linPart] at hne
    exact (Equiv.swap i2 k3).injective ((h14b _ _ hne).trans hsw4_p.symm)
  have h14c1_12 : Ne (rep12.linPart (z0, iprev) (1, 2)) 0 := by
    rw [permConjDetRep_linPart, hsw4_0, hsw4_p]; exact h14c1
  have h14c2_12 : Ne (rep12.linPart (iprev, i1) (2, 1)) 0 := by
    rw [permConjDetRep_linPart, hsw4_p, hsw4_1]; exact h14c2
  have hc3_12 : Ne (rep12.linPart (i2, z0) c3) 0 := by
    rw [permConjDetRep_linPart, Equiv.swap_apply_left, hsw4_0]; exact hc3
  rcases hperm3 with h | h | h | h | h | h
  . exact False.elim ((by decide : Ne ((0, 1) : Prod (Fin 3) (Fin 3)) (2, 2)) (h.1.symm.trans ha3_22.1))
  . exact False.elim ((by decide : Ne ((0, 1) : Prod (Fin 3) (Fin 3)) (2, 2)) (h.1.symm.trans ha3_22.1))
  . exact False.elim ((by decide : Ne ((1, 0) : Prod (Fin 3) (Fin 3)) (2, 2)) (h.1.symm.trans ha3_22.1))
  . exact False.elim ((by decide : Ne ((1, 0) : Prod (Fin 3) (Fin 3)) (2, 2)) (h.1.symm.trans ha3_22.1))
  . rw [h.2.2] at hc3_12
    exact lemma63_case22 hn5 hp12.1 hp12.2 h6_12 h10b_12 h14b_12 h14c1_12 hc3_12
  . rw [h.2.2] at hc3_12
    exact lemma63_case21 hn5 hp12.1 hp12.2 h6_12 h10b_12 h14b_12 h14c1_12 h14c2_12 hc3_12

/-- **Lemma 6.3 (Unconditional Over Every Field `F`):** Neither `detPoly F 3` nor `permPoly F 3`
admits a rank-1 regular determinantal representation over any field `F` (including `ZMod 2`). -/
theorem lemma63_no_rankOne_regular_permOrDet3 {F : Type*} [Field F] {n : Nat} (isDet : Bool) :
    Not (HasRankKRegularDetRep F (permOrDetPoly F 3 isDet) n 1) := by
  intro hhas
  cases hhas with
  | intro rep_init hreg_rk =>
    cases exists_standard_of_regular hreg_rk.1 hreg_rk.2 with
    | intro rep0 hstd_rk0 =>
      cases lemma63_stage1_normalize_00 hstd_rk0.1 hstd_rk0.2 with
      | intro hn2 hst1 =>
        cases hst1 with
        | intro rep4 h4 =>
          cases lemma63_stage2_normalize_22 hn2 h4.1 h4.2.1 h4.2.2 with
          | intro hn3 hst2 =>
            cases hst2 with
            | intro rep8 h8 =>
              have hstd8 := h8.1
              have hrk8 := h8.2.1
              have h6_8 := h8.2.2.1
              have h10b := h8.2.2.2
              have hf := permOrDetPoly_isHomogeneous F 3 isDet
              let z0 : Fin n := Fin.mk 0 (by omega)
              let i1 : Fin n := Fin.mk 1 (by omega)
              let ilast : Fin n := Fin.mk (n - 1) (by omega)
              have h2c := permOrDetPoly_coeff_mon3_ne_zero F isDet (Equiv.swap (1 : Fin 3) 2)
              have hmon2c : mon3 ((0, 0) : Prod (Fin 3) (Fin 3)) (1, 2) (2, 1) =
                  mon3 (0, Equiv.swap (1 : Fin 3) 2 0) (1, Equiv.swap (1 : Fin 3) 2 1)
                    (2, Equiv.swap (1 : Fin 3) 2 2) := by
                simp [mon3, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]
              rw [<- hmon2c] at h2c
              apply lemma64_elim hf hstd8 (by decide) (by decide) (by decide) h2c
              intro l2 _ _ _ a2 _ _ hperm2 ha2 _ _
              have ha2_ne00 : Ne a2 (0, 0) := fun h => by
                rw [h] at ha2
                have hv := congrArg Fin.val ((h6_8 z0 l2).mp ha2).1
                dsimp [z0, i1] at hv; omega
              let rep9 := if a2 = (1, 2) then rep8 else varTransposeDetRep rep8
              have hp9 : IsStandardDetRep rep9 /\ IsRankKDetRep rep9 1 := by
                by_cases h : a2 = (1, 2)
                . dsimp only [rep9]; rw [ite_eq_left h]; exact And.intro hstd8 hrk8
                . dsimp only [rep9]; rw [ite_eq_right h]; exact varTransposeDetRep_preserves hstd8 hrk8
              have h6_9 : forall i j : Fin n,
                  Ne (rep9.linPart (i, j) (0, 0)) 0 <-> i = i1 /\ j = z0 := by
                intro i j; by_cases h : a2 = (1, 2) <;>
                  simp [rep9, h, varTransposeDetRep, h6_8, i1, z0]
              have h10b_9 : forall i j : Fin n,
                  Ne (rep9.linPart (i, j) (2, 2)) 0 <-> i = z0 /\ j = ilast := by
                intro i j; by_cases h : a2 = (1, 2) <;>
                  simp [rep9, h, varTransposeDetRep, h10b, z0, ilast]
              have h10de_9 := lemma63_step10de hn3 hp9.1 h6_9 h10b_9
              have h11 : Ne (rep9.linPart (z0, l2) (1, 2)) 0 := by
                by_cases h : a2 = (1, 2)
                . dsimp only [rep9]; rw [ite_eq_left h, <- h]; exact ha2
                . have ha21 : a2 = (2, 1) := by
                    rcases hperm2 with h0 | h0 | h0 | h0 | h0 | h0
                    all_goals
                      cases h0 with
                      | intro ha0 _ =>
                        subst ha0
                        try exact False.elim (ha2_ne00 rfl)
                        try exact False.elim (h rfl)
                        try rfl
                  dsimp only [rep9]; rw [ite_eq_right h]
                  change Ne (rep8.linPart (z0, l2) (2, 1)) 0
                  rw [<- ha21]; exact ha2
              by_cases hcase2 : Exists fun l0 : Fin n =>
                  Ne l0 ilast /\ Ne (rep9.linPart (z0, l0) (1, 2)) 0
              . cases hcase2 with
                | intro l0 hl0 =>
                  exact lemma63_stage3_case2 hn3 hp9.1 hp9.2 h6_9 h10b_9 l0 hl0.1 hl0.2
              . have hl2_last : l2 = ilast := by
                  by_contra hne; exact hcase2 (Exists.intro l2 (And.intro hne h11))
                rw [hl2_last] at h11
                have h11' : forall i j : Fin n, Ne j ilast -> rep9.linPart (i, j) (1, 2) = 0 := by
                  intro i j hj
                  have hr0 : rep9.linPart (z0, j) (1, 2) = 0 := by
                    by_contra hne; exact hcase2 (Exists.intro j (And.intro hj hne))
                  exact rank_le_one_col_zero_of_entry_zero (hp9.2 (1, 2)) h11 hr0 i
                apply lemma64_elim hf hp9.1 (by decide) (by decide) (by decide) h2c
                intro l k hl0 hk0 a b c0 hperm ha hb hc_0
                have h1neL : Ne i1 ilast := fun h => by
                  have := congrArg Fin.val h; dsimp [i1, ilast] at this; omega
                rcases hperm with h | h | h | h | h | h
                all_goals
                  cases h with
                  | intro ha0 hbc0 =>
                    cases hbc0 with
                    | intro hb0 hc00 =>
                      subst ha0; subst hb0; subst hc00
                      try exact False.elim (hl0 ((h6_9 z0 l).mp ha).2)
                      try exact False.elim (hk0 ((h6_9 l k).mp hb).2)
                      try (have hk1 := ((h6_9 k z0).mp hc_0).1
                           rw [hk1] at hb; exact hb (h11' l i1 h1neL))
                      try (have hk1 := ((h6_9 k z0).mp hc_0).1
                           have hll : l = ilast := by by_contra hne; exact ha (h11' z0 l hne)
                           rw [hll, hk1] at hb
                           exact hb (h10de_9.2 (2, 1) (by decide)))

/-- **Lemma 6.3 (`det_3`):** `detPoly F 3` admits no rank-1 regular determinantal representation
over any field `F`. -/
theorem lemma63_no_rankOne_regular_det3 {F : Type*} [Field F] {n : Nat} :
    Not (HasRankKRegularDetRep F (detPoly F 3) n 1) :=
  lemma63_no_rankOne_regular_permOrDet3 true

/-- **Lemma 6.3 (`perm_3`):** `permPoly F 3` admits no rank-1 regular determinantal representation
over any field `F`. -/
theorem lemma63_no_rankOne_regular_perm3 {F : Type*} [Field F] {n : Nat} :
    Not (HasRankKRegularDetRep F (permPoly F 3) n 1) :=
  lemma63_no_rankOne_regular_permOrDet3 false

end Lemma63

/-! ## Section 2: Lemma 6.2(1)-(2), Scalar Extension, and Unconditional Theorem 2.9 -/

section Lemma62AndTheorem29

-- Helper: `Equiv.Perm.viaFintypeEmbedding` along `Fin.castSuccEmb` preserves sign.
private theorem sign_embCastSucc {m : Nat} (tau : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (Equiv.Perm.viaFintypeEmbedding tau Fin.castSuccEmb) = Equiv.Perm.sign tau := by
  let embP : Equiv.Perm (Fin m) -> Equiv.Perm (Fin (m + 1)) := fun p =>
    Equiv.Perm.viaFintypeEmbedding p Fin.castSuccEmb
  have hcast : forall (p : Equiv.Perm (Fin m)) (i : Fin m),
      embP p i.castSucc = (p i).castSucc := fun p i =>
    Equiv.Perm.viaFintypeEmbedding_apply_image p Fin.castSuccEmb i
  have hlast : forall p : Equiv.Perm (Fin m), embP p (Fin.last m) = Fin.last m := fun p =>
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range p Fin.castSuccEmb (by
      intro hm; cases hm with | intro i hi => exact Fin.castSucc_ne_last i hi)
  have h1 : embP 1 = 1 := by
    ext x
    by_cases hx : x.val < m
    . let i : Fin m := Fin.mk x.val hx
      have hix : i.castSucc = x := Fin.ext rfl
      rw [<- hix, hcast]; simp
    . have hxl : x = Fin.last m := Fin.ext (by have := x.isLt; simp; omega)
      rw [hxl, hlast]; simp
  have hmul : forall p q : Equiv.Perm (Fin m), embP (p * q) = embP p * embP q := by
    intro p q; ext x
    by_cases hx : x.val < m
    . let i : Fin m := Fin.mk x.val hx
      have hix : i.castSucc = x := Fin.ext rfl
      rw [<- hix, Equiv.Perm.mul_apply, hcast, hcast, hcast, Equiv.Perm.mul_apply]
    . have hxl : x = Fin.last m := Fin.ext (by have := x.isLt; simp; omega)
      rw [hxl, Equiv.Perm.mul_apply, hlast, hlast, hlast]
  have hswap : forall a b : Fin m,
      embP (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
    intro a b; ext x
    by_cases hx : x.val < m
    . let i : Fin m := Fin.mk x.val hx
      have hix : i.castSucc = x := Fin.ext rfl
      rw [<- hix, hcast]
      by_cases hia : i = a
      . subst hia; rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      . by_cases hib : i = b
        . subst hib; rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
        . rw [Equiv.swap_apply_of_ne_of_ne hia hib,
            Equiv.swap_apply_of_ne_of_ne
              (fun h => hia (Fin.castSucc_injective m h))
              (fun h => hib (Fin.castSucc_injective m h))]
    . have hxl : x = Fin.last m := Fin.ext (by have := x.isLt; simp; omega)
      rw [hxl, hlast,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm (Fin.castSucc_ne_last a))
          (Ne.symm (Fin.castSucc_ne_last b))]
  change Equiv.Perm.sign (embP tau) = Equiv.Perm.sign tau
  induction tau using Equiv.Perm.swap_induction_on with
  | one => rw [h1, map_one, map_one]
  | swap_mul f a b hab ih =>
    have hab' : Ne a.castSucc b.castSucc := fun h => hab (Fin.castSucc_injective m h)
    rw [hmul, hswap, map_mul, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hab', ih]

/-- Restricting an `AffineDetRep` of `permOrDetPoly F (m + 1) isDet` by specializing the last
column/row to `0` except `y^{m,m} = y0` yields an `AffineDetRep` of `C y0 * permOrDetPoly F m isDet`
preserving rank-`k` bounds. -/
noncomputable def restrictDetRep {F : Type*} [Field F] {m n : Nat} {isDet : Bool}
    (rep : AffineDetRep F (permOrDetPoly F (m + 1) isDet) n) (y0 : F) :
    AffineDetRep F (MvPolynomial.C y0 * permOrDetPoly F m isDet) n where
  constPart := rep.constPart + HSMul.hSMul y0 (linMatrix rep (Fin.last m, Fin.last m))
  linPart := fun p rc => rep.linPart p (rc.1.castSucc, rc.2.castSucc)
  det_eq := by
    let g : Prod (Fin (m + 1)) (Fin (m + 1)) -> MvPolynomial (Prod (Fin m) (Fin m)) F := fun rc =>
      if hr : rc.1.val < m then
        if hc : rc.2.val < m then MvPolynomial.X (Fin.mk rc.1.val hr, Fin.mk rc.2.val hc) else 0
      else if rc.2 = Fin.last m then MvPolynomial.C y0 else 0
    have hnotLast : Not ((Fin.last m).val < m) := by simp
    have hcastLt : forall r : Fin m, r.castSucc.val < m := fun r => r.isLt
    have haev := congrArg (MvPolynomial.aeval g) rep.det_eq
    have hlhs : MvPolynomial.aeval g
        (Matrix.det (Matrix.of fun i j =>
          MvPolynomial.C (rep.constPart i j) +
            Finset.sum Finset.univ (fun rc : Prod (Fin (m + 1)) (Fin (m + 1)) =>
              MvPolynomial.C (rep.linPart (i, j) rc) * MvPolynomial.X rc))) =
        Matrix.det (Matrix.of fun i j =>
          MvPolynomial.C ((rep.constPart + HSMul.hSMul y0
              (linMatrix rep (Fin.last m, Fin.last m))) i j) +
            Finset.sum Finset.univ (fun rc : Prod (Fin m) (Fin m) =>
              MvPolynomial.C (rep.linPart (i, j) (rc.1.castSucc, rc.2.castSucc)) *
                MvPolynomial.X rc)) := by
      have hdet := RingHom.map_det (MvPolynomial.aeval g).toRingHom
        (Matrix.of fun i j =>
          MvPolynomial.C (rep.constPart i j) +
            Finset.sum Finset.univ (fun rc : Prod (Fin (m + 1)) (Fin (m + 1)) =>
              MvPolynomial.C (rep.linPart (i, j) rc) * MvPolynomial.X rc))
      change (MvPolynomial.aeval g).toRingHom _ = _
      rw [hdet]; congr 1; apply Matrix.ext; intro i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, map_add, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        MvPolynomial.smul_eq_C_mul, mul_one, map_sum, map_mul, MvPolynomial.aeval_X,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, linMatrix]
      rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
      have htop : Finset.sum Finset.univ (fun r : Fin m =>
          Finset.sum Finset.univ (fun c : Fin (m + 1) =>
            MvPolynomial.C (rep.linPart (i, j) (r.castSucc, c)) * g (r.castSucc, c))) =
          Finset.sum Finset.univ (fun rc : Prod (Fin m) (Fin m) =>
            MvPolynomial.C (rep.linPart (i, j) (rc.1.castSucc, rc.2.castSucc)) *
              MvPolynomial.X rc) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Fin.sum_univ_castSucc]
        have hlast0 : g (r.castSucc, Fin.last m) = 0 := by
          dsimp only [g]; rw [dite_eq_left (hcastLt r), dite_eq_right hnotLast]
        rw [hlast0, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp only [g]; rw [dite_eq_left (hcastLt r), dite_eq_left (hcastLt c)]; rfl
      have hbot : Finset.sum Finset.univ (fun c : Fin (m + 1) =>
          MvPolynomial.C (rep.linPart (i, j) (Fin.last m, c)) * g (Fin.last m, c)) =
          MvPolynomial.C y0 * MvPolynomial.C (rep.linPart (i, j) (Fin.last m, Fin.last m)) := by
        rw [Fin.sum_univ_castSucc]
        have hpre0 : Finset.sum Finset.univ (fun c : Fin m =>
            MvPolynomial.C (rep.linPart (i, j) (Fin.last m, c.castSucc)) *
              g (Fin.last m, c.castSucc)) = 0 :=
          Finset.sum_eq_zero fun c _ => by
            have hcne : Ne c.castSucc (Fin.last m) := Fin.castSucc_ne_last c
            dsimp only [g]; rw [dite_eq_right hnotLast, ite_eq_right hcne, mul_zero]
        have hglast : g (Fin.last m, Fin.last m) = MvPolynomial.C y0 := by
          dsimp only [g]; rw [dite_eq_right hnotLast, ite_eq_left rfl]
        rw [hpre0, zero_add, hglast, mul_comm]
      rw [htop, hbot]; ring
    have hrhs : MvPolynomial.aeval g (permOrDetPoly F (m + 1) isDet) =
        MvPolynomial.C y0 * permOrDetPoly F m isDet := by
      let fixLast : Finset (Equiv.Perm (Fin (m + 1))) :=
        Finset.filter (fun pi : Equiv.Perm (Fin (m + 1)) => pi (Fin.last m) = Fin.last m) Finset.univ
      let embP : Equiv.Perm (Fin m) -> Equiv.Perm (Fin (m + 1)) := fun tau =>
        Equiv.Perm.viaFintypeEmbedding tau Fin.castSuccEmb
      have hemb_cast : forall (tau : Equiv.Perm (Fin m)) (i : Fin m),
          embP tau i.castSucc = (tau i).castSucc := fun tau i =>
        Equiv.Perm.viaFintypeEmbedding_apply_image tau Fin.castSuccEmb i
      have hemb_last : forall tau : Equiv.Perm (Fin m), embP tau (Fin.last m) = Fin.last m := fun tau =>
        Equiv.Perm.viaFintypeEmbedding_apply_notMem_range tau Fin.castSuccEmb (by
          intro hm; cases hm with | intro i hi => exact Fin.castSucc_ne_last i hi)
      have hemb_sign : forall tau : Equiv.Perm (Fin m),
          Equiv.Perm.sign (embP tau) = Equiv.Perm.sign tau := fun tau => sign_embCastSucc tau
      have hprod_eq : forall tau : Equiv.Perm (Fin m),
          Finset.prod Finset.univ (fun i : Fin (m + 1) => g (embP tau i, i)) =
          MvPolynomial.C y0 * Finset.prod Finset.univ (fun i : Fin m =>
            (MvPolynomial.X (tau i, i) : MvPolynomial (Prod (Fin m) (Fin m)) F)) := by
        intro tau; rw [Fin.prod_univ_castSucc, hemb_last, mul_comm]
        have hglast : g (Fin.last m, Fin.last m) = MvPolynomial.C y0 := by
          dsimp only [g]; rw [dite_eq_right hnotLast, ite_eq_left rfl]
        rw [hglast]; congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hemb_cast]; dsimp only [g]
        rw [dite_eq_left (hcastLt (tau i)), dite_eq_left (hcastLt i)]; rfl
      have hprod_zero : forall pi : Equiv.Perm (Fin (m + 1)),
          Ne (pi (Fin.last m)) (Fin.last m) ->
          Finset.prod Finset.univ (fun i : Fin (m + 1) => g (pi i, i)) = 0 := by
        intro pi hne
        rw [Finset.prod_eq_zero (Finset.mem_univ (Fin.last m))]
        have hlt : (pi (Fin.last m)).val < m := by
          have := (pi (Fin.last m)).isLt
          have hv : Ne (pi (Fin.last m)).val m := fun h => hne (Fin.ext h)
          omega
        dsimp only [g]; rw [dite_eq_left hlt, dite_eq_right hnotLast]
      have hbij : forall (hfun : Equiv.Perm (Fin (m + 1)) -> MvPolynomial (Prod (Fin m) (Fin m)) F),
          (forall pi, Ne (pi (Fin.last m)) (Fin.last m) -> hfun pi = 0) ->
          Finset.sum Finset.univ hfun =
            Finset.sum Finset.univ (fun tau : Equiv.Perm (Fin m) => hfun (embP tau)) := by
        intro hfun hz
        rw [<- Finset.sum_subset (Finset.subset_univ fixLast) (fun pi _ hnot =>
          hz pi (fun h => hnot (Finset.mem_filter.mpr (And.intro (Finset.mem_univ pi) h))))]
        exact (Finset.sum_bij (fun (tau : Equiv.Perm (Fin m)) _ => embP tau)
          (fun tau _ => Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (hemb_last tau)))
          (fun t1 _ t2 _ h => by
            ext i
            have hi := congrArg (fun p : Equiv.Perm (Fin (m + 1)) => p i.castSucc) h
            rw [hemb_cast, hemb_cast] at hi
            exact congrArg Fin.val (Fin.castSucc_injective m hi))
          (fun pi hpi => by
            have hfix : pi (Fin.last m) = Fin.last m := (Finset.mem_filter.mp hpi).2
            have hlt : forall i : Fin m, (pi i.castSucc).val < m := fun i => by
              have hne : Ne (pi i.castSucc) (Fin.last m) := fun h =>
                Fin.castSucc_ne_last i (pi.injective (h.trans hfix.symm))
              have := (pi i.castSucc).isLt
              have hv : Ne (pi i.castSucc).val m := fun h => hne (Fin.ext h)
              omega
            have hlt' : forall i : Fin m, (pi.symm i.castSucc).val < m := fun i => by
              have hne : Ne (pi.symm i.castSucc) (Fin.last m) := fun h =>
                Fin.castSucc_ne_last i (by rw [<- hfix, <- h, pi.apply_symm_apply])
              have := (pi.symm i.castSucc).isLt
              have hv : Ne (pi.symm i.castSucc).val m := fun h => hne (Fin.ext h)
              omega
            let tau : Equiv.Perm (Fin m) :=
              { toFun := fun i => Fin.mk (pi i.castSucc).val (hlt i)
                invFun := fun i => Fin.mk (pi.symm i.castSucc).val (hlt' i)
                left_inv := fun i => Fin.ext (by
                  change (pi.symm (Fin.mk (pi i.castSucc).val (hlt i)).castSucc).val = i.val
                  have heq : (Fin.mk (pi i.castSucc).val (hlt i) : Fin m).castSucc =
                      pi i.castSucc := Fin.ext rfl
                  rw [heq, pi.symm_apply_apply]; rfl)
                right_inv := fun i => Fin.ext (by
                  change (pi (Fin.mk (pi.symm i.castSucc).val (hlt' i)).castSucc).val = i.val
                  have heq : (Fin.mk (pi.symm i.castSucc).val (hlt' i) : Fin m).castSucc =
                      pi.symm i.castSucc := Fin.ext rfl
                  rw [heq, pi.apply_symm_apply]; rfl) }
            refine Exists.intro tau (Exists.intro (Finset.mem_univ tau) ?_)
            ext x
            by_cases hx : x.val < m
            . let i : Fin m := Fin.mk x.val hx
              have hix : i.castSucc = x := Fin.ext rfl
              rw [<- hix, hemb_cast]; rfl
            . have hxl : x = Fin.last m := Fin.ext (by have := x.isLt; simp; omega)
              rw [hxl, hemb_last, hfix])
          (fun _ _ => rfl)).symm
      cases isDet with
      | false =>
        simp only [permOrDetPoly, Bool.false_eq_true, ite_false, permPoly, Matrix.permanent,
          genericMatrix, Matrix.of_apply, map_sum, map_prod, MvPolynomial.aeval_X, Finset.mul_sum]
        rw [hbij _ (fun pi hne => hprod_zero pi hne)]
        exact Finset.sum_congr rfl fun tau _ => hprod_eq tau
      | true =>
        simp only [permOrDetPoly, ite_true, detPoly, Matrix.det_apply, genericMatrix,
          Matrix.of_apply, map_sum, Finset.mul_sum]
        rw [hbij _ (fun pi hne => by
          simp only [Units.smul_def, map_zsmul, map_prod, MvPolynomial.aeval_X]
          rw [hprod_zero pi hne, smul_zero])]
        refine Finset.sum_congr rfl fun tau _ => ?_
        rw [Units.smul_def, Units.smul_def, map_zsmul, map_prod]
        simp only [MvPolynomial.aeval_X, hprod_eq, hemb_sign, zsmul_eq_mul]
        ring
    rw [<- hlhs, haev, hrhs]

/-- `restrictDetRep` preserves `IsRankKDetRep`. -/
theorem restrictDetRep_isRankK {F : Type*} [Field F] {m n k : Nat} {isDet : Bool}
    {rep : AffineDetRep F (permOrDetPoly F (m + 1) isDet) n} (hrk : IsRankKDetRep rep k) (y0 : F) :
    IsRankKDetRep (restrictDetRep rep y0) k :=
  fun rc => hrk (rc.1.castSucc, rc.2.castSucc)

/-- **Lemma 6.2(1) (Over Every Field `F`):** If `permOrDetPoly F m isDet` admits a size-`n`
rank-`k` determinantal representation and `m0 <= m`, then so does `permOrDetPoly F m0 isDet`. -/
theorem lemma62_part1 {F : Type*} [Field F] {m0 m n k : Nat} (isDet : Bool) (hle : m0 <= m) :
    HasRankKDetRep F (permOrDetPoly F m isDet) n k ->
    HasRankKDetRep F (permOrDetPoly F m0 isDet) n k := by
  induction m with
  | zero =>
    have hm0 : m0 = 0 := by omega
    subst hm0; exact id
  | succ m ih =>
    intro hhas
    by_cases heq : m0 = m + 1
    . subst heq; exact hhas
    . apply ih (by omega)
      cases hhas with
      | intro rep hrk =>
        let rep1 := restrictDetRep rep (1 : F)
        refine Exists.intro
          { constPart := rep1.constPart
            linPart := rep1.linPart
            det_eq := rep1.det_eq.trans (by simp) }
          (restrictDetRep_isRankK hrk 1)

/-- Matrix Determinant Lemma over any field `F`: `det(1 + u * v^T) = 1 + sum_i u i * v i`. -/
theorem det_one_add_outer {F : Type*} [Field F] {d : Nat} (u v : Fin d -> F) :
    (1 + Matrix.of fun i j : Fin d => u i * v j).det =
      1 + Finset.sum Finset.univ (fun i : Fin d => u i * v i) := by
  by_cases hu0 : forall i : Fin d, u i = 0
  . have hM : 1 + Matrix.of (fun i j : Fin d => u i * v j) = 1 := by
      ext i j; simp [hu0 i]
    rw [hM, Matrix.det_one]
    have hs : Finset.sum Finset.univ (fun i : Fin d => u i * v i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hu0 i, zero_mul]
    rw [hs, add_zero]
  . have hex : Exists fun i0 : Fin d => Ne (u i0) 0 := by
      by_contra hnone; apply hu0; intro i; by_contra hne; exact hnone (Exists.intro i hne)
    cases hex with
    | intro i0 hi0 =>
      let c : Fin d -> F := fun a => if a = i0 then 0 else - u a * Inv.inv (u i0)
      have hci0 : c i0 = 0 := by simp [c]
      let E := elimColMat i0 c
      let Einv := elimColMat i0 (fun a => -c a)
      have hEE : E * Einv = 1 := elimColMat_mul_inv i0 c hci0
      let M := 1 + Matrix.of fun i j : Fin d => u i * v j
      have hdet_eq : (E * M * Einv).det = M.det := by
        calc (E * M * Einv).det = E.det * M.det * Einv.det := by
              rw [Matrix.det_mul, Matrix.det_mul]
          _ = (E.det * Einv.det) * M.det := by ring
          _ = (E * Einv).det * M.det := by rw [Matrix.det_mul]
          _ = M.det := by rw [hEE, Matrix.det_one, one_mul]
      let z0 : Fin d := Fin.mk 0 (Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 i0))
      let P := permMat (R := F) (Equiv.swap z0 i0)
      let Pinv := permMat (R := F) (Equiv.swap z0 i0).symm
      have hPP : P * Pinv = 1 := permMat_mul_symm (Equiv.swap z0 i0)
      have hdet_eq2 : (P * (E * M * Einv) * Pinv).det = M.det := by
        calc (P * (E * M * Einv) * Pinv).det
            = P.det * (E * M * Einv).det * Pinv.det := by rw [Matrix.det_mul, Matrix.det_mul]
          _ = (P.det * Pinv.det) * (E * M * Einv).det := by ring
          _ = (P * Pinv).det * (E * M * Einv).det := by rw [Matrix.det_mul P Pinv]
          _ = M.det := by rw [hPP, Matrix.det_one, one_mul, hdet_eq]
      have hEu : forall a : Fin d,
          Finset.sum Finset.univ (fun r : Fin d => E a r * u r) = if a = i0 then u i0 else 0 := by
        intro a; simp only [E, elimColMat, Matrix.of_apply]
        rw [Finset.sum_congr rfl fun r _ => add_mul _ _ _, Finset.sum_add_distrib]
        have h1 : Finset.sum Finset.univ (fun r : Fin d =>
            (if a = r then (1 : F) else 0) * u r) = u a := by
          rw [Finset.sum_eq_single a]
          . simp
          . intro r _ hra; simp [Ne.symm hra]
          . intro hm; exact False.elim (hm (Finset.mem_univ a))
        have h2 : Finset.sum Finset.univ (fun r : Fin d =>
            (if r = i0 then c a else 0) * u r) = c a * u i0 := by
          rw [Finset.sum_eq_single i0]
          . simp
          . intro r _ hri; simp [hri]
          . intro hm; exact False.elim (hm (Finset.mem_univ i0))
        rw [h1, h2]
        by_cases ha : a = i0
        . rw [ha, hci0, zero_mul, add_zero, ite_eq_left rfl]
        . dsimp only [c]; rw [ite_eq_right ha, ite_eq_right ha]
          exact add_neg_mul_inv_mul_eq_zero hi0
      have hEM : forall a b : Fin d, (E * M * Einv) a b =
          (if a = b then (1 : F) else 0) +
            (if a = i0 then
              u i0 * (v b - if b = i0 then Finset.sum Finset.univ (fun r => v r * c r) else 0)
            else 0) := by
        intro a b
        have h1 : E * M * Einv = 1 + E * (Matrix.of fun i j : Fin d => u i * v j) * Einv := by
          simp only [M, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hEE]
        rw [h1, Matrix.add_apply, Matrix.one_apply]; congr 1
        simp only [Matrix.mul_apply, Matrix.of_apply]
        have hleft : forall r : Fin d,
            Finset.sum Finset.univ (fun k : Fin d => E a k * (u k * v r)) =
              (if a = i0 then u i0 else 0) * v r := by
          intro r; rw [<- hEu a, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ => by ring
        rw [Finset.sum_congr rfl fun r _ => by rw [hleft r]]
        by_cases ha : a = i0
        . rw [ite_eq_left ha, ite_eq_left ha]
          simp only [Einv, elimColMat, Matrix.of_apply]
          rw [Finset.sum_congr rfl fun r _ => mul_add _ _ _, Finset.sum_add_distrib]
          have hs1 : Finset.sum Finset.univ (fun r : Fin d =>
              u i0 * v r * if r = b then 1 else 0) = u i0 * v b := by
            rw [Finset.sum_eq_single b]
            . simp
            . intro r _ hrb; simp [hrb]
            . intro hm; exact False.elim (hm (Finset.mem_univ b))
          rw [hs1]
          by_cases hb : b = i0
          . rw [ite_eq_left hb]
            have hs2 : Finset.sum Finset.univ (fun r : Fin d =>
                u i0 * v r * if b = i0 then -c r else 0) =
                - (u i0 * Finset.sum Finset.univ (fun r => v r * c r)) := by
              rw [Finset.mul_sum, <- Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun r _ => by rw [ite_eq_left hb]; ring
            rw [hs2]; ring
          . rw [ite_eq_right hb, sub_zero]
            have hs2 : Finset.sum Finset.univ (fun r : Fin d =>
                u i0 * v r * if b = i0 then -c r else 0) = 0 :=
              Finset.sum_eq_zero fun r _ => by rw [ite_eq_right hb, mul_zero]
            rw [hs2, add_zero]
        . rw [ite_eq_right ha, ite_eq_right ha]
          exact Finset.sum_eq_zero fun r _ => by rw [zero_mul, zero_mul]
      have hPentry : forall i j : Fin d,
          (P * (E * M * Einv) * Pinv) i j =
            (E * M * Einv) (Equiv.swap z0 i0 i) (Equiv.swap z0 i0 j) := by
        intro i j
        simp only [Matrix.mul_apply, P, Pinv, permMat, Matrix.of_apply]
        rw [Finset.sum_eq_single (Equiv.swap z0 i0 j)]
        . simp only [Equiv.symm_apply_apply, ite_true, mul_one]
          rw [Finset.sum_eq_single (Equiv.swap z0 i0 i)]
          . simp
          . intro r _ hri; simp [Ne.symm hri]
          . intro hm; exact False.elim (hm (Finset.mem_univ _))
        . intro b _ hbj
          have hne : Not ((Equiv.swap z0 i0).symm b = j) := fun h =>
            hbj (by rw [<- h, Equiv.apply_symm_apply])
          rw [ite_eq_right hne, mul_zero]
        . intro hm; exact False.elim (hm (Finset.mem_univ _))
      have htri : (P * (E * M * Einv) * Pinv).IsUpperTriangular := by
        intro a b hab
        rw [hPentry, hEM]
        have hne : Ne a b := fun h => by subst h; exact lt_irrefl _ hab
        have ha0 : Ne a z0 := fun h => by subst h; exact Nat.not_lt_zero b.val hab
        have hsw_ne : Ne (Equiv.swap z0 i0 a) i0 := fun h =>
          ha0 ((Equiv.swap z0 i0).injective (h.trans (Equiv.swap_apply_left z0 i0).symm))
        rw [ite_eq_right (fun h => hne ((Equiv.swap z0 i0).injective h)),
          ite_eq_right hsw_ne, add_zero]
      rw [<- hdet_eq2, Matrix.det_of_isUpperTriangular htri, Finset.prod_eq_single z0]
      . rw [hPentry, hEM, Equiv.swap_apply_left, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
        have hvc : u i0 * (v i0 - Finset.sum Finset.univ (fun r : Fin d => v r * c r)) =
            Finset.sum Finset.univ (fun r : Fin d => u r * v r) := by
          have hsub : Finset.sum Finset.univ (fun r : Fin d => v r * c r) =
              - (Inv.inv (u i0) *
                (Finset.sum Finset.univ (fun r : Fin d => u r * v r) - u i0 * v i0)) := by
            rw [<- Finset.sum_erase_eq_sub (Finset.mem_univ i0), Finset.mul_sum,
              <- Finset.sum_neg_distrib]
            rw [<- Finset.sum_subset (Finset.subset_univ (Finset.univ.erase i0))]
            . refine Finset.sum_congr rfl fun r hr => ?_
              have hri0 : Ne r i0 := (Finset.mem_erase.mp hr).1
              dsimp only [c]; rw [ite_eq_right hri0]; ring
            . intro r _ hnot
              have hri0 : r = i0 := by
                by_contra h; exact hnot (Finset.mem_erase.mpr (And.intro h (Finset.mem_univ r)))
              rw [hri0, hci0, mul_zero]
          rw [hsub]
          calc u i0 * (v i0 - - (Inv.inv (u i0) *
                (Finset.sum Finset.univ (fun r : Fin d => u r * v r) - u i0 * v i0)))
              = u i0 * v i0 + (u i0 * Inv.inv (u i0)) *
                  (Finset.sum Finset.univ (fun r : Fin d => u r * v r) - u i0 * v i0) := by ring
            _ = Finset.sum Finset.univ (fun r : Fin d => u r * v r) := by
                  rw [field_mul_inv_cancel hi0]; ring
        rw [hvc]
      . intro a _ haz
        rw [hPentry, hEM, ite_eq_left rfl,
          ite_eq_right (fun h =>
            haz ((Equiv.swap z0 i0).injective (h.trans (Equiv.swap_apply_left z0 i0).symm))),
          add_zero]
      . intro hm; exact False.elim (hm (Finset.mem_univ z0))

-- Helper: if `M.det = 0` and bottom-right `(n - 1) x (n - 1)` submatrix has nonzero det, then `M.rank = n - 1`.
private theorem rank_eq_sub_one_of_det_zero_and_minor_ne_zero {F : Type*} [Field F] {n : Nat}
    (hn : 1 <= n) (M : Matrix (Fin n) (Fin n) F) (hdet0 : M.det = 0)
    (hminor : Ne (Matrix.det (Matrix.of fun i j : Fin (n - 1) =>
      M (Fin.mk (i.val + 1) (by omega)) (Fin.mk (j.val + 1) (by omega)))) 0) :
    M.rank = n - 1 := by
  let B : Matrix (Fin (n - 1)) (Fin (n - 1)) F :=
    Matrix.of fun i j => M (Fin.mk (i.val + 1) (by omega)) (Fin.mk (j.val + 1) (by omega))
  have hlt : M.rank < n := by
    have hle : M.rank <= n := by
      change Module.finrank F (LinearMap.range M.mulVecLin) <= n
      have h := Submodule.finrank_le (LinearMap.range M.mulVecLin)
      rw [Module.finrank_fin_fun] at h
      exact h
    by_contra hge
    have heq : M.rank = n := by omega
    cases exists_invertible_mul_eq_diagZeroPrefix M with
    | intro C hC_rest =>
      cases hC_rest with
      | intro D hD_rest =>
        have hCMD := hD_rest.2.2
        rw [heq] at hCMD
        have h1 : diagZeroPrefix F n n = 1 := by
          ext i j; simp only [diagZeroPrefix, Matrix.of_apply, Matrix.one_apply, Nat.sub_self,
            Nat.zero_le, and_true]
        rw [h1] at hCMD
        have hd := congrArg Matrix.det hCMD
        rw [Matrix.det_mul, Matrix.det_mul, hdet0, mul_zero, zero_mul, Matrix.det_one] at hd
        exact zero_ne_one hd
  have hge : n - 1 <= M.rank := by
    have hcol : forall j : Fin n, Membership.mem (LinearMap.range M.mulVecLin) (fun i => M i j) := by
      intro j; refine Exists.intro (Pi.single j (1 : F)) ?_
      ext i; simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j]
      . simp
      . intro x _ hxj; simp [hxj]
      . intro hm; exact False.elim (hm (Finset.mem_univ j))
    let v : Fin (n - 1) -> LinearMap.range M.mulVecLin := fun a =>
      Subtype.mk (fun i => M i (Fin.mk (a.val + 1) (by omega))) (hcol _)
    have hli : LinearIndependent F v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hBg : B.mulVec g = 0 := by
        ext r
        have hr := congrFun (congrArg Subtype.val hg) (Fin.mk (r.val + 1) (by omega))
        simp only [Finset.sum_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, v] at hr
        simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Pi.zero_apply]
        simpa [mul_comm] using hr
      have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hminor
      have hg0 : g = 0 := by
        calc g = (1 : Matrix (Fin (n - 1)) (Fin (n - 1)) F).mulVec g := (Matrix.one_mulVec g).symm
          _ = (Inv.inv B * B).mulVec g := by rw [Matrix.nonsing_inv_mul B hBu]
          _ = (Inv.inv B).mulVec (B.mulVec g) := (Matrix.mulVec_mulVec g _ _).symm
          _ = (Inv.inv B).mulVec 0 := by rw [hBg]
          _ = 0 := Matrix.mulVec_zero _
      exact fun a => congrFun hg0 a
    change n - 1 <= Module.finrank F (LinearMap.range M.mulVecLin)
    have h := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at h
    exact h
  omega

-- Helper: `eval 0 (permOrDetPoly F m isDet) = 0` for `1 <= m`.
private theorem eval_zero_permOrDetPoly {F : Type*} [Field F] {m : Nat} (hm : 1 <= m)
    (isDet : Bool) :
    MvPolynomial.eval (fun _ : Prod (Fin m) (Fin m) => (0 : F)) (permOrDetPoly F m isDet) = 0 := by
  let i0 : Fin m := Fin.mk 0 (by omega)
  cases isDet with
  | false =>
    simp only [permOrDetPoly, Bool.false_eq_true, ite_false, permPoly, Matrix.permanent,
      genericMatrix, Matrix.of_apply, map_sum, map_prod, MvPolynomial.eval_X]
    exact Finset.sum_eq_zero fun _ _ => Finset.prod_eq_zero (Finset.mem_univ i0) rfl
  | true =>
    simp only [permOrDetPoly, ite_true, detPoly, Matrix.det_apply, genericMatrix,
      Matrix.of_apply, map_sum]
    refine Finset.sum_eq_zero fun pi _ => ?_
    simp only [Units.smul_def, map_zsmul, map_prod, MvPolynomial.eval_X]
    rw [Finset.prod_eq_zero (Finset.mem_univ i0) rfl, smul_zero]

/-- **Lemma 6.2(2) (Rank-1 Case, Sharp `|F| >= 3` Condition):** Over any field `F` containing two
distinct nonzero elements, if `permOrDetPoly F m isDet` admits a size-`n` rank-1 regular
determinantal representation and `1 <= m0 <= m`, then so does `permOrDetPoly F m0 isDet`. -/
theorem lemma62_part2_rankOne {F : Type*} [Field F] {m0 m n : Nat} (isDet : Bool)
    (hm0 : 1 <= m0) (hle : m0 <= m)
    (hcard3 : Exists fun y1 : F => Exists fun y2 : F => Ne y1 0 /\ Ne y2 0 /\ Ne y1 y2) :
    HasRankKRegularDetRep F (permOrDetPoly F m isDet) n 1 ->
    HasRankKRegularDetRep F (permOrDetPoly F m0 isDet) n 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro hhas
    by_cases heq : m0 = m + 1
    . subst heq; exact hhas
    . apply ih (by omega)
      cases hhas with
      | intro rep_init hreg_rk0 =>
        cases exists_standard_of_regular hreg_rk0.1 hreg_rk0.2 with
        | intro rep hstd_rk =>
          have hstd := hstd_rk.1; have hrk := hstd_rk.2
          cases (matrix_rank_le_one_iff_outer (linMatrix rep (Fin.last m, Fin.last m))).mp
            (hrk (Fin.last m, Fin.last m)) with
          | intro u hv_ex =>
            cases hv_ex with
            | intro v huv =>
              let u' : Fin (n - 1) -> F := fun i => u (Fin.mk (i.val + 1) (by omega))
              let v' : Fin (n - 1) -> F := fun j => v (Fin.mk (j.val + 1) (by omega))
              let s : F := Finset.sum Finset.univ (fun i : Fin (n - 1) => u' i * v' i)
              have hex_y : Exists fun y0 : F => Ne y0 0 /\ Ne (1 + y0 * s) 0 := by
                cases hcard3 with
                | intro y1 hy1_ex =>
                  cases hy1_ex with
                  | intro y2 hy_all =>
                    have hy1 := hy_all.1; have hy2 := hy_all.2.1; have hy12 := hy_all.2.2
                    by_cases h1 : Ne (1 + y1 * s) 0
                    . exact Exists.intro y1 (And.intro hy1 h1)
                    . refine Exists.intro y2 (And.intro hy2 ?_)
                      have he1 : 1 + y1 * s = 0 := by by_contra h; exact h1 h
                      intro he2
                      have hdiff : (y1 - y2) * s = 0 := by
                        calc (y1 - y2) * s = (1 + y1 * s) - (1 + y2 * s) := by ring
                          _ = 0 := by rw [he1, he2, sub_self]
                      have hs0 : s = 0 :=
                        (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hy12)
                      rw [hs0, mul_zero, add_zero] at he1
                      exact one_ne_zero he1
              cases hex_y with
              | intro y0 hy0_all =>
                have hy0 := hy0_all.1; have hminor_ne := hy0_all.2
                let rep1 := restrictDetRep rep y0
                have hdet0 : rep1.constPart.det = 0 := by
                  have h := rep1.det_evalAt (fun _ => (0 : F))
                  have heval : rep1.evalAt (fun _ => (0 : F)) = rep1.constPart := by
                    ext i j; simp [AffineDetRep.evalAt]
                  rw [heval, MvPolynomial.eval_mul, eval_zero_permOrDetPoly (by omega) isDet,
                    mul_zero] at h
                  exact h
                have hB : (Matrix.of fun i j : Fin (n - 1) =>
                    rep1.constPart (Fin.mk (i.val + 1) (by omega))
                      (Fin.mk (j.val + 1) (by omega))) =
                    1 + Matrix.of fun i j : Fin (n - 1) => (y0 * u' i) * v' j := by
                  ext i j
                  simp only [rep1, restrictDetRep, hstd.2, Matrix.add_apply, Matrix.smul_apply,
                    smul_eq_mul, diagZeroPrefix, Matrix.of_apply, Matrix.one_apply, huv, u', v']
                  have hge : n - (n - 1) <= i.val + 1 := by omega
                  have hiff : (Fin.mk (i.val + 1) (by omega) : Fin n) =
                      Fin.mk (j.val + 1) (by omega) <-> i = j :=
                    Iff.intro
                      (fun h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                      (fun h => by rw [h])
                  by_cases hij : i = j
                  . rw [ite_eq_left (And.intro (hiff.mpr hij) hge), ite_eq_left hij]; ring
                  . rw [ite_eq_right (fun h => hij (hiff.mp h.1)), ite_eq_right hij]; ring
                have hBdet : Ne (Matrix.det (Matrix.of fun i j : Fin (n - 1) =>
                    rep1.constPart (Fin.mk (i.val + 1) (by omega))
                      (Fin.mk (j.val + 1) (by omega)))) 0 := by
                  rw [hB, det_one_add_outer]
                  have hsum : Finset.sum Finset.univ
                      (fun i : Fin (n - 1) => y0 * u' i * v' i) = y0 * s := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
                  rw [hsum]; exact hminor_ne
                have hreg1 : IsRegularDetRep rep1 :=
                  And.intro hstd.1
                    (rank_eq_sub_one_of_det_zero_and_minor_ne_zero hstd.1 rep1.constPart
                      hdet0 hBdet)
                let rep2 := scaleFirstRowDetRep hstd.1 rep1 (Inv.inv y0)
                have hreg2 := scaleFirstRowDetRep_isRegular hstd.1 hreg1 (inv_ne_zero hy0)
                have hrk2 := scaleFirstRowDetRep_isRankK hstd.1
                  (restrictDetRep_isRankK hrk y0) (inv_ne_zero hy0)
                refine Exists.intro
                  { constPart := rep2.constPart
                    linPart := rep2.linPart
                    det_eq := rep2.det_eq.trans (by
                      rw [<- mul_assoc, <- map_mul, field_inv_mul_cancel hy0, map_one, one_mul]) }
                  (And.intro hreg2 hrk2)

/-- **Lemma 6.2(2) (General Rank-`k` Case Over Any Infinite Field `F`):** Over every infinite
field `F`, if `permOrDetPoly F m isDet` admits a size-`n` rank-`k` regular determinantal
representation and `1 <= m0 <= m`, then so does `permOrDetPoly F m0 isDet`. -/
theorem lemma62_part2_general {F : Type*} [Field F] [Infinite F] {m0 m n k : Nat} (isDet : Bool)
    (hm0 : 1 <= m0) (hle : m0 <= m) :
    HasRankKRegularDetRep F (permOrDetPoly F m isDet) n k ->
    HasRankKRegularDetRep F (permOrDetPoly F m0 isDet) n k := by
  classical
  induction m with
  | zero => omega
  | succ m ih =>
    intro hhas
    by_cases heq : m0 = m + 1
    . subst heq; exact hhas
    . apply ih (by omega)
      cases hhas with
      | intro rep_init hreg_rk0 =>
        cases exists_standard_of_regular hreg_rk0.1 hreg_rk0.2 with
        | intro rep hstd_rk =>
          have hstd := hstd_rk.1; have hrk := hstd_rk.2
          let X := linMatrix rep (Fin.last m, Fin.last m)
          let Pmat : Matrix (Fin (n - 1)) (Fin (n - 1)) (Polynomial F) :=
            Matrix.of fun i j => (if i = j then (1 : Polynomial F) else 0) +
              Polynomial.C (X (Fin.mk (i.val + 1) (by omega))
                (Fin.mk (j.val + 1) (by omega))) * Polynomial.X
          let p : Polynomial F := Pmat.det
          have heval_p : forall y : F,
              p.eval y = Matrix.det (Matrix.of fun i j : Fin (n - 1) =>
                (if i = j then (1 : F) else 0) +
                  y * X (Fin.mk (i.val + 1) (by omega)) (Fin.mk (j.val + 1) (by omega))) := by
            intro y
            have hd := RingHom.map_det (Polynomial.evalRingHom y) Pmat
            change (Polynomial.evalRingHom y) Pmat.det = _
            rw [hd]; congr 1; apply Matrix.ext; intro i j
            simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Pmat, Matrix.of_apply,
              Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
              Polynomial.eval_C, Polynomial.eval_X]
            by_cases hij : i = j
            . rw [ite_eq_left hij, ite_eq_left hij, Polynomial.eval_one]; ring
            . rw [ite_eq_right hij, ite_eq_right hij, Polynomial.eval_zero]; ring
          have hp0 : p.eval 0 = 1 := by
            rw [heval_p 0]
            have h1 : (Matrix.of fun i j : Fin (n - 1) =>
                (if i = j then (1 : F) else 0) +
                  (0 : F) * X (Fin.mk (i.val + 1) (by omega))
                    (Fin.mk (j.val + 1) (by omega))) = 1 := by
              ext i j; simp [Matrix.one_apply]
            rw [h1, Matrix.det_one]
          have hp_ne : Ne p 0 := fun h => by
            rw [h, Polynomial.eval_zero] at hp0; exact zero_ne_one hp0
          cases Infinite.exists_notMem_finset (Insert.insert (0 : F) p.roots.toFinset) with
          | intro y0 hy0_not =>
            have hy0 : Ne y0 0 := fun h => hy0_not (Finset.mem_insert.mpr (Or.inl h))
            have hminor_ne : Ne (p.eval y0) 0 := fun h =>
              hy0_not (Finset.mem_insert.mpr (Or.inr (Multiset.mem_toFinset.mpr
                ((Polynomial.mem_roots hp_ne).mpr h))))
            let rep1 := restrictDetRep rep y0
            have hdet0 : rep1.constPart.det = 0 := by
              have h := rep1.det_evalAt (fun _ => (0 : F))
              have heval : rep1.evalAt (fun _ => (0 : F)) = rep1.constPart := by
                ext i j; simp [AffineDetRep.evalAt]
              rw [heval, MvPolynomial.eval_mul, eval_zero_permOrDetPoly (by omega) isDet,
                mul_zero] at h
              exact h
            have hB : (Matrix.of fun i j : Fin (n - 1) =>
                rep1.constPart (Fin.mk (i.val + 1) (by omega)) (Fin.mk (j.val + 1) (by omega))) =
                Matrix.of fun i j : Fin (n - 1) =>
                  (if i = j then (1 : F) else 0) +
                    y0 * X (Fin.mk (i.val + 1) (by omega)) (Fin.mk (j.val + 1) (by omega)) := by
              ext i j
              simp only [rep1, restrictDetRep, hstd.2, Matrix.add_apply, Matrix.smul_apply,
                smul_eq_mul, diagZeroPrefix, Matrix.of_apply, X]
              have hge : n - (n - 1) <= i.val + 1 := by omega
              have hiff : (Fin.mk (i.val + 1) (by omega) : Fin n) =
                  Fin.mk (j.val + 1) (by omega) <-> i = j :=
                Iff.intro
                  (fun h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
                  (fun h => by rw [h])
              by_cases hij : i = j
              . rw [ite_eq_left (And.intro (hiff.mpr hij) hge), ite_eq_left hij]
              . rw [ite_eq_right (fun h => hij (hiff.mp h.1)), ite_eq_right hij]
            have hreg1 : IsRegularDetRep rep1 :=
              And.intro hstd.1
                (rank_eq_sub_one_of_det_zero_and_minor_ne_zero hstd.1 rep1.constPart hdet0
                  (by rw [hB, <- heval_p y0]; exact hminor_ne))
            let rep2 := scaleFirstRowDetRep hstd.1 rep1 (Inv.inv y0)
            have hreg2 := scaleFirstRowDetRep_isRegular hstd.1 hreg1 (inv_ne_zero hy0)
            have hrk2 := scaleFirstRowDetRep_isRankK hstd.1
              (restrictDetRep_isRankK hrk y0) (inv_ne_zero hy0)
            refine Exists.intro
              { constPart := rep2.constPart
                linPart := rep2.linPart
                det_eq := rep2.det_eq.trans (by
                  rw [<- mul_assoc, <- map_mul, field_inv_mul_cancel hy0, map_one, one_mul]) }
              (And.intro hreg2 hrk2)

/-- Sharpness counterexample showing Lemma 6.2(2) requires `|F| >= 3`: over `ZMod 2`,
`Lambda = diag(0, 1, 1)` (`rank = 2`) and `X = diag(0, 0, 1)` (`rank = 1`) satisfy
`rank(Lambda + y0 * X) = 1 < 2` for every nonzero `y0 : ZMod 2`. -/
theorem lemma62_part2_zmod2_sharpness_witness :
    Exists fun L : Matrix (Fin 3) (Fin 3) (ZMod 2) =>
      Exists fun X : Matrix (Fin 3) (Fin 3) (ZMod 2) =>
        L.rank = 2 /\ X.rank <= 1 /\
        forall y0 : ZMod 2, Ne y0 0 -> (L + HSMul.hSMul y0 X).rank <= 1 := by
  let _instF : Field (ZMod 2) :=
    { (inferInstance : CommRing (ZMod 2)) with
      inv := id
      inv_zero := rfl
      mul_inv_cancel := fun a ha => by
        have hlt : a.val < 2 := a.isLt
        have hv : Ne a.val 0 := fun h => ha (Fin.ext h)
        have ha1 : a = 1 := Fin.ext (by change a.val = 1; omega)
        rw [ha1]; rfl
      exists_pair_ne := Exists.intro 0 (Exists.intro 1 (by decide))
      nnqsmul := fun q x => ((q.num : ZMod 2) * (q.den : ZMod 2)) * x
      qsmul := fun q x => ((q.num : ZMod 2) * (q.den : ZMod 2)) * x }
  let L : Matrix (Fin 3) (Fin 3) (ZMod 2) := diagZeroPrefix (ZMod 2) 3 2
  let uX : Fin 3 -> ZMod 2 := fun i => if i = 2 then 1 else 0
  let X : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun i j => uX i * uX j
  have hL : L.rank = 2 := rank_diagZeroPrefix (by omega)
  have hX : X.rank <= 1 :=
    (matrix_rank_le_one_iff_outer X).mpr (Exists.intro uX (Exists.intro uX fun _ _ => rfl))
  refine Exists.intro L (Exists.intro X (And.intro hL (And.intro hX fun y0 hy0 => ?_)))
  have hy1 : y0 = 1 := by
    have hlt : y0.val < 2 := y0.isLt
    have hv : Ne y0.val 0 := fun h => hy0 (Fin.ext h)
    exact Fin.ext (by change y0.val = 1; omega)
  rw [hy1, one_smul (ZMod 2) X]
  rw [matrix_rank_le_one_iff_outer]
  let u1 : Fin 3 -> ZMod 2 := fun i => if i = 1 then 1 else 0
  refine Exists.intro u1 (Exists.intro u1 fun i j => ?_)
  change (if i = j /\ 3 - 2 <= i.val then (1 : ZMod 2) else 0) + uX i * uX j = u1 i * u1 j
  dsimp only [uX, u1]
  have h12 : Ne (1 : Fin 3) 2 := by decide
  have h21 : Ne (2 : Fin 3) 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases hi1 : i = 1
  . subst hi1
    rw [ite_eq_right h12, zero_mul, add_zero, ite_eq_left rfl, one_mul]
    by_cases hj1 : j = 1
    . subst hj1; rw [ite_eq_left (And.intro rfl (by decide)), ite_eq_left rfl]
    . rw [ite_eq_right (fun h => hj1 h.1.symm), ite_eq_right hj1]
  . by_cases hi2 : i = 2
    . subst hi2
      rw [ite_eq_left rfl, one_mul, ite_eq_right h21, zero_mul]
      by_cases hj2 : j = 2
      . subst hj2; rw [ite_eq_left (And.intro rfl (by decide)), ite_eq_left rfl]; exact h11
      . rw [ite_eq_right (fun h => hj2 h.1.symm), ite_eq_right hj2, add_zero]
    . have hi0 : i.val = 0 := by
        have := i.isLt
        have h1 : Ne i.val 1 := fun h => hi1 (Fin.ext h)
        have h2 : Ne i.val 2 := fun h => hi2 (Fin.ext h)
        omega
      rw [ite_eq_right (fun h => by omega : Not (i = j /\ 3 - 2 <= i.val)),
        ite_eq_right hi2, zero_mul, add_zero, ite_eq_right hi1, zero_mul]

/-- Scalar extension of an `AffineDetRep` of `permOrDetPoly F m isDet` along any field homomorphism
`phi : RingHom F K`, preserving both regularity and rank-`k` bounds. -/
noncomputable def mapDetRep {F K : Type*} [Field F] [Field K] (phi : RingHom F K)
    {m n : Nat} {isDet : Bool} (rep : AffineDetRep F (permOrDetPoly F m isDet) n) :
    AffineDetRep K (permOrDetPoly K m isDet) n where
  constPart := rep.constPart.map phi
  linPart := fun p s => phi (rep.linPart p s)
  det_eq := by
    have hm := congrArg (MvPolynomial.map phi) rep.det_eq
    have hlhs : MvPolynomial.map phi
        (Matrix.det (Matrix.of fun i j =>
          MvPolynomial.C (rep.constPart i j) +
            Finset.sum Finset.univ (fun s : Prod (Fin m) (Fin m) =>
              MvPolynomial.C (rep.linPart (i, j) s) * MvPolynomial.X s))) =
        Matrix.det (Matrix.of fun i j =>
          MvPolynomial.C (phi (rep.constPart i j)) +
            Finset.sum Finset.univ (fun s : Prod (Fin m) (Fin m) =>
              MvPolynomial.C (phi (rep.linPart (i, j) s)) * MvPolynomial.X s)) := by
      rw [RingHom.map_det]
      congr 1; apply Matrix.ext; intro i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add,
        MvPolynomial.map_C, map_sum, map_mul, MvPolynomial.map_X]
    have hrhs : MvPolynomial.map phi (permOrDetPoly F m isDet) = permOrDetPoly K m isDet := by
      cases isDet with
      | false =>
        simp [permOrDetPoly, permPoly, Matrix.permanent, genericMatrix, map_sum, map_prod,
          MvPolynomial.map_X]
      | true =>
        simp only [permOrDetPoly, ite_true, detPoly, Matrix.det_apply, genericMatrix,
          Matrix.of_apply, map_sum]
        refine Finset.sum_congr rfl fun pi _ => ?_
        simp only [Units.smul_def, map_zsmul, map_prod, MvPolynomial.map_X]
    simp only [Matrix.map_apply]
    rw [<- hlhs, hm, hrhs]

/-- Matrix rank is preserved under field homomorphisms (`(M.map phi).rank = M.rank`). -/
theorem rank_map_fieldHom {F K : Type*} [Field F] [Field K] (phi : RingHom F K) {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) :
    (M.map phi).rank = M.rank := by
  cases exists_invertible_mul_eq_diagZeroPrefix M with
  | intro C hC_rest =>
    cases hC_rest with
    | intro D hD_rest =>
      have hC := hD_rest.1; have hD := hD_rest.2.1; have hCMD := hD_rest.2.2
      have hmap : (C.map phi) * (M.map phi) * (D.map phi) = diagZeroPrefix K n M.rank := by
        have h1 := congrArg (fun A : Matrix (Fin n) (Fin n) F => A.map phi) hCMD
        have hmul : (C * M * D).map phi = C.map phi * M.map phi * D.map phi := by
          rw [Matrix.map_mul, Matrix.map_mul]
        have hd : (diagZeroPrefix F n M.rank).map phi = diagZeroPrefix K n M.rank := by
          ext i j; simp only [Matrix.map_apply, diagZeroPrefix, Matrix.of_apply]
          by_cases h : i = j /\ n - M.rank <= i.val <;> simp [h]
        rw [<- hmul, h1, hd]
      have huC : IsUnit (C.map phi).det := by
        change IsUnit (phi.mapMatrix C).det
        rw [<- RingHom.map_det phi C]; exact hC.map phi
      have huD : IsUnit (D.map phi).det := by
        change IsUnit (phi.mapMatrix D).det
        rw [<- RingHom.map_det phi D]; exact hD.map phi
      have hle : M.rank <= n := by
        change Module.finrank F (LinearMap.range M.mulVecLin) <= n
        have h := Submodule.finrank_le (LinearMap.range M.mulVecLin)
        rw [Module.finrank_fin_fun] at h
        exact h
      rw [<- rank_mulLeftRight_of_isUnit (C.map phi) (M.map phi) (D.map phi) huC huD, hmap,
        rank_diagZeroPrefix hle]

/-- `mapDetRep` preserves both `IsRegularDetRep` and `IsRankKDetRep`. -/
theorem mapDetRep_preserves {F K : Type*} [Field F] [Field K] (phi : RingHom F K)
    {m n k : Nat} {isDet : Bool} {rep : AffineDetRep F (permOrDetPoly F m isDet) n}
    (hreg : IsRegularDetRep rep) (hrk : IsRankKDetRep rep k) :
    IsRegularDetRep (mapDetRep phi rep) /\ IsRankKDetRep (mapDetRep phi rep) k := by
  refine And.intro (And.intro hreg.1 ?_) (fun s => ?_)
  . change (rep.constPart.map phi).rank = n - 1
    rw [rank_map_fieldHom]; exact hreg.2
  . have hmat : linMatrix (mapDetRep phi rep) s = (linMatrix rep s).map phi := rfl
    rw [hmat, rank_map_fieldHom]; exact hrk s

/-- **Theorem 2.9 (Unified, Unconditional Over Every Field `F`):** For every field `F` (including
`ZMod 2` and arbitrary characteristic), every `3 <= m`, and every matrix size `n`, neither
`permPoly F m` nor `detPoly F m` admits a rank-1 regular determinantal expression. -/
theorem thm29_no_rankOne_regular_permOrDet {F : Type*} [Field F] {m n : Nat} (isDet : Bool)
    (hm : 3 <= m) :
    Not (HasRankKRegularDetRep F (permOrDetPoly F m isDet) n 1) := by
  intro hhas
  cases hhas with
  | intro rep hreg_rk =>
    let K := FractionRing (Polynomial F)
    let phi : RingHom F K := (algebraMap (Polynomial F) K).comp Polynomial.C
    have hmap := mapDetRep_preserves phi hreg_rk.1 hreg_rk.2
    have hhasK : HasRankKRegularDetRep K (permOrDetPoly K m isDet) n 1 :=
      Exists.intro (mapDetRep phi rep) hmap
    have hcard3 : Exists fun y1 : K => Exists fun y2 : K => Ne y1 0 /\ Ne y2 0 /\ Ne y1 y2 := by
      let y2 : K := algebraMap (Polynomial F) K Polynomial.X
      have hy2_ne0 : Ne y2 0 := fun h => by
        have h0 : (Polynomial.X : Polynomial F) = 0 :=
          IsFractionRing.injective (Polynomial F) K (by rw [map_zero]; exact h)
        exact Polynomial.X_ne_zero h0
      have hy12 : Ne (1 : K) y2 := fun h => by
        have h1 : (1 : Polynomial F) = Polynomial.X :=
          IsFractionRing.injective (Polynomial F) K (by rw [map_one]; exact h)
        have hd := congrArg Polynomial.natDegree h1
        simp at hd
      exact Exists.intro (1 : K) (Exists.intro y2 (And.intro one_ne_zero (And.intro hy2_ne0 hy12)))
    have h3 := lemma62_part2_rankOne isDet (by omega) hm hcard3 hhasK
    exact lemma63_no_rankOne_regular_permOrDet3 isDet h3

/-- **Theorem 2.9 (`perm_m`, Unconditional Over Every Field `F`):** For every field `F` and
`3 <= m`, `permPoly F m` admits no rank-1 regular determinantal expression of any size `n`. -/
theorem thm29_no_rankOne_regular_permPoly {F : Type*} [Field F] {m n : Nat} (hm : 3 <= m) :
    Not (HasRankKRegularDetRep F (permPoly F m) n 1) :=
  thm29_no_rankOne_regular_permOrDet false hm

/-- **Theorem 2.9 (`det_m`, Unconditional Over Every Field `F`):** For every field `F` and
`3 <= m`, `detPoly F m` admits no rank-1 regular determinantal expression of any size `n`. -/
theorem thm29_no_rankOne_regular_detPoly {F : Type*} [Field F] {m n : Nat} (hm : 3 <= m) :
    Not (HasRankKRegularDetRep F (detPoly F m) n 1) :=
  thm29_no_rankOne_regular_permOrDet true hm

/-- **Theorem 2.9 Read-Once Corollary (`perm_m`, Unconditional Over Every Field `F`):** For every
field `F` and `3 <= m`, `permPoly F m` admits no read-once regular determinantal expression. -/
theorem thm29_no_readOnce_regular_permPoly {F : Type*} [Field F] {m n : Nat} (hm : 3 <= m) :
    Not (HasReadOnceRegularDetRep F (permPoly F m) n) := by
  intro h
  cases h with
  | intro rep hreg_ro =>
    exact thm29_no_rankOne_regular_permPoly hm
      (Exists.intro rep (And.intro hreg_ro.1 (isReadOnceDetRep_implies_isRankOne hreg_ro.2)))

/-- **Theorem 2.9 Read-Once Corollary (`det_m`, Unconditional Over Every Field `F`):** For every
field `F` and `3 <= m`, `detPoly F m` admits no read-once regular determinantal expression. -/
theorem thm29_no_readOnce_regular_detPoly {F : Type*} [Field F] {m n : Nat} (hm : 3 <= m) :
    Not (HasReadOnceRegularDetRep F (detPoly F m) n) := by
  intro h
  cases h with
  | intro rep hreg_ro =>
    exact thm29_no_rankOne_regular_detPoly hm
      (Exists.intro rep (And.intro hreg_ro.1 (isReadOnceDetRep_implies_isRankOne hreg_ro.2)))

end Lemma62AndTheorem29

end PNP.IkenmeyerL16RankOneDetImpossibility
