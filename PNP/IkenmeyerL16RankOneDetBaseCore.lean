/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.IkenmeyerL16DetComplexityCore

/-!
# Rank-One Regular Determinantal Base Core (Standard Form, Degree Expansion, Lemmas 6.1 and 6.4)

This module provides the foundational algebraic machinery for Section 6 and Theorem 2.9 of
Christian Ikenmeyer and J. M. Landsberg, *"On the complexity of the permanent in various
computational models"* (*J. Pure Appl. Algebra* 221(12):2911-2927, 2017; `arXiv:1610.00159v1`).
It develops the standard-form reduction, rank-1 outer-product criteria, symmetry operations
preserving the standard constant matrix, exact homogeneous degree 0..3 expansions of
`det(Lambda + L)`, Lemma 6.1(I)-(II), and repaired Lemma 6.4 over arbitrary commutative rings
and fields.

## Main Results

1. **Standard Form, Outer-Product Rank-1 Criterion, and Symmetry Operations (`Section 1`):**
   - Defines `IsStandardDetRep`, `IsReadOnceDetRep`, `HasReadOnceRegularDetRep`,
     `transposeDetRep`, and `permOrDetPoly`.
   - Proves the exact 2x2-minor vanishing and outer-product characterization
     `matrix_rank_le_one_iff_outer`, `isReadOnceDetRep_implies_isRankOne`, and standard-form
     reduction `exists_standard_of_regular` preserving rank bounds.
   - Constructs determinant- and `Lambda`-preserving operations (`transposeDetRep`,
     `firstColClearDetRep`, `firstRowClearDetRep`, `permMat`, `permConjDetRep`, `elimColMat`,
     `elimConjCol0DetRep`, `elimConjRow0DetRep`, `varPermDetRep`, `varTransposeDetRep`, and
     `scaleFirstRowDetRep`).
2. **Degree 0..3 Expansion, Lemma 6.1(I)-(II), and Repaired Lemma 6.4 (`Section 2`):**
   - Establishes exact closed-form homogeneous components of degrees `0`, `1`, `2`, and `3` of
     `det(Lambda + L)` over every commutative ring, yielding Lemma 6.1(I) (`2 <= m`),
     Lemma 6.1(II) (`3 <= m`), and the degree-3 double-sum formula
     `det_standard_homogPart_three`.
   - Provides sharp `3 x 3` read-once rank-1 regular witnesses for `detPoly F 2` and `permPoly F 2`
     showing that `3 <= m` in both Lemma 6.1(II) and Theorem 2.9 is tight.
   - Proves repaired Lemma 6.4 (allowing `k = l`), exhibits an explicit `3 x 3` counterexample
     `lemma64_distinct_index_counterexample` refuting the distinct-index condition `k != l`, and
     packages reusable row-0 and column-0 vanishing lemmas (`row0_entry_zero_of_col0_pivot_and_rankOne`
     and `col0_entry_zero_of_row0_pivot_and_rankOne`).
-/

set_option autoImplicit false

namespace PNP.IkenmeyerL16RankOneDetBaseCore

open PNP.CaiChenLiCharNe2HessianCore
open PNP.IkenmeyerL16DetComplexityCore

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

/-! ## Section 1: Standard Form, Rank-1 Outer Products, and `G_{det_n, Lambda}` Operations -/

section StandardFormAndOps

/-- A regular determinantal representation is in standard form when `1 <= n` and
`constPart = diagZeroPrefix R n (n - 1)` (zero at `(0, 0)`, ones on the remaining diagonal). -/
def IsStandardDetRep {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma R} {n : Nat} (rep : AffineDetRep R f n) : Prop :=
  1 <= n /\ rep.constPart = diagZeroPrefix R n (n - 1)

/-- A determinantal representation is read-once when each variable appears with a nonzero linear
coefficient in at most one matrix entry. -/
def IsReadOnceDetRep {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma R} {n : Nat} (rep : AffineDetRep R f n) : Prop :=
  forall (s : sigma) (p q : Prod (Fin n) (Fin n)),
    Ne (rep.linPart p s) 0 -> Ne (rep.linPart q s) 0 -> p = q

/-- Predicate asserting that `f` admits a size-`n` read-once regular determinantal expression. -/
def HasReadOnceRegularDetRep (F : Type*) [Field F] {sigma : Type*} [Fintype sigma]
    (f : MvPolynomial sigma F) (n : Nat) : Prop :=
  Exists fun rep : AffineDetRep F f n => IsRegularDetRep rep /\ IsReadOnceDetRep rep

/-- Matrix transpose of an `AffineDetRep`, preserving `f`, standard form, and rank bounds. -/
def transposeDetRep {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma R} {n : Nat} (rep : AffineDetRep R f n) : AffineDetRep R f n where
  constPart := rep.constPart.transpose
  linPart := fun p s => rep.linPart (p.2, p.1) s
  det_eq := by
    have htr :
        (Matrix.of fun i j =>
          MvPolynomial.C (rep.constPart.transpose i j) +
            Finset.sum Finset.univ (fun s : sigma =>
              MvPolynomial.C (rep.linPart (j, i) s) * MvPolynomial.X s)) =
        (Matrix.of fun i j =>
          MvPolynomial.C (rep.constPart i j) +
            Finset.sum Finset.univ (fun s : sigma =>
              MvPolynomial.C (rep.linPart (i, j) s) * MvPolynomial.X s)).transpose := by
      ext i j; rfl
    rw [htr, Matrix.det_transpose, rep.det_eq]

/-- `transposeDetRep` preserves `IsStandardDetRep` and `IsRankKDetRep`. -/
theorem transposeDetRep_preserves {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n k : Nat} {rep : AffineDetRep F f n}
    (hstd : IsStandardDetRep rep) (hrk : IsRankKDetRep rep k) :
    IsStandardDetRep (transposeDetRep rep) /\ IsRankKDetRep (transposeDetRep rep) k := by
  refine And.intro (And.intro hstd.1 ?_) ?_
  . change rep.constPart.transpose = diagZeroPrefix F n (n - 1)
    rw [hstd.2]
    ext i j
    simp only [Matrix.transpose_apply, diagZeroPrefix, Matrix.of_apply]
    by_cases hij : j = i
    . subst hij; simp
    . have hne : Not (i = j) := fun h => hij h.symm
      simp [hij, hne]
  . intro s
    have hmat : linMatrix (transposeDetRep rep) s = (linMatrix rep s).transpose := by
      ext i j; rfl
    rw [hmat, Matrix.rank_transpose]
    exact hrk s

/-- Left multiplication by a matrix with unit determinant preserves rank. -/
theorem rank_mul_left_of_isUnit {F : Type*} [Field F] {n : Nat}
    (C M : Matrix (Fin n) (Fin n) F) (hC : IsUnit C.det) :
    (C * M).rank = M.rank := by
  apply le_antisymm (Matrix.rank_mul_le_right C M)
  have hinv : Inv.inv C * (C * M) = M := by
    rw [<- Matrix.mul_assoc, Matrix.nonsing_inv_mul C hC, Matrix.one_mul]
  calc M.rank = (Inv.inv C * (C * M)).rank := congrArg Matrix.rank hinv.symm
    _ <= (C * M).rank := Matrix.rank_mul_le_right (Inv.inv C) (C * M)

/-- Right multiplication by a matrix with unit determinant preserves rank. -/
theorem rank_mul_right_of_isUnit {F : Type*} [Field F] {n : Nat}
    (M D : Matrix (Fin n) (Fin n) F) (hD : IsUnit D.det) :
    (M * D).rank = M.rank := by
  apply le_antisymm (Matrix.rank_mul_le_left M D)
  have hinv : (M * D) * Inv.inv D = M := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv D hD, Matrix.mul_one]
  calc M.rank = ((M * D) * Inv.inv D).rank := congrArg Matrix.rank hinv.symm
    _ <= (M * D).rank := Matrix.rank_mul_le_left (M * D) (Inv.inv D)

/-- Two-sided multiplication by matrices with unit determinant preserves rank. -/
theorem rank_mulLeftRight_of_isUnit {F : Type*} [Field F] {n : Nat}
    (C M D : Matrix (Fin n) (Fin n) F) (hC : IsUnit C.det) (hD : IsUnit D.det) :
    (C * M * D).rank = M.rank := by
  rw [rank_mul_right_of_isUnit _ D hD, rank_mul_left_of_isUnit C M hC]

/-- The canonical prefix-zero diagonal matrix `diagZeroPrefix F n s` has exact rank `s` whenever
`s <= n`. -/
theorem rank_diagZeroPrefix {F : Type*} [Field F] {n s : Nat} (hs : s <= n) :
    (diagZeroPrefix F n s).rank = s := by
  let D : Matrix (Fin n) (Fin n) F := diagZeroPrefix F n s
  let emb : Fin s -> Fin n := fun a => Fin.mk (n - s + a.val) (by omega)
  let v : Fin s -> (Fin n -> F) := fun a => Pi.single (emb a) (1 : F)
  have hemb_inj : Function.Injective emb := fun a b h =>
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [emb] at hv; omega)
  have hD_apply : forall (x : Fin n -> F) (i : Fin n),
      D.mulVecLin x i = if n - s <= i.val then x i else 0 := by
    intro x i
    simp only [D, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, diagZeroPrefix, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    . by_cases hi : n - s <= i.val <;> simp [hi]
    . intro j _ hji; simp [Ne.symm hji]
    . intro hm; exact False.elim (hm (Finset.mem_univ i))
  have hrange : LinearMap.range D.mulVecLin = Submodule.span F (Set.range v) := by
    apply le_antisymm
    . intro y hy
      cases hy with
      | intro x hx =>
        rw [<- hx]
        have hexp : D.mulVecLin x =
            Finset.sum Finset.univ (fun a : Fin s => HSMul.hSMul (x (emb a)) (v a)) := by
          ext i
          rw [hD_apply x i]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.single_apply]
          by_cases hi : n - s <= i.val
          . rw [ite_eq_left hi]
            let a0 : Fin s := Fin.mk (i.val - (n - s)) (by omega)
            have ha0 : emb a0 = i := Fin.ext (by dsimp [emb, a0]; omega)
            rw [Finset.sum_eq_single a0]
            . rw [ha0]; simp
            . intro a _ ha
              have hne : Ne i (emb a) := fun h => ha (hemb_inj (h.symm.trans ha0.symm))
              simp [hne]
            . intro hm; exact False.elim (hm (Finset.mem_univ a0))
          . rw [ite_eq_right hi]
            refine (Finset.sum_eq_zero fun a _ => ?_).symm
            have hne : Ne i (emb a) := fun h => hi (by rw [h]; dsimp [emb]; omega)
            simp [hne]
        rw [hexp]
        exact Submodule.sum_mem _ fun a _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Exists.intro a rfl))
    . rw [Submodule.span_le]
      intro y hy
      cases hy with
      | intro a ha =>
        rw [<- ha]
        refine Exists.intro (Pi.single (emb a) (1 : F)) ?_
        ext i
        rw [hD_apply]
        simp only [v, Pi.single_apply]
        by_cases hi : i = emb a
        . subst hi
          have hge : n - s <= (emb a).val := by dsimp [emb]; omega
          simp [hge]
        . by_cases hge : n - s <= i.val <;> simp [hi, hge]
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have hval := congrFun hg (emb a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v, Pi.single_apply, Pi.zero_apply]
      at hval
    rw [Finset.sum_eq_single a] at hval
    . simpa using hval
    . intro b _ hba
      have hne : Ne (emb a) (emb b) := fun h => hba (hemb_inj h).symm
      simp [hne]
    . intro hm; exact False.elim (hm (Finset.mem_univ a))
  change Module.finrank F (LinearMap.range D.mulVecLin) = s
  rw [hrange, finrank_span_eq_card hli, Fintype.card_fin]

/-- Every standard determinantal representation is regular. -/
theorem isRegularDetRep_of_isStandard {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} {rep : AffineDetRep F f n}
    (hstd : IsStandardDetRep rep) :
    IsRegularDetRep rep := by
  refine And.intro hstd.1 ?_
  rw [hstd.2]
  exact rank_diagZeroPrefix (Nat.sub_le n 1)

/-- Scaling index `0` on the left preserves `diagZeroPrefix R n (n - 1)` when `1 <= n`. -/
theorem scaleFirstDiag_mul_diagZeroPrefix {R : Type*} [CommRing R] {n : Nat} (hn : 1 <= n) (c : R) :
    scaleFirstDiag R n c * diagZeroPrefix R n (n - 1) = diagZeroPrefix R n (n - 1) := by
  ext i j
  simp only [scaleFirstDiag, Matrix.diagonal_mul, diagZeroPrefix, Matrix.of_apply]
  by_cases hi : i.val = 0
  . have h1 : n - (n - 1) = 1 := by omega
    have hnot : Not (i = j /\ n - (n - 1) <= i.val) := fun h => by have := h.2; omega
    rw [ite_eq_left hi, ite_eq_right hnot, mul_zero]
  . rw [ite_eq_right hi, one_mul]

/-- Every regular rank-`k` determinantal representation can be transformed by two-sided invertible
multiplication into standard form (`constPart = diagZeroPrefix F n (n - 1)`) while preserving
size `n`, polynomial `f`, and rank bound `k`. -/
theorem exists_standard_of_regular {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n k : Nat} {rep : AffineDetRep F f n}
    (hreg : IsRegularDetRep rep) (hrk : IsRankKDetRep rep k) :
    Exists fun rep' : AffineDetRep F f n => IsStandardDetRep rep' /\ IsRankKDetRep rep' k := by
  cases exists_invertible_mul_eq_diagZeroPrefix rep.constPart with
  | intro C hC1 =>
    cases hC1 with
    | intro D hCD1 =>
      have hC : IsUnit C.det := hCD1.1
      have hD : IsUnit D.det := hCD1.2.1
      have hCMD : C * rep.constPart * D = diagZeroPrefix F n (n - 1) := by
        rw [<- hreg.2]; exact hCD1.2.2
      have hu : Ne (C.det * D.det) 0 :=
        mul_ne_zero (isUnit_iff_ne_zero.mp hC) (isUnit_iff_ne_zero.mp hD)
      let c : F := Inv.inv (C.det * D.det)
      have hc : Ne c 0 := inv_ne_zero hu
      let C' : Matrix (Fin n) (Fin n) F := scaleFirstDiag F n c * C
      have hC'det : C'.det = c * C.det := by rw [Matrix.det_mul, det_scaleFirstDiag hreg.1 c]
      have hCD : C'.det * D.det = 1 := by rw [hC'det, mul_assoc]; exact field_inv_mul_cancel hu
      have hC'unit : IsUnit C'.det := by
        rw [hC'det]
        exact isUnit_iff_ne_zero.mpr (mul_ne_zero hc (isUnit_iff_ne_zero.mp hC))
      let rep' : AffineDetRep F f n := rep.mulLeftRight C' D hCD
      refine Exists.intro rep' (And.intro (And.intro hreg.1 ?_) ?_)
      . change C' * rep.constPart * D = diagZeroPrefix F n (n - 1)
        calc C' * rep.constPart * D
            = scaleFirstDiag F n c * (C * rep.constPart * D) := by simp only [C', Matrix.mul_assoc]
          _ = scaleFirstDiag F n c * diagZeroPrefix F n (n - 1) := by rw [hCMD]
          _ = diagZeroPrefix F n (n - 1) := scaleFirstDiag_mul_diagZeroPrefix hreg.1 c
      . intro s
        have hmat : linMatrix rep' s = C' * linMatrix rep s * D := by
          ext i j
          simp only [linMatrix, rep', AffineDetRep.mulLeftRight, Matrix.of_apply, Matrix.mul_apply,
            Finset.sum_mul]
          rw [Finset.sum_comm]
        rw [hmat, rank_mulLeftRight_of_isUnit C' (linMatrix rep s) D hC'unit hD]
        exact hrk s

/-- Every matrix of rank at most `1` has vanishing `2 x 2` minors:
`M i1 j1 * M i2 j2 = M i1 j2 * M i2 j1`. -/
theorem rank_le_one_two_by_two {F : Type*} [Field F] {n : Nat}
    {M : Matrix (Fin n) (Fin n) F} (hM : M.rank <= 1) (i1 i2 j1 j2 : Fin n) :
    M i1 j1 * M i2 j2 = M i1 j2 * M i2 j1 := by
  by_contra hne
  have hdet : Ne (M i1 j1 * M i2 j2 - M i1 j2 * M i2 j1) 0 := sub_ne_zero.mpr hne
  have hcol : forall j : Fin n,
      Membership.mem (LinearMap.range M.mulVecLin) (fun i => M i j) := by
    intro j
    refine Exists.intro (Pi.single j (1 : F)) ?_
    ext i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    . simp
    . intro x _ hxj; simp [hxj]
    . intro hm; exact False.elim (hm (Finset.mem_univ j))
  let v : Fin 2 -> LinearMap.range M.mulVecLin := fun t =>
    if t.val = 0 then Subtype.mk (fun i => M i j1) (hcol j1)
    else Subtype.mk (fun i => M i j2) (hcol j2)
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hvsum : forall r : Fin n, g 0 * M r j1 + g 1 * M r j2 = 0 := by
      intro r
      have h0 := congrFun (congrArg Subtype.val hg) r
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Submodule.coe_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at h0
      exact h0
    have he1 := hvsum i1
    have he2 := hvsum i2
    have hmul1 : g 1 * (M i1 j1 * M i2 j2 - M i1 j2 * M i2 j1) = 0 := by
      calc g 1 * (M i1 j1 * M i2 j2 - M i1 j2 * M i2 j1)
          = M i1 j1 * (g 0 * M i2 j1 + g 1 * M i2 j2) -
            M i2 j1 * (g 0 * M i1 j1 + g 1 * M i1 j2) := by ring
        _ = M i1 j1 * 0 - M i2 j1 * 0 := by rw [he2, he1]
        _ = 0 := by ring
    have hg1 : g 1 = 0 := (mul_eq_zero.mp hmul1).resolve_right hdet
    have hmul0 : g 0 * (M i1 j1 * M i2 j2 - M i1 j2 * M i2 j1) = 0 := by
      calc g 0 * (M i1 j1 * M i2 j2 - M i1 j2 * M i2 j1)
          = M i2 j2 * (g 0 * M i1 j1 + g 1 * M i1 j2) -
            M i1 j2 * (g 0 * M i2 j1 + g 1 * M i2 j2) := by ring
        _ = M i2 j2 * 0 - M i1 j2 * 0 := by rw [he1, he2]
        _ = 0 := by ring
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hmul0).resolve_right hdet
    intro t
    by_cases h0 : t.val = 0
    . rw [show t = 0 from Fin.ext h0]; exact hg0
    . rw [show t = 1 from Fin.ext (by have := t.isLt; omega)]; exact hg1
  have hcard : 2 <= Module.finrank F (LinearMap.range M.mulVecLin) := by
    simpa using hli.fintype_card_le_finrank
  change Module.finrank F (LinearMap.range M.mulVecLin) <= 1 at hM
  omega

/-- Zero-row propagation in a rank-at-most-1 matrix: if `M r1 c1 != 0` and `M r2 c1 = 0`, then
row `r2` vanishes identically. -/
theorem rank_le_one_row_zero_of_entry_zero {F : Type*} [Field F] {n : Nat}
    {M : Matrix (Fin n) (Fin n) F} (hM : M.rank <= 1) {r1 r2 c1 : Fin n}
    (hne : Ne (M r1 c1) 0) (hz : M r2 c1 = 0) (c : Fin n) :
    M r2 c = 0 := by
  have h2 := rank_le_one_two_by_two hM r1 r2 c1 c
  rw [hz, mul_zero] at h2
  exact (mul_eq_zero.mp h2).resolve_left hne

/-- Zero-column propagation in a rank-at-most-1 matrix: if `M r1 c1 != 0` and `M r1 c2 = 0`, then
column `c2` vanishes identically. -/
theorem rank_le_one_col_zero_of_entry_zero {F : Type*} [Field F] {n : Nat}
    {M : Matrix (Fin n) (Fin n) F} (hM : M.rank <= 1) {r1 c1 c2 : Fin n}
    (hne : Ne (M r1 c1) 0) (hz : M r1 c2 = 0) (r : Fin n) :
    M r c2 = 0 := by
  have h2 := rank_le_one_two_by_two hM r1 r c1 c2
  rw [hz, zero_mul] at h2
  exact (mul_eq_zero.mp h2).resolve_left hne

/-- Rectangle completion in a rank-at-most-1 matrix: if `M r1 c1 != 0` and `M r2 c2 != 0`, then
both `M r1 c2 != 0` and `M r2 c1 != 0`. -/
theorem rank_le_one_rect_ne_zero {F : Type*} [Field F] {n : Nat}
    {M : Matrix (Fin n) (Fin n) F} (hM : M.rank <= 1) {r1 r2 c1 c2 : Fin n}
    (h1 : Ne (M r1 c1) 0) (h2 : Ne (M r2 c2) 0) :
    Ne (M r1 c2) 0 /\ Ne (M r2 c1) 0 := by
  have hprod : Ne (M r1 c2 * M r2 c1) 0 := by
    rw [<- rank_le_one_two_by_two hM r1 r2 c1 c2]
    exact mul_ne_zero h1 h2
  exact And.intro (left_ne_zero_of_mul hprod) (right_ne_zero_of_mul hprod)

/-- Outer-product characterization of rank-at-most-1 matrices over any field `F`:
`M.rank <= 1` iff there exist vectors `u, v : Fin n -> F` with `M i j = u i * v j`. -/
theorem matrix_rank_le_one_iff_outer {F : Type*} [Field F] {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) :
    M.rank <= 1 <-> Exists fun u : Fin n -> F => Exists fun v : Fin n -> F =>
      forall i j : Fin n, M i j = u i * v j := by
  constructor
  . intro hM
    by_cases hall : forall i j : Fin n, M i j = 0
    . exact Exists.intro (fun _ => 0) (Exists.intro (fun _ => 0) fun i j => by simp [hall i j])
    . have hex : Exists fun p : Prod (Fin n) (Fin n) => Ne (M p.1 p.2) 0 := by
        by_contra hnone; apply hall; intro i j; by_contra hne
        exact hnone (Exists.intro (i, j) hne)
      cases hex with
      | intro p hp =>
        refine Exists.intro (fun i => M i p.2)
          (Exists.intro (fun j => M p.1 j * Inv.inv (M p.1 p.2)) fun i j => ?_)
        have h2 := rank_le_one_two_by_two hM p.1 i p.2 j
        calc M i j
            = (M p.1 p.2 * M i j) * Inv.inv (M p.1 p.2) := by
              rw [mul_comm (M p.1 p.2), mul_assoc, field_mul_inv_cancel hp, mul_one]
          _ = (M p.1 j * M i p.2) * Inv.inv (M p.1 p.2) := by rw [h2]
          _ = M i p.2 * (M p.1 j * Inv.inv (M p.1 p.2)) := by ring
  . intro hex
    cases hex with
    | intro u hu =>
      cases hu with
      | intro v huv =>
        have hle : LinearMap.range M.mulVecLin <= Submodule.span F (Singleton.singleton u) := by
          intro y hy
          cases hy with
          | intro w hw =>
            rw [<- hw]
            have hvec : M.mulVecLin w = HSMul.hSMul (Finset.sum Finset.univ (fun j => v j * w j)) u := by
              ext i
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, huv, Pi.smul_apply,
                smul_eq_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hvec]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        exact le_trans (Submodule.finrank_mono hle)
          (by simpa using (finrank_span_le_card (R := F) (Singleton.singleton u)))

/-- Every read-once determinantal representation is a rank-1 determinantal representation. -/
theorem isReadOnceDetRep_implies_isRankOne {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} {rep : AffineDetRep F f n}
    (hro : IsReadOnceDetRep rep) :
    IsRankKDetRep rep 1 := by
  classical
  intro s
  rw [matrix_rank_le_one_iff_outer]
  by_cases hall : forall p : Prod (Fin n) (Fin n), rep.linPart p s = 0
  . exact Exists.intro (fun _ => 0) (Exists.intro (fun _ => 0) fun i j => by
      simp [linMatrix, hall (i, j)])
  . have hex : Exists fun p : Prod (Fin n) (Fin n) => Ne (rep.linPart p s) 0 := by
      by_contra hnone; apply hall; intro p; by_contra hne
      exact hnone (Exists.intro p hne)
    cases hex with
    | intro p0 hp0 =>
      refine Exists.intro (fun i => if i = p0.1 then rep.linPart p0 s else 0)
        (Exists.intro (fun j => if j = p0.2 then (1 : F) else 0) fun i j => ?_)
      simp only [linMatrix, Matrix.of_apply]
      by_cases hi : i = p0.1
      . by_cases hj : j = p0.2
        . rw [ite_eq_left hi, ite_eq_left hj, mul_one, show (i, j) = p0 from Prod.ext hi hj]
        . rw [ite_eq_left hi, ite_eq_right hj, mul_zero]
          by_contra hne; exact hj (congrArg Prod.snd (hro s (i, j) p0 hne hp0))
      . rw [ite_eq_right hi, zero_mul]
        by_contra hne; exact hi (congrArg Prod.fst (hro s (i, j) p0 hne hp0))

-- Batched first-column matrix `I + sum_{b != 0} c b * E_{0, b}`.
private def firstColClearMat {R : Type*} [CommRing R] {n : Nat} (c : Fin n -> R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a b => (if a = b then (1 : R) else 0) + (if a.val = 0 /\ Ne b.val 0 then c b else 0)

private theorem det_firstColClearMat {R : Type*} [CommRing R] {n : Nat} (c : Fin n -> R) :
    (firstColClearMat c).det = 1 := by
  have htri : (firstColClearMat c).IsUpperTriangular := by
    intro a b hab
    simp only [firstColClearMat, Matrix.of_apply]
    have hne : Ne a b := fun h => by subst h; exact lt_irrefl _ hab
    have hno : Not (a.val = 0 /\ Ne b.val 0) := fun h => by have : b.val < a.val := hab; omega
    rw [ite_eq_right hne, ite_eq_right hno, add_zero]
  rw [Matrix.det_of_isUpperTriangular htri]
  apply Finset.prod_eq_one; intro i _
  simp only [firstColClearMat, Matrix.of_apply, ite_true]
  have hno : Not (i.val = 0 /\ Ne i.val 0) := fun h => h.2 h.1
  rw [ite_eq_right hno, add_zero]

/-- Batched first-column operation `A |-> A * (I + sum_{b != 0} c b * E_{0, b})` in `G_{det_n, Lambda}`. -/
def firstColClearDetRep {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (rep : AffineDetRep F f n) (c : Fin n -> F) :
    AffineDetRep F f n :=
  rep.mulLeftRight 1 (firstColClearMat c) (by rw [Matrix.det_one, det_firstColClearMat, one_mul])

/-- Entry formula for the linear part of `firstColClearDetRep`. -/
theorem firstColClearDetRep_linPart {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (rep : AffineDetRep F f n) (c : Fin n -> F)
    (i j : Fin n) (s : sigma) :
    (firstColClearDetRep rep c).linPart (i, j) s =
      rep.linPart (i, j) s +
        if hj : Ne j.val 0 then rep.linPart (i, Fin.mk 0 (by omega)) s * c j else 0 := by
  simp only [firstColClearDetRep, AffineDetRep.mulLeftRight, Matrix.one_apply, firstColClearMat,
    Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  . simp only [ite_true, one_mul]
    rw [Finset.sum_congr rfl fun b _ => mul_add _ _ _, Finset.sum_add_distrib]
    have h1 : Finset.sum Finset.univ (fun b : Fin n =>
        rep.linPart (i, b) s * if b = j then 1 else 0) = rep.linPart (i, j) s := by
      rw [Finset.sum_eq_single j]
      . simp
      . intro b _ hbj; simp [hbj]
      . intro hm; exact False.elim (hm (Finset.mem_univ j))
    rw [h1]; congr 1
    by_cases hj : Ne j.val 0
    . rw [dite_eq_left hj, Finset.sum_eq_single (Fin.mk 0 (by omega))]
      . simp [hj]
      . intro b _ hb0; simp [show Ne b.val 0 from fun hz => hb0 (Fin.ext hz)]
      . intro hm; exact False.elim (hm (Finset.mem_univ _))
    . rw [dite_eq_right hj]; exact Finset.sum_eq_zero fun b _ => by simp [hj]
  . intro a _ hai; simp [Ne.symm hai]
  . intro hm; exact False.elim (hm (Finset.mem_univ i))

/-- `firstColClearDetRep` preserves standard form and rank-`k` bounds. -/
theorem firstColClearDetRep_preserves {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n k : Nat} {rep : AffineDetRep F f n}
    (hstd : IsStandardDetRep rep) (hrk : IsRankKDetRep rep k) (c : Fin n -> F) :
    IsStandardDetRep (firstColClearDetRep rep c) /\
      IsRankKDetRep (firstColClearDetRep rep c) k := by
  refine And.intro (And.intro hstd.1 ?_) ?_
  . change 1 * rep.constPart * firstColClearMat c = diagZeroPrefix F n (n - 1)
    rw [Matrix.one_mul, hstd.2]
    ext i j
    simp only [Matrix.mul_apply, diagZeroPrefix, firstColClearMat, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    . by_cases hi : n - (n - 1) <= i.val
      . have hi0 : Ne i.val 0 := by omega
        simp [hi, hi0]
      . simp [hi]
    . intro r _ hri; simp [Ne.symm hri]
    . intro hm; exact False.elim (hm (Finset.mem_univ i))
  . intro s
    have hmat : linMatrix (firstColClearDetRep rep c) s =
        1 * linMatrix rep s * firstColClearMat c := by
      ext i j
      simp only [linMatrix, firstColClearDetRep, AffineDetRep.mulLeftRight, Matrix.of_apply,
        Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmat, Matrix.one_mul, rank_mul_right_of_isUnit _ _
      (by rw [det_firstColClearMat]; exact isUnit_one)]
    exact hrk s

/-- Batched first-row operation defined by duality via `transposeDetRep`. -/
def firstRowClearDetRep {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (rep : AffineDetRep F f n) (c : Fin n -> F) :
    AffineDetRep F f n :=
  transposeDetRep (firstColClearDetRep (transposeDetRep rep) c)

/-- Entry formula for the linear part of `firstRowClearDetRep`. -/
theorem firstRowClearDetRep_linPart {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (rep : AffineDetRep F f n) (c : Fin n -> F)
    (i j : Fin n) (s : sigma) :
    (firstRowClearDetRep rep c).linPart (i, j) s =
      rep.linPart (i, j) s +
        if hi : Ne i.val 0 then c i * rep.linPart (Fin.mk 0 (by omega), j) s else 0 := by
  change (firstColClearDetRep (transposeDetRep rep) c).linPart (j, i) s = _
  rw [firstColClearDetRep_linPart]
  change rep.linPart (i, j) s + _ = _
  congr 1
  by_cases hi : Ne i.val 0
  . rw [dite_eq_left hi, dite_eq_left hi, mul_comm]; rfl
  . rw [dite_eq_right hi, dite_eq_right hi]

/-- `firstRowClearDetRep` preserves standard form and rank-`k` bounds. -/
theorem firstRowClearDetRep_preserves {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n k : Nat} {rep : AffineDetRep F f n}
    (hstd : IsStandardDetRep rep) (hrk : IsRankKDetRep rep k) (c : Fin n -> F) :
    IsStandardDetRep (firstRowClearDetRep rep c) /\
      IsRankKDetRep (firstRowClearDetRep rep c) k := by
  have ht := transposeDetRep_preserves hstd hrk
  have hc := firstColClearDetRep_preserves ht.1 ht.2 c
  exact transposeDetRep_preserves hc.1 hc.2

/-- Permutation matrix `(permMat tau) i j = if tau i = j then 1 else 0`. -/
def permMat {R : Type*} [CommRing R] {n : Nat} (tau : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if tau i = j then 1 else 0

/-- Right-inverse identity `permMat tau * permMat tau.symm = 1`. -/
theorem permMat_mul_symm {R : Type*} [CommRing R] {n : Nat} (tau : Equiv.Perm (Fin n)) :
    permMat (R := R) tau * permMat (R := R) tau.symm = 1 := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (tau i)]
  . simp [tau.symm_apply_apply]
  . intro r _ hri; simp [Ne.symm hri]
  . intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Permutation conjugation `A |-> P_tau * A * P_{tau^{-1}}` for any permutation fixing `0`. -/
def permConjDetRep {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (rep : AffineDetRep F f n)
    (tau : Equiv.Perm (Fin n)) :
    AffineDetRep F f n :=
  rep.mulLeftRight (permMat tau) (permMat tau.symm) (by
    rw [<- Matrix.det_mul, permMat_mul_symm, Matrix.det_one])

/-- Entry formula for the linear part of `permConjDetRep`: `(i, j) |-> (tau i, tau j)`. -/
theorem permConjDetRep_linPart {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (rep : AffineDetRep F f n)
    (tau : Equiv.Perm (Fin n)) (i j : Fin n) (s : sigma) :
    (permConjDetRep rep tau).linPart (i, j) s = rep.linPart (tau i, tau j) s := by
  simp only [permConjDetRep, AffineDetRep.mulLeftRight, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (tau i)]
  . simp only [ite_true, one_mul]
    rw [Finset.sum_eq_single (tau j)]
    . simp [tau.symm_apply_apply]
    . intro b _ hbj
      simp [show Not (tau.symm b = j) from fun h => hbj (by rw [<- h, tau.apply_symm_apply])]
    . intro hm; exact False.elim (hm (Finset.mem_univ _))
  . intro a _ hai; simp [Ne.symm hai]
  . intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- `permConjDetRep` preserves standard form (when `tau` fixes `0`) and rank-`k` bounds. -/
theorem permConjDetRep_preserves {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n k : Nat} {rep : AffineDetRep F f n}
    (hstd : IsStandardDetRep rep) (hrk : IsRankKDetRep rep k)
    (tau : Equiv.Perm (Fin n)) (h0 : tau (Fin.mk 0 hstd.1) = Fin.mk 0 hstd.1) :
    IsStandardDetRep (permConjDetRep rep tau) /\ IsRankKDetRep (permConjDetRep rep tau) k := by
  have hdet_mul : (permMat (R := F) tau).det * (permMat (R := F) tau.symm).det = 1 := by
    rw [<- Matrix.det_mul, permMat_mul_symm, Matrix.det_one]
  have huL : IsUnit (permMat (R := F) tau).det := IsUnit.of_mul_eq_one _ hdet_mul
  have huR : IsUnit (permMat (R := F) tau.symm).det :=
    IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hdet_mul)
  refine And.intro (And.intro hstd.1 ?_) ?_
  . change permMat tau * rep.constPart * permMat tau.symm = diagZeroPrefix F n (n - 1)
    rw [hstd.2]
    ext i j
    simp only [Matrix.mul_apply, permMat, diagZeroPrefix, Matrix.of_apply]
    rw [Finset.sum_eq_single (tau j)]
    . simp only [tau.symm_apply_apply, ite_true, mul_one]
      rw [Finset.sum_eq_single (tau i)]
      . simp only [ite_true, one_mul]
        have hiff : (tau i = tau j /\ n - (n - 1) <= (tau i).val) <->
            (i = j /\ n - (n - 1) <= i.val) := by
          constructor
          . intro h
            refine And.intro (tau.injective h.1) ?_
            have hne0 : Ne i.val 0 := fun hz => by
              have hi0 : i = Fin.mk 0 hstd.1 := Fin.ext hz
              have := h.2; rw [hi0, h0] at this; dsimp at this; omega
            omega
          . intro h
            refine And.intro (congrArg tau h.1) ?_
            have hne0 : Ne (tau i).val 0 := fun hz => by
              have hti0 : tau i = Fin.mk 0 hstd.1 := Fin.ext hz
              have hi0 : i = Fin.mk 0 hstd.1 := tau.injective (hti0.trans h0.symm)
              have := h.2; rw [hi0] at this; dsimp at this; omega
            omega
        by_cases hc : i = j /\ n - (n - 1) <= i.val
        . rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
        . rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right hc]
      . intro a _ hai; simp [Ne.symm hai]
      . intro hm; exact False.elim (hm (Finset.mem_univ _))
    . intro b _ hbj
      simp [show Not (tau.symm b = j) from fun h => hbj (by rw [<- h, tau.apply_symm_apply])]
    . intro hm; exact False.elim (hm (Finset.mem_univ _))
  . intro s
    have hmat : linMatrix (permConjDetRep rep tau) s =
        permMat tau * linMatrix rep s * permMat tau.symm := by
      ext i j
      simp only [linMatrix, permConjDetRep, AffineDetRep.mulLeftRight, Matrix.of_apply,
        Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmat, rank_mulLeftRight_of_isUnit _ _ _ huL huR]
    exact hrk s

/-- Elementary elimination matrix `I + sum_a c a * E_{a, p}` adding multiples of row `p`. -/
def elimColMat {R : Type*} [CommRing R] {n : Nat} (p : Fin n) (c : Fin n -> R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun a r => (if a = r then (1 : R) else 0) + (if r = p then c a else 0)

/-- Inverse identity `elimColMat p c * elimColMat p (-c) = 1` whenever `c p = 0`. -/
theorem elimColMat_mul_inv {R : Type*} [CommRing R] {n : Nat}
    (p : Fin n) (c : Fin n -> R) (hcp : c p = 0) :
    elimColMat p c * elimColMat p (fun a => -c a) = 1 := by
  ext a b
  simp only [Matrix.mul_apply, elimColMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_congr rfl fun r _ => add_mul _ _ _, Finset.sum_add_distrib]
  have h1 : Finset.sum Finset.univ (fun r : Fin n =>
      (if a = r then (1 : R) else 0) * ((if r = b then 1 else 0) + (if b = p then -c r else 0))) =
      (if a = b then 1 else 0) + (if b = p then -c a else 0) := by
    rw [Finset.sum_eq_single a]
    . simp
    . intro r _ hra; simp [Ne.symm hra]
    . intro hm; exact False.elim (hm (Finset.mem_univ a))
  have h2 : Finset.sum Finset.univ (fun r : Fin n =>
      (if r = p then c a else 0) * ((if r = b then 1 else 0) + (if b = p then -c r else 0))) =
      if b = p then c a else 0 := by
    rw [Finset.sum_eq_single p]
    . simp [hcp, eq_comm]
    . intro r _ hrp; simp [hrp]
    . intro hm; exact False.elim (hm (Finset.mem_univ p))
  rw [h1, h2]
  by_cases hbp : b = p
  . rw [ite_eq_left hbp, ite_eq_left hbp]; ring
  . rw [ite_eq_right hbp, ite_eq_right hbp]; ring

/-- Elimination conjugation clearing column `0` using pivot row `p != 0`:
`A |-> E * A * E^{-1}` where `E = I + sum_a c a * E_{a, p}` with `c 0 = c p = 0`. -/
def elimConjCol0DetRep {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (rep : AffineDetRep F f n)
    (p : Fin n) (c : Fin n -> F) (hcp : c p = 0) :
    AffineDetRep F f n :=
  rep.mulLeftRight (elimColMat p c) (elimColMat p (fun a => -c a)) (by
    rw [<- Matrix.det_mul, elimColMat_mul_inv p c hcp, Matrix.det_one])

/-- Explicit entry formula for the linear part of `elimConjCol0DetRep`. -/
theorem elimConjCol0DetRep_linPart {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (rep : AffineDetRep F f n)
    (p : Fin n) (c : Fin n -> F) (hcp : c p = 0) (i j : Fin n) (s : sigma) :
    (elimConjCol0DetRep rep p c hcp).linPart (i, j) s =
      (rep.linPart (i, j) s + c i * rep.linPart (p, j) s) -
        if j = p then
          Finset.sum Finset.univ (fun r : Fin n =>
            (rep.linPart (i, r) s + c i * rep.linPart (p, r) s) * c r)
        else 0 := by
  simp only [elimConjCol0DetRep, AffineDetRep.mulLeftRight, elimColMat, Matrix.of_apply]
  have hrow : forall b : Fin n,
      Finset.sum Finset.univ (fun a : Fin n =>
        ((if i = a then 1 else 0) + (if a = p then c i else 0)) * rep.linPart (a, b) s) =
      rep.linPart (i, b) s + c i * rep.linPart (p, b) s := by
    intro b
    rw [Finset.sum_congr rfl fun a _ => add_mul _ _ _, Finset.sum_add_distrib]
    have ha1 : Finset.sum Finset.univ (fun a : Fin n =>
        (if i = a then 1 else 0) * rep.linPart (a, b) s) = rep.linPart (i, b) s := by
      rw [Finset.sum_eq_single i]
      . simp
      . intro a _ hai; simp [Ne.symm hai]
      . intro hm; exact False.elim (hm (Finset.mem_univ i))
    have ha2 : Finset.sum Finset.univ (fun a : Fin n =>
        (if a = p then c i else 0) * rep.linPart (a, b) s) = c i * rep.linPart (p, b) s := by
      rw [Finset.sum_eq_single p]
      . simp
      . intro a _ hap; simp [hap]
      . intro hm; exact False.elim (hm (Finset.mem_univ p))
    rw [ha1, ha2]
  rw [Finset.sum_comm]
  have hfac : Finset.sum Finset.univ (fun b : Fin n =>
      Finset.sum Finset.univ (fun a : Fin n =>
        ((if i = a then 1 else 0) + (if a = p then c i else 0)) * rep.linPart (a, b) s *
          ((if b = j then 1 else 0) + (if j = p then -c b else 0)))) =
      Finset.sum Finset.univ (fun b : Fin n =>
        (rep.linPart (i, b) s + c i * rep.linPart (p, b) s) *
          ((if b = j then 1 else 0) + (if j = p then -c b else 0))) :=
    Finset.sum_congr rfl fun b _ => by rw [<- Finset.sum_mul, hrow b]
  rw [hfac, Finset.sum_congr rfl fun b _ => mul_add _ _ _, Finset.sum_add_distrib]
  have hb1 : Finset.sum Finset.univ (fun b : Fin n =>
      (rep.linPart (i, b) s + c i * rep.linPart (p, b) s) * if b = j then 1 else 0) =
      rep.linPart (i, j) s + c i * rep.linPart (p, j) s := by
    rw [Finset.sum_eq_single j]
    . simp
    . intro b _ hbj; simp [hbj]
    . intro hm; exact False.elim (hm (Finset.mem_univ j))
  rw [hb1]
  by_cases hjp : j = p
  . rw [ite_eq_left hjp]
    have hneg : Finset.sum Finset.univ (fun b : Fin n =>
        (rep.linPart (i, b) s + c i * rep.linPart (p, b) s) * if j = p then -c b else 0) =
        - Finset.sum Finset.univ (fun b : Fin n =>
          (rep.linPart (i, b) s + c i * rep.linPart (p, b) s) * c b) := by
      rw [<- Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [ite_eq_left hjp]; ring
    rw [hneg, sub_eq_add_neg]
  . rw [ite_eq_right hjp, sub_zero]
    rw [Finset.sum_eq_zero fun b _ => by rw [ite_eq_right hjp, mul_zero], add_zero]

/-- `elimConjCol0DetRep` preserves standard form (when `p != 0`, `c 0 = 0`, `c p = 0`) and
rank-`k` bounds. -/
theorem elimConjCol0DetRep_preserves {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n k : Nat} {rep : AffineDetRep F f n}
    (hstd : IsStandardDetRep rep) (hrk : IsRankKDetRep rep k)
    (p : Fin n) (hp : Ne p.val 0) (c : Fin n -> F)
    (hc0 : c (Fin.mk 0 hstd.1) = 0) (hcp : c p = 0) :
    IsStandardDetRep (elimConjCol0DetRep rep p c hcp) /\
      IsRankKDetRep (elimConjCol0DetRep rep p c hcp) k := by
  have hdet_mul : (elimColMat p c).det * (elimColMat p (fun a => -c a)).det = 1 := by
    rw [<- Matrix.det_mul, elimColMat_mul_inv p c hcp, Matrix.det_one]
  have huL : IsUnit (elimColMat p c).det := IsUnit.of_mul_eq_one _ hdet_mul
  have huR : IsUnit (elimColMat p (fun a => -c a)).det :=
    IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hdet_mul)
  refine And.intro (And.intro hstd.1 ?_) ?_
  . change elimColMat p c * rep.constPart * elimColMat p (fun a => -c a) = diagZeroPrefix F n (n - 1)
    rw [hstd.2]
    have hcomm : elimColMat p c * diagZeroPrefix F n (n - 1) =
        diagZeroPrefix F n (n - 1) * elimColMat p c := by
      ext i j
      simp only [Matrix.mul_apply, elimColMat, diagZeroPrefix, Matrix.of_apply]
      have hlhs : Finset.sum Finset.univ (fun r : Fin n =>
          ((if i = r then 1 else 0) + (if r = p then c i else 0)) *
            if r = j /\ n - (n - 1) <= r.val then 1 else 0) =
          if n - (n - 1) <= j.val then (if i = j then 1 else 0) + (if j = p then c i else 0)
          else 0 := by
        rw [Finset.sum_eq_single j]
        . by_cases hj : n - (n - 1) <= j.val <;> simp [hj]
        . intro r _ hrj; simp [hrj]
        . intro hm; exact False.elim (hm (Finset.mem_univ j))
      have hrhs : Finset.sum Finset.univ (fun r : Fin n =>
          (if i = r /\ n - (n - 1) <= i.val then 1 else 0) *
            ((if r = j then 1 else 0) + (if j = p then c r else 0))) =
          if n - (n - 1) <= i.val then (if i = j then 1 else 0) + (if j = p then c i else 0)
          else 0 := by
        rw [Finset.sum_eq_single i]
        . by_cases hi : n - (n - 1) <= i.val <;> simp [hi]
        . intro r _ hri; simp [Ne.symm hri]
        . intro hm; exact False.elim (hm (Finset.mem_univ i))
      rw [hlhs, hrhs]
      have h1 : n - (n - 1) = 1 := by omega
      by_cases hi : n - (n - 1) <= i.val
      . by_cases hj : n - (n - 1) <= j.val
        . rw [ite_eq_left hj, ite_eq_left hi]
        . rw [ite_eq_right hj, ite_eq_left hi]
          have hneij : Not (i = j) := fun h => hj (by rw [<- h]; exact hi)
          have hj0 : j.val = 0 := by omega
          have hnejp : Not (j = p) := fun h => hp (by rw [<- h]; exact hj0)
          simp [hneij, hnejp]
      . by_cases hj : n - (n - 1) <= j.val
        . rw [ite_eq_left hj, ite_eq_right hi]
          have hi_val : i.val = 0 := by omega
          have hi0 : i = Fin.mk 0 hstd.1 := Fin.ext hi_val
          have hneij : Not (i = j) := fun h => hi (by rw [h]; exact hj)
          rw [ite_eq_right hneij, zero_add, hi0, hc0]; simp
        . rw [ite_eq_right hj, ite_eq_right hi]
    rw [hcomm, Matrix.mul_assoc, elimColMat_mul_inv p c hcp, Matrix.mul_one]
  . intro s
    have hmat : linMatrix (elimConjCol0DetRep rep p c hcp) s =
        elimColMat p c * linMatrix rep s * elimColMat p (fun a => -c a) := by
      ext i j
      simp only [linMatrix, elimConjCol0DetRep, AffineDetRep.mulLeftRight, Matrix.of_apply,
        Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmat, rank_mulLeftRight_of_isUnit _ _ _ huL huR]
    exact hrk s

/-- Elimination conjugation clearing row `0` using pivot column `q != 0`, defined by duality via
`transposeDetRep`. -/
def elimConjRow0DetRep {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (rep : AffineDetRep F f n)
    (q : Fin n) (c : Fin n -> F) (hcq : c q = 0) :
    AffineDetRep F f n :=
  transposeDetRep (elimConjCol0DetRep (transposeDetRep rep) q c hcq)

/-- Explicit entry formula for the linear part of `elimConjRow0DetRep` (note `c` has flipped sign:
row `0` becomes `rep 0 j + c j * rep 0 q`, so choosing `c j = - rep 0 j / rep 0 q` clears `(0, j)`). -/
theorem elimConjRow0DetRep_linPart {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n : Nat} (rep : AffineDetRep F f n)
    (q : Fin n) (c : Fin n -> F) (hcq : c q = 0) (i j : Fin n) (s : sigma) :
    (elimConjRow0DetRep rep q c hcq).linPart (i, j) s =
      (rep.linPart (i, j) s + c j * rep.linPart (i, q) s) -
        if i = q then
          Finset.sum Finset.univ (fun r : Fin n =>
            (rep.linPart (r, j) s + c j * rep.linPart (r, q) s) * c r)
        else 0 := by
  change (elimConjCol0DetRep (transposeDetRep rep) q c hcq).linPart (j, i) s = _
  rw [elimConjCol0DetRep_linPart]
  rfl

/-- `elimConjRow0DetRep` preserves standard form (when `q != 0`, `c 0 = 0`, `c q = 0`) and
rank-`k` bounds. -/
theorem elimConjRow0DetRep_preserves {F : Type*} [Field F] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma F} {n k : Nat} {rep : AffineDetRep F f n}
    (hstd : IsStandardDetRep rep) (hrk : IsRankKDetRep rep k)
    (q : Fin n) (hq : Ne q.val 0) (c : Fin n -> F)
    (hc0 : c (Fin.mk 0 hstd.1) = 0) (hcq : c q = 0) :
    IsStandardDetRep (elimConjRow0DetRep rep q c hcq) /\
      IsRankKDetRep (elimConjRow0DetRep rep q c hcq) k := by
  have ht := transposeDetRep_preserves hstd hrk
  have hc := elimConjCol0DetRep_preserves ht.1 ht.2 q hq c hc0 hcq
  exact transposeDetRep_preserves hc.1 hc.2

/-- Unified selector for `detPoly R m` (`isDet = true`) and `permPoly R m` (`isDet = false`). -/
noncomputable def permOrDetPoly (R : Type*) [CommRing R] (m : Nat) (isDet : Bool) :
    MvPolynomial (Prod (Fin m) (Fin m)) R :=
  if isDet then detPoly R m else permPoly R m

/-- The monomial exponent vector corresponding to a permutation `sigma : Equiv.Perm (Fin m)`. -/
noncomputable def permMonomial {m : Nat} (sigma : Equiv.Perm (Fin m)) :
    Finsupp (Prod (Fin m) (Fin m)) Nat :=
  Finset.sum Finset.univ (fun i : Fin m => Finsupp.single (i, sigma i) 1)

/-- `permMonomial` is injective on `Equiv.Perm (Fin m)`. -/
theorem permMonomial_injective {m : Nat} :
    Function.Injective (permMonomial (m := m)) := by
  intro s1 s2 heq
  ext i
  have h1 := congrArg (fun d : Finsupp (Prod (Fin m) (Fin m)) Nat => d (i, s1 i)) heq
  simp only [permMonomial, Finsupp.finsetSum_apply, Finsupp.single_apply] at h1
  have hlhs : Finset.sum Finset.univ (fun r : Fin m =>
      if (r, s1 r) = (i, s1 i) then (1 : Nat) else 0) = 1 := by
    rw [Finset.sum_eq_single i]
    . simp
    . intro r _ hri; simp [show Not ((r, s1 r) = (i, s1 i)) from fun h => hri (congrArg Prod.fst h)]
    . intro hm; exact False.elim (hm (Finset.mem_univ i))
  have hrhs : Finset.sum Finset.univ (fun r : Fin m =>
      if (r, s2 r) = (i, s1 i) then (1 : Nat) else 0) = if s2 i = s1 i then 1 else 0 := by
    rw [Finset.sum_eq_single i]
    . simp
    . intro r _ hri; simp [show Not ((r, s2 r) = (i, s1 i)) from fun h => hri (congrArg Prod.fst h)]
    . intro hm; exact False.elim (hm (Finset.mem_univ i))
  rw [hlhs, hrhs] at h1
  by_cases h : s2 i = s1 i
  . exact congrArg Fin.val h.symm
  . rw [ite_eq_right h] at h1; omega

private theorem prod_X_eq_monomial_permMonomial {R : Type*} [CommRing R] {m : Nat}
    (sigma : Equiv.Perm (Fin m)) :
    Finset.prod Finset.univ (fun i : Fin m =>
        (MvPolynomial.X (i, sigma i) : MvPolynomial (Prod (Fin m) (Fin m)) R)) =
      MvPolynomial.monomial (permMonomial sigma) (1 : R) := by
  have haux : forall S : Finset (Fin m),
      Finset.prod S (fun i : Fin m =>
        (MvPolynomial.X (i, sigma i) : MvPolynomial (Prod (Fin m) (Fin m)) R)) =
      MvPolynomial.monomial (Finset.sum S (fun i : Fin m => Finsupp.single (i, sigma i) 1)) 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]
  exact haux Finset.univ

private theorem prod_X_col_eq_monomial_permMonomial {R : Type*} [CommRing R] {m : Nat}
    (tau : Equiv.Perm (Fin m)) :
    Finset.prod Finset.univ (fun i : Fin m =>
        (MvPolynomial.X (tau i, i) : MvPolynomial (Prod (Fin m) (Fin m)) R)) =
      MvPolynomial.monomial (permMonomial tau.symm) (1 : R) := by
  rw [<- prod_X_eq_monomial_permMonomial tau.symm]
  exact Fintype.prod_equiv tau _ _ fun i => by simp

/-- `permOrDetPoly R m isDet` is homogeneous of degree `m`. -/
theorem permOrDetPoly_isHomogeneous (R : Type*) [CommRing R] (m : Nat) (isDet : Bool) :
    (permOrDetPoly R m isDet).IsHomogeneous m := by
  have hmon : forall sigma : Equiv.Perm (Fin m),
      (MvPolynomial.monomial (permMonomial sigma) (1 : R)).IsHomogeneous m := by
    intro sigma
    rw [<- prod_X_eq_monomial_permMonomial sigma]
    have haux : forall S : Finset (Fin m),
        (Finset.prod S (fun i : Fin m =>
          (MvPolynomial.X (i, sigma i) : MvPolynomial (Prod (Fin m) (Fin m)) R))).IsHomogeneous
          S.card := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using MvPolynomial.isHomogeneous_C (Prod (Fin m) (Fin m)) (1 : R)
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
        exact (MvPolynomial.isHomogeneous_X R (a, sigma a)).mul ih
    simpa using haux Finset.univ
  cases isDet with
  | false =>
    simp only [permOrDetPoly, Bool.false_eq_true, ite_false, permPoly, Matrix.permanent,
      genericMatrix, Matrix.of_apply]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun sigma _ => by
      rw [prod_X_col_eq_monomial_permMonomial]; exact hmon sigma.symm
  | true =>
    simp only [permOrDetPoly, ite_true, detPoly, Matrix.det_apply, genericMatrix, Matrix.of_apply]
    apply MvPolynomial.IsHomogeneous.sum
    intro sigma _
    rw [prod_X_col_eq_monomial_permMonomial, Units.smul_def, zsmul_eq_mul]
    have hC : (((Equiv.Perm.sign sigma : Int) : MvPolynomial (Prod (Fin m) (Fin m)) R)) =
        MvPolynomial.C ((Equiv.Perm.sign sigma : Int) : R) := by simp
    rw [hC]
    simpa using (MvPolynomial.isHomogeneous_C (Prod (Fin m) (Fin m))
      ((Equiv.Perm.sign sigma : Int) : R)).mul (hmon sigma.symm)

/-- Coefficient of `permMonomial sigma` in `permOrDetPoly R m isDet`: `sign(sigma)` for `det`,
`1` for `perm`. -/
theorem permOrDetPoly_coeff_permMonomial (R : Type*) [CommRing R] {m : Nat}
    (isDet : Bool) (sigma : Equiv.Perm (Fin m)) :
    (permOrDetPoly R m isDet).coeff (permMonomial sigma) =
      if isDet then ((Equiv.Perm.sign sigma : Int) : R) else 1 := by
  cases isDet with
  | false =>
    simp only [permOrDetPoly, Bool.false_eq_true, ite_false, permPoly, Matrix.permanent,
      genericMatrix, Matrix.of_apply, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single sigma.symm]
    . rw [prod_X_col_eq_monomial_permMonomial, Equiv.symm_symm, MvPolynomial.coeff_monomial,
        ite_eq_left rfl]
    . intro tau _ hts
      rw [prod_X_col_eq_monomial_permMonomial, MvPolynomial.coeff_monomial]
      have hne : Ne (permMonomial tau.symm) (permMonomial sigma) := fun h => by
        have hsym : tau.symm = sigma := permMonomial_injective h
        exact hts (by rw [<- hsym, Equiv.symm_symm])
      exact ite_eq_right hne
    . intro hm; exact False.elim (hm (Finset.mem_univ sigma.symm))
  | true =>
    simp only [permOrDetPoly, ite_true, detPoly, Matrix.det_apply, genericMatrix, Matrix.of_apply,
      MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single sigma.symm]
    . rw [Units.smul_def, zsmul_eq_mul, prod_X_col_eq_monomial_permMonomial, Equiv.symm_symm]
      have hC : (((Equiv.Perm.sign sigma.symm : Int) : MvPolynomial (Prod (Fin m) (Fin m)) R)) =
          MvPolynomial.C ((Equiv.Perm.sign sigma.symm : Int) : R) := by simp
      rw [hC, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one]
      have hsign : Equiv.Perm.sign sigma.symm = Equiv.Perm.sign sigma := Equiv.Perm.sign_inv sigma
      rw [hsign]
    . intro tau _ hts
      rw [Units.smul_def, zsmul_eq_mul, prod_X_col_eq_monomial_permMonomial]
      have hC : (((Equiv.Perm.sign tau : Int) : MvPolynomial (Prod (Fin m) (Fin m)) R)) =
          MvPolynomial.C ((Equiv.Perm.sign tau : Int) : R) := by simp
      rw [hC, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
      have hne : Ne (permMonomial tau.symm) (permMonomial sigma) := fun h => by
        have hsym : tau.symm = sigma := permMonomial_injective h
        exact hts (by rw [<- hsym, Equiv.symm_symm])
      rw [ite_eq_right hne, mul_zero]
    . intro hm; exact False.elim (hm (Finset.mem_univ sigma.symm))

/-- Every monomial not of the form `permMonomial sigma` has coefficient `0` in `permOrDetPoly`. -/
theorem permOrDetPoly_coeff_eq_zero_of_not_perm (R : Type*) [CommRing R] {m : Nat}
    (isDet : Bool) {d : Finsupp (Prod (Fin m) (Fin m)) Nat}
    (hd : forall sigma : Equiv.Perm (Fin m), Ne (permMonomial sigma) d) :
    (permOrDetPoly R m isDet).coeff d = 0 := by
  cases isDet with
  | false =>
    simp only [permOrDetPoly, Bool.false_eq_true, ite_false, permPoly, Matrix.permanent,
      genericMatrix, Matrix.of_apply, MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun tau _ => by
      rw [prod_X_col_eq_monomial_permMonomial, MvPolynomial.coeff_monomial, ite_eq_right (hd tau.symm)]
  | true =>
    simp only [permOrDetPoly, ite_true, detPoly, Matrix.det_apply, genericMatrix, Matrix.of_apply,
      MvPolynomial.coeff_sum]
    exact Finset.sum_eq_zero fun tau _ => by
      rw [Units.smul_def, zsmul_eq_mul, prod_X_col_eq_monomial_permMonomial]
      have hC : (((Equiv.Perm.sign tau : Int) : MvPolynomial (Prod (Fin m) (Fin m)) R)) =
          MvPolynomial.C ((Equiv.Perm.sign tau : Int) : R) := by simp
      rw [hC, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
        ite_eq_right (hd tau.symm), mul_zero]

/-- Degree-3 monomial exponent vector `e_{v1} + e_{v2} + e_{v3}`. -/
noncomputable def mon3 {sigma : Type*} (v1 v2 v3 : sigma) : Finsupp sigma Nat :=
  Finsupp.single v1 1 + Finsupp.single v2 1 + Finsupp.single v3 1

/-- Every valid 3-permutation monomial has a nonzero coefficient in `permOrDetPoly F 3 isDet` over
every field `F` (including characteristic `2`). -/
theorem permOrDetPoly_coeff_mon3_ne_zero (F : Type*) [Field F] (isDet : Bool)
    (sigma : Equiv.Perm (Fin 3)) :
    Ne ((permOrDetPoly F 3 isDet).coeff (mon3 (0, sigma 0) (1, sigma 1) (2, sigma 2))) 0 := by
  have heq : mon3 (0, sigma 0) (1, sigma 1) (2, sigma 2) = permMonomial sigma := by
    simp [mon3, permMonomial, Fin.sum_univ_three]
  rw [heq, permOrDetPoly_coeff_permMonomial]
  cases isDet with
  | false => simp
  | true =>
    simp only [ite_true]
    cases Int.units_eq_one_or (Equiv.Perm.sign sigma) with
    | inl h1 => rw [h1]; simp
    | inr hm1 => rw [hm1]; simp

/-- Any triple `(v1, v2, v3)` in `Fin 3 x Fin 3` with a repeated row or a repeated column has
coefficient `0` in `permOrDetPoly R 3 isDet`. -/
theorem permOrDetPoly_coeff_mon3_eq_zero_of_bad (R : Type*) [CommRing R] (isDet : Bool)
    {v1 v2 v3 : Prod (Fin 3) (Fin 3)}
    (hbad : v1.1 = v2.1 \/ v1.1 = v3.1 \/ v2.1 = v3.1 \/
      v1.2 = v2.2 \/ v1.2 = v3.2 \/ v2.2 = v3.2) :
    (permOrDetPoly R 3 isDet).coeff (mon3 v1 v2 v3) = 0 := by
  apply permOrDetPoly_coeff_eq_zero_of_not_perm
  intro sigma hEq
  have hrowSum : forall r : Fin 3,
      Finset.sum Finset.univ (fun c : Fin 3 => (permMonomial sigma) (r, c)) = 1 := by
    intro r
    have hval : forall c : Fin 3, (permMonomial sigma) (r, c) = if sigma r = c then 1 else 0 := by
      intro c
      simp only [permMonomial, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single r]
      . simp
      . intro i _ hir; simp [show Not ((i, sigma i) = (r, c)) from fun h => hir (congrArg Prod.fst h)]
      . intro hm; exact False.elim (hm (Finset.mem_univ r))
    rw [Finset.sum_congr rfl fun c _ => hval c, Finset.sum_eq_single (sigma r)]
    . simp
    . intro c _ hc; simp [Ne.symm hc]
    . intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hcolSum : forall c : Fin 3,
      Finset.sum Finset.univ (fun r : Fin 3 => (permMonomial sigma) (r, c)) = 1 := by
    intro c
    have hval : forall r : Fin 3, (permMonomial sigma) (r, c) = if r = sigma.symm c then 1 else 0 := by
      intro r
      simp only [permMonomial, Finsupp.finsetSum_apply, Finsupp.single_apply]
      rw [Finset.sum_eq_single r]
      . by_cases hr : r = sigma.symm c
        . rw [ite_eq_left (by rw [hr, sigma.apply_symm_apply]), ite_eq_left hr]
        . have hne : Not ((r, sigma r) = (r, c)) := fun h => hr (by
            have hs := congrArg Prod.snd h; dsimp at hs; rw [<- hs, sigma.symm_apply_apply])
          rw [ite_eq_right hne, ite_eq_right hr]
      . intro i _ hir; simp [show Not ((i, sigma i) = (r, c)) from fun h => hir (congrArg Prod.fst h)]
      . intro hm; exact False.elim (hm (Finset.mem_univ r))
    rw [Finset.sum_congr rfl fun r _ => hval r, Finset.sum_eq_single (sigma.symm c)]
    . simp
    . intro r _ hr; simp [hr]
    . intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hrowMon : forall r : Fin 3,
      Finset.sum Finset.univ (fun c : Fin 3 => (mon3 v1 v2 v3) (r, c)) =
      (if v1.1 = r then 1 else 0) + (if v2.1 = r then 1 else 0) + (if v3.1 = r then 1 else 0) := by
    intro r
    have hsgl : forall v : Prod (Fin 3) (Fin 3),
        Finset.sum Finset.univ (fun c : Fin 3 => (Finsupp.single v (1 : Nat)) (r, c)) =
        if v.1 = r then 1 else 0 := by
      intro v
      rw [Finset.sum_eq_single v.2]
      . simp only [Finsupp.single_apply]
        by_cases hv : v.1 = r
        . have heq : v = (r, v.2) := Prod.ext hv rfl
          rw [ite_eq_left heq, ite_eq_left hv]
        . rw [ite_eq_right (fun h => hv (congrArg Prod.fst h)), ite_eq_right hv]
      . intro c _ hcv
        simp only [Finsupp.single_apply]
        exact ite_eq_right fun h => hcv (congrArg Prod.snd h).symm
      . intro hm; exact False.elim (hm (Finset.mem_univ _))
    simp only [mon3, Finsupp.add_apply, Finset.sum_add_distrib, hsgl]
  have hcolMon : forall c : Fin 3,
      Finset.sum Finset.univ (fun r : Fin 3 => (mon3 v1 v2 v3) (r, c)) =
      (if v1.2 = c then 1 else 0) + (if v2.2 = c then 1 else 0) + (if v3.2 = c then 1 else 0) := by
    intro c
    have hsgl : forall v : Prod (Fin 3) (Fin 3),
        Finset.sum Finset.univ (fun r : Fin 3 => (Finsupp.single v (1 : Nat)) (r, c)) =
        if v.2 = c then 1 else 0 := by
      intro v
      rw [Finset.sum_eq_single v.1]
      . simp only [Finsupp.single_apply]
        by_cases hv : v.2 = c
        . have heq : v = (v.1, c) := Prod.ext rfl hv
          rw [ite_eq_left heq, ite_eq_left hv]
        . rw [ite_eq_right (fun h => hv (congrArg Prod.snd h)), ite_eq_right hv]
      . intro r _ hrv
        simp only [Finsupp.single_apply]
        exact ite_eq_right fun h => hrv (congrArg Prod.fst h).symm
      . intro hm; exact False.elim (hm (Finset.mem_univ _))
    simp only [mon3, Finsupp.add_apply, Finset.sum_add_distrib, hsgl]
  rcases hbad with h1 | h2 | h3 | h4 | h5 | h6
  . have h := hrowSum v1.1; rw [hEq, hrowMon, ite_eq_left rfl, ite_eq_left h1.symm] at h; omega
  . have h := hrowSum v1.1; rw [hEq, hrowMon, ite_eq_left rfl, ite_eq_left h2.symm] at h; omega
  . have h := hrowSum v2.1; rw [hEq, hrowMon, ite_eq_left rfl, ite_eq_left h3.symm] at h; omega
  . have h := hcolSum v1.2; rw [hEq, hcolMon, ite_eq_left rfl, ite_eq_left h4.symm] at h; omega
  . have h := hcolSum v1.2; rw [hEq, hcolMon, ite_eq_left rfl, ite_eq_left h5.symm] at h; omega
  . have h := hcolSum v2.2; rw [hEq, hcolMon, ite_eq_left rfl, ite_eq_left h6.symm] at h; omega

private theorem rename_det_affine {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma R} {n : Nat} (rep : AffineDetRep R f n) (e : Equiv.Perm sigma) :
    Matrix.det (Matrix.of fun i j =>
      MvPolynomial.C (rep.constPart i j) +
        Finset.sum Finset.univ (fun s : sigma =>
          MvPolynomial.C (rep.linPart (i, j) (e.symm s)) * MvPolynomial.X s)) =
      MvPolynomial.rename e f := by
  have hren := congrArg (MvPolynomial.rename e) rep.det_eq
  rw [<- hren]
  have hdet := RingHom.map_det (MvPolynomial.rename e).toRingHom
    (Matrix.of fun i j =>
      MvPolynomial.C (rep.constPart i j) +
        Finset.sum Finset.univ (fun s : sigma => MvPolynomial.C (rep.linPart (i, j) s) * MvPolynomial.X s))
  change _ = (MvPolynomial.rename e).toRingHom _
  rw [hdet]
  congr 1; apply Matrix.ext; intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_add, MvPolynomial.rename_C, map_sum, map_mul, MvPolynomial.rename_X]
  congr 1
  exact (Fintype.sum_equiv e _ _ fun s => by simp).symm

/-- Permuting rows (`tauR`) and columns (`tauC`) of the `m x m` variable matrix of a standard
rank-`k` determinantal representation of `permOrDetPoly F m isDet`, absorbing any determinant sign
change into row `0` so standard form, polynomial identity, and rank bound are all preserved. -/
noncomputable def varPermDetRep {F : Type*} [Field F] {m n : Nat} {isDet : Bool}
    (rep : AffineDetRep F (permOrDetPoly F m isDet) n) (hn : 1 <= n)
    (tauR tauC : Equiv.Perm (Fin m)) :
    AffineDetRep F (permOrDetPoly F m isDet) n :=
  let sgn : F :=
    if isDet then (((Equiv.Perm.sign tauR * Equiv.Perm.sign tauC : Units Int) : Int) : F) else 1
  let e : Equiv.Perm (Prod (Fin m) (Fin m)) := Equiv.prodCongr tauR tauC
  let rep0 : AffineDetRep F (MvPolynomial.C sgn * permOrDetPoly F m isDet) n := {
    constPart := rep.constPart
    linPart := fun p rc => rep.linPart p (e.symm rc)
    det_eq := by
      rw [rename_det_affine rep e]
      let conj : Equiv.Perm (Equiv.Perm (Fin m)) :=
        { toFun := fun pi => tauC.symm.trans (pi.trans tauR)
          invFun := fun pi => tauC.trans (pi.trans tauR.symm)
          left_inv := fun pi => by ext x; simp
          right_inv := fun pi => by ext x; simp }
      have hprod : forall pi : Equiv.Perm (Fin m),
          Finset.prod Finset.univ (fun i : Fin m =>
            (MvPolynomial.X (e (pi i, i)) : MvPolynomial (Prod (Fin m) (Fin m)) F)) =
          Finset.prod Finset.univ (fun i : Fin m =>
            (MvPolynomial.X (conj pi i, i) : MvPolynomial (Prod (Fin m) (Fin m)) F)) := fun pi =>
        Fintype.prod_equiv tauC _ _ fun i => by simp [e, conj]
      cases isDet with
      | false =>
        simp only [sgn, permOrDetPoly, Bool.false_eq_true, ite_false, map_one, one_mul,
          permPoly, Matrix.permanent, genericMatrix, Matrix.of_apply, map_sum, map_prod,
          MvPolynomial.rename_X]
        exact Fintype.sum_equiv conj _ _ fun pi => hprod pi
      | true =>
        simp only [sgn, permOrDetPoly, ite_true, detPoly, Matrix.det_apply, genericMatrix,
          Matrix.of_apply, map_sum, Finset.mul_sum]
        refine Fintype.sum_equiv conj _ _ fun pi => ?_
        simp only [Units.smul_def, map_zsmul, map_prod, MvPolynomial.rename_X]
        rw [hprod pi]
        have hsgn : Equiv.Perm.sign (conj pi) =
            Equiv.Perm.sign tauC * Equiv.Perm.sign pi * Equiv.Perm.sign tauR := by
          change Equiv.Perm.sign (tauR * (pi * Inv.inv tauC)) = _
          rw [map_mul, map_mul, Equiv.Perm.sign_inv, mul_comm (Equiv.Perm.sign tauR),
            mul_comm (Equiv.Perm.sign pi), mul_assoc]
        have hsqR : Equiv.Perm.sign tauR * Equiv.Perm.sign tauR = 1 := by
          cases Int.units_eq_one_or (Equiv.Perm.sign tauR) with | inl h => simp [h] | inr h => simp [h]
        have hsqC : Equiv.Perm.sign tauC * Equiv.Perm.sign tauC = 1 := by
          cases Int.units_eq_one_or (Equiv.Perm.sign tauC) with | inl h => simp [h] | inr h => simp [h]
        have heq_u : Equiv.Perm.sign pi =
            (Equiv.Perm.sign tauR * Equiv.Perm.sign tauC) * Equiv.Perm.sign (conj pi) := by
          rw [hsgn]
          calc Equiv.Perm.sign pi
              = (Equiv.Perm.sign tauR * Equiv.Perm.sign tauR) *
                (Equiv.Perm.sign tauC * Equiv.Perm.sign tauC) * Equiv.Perm.sign pi := by
                rw [hsqR, hsqC, one_mul, one_mul]
            _ = (Equiv.Perm.sign tauR * Equiv.Perm.sign tauC) *
                (Equiv.Perm.sign tauC * Equiv.Perm.sign pi * Equiv.Perm.sign tauR) := by
                simp only [mul_assoc]
                rw [mul_comm (Equiv.Perm.sign tauR) (Equiv.Perm.sign tauC *
                  (Equiv.Perm.sign tauC * Equiv.Perm.sign pi)), mul_assoc, mul_assoc]
        rw [zsmul_eq_mul, zsmul_eq_mul, <- mul_assoc]
        congr 1
        conv_lhs => rw [heq_u]
        simp [Units.val_mul]
  }
  have hsgn_sq : sgn * sgn = 1 := by
    cases isDet with
    | false => simp [sgn]
    | true =>
      simp only [sgn, ite_true]
      cases Int.units_eq_one_or (Equiv.Perm.sign tauR * Equiv.Perm.sign tauC) with
      | inl h => simp [h]
      | inr h => simp [h]
  { constPart := (scaleFirstRowDetRep hn rep0 sgn).constPart
    linPart := (scaleFirstRowDetRep hn rep0 sgn).linPart
    det_eq := (scaleFirstRowDetRep hn rep0 sgn).det_eq.trans
      (by rw [<- mul_assoc, <- map_mul, hsgn_sq, map_one, one_mul]) }

/-- `varPermDetRep` preserves standard form, rank-`k` bounds, and satisfies an exact nonzero-entry
bijection on variables. -/
theorem varPermDetRep_preserves {F : Type*} [Field F] {m n k : Nat} {isDet : Bool}
    {rep : AffineDetRep F (permOrDetPoly F m isDet) n}
    (hstd : IsStandardDetRep rep) (hrk : IsRankKDetRep rep k)
    (tauR tauC : Equiv.Perm (Fin m)) :
    IsStandardDetRep (varPermDetRep rep hstd.1 tauR tauC) /\
      IsRankKDetRep (varPermDetRep rep hstd.1 tauR tauC) k /\
      forall (i j : Fin n) (r c : Fin m),
        (Ne ((varPermDetRep rep hstd.1 tauR tauC).linPart (i, j) (r, c)) 0 <->
          Ne (rep.linPart (i, j) (tauR.symm r, tauC.symm c)) 0) := by
  let sgn : F :=
    if isDet then (((Equiv.Perm.sign tauR * Equiv.Perm.sign tauC : Units Int) : Int) : F) else 1
  have hsgn_ne : Ne sgn 0 := by
    cases isDet with
    | false => simp [sgn]
    | true =>
      simp only [sgn, ite_true]
      cases Int.units_eq_one_or (Equiv.Perm.sign tauR * Equiv.Perm.sign tauC) with
      | inl h => simp [h]
      | inr h => simp [h]
  refine And.intro (And.intro hstd.1 ?_) (And.intro ?_ ?_)
  . change scaleFirstDiag F n sgn * rep.constPart = diagZeroPrefix F n (n - 1)
    rw [hstd.2]
    exact scaleFirstDiag_mul_diagZeroPrefix hstd.1 sgn
  . intro rc
    cases rc with
    | mk r c =>
      have hmat : linMatrix (varPermDetRep rep hstd.1 tauR tauC) (r, c) =
          scaleFirstDiag F n sgn * linMatrix rep (tauR.symm r, tauC.symm c) := by
        ext i j
        simp [linMatrix, varPermDetRep, scaleFirstRowDetRep, scaleFirstDiag, Matrix.diagonal_mul,
          sgn, Equiv.prodCongr_symm, Equiv.prodCongr_apply]
      rw [hmat, rank_scaleFirstDiag_mul hsgn_ne]
      exact hrk (tauR.symm r, tauC.symm c)
  . intro i j r c
    change Ne ((if i.val = 0 then sgn else 1) * rep.linPart (i, j) (tauR.symm r, tauC.symm c)) 0 <-> _
    by_cases hi : i.val = 0
    . rw [ite_eq_left hi]
      exact Iff.intro right_ne_zero_of_mul (fun h => mul_ne_zero hsgn_ne h)
    . rw [ite_eq_right hi, one_mul]

/-- Transposing the `m x m` variable matrix of a determinantal representation of
`permOrDetPoly F m isDet` preserves standard form, rank-`k` bounds, and `det_eq`. -/
noncomputable def varTransposeDetRep {F : Type*} [Field F] {m n : Nat} {isDet : Bool}
    (rep : AffineDetRep F (permOrDetPoly F m isDet) n) :
    AffineDetRep F (permOrDetPoly F m isDet) n where
  constPart := rep.constPart
  linPart := fun p rc => rep.linPart p (rc.2, rc.1)
  det_eq := by
    let e : Equiv.Perm (Prod (Fin m) (Fin m)) := Equiv.prodComm (Fin m) (Fin m)
    have h1 := rename_det_affine rep e
    change _ = permOrDetPoly F m isDet
    have heq : (fun i j =>
        MvPolynomial.C (rep.constPart i j) +
          Finset.sum Finset.univ (fun s : Prod (Fin m) (Fin m) =>
            MvPolynomial.C (rep.linPart (i, j) (s.2, s.1)) * MvPolynomial.X s)) =
        (fun i j =>
          MvPolynomial.C (rep.constPart i j) +
            Finset.sum Finset.univ (fun s : Prod (Fin m) (Fin m) =>
              MvPolynomial.C (rep.linPart (i, j) (e.symm s)) * MvPolynomial.X s)) := rfl
    rw [heq, h1]
    cases isDet with
    | false =>
      simp only [permOrDetPoly, Bool.false_eq_true, ite_false, permPoly, Matrix.permanent,
        genericMatrix, Matrix.of_apply, map_sum, map_prod, MvPolynomial.rename_X]
      exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun pi =>
        Fintype.prod_equiv pi _ _ fun i => by simp [e]
    | true =>
      simp only [permOrDetPoly, ite_true, detPoly, Matrix.det_apply, genericMatrix,
        Matrix.of_apply, map_sum]
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun pi => ?_
      simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, map_zsmul, map_prod,
        MvPolynomial.rename_X]
      congr 1
      exact Fintype.prod_equiv pi _ _ fun i => by simp [e]

/-- `varTransposeDetRep` preserves standard form and rank-`k` bounds. -/
theorem varTransposeDetRep_preserves {F : Type*} [Field F] {m n k : Nat} {isDet : Bool}
    {rep : AffineDetRep F (permOrDetPoly F m isDet) n}
    (hstd : IsStandardDetRep rep) (hrk : IsRankKDetRep rep k) :
    IsStandardDetRep (varTransposeDetRep rep) /\ IsRankKDetRep (varTransposeDetRep rep) k :=
  And.intro hstd (fun rc => hrk (rc.2, rc.1))

end StandardFormAndOps

/-! ## Section 2: Exact Degree 0..3 Expansion, Lemma 6.1(I)-(II), and Repaired Lemma 6.4 -/

section DegreeExpansionAndLemmas61_64

private theorem prod_homog1_isHomogeneous {R : Type*} [CommRing R] {sigma idx : Type*}
    [DecidableEq idx] (T : Finset idx) (f : idx -> MvPolynomial sigma R)
    (hf : forall i : idx, Membership.mem T i -> (f i).IsHomogeneous 1) :
    (Finset.prod T f).IsHomogeneous T.card := by
  induction T using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_C sigma (1 : R)
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem homogComponent_mul_prod_one_add {R : Type*} [CommRing R]
    {sigma idx : Type*} [DecidableEq idx]
    {p : MvPolynomial sigma R} {r d : Nat} (hp : p.IsHomogeneous r)
    (T : Finset idx) (f : idx -> MvPolynomial sigma R)
    (hf : forall i : idx, Membership.mem T i -> (f i).IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent d (p * Finset.prod T (fun i => 1 + f i)) =
      Finset.sum (Finset.filter (fun S : Finset idx => r + S.card = d) T.powerset)
        (fun S => p * Finset.prod S f) := by
  rw [Finset.prod_one_add, Finset.mul_sum, map_sum]
  rw [<- Finset.sum_subset (Finset.filter_subset (fun S : Finset idx => r + S.card = d) T.powerset)]
  . refine Finset.sum_congr rfl fun S hS => ?_
    have hST : S <= T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hdeg : r + S.card = d := (Finset.mem_filter.mp hS).2
    have hm : (p * Finset.prod S f).IsHomogeneous d := by
      rw [<- hdeg]; exact hp.mul (prod_homog1_isHomogeneous S f fun i hi => hf i (hST hi))
    exact MvPolynomial.homogeneousComponent_eq_self hm
  . intro S hS hnot
    have hST : S <= T := Finset.mem_powerset.mp hS
    have hne : Ne (r + S.card) d := fun heq => hnot (Finset.mem_filter.mpr (And.intro hS heq))
    rw [MvPolynomial.homogeneousComponent_of_mem
      (hp.mul (prod_homog1_isHomogeneous S f fun i hi => hf i (hST hi)))]
    exact ite_eq_right (Ne.symm hne)

private theorem homogComponent_mul_prod_one_add_lt {R : Type*} [CommRing R]
    {sigma idx : Type*} [DecidableEq idx]
    {p : MvPolynomial sigma R} {r d : Nat} (hp : p.IsHomogeneous r) (hlt : d < r)
    (T : Finset idx) (f : idx -> MvPolynomial sigma R)
    (hf : forall i : idx, Membership.mem T i -> (f i).IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent d (p * Finset.prod T (fun i => 1 + f i)) = 0 := by
  rw [homogComponent_mul_prod_one_add hp T f hf]
  exact Finset.sum_eq_zero fun S hS => by have hdeg := (Finset.mem_filter.mp hS).2; omega

private theorem homogComponent_mul_prod_one_add_eq {R : Type*} [CommRing R]
    {sigma idx : Type*} [DecidableEq idx]
    {p : MvPolynomial sigma R} {r : Nat} (hp : p.IsHomogeneous r)
    (T : Finset idx) (f : idx -> MvPolynomial sigma R)
    (hf : forall i : idx, Membership.mem T i -> (f i).IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent r (p * Finset.prod T (fun i => 1 + f i)) = p := by
  rw [homogComponent_mul_prod_one_add hp T f hf]
  rw [Finset.sum_eq_single (EmptyCollection.emptyCollection : Finset idx)]
  . simp
  . intro S hS hne
    exact False.elim (hne (Finset.card_eq_zero.mp (by have h := (Finset.mem_filter.mp hS).2; omega)))
  . intro hm
    exact False.elim (hm (Finset.mem_filter.mpr (And.intro (Finset.empty_mem_powerset T) (by simp))))

private theorem homogComponent_mul_prod_one_add_succ {R : Type*} [CommRing R]
    {sigma idx : Type*} [DecidableEq idx]
    {p : MvPolynomial sigma R} {r : Nat} (hp : p.IsHomogeneous r)
    (T : Finset idx) (f : idx -> MvPolynomial sigma R)
    (hf : forall i : idx, Membership.mem T i -> (f i).IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent (r + 1) (p * Finset.prod T (fun i => 1 + f i)) =
      p * Finset.sum T f := by
  rw [homogComponent_mul_prod_one_add hp T f hf, Finset.mul_sum]
  exact (Finset.sum_bij (fun (i : idx) _ => (Singleton.singleton i : Finset idx))
    (fun i hi => Finset.mem_filter.mpr
      (And.intro (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi)) (by simp)))
    (fun _ _ _ _ h => Finset.singleton_injective h)
    (fun S hS => by
      have hST : S <= T := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hcard : S.card = 1 := by have h := (Finset.mem_filter.mp hS).2; omega
      cases Finset.card_eq_one.mp hcard with
      | intro a ha =>
        have haS : Membership.mem S a := by rw [ha]; exact Finset.mem_singleton_self a
        exact Exists.intro a (Exists.intro (hST haS) ha.symm))
    (fun i _ => by simp)).symm

-- Support Finset of moved-or-zero indices `S(pi) = {i | i.val = 0 \/ pi i != i}`.
private def movedOrZero {n : Nat} (pi : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.filter (fun i : Fin n => i.val = 0 \/ Ne (pi i) i) Finset.univ

private theorem det_standard_term_factor {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (hn : 1 <= n) (L : Matrix (Fin n) (Fin n) (MvPolynomial sigma R))
    (pi : Equiv.Perm (Fin n)) :
    Finset.prod Finset.univ (fun i : Fin n =>
      MvPolynomial.C (diagZeroPrefix R n (n - 1) (pi i) i) + L (pi i) i) =
      (Finset.prod (movedOrZero pi) (fun i : Fin n => L (pi i) i)) *
        Finset.prod (Finset.filter (fun i : Fin n => Not (Membership.mem (movedOrZero pi) i))
          Finset.univ) (fun i : Fin n => 1 + L i i) := by
  have hunion :
      Union.union (movedOrZero pi)
        (Finset.filter (fun i : Fin n => Not (Membership.mem (movedOrZero pi) i)) Finset.univ) =
      Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hdisj : Disjoint (movedOrZero pi)
      (Finset.filter (fun i : Fin n => Not (Membership.mem (movedOrZero pi) i)) Finset.univ) :=
    Finset.disjoint_left.mpr fun i hi hnot => (Finset.mem_filter.mp hnot).2 hi
  conv_lhs => rw [<- hunion]
  rw [Finset.prod_union hdisj]
  congr 1
  . refine Finset.prod_congr rfl fun i hi => ?_
    have hcond := (Finset.mem_filter.mp hi).2
    have hlam : diagZeroPrefix R n (n - 1) (pi i) i = 0 := by
      simp only [diagZeroPrefix, Matrix.of_apply]
      apply ite_eq_right; intro h
      cases hcond with
      | inl h0 => have := h.2; rw [h.1, h0] at this; omega
      | inr hne => exact hne h.1
    rw [hlam, map_zero, zero_add]
  . refine Finset.prod_congr rfl fun i hi => ?_
    have hnot := (Finset.mem_filter.mp hi).2
    simp only [movedOrZero, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hi0 : Ne i.val 0 := fun h => hnot (Or.inl h)
    have hfix : pi i = i := by by_contra hne; exact hnot (Or.inr hne)
    have hlam : diagZeroPrefix R n (n - 1) (pi i) i = 1 := by
      simp only [diagZeroPrefix, Matrix.of_apply]
      apply ite_eq_left; refine And.intro hfix ?_; rw [hfix]; omega
    rw [hlam, map_one, hfix]

private theorem zero_mem_movedOrZero {n : Nat} (hn : 1 <= n) (pi : Equiv.Perm (Fin n)) :
    Membership.mem (movedOrZero pi) (Fin.mk 0 hn) := by simp [movedOrZero]

private theorem card_movedOrZero_ge_one {n : Nat} (hn : 1 <= n) (pi : Equiv.Perm (Fin n)) :
    1 <= (movedOrZero pi).card :=
  Finset.one_le_card.mpr (Exists.intro (Fin.mk 0 hn) (zero_mem_movedOrZero hn pi))

private theorem movedOrZero_card_eq_one_iff {n : Nat} (hn : 1 <= n) (pi : Equiv.Perm (Fin n)) :
    (movedOrZero pi).card = 1 <-> pi = 1 := by
  constructor
  . intro hcard
    have hsub : movedOrZero pi = Singleton.singleton (Fin.mk 0 hn) := by
      cases Finset.card_eq_one.mp hcard with
      | intro a ha =>
        have h0 := zero_mem_movedOrZero hn pi
        rw [ha, Finset.mem_singleton] at h0; rw [ha, h0]
    ext i
    by_cases hi : i = Fin.mk 0 hn
    . subst hi
      by_contra hne
      have hp : Ne (pi (Fin.mk 0 hn)) (Fin.mk 0 hn) := fun h => hne (congrArg Fin.val h)
      have hm : Membership.mem (movedOrZero pi) (pi (Fin.mk 0 hn)) :=
        Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (Or.inr fun h => hp (pi.injective h)))
      rw [hsub, Finset.mem_singleton] at hm; exact hp hm
    . by_contra hne
      have hp : Ne (pi i) i := fun h => hne (congrArg Fin.val h)
      have hm : Membership.mem (movedOrZero pi) i :=
        Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (Or.inr hp))
      rw [hsub, Finset.mem_singleton] at hm; exact hi hm
  . intro hpi; subst hpi
    have hsub : movedOrZero (1 : Equiv.Perm (Fin n)) = Singleton.singleton (Fin.mk 0 hn) := by
      ext i
      simp only [movedOrZero, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_one,
        id_eq, ne_eq, not_true_eq_false, or_false, Finset.mem_singleton]
      exact Iff.intro (fun h => Fin.ext h) (fun h => congrArg Fin.val h)
    rw [hsub, Finset.card_singleton]

private theorem movedOrZero_swap_zero {n : Nat} (hn : 1 <= n) {k : Fin n}
    (hk : Ne k (Fin.mk 0 hn)) :
    movedOrZero (Equiv.swap (Fin.mk 0 hn) k) =
      Insert.insert (Fin.mk 0 hn) (Singleton.singleton k) := by
  ext i
  simp only [movedOrZero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  . intro h
    cases h with
    | inl h0 => exact Or.inl (Fin.ext h0)
    | inr hne =>
      by_cases hi0 : i = Fin.mk 0 hn
      . exact Or.inl hi0
      . by_cases hik : i = k
        . exact Or.inr hik
        . exact False.elim (hne (Equiv.swap_apply_of_ne_of_ne hi0 hik))
  . intro h
    cases h with
    | inl h0 => exact Or.inl (congrArg Fin.val h0)
    | inr hk' => rw [hk', Equiv.swap_apply_right]; exact Or.inr (Ne.symm hk)

private theorem movedOrZero_card_eq_two_iff {n : Nat} (hn : 1 <= n) (pi : Equiv.Perm (Fin n)) :
    (movedOrZero pi).card = 2 <->
      Exists fun k : Fin n => Ne k (Fin.mk 0 hn) /\ pi = Equiv.swap (Fin.mk 0 hn) k := by
  constructor
  . intro hcard
    have h0 := zero_mem_movedOrZero hn pi
    have her : ((movedOrZero pi).erase (Fin.mk 0 hn)).card = 1 := by
      rw [Finset.card_erase_of_mem h0, hcard]
    cases Finset.card_eq_one.mp her with
    | intro k hk_eq =>
      have hk_mem : Membership.mem ((movedOrZero pi).erase (Fin.mk 0 hn)) k := by
        rw [hk_eq]; exact Finset.mem_singleton_self k
      have hk_ne0 : Ne k (Fin.mk 0 hn) := (Finset.mem_erase.mp hk_mem).1
      have hsub : movedOrZero pi = Insert.insert (Fin.mk 0 hn) (Singleton.singleton k) := by
        rw [<- hk_eq, Finset.insert_erase h0]
      have hfix : forall i : Fin n, Ne i (Fin.mk 0 hn) -> Ne i k -> pi i = i := by
        intro i hi0 hik; by_contra hne
        have hm : Membership.mem (movedOrZero pi) i :=
          Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (Or.inr hne))
        rw [hsub, Finset.mem_insert, Finset.mem_singleton] at hm
        cases hm with | inl h => exact hi0 h | inr h => exact hik h
      have hpk_ne : Ne (pi k) k := by
        cases (Finset.mem_filter.mp (Finset.mem_erase.mp hk_mem).2).2 with
        | inl hz => exact False.elim (hk_ne0 (Fin.ext hz))
        | inr hne => exact hne
      have hpk : pi k = Fin.mk 0 hn := by
        by_contra hne0; exact hpk_ne (pi.injective (hfix (pi k) hne0 hpk_ne))
      have hp0 : pi (Fin.mk 0 hn) = k := by
        by_contra hnek
        by_cases h00 : pi (Fin.mk 0 hn) = Fin.mk 0 hn
        . exact hk_ne0 (pi.injective (hpk.trans h00.symm))
        . exact h00 (pi.injective (hfix (pi (Fin.mk 0 hn)) h00 hnek))
      refine Exists.intro k (And.intro hk_ne0 ?_)
      ext i
      by_cases hi0 : i = Fin.mk 0 hn
      . rw [hi0, hp0, Equiv.swap_apply_left]
      . by_cases hik : i = k
        . rw [hik, hpk, Equiv.swap_apply_right]
        . rw [hfix i hi0 hik, Equiv.swap_apply_of_ne_of_ne hi0 hik]
  . intro hex
    cases hex with
    | intro k hk =>
      rw [hk.2, movedOrZero_swap_zero hn hk.1, Finset.card_insert_of_notMem (by simp [Ne.symm hk.1]),
        Finset.card_singleton]

private def cycle3 {n : Nat} (hn : 1 <= n) (l k : Fin n) : Equiv.Perm (Fin n) :=
  Equiv.swap (Fin.mk 0 hn) l * Equiv.swap (Fin.mk 0 hn) k

private theorem cycle3_apply {n : Nat} (hn : 1 <= n) {l k : Fin n}
    (hl : Ne l (Fin.mk 0 hn)) (hk : Ne k (Fin.mk 0 hn)) (hlk : Ne l k) :
    cycle3 hn l k (Fin.mk 0 hn) = k /\
      cycle3 hn l k k = l /\
      cycle3 hn l k l = Fin.mk 0 hn /\
      forall i : Fin n, Ne i (Fin.mk 0 hn) -> Ne i k -> Ne i l -> cycle3 hn l k i = i := by
  simp only [cycle3, Equiv.Perm.coe_mul, Function.comp_apply]
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
  . rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hk (Ne.symm hlk)]
  . rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
  . rw [Equiv.swap_apply_of_ne_of_ne hl hlk, Equiv.swap_apply_right]
  . intro i hi0 hik hil
    rw [Equiv.swap_apply_of_ne_of_ne hi0 hik, Equiv.swap_apply_of_ne_of_ne hi0 hil]

private theorem cycle3_sign {n : Nat} (hn : 1 <= n) {l k : Fin n}
    (hl : Ne l (Fin.mk 0 hn)) (hk : Ne k (Fin.mk 0 hn)) :
    Equiv.Perm.sign (cycle3 hn l k) = 1 := by
  simp [cycle3, Equiv.Perm.sign_swap (Ne.symm hl), Equiv.Perm.sign_swap (Ne.symm hk)]

private theorem cycle3_movedOrZero {n : Nat} (hn : 1 <= n) {l k : Fin n}
    (hl : Ne l (Fin.mk 0 hn)) (hk : Ne k (Fin.mk 0 hn)) (hlk : Ne l k) :
    movedOrZero (cycle3 hn l k) =
      Insert.insert (Fin.mk 0 hn) (Insert.insert k (Singleton.singleton l)) := by
  have ha := cycle3_apply hn hl hk hlk
  ext i
  simp only [movedOrZero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  . intro h
    cases h with
    | inl h0 => exact Or.inl (Fin.ext h0)
    | inr hne =>
      by_cases hi0 : i = Fin.mk 0 hn
      . exact Or.inl hi0
      . by_cases hik : i = k
        . exact Or.inr (Or.inl hik)
        . by_cases hil : i = l
          . exact Or.inr (Or.inr hil)
          . exact False.elim (hne (ha.2.2.2 i hi0 hik hil))
  . intro h
    rcases h with h0 | hik | hil
    . exact Or.inl (congrArg Fin.val h0)
    . rw [hik, ha.2.1]; exact Or.inr hlk
    . rw [hil, ha.2.2.1]; exact Or.inr (Ne.symm hl)

private theorem movedOrZero_card_eq_three_of_ne_zero {n : Nat} (hn : 1 <= n)
    (pi : Equiv.Perm (Fin n)) (hcard : (movedOrZero pi).card = 3)
    (h0ne : Ne (pi (Fin.mk 0 hn)) (Fin.mk 0 hn)) :
    Exists fun l : Fin n => Exists fun k : Fin n =>
      Ne l (Fin.mk 0 hn) /\ Ne k (Fin.mk 0 hn) /\ Ne l k /\ pi = cycle3 hn l k := by
  let k : Fin n := pi (Fin.mk 0 hn)
  let l : Fin n := pi k
  have hk0 : Ne k (Fin.mk 0 hn) := h0ne
  have h0m := zero_mem_movedOrZero hn pi
  have hkm : Membership.mem (movedOrZero pi) k :=
    Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (Or.inr fun h => hk0 (pi.injective h)))
  have hmem_pi : forall u : Fin n, Ne (pi u) u -> Membership.mem (movedOrZero pi) (pi u) :=
    fun u hu => Finset.mem_filter.mpr
      (And.intro (Finset.mem_univ _) (Or.inr fun h => hu (pi.injective h)))
  have hl0 : Ne l (Fin.mk 0 hn) := by
    intro hle
    have her2 : (((movedOrZero pi).erase (Fin.mk 0 hn)).erase k).card = 1 := by
      have hk_in : Membership.mem ((movedOrZero pi).erase (Fin.mk 0 hn)) k :=
        Finset.mem_erase.mpr (And.intro hk0 hkm)
      rw [Finset.card_erase_of_mem hk_in, Finset.card_erase_of_mem h0m, hcard]
    cases Finset.card_eq_one.mp her2 with
    | intro z hz_eq =>
      have hzm : Membership.mem (((movedOrZero pi).erase (Fin.mk 0 hn)).erase k) z := by
        rw [hz_eq]; exact Finset.mem_singleton_self z
      have hzk : Ne z k := (Finset.mem_erase.mp hzm).1
      have hz0 : Ne z (Fin.mk 0 hn) := (Finset.mem_erase.mp (Finset.mem_erase.mp hzm).2).1
      have hzm0 : Membership.mem (movedOrZero pi) z :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp hzm).2).2
      have hpz_ne : Ne (pi z) z := by
        cases (Finset.mem_filter.mp hzm0).2 with
        | inl h => exact False.elim (hz0 (Fin.ext h))
        | inr h => exact h
      have hpz_mem := hmem_pi z hpz_ne
      have hpz_er : Membership.mem (((movedOrZero pi).erase (Fin.mk 0 hn)).erase k) (pi z) :=
        Finset.mem_erase.mpr (And.intro (fun h => hz0 (pi.injective h))
          (Finset.mem_erase.mpr (And.intro (fun h => hzk (pi.injective (h.trans hle.symm))) hpz_mem)))
      rw [hz_eq, Finset.mem_singleton] at hpz_er
      exact hpz_ne hpz_er
  have hlk : Ne l k := fun h => hk0 (pi.injective h)
  have hlm : Membership.mem (movedOrZero pi) l := hmem_pi k (fun h => hlk h)
  have heq3 : movedOrZero pi =
      Insert.insert (Fin.mk 0 hn) (Insert.insert k (Singleton.singleton l)) := by
    apply (Finset.eq_of_subset_of_card_le _ _).symm
    . intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      . exact h0m
      . exact hkm
      . exact hlm
    . rw [Finset.card_insert_of_notMem (by simp [Ne.symm hk0, Ne.symm hl0]),
        Finset.card_insert_of_notMem (by simp [Ne.symm hlk]), Finset.card_singleton, hcard]
  have hpl : pi l = Fin.mk 0 hn := by
    have hpl_ne : Ne (pi l) l := fun h => hlk (pi.injective h)
    have hm := hmem_pi l hpl_ne
    rw [heq3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2 | h3
    . exact h1
    . exact False.elim (hl0 (pi.injective h2))
    . exact False.elim (hpl_ne h3)
  refine Exists.intro l (Exists.intro k (And.intro hl0 (And.intro hk0 (And.intro hlk ?_))))
  have ha := cycle3_apply hn hl0 hk0 hlk
  ext i
  by_cases hi0 : i = Fin.mk 0 hn
  . rw [hi0, ha.1]
  . by_cases hik : i = k
    . rw [hik, ha.2.1]
    . by_cases hil : i = l
      . rw [hil, hpl, ha.2.2.1]
      . rw [ha.2.2.2 i hi0 hik hil]
        by_contra hne
        have hne' : Ne (pi i) i := fun h => hne (congrArg Fin.val h)
        have hm : Membership.mem (movedOrZero pi) i :=
          Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (Or.inr hne'))
        rw [heq3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        . exact hi0 h1
        . exact hik h2
        . exact hil h3

/-- Degree-0 homogeneous component of `det(Lambda + L)` for standard `Lambda` is `0`. -/
theorem det_standard_homogPart_zero {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (hn : 1 <= n) (L : Matrix (Fin n) (Fin n) (MvPolynomial sigma R))
    (hL : forall i j : Fin n, (L i j).IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent 0
      (Matrix.det (Matrix.of fun i j =>
        MvPolynomial.C (diagZeroPrefix R n (n - 1) i j) + L i j)) = 0 := by
  rw [Matrix.det_apply, map_sum]
  refine Finset.sum_eq_zero fun pi _ => ?_
  simp only [Matrix.of_apply, Units.smul_def, map_zsmul]
  rw [det_standard_term_factor hn L pi,
    homogComponent_mul_prod_one_add_lt
      (prod_homog1_isHomogeneous (movedOrZero pi) _ fun i _ => hL (pi i) i)
      (card_movedOrZero_ge_one hn pi) _ (fun i => L i i) (fun i _ => hL i i), smul_zero]

/-- Degree-1 homogeneous component of `det(Lambda + L)` for standard `Lambda` is `L 0 0`. -/
theorem det_standard_homogPart_one {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (hn : 1 <= n) (L : Matrix (Fin n) (Fin n) (MvPolynomial sigma R))
    (hL : forall i j : Fin n, (L i j).IsHomogeneous 1) :
    MvPolynomial.homogeneousComponent 1
      (Matrix.det (Matrix.of fun i j =>
        MvPolynomial.C (diagZeroPrefix R n (n - 1) i j) + L i j)) =
      L (Fin.mk 0 hn) (Fin.mk 0 hn) := by
  rw [Matrix.det_apply, map_sum, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  . simp only [Matrix.of_apply, map_one, one_smul]
    rw [det_standard_term_factor hn L 1]
    have hcard : (movedOrZero (1 : Equiv.Perm (Fin n))).card = 1 :=
      (movedOrZero_card_eq_one_iff hn 1).mpr rfl
    have hhom := prod_homog1_isHomogeneous (movedOrZero (1 : Equiv.Perm (Fin n)))
      (fun i => L ((1 : Equiv.Perm (Fin n)) i) i) (fun i _ => hL _ i)
    rw [hcard] at hhom
    rw [homogComponent_mul_prod_one_add_eq hhom _ (fun i => L i i) (fun i _ => hL i i)]
    have hsub : movedOrZero (1 : Equiv.Perm (Fin n)) = Singleton.singleton (Fin.mk 0 hn) := by
      ext i
      simp only [movedOrZero, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_one,
        id_eq, ne_eq, not_true_eq_false, or_false, Finset.mem_singleton]
      exact Iff.intro (fun h => Fin.ext h) (fun h => congrArg Fin.val h)
    rw [hsub, Finset.prod_singleton]; rfl
  . intro pi _ hpi
    simp only [Matrix.of_apply, Units.smul_def, map_zsmul]
    rw [det_standard_term_factor hn L pi]
    have hge1 := card_movedOrZero_ge_one hn pi
    have hne1 : Ne (movedOrZero pi).card 1 := fun hc => hpi ((movedOrZero_card_eq_one_iff hn pi).mp hc)
    rw [homogComponent_mul_prod_one_add_lt
      (prod_homog1_isHomogeneous (movedOrZero pi) _ fun i _ => hL (pi i) i)
      (by omega) _ (fun i => L i i) (fun i _ => hL i i), smul_zero]
  . intro hm; exact False.elim (hm (Finset.mem_univ 1))

/-- Degree-2 homogeneous component of `det(Lambda + L)` for standard `Lambda` with `L 0 0 = 0` is
`- sum_{k != 0} L 0 k * L k 0`. -/
theorem det_standard_homogPart_two {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (hn : 1 <= n) (L : Matrix (Fin n) (Fin n) (MvPolynomial sigma R))
    (hL : forall i j : Fin n, (L i j).IsHomogeneous 1)
    (h00 : L (Fin.mk 0 hn) (Fin.mk 0 hn) = 0) :
    MvPolynomial.homogeneousComponent 2
      (Matrix.det (Matrix.of fun i j =>
        MvPolynomial.C (diagZeroPrefix R n (n - 1) i j) + L i j)) =
      - Finset.sum (Finset.univ.erase (Fin.mk 0 hn))
          (fun k : Fin n => L (Fin.mk 0 hn) k * L k (Fin.mk 0 hn)) := by
  rw [Matrix.det_apply, map_sum]
  let S2 : Finset (Equiv.Perm (Fin n)) :=
    (Finset.univ.erase (Fin.mk 0 hn)).image (fun k : Fin n => Equiv.swap (Fin.mk 0 hn) k)
  rw [<- Finset.sum_subset (Finset.subset_univ S2)]
  . rw [Finset.sum_image]
    . rw [<- Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : Ne k (Fin.mk 0 hn) := (Finset.mem_erase.mp hk).1
      simp only [Matrix.of_apply, Equiv.Perm.sign_swap (Ne.symm hk0), Units.smul_def,
        Units.val_neg, Units.val_one, neg_one_zsmul, map_neg]
      congr 1
      rw [det_standard_term_factor hn L (Equiv.swap (Fin.mk 0 hn) k)]
      have hsub := movedOrZero_swap_zero hn hk0
      have hcard : (movedOrZero (Equiv.swap (Fin.mk 0 hn) k)).card = 2 := by
        rw [hsub, Finset.card_insert_of_notMem (by simp [Ne.symm hk0]), Finset.card_singleton]
      have hhom := prod_homog1_isHomogeneous (movedOrZero (Equiv.swap (Fin.mk 0 hn) k))
        (fun i => L ((Equiv.swap (Fin.mk 0 hn) k) i) i) (fun i _ => hL _ i)
      rw [hcard] at hhom
      rw [homogComponent_mul_prod_one_add_eq hhom _ (fun i => L i i) (fun i _ => hL i i),
        hsub, Finset.prod_insert (by simp [Ne.symm hk0]), Finset.prod_singleton,
        Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
    . intro a _ b _ hab
      simpa using congrArg (fun p : Equiv.Perm (Fin n) => p (Fin.mk 0 hn)) hab
  . intro pi _ hnot
    simp only [Matrix.of_apply, Units.smul_def, map_zsmul]
    rw [det_standard_term_factor hn L pi]
    have hge1 := card_movedOrZero_ge_one hn pi
    by_cases hc1 : (movedOrZero pi).card = 1
    . have hpi1 := (movedOrZero_card_eq_one_iff hn pi).mp hc1; subst hpi1
      rw [Finset.prod_eq_zero (zero_mem_movedOrZero hn 1) (by simpa using h00),
        zero_mul, map_zero, smul_zero]
    . have hne2 : Ne (movedOrZero pi).card 2 := fun hc2 => by
        cases (movedOrZero_card_eq_two_iff hn pi).mp hc2 with
        | intro k hk =>
          exact hnot (Finset.mem_image.mpr (Exists.intro k
            (And.intro (Finset.mem_erase.mpr (And.intro hk.1 (Finset.mem_univ k))) hk.2.symm)))
      rw [homogComponent_mul_prod_one_add_lt
        (prod_homog1_isHomogeneous (movedOrZero pi) _ fun i _ => hL (pi i) i)
        (by omega) _ (fun i => L i i) (fun i _ => hL i i), smul_zero]

/-- Degree-3 homogeneous component of `det(Lambda + L)` for standard `Lambda` with `L 0 0 = 0` and
`sum_{k != 0} L 0 k * L k 0 = 0`:
`homogeneousComponent 3 (det(Lambda + L)) = sum_{l != 0} sum_{k != 0} L 0 l * L l k * L k 0`. -/
theorem det_standard_homogPart_three {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {n : Nat} (hn : 1 <= n) (L : Matrix (Fin n) (Fin n) (MvPolynomial sigma R))
    (hL : forall i j : Fin n, (L i j).IsHomogeneous 1)
    (h00 : L (Fin.mk 0 hn) (Fin.mk 0 hn) = 0)
    (hquad : Finset.sum (Finset.univ.erase (Fin.mk 0 hn))
      (fun k : Fin n => L (Fin.mk 0 hn) k * L k (Fin.mk 0 hn)) = 0) :
    MvPolynomial.homogeneousComponent 3
      (Matrix.det (Matrix.of fun i j =>
        MvPolynomial.C (diagZeroPrefix R n (n - 1) i j) + L i j)) =
      Finset.sum (Finset.univ.erase (Fin.mk 0 hn)) (fun l : Fin n =>
        Finset.sum (Finset.univ.erase (Fin.mk 0 hn)) (fun k : Fin n =>
          L (Fin.mk 0 hn) l * L l k * L k (Fin.mk 0 hn))) := by
  let E : Finset (Fin n) := Finset.univ.erase (Fin.mk 0 hn)
  let S2 : Finset (Equiv.Perm (Fin n)) := E.image (fun k : Fin n => Equiv.swap (Fin.mk 0 hn) k)
  let P3 : Finset (Prod (Fin n) (Fin n)) :=
    Finset.filter (fun p : Prod (Fin n) (Fin n) => Ne p.1 p.2) (SProd.sprod E E)
  let S3 : Finset (Equiv.Perm (Fin n)) := P3.image (fun p => cycle3 hn p.1 p.2)
  have hdisj23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro pi h2 h3
    cases Finset.mem_image.mp h2 with
    | intro k hk =>
      cases Finset.mem_image.mp h3 with
      | intro p hp =>
        have hc2 := (movedOrZero_card_eq_two_iff hn pi).mpr
          (Exists.intro k (And.intro (Finset.mem_erase.mp hk.1).1 hk.2.symm))
        have hpE := Finset.mem_product.mp (Finset.mem_filter.mp hp.1).1
        have hpl0 := (Finset.mem_erase.mp hpE.1).1
        have hpk0 := (Finset.mem_erase.mp hpE.2).1
        have hplk := (Finset.mem_filter.mp hp.1).2
        have hc3 : (movedOrZero pi).card = 3 := by
          rw [<- hp.2, cycle3_movedOrZero hn hpl0 hpk0 hplk,
            Finset.card_insert_of_notMem (by simp [Ne.symm hpk0, Ne.symm hpl0]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hplk]), Finset.card_singleton]
        omega
  rw [Matrix.det_apply, map_sum, <- Finset.sum_subset (Finset.subset_univ (Union.union S2 S3))]
  . rw [Finset.sum_union hdisj23]
    have hsum2 : Finset.sum S2 (fun pi : Equiv.Perm (Fin n) =>
        MvPolynomial.homogeneousComponent 3 (HSMul.hSMul (Equiv.Perm.sign pi)
          (Finset.prod Finset.univ (fun i : Fin n =>
            (Matrix.of fun a b =>
              MvPolynomial.C (diagZeroPrefix R n (n - 1) a b) + L a b) (pi i) i)))) =
        Finset.sum E (fun k : Fin n => L (Fin.mk 0 hn) k * L k k * L k (Fin.mk 0 hn)) := by
      rw [Finset.sum_image (fun a _ b _ h => by
        simpa using congrArg (fun p : Equiv.Perm (Fin n) => p (Fin.mk 0 hn)) h)]
      have hterm : forall k : Fin n, Membership.mem E k ->
          MvPolynomial.homogeneousComponent 3
            (HSMul.hSMul (Equiv.Perm.sign (Equiv.swap (Fin.mk 0 hn) k))
              (Finset.prod Finset.univ (fun i : Fin n =>
                (Matrix.of fun a b =>
                  MvPolynomial.C (diagZeroPrefix R n (n - 1) a b) + L a b)
                  ((Equiv.swap (Fin.mk 0 hn) k) i) i))) =
          - (L (Fin.mk 0 hn) k * L k (Fin.mk 0 hn) *
              (Finset.sum E (fun i : Fin n => L i i) - L k k)) := by
        intro k hk
        have hk0 : Ne k (Fin.mk 0 hn) := (Finset.mem_erase.mp hk).1
        simp only [Matrix.of_apply, Equiv.Perm.sign_swap (Ne.symm hk0), Units.smul_def,
          Units.val_neg, Units.val_one, neg_one_zsmul, map_neg]
        congr 1
        rw [det_standard_term_factor hn L (Equiv.swap (Fin.mk 0 hn) k)]
        have hsub := movedOrZero_swap_zero hn hk0
        have hcard : (movedOrZero (Equiv.swap (Fin.mk 0 hn) k)).card = 2 := by
          rw [hsub, Finset.card_insert_of_notMem (by simp [Ne.symm hk0]), Finset.card_singleton]
        have hhom := prod_homog1_isHomogeneous (movedOrZero (Equiv.swap (Fin.mk 0 hn) k))
          (fun i => L ((Equiv.swap (Fin.mk 0 hn) k) i) i) (fun i _ => hL _ i)
        rw [hcard] at hhom
        rw [show (3 : Nat) = 2 + 1 from rfl,
          homogComponent_mul_prod_one_add_succ hhom _ (fun i => L i i) (fun i _ => hL i i)]
        have hprod : Finset.prod (movedOrZero (Equiv.swap (Fin.mk 0 hn) k))
            (fun i : Fin n => L ((Equiv.swap (Fin.mk 0 hn) k) i) i) =
            L (Fin.mk 0 hn) k * L k (Fin.mk 0 hn) := by
          rw [hsub, Finset.prod_insert (by simp [Ne.symm hk0]), Finset.prod_singleton,
            Equiv.swap_apply_left, Equiv.swap_apply_right, mul_comm]
        have hrem : Finset.filter
            (fun i : Fin n => Not (Membership.mem (movedOrZero (Equiv.swap (Fin.mk 0 hn) k)) i))
            Finset.univ = E.erase k := by
          ext i
          simp only [hsub, E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Finset.mem_erase, and_true]
          exact Iff.intro (fun h => And.intro (fun h1 => h (Or.inr h1)) (fun h0 => h (Or.inl h0)))
            (fun h h01 => Or.elim h01 h.2 h.1)
        rw [hprod, hrem, Finset.sum_erase_eq_sub hk]
      rw [Finset.sum_congr rfl hterm]
      let T : MvPolynomial sigma R := Finset.sum E (fun i : Fin n => L i i)
      have hrew : Finset.sum E (fun k : Fin n =>
          - (L (Fin.mk 0 hn) k * L k (Fin.mk 0 hn) * (T - L k k))) =
          - (Finset.sum E (fun k : Fin n => L (Fin.mk 0 hn) k * L k (Fin.mk 0 hn)) * T) +
            Finset.sum E (fun k : Fin n => L (Fin.mk 0 hn) k * L k k * L k (Fin.mk 0 hn)) := by
        rw [Finset.sum_mul, <- Finset.sum_neg_distrib, <- Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [hrew, hquad, zero_mul, neg_zero, zero_add]
    have hsum3 : Finset.sum S3 (fun pi : Equiv.Perm (Fin n) =>
        MvPolynomial.homogeneousComponent 3 (HSMul.hSMul (Equiv.Perm.sign pi)
          (Finset.prod Finset.univ (fun i : Fin n =>
            (Matrix.of fun a b =>
              MvPolynomial.C (diagZeroPrefix R n (n - 1) a b) + L a b) (pi i) i)))) =
        Finset.sum P3 (fun p : Prod (Fin n) (Fin n) =>
          L (Fin.mk 0 hn) p.1 * L p.1 p.2 * L p.2 (Fin.mk 0 hn)) := by
      rw [Finset.sum_image]
      . refine Finset.sum_congr rfl fun p hp => ?_
        have hpE := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hpl0 := (Finset.mem_erase.mp hpE.1).1
        have hpk0 := (Finset.mem_erase.mp hpE.2).1
        have hplk := (Finset.mem_filter.mp hp).2
        simp only [Matrix.of_apply, cycle3_sign hn hpl0 hpk0, one_smul]
        rw [det_standard_term_factor hn L (cycle3 hn p.1 p.2)]
        have hsub := cycle3_movedOrZero hn hpl0 hpk0 hplk
        have hcard : (movedOrZero (cycle3 hn p.1 p.2)).card = 3 := by
          rw [hsub, Finset.card_insert_of_notMem (by simp [Ne.symm hpk0, Ne.symm hpl0]),
            Finset.card_insert_of_notMem (by simp [Ne.symm hplk]), Finset.card_singleton]
        have hhom := prod_homog1_isHomogeneous (movedOrZero (cycle3 hn p.1 p.2))
          (fun i => L ((cycle3 hn p.1 p.2) i) i) (fun i _ => hL _ i)
        rw [hcard] at hhom
        rw [homogComponent_mul_prod_one_add_eq hhom _ (fun i => L i i) (fun i _ => hL i i)]
        have ha := cycle3_apply hn hpl0 hpk0 hplk
        rw [hsub, Finset.prod_insert (by simp [Ne.symm hpk0, Ne.symm hpl0]),
          Finset.prod_insert (by simp [Ne.symm hplk]), Finset.prod_singleton, ha.1, ha.2.1, ha.2.2.1]
        ring
      . intro p hp q hq heq
        have hpE := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
        have hqE := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
        have hap := cycle3_apply hn (Finset.mem_erase.mp hpE.1).1 (Finset.mem_erase.mp hpE.2).1
          (Finset.mem_filter.mp hp).2
        have haq := cycle3_apply hn (Finset.mem_erase.mp hqE.1).1 (Finset.mem_erase.mp hqE.2).1
          (Finset.mem_filter.mp hq).2
        have h2 : p.2 = q.2 := by
          have h := congrArg (fun f : Equiv.Perm (Fin n) => f (Fin.mk 0 hn)) heq
          rw [hap.1, haq.1] at h; exact h
        have h1 : p.1 = q.1 := by
          have h := congrArg (fun f : Equiv.Perm (Fin n) => f p.2) heq
          rw [hap.2.1, h2, haq.2.1] at h; exact h
        exact Prod.ext h1 h2
    rw [hsum2, hsum3, <- Finset.sum_product']
    let D3 : Finset (Prod (Fin n) (Fin n)) :=
      Finset.filter (fun p : Prod (Fin n) (Fin n) => p.1 = p.2) (SProd.sprod E E)
    have hsplit : Union.union D3 P3 = SProd.sprod E E := by
      ext p; simp only [D3, P3, Finset.mem_union, Finset.mem_filter]
      exact Iff.intro (fun h => Or.elim h And.left And.left)
        (fun hp => by by_cases h : p.1 = p.2 <;> [exact Or.inl (And.intro hp h); exact Or.inr (And.intro hp h)])
    have hdisjD : Disjoint D3 P3 :=
      Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hdiag : Finset.sum D3 (fun p : Prod (Fin n) (Fin n) =>
        L (Fin.mk 0 hn) p.1 * L p.1 p.2 * L p.2 (Fin.mk 0 hn)) =
        Finset.sum E (fun k : Fin n => L (Fin.mk 0 hn) k * L k k * L k (Fin.mk 0 hn)) :=
      Finset.sum_bij (fun p _ => p.1)
        (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
        (fun p hp q hq h1 => Prod.ext h1 (by rw [<- (Finset.mem_filter.mp hp).2, h1, (Finset.mem_filter.mp hq).2]))
        (fun k hk => Exists.intro (k, k) (Exists.intro
          (Finset.mem_filter.mpr (And.intro (Finset.mem_product.mpr (And.intro hk hk)) rfl)) rfl))
        (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
    rw [<- hsplit, Finset.sum_union hdisjD, hdiag]
  . intro pi _ hnot
    simp only [Matrix.of_apply, Units.smul_def, map_zsmul]
    rw [det_standard_term_factor hn L pi]
    have hge1 := card_movedOrZero_ge_one hn pi
    by_cases hfix0 : pi (Fin.mk 0 hn) = Fin.mk 0 hn
    . rw [Finset.prod_eq_zero (zero_mem_movedOrZero hn pi) (by rw [hfix0, h00]),
        zero_mul, map_zero, smul_zero]
    . have hne1 : Ne (movedOrZero pi).card 1 := fun hc =>
        hfix0 (by rw [(movedOrZero_card_eq_one_iff hn pi).mp hc]; rfl)
      have hne2 : Ne (movedOrZero pi).card 2 := fun hc => by
        cases (movedOrZero_card_eq_two_iff hn pi).mp hc with
        | intro k hk =>
          exact hnot (Finset.mem_union_left S3 (Finset.mem_image.mpr
            (Exists.intro k (And.intro (Finset.mem_erase.mpr (And.intro hk.1 (Finset.mem_univ k)))
              hk.2.symm))))
      have hne3 : Ne (movedOrZero pi).card 3 := fun hc => by
        cases movedOrZero_card_eq_three_of_ne_zero hn pi hc hfix0 with
        | intro l hl =>
          cases hl with
          | intro k hk =>
            have hpP3 : Membership.mem P3 (l, k) := Finset.mem_filter.mpr
              (And.intro (Finset.mem_product.mpr
                (And.intro (Finset.mem_erase.mpr (And.intro hk.1 (Finset.mem_univ l)))
                  (Finset.mem_erase.mpr (And.intro hk.2.1 (Finset.mem_univ k))))) hk.2.2.1)
            exact hnot (Finset.mem_union_right S2
              (Finset.mem_image.mpr (Exists.intro (l, k) (And.intro hpP3 hk.2.2.2.symm))))
      rw [homogComponent_mul_prod_one_add_lt
        (prod_homog1_isHomogeneous (movedOrZero pi) _ fun i _ => hL (pi i) i)
        (by omega) _ (fun i => L i i) (fun i _ => hL i i), smul_zero]

/-- Linear-part polynomial matrix `L_{i,j} = linToPoly (rep.linPart (i, j))` of an `AffineDetRep`. -/
noncomputable def repLinPolyMat {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma R} {n : Nat} (rep : AffineDetRep R f n) :
    Matrix (Fin n) (Fin n) (MvPolynomial sigma R) :=
  Matrix.of fun i j => linToPoly (rep.linPart (i, j))

/-- For a standard `AffineDetRep`, `det(Lambda + L) = f`. -/
theorem rep_det_standard_eq {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma R} {n : Nat} {rep : AffineDetRep R f n}
    (hstd : IsStandardDetRep rep) :
    Matrix.det (Matrix.of fun i j =>
      MvPolynomial.C (diagZeroPrefix R n (n - 1) i j) + repLinPolyMat rep i j) = f := by
  have h := rep.det_eq; rw [hstd.2] at h; simpa [repLinPolyMat, linToPoly] using h

/-- **Lemma 6.1(I):** In any standard determinantal expression of a homogeneous polynomial `f` of
degree `m >= 2`, the `(0, 0)` linear form vanishes identically (`A_{0,0} = 0`). -/
theorem lemma61_partI {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma R} {m n : Nat} (hm : 2 <= m) (hf : f.IsHomogeneous m)
    {rep : AffineDetRep R f n} (hstd : IsStandardDetRep rep) :
    repLinPolyMat rep (Fin.mk 0 hstd.1) (Fin.mk 0 hstd.1) = 0 /\
      forall s : sigma, rep.linPart (Fin.mk 0 hstd.1, Fin.mk 0 hstd.1) s = 0 := by
  classical
  have hL : forall i j : Fin n, (repLinPolyMat rep i j).IsHomogeneous 1 :=
    fun i j => linToPoly_isHomogeneous (rep.linPart (i, j))
  have h1 := det_standard_homogPart_one hstd.1 (repLinPolyMat rep) hL
  rw [rep_det_standard_eq hstd, MvPolynomial.homogeneousComponent_of_mem hf,
    ite_eq_right (by omega : Ne 1 m)] at h1
  refine And.intro h1.symm fun s => ?_
  have hc := congrArg (fun p : MvPolynomial sigma R => p.coeff (Finsupp.single s 1)) h1.symm
  simp only [repLinPolyMat, Matrix.of_apply, linToPoly, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, AddMonoidAlgebra.coeff_zero] at hc
  rw [Finset.sum_eq_single s] at hc
  . simpa using hc
  . intro t _ hts
    have hne : Ne (Finsupp.single t (1 : Nat)) (Finsupp.single s 1) := fun heq => by
      have h := congrArg (fun d : Finsupp sigma Nat => d t) heq; simp [hts] at h
    rw [ite_eq_right hne, mul_zero]
  . intro hm'; exact False.elim (hm' (Finset.mem_univ s))

/-- **Lemma 6.1(II) (Repaired for `3 <= m`):** In any standard determinantal expression of a
homogeneous polynomial `f` of degree `m >= 3`, `sum_{k != 0} L_{0,k} * L_{k,0} = 0`. -/
theorem lemma61_partII {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma R} {m n : Nat} (hm : 3 <= m) (hf : f.IsHomogeneous m)
    {rep : AffineDetRep R f n} (hstd : IsStandardDetRep rep) :
    Finset.sum (Finset.univ.erase (Fin.mk 0 hstd.1))
      (fun k : Fin n =>
        repLinPolyMat rep (Fin.mk 0 hstd.1) k * repLinPolyMat rep k (Fin.mk 0 hstd.1)) = 0 := by
  have hL : forall i j : Fin n, (repLinPolyMat rep i j).IsHomogeneous 1 :=
    fun i j => linToPoly_isHomogeneous (rep.linPart (i, j))
  have h00 := (lemma61_partI (by omega) hf hstd).1
  have h2 := det_standard_homogPart_two hstd.1 (repLinPolyMat rep) hL h00
  rw [rep_det_standard_eq hstd, MvPolynomial.homogeneousComponent_of_mem hf,
    ite_eq_right (by omega : Ne 2 m)] at h2
  exact neg_eq_zero.mp h2.symm

/-- Exact degree-3 identity for any standard `AffineDetRep` of a homogeneous degree-3 polynomial:
`f = sum_{l != 0} sum_{k != 0} L_{0,l} * L_{l,k} * L_{k,0}`. -/
theorem det_standard_deg3_eq_double_sum {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    {f : MvPolynomial sigma R} {n : Nat} (hf : f.IsHomogeneous 3)
    {rep : AffineDetRep R f n} (hstd : IsStandardDetRep rep) :
    f = Finset.sum (Finset.univ.erase (Fin.mk 0 hstd.1)) (fun l : Fin n =>
          Finset.sum (Finset.univ.erase (Fin.mk 0 hstd.1)) (fun k : Fin n =>
            repLinPolyMat rep (Fin.mk 0 hstd.1) l *
              repLinPolyMat rep l k *
              repLinPolyMat rep k (Fin.mk 0 hstd.1))) := by
  have hL : forall i j : Fin n, (repLinPolyMat rep i j).IsHomogeneous 1 :=
    fun i j => linToPoly_isHomogeneous (rep.linPart (i, j))
  have h00 := (lemma61_partI (by omega) hf hstd).1
  have hq := lemma61_partII (le_refl 3) hf hstd
  have h3 := det_standard_homogPart_three hstd.1 (repLinPolyMat rep) hL h00 hq
  rw [rep_det_standard_eq hstd, MvPolynomial.homogeneousComponent_eq_self hf] at h3
  exact h3

-- Helper: coefficient of `e_s + e_t` (`s != t`) in `linToPoly a * linToPoly b`.
private theorem coeff_pair_linToPoly_mul {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    [DecidableEq sigma] (a b : sigma -> R) {s t : sigma} (hst : Ne s t) :
    (linToPoly a * linToPoly b).coeff (Finsupp.single s 1 + Finsupp.single t 1) =
      a s * b t + a t * b s := by
  have hexp : linToPoly a * linToPoly b =
      Finset.sum Finset.univ (fun u : sigma =>
        Finset.sum Finset.univ (fun v : sigma =>
          (MvPolynomial.C (a u) * MvPolynomial.X u) * (MvPolynomial.C (b v) * MvPolynomial.X v))) := by
    simp only [linToPoly, Finset.sum_mul]
    exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
  rw [hexp, MvPolynomial.coeff_sum]
  have hpair : forall u v : sigma,
      ((MvPolynomial.C (a u) * MvPolynomial.X u) * (MvPolynomial.C (b v) * MvPolynomial.X v)).coeff
        (Finsupp.single s 1 + Finsupp.single t 1) =
      if Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single s 1 + Finsupp.single t 1 then
        a u * b v
      else 0 := by
    intro u v
    have hmon : (MvPolynomial.C (a u) * MvPolynomial.X u) * (MvPolynomial.C (b v) * MvPolynomial.X v) =
        MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) (a u * b v) := by
      simp only [MvPolynomial.X]
      calc (MvPolynomial.C (a u) * MvPolynomial.monomial (Finsupp.single u 1) 1) *
            (MvPolynomial.C (b v) * MvPolynomial.monomial (Finsupp.single v 1) 1)
          = (MvPolynomial.C (a u) * MvPolynomial.C (b v)) *
            (MvPolynomial.monomial (Finsupp.single u 1) 1 *
              MvPolynomial.monomial (Finsupp.single v 1) 1) := by ring
        _ = MvPolynomial.C (a u * b v) *
            MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
            rw [map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
        _ = _ := by rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial]
  have hsum_coeff : Finset.sum Finset.univ (fun u : sigma =>
      (Finset.sum Finset.univ (fun v : sigma =>
        (MvPolynomial.C (a u) * MvPolynomial.X u) * (MvPolynomial.C (b v) * MvPolynomial.X v))).coeff
        (Finsupp.single s 1 + Finsupp.single t 1)) =
      Finset.sum Finset.univ (fun u : sigma =>
        Finset.sum Finset.univ (fun v : sigma =>
          if Finsupp.single u 1 + Finsupp.single v 1 = Finsupp.single s 1 + Finsupp.single t 1 then
            a u * b v
          else 0)) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [MvPolynomial.coeff_sum]
    exact Finset.sum_congr rfl fun v _ => hpair u v
  rw [hsum_coeff]
  let T2 : Finset sigma := Insert.insert s (Singleton.singleton t)
  rw [<- Finset.sum_subset (Finset.subset_univ T2)]
  . rw [Finset.sum_insert (by simp [hst]), Finset.sum_singleton]
    congr 1
    . rw [Finset.sum_eq_single t]
      . rw [ite_eq_left rfl]
      . intro v _ hvt; apply ite_eq_right; intro heq
        have hv := congrArg (fun d : Finsupp sigma Nat => d t) heq
        simp [Ne.symm hst, hvt] at hv
      . intro hm; exact False.elim (hm (Finset.mem_univ t))
    . rw [Finset.sum_eq_single s]
      . rw [ite_eq_left (add_comm _ _)]
      . intro v _ hvs; apply ite_eq_right; intro heq
        have hv := congrArg (fun d : Finsupp sigma Nat => d s) heq
        simp [hst, hvs] at hv
      . intro hm; exact False.elim (hm (Finset.mem_univ s))
  . intro u _ hnot
    simp only [T2, Finset.mem_insert, Finset.mem_singleton] at hnot
    exact Finset.sum_eq_zero fun v _ => ite_eq_right fun heq => by
      have hv := congrArg (fun d : Finsupp sigma Nat => d u) heq
      have hsu : Ne s u := fun h => hnot (Or.inl h.symm)
      have htu : Ne t u := fun h => hnot (Or.inr h.symm)
      simp [hsu, htu] at hv

-- Helper: coefficient of `mon3 v1 v2 v3` (pairwise distinct) in `linToPoly a * linToPoly b * linToPoly c`.
private theorem coeff_mon3_linToPoly_mul3 {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    [DecidableEq sigma] (a b c : sigma -> R) {v1 v2 v3 : sigma}
    (h12 : Ne v1 v2) (h13 : Ne v1 v3) (h23 : Ne v2 v3) :
    (linToPoly a * linToPoly b * linToPoly c).coeff (mon3 v1 v2 v3) =
      a v1 * b v2 * c v3 + a v1 * b v3 * c v2 +
      a v2 * b v1 * c v3 + a v2 * b v3 * c v1 +
      a v3 * b v1 * c v2 + a v3 * b v2 * c v1 := by
  have hstep : forall (p : MvPolynomial sigma R) (u : sigma) (r : R) (d : Finsupp sigma Nat),
      (MvPolynomial.C r * MvPolynomial.X u * p).coeff d =
        if 1 <= d u then r * p.coeff (d - Finsupp.single u 1) else 0 := by
    intro p u r d
    induction p using MvPolynomial.induction_on' with
    | monomial e x =>
      rw [mul_assoc, MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        one_mul, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases h1 : 1 <= d u
      . rw [ite_eq_left h1]
        have hiff : Finsupp.single u 1 + e = d <-> e = d - Finsupp.single u 1 := by
          constructor
          . intro he; ext w; have hw := congrArg (fun f : Finsupp sigma Nat => f w) he
            simp only [Finsupp.add_apply, Finsupp.single_apply] at hw
            simp only [Finsupp.tsub_apply, Finsupp.single_apply]; omega
          . intro he; ext w; have hw := congrArg (fun f : Finsupp sigma Nat => f w) he
            simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hw
            simp only [Finsupp.add_apply, Finsupp.single_apply]
            by_cases hwu : u = w
            . subst hwu; simp only [ite_true] at hw; simp only [ite_true]; omega
            . simp only [ite_eq_right hwu] at hw; simp only [ite_eq_right hwu]; omega
        by_cases he : e = d - Finsupp.single u 1
        . rw [ite_eq_left (hiff.mpr he), ite_eq_left he]
        . rw [ite_eq_right (fun h => he (hiff.mp h)), ite_eq_right he, mul_zero]
      . rw [ite_eq_right h1]
        have hne : Ne (Finsupp.single u 1 + e) d := fun he => by
          have hw := congrArg (fun f : Finsupp sigma Nat => f u) he
          simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hw; omega
        rw [ite_eq_right hne, mul_zero]
    | add p1 p2 ih1 ih2 =>
      rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih1, ih2,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      by_cases h1 : 1 <= d u
      . rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1, mul_add]
      . rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h1, add_zero]
  have hrew : linToPoly a * linToPoly b * linToPoly c =
      Finset.sum Finset.univ (fun u : sigma =>
        MvPolynomial.C (a u) * MvPolynomial.X u * (linToPoly b * linToPoly c)) := by
    rw [mul_assoc, linToPoly, Finset.sum_mul]
  rw [hrew, MvPolynomial.coeff_sum]
  rw [Finset.sum_congr rfl fun u _ => hstep (linToPoly b * linToPoly c) u (a u) (mon3 v1 v2 v3)]
  let T3 : Finset sigma := Insert.insert v1 (Insert.insert v2 (Singleton.singleton v3))
  rw [<- Finset.sum_subset (Finset.subset_univ T3)]
  . rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    have hsub1 : mon3 v1 v2 v3 - Finsupp.single v1 1 = Finsupp.single v2 1 + Finsupp.single v3 1 := by
      ext w; simp only [mon3, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; omega
    have hsub2 : mon3 v1 v2 v3 - Finsupp.single v2 1 = Finsupp.single v1 1 + Finsupp.single v3 1 := by
      ext w; simp only [mon3, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; omega
    have hsub3 : mon3 v1 v2 v3 - Finsupp.single v3 1 = Finsupp.single v1 1 + Finsupp.single v2 1 := by
      ext w; simp only [mon3, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]; omega
    have hg1 : 1 <= (mon3 v1 v2 v3) v1 := by simp only [mon3, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    have hg2 : 1 <= (mon3 v1 v2 v3) v2 := by simp only [mon3, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    have hg3 : 1 <= (mon3 v1 v2 v3) v3 := by simp only [mon3, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    rw [ite_eq_left hg1, ite_eq_left hg2, ite_eq_left hg3, hsub1, hsub2, hsub3,
      coeff_pair_linToPoly_mul b c h23, coeff_pair_linToPoly_mul b c h13,
      coeff_pair_linToPoly_mul b c h12]
    ring
  . intro u _ hnot
    simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hnot
    have h0 : (mon3 v1 v2 v3) u = 0 := by
      simp [mon3,
        show Not (v1 = u) from fun h => hnot (Or.inl h.symm),
        show Not (v2 = u) from fun h => hnot (Or.inr (Or.inl h.symm)),
        show Not (v3 = u) from fun h => hnot (Or.inr (Or.inr h.symm))]
    rw [ite_eq_right (by omega)]

/-- Exact coefficient formula for a square-free degree-3 monomial `y^{v1} y^{v2} y^{v3}` in any
standard determinantal representation of a degree-3 homogeneous polynomial `f`. -/
theorem det_standard_deg3_coeff_mon3 {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    [DecidableEq sigma] {f : MvPolynomial sigma R} {n : Nat} (hf : f.IsHomogeneous 3)
    {rep : AffineDetRep R f n} (hstd : IsStandardDetRep rep)
    {v1 v2 v3 : sigma} (h12 : Ne v1 v2) (h13 : Ne v1 v3) (h23 : Ne v2 v3) :
    f.coeff (mon3 v1 v2 v3) =
      Finset.sum (Finset.univ.erase (Fin.mk 0 hstd.1)) (fun l : Fin n =>
        Finset.sum (Finset.univ.erase (Fin.mk 0 hstd.1)) (fun k : Fin n =>
          rep.linPart (Fin.mk 0 hstd.1, l) v1 * rep.linPart (l, k) v2 *
            rep.linPart (k, Fin.mk 0 hstd.1) v3 +
          rep.linPart (Fin.mk 0 hstd.1, l) v1 * rep.linPart (l, k) v3 *
            rep.linPart (k, Fin.mk 0 hstd.1) v2 +
          rep.linPart (Fin.mk 0 hstd.1, l) v2 * rep.linPart (l, k) v1 *
            rep.linPart (k, Fin.mk 0 hstd.1) v3 +
          rep.linPart (Fin.mk 0 hstd.1, l) v2 * rep.linPart (l, k) v3 *
            rep.linPart (k, Fin.mk 0 hstd.1) v1 +
          rep.linPart (Fin.mk 0 hstd.1, l) v3 * rep.linPart (l, k) v1 *
            rep.linPart (k, Fin.mk 0 hstd.1) v2 +
          rep.linPart (Fin.mk 0 hstd.1, l) v3 * rep.linPart (l, k) v2 *
            rep.linPart (k, Fin.mk 0 hstd.1) v1)) := by
  conv_lhs => rw [det_standard_deg3_eq_double_sum hf hstd]
  simp only [MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
    coeff_mon3_linToPoly_mul3 _ _ _ h12 h13 h23

/-- **Repaired Lemma 6.4:** If `f` is homogeneous of degree `3`, `rep` is a standard
`AffineDetRep R f n`, and the square-free monomial `y^{v1} y^{v2} y^{v3}` has nonzero coefficient
in `f`, then there exist `l != 0` and `k != 0` (possibly `l = k`) and a permutation `(a, b, c)` of
`(v1, v2, v3)` such that `rep.linPart (0, l) a != 0`, `rep.linPart (l, k) b != 0`, and
`rep.linPart (k, 0) c != 0`. -/
theorem lemma64_repaired {R : Type*} [CommRing R] {sigma : Type*} [Fintype sigma]
    [DecidableEq sigma] {f : MvPolynomial sigma R} {n : Nat} (hf : f.IsHomogeneous 3)
    {rep : AffineDetRep R f n} (hstd : IsStandardDetRep rep)
    {v1 v2 v3 : sigma} (h12 : Ne v1 v2) (h13 : Ne v1 v3) (h23 : Ne v2 v3)
    (hcoeff : Ne (f.coeff (mon3 v1 v2 v3)) 0) :
    Exists fun l : Fin n => Exists fun k : Fin n =>
      Ne l (Fin.mk 0 hstd.1) /\ Ne k (Fin.mk 0 hstd.1) /\
      Exists fun a : sigma => Exists fun b : sigma => Exists fun c : sigma =>
        ((a = v1 /\ b = v2 /\ c = v3) \/ (a = v1 /\ b = v3 /\ c = v2) \/
         (a = v2 /\ b = v1 /\ c = v3) \/ (a = v2 /\ b = v3 /\ c = v1) \/
         (a = v3 /\ b = v1 /\ c = v2) \/ (a = v3 /\ b = v2 /\ c = v1)) /\
        Ne (rep.linPart (Fin.mk 0 hstd.1, l) a) 0 /\
        Ne (rep.linPart (l, k) b) 0 /\
        Ne (rep.linPart (k, Fin.mk 0 hstd.1) c) 0 := by
  rw [det_standard_deg3_coeff_mon3 hf hstd h12 h13 h23] at hcoeff
  cases Finset.exists_ne_zero_of_sum_ne_zero hcoeff with
  | intro l hl =>
    cases Finset.exists_ne_zero_of_sum_ne_zero hl.2 with
    | intro k hk =>
      have hl0 := (Finset.mem_erase.mp hl.1).1
      have hk0 := (Finset.mem_erase.mp hk.1).1
      let z0 : Fin n := Fin.mk 0 hstd.1
      by_contra hnone
      apply hk.2
      have hzero : forall a b c : sigma,
          ((a = v1 /\ b = v2 /\ c = v3) \/ (a = v1 /\ b = v3 /\ c = v2) \/
           (a = v2 /\ b = v1 /\ c = v3) \/ (a = v2 /\ b = v3 /\ c = v1) \/
           (a = v3 /\ b = v1 /\ c = v2) \/ (a = v3 /\ b = v2 /\ c = v1)) ->
          rep.linPart (z0, l) a * rep.linPart (l, k) b * rep.linPart (k, z0) c = 0 := by
        intro a b c hperm; by_contra hne
        exact hnone (Exists.intro l (Exists.intro k (And.intro hl0 (And.intro hk0
          (Exists.intro a (Exists.intro b (Exists.intro c (And.intro hperm
            (And.intro (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
              (And.intro (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
                (right_ne_zero_of_mul hne)))))))))))
      rw [hzero v1 v2 v3 (Or.inl (And.intro rfl (And.intro rfl rfl))),
        hzero v1 v3 v2 (Or.inr (Or.inl (And.intro rfl (And.intro rfl rfl)))),
        hzero v2 v1 v3 (Or.inr (Or.inr (Or.inl (And.intro rfl (And.intro rfl rfl))))),
        hzero v2 v3 v1 (Or.inr (Or.inr (Or.inr (Or.inl (And.intro rfl (And.intro rfl rfl)))))),
        hzero v3 v1 v2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (And.intro rfl (And.intro rfl rfl))))))),
        hzero v3 v2 v1 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (And.intro rfl (And.intro rfl rfl)))))))]
      ring

/-- Unified `3 x 3` read-once rank-1 standard determinantal witness for `permOrDetPoly F 2 isDet`
(`det_2` when `isDet = true`, `perm_2` when `isDet = false`), showing `3 <= m` is sharp in
Theorem 2.9 and Lemma 6.1(II). -/
theorem permOrDet2_rankOne_regular_witness (F : Type*) [Field F] (isDet : Bool) :
    Exists fun rep : AffineDetRep F (permOrDetPoly F 2 isDet) 3 =>
      IsStandardDetRep rep /\ IsRegularDetRep rep /\ IsReadOnceDetRep rep /\
      IsRankKDetRep rep 1 := by
  let sgn : F := if isDet then (1 : F) else (-1 : F)
  let slot : Prod (Fin 2) (Fin 2) -> Prod (Fin 3) (Fin 3) := fun s =>
    if s.1.val = 0 then (if s.2.val = 0 then (0, 1) else (0, 2))
    else (if s.2.val = 0 then (2, 0) else (1, 0))
  let val : Prod (Fin 2) (Fin 2) -> F := fun s =>
    if s.1.val = 0 then (if s.2.val = 0 then (-1 : F) else sgn) else 1
  let lp : Prod (Fin 3) (Fin 3) -> Prod (Fin 2) (Fin 2) -> F := fun p s =>
    if p = slot s then val s else 0
  have hlin : forall i j : Fin 3,
      linToPoly (lp (i, j)) =
        if (i, j) = (0, 1) then - MvPolynomial.X ((0, 0) : Prod (Fin 2) (Fin 2))
        else if (i, j) = (0, 2) then MvPolynomial.C sgn * MvPolynomial.X (0, 1)
        else if (i, j) = (1, 0) then MvPolynomial.X (1, 1)
        else if (i, j) = (2, 0) then MvPolynomial.X (1, 0)
        else 0 := by
    intro i j
    unfold linToPoly
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have hs00 : slot (0, 0) = (0, 1) := rfl
    have hs01 : slot (0, 1) = (0, 2) := rfl
    have hs10 : slot (1, 0) = (2, 0) := rfl
    have hs11 : slot (1, 1) = (1, 0) := rfl
    have hv00 : val (0, 0) = -1 := rfl
    have hv01 : val (0, 1) = sgn := rfl
    have hv10 : val (1, 0) = 1 := rfl
    have hv11 : val (1, 1) = 1 := rfl
    dsimp only [lp]
    rw [hs00, hs01, hs10, hs11, hv00, hv01, hv10, hv11]
    by_cases h1 : (i, j) = (0, 1)
    . rw [h1]; simp
    . by_cases h2 : (i, j) = (0, 2)
      . rw [h2]; simp
      . by_cases h3 : (i, j) = (1, 0)
        . rw [h3]; simp
        . by_cases h4 : (i, j) = (2, 0)
          . rw [h4]; simp
          . simp [h1, h2, h3, h4]
  have hperm2 : permOrDetPoly F 2 isDet =
      MvPolynomial.X ((0, 0) : Prod (Fin 2) (Fin 2)) * MvPolynomial.X (1, 1) -
        MvPolynomial.C sgn * MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) := by
    cases isDet with
    | true =>
      simp only [permOrDetPoly, ite_true, detPoly, Matrix.det_fin_two, genericMatrix,
        Matrix.of_apply, sgn, map_one, one_mul]
    | false =>
      simp only [permOrDetPoly, Bool.false_eq_true, ite_false, permPoly, Matrix.permanent,
        genericMatrix, Matrix.of_apply, sgn, map_neg, map_one]
      have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
          Insert.insert (1 : Equiv.Perm (Fin 2)) (Singleton.singleton (Equiv.swap (0 : Fin 2) 1)) := by
        ext pi
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases h0 : pi 0 = 0
        . left; ext x
          by_cases hx : x.val = 0
          . rw [show x = 0 from Fin.ext hx, h0]; rfl
          . rw [show x = 1 from Fin.ext (by have := x.isLt; omega)]
            have hne : Ne (pi 1).val 0 := fun hz => by
              have := pi.injective ((Fin.ext hz).trans h0.symm); simp at this
            have := (pi 1).isLt; change (pi 1).val = 1; omega
        . right
          have hp0 : pi 0 = 1 := Fin.ext (by
            have := (pi 0).isLt; have : Ne (pi 0).val 0 := fun hz => h0 (Fin.ext hz); omega)
          ext x
          by_cases hx : x.val = 0
          . rw [show x = 0 from Fin.ext hx, hp0]; simp
          . rw [show x = 1 from Fin.ext (by have := x.isLt; omega)]
            have hne : Ne (pi 1).val 1 := fun hz => by
              have := pi.injective ((Fin.ext hz).trans hp0.symm); simp at this
            have := (pi 1).isLt; change (pi 1).val = (Equiv.swap (0 : Fin 2) 1 1).val; simp; omega
      rw [huniv, Finset.sum_insert (by
        intro hm; have h0 := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) (Finset.mem_singleton.mp hm)
        simp at h0), Finset.sum_singleton]
      simp [Fin.prod_univ_two]; ring
  let rep : AffineDetRep F (permOrDetPoly F 2 isDet) 3 := {
    constPart := diagZeroPrefix F 3 2
    linPart := lp
    det_eq := by
      let M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Prod (Fin 2) (Fin 2)) F) :=
        Matrix.of fun i j =>
          (if i = j /\ 1 <= i.val then (1 : MvPolynomial (Prod (Fin 2) (Fin 2)) F) else 0) +
          (if (i, j) = (0, 1) then - MvPolynomial.X ((0, 0) : Prod (Fin 2) (Fin 2))
           else if (i, j) = (0, 2) then MvPolynomial.C sgn * MvPolynomial.X (0, 1)
           else if (i, j) = (1, 0) then MvPolynomial.X (1, 1)
           else if (i, j) = (2, 0) then MvPolynomial.X (1, 0)
           else 0)
      have hmat :
          (Matrix.of fun i j =>
            MvPolynomial.C (diagZeroPrefix F 3 2 i j) +
              Finset.sum Finset.univ (fun s : Prod (Fin 2) (Fin 2) =>
                MvPolynomial.C (lp (i, j) s) * MvPolynomial.X s)) = M := by
        apply Matrix.ext; intro i j
        change MvPolynomial.C (diagZeroPrefix F 3 2 i j) + linToPoly (lp (i, j)) = M i j
        rw [hlin i j]
        simp only [M, Matrix.of_apply, diagZeroPrefix]
        congr 1
        by_cases hc : i = j /\ 1 <= i.val
        . rw [ite_eq_left hc, ite_eq_left hc, map_one]
        . rw [ite_eq_right hc, ite_eq_right hc, map_zero]
      rw [hmat, Matrix.det_fin_three, hperm2]
      dsimp only [M, Matrix.of_apply]
      have h02 : Not ((0 : Fin 3) = 2) := by decide
      have h20 : Not ((2 : Fin 3) = 0) := by decide
      have h12 : Not ((1 : Fin 3) = 2) := by decide
      have h21 : Not ((2 : Fin 3) = 1) := by decide
      have h1le0 : Not ((1 : Nat) <= 0) := by omega
      have h1le1 : (1 : Nat) <= 1 := le_refl 1
      have h1le2 : (1 : Nat) <= 2 := by omega
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        h02, h20, h12, h21, h1le0, h1le1, h1le2, and_false, and_true, ite_true, ite_false,
        Prod.mk.injEq, zero_ne_one, one_ne_zero, zero_add, add_zero]
      ring
  }
  have hstd : IsStandardDetRep rep := And.intro (by omega) rfl
  have hro : IsReadOnceDetRep rep := by
    intro s p q hp hq
    have hps : p = slot s := by by_contra h; exact hp (by simp [rep, lp, h])
    have hqs : q = slot s := by by_contra h; exact hq (by simp [rep, lp, h])
    exact hps.trans hqs.symm
  exact Exists.intro rep (And.intro hstd (And.intro (isRegularDetRep_of_isStandard hstd)
    (And.intro hro (isReadOnceDetRep_implies_isRankOne hro))))

/-- Sharp `3 x 3` witness for `detPoly F 2` also refuting Lemma 6.1(II) at `m = 2`. -/
theorem det2_rankOne_regular_witness (F : Type*) [Field F] :
    Exists fun rep : AffineDetRep F (detPoly F 2) 3 =>
      IsStandardDetRep rep /\ IsRegularDetRep rep /\ IsReadOnceDetRep rep /\
      IsRankKDetRep rep 1 /\
      Ne (Finset.sum (Finset.univ.erase (0 : Fin 3))
        (fun k : Fin 3 => repLinPolyMat rep 0 k * repLinPolyMat rep k 0)) 0 := by
  cases permOrDet2_rankOne_regular_witness F true with
  | intro rep hrep =>
    have hne_sum : Ne (Finset.sum (Finset.univ.erase (0 : Fin 3))
        (fun k : Fin 3 => repLinPolyMat rep 0 k * repLinPolyMat rep k 0)) 0 := by
      have h2 := det_standard_homogPart_two hrep.1.1 (repLinPolyMat rep)
        (fun i j => linToPoly_isHomogeneous (rep.linPart (i, j)))
        (lemma61_partI (le_refl 2) (permOrDetPoly_isHomogeneous F 2 true) hrep.1).1
      rw [rep_det_standard_eq hrep.1,
        MvPolynomial.homogeneousComponent_eq_self (permOrDetPoly_isHomogeneous F 2 true)] at h2
      intro hz
      have h0eq : Fin.mk 0 hrep.1.1 = (0 : Fin 3) := rfl
      rw [h0eq] at h2
      have h2' : permOrDetPoly F 2 true = 0 := h2.trans (by rw [hz, neg_zero])
      have hc := permOrDetPoly_coeff_permMonomial F true (1 : Equiv.Perm (Fin 2))
      rw [h2', AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      simp only [ite_true, map_one, Units.val_one, Int.cast_one] at hc
      exact zero_ne_one hc
    exact Exists.intro rep (And.intro hrep.1 (And.intro hrep.2.1 (And.intro hrep.2.2.1
      (And.intro hrep.2.2.2 hne_sum))))

/-- Sharp `3 x 3` read-once rank-1 standard determinantal witness for `permPoly F 2`. -/
theorem perm2_rankOne_regular_witness (F : Type*) [Field F] :
    Exists fun rep : AffineDetRep F (permPoly F 2) 3 =>
      IsStandardDetRep rep /\ IsRegularDetRep rep /\ IsReadOnceDetRep rep /\
      IsRankKDetRep rep 1 :=
  permOrDet2_rankOne_regular_witness F false

/-- Explicit `3 x 3` counterexample `B = [[0, x, -x], [y, 1 + z, 0], [y, 0, 1]]` refuting the
distinct-index requirement `k != l` in Lemma 6.4: `det(B) = x * y * z`, `Lambda` is standard,
Lemma 6.1(I)-(II) hold, yet every witness `(l, k)` has `l = k = 1` (1-indexed: `2`). -/
theorem lemma64_distinct_index_counterexample (F : Type*) [Field F] :
    Exists fun rep : AffineDetRep F
        (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2) 3 =>
      IsStandardDetRep rep /\
      (forall l k : Fin 3, Ne l 0 -> Ne k 0 -> Ne l k ->
        forall s : Fin 3, rep.linPart (l, k) s = 0) /\
      (Ne (rep.linPart (0, 1) 0) 0 /\ Ne (rep.linPart (1, 1) 2) 0 /\ Ne (rep.linPart (1, 0) 1) 0) := by
  let lp : Prod (Fin 3) (Fin 3) -> Fin 3 -> F := fun p s =>
    if p = (0, 1) /\ s = 0 then (1 : F)
    else if p = (0, 2) /\ s = 0 then (-1 : F)
    else if p = (1, 0) /\ s = 1 then 1
    else if p = (2, 0) /\ s = 1 then 1
    else if p = (1, 1) /\ s = 2 then 1
    else 0
  have hlin : forall i j : Fin 3,
      linToPoly (lp (i, j)) =
        if (i, j) = (0, 1) then MvPolynomial.X (0 : Fin 3)
        else if (i, j) = (0, 2) then - MvPolynomial.X (0 : Fin 3)
        else if (i, j) = (1, 0) then MvPolynomial.X (1 : Fin 3)
        else if (i, j) = (2, 0) then MvPolynomial.X (1 : Fin 3)
        else if (i, j) = (1, 1) then MvPolynomial.X (2 : Fin 3)
        else 0 := by
    intro i j; unfold linToPoly; rw [Fin.sum_univ_three]
    by_cases h1 : (i, j) = (0, 1)
    . rw [h1]; simp [lp]
    . by_cases h2 : (i, j) = (0, 2)
      . rw [h2]; simp [lp]
      . by_cases h3 : (i, j) = (1, 0)
        . rw [h3]; simp [lp]
        . by_cases h4 : (i, j) = (2, 0)
          . rw [h4]; simp [lp]
          . by_cases h5 : (i, j) = (1, 1)
            . rw [h5]; simp [lp]
            . simp [lp, h1, h2, h3, h4, h5]
  let rep : AffineDetRep F
      (MvPolynomial.X (0 : Fin 3) * MvPolynomial.X 1 * MvPolynomial.X 2) 3 := {
    constPart := diagZeroPrefix F 3 2
    linPart := lp
    det_eq := by
      let M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) F) :=
        Matrix.of fun i j =>
          (if i = j /\ 1 <= i.val then (1 : MvPolynomial (Fin 3) F) else 0) +
          (if (i, j) = (0, 1) then MvPolynomial.X (0 : Fin 3)
           else if (i, j) = (0, 2) then - MvPolynomial.X (0 : Fin 3)
           else if (i, j) = (1, 0) then MvPolynomial.X (1 : Fin 3)
           else if (i, j) = (2, 0) then MvPolynomial.X (1 : Fin 3)
           else if (i, j) = (1, 1) then MvPolynomial.X (2 : Fin 3)
           else 0)
      have hmat :
          (Matrix.of fun i j =>
            MvPolynomial.C (diagZeroPrefix F 3 2 i j) +
              Finset.sum Finset.univ (fun s : Fin 3 =>
                MvPolynomial.C (lp (i, j) s) * MvPolynomial.X s)) = M := by
        apply Matrix.ext; intro i j
        change MvPolynomial.C (diagZeroPrefix F 3 2 i j) + linToPoly (lp (i, j)) = M i j
        rw [hlin i j]
        simp only [M, Matrix.of_apply, diagZeroPrefix]
        congr 1
        by_cases hc : i = j /\ 1 <= i.val
        . rw [ite_eq_left hc, ite_eq_left hc, map_one]
        . rw [ite_eq_right hc, ite_eq_right hc, map_zero]
      rw [hmat, Matrix.det_fin_three]
      dsimp only [M, Matrix.of_apply]
      have h02 : Not ((0 : Fin 3) = 2) := by decide
      have h20 : Not ((2 : Fin 3) = 0) := by decide
      have h12 : Not ((1 : Fin 3) = 2) := by decide
      have h21 : Not ((2 : Fin 3) = 1) := by decide
      have h1le0 : Not ((1 : Nat) <= 0) := by omega
      have h1le1 : (1 : Nat) <= 1 := le_refl 1
      have h1le2 : (1 : Nat) <= 2 := by omega
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        h02, h20, h12, h21, h1le0, h1le1, h1le2, and_false, and_true, ite_true, ite_false,
        Prod.mk.injEq, zero_ne_one, one_ne_zero, zero_add, add_zero]
      ring
  }
  refine Exists.intro rep (And.intro (And.intro (by omega) rfl) (And.intro ?_ ?_))
  . intro l k hl hk hlk s
    change lp (l, k) s = 0
    have hn01 : Not ((l, k) = (0, 1)) := fun h => hl (congrArg Prod.fst h)
    have hn02 : Not ((l, k) = (0, 2)) := fun h => hl (congrArg Prod.fst h)
    have hn10 : Not ((l, k) = (1, 0)) := fun h => hk (congrArg Prod.snd h)
    have hn20 : Not ((l, k) = (2, 0)) := fun h => hk (congrArg Prod.snd h)
    have hn11 : Not ((l, k) = (1, 1)) := fun h =>
      hlk ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
    simp [lp, hn01, hn02, hn10, hn20, hn11]
  . simp [rep, lp]

/-- Reusable row-0 vanishing lemma combining Lemma 6.1(I)-(II) and rank-1:
if `rep` is standard and rank-1 for a degree-`m >= 3` homogeneous polynomial `f`, `k0 != 0`,
`X^s_{k0, 0} != 0`, and for every `k` outside `{0, k0}` either `X^s_{k, 0} = 0` or `A_{0, k} = 0`,
then `A_{0, k0} = 0` (`forall t, X^t_{0, k0} = 0`). -/
theorem row0_entry_zero_of_col0_pivot_and_rankOne {F : Type*} [Field F] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma] {f : MvPolynomial sigma F} {m n : Nat}
    (hm : 3 <= m) (hf : f.IsHomogeneous m) {rep : AffineDetRep F f n}
    (hstd : IsStandardDetRep rep) (hrk : IsRankKDetRep rep 1)
    {s : sigma} {k0 : Fin n} (hk0 : Ne k0 (Fin.mk 0 hstd.1))
    (hpivot : Ne (rep.linPart (k0, Fin.mk 0 hstd.1) s) 0)
    (hother : forall k : Fin n, Ne k (Fin.mk 0 hstd.1) -> Ne k k0 ->
      rep.linPart (k, Fin.mk 0 hstd.1) s = 0 \/
        forall t : sigma, rep.linPart (Fin.mk 0 hstd.1, k) t = 0) :
    forall t : sigma, rep.linPart (Fin.mk 0 hstd.1, k0) t = 0 := by
  let z0 : Fin n := Fin.mk 0 hstd.1
  have h00 : rep.linPart (z0, z0) s = 0 := (lemma61_partI (by omega) hf hstd).2 s
  have hs_row0 : forall j : Fin n, rep.linPart (z0, j) s = 0 := fun j =>
    rank_le_one_row_zero_of_entry_zero (hrk s) (r1 := k0) (r2 := z0) (c1 := z0) hpivot h00 j
  intro t
  by_cases hts : t = s
  . subst hts; exact hs_row0 k0
  . have hcoeff := congrArg (fun p : MvPolynomial sigma F =>
      p.coeff (Finsupp.single s 1 + Finsupp.single t 1)) (lemma61_partII hm hf hstd)
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hcoeff
    simp only [repLinPolyMat, Matrix.of_apply] at hcoeff
    rw [Finset.sum_congr rfl fun k _ => coeff_pair_linToPoly_mul _ _ (Ne.symm hts)] at hcoeff
    rw [Finset.sum_eq_single k0] at hcoeff
    . rw [hs_row0 k0, zero_mul, zero_add] at hcoeff
      exact (mul_eq_zero.mp hcoeff).resolve_right hpivot
    . intro k hk hk_ne
      rw [hs_row0 k, zero_mul, zero_add]
      cases hother k (Finset.mem_erase.mp hk).1 hk_ne with
      | inl hz => rw [hz, mul_zero]
      | inr hz => rw [hz t, zero_mul]
    . intro hm'; exact False.elim (hm' (Finset.mem_erase.mpr (And.intro hk0 (Finset.mem_univ k0))))

/-- Dual column-0 vanishing lemma via `transposeDetRep`:
if `rep` is standard and rank-1 for a degree-`m >= 3` homogeneous polynomial `f`, `l0 != 0`,
`X^s_{0, l0} != 0`, and for every `l` outside `{0, l0}` either `X^s_{0, l} = 0` or `A_{l, 0} = 0`,
then `A_{l0, 0} = 0` (`forall t, X^t_{l0, 0} = 0`). -/
theorem col0_entry_zero_of_row0_pivot_and_rankOne {F : Type*} [Field F] {sigma : Type*}
    [Fintype sigma] [DecidableEq sigma] {f : MvPolynomial sigma F} {m n : Nat}
    (hm : 3 <= m) (hf : f.IsHomogeneous m) {rep : AffineDetRep F f n}
    (hstd : IsStandardDetRep rep) (hrk : IsRankKDetRep rep 1)
    {s : sigma} {l0 : Fin n} (hl0 : Ne l0 (Fin.mk 0 hstd.1))
    (hpivot : Ne (rep.linPart (Fin.mk 0 hstd.1, l0) s) 0)
    (hother : forall l : Fin n, Ne l (Fin.mk 0 hstd.1) -> Ne l l0 ->
      rep.linPart (Fin.mk 0 hstd.1, l) s = 0 \/
        forall t : sigma, rep.linPart (l, Fin.mk 0 hstd.1) t = 0) :
    forall t : sigma, rep.linPart (l0, Fin.mk 0 hstd.1) t = 0 := by
  have ht := transposeDetRep_preserves hstd hrk
  exact row0_entry_zero_of_col0_pivot_and_rankOne hm hf ht.1 ht.2 hl0 hpivot hother

end DegreeExpansionAndLemmas61_64

end PNP.IkenmeyerL16RankOneDetBaseCore
