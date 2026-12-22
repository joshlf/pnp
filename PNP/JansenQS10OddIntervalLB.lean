/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.JansenQS10OABPCore
import PNP.JansenQS10OABPRankAndDecomp

/-!
# Odd-Interval Full-Rank Polynomials and Universal Read Lower Bound for Ordered ABPs

This module formalizes the odd-interval full-rank construction and universal read lower bound from
Section 6.1 and Appendix A of Maurice Jansen, Youming Qiao, and Jayalal Sarma M.N., *"Bounding the
Width of Ordered Algebraic Branching Programs"* (FSTTCS 2010, LIPIcs Vol. 8, pp. 296-307; full
version arXiv:1002.1496v1) completely self-contained (zero external black-box assumptions) over
every field `F`, including characteristic `2`:

1. **Block Determinant Algebra and Leading-Variable Minor Monotonicity (`Section 1`):**
   - Proves equivalence reindexing invariance (`det_submatrix_equiv_ne_zero`), Kronecker product
     non-vanishing over integral domains (`det_kroneckerProd_ne_zero`), and leading-degree
     determinant extraction (`det_add_smul_ne_zero`) over any commutative polynomial ring.
   - Defines variable-indexed block partial-derivative matrices `blockPDMat` with disjoint-block
     Kronecker factorization (`blockPDMat_mul_disjoint_det_ne_zero`).
2. **Inline Even + Odd Full-Rank Interval Polynomials and Universal Read Lower Bound (`Section 2`,
   Theorem 1, Appendix A Claim 3, Theorem 5):**
   - Proves a discrete intermediate value theorem for balanced signed walks
     (`even_balanced_walk_split`) covering both even-length intervals and odd-length punctured
     intervals `[i, j] \ {k}` uniformly (including `k = i + 1`).
   - Constructs the recursive family `intervalPoly F N len i` for BOTH even and odd interval lengths
     over `R = MvPolynomial (WIdx N) F`, proves full determinant non-vanishing directly inside `R`
     (`intervalPoly_full_rank_det_ne_zero`), lifts via `algebraMap R (FractionRing R)` to exact
     rank `2 ^ n` (**Theorem 1** and **Appendix A Claim 3**), and derives the universal `2 ^ n`
     read lower bound across all variable orders over both `FractionRing R` and `F[X, W]`
     (**Theorem 5** and **Corollary 3**).
-/

set_option autoImplicit false

namespace PNP.JansenQS10OddIntervalAndPermDetLB

open PNP.JansenQS10OABPCore

/-! ## Section 1: Block Determinant Algebra and Leading-Variable Minor Extraction -/

section BlockDetAlgebra

/-- Reindexing rows and columns of a square matrix by equivalences preserves nonzero determinant. -/
theorem det_submatrix_equiv_ne_zero {R : Type*} [CommRing R] {alpha beta : Type*}
    [Fintype alpha] [DecidableEq alpha] [Fintype beta] [DecidableEq beta]
    (M : Matrix alpha alpha R) (e1 e2 : Equiv beta alpha) :
    Ne (M.submatrix e1 e2).det 0 <-> Ne M.det 0 := by
  have hsub : M.submatrix e1 e2 = (M.submatrix e1 e1).submatrix id (e2.trans e1.symm) := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [hsub, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e2.trans e1.symm)) with h1 | hm1
  . rw [h1]; simp
  . rw [hm1]; simp

/-- Over an integral domain `R`, the Kronecker product of two square matrices with nonzero
determinant has nonzero determinant. -/
theorem det_kroneckerProd_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {alpha beta : Type*} [Fintype alpha] [DecidableEq alpha] [Fintype beta] [DecidableEq beta]
    (A : Matrix alpha alpha R) (B : Matrix beta beta R)
    (hA : Ne A.det 0) (hB : Ne B.det 0) :
    Ne (kroneckerProd A B).det 0 := by
  let K := FractionRing R
  let j : RingHom R K := algebraMap R K
  have hj : Function.Injective j := IsFractionRing.injective R K
  have hAj : Ne (j.mapMatrix A).det 0 := by
    rw [<- RingHom.map_det]
    intro h0; exact hA (hj (by rw [h0, map_zero]))
  have hBj : Ne (j.mapMatrix B).det 0 := by
    rw [<- RingHom.map_det]
    intro h0; exact hB (hj (by rw [h0, map_zero]))
  have huA : IsUnit (j.mapMatrix A) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hAj)
  have huB : IsUnit (j.mapMatrix B) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hBj)
  have hmapK : j.mapMatrix (kroneckerProd A B) = kroneckerProd (j.mapMatrix A) (j.mapMatrix B) := by
    ext p q
    simp [kroneckerProd, RingHom.mapMatrix_apply, Matrix.map_apply, map_mul]
  have huMap : IsUnit (j.mapMatrix (kroneckerProd A B)) := by
    rw [hmapK]; exact isUnit_kroneckerProd huA huB
  have hdetK : Ne (j.mapMatrix (kroneckerProd A B)).det 0 :=
    IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp huMap)
  intro h0
  exact hdetK (by rw [<- RingHom.map_det, h0, map_zero])

/-- If a matrix mapped along a ring homomorphism has nonzero determinant, the original matrix has
nonzero determinant. -/
theorem det_ne_zero_of_map_det_ne_zero {R S : Type*} [CommRing R] [CommRing S]
    {alpha : Type*} [Fintype alpha] [DecidableEq alpha]
    (phi : RingHom R S) (M : Matrix alpha alpha R)
    (h : Ne (phi.mapMatrix M).det 0) : Ne M.det 0 := by
  intro h0
  exact h (by rw [<- RingHom.map_det, h0, map_zero])

/-- Degree bound and top coefficient for a finite product of affine-linear polynomials
`C (c0 i) + X * C (c1 i)` over any commutative ring `R`. -/
theorem poly_prod_linear_coeff {R : Type*} [CommRing R] {iota : Type*} [DecidableEq iota]
    (c0 c1 : iota -> R) (s : Finset iota) :
    (forall d : Nat, s.card < d ->
      (Finset.prod s (fun i => Polynomial.C (c0 i) + Polynomial.X * Polynomial.C (c1 i))).coeff d =
        0) /\
    (Finset.prod s (fun i => Polynomial.C (c0 i) + Polynomial.X * Polynomial.C (c1 i))).coeff s.card =
      Finset.prod s c1 := by
  induction s using Finset.induction_on with
  | empty =>
      constructor
      . intro d hd
        simp only [Finset.card_empty] at hd
        simp only [Finset.prod_empty, Polynomial.coeff_one]
        have hne : Ne d 0 := by omega
        simp [hne]
      . simp
  | insert a t ha ih =>
      have hmul : forall (g : Polynomial R) (d : Nat),
          ((Polynomial.C (c0 a) + Polynomial.X * Polynomial.C (c1 a)) * g).coeff (d + 1) =
            c0 a * g.coeff (d + 1) + c1 a * g.coeff d := by
        intro g d
        rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, mul_assoc,
          Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
      constructor
      . intro d hd
        cases d with
        | zero => omega
        | succ d' =>
            rw [hmul, ih.1 (d' + 1) (by omega), ih.1 d' (by omega)]
            ring
      . rw [hmul, ih.1 (t.card + 1) (Nat.lt_succ_self t.card), ih.2]
        ring

/-- Leading-degree determinant extraction: if `phi : RingHom R (Polynomial R)` fixes entries of
`A0` and `A1` as constant polynomials and sends `w` to `Polynomial.X`, then the degree-`card alpha`
coefficient of `(phi.mapMatrix (A0 + w * A1)).det` equals `A1.det`. -/
theorem coeff_det_add_smul_eq {R : Type*} [CommRing R] {alpha : Type*}
    [Fintype alpha] [DecidableEq alpha]
    (phi : RingHom R (Polynomial R)) (w : R) (hw : phi w = Polynomial.X)
    (A0 A1 : Matrix alpha alpha R)
    (hA0 : forall i j, phi (A0 i j) = Polynomial.C (A0 i j))
    (hA1 : forall i j, phi (A1 i j) = Polynomial.C (A1 i j)) :
    ((phi.mapMatrix (A0 + HSMul.hSMul w A1)).det).coeff (Fintype.card alpha) = A1.det := by
  rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro sigma _
  have hentry : forall i : alpha,
      phi.mapMatrix (A0 + HSMul.hSMul w A1) (sigma i) i =
        Polynomial.C (A0 (sigma i) i) + Polynomial.X * Polynomial.C (A1 (sigma i) i) := by
    intro i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, map_add, map_mul, hA0, hA1, hw]
  have hprod : Finset.prod (Finset.univ : Finset alpha)
      (fun i => phi.mapMatrix (A0 + HSMul.hSMul w A1) (sigma i) i) =
      Finset.prod Finset.univ
        (fun i => Polynomial.C (A0 (sigma i) i) + Polynomial.X * Polynomial.C (A1 (sigma i) i)) :=
    Finset.prod_congr rfl (fun i _ => hentry i)
  rw [hprod]
  have htop := (poly_prod_linear_coeff (fun i => A0 (sigma i) i) (fun i => A1 (sigma i) i)
    (Finset.univ : Finset alpha)).2
  rw [Finset.card_univ] at htop
  rcases Int.units_eq_one_or (Equiv.Perm.sign sigma) with h1 | hm1
  . rw [h1, one_smul, one_smul, htop]
  . rw [hm1, Units.neg_smul, one_smul, Units.neg_smul, one_smul, Polynomial.coeff_neg, htop]

/-- Leading-variable minor non-vanishing: under the hypotheses of `coeff_det_add_smul_eq`,
`A1.det != 0` implies `(A0 + w * A1).det != 0`. -/
theorem det_add_smul_ne_zero {R : Type*} [CommRing R] {alpha : Type*}
    [Fintype alpha] [DecidableEq alpha]
    (phi : RingHom R (Polynomial R)) (w : R) (hw : phi w = Polynomial.X)
    (A0 A1 : Matrix alpha alpha R)
    (hA0 : forall i j, phi (A0 i j) = Polynomial.C (A0 i j))
    (hA1 : forall i j, phi (A1 i j) = Polynomial.C (A1 i j))
    (hdet : Ne A1.det 0) :
    Ne (A0 + HSMul.hSMul w A1).det 0 := by
  apply det_ne_zero_of_map_det_ne_zero phi
  intro h0
  exact hdet (by rw [<- coeff_det_add_smul_eq phi w hw A0 A1 hA0 hA1, h0, Polynomial.coeff_zero])

/-- Predicate asserting that every monomial in `r : MvPolynomial W F` uses only variables
satisfying `Q : W -> Prop`. -/
def DependsOnlyOnW {F W : Type*} [CommSemiring F] (Q : W -> Prop)
    (r : MvPolynomial W F) : Prop :=
  forall d : Finsupp W Nat, Ne (r.coeff d) 0 -> forall u : W, Ne (d u) 0 -> Q u

/-- `0` depends only on any weight predicate `Q`. -/
theorem dependsOnlyOnW_zero {F W : Type*} [CommSemiring F] (Q : W -> Prop) :
    DependsOnlyOnW Q (0 : MvPolynomial W F) := by
  intro d hd
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hd
  exact False.elim (hd rfl)

/-- Every scalar constant `C c` depends only on any weight predicate `Q`. -/
theorem dependsOnlyOnW_C {F W : Type*} [CommSemiring F] [DecidableEq W] (Q : W -> Prop) (c : F) :
    DependsOnlyOnW Q (MvPolynomial.C c : MvPolynomial W F) := by
  intro d hd u hu
  rw [MvPolynomial.coeff_C] at hd
  by_cases h0 : d = 0
  . subst h0; exact False.elim (hu rfl)
  . have h0' : Ne (0 : Finsupp W Nat) d := fun h => h0 h.symm
    exact False.elim (hd (by simp [h0']))

/-- `1` depends only on any weight predicate `Q`. -/
theorem dependsOnlyOnW_one {F W : Type*} [CommSemiring F] [DecidableEq W] (Q : W -> Prop) :
    DependsOnlyOnW Q (1 : MvPolynomial W F) := by
  rw [<- map_one MvPolynomial.C]
  exact dependsOnlyOnW_C Q 1

/-- `X w` depends only on `Q` whenever `Q w` holds. -/
theorem dependsOnlyOnW_X {F W : Type*} [CommSemiring F] [DecidableEq W] {Q : W -> Prop}
    {w : W} (hw : Q w) : DependsOnlyOnW Q (MvPolynomial.X w : MvPolynomial W F) := by
  intro d hd u hu
  rw [MvPolynomial.coeff_X] at hd
  by_cases hdeq : Finsupp.single w 1 = d
  . rw [<- hdeq, Finsupp.single_apply] at hu
    by_cases hwu : w = u
    . subst hwu; exact hw
    . exact False.elim (hu (by simp [hwu]))
  . exact False.elim (hd (by simp [hdeq]))

/-- `DependsOnlyOnW Q` is closed under addition. -/
theorem dependsOnlyOnW_add {F W : Type*} [CommSemiring F] {Q : W -> Prop}
    {r s : MvPolynomial W F} (hr : DependsOnlyOnW Q r) (hs : DependsOnlyOnW Q s) :
    DependsOnlyOnW Q (r + s) := by
  intro d hd u hu
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
  by_cases hrc : r.coeff d = 0
  . exact hs d (fun hs0 => hd (by simp [hrc, hs0])) u hu
  . exact hr d hrc u hu

/-- `DependsOnlyOnW Q` is closed under multiplication. -/
theorem dependsOnlyOnW_mul {F W : Type*} [CommSemiring F] [DecidableEq W] {Q : W -> Prop}
    {r s : MvPolynomial W F} (hr : DependsOnlyOnW Q r) (hs : DependsOnlyOnW Q s) :
    DependsOnlyOnW Q (r * s) := by
  intro d hd u hu
  rw [MvPolynomial.coeff_mul] at hd
  have hex : exists pair : Prod (Finsupp W Nat) (Finsupp W Nat),
      Membership.mem (Finset.antidiagonal d) pair /\ Ne (r.coeff pair.1 * s.coeff pair.2) 0 := by
    by_cases hall : forall pair, Membership.mem (Finset.antidiagonal d) pair ->
        r.coeff pair.1 * s.coeff pair.2 = 0
    . exact False.elim (hd (Finset.sum_eq_zero hall))
    . cases Classical.not_forall.mp hall with
      | intro pair hp => exact Exists.intro pair (Classical.not_imp.mp hp)
  cases hex with
  | intro pair hpair =>
      have hadd : pair.1 + pair.2 = d := Finset.mem_antidiagonal.mp hpair.1
      have hr1 : Ne (r.coeff pair.1) 0 := fun h => hpair.2 (by simp [h])
      have hs2 : Ne (s.coeff pair.2) 0 := fun h => hpair.2 (by simp [h])
      have hsum : pair.1 u + pair.2 u = d u := by rw [<- hadd]; rfl
      by_cases hu1 : pair.1 u = 0
      . exact hs pair.2 hs2 u (by omega)
      . exact hr pair.1 hr1 u hu1

/-- `DependsOnlyOnW Q` is closed under `Finset.sum`. -/
theorem dependsOnlyOnW_finset_sum {iota F W : Type*} [CommSemiring F] {Q : W -> Prop}
    (s : Finset iota) (f : iota -> MvPolynomial W F)
    (hf : forall i, Membership.mem s i -> DependsOnlyOnW Q (f i)) :
    DependsOnlyOnW Q (Finset.sum s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact dependsOnlyOnW_zero Q
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact dependsOnlyOnW_add (hf a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Monotonicity of `DependsOnlyOnW`. -/
theorem dependsOnlyOnW_mono {F W : Type*} [CommSemiring F] {Q1 Q2 : W -> Prop}
    {r : MvPolynomial W F} (h : forall w, Q1 w -> Q2 w) (hr : DependsOnlyOnW Q1 r) :
    DependsOnlyOnW Q2 r := fun d hd u hu => h u (hr d hd u hu)

/-- Natural-number scalar multiplication preserves `DependsOnlyOnW`. -/
theorem dependsOnlyOnW_mul_natCast {F W : Type*} [CommSemiring F] [DecidableEq W] {Q : W -> Prop}
    {r : MvPolynomial W F} (hr : DependsOnlyOnW Q r) (k : Nat) :
    DependsOnlyOnW Q (r * ((k : MvPolynomial W F) + 1)) := by
  have hk : ((k : MvPolynomial W F) + 1) = MvPolynomial.C ((k : F) + 1) := by
    rw [map_add, map_natCast, map_one]
  rw [hk]
  exact dependsOnlyOnW_mul hr (dependsOnlyOnW_C Q _)

/-- Homomorphism splitting off one weight variable `w : W` as the univariate indeterminate
`Polynomial.X` while keeping every other weight variable as a constant polynomial. -/
noncomputable def splitVarHom (F : Type*) [CommSemiring F] {W : Type*} [DecidableEq W]
    (w : W) : RingHom (MvPolynomial W F) (Polynomial (MvPolynomial W F)) :=
  (MvPolynomial.aeval (R := F) (fun u : W =>
    if u = w then (Polynomial.X : Polynomial (MvPolynomial W F))
    else Polynomial.C (MvPolynomial.X u))).toRingHom

/-- `splitVarHom F w` sends `MvPolynomial.X w` to `Polynomial.X`. -/
theorem splitVarHom_X_self (F : Type*) [CommSemiring F] {W : Type*} [DecidableEq W] (w : W) :
    splitVarHom F w (MvPolynomial.X w) = Polynomial.X := by
  simp [splitVarHom]

/-- `splitVarHom F w` sends any polynomial independent of `w` to its constant polynomial. -/
theorem splitVarHom_apply_of_not_dep (F : Type*) [CommSemiring F] {W : Type*} [DecidableEq W]
    (w : W) {r : MvPolynomial W F} (hr : DependsOnlyOnW (fun u => Ne u w) r) :
    splitVarHom F w r = Polynomial.C r := by
  conv_rhs => rw [r.as_sum]
  conv_lhs => rw [r.as_sum]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdnz : Ne (r.coeff d) 0 := Finsupp.mem_support_iff.mp hd
  rw [MvPolynomial.monomial_eq, map_mul, map_mul]
  have hC : splitVarHom F w (MvPolynomial.C (r.coeff d)) =
      Polynomial.C (MvPolynomial.C (r.coeff d)) := by
    change MvPolynomial.aeval (R := F) _ (MvPolynomial.C (r.coeff d)) = _
    rw [MvPolynomial.aeval_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  rw [hC, map_finsuppProd, map_finsuppProd, Finsupp.prod, Finsupp.prod]
  congr 1
  apply Finset.prod_congr rfl
  intro u hu
  have hne : Ne u w := hr d hdnz u (Finsupp.mem_support_iff.mp hu)
  rw [map_pow, map_pow]
  congr 1
  simp [splitVarHom, hne]

/-- Ring endomorphism of `MvPolynomial W F` zeroing all weight variables satisfying `kill : W -> Bool`
and fixing all others. -/
noncomputable def zeroWHom (F : Type*) [CommSemiring F] {W : Type*} (kill : W -> Bool) :
    RingHom (MvPolynomial W F) (MvPolynomial W F) :=
  (MvPolynomial.aeval (R := F) (fun u : W =>
    if kill u then (0 : MvPolynomial W F) else MvPolynomial.X u)).toRingHom

/-- `zeroWHom F kill` zeroes any `X w` with `kill w = true`. -/
theorem zeroWHom_X_true (F : Type*) [CommSemiring F] {W : Type*} (kill : W -> Bool)
    {w : W} (hw : kill w = true) : zeroWHom F kill (MvPolynomial.X w) = 0 := by
  simp [zeroWHom, hw]

/-- `zeroWHom F kill` fixes every weight polynomial that does not depend on any killed variable. -/
theorem zeroWHom_apply_of_not_killed (F : Type*) [CommSemiring F] {W : Type*} (kill : W -> Bool)
    {r : MvPolynomial W F} (hr : DependsOnlyOnW (fun u => kill u = false) r) :
    zeroWHom F kill r = r := by
  conv_lhs => rw [r.as_sum, map_sum]
  conv_rhs => rw [r.as_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hdnz : Ne (r.coeff d) 0 := Finsupp.mem_support_iff.mp hd
  rw [MvPolynomial.monomial_eq, map_mul]
  have hC : zeroWHom F kill (MvPolynomial.C (r.coeff d)) = MvPolynomial.C (r.coeff d) := by
    simp [zeroWHom, MvPolynomial.algebraMap_eq]
  rw [hC, map_finsuppProd, Finsupp.prod, Finsupp.prod]
  congr 1
  apply Finset.prod_congr rfl
  intro u hu
  have hkf : kill u = false := hr d hdnz u (Finsupp.mem_support_iff.mp hu)
  rw [map_pow]
  simp [zeroWHom, hkf]

/-- Weight-variable support predicate lifted to polynomials in `X` with coefficients in `F[W]`. -/
def PolyDependsOnlyOnW {F W : Type*} [CommSemiring F] {N : Nat} (Q : W -> Prop)
    (p : MvPolynomial (Fin N) (MvPolynomial W F)) : Prop :=
  forall d : Finsupp (Fin N) Nat, DependsOnlyOnW Q (p.coeff d)

/-- `0` satisfies `PolyDependsOnlyOnW Q`. -/
theorem polyDependsOnlyOnW_zero {F W : Type*} [CommSemiring F] {N : Nat} (Q : W -> Prop) :
    PolyDependsOnlyOnW Q (0 : MvPolynomial (Fin N) (MvPolynomial W F)) := fun _ => by
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  exact dependsOnlyOnW_zero Q

/-- `1` satisfies `PolyDependsOnlyOnW Q`. -/
theorem polyDependsOnlyOnW_one {F W : Type*} [CommSemiring F] [DecidableEq W] {N : Nat}
    (Q : W -> Prop) :
    PolyDependsOnlyOnW Q (1 : MvPolynomial (Fin N) (MvPolynomial W F)) := fun d => by
  rw [MvPolynomial.coeff_one]
  by_cases h0 : 0 = d
  . simp [h0, dependsOnlyOnW_one]
  . simp [h0, dependsOnlyOnW_zero]

/-- `X v` satisfies `PolyDependsOnlyOnW Q`. -/
theorem polyDependsOnlyOnW_X {F W : Type*} [CommSemiring F] [DecidableEq W] {N : Nat}
    (Q : W -> Prop) (v : Fin N) :
    PolyDependsOnlyOnW Q (MvPolynomial.X v : MvPolynomial (Fin N) (MvPolynomial W F)) := fun d => by
  rw [MvPolynomial.coeff_X]
  by_cases h0 : Finsupp.single v 1 = d
  . simp [h0, dependsOnlyOnW_one]
  . simp [h0, dependsOnlyOnW_zero]

/-- `C r` satisfies `PolyDependsOnlyOnW Q` whenever `r` satisfies `DependsOnlyOnW Q`. -/
theorem polyDependsOnlyOnW_C {F W : Type*} [CommSemiring F] {N : Nat} {Q : W -> Prop}
    {r : MvPolynomial W F} (hr : DependsOnlyOnW Q r) :
    PolyDependsOnlyOnW Q (MvPolynomial.C r : MvPolynomial (Fin N) (MvPolynomial W F)) := fun d => by
  rw [MvPolynomial.coeff_C]
  by_cases h0 : 0 = d
  . simp [h0, hr]
  . simp [h0, dependsOnlyOnW_zero]

/-- `PolyDependsOnlyOnW Q` is closed under addition. -/
theorem polyDependsOnlyOnW_add {F W : Type*} [CommSemiring F] {N : Nat} {Q : W -> Prop}
    {p q : MvPolynomial (Fin N) (MvPolynomial W F)}
    (hp : PolyDependsOnlyOnW Q p) (hq : PolyDependsOnlyOnW Q q) :
    PolyDependsOnlyOnW Q (p + q) := fun d => by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact dependsOnlyOnW_add (hp d) (hq d)

/-- `PolyDependsOnlyOnW Q` is closed under multiplication. -/
theorem polyDependsOnlyOnW_mul {F W : Type*} [CommSemiring F] [DecidableEq W] {N : Nat}
    {Q : W -> Prop} {p q : MvPolynomial (Fin N) (MvPolynomial W F)}
    (hp : PolyDependsOnlyOnW Q p) (hq : PolyDependsOnlyOnW Q q) :
    PolyDependsOnlyOnW Q (p * q) := fun d => by
  rw [MvPolynomial.coeff_mul]
  exact dependsOnlyOnW_finset_sum _ _ (fun pair _ => dependsOnlyOnW_mul (hp pair.1) (hq pair.2))

/-- `PolyDependsOnlyOnW Q` is closed under `Finset.sum`. -/
theorem polyDependsOnlyOnW_finset_sum {iota F W : Type*} [CommSemiring F] {N : Nat}
    {Q : W -> Prop} (s : Finset iota) (f : iota -> MvPolynomial (Fin N) (MvPolynomial W F))
    (hf : forall i, Membership.mem s i -> PolyDependsOnlyOnW Q (f i)) :
    PolyDependsOnlyOnW Q (Finset.sum s f) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact polyDependsOnlyOnW_zero Q
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact polyDependsOnlyOnW_add (hf a (Finset.mem_insert_self a t))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Monotonicity of `PolyDependsOnlyOnW`. -/
theorem polyDependsOnlyOnW_mono {F W : Type*} [CommSemiring F] {N : Nat} {Q1 Q2 : W -> Prop}
    {p : MvPolynomial (Fin N) (MvPolynomial W F)} (h : forall w, Q1 w -> Q2 w)
    (hp : PolyDependsOnlyOnW Q1 p) : PolyDependsOnlyOnW Q2 p :=
  fun d => dependsOnlyOnW_mono h (hp d)

/-- Partial differentiation with respect to an `X`-variable preserves `PolyDependsOnlyOnW`. -/
theorem polyDependsOnlyOnW_pderiv {F W : Type*} [CommSemiring F] [DecidableEq W] {N : Nat}
    {Q : W -> Prop} (k : Fin N) {p : MvPolynomial (Fin N) (MvPolynomial W F)}
    (hp : PolyDependsOnlyOnW Q p) :
    PolyDependsOnlyOnW Q (MvPolynomial.pderiv k p) := fun d => by
  rw [MvPolynomial.coeff_pderiv]
  exact dependsOnlyOnW_mul_natCast (hp (d + Finsupp.single k 1)) (d k)

/-- Partial differentiation with respect to `k` preserves `DependsOnlyOn P`. -/
theorem dependsOnlyOn_pderiv {R : Type*} [CommSemiring R] {N : Nat} {P : Fin N -> Prop}
    (k : Fin N) {p : MvPolynomial (Fin N) R} (hp : DependsOnlyOn P p) :
    DependsOnlyOn P (MvPolynomial.pderiv k p) := by
  intro d hd v hv
  rw [MvPolynomial.coeff_pderiv] at hd
  have hc : Ne (p.coeff (d + Finsupp.single k 1)) 0 := fun h0 => hd (by simp [h0])
  have hdv : Ne ((d + Finsupp.single k 1 : Finsupp (Fin N) Nat) v) 0 := by
    rw [Finsupp.add_apply]
    omega
  exact hp (d + Finsupp.single k 1) hc v hdv

/-- `MvPolynomial.map f` commutes with `MvPolynomial.pderiv k`. -/
theorem map_pderiv_comm {R S : Type*} [CommSemiring R] [CommSemiring S] {N : Nat}
    (f : RingHom R S) (k : Fin N) (p : MvPolynomial (Fin N) R) :
    MvPolynomial.map f (MvPolynomial.pderiv k p) = MvPolynomial.pderiv k (MvPolynomial.map f p) := by
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    MvPolynomial.coeff_map, map_mul, map_add f, map_natCast, map_one]

/-- `MvPolynomial.map (zeroWHom F kill)` fixes any polynomial independent of killed `W`-variables. -/
theorem map_zeroWHom_of_not_killed {F W : Type*} [CommSemiring F] {N : Nat} (kill : W -> Bool)
    {p : MvPolynomial (Fin N) (MvPolynomial W F)}
    (hp : PolyDependsOnlyOnW (fun u => kill u = false) p) :
    MvPolynomial.map (zeroWHom F kill) p = p := by
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_map]
  exact zeroWHom_apply_of_not_killed F kill (hp d)

/-- Multilinear exponent vector indexed by two variable embeddings `yIdx, zIdx : Fin m -> Fin N`. -/
noncomputable def blockExp {N m : Nat} (yIdx zIdx : Fin m -> Fin N)
    (e f : Fin m -> Bool) : Finsupp (Fin N) Nat :=
  Finset.sum (Finset.univ : Finset (Fin m)) (fun a =>
    (if e a then Finsupp.single (yIdx a) 1 else 0) +
    (if f a then Finsupp.single (zIdx a) 1 else 0))

/-- Evaluation of `blockExp` on a concatenated pair `(Fin.append y1 y2, Fin.append z1 z2)`. -/
theorem blockExp_append {N m1 m2 : Nat}
    (y1 z1 : Fin m1 -> Fin N) (y2 z2 : Fin m2 -> Fin N)
    (e1 f1 : Fin m1 -> Bool) (e2 f2 : Fin m2 -> Bool) :
    blockExp (Fin.append y1 y2) (Fin.append z1 z2) (Fin.append e1 e2) (Fin.append f1 f2) =
      blockExp y1 z1 e1 f1 + blockExp y2 z2 e2 f2 := by
  unfold blockExp
  rw [Fin.sum_univ_add]
  congr 1
  . exact Finset.sum_congr rfl (fun a _ => by simp [Fin.append_left])
  . exact Finset.sum_congr rfl (fun b _ => by simp [Fin.append_right])

/-- Support of `blockExp yIdx zIdx e f` lies in the combined image of `yIdx` and `zIdx`. -/
theorem blockExp_support {N m : Nat} (yIdx zIdx : Fin m -> Fin N)
    (e f : Fin m -> Bool) {P : Fin N -> Prop}
    (hy : forall a, P (yIdx a)) (hz : forall b, P (zIdx b))
    (v : Fin N) (hv : Ne (blockExp yIdx zIdx e f v) 0) : P v := by
  unfold blockExp at hv
  rw [Finsupp.finsetSum_apply] at hv
  let term : Fin m -> Finsupp (Fin N) Nat := fun a =>
    (if e a then Finsupp.single (yIdx a) 1 else 0) +
    (if f a then Finsupp.single (zIdx a) 1 else 0)
  have hex : exists a : Fin m, Ne (term a v) 0 := by
    by_cases hall : forall a : Fin m, term a v = 0
    . exact False.elim (hv (Finset.sum_eq_zero (fun a _ => hall a)))
    . exact Classical.not_forall.mp hall
  cases hex with
  | intro a ha =>
      simp only [term, Finsupp.add_apply] at ha
      by_cases hya : yIdx a = v
      . rw [<- hya]; exact hy a
      . by_cases hza : zIdx a = v
        . rw [<- hza]; exact hz a
        . cases he : e a <;> cases hf : f a <;>
            simp only [he, hf, Bool.false_eq_true, ite_false, ite_true, Finsupp.zero_apply,
              Finsupp.single_apply, hya, hza, Nat.add_zero] at ha <;>
            exact False.elim (ha rfl)

/-- Square `2^m x 2^m` block partial-derivative matrix of `p : MvPolynomial (Fin N) R` with
respect to `yIdx, zIdx : Fin m -> Fin N`. -/
noncomputable def blockPDMat {R : Type*} [CommSemiring R] {N m : Nat}
    (yIdx zIdx : Fin m -> Fin N) (p : MvPolynomial (Fin N) R) :
    Matrix (Fin m -> Bool) (Fin m -> Bool) R :=
  fun e f => p.coeff (blockExp yIdx zIdx e f)

/-- Additivity of `blockPDMat`. -/
theorem blockPDMat_add {R : Type*} [CommSemiring R] {N m : Nat}
    (yIdx zIdx : Fin m -> Fin N) (p q : MvPolynomial (Fin N) R) :
    blockPDMat yIdx zIdx (p + q) = blockPDMat yIdx zIdx p + blockPDMat yIdx zIdx q := by
  ext e f
  simp only [blockPDMat, Matrix.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- Scalar multiplication commutes with `blockPDMat`. -/
theorem blockPDMat_C_mul {R : Type*} [CommSemiring R] {N m : Nat}
    (yIdx zIdx : Fin m -> Fin N) (r : R) (p : MvPolynomial (Fin N) R) :
    blockPDMat yIdx zIdx (MvPolynomial.C r * p) = HSMul.hSMul r (blockPDMat yIdx zIdx p) := by
  ext e f
  simp only [blockPDMat, Matrix.smul_apply, smul_eq_mul, MvPolynomial.coeff_C_mul]

/-- Mapping coefficients along a ring hom commutes with `blockPDMat`. -/
theorem blockPDMat_map {R S : Type*} [CommSemiring R] [CommSemiring S] {N m : Nat}
    (phi : RingHom R S) (yIdx zIdx : Fin m -> Fin N) (p : MvPolynomial (Fin N) R) :
    blockPDMat yIdx zIdx (MvPolynomial.map phi p) = phi.mapMatrix (blockPDMat yIdx zIdx p) := by
  ext e f
  simp [blockPDMat, RingHom.mapMatrix_apply, Matrix.map_apply, MvPolynomial.coeff_map]

/-- Reindexing `yIdx` and `zIdx` by equivalences `eY, eZ : Equiv (Fin m') (Fin m)` preserves
nonzero determinant of `blockPDMat`. -/
theorem blockPDMat_reindex_det_ne_zero {R : Type*} [CommRing R] {N m m' : Nat}
    (yIdx zIdx : Fin m -> Fin N) (eY eZ : Equiv (Fin m') (Fin m))
    (p : MvPolynomial (Fin N) R) :
    Ne (blockPDMat (Function.comp yIdx eY) (Function.comp zIdx eZ) p).det 0 <->
      Ne (blockPDMat yIdx zIdx p).det 0 := by
  let eRow : Equiv (Fin m' -> Bool) (Fin m -> Bool) :=
    { toFun := fun g a => g (eY.symm a)
      invFun := fun h b => h (eY b)
      left_inv := fun g => by funext b; simp
      right_inv := fun h => by funext a; simp }
  let eCol : Equiv (Fin m' -> Bool) (Fin m -> Bool) :=
    { toFun := fun g a => g (eZ.symm a)
      invFun := fun h b => h (eZ b)
      left_inv := fun g => by funext b; simp
      right_inv := fun h => by funext a; simp }
  have hmat : blockPDMat (Function.comp yIdx eY) (Function.comp zIdx eZ) p =
      (blockPDMat yIdx zIdx p).submatrix eRow eCol := by
    ext e f
    simp only [blockPDMat, Matrix.submatrix_apply]
    congr 1
    unfold blockExp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    . exact Fintype.sum_equiv eY _ _ (fun a => by simp [eRow])
    . exact Fintype.sum_equiv eZ _ _ (fun a => by simp [eCol])
  rw [hmat]
  exact det_submatrix_equiv_ne_zero (blockPDMat yIdx zIdx p) eRow eCol

/-- Disjoint-block Kronecker factorization for `blockPDMat`: if `p` and `q` depend on disjoint
variable predicates `I1` and `I2`, then the block matrix of `p * q` on concatenated blocks equals
the Kronecker product of the individual block matrices up to canonical equivalence. -/
theorem blockPDMat_mul_disjoint_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {N m1 m2 : Nat}
    {I1 I2 : Fin N -> Prop} (hdisj : forall v, I1 v -> I2 v -> False)
    (y1 z1 : Fin m1 -> Fin N) (y2 z2 : Fin m2 -> Fin N)
    (hy1 : forall a, I1 (y1 a)) (hz1 : forall a, I1 (z1 a))
    (hy2 : forall b, I2 (y2 b)) (hz2 : forall b, I2 (z2 b))
    {p q : MvPolynomial (Fin N) R}
    (hp : DependsOnlyOn I1 p) (hq : DependsOnlyOn I2 q)
    (hdet1 : Ne (blockPDMat y1 z1 p).det 0)
    (hdet2 : Ne (blockPDMat y2 z2 q).det 0) :
    Ne (blockPDMat (Fin.append y1 y2) (Fin.append z1 z2) (p * q)).det 0 := by
  let eBool : Equiv (Prod (Fin m1 -> Bool) (Fin m2 -> Bool)) (Fin (m1 + m2) -> Bool) :=
    { toFun := fun pair => Fin.append pair.1 pair.2
      invFun := fun g => Prod.mk (fun a => g (Fin.castAdd m2 a)) (fun b => g (Fin.natAdd m1 b))
      left_inv := fun pair => by
        cases pair with | mk g1 g2 =>
          apply Prod.ext <;> funext x <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun g => by
        funext x
        refine Fin.addCases (fun a => by simp [Fin.append_left])
          (fun b => by simp [Fin.append_right]) x }
  have hkron : (blockPDMat (Fin.append y1 y2) (Fin.append z1 z2) (p * q)).submatrix eBool eBool =
      kroneckerProd (blockPDMat y1 z1 p) (blockPDMat y2 z2 q) := by
    ext pairE pairF
    cases pairE with | mk e1 e2 =>
    cases pairF with | mk f1 f2 =>
    simp only [Matrix.submatrix_apply, blockPDMat, kroneckerProd, eBool, Equiv.coe_fn_mk]
    rw [blockExp_append, MvPolynomial.coeff_mul]
    let d1 := blockExp y1 z1 e1 f1
    let d2 := blockExp y2 z2 e2 f2
    rw [Finset.sum_eq_single (Prod.mk d1 d2)]
    . intro ab hab hne
      have hsum : ab.1 + ab.2 = d1 + d2 := Finset.mem_antidiagonal.mp hab
      by_cases hp0 : p.coeff ab.1 = 0
      . simp [hp0]
      . by_cases hq0 : q.coeff ab.2 = 0
        . simp [hq0]
        . exfalso
          apply hne
          apply Prod.ext
          . ext v; dsimp only
            have hv : ab.1 v + ab.2 v = d1 v + d2 v := by
              have := congrArg (fun d => d v) hsum
              simpa [Finsupp.add_apply] using this
            by_cases hI1 : I1 v
            . have hab2 : ab.2 v = 0 := Classical.byContradiction (fun h => hdisj v hI1 (hq ab.2 hq0 v h))
              have hd2v : d2 v = 0 := Classical.byContradiction (fun h =>
                hdisj v hI1 (blockExp_support y2 z2 e2 f2 hy2 hz2 v h))
              omega
            . have hab1 : ab.1 v = 0 := Classical.byContradiction (fun h => hI1 (hp ab.1 hp0 v h))
              have hd1v : d1 v = 0 := Classical.byContradiction (fun h =>
                hI1 (blockExp_support y1 z1 e1 f1 hy1 hz1 v h))
              omega
          . ext v; dsimp only
            have hv : ab.1 v + ab.2 v = d1 v + d2 v := by
              have := congrArg (fun d => d v) hsum
              simpa [Finsupp.add_apply] using this
            by_cases hI2 : I2 v
            . have hab1 : ab.1 v = 0 := Classical.byContradiction (fun h => hdisj v (hp ab.1 hp0 v h) hI2)
              have hd1v : d1 v = 0 := Classical.byContradiction (fun h =>
                hdisj v (blockExp_support y1 z1 e1 f1 hy1 hz1 v h) hI2)
              omega
            . have hab2 : ab.2 v = 0 := Classical.byContradiction (fun h => hI2 (hq ab.2 hq0 v h))
              have hd2v : d2 v = 0 := Classical.byContradiction (fun h =>
                hI2 (blockExp_support y2 z2 e2 f2 hy2 hz2 v h))
              omega
    . intro hnot
      exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))
  rw [<- det_submatrix_equiv_ne_zero _ eBool eBool, hkron]
  exact det_kroneckerProd_ne_zero _ _ hdet1 hdet2

/-- Empty-block (`m = 0`) determinant of the constant polynomial `1` is `1 != 0`. -/
theorem blockPDMat_one_det_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {N : Nat}
    (y0 z0 : Fin 0 -> Fin N) :
    Ne (blockPDMat y0 z0 (1 : MvPolynomial (Fin N) R)).det 0 := by
  have hm : blockPDMat y0 z0 (1 : MvPolynomial (Fin N) R) = 1 := by
    ext e f
    have hef : e = f := funext (fun i => Fin.elim0 i)
    subst hef
    simp [blockPDMat, blockExp]
  rw [hm, Matrix.det_one]
  exact one_ne_zero

/-- Single-pair (`m = 1`) block matrix of `1 + X vi * X vj` for `vi != vj` is the identity matrix
`1` (hence determinant `1 != 0`). -/
theorem blockPDMat_one_add_mul_X_det_ne_zero {R : Type*} [CommRing R] [Nontrivial R] {N : Nat}
    {vi vj : Fin N} (hne : Ne vi vj) :
    Ne (blockPDMat (fun _ : Fin 1 => vi) (fun _ : Fin 1 => vj)
      (1 + MvPolynomial.X vi * MvPolynomial.X vj : MvPolynomial (Fin N) R)).det 0 := by
  have hm : blockPDMat (fun _ : Fin 1 => vi) (fun _ : Fin 1 => vj)
      (1 + MvPolynomial.X vi * MvPolynomial.X vj : MvPolynomial (Fin N) R) = 1 := by
    ext e f
    have heq : blockExp (fun _ : Fin 1 => vi) (fun _ : Fin 1 => vj) e f =
        (if e 0 then Finsupp.single vi 1 else 0) + (if f 0 then Finsupp.single vj 1 else 0) := by
      simp [blockExp]
    have hmulX : (MvPolynomial.X vi * MvPolynomial.X vj : MvPolynomial (Fin N) R) =
        MvPolynomial.monomial (Finsupp.single vi 1 + Finsupp.single vj 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    simp only [blockPDMat, heq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hmulX,
      MvPolynomial.coeff_one, MvPolynomial.coeff_monomial, Matrix.one_apply]
    cases he0 : e 0 <;> cases hf0 : f 0
    . have hef : e = f := funext (fun i => by have hi : i = 0 := Fin.ext (by omega); rw [hi, he0, hf0])
      have hne1 : Ne (Finsupp.single vi 1 + Finsupp.single vj 1) (0 : Finsupp (Fin N) Nat) := by
        intro h; have := congrArg (fun d => d vi) h; simp at this
      simp [hef, hne1]
    . have hef : Ne e f := fun h => by rw [h, hf0] at he0; exact Bool.noConfusion he0
      have h1 : Ne (0 : Finsupp (Fin N) Nat) (Finsupp.single vj 1) := by
        intro h; have := congrArg (fun d => d vj) h; simp at this
      have h2 : Ne (Finsupp.single vi 1 + Finsupp.single vj 1) (Finsupp.single vj 1) := by
        intro h; have := congrArg (fun d => d vi) h; simp [hne] at this
      simp [hef, h1, h2]
    . have hef : Ne e f := fun h => by rw [h, hf0] at he0; exact Bool.noConfusion he0
      have h1 : Ne (0 : Finsupp (Fin N) Nat) (Finsupp.single vi 1) := by
        intro h; have := congrArg (fun d => d vi) h; simp at this
      have h2 : Ne (Finsupp.single vi 1 + Finsupp.single vj 1) (Finsupp.single vi 1) := by
        intro h; have := congrArg (fun d => d vj) h
        have hne' : Ne vj vi := fun h' => hne h'.symm
        simp [hne'] at this
      simp [hef, h1, h2]
    . have hef : e = f := funext (fun i => by have hi : i = 0 := Fin.ext (by omega); rw [hi, he0, hf0])
      have h1 : Ne (0 : Finsupp (Fin N) Nat) (Finsupp.single vi 1 + Finsupp.single vj 1) := by
        intro h; have := congrArg (fun d => d vi) h; simp at this; omega
      simp [hef, h1]
  rw [hm, Matrix.det_one]
  exact one_ne_zero

end BlockDetAlgebra

/-! ## Section 2: Discrete IVT and Even/Odd Full-Rank Interval Polynomials (`Theorem 1`, `Claim 3`, `Theorem 5`) -/

section OddIntervalFullRank

/-- Discrete intermediate value theorem for integer sequences with step size in `{-1, 0, +1}`. -/
theorem int_discrete_ivt (a : Nat -> Int) (b : Nat)
    (hstep : forall t, t < b ->
      a (t + 1) - a t = 1 \/ a (t + 1) - a t = 0 \/ a (t + 1) - a t = -1)
    (h0 : 0 <= a 0) (hb : a b <= 0) :
    exists t : Nat, t <= b /\ a t = 0 := by
  induction b with
  | zero =>
      exact Exists.intro 0 (And.intro (Nat.le_refl 0) (by omega))
  | succ b ih =>
      by_cases hbp : a b <= 0
      . cases ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht)) hbp with
        | intro t ht => exact Exists.intro t (And.intro (Nat.le_succ_of_le ht.1) ht.2)
      . have hstep_b := hstep b (Nat.lt_succ_self b)
        exact Exists.intro (b + 1) (And.intro (Nat.le_refl _) (by omega))

/-- Signed unit step of a Boolean coloring (`true => +1`, `false => -1`). -/
def boolSign (b : Bool) : Int := if b then 1 else -1

/-- Prefix sum of `boolSign (side r)` over `r < k`. -/
def walkSum (side : Nat -> Bool) (k : Nat) : Int :=
  Finset.sum (Finset.range k) (fun r => boolSign (side r))

/-- Recurrence for `walkSum`. -/
theorem walkSum_succ (side : Nat -> Bool) (k : Nat) :
    walkSum side (k + 1) = walkSum side k + boolSign (side k) := by
  simp [walkSum, Finset.sum_range_succ]

/-- `walkSum` at `0` is `0`. -/
theorem walkSum_zero (side : Nat -> Bool) : walkSum side 0 = 0 := by
  simp [walkSum]

/-- `walkSum` splits additively across concatenated ranges `a + b`. -/
theorem walkSum_add (side : Nat -> Bool) (a b : Nat) :
    walkSum side (a + b) = walkSum side a + walkSum (fun r => side (a + r)) b := by
  induction b with
  | zero => simp [walkSum]
  | succ b ih => rw [<- Nat.add_assoc, walkSum_succ, walkSum_succ, ih, add_assoc]

/-- `walkSum side (2 * t)` is always even. -/
theorem walkSum_even (side : Nat -> Bool) (t : Nat) :
    exists q : Int, walkSum side (2 * t) = 2 * q := by
  induction t with
  | zero => exact Exists.intro 0 (by simp [walkSum])
  | succ t ih =>
      cases ih with
      | intro q hq =>
          have h2 : 2 * (t + 1) = 2 * t + 1 + 1 := by omega
          rw [h2, walkSum_succ, walkSum_succ, hq]
          cases h1 : side (2 * t) <;> cases h2' : side (2 * t + 1)
          . exact Exists.intro (q - 1) (by simp only [boolSign, Bool.false_eq_true, ite_false]; omega)
          . exact Exists.intro q (by simp only [boolSign, Bool.false_eq_true, ite_false, ite_true]; omega)
          . exact Exists.intro q (by simp only [boolSign, Bool.false_eq_true, ite_false, ite_true]; omega)
          . exact Exists.intro (q + 1) (by simp only [boolSign, ite_true]; omega)

/-- Balanced even-length walk splitting lemma: if `walkSum side (2 * m) = 0` (`m >= 2`) and
`side 0 = side (2 * m - 1)`, then there exists a proper even prefix `2 * t` (`1 <= t <= m - 1`)
with `walkSum side (2 * t) = 0`. -/
theorem even_balanced_walk_split (side : Nat -> Bool) (m : Nat) (hm : 2 <= m)
    (hbal : walkSum side (2 * m) = 0) (hsame : side 0 = side (2 * m - 1)) :
    exists t : Nat, 1 <= t /\ t <= m - 1 /\ walkSum side (2 * t) = 0 := by
  have hpos_case : forall f : Nat -> Bool,
      walkSum f (2 * m) = 0 -> f 0 = true -> f (2 * m - 1) = true ->
      exists t : Nat, 1 <= t /\ t <= m - 1 /\ walkSum f (2 * t) = 0 := by
    intro f hbf hf0 hflast
    let a : Nat -> Int := fun u => walkSum f (2 * (u + 1)) / 2
    have hdiv : forall u, 2 * a u = walkSum f (2 * (u + 1)) := by
      intro u
      cases walkSum_even f (u + 1) with
      | intro q hq => simp only [a, hq]; omega
    have hstep : forall u, u < m - 2 ->
        a (u + 1) - a u = 1 \/ a (u + 1) - a u = 0 \/ a (u + 1) - a u = -1 := by
      intro u _
      have hd1 := hdiv u
      have hd2 := hdiv (u + 1)
      have hidx : 2 * (u + 1 + 1) = 2 * (u + 1) + 1 + 1 := by omega
      rw [hidx, walkSum_succ, walkSum_succ] at hd2
      cases f (2 * (u + 1)) <;> cases f (2 * (u + 1) + 1) <;>
        simp [boolSign] at hd2 <;> omega
    have ha0 : 0 <= a 0 := by
      have hd0 := hdiv 0
      have h2 : walkSum f 2 = boolSign (f 0) + boolSign (f 1) := by
        rw [show (2 : Nat) = 0 + 1 + 1 from rfl, walkSum_succ, walkSum_succ, walkSum_zero, zero_add]
      rw [Nat.zero_add, mul_one, h2, hf0] at hd0
      cases f 1 <;> simp [boolSign] at hd0 <;> omega
    have hab : a (m - 2) <= 0 := by
      have hdb := hdiv (m - 2)
      have hidx : 2 * m = 2 * (m - 2 + 1) + 1 + 1 := by omega
      have hlast : 2 * (m - 2 + 1) + 1 = 2 * m - 1 := by omega
      rw [hidx, walkSum_succ, walkSum_succ, hlast, hflast] at hbf
      cases f (2 * (m - 2 + 1)) <;> simp [boolSign] at hbf <;> omega
    cases int_discrete_ivt a (m - 2) hstep ha0 hab with
    | intro u hu =>
        refine Exists.intro (u + 1) (And.intro (by omega) (And.intro (by omega) ?_))
        have hdu := hdiv u
        rw [hu.2] at hdu
        omega
  have hneg_walk : forall k, walkSum (fun r => !(side r)) k = -walkSum side k := by
    intro k
    induction k with
    | zero => simp [walkSum]
    | succ k ih =>
        rw [walkSum_succ, walkSum_succ, ih]
        cases side k <;> simp only [boolSign, Bool.not_false, Bool.not_true, ite_true,
          Bool.false_eq_true, ite_false] <;> omega
  cases h0 : side 0
  . have hbf : walkSum (fun r => !(side r)) (2 * m) = 0 := by rw [hneg_walk, hbal]; simp
    have hlast : side (2 * m - 1) = false := by rw [<- hsame, h0]
    cases hpos_case (fun r => !(side r)) hbf (by simp [h0]) (by simp [hlast]) with
    | intro t ht =>
        refine Exists.intro t (And.intro ht.1 (And.intro ht.2.1 ?_))
        have hft := ht.2.2
        rw [hneg_walk] at hft
        omega
  . exact hpos_case side hbal h0 (by rw [<- hsame, h0])

/-- Relation between `walkSum` and cardinality of `true`/`false` filter subsets. -/
theorem walkSum_eq_sub_cards (side : Nat -> Bool) (k : Nat) :
    walkSum side k =
      ((Finset.range k).filter (fun r => side r = true)).card -
      ((Finset.range k).filter (fun r => side r = false)).card := by
  induction k with
  | zero => simp [walkSum]
  | succ k ih =>
      rw [walkSum_succ, ih, Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      have hnot : Not (Membership.mem (Finset.range k) k) := by simp
      have hnotT : Not (Membership.mem ((Finset.range k).filter (fun r => side r = true)) k) :=
        fun h => hnot (Finset.mem_filter.mp h).1
      have hnotF : Not (Membership.mem ((Finset.range k).filter (fun r => side r = false)) k) :=
        fun h => hnot (Finset.mem_filter.mp h).1
      cases hk : side k
      . simp only [boolSign, ite_false, ite_true, Bool.false_eq_true,
          Finset.card_insert_of_notMem hnotF, Nat.cast_add, Nat.cast_one]
        omega
      . simp only [boolSign, ite_true, ite_false, Bool.true_eq_false,
          Finset.card_insert_of_notMem hnotT, Nat.cast_add, Nat.cast_one]
        omega

/-- Sum of `true` and `false` counts on `Finset.range k` equals `k`. -/
theorem range_true_add_false_card (side : Nat -> Bool) (k : Nat) :
    ((Finset.range k).filter (fun r => side r = true)).card +
      ((Finset.range k).filter (fun r => side r = false)).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      have hnot : Not (Membership.mem (Finset.range k) k) := by simp
      have hnotT : Not (Membership.mem ((Finset.range k).filter (fun r => side r = true)) k) :=
        fun h => hnot (Finset.mem_filter.mp h).1
      have hnotF : Not (Membership.mem ((Finset.range k).filter (fun r => side r = false)) k) :=
        fun h => hnot (Finset.mem_filter.mp h).1
      cases hk : side k
      . simp only [ite_false, ite_true, Bool.false_eq_true,
          Finset.card_insert_of_notMem hnotF]
        omega
      . simp only [ite_true, ite_false, Bool.true_eq_false,
          Finset.card_insert_of_notMem hnotT]
        omega

/-- Weight variable index `(i, (l, j))` in `(Fin N)^3`. -/
abbrev WIdx (N : Nat) : Type := Prod (Fin N) (Prod (Fin N) (Fin N))

/-- Weight polynomial `w_{i, l, j}` in `MvPolynomial (WIdx N) F` (or `0` when out of bounds). -/
noncomputable def wCoeff (F : Type*) [CommSemiring F] (N i l j : Nat) :
    MvPolynomial (WIdx N) F :=
  if h : i < N /\ l < N /\ j < N then
    MvPolynomial.X (Prod.mk (Fin.mk i h.1) (Prod.mk (Fin.mk l h.2.1) (Fin.mk j h.2.2)))
  else 0

/-- Variable `X_i` in `MvPolynomial (Fin N) (MvPolynomial (WIdx N) F)` (or `0` out of bounds). -/
noncomputable def xVar (F : Type*) [CommSemiring F] (N i : Nat) :
    MvPolynomial (Fin N) (MvPolynomial (WIdx N) F) :=
  if h : i < N then MvPolynomial.X (Fin.mk i h) else 0

/-- Recursive family `intervalPoly F N len i` representing `f_{i, i + len - 1}` of Appendix A for
BOTH even and odd lengths `len`. -/
noncomputable def intervalPoly (F : Type*) [CommSemiring F] (N : Nat) :
    Nat -> Nat -> MvPolynomial (Fin N) (MvPolynomial (WIdx N) F)
  | 0, _ => 1
  | 1, i => xVar F N i
  | len' + 2, i =>
      let j := i + len' + 1
      (1 + xVar F N i * xVar F N j) * intervalPoly F N len' (i + 1) +
      if (len' + 2) % 2 = 0 then
        Finset.sum (Finset.univ : Finset (Fin (len' / 2))) (fun s =>
          let t := 2 * (s.val + 1)
          MvPolynomial.C (wCoeff F N i (i + t - 1) j) *
            intervalPoly F N t i *
            intervalPoly F N (len' + 2 - t) (i + t))
      else
        Finset.sum (Finset.univ : Finset (Fin (len' + 1))) (fun s =>
          let t := s.val + 1
          MvPolynomial.C (wCoeff F N i (i + t - 1) j) *
            intervalPoly F N t i *
            intervalPoly F N (len' + 2 - t) (i + t))
termination_by len _ => len
decreasing_by
  all_goals omega

/-- `X`-support invariant: `intervalPoly F N len i` uses only variables `v` with
`i <= v.val < i + len`. -/
theorem intervalPoly_dependsOnlyOn_X (F : Type*) [CommSemiring F] (N : Nat) :
    forall len i,
      DependsOnlyOn (fun v : Fin N => i <= v.val /\ v.val < i + len) (intervalPoly F N len i) := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
      intro i
      match len with
      | 0 =>
          simp only [intervalPoly]
          exact dependsOnlyOn_one _
      | 1 =>
          simp only [intervalPoly, xVar]
          by_cases hi : i < N
          . simp only [hi, dite_true]
            exact dependsOnlyOn_X (P := fun v : Fin N => i <= v.val /\ v.val < i + 1)
              (And.intro (Nat.le_refl i) (Nat.lt_succ_self i))
          . simp only [hi, dite_false]
            exact dependsOnlyOn_zero _
      | len' + 2 =>
          let P : Fin N -> Prop := fun v => i <= v.val /\ v.val < i + (len' + 2)
          have hpair : DependsOnlyOn P (1 + xVar F N i * xVar F N (i + len' + 1)) := by
            apply dependsOnlyOn_add (dependsOnlyOn_one P)
            apply dependsOnlyOn_mul
            . unfold xVar
              by_cases hi : i < N
              . simp only [hi, dite_true]
                exact dependsOnlyOn_X (P := P) (And.intro (Nat.le_refl i) (by dsimp only; omega))
              . simp only [hi, dite_false]; exact dependsOnlyOn_zero P
            . unfold xVar
              by_cases hj : i + len' + 1 < N
              . simp only [hj, dite_true]
                exact dependsOnlyOn_X (P := P) (And.intro (by dsimp only; omega) (by dsimp only; omega))
              . simp only [hj, dite_false]; exact dependsOnlyOn_zero P
          rw [intervalPoly]
          apply dependsOnlyOn_add
          . exact dependsOnlyOn_mul hpair
              (dependsOnlyOn_mono (fun v hv => And.intro (by omega) (by omega))
                (ih len' (by omega) (i + 1)))
          . by_cases hev : (len' + 2) % 2 = 0
            . simp only [hev, ite_true]
              apply dependsOnlyOn_finset_sum
              intro s _
              have ht1 := dependsOnlyOn_mono (Q := P) (fun v hv => And.intro hv.1 (by omega))
                (ih (2 * (s.val + 1)) (by omega) i)
              have ht2 := dependsOnlyOn_mono (Q := P) (fun v hv => And.intro (by omega) (by omega))
                (ih (len' + 2 - 2 * (s.val + 1)) (by omega) (i + 2 * (s.val + 1)))
              exact dependsOnlyOn_mul (dependsOnlyOn_mul (dependsOnlyOn_C P _) ht1) ht2
            . simp only [hev, ite_false]
              apply dependsOnlyOn_finset_sum
              intro s _
              have ht1 := dependsOnlyOn_mono (Q := P) (fun v hv => And.intro hv.1 (by omega))
                (ih (s.val + 1) (by omega) i)
              have ht2 := dependsOnlyOn_mono (Q := P) (fun v hv => And.intro (by omega) (by omega))
                (ih (len' + 2 - (s.val + 1)) (by omega) (i + (s.val + 1)))
              exact dependsOnlyOn_mul (dependsOnlyOn_mul (dependsOnlyOn_C P _) ht1) ht2

/-- `W`-support invariant: every coefficient of `intervalPoly F N len i` uses only weight variables
`(a, (b, c))` with `i <= a.val` and `c.val < i + len`. -/
theorem intervalPoly_dependsOnlyOn_W (F : Type*) [CommSemiring F] (N : Nat) :
    forall len i,
      PolyDependsOnlyOnW (fun w : WIdx N => i <= w.1.val /\ w.2.2.val < i + len)
        (intervalPoly F N len i) := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
      intro i
      match len with
      | 0 =>
          simp only [intervalPoly]
          exact polyDependsOnlyOnW_one _
      | 1 =>
          simp only [intervalPoly, xVar]
          by_cases hi : i < N
          . simp only [hi, dite_true]; exact polyDependsOnlyOnW_X _ _
          . simp only [hi, dite_false]; exact polyDependsOnlyOnW_zero _
      | len' + 2 =>
          let Q : WIdx N -> Prop := fun w => i <= w.1.val /\ w.2.2.val < i + (len' + 2)
          have hpair : PolyDependsOnlyOnW Q (1 + xVar F N i * xVar F N (i + len' + 1)) := by
            apply polyDependsOnlyOnW_add (polyDependsOnlyOnW_one Q)
            apply polyDependsOnlyOnW_mul
            . unfold xVar
              by_cases hi : i < N
              . simp only [hi, dite_true]; exact polyDependsOnlyOnW_X Q _
              . simp only [hi, dite_false]; exact polyDependsOnlyOnW_zero Q
            . unfold xVar
              by_cases hj : i + len' + 1 < N
              . simp only [hj, dite_true]; exact polyDependsOnlyOnW_X Q _
              . simp only [hj, dite_false]; exact polyDependsOnlyOnW_zero Q
          rw [intervalPoly]
          apply polyDependsOnlyOnW_add
          . exact polyDependsOnlyOnW_mul hpair
              (polyDependsOnlyOnW_mono (fun w hw => And.intro (by omega) (by omega))
                (ih len' (by omega) (i + 1)))
          . by_cases hev : (len' + 2) % 2 = 0
            . simp only [hev, ite_true]
              apply polyDependsOnlyOnW_finset_sum
              intro s _
              have hwC : PolyDependsOnlyOnW (N := N) Q
                  (MvPolynomial.C (wCoeff F N i (i + 2 * (s.val + 1) - 1) (i + len' + 1))) := by
                apply polyDependsOnlyOnW_C
                unfold wCoeff
                by_cases hw : i < N /\ i + 2 * (s.val + 1) - 1 < N /\ i + len' + 1 < N
                . simp only [hw]
                  exact dependsOnlyOnW_X (Q := Q) (And.intro (Nat.le_refl i) (by dsimp only; omega))
                . simp only [hw, dite_false]; exact dependsOnlyOnW_zero Q
              have ht1 := polyDependsOnlyOnW_mono (Q2 := Q) (fun w hw => And.intro hw.1 (by omega))
                (ih (2 * (s.val + 1)) (by omega) i)
              have ht2 := polyDependsOnlyOnW_mono (Q2 := Q) (fun w hw => And.intro (by omega) (by omega))
                (ih (len' + 2 - 2 * (s.val + 1)) (by omega) (i + 2 * (s.val + 1)))
              exact polyDependsOnlyOnW_mul (polyDependsOnlyOnW_mul hwC ht1) ht2
            . simp only [hev, ite_false]
              apply polyDependsOnlyOnW_finset_sum
              intro s _
              have hwC : PolyDependsOnlyOnW (N := N) Q
                  (MvPolynomial.C (wCoeff F N i (i + (s.val + 1) - 1) (i + len' + 1))) := by
                apply polyDependsOnlyOnW_C
                unfold wCoeff
                by_cases hw : i < N /\ i + (s.val + 1) - 1 < N /\ i + len' + 1 < N
                . simp only [hw]
                  exact dependsOnlyOnW_X (Q := Q) (And.intro (Nat.le_refl i) (by dsimp only; omega))
                . simp only [hw, dite_false]; exact dependsOnlyOnW_zero Q
              have ht1 := polyDependsOnlyOnW_mono (Q2 := Q) (fun w hw => And.intro hw.1 (by omega))
                (ih (s.val + 1) (by omega) i)
              have ht2 := polyDependsOnlyOnW_mono (Q2 := Q) (fun w hw => And.intro (by omega) (by omega))
                (ih (len' + 2 - (s.val + 1)) (by omega) (i + (s.val + 1)))
              exact polyDependsOnlyOnW_mul (polyDependsOnlyOnW_mul hwC ht1) ht2

/-- Finset of variable indices `v : Fin N` lying in the interval `[i, i + len - 1]`. -/
def intervalFinset (N i len : Nat) : Finset (Fin N) :=
  Finset.univ.filter (fun v : Fin N => i <= v.val /\ v.val < i + len)

/-- Exact balanced partition predicate: `yIdx` and `zIdx` are injective, disjoint, and together
cover `S : Finset (Fin N)` exactly. -/
def IsExactPartition {N m : Nat} (S : Finset (Fin N)) (yIdx zIdx : Fin m -> Fin N) : Prop :=
  Function.Injective yIdx /\
  Function.Injective zIdx /\
  (forall a b : Fin m, Ne (yIdx a) (zIdx b)) /\
  (forall v : Fin N, Membership.mem S v <-> (exists a, yIdx a = v) \/ (exists b, zIdx b = v))

/-- Existence of an exact balanced partition from any Boolean coloring `side` with equal `true`
and `false` counts `m` on `S`. -/
theorem exists_exactPartition_of_balanced {N m : Nat} (S : Finset (Fin N)) (side : Fin N -> Bool)
    (hT : (S.filter (fun v => side v = true)).card = m)
    (hF : (S.filter (fun v => side v = false)).card = m) :
    exists yIdx zIdx : Fin m -> Fin N,
      IsExactPartition S yIdx zIdx /\
      (forall a : Fin m, side (yIdx a) = true) /\
      (forall b : Fin m, side (zIdx b) = false) := by
  let eT := (S.filter (fun v => side v = true)).equivFinOfCardEq hT
  let eF := (S.filter (fun v => side v = false)).equivFinOfCardEq hF
  let yIdx : Fin m -> Fin N := fun a => (eT.symm a).val
  let zIdx : Fin m -> Fin N := fun b => (eF.symm b).val
  have hyMem : forall a, Membership.mem S (yIdx a) /\ side (yIdx a) = true := fun a =>
    Finset.mem_filter.mp (eT.symm a).property
  have hzMem : forall b, Membership.mem S (zIdx b) /\ side (zIdx b) = false := fun b =>
    Finset.mem_filter.mp (eF.symm b).property
  refine Exists.intro yIdx (Exists.intro zIdx (And.intro ?_ (And.intro (fun a => (hyMem a).2)
    (fun b => (hzMem b).2))))
  refine And.intro (fun _ _ h => eT.symm.injective (Subtype.ext h))
    (And.intro (fun _ _ h => eF.symm.injective (Subtype.ext h)) (And.intro ?_ ?_))
  . intro a b h
    have h1 := (hyMem a).2
    have h2 := (hzMem b).2
    rw [h] at h1; rw [h1] at h2; exact Bool.noConfusion h2
  . intro v
    constructor
    . intro hv
      cases hsv : side v
      . right
        exact Exists.intro (eF (Subtype.mk v (Finset.mem_filter.mpr (And.intro hv hsv)))) (by simp [zIdx])
      . left
        exact Exists.intro (eT (Subtype.mk v (Finset.mem_filter.mpr (And.intro hv hsv)))) (by simp [yIdx])
    . intro h
      cases h with
      | inl ha => cases ha with | intro a ha => rw [<- ha]; exact (hyMem a).1
      | inr hb => cases hb with | intro b hb => rw [<- hb]; exact (hzMem b).1

/-- Two exact partitions of the same `S` that agree on the left-side subset differ only by
equivalences on `Fin m` and `Fin m'`. -/
theorem exactPartition_reindex {N m m' : Nat} {S : Finset (Fin N)}
    {y1 z1 : Fin m -> Fin N} {y2 z2 : Fin m' -> Fin N}
    (hp1 : IsExactPartition S y1 z1) (hp2 : IsExactPartition S y2 z2)
    (hY : forall v : Fin N, (exists a, y1 a = v) <-> (exists a', y2 a' = v)) :
    exists (eY eZ : Equiv (Fin m) (Fin m')),
      y1 = Function.comp y2 eY /\ z1 = Function.comp z2 eZ := by
  have hZ : forall v : Fin N, (exists b, z1 b = v) <-> (exists b', z2 b' = v) := by
    intro v
    constructor
    . intro hb
      cases (hp2.2.2.2 v).mp ((hp1.2.2.2 v).mpr (Or.inr hb)) with
      | inl ha2 =>
          cases (hY v).mpr ha2 with | intro a1 ha1 =>
          cases hb with | intro b1 hb1 =>
          exact False.elim (hp1.2.2.1 a1 b1 (ha1.trans hb1.symm))
      | inr hb2 => exact hb2
    . intro hb2
      cases (hp1.2.2.2 v).mp ((hp2.2.2.2 v).mpr (Or.inr hb2)) with
      | inl ha1 =>
          cases (hY v).mp ha1 with | intro a2 ha2 =>
          cases hb2 with | intro b2 hb2 =>
          exact False.elim (hp2.2.2.1 a2 b2 (ha2.trans hb2.symm))
      | inr hb1 => exact hb1
  let fY : Fin m -> Fin m' := fun a => Classical.choose ((hY (y1 a)).mp (Exists.intro a rfl))
  have hfY : forall a, y2 (fY a) = y1 a :=
    fun a => Classical.choose_spec ((hY (y1 a)).mp (Exists.intro a rfl))
  let gY : Fin m' -> Fin m := fun a' => Classical.choose ((hY (y2 a')).mpr (Exists.intro a' rfl))
  have hgY : forall a', y1 (gY a') = y2 a' :=
    fun a' => Classical.choose_spec ((hY (y2 a')).mpr (Exists.intro a' rfl))
  let fZ : Fin m -> Fin m' := fun b => Classical.choose ((hZ (z1 b)).mp (Exists.intro b rfl))
  have hfZ : forall b, z2 (fZ b) = z1 b :=
    fun b => Classical.choose_spec ((hZ (z1 b)).mp (Exists.intro b rfl))
  let gZ : Fin m' -> Fin m := fun b' => Classical.choose ((hZ (z2 b')).mpr (Exists.intro b' rfl))
  have hgZ : forall b', z1 (gZ b') = z2 b' :=
    fun b' => Classical.choose_spec ((hZ (z2 b')).mpr (Exists.intro b' rfl))
  exact Exists.intro
    { toFun := fY, invFun := gY,
      left_inv := fun a => hp1.1 ((hgY (fY a)).trans (hfY a)),
      right_inv := fun a' => hp2.1 ((hfY (gY a')).trans (hgY a')) }
    (Exists.intro
      { toFun := fZ, invFun := gZ,
        left_inv := fun b => hp1.2.1 ((hgZ (fZ b)).trans (hfZ b)),
        right_inv := fun b' => hp2.2.1 ((hfZ (gZ b')).trans (hgZ b')) }
      (And.intro (funext (fun a => (hfY a).symm)) (funext (fun b => (hfZ b).symm))))

/-- Combining two disjoint exact partitions yields an exact partition of their disjoint union
and transfers nonzero determinant through `blockPDMat_mul_disjoint_det_ne_zero`. -/
theorem blockPDMat_split_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {N m m1 m2 : Nat}
    {S S1 S2 : Finset (Fin N)} {I1 I2 : Fin N -> Prop}
    (hdisj : forall v, I1 v -> I2 v -> False)
    (hS1 : forall v, Membership.mem S1 v -> I1 v)
    (hS2 : forall v, Membership.mem S2 v -> I2 v)
    (hSunion : forall v, Membership.mem S v <-> Membership.mem S1 v \/ Membership.mem S2 v)
    {yIdx zIdx : Fin m -> Fin N} (hp : IsExactPartition S yIdx zIdx)
    {y1 z1 : Fin m1 -> Fin N} (hp1 : IsExactPartition S1 y1 z1)
    {y2 z2 : Fin m2 -> Fin N} (hp2 : IsExactPartition S2 y2 z2)
    (hY1 : forall a, exists a0, yIdx a0 = y1 a)
    (hZ1 : forall b, exists b0, zIdx b0 = z1 b)
    (hY2 : forall a, exists a0, yIdx a0 = y2 a)
    (hZ2 : forall b, exists b0, zIdx b0 = z2 b)
    {p q : MvPolynomial (Fin N) R}
    (hdep1 : DependsOnlyOn I1 p) (hdep2 : DependsOnlyOn I2 q)
    (hdet1 : Ne (blockPDMat y1 z1 p).det 0) (hdet2 : Ne (blockPDMat y2 z2 q).det 0) :
    Ne (blockPDMat yIdx zIdx (p * q)).det 0 := by
  have h12' : forall v1 v2, Membership.mem S1 v1 -> Membership.mem S2 v2 -> Ne v1 v2 :=
    fun v1 v2 h1 h2 heq => by rw [heq] at h1; exact hdisj v2 (hS1 v2 h1) (hS2 v2 h2)
  have hpAll : IsExactPartition S (Fin.append y1 y2) (Fin.append z1 z2) := by
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro x1 x2 hx
      refine Fin.addCases
        (fun a1 => Fin.addCases
          (fun a2 h => by simp only [Fin.append_left] at h; rw [hp1.1 h])
          (fun b2 h => False.elim (h12' _ _ ((hp1.2.2.2 _).mpr (Or.inl (Exists.intro a1 rfl)))
            ((hp2.2.2.2 _).mpr (Or.inl (Exists.intro b2 rfl)))
            (by simpa [Fin.append_left, Fin.append_right] using h))) x2)
        (fun b1 => Fin.addCases
          (fun a2 h => False.elim (h12' _ _ ((hp1.2.2.2 _).mpr (Or.inl (Exists.intro a2 rfl)))
            ((hp2.2.2.2 _).mpr (Or.inl (Exists.intro b1 rfl)))
            (by simpa [Fin.append_left, Fin.append_right] using h.symm)))
          (fun b2 h => by simp only [Fin.append_right] at h; rw [hp2.1 h]) x2) x1 hx
    . intro x1 x2 hx
      refine Fin.addCases
        (fun a1 => Fin.addCases
          (fun a2 h => by simp only [Fin.append_left] at h; rw [hp1.2.1 h])
          (fun b2 h => False.elim (h12' _ _ ((hp1.2.2.2 _).mpr (Or.inr (Exists.intro a1 rfl)))
            ((hp2.2.2.2 _).mpr (Or.inr (Exists.intro b2 rfl)))
            (by simpa [Fin.append_left, Fin.append_right] using h))) x2)
        (fun b1 => Fin.addCases
          (fun a2 h => False.elim (h12' _ _ ((hp1.2.2.2 _).mpr (Or.inr (Exists.intro a2 rfl)))
            ((hp2.2.2.2 _).mpr (Or.inr (Exists.intro b1 rfl)))
            (by simpa [Fin.append_left, Fin.append_right] using h.symm)))
          (fun b2 h => by simp only [Fin.append_right] at h; rw [hp2.2.1 h]) x2) x1 hx
    . intro x1 x2 hx
      refine Fin.addCases
        (fun a1 => Fin.addCases
          (fun a2 h => hp1.2.2.1 a1 a2 (by simpa [Fin.append_left] using h))
          (fun b2 h => h12' _ _ ((hp1.2.2.2 _).mpr (Or.inl (Exists.intro a1 rfl)))
            ((hp2.2.2.2 _).mpr (Or.inr (Exists.intro b2 rfl)))
            (by simpa [Fin.append_left, Fin.append_right] using h)) x2)
        (fun b1 => Fin.addCases
          (fun a2 h => h12' _ _ ((hp1.2.2.2 _).mpr (Or.inr (Exists.intro a2 rfl)))
            ((hp2.2.2.2 _).mpr (Or.inl (Exists.intro b1 rfl)))
            (by simpa [Fin.append_left, Fin.append_right] using h.symm))
          (fun b2 h => hp2.2.2.1 b1 b2 (by simpa [Fin.append_right] using h)) x2) x1 hx
    . intro v
      rw [hSunion v]
      constructor
      . intro hv; cases hv with
        | inl hv1 => cases (hp1.2.2.2 v).mp hv1 with
          | inl ha => cases ha with | intro a ha =>
              exact Or.inl (Exists.intro (Fin.castAdd m2 a) (by simp [Fin.append_left, ha]))
          | inr hb => cases hb with | intro b hb =>
              exact Or.inr (Exists.intro (Fin.castAdd m2 b) (by simp [Fin.append_left, hb]))
        | inr hv2 => cases (hp2.2.2.2 v).mp hv2 with
          | inl ha => cases ha with | intro a ha =>
              exact Or.inl (Exists.intro (Fin.natAdd m1 a) (by simp [Fin.append_right, ha]))
          | inr hb => cases hb with | intro b hb =>
              exact Or.inr (Exists.intro (Fin.natAdd m1 b) (by simp [Fin.append_right, hb]))
      . intro hv; cases hv with
        | inl ha => cases ha with | intro x hx =>
            exact Fin.addCases
              (fun a h => Or.inl ((hp1.2.2.2 v).mpr (Or.inl (Exists.intro a (by simpa [Fin.append_left] using h)))))
              (fun b h => Or.inr ((hp2.2.2.2 v).mpr
                (Or.inl (Exists.intro b (by simpa [Fin.append_right] using h))))) x hx
        | inr hb => cases hb with | intro x hx =>
            exact Fin.addCases
              (fun a h => Or.inl ((hp1.2.2.2 v).mpr (Or.inr (Exists.intro a (by simpa [Fin.append_left] using h)))))
              (fun b h => Or.inr ((hp2.2.2.2 v).mpr
                (Or.inr (Exists.intro b (by simpa [Fin.append_right] using h))))) x hx
  have hYeq : forall v : Fin N,
      (exists a, yIdx a = v) <-> (exists x, Fin.append y1 y2 x = v) := by
    intro v
    constructor
    . intro ha
      cases (hpAll.2.2.2 v).mp ((hp.2.2.2 v).mpr (Or.inl ha)) with
      | inl hx => exact hx
      | inr hx =>
          cases hx with | intro x hx =>
          exfalso
          refine Fin.addCases
            (fun b h => by
              have hb : z1 b = v := by simpa [Fin.append_left] using h
              cases hZ1 b with | intro b0 hb0 => cases ha with | intro a0 ha0 =>
              exact hp.2.2.1 a0 b0 (ha0.trans (hb.symm.trans hb0.symm)))
            (fun b h => by
              have hb : z2 b = v := by simpa [Fin.append_right] using h
              cases hZ2 b with | intro b0 hb0 => cases ha with | intro a0 ha0 =>
              exact hp.2.2.1 a0 b0 (ha0.trans (hb.symm.trans hb0.symm))) x hx
    . intro hx
      cases hx with | intro x hx =>
      exact Fin.addCases
        (fun a h => by
          have ha : y1 a = v := by simpa [Fin.append_left] using h
          rw [<- ha]; exact hY1 a)
        (fun a h => by
          have ha : y2 a = v := by simpa [Fin.append_right] using h
          rw [<- ha]; exact hY2 a) x hx
  cases exactPartition_reindex hp hpAll hYeq with
  | intro eY heY =>
      cases heY with
      | intro eZ heZ =>
          rw [heZ.1, heZ.2, blockPDMat_reindex_det_ne_zero]
          exact blockPDMat_mul_disjoint_det_ne_zero hdisj y1 z1 y2 z2
            (fun a => hS1 _ ((hp1.2.2.2 _).mpr (Or.inl (Exists.intro a rfl))))
            (fun a => hS1 _ ((hp1.2.2.2 _).mpr (Or.inr (Exists.intro a rfl))))
            (fun b => hS2 _ ((hp2.2.2.2 _).mpr (Or.inl (Exists.intro b rfl))))
            (fun b => hS2 _ ((hp2.2.2.2 _).mpr (Or.inr (Exists.intro b rfl))))
            hdep1 hdep2 hdet1 hdet2

/-- Helper converting a `walkSum = 0` condition on a bijection `u : [0, 2*t) -> Fin N` into
equal `true`/`false` counts `t` on the image finset. -/
theorem balanced_counts_of_walkSum_zero {N t : Nat} (u : Nat -> Fin N)
    (hu_inj : forall r1 r2, r1 < 2 * t -> r2 < 2 * t -> u r1 = u r2 -> r1 = r2)
    (side : Fin N -> Bool) (S : Finset (Fin N))
    (hS : forall v : Fin N, Membership.mem S v <-> exists r, r < 2 * t /\ u r = v)
    (hw : walkSum (fun r => side (u r)) (2 * t) = 0) :
    (S.filter (fun v => side v = true)).card = t /\
    (S.filter (fun v => side v = false)).card = t := by
  have hsub := walkSum_eq_sub_cards (fun r => side (u r)) (2 * t)
  have hadd := range_true_add_false_card (fun r => side (u r)) (2 * t)
  rw [hw] at hsub
  have hT_range : ((Finset.range (2 * t)).filter (fun r => side (u r) = true)).card = t := by omega
  have hF_range : ((Finset.range (2 * t)).filter (fun r => side (u r) = false)).card = t := by omega
  have hbij : forall b : Bool,
      (S.filter (fun v => side v = b)).card =
        ((Finset.range (2 * t)).filter (fun r => side (u r) = b)).card := by
    intro b
    symm
    refine Finset.card_bij (fun r _ => u r) ?_ ?_ ?_
    . intro r hr
      have hr' := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr
        (And.intro ((hS _).mpr (Exists.intro r (And.intro (Finset.mem_range.mp hr'.1) rfl))) hr'.2)
    . intro r1 hr1 r2 hr2 heq
      exact hu_inj r1 r2 (Finset.mem_range.mp (Finset.mem_filter.mp hr1).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hr2).1) heq
    . intro v hv
      have hv' := Finset.mem_filter.mp hv
      cases (hS v).mp hv'.1 with
      | intro r hr =>
          exact Exists.intro r (Exists.intro (Finset.mem_filter.mpr
            (And.intro (Finset.mem_range.mpr hr.1) (by rw [hr.2]; exact hv'.2))) hr.2)
  rw [hbij true, hbij false]
  exact And.intro hT_range hF_range

/-- Converse helper: an exact balanced partition of size `m` on the image of `u : [0, 2*m) -> Fin N`
implies `walkSum (fun r => side (u r)) (2 * m) = 0`. -/
theorem walkSum_zero_of_exactPartition {N m : Nat} (u : Nat -> Fin N)
    (hu_inj : forall r1 r2, r1 < 2 * m -> r2 < 2 * m -> u r1 = u r2 -> r1 = r2)
    {S : Finset (Fin N)}
    (hS : forall v : Fin N, Membership.mem S v <-> exists r, r < 2 * m /\ u r = v)
    {yIdx zIdx : Fin m -> Fin N} (hp : IsExactPartition S yIdx zIdx)
    (side : Fin N -> Bool)
    (hsideY : forall a, side (yIdx a) = true)
    (hsideZ : forall b, side (zIdx b) = false) :
    walkSum (fun r => side (u r)) (2 * m) = 0 := by
  have hTcard : (S.filter (fun v => side v = true)).card = m := by
    symm
    rw [<- Fintype.card_fin m, <- Finset.card_univ]
    refine Finset.card_bij (fun a _ => yIdx a)
      (fun a _ => Finset.mem_filter.mpr (And.intro ((hp.2.2.2 _).mpr (Or.inl (Exists.intro a rfl))) (hsideY a)))
      (fun _ _ _ _ h => hp.1 h) (fun v hv => by
        have hv' := Finset.mem_filter.mp hv
        cases (hp.2.2.2 v).mp hv'.1 with
        | inl ha => cases ha with | intro a ha => exact Exists.intro a (Exists.intro (Finset.mem_univ a) ha)
        | inr hb => cases hb with | intro b hb =>
            have h1 := hsideZ b; rw [hb, hv'.2] at h1; exact False.elim (Bool.noConfusion h1))
  have hFcard : (S.filter (fun v => side v = false)).card = m := by
    symm
    rw [<- Fintype.card_fin m, <- Finset.card_univ]
    refine Finset.card_bij (fun b _ => zIdx b)
      (fun b _ => Finset.mem_filter.mpr (And.intro ((hp.2.2.2 _).mpr (Or.inr (Exists.intro b rfl))) (hsideZ b)))
      (fun _ _ _ _ h => hp.2.1 h) (fun v hv => by
        have hv' := Finset.mem_filter.mp hv
        cases (hp.2.2.2 v).mp hv'.1 with
        | inl ha => cases ha with | intro a ha =>
            have h1 := hsideY a; rw [ha, hv'.2] at h1; exact False.elim (Bool.noConfusion h1)
        | inr hb => cases hb with | intro b hb => exact Exists.intro b (Exists.intro (Finset.mem_univ b) hb))
  have hbij : forall b : Bool,
      ((Finset.range (2 * m)).filter (fun r => side (u r) = b)).card =
        (S.filter (fun v => side v = b)).card := by
    intro b
    refine Finset.card_bij (fun r _ => u r) ?_ ?_ ?_
    . intro r hr
      have hr' := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr
        (And.intro ((hS _).mpr (Exists.intro r (And.intro (Finset.mem_range.mp hr'.1) rfl))) hr'.2)
    . intro r1 hr1 r2 hr2 h
      exact hu_inj r1 r2 (Finset.mem_range.mp (Finset.mem_filter.mp hr1).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hr2).1) h
    . intro v hv
      have hv' := Finset.mem_filter.mp hv
      cases (hS v).mp hv'.1 with
      | intro r hr =>
          exact Exists.intro r (Exists.intro (Finset.mem_filter.mpr
            (And.intro (Finset.mem_range.mpr hr.1) (by rw [hr.2]; exact hv'.2))) hr.2)
  rw [walkSum_eq_sub_cards, hbij true, hbij false, hTcard, hFcard, sub_self]

/-- Shared Case-1 factoring helper: given an exact partition `(yIdx, zIdx)` of `S = {vi, vj} U S2`
where `vi != vj` lie on opposite sides and `S2` has cardinality `2 * m'`, nonzero determinant of
`q` on every balanced partition of `S2` implies nonzero determinant of `(1 + X vi * X vj) * q` on
`(yIdx, zIdx)`. -/
theorem blockPDMat_pair_factor_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {N m' : Nat}
    {S S2 : Finset (Fin N)} {I2 : Fin N -> Prop} {vi vj : Fin N} (hvivj : Ne vi vj)
    (hS2_sub : forall v, Membership.mem S2 v -> I2 v)
    (hdisj_i : Not (I2 vi)) (hdisj_j : Not (I2 vj))
    (hS2_card : S2.card = 2 * m')
    (hSunion : forall v, Membership.mem S v <-> (v = vi \/ v = vj) \/ Membership.mem S2 v)
    {yIdx zIdx : Fin (m' + 1) -> Fin N} (hp : IsExactPartition S yIdx zIdx)
    (hopp : Ne (decide (exists a, yIdx a = vi)) (decide (exists a, yIdx a = vj)))
    {q : MvPolynomial (Fin N) R} (hq_dep : DependsOnlyOn I2 q)
    (hq_det : forall (y2 z2 : Fin m' -> Fin N),
      IsExactPartition S2 y2 z2 -> Ne (blockPDMat y2 z2 q).det 0) :
    Ne (blockPDMat yIdx zIdx ((1 + MvPolynomial.X vi * MvPolynomial.X vj) * q)).det 0 := by
  let S1 : Finset (Fin N) := {vi, vj}
  let I1 : Fin N -> Prop := fun v => v = vi \/ v = vj
  let side : Fin N -> Bool := fun v => decide (exists a, yIdx a = v)
  have hopp' : Ne (side vi) (side vj) := hopp
  have hsideY : forall a, side (yIdx a) = true := fun a => decide_eq_true (Exists.intro a rfl)
  have hsideZ : forall b, side (zIdx b) = false := fun b =>
    decide_eq_false (fun hex => by cases hex with | intro a ha => exact hp.2.2.1 a b ha)
  have hdisj : forall v, I1 v -> I2 v -> False := fun v h1 h2 => by
    cases h1 with
    | inl h => rw [h] at h2; exact hdisj_i h2
    | inr h => rw [h] at h2; exact hdisj_j h2
  have hS1_sub : forall v, Membership.mem S1 v -> I1 v := fun v hv => by simpa [S1, I1] using hv
  have hSunion' : forall v, Membership.mem S v <-> Membership.mem S1 v \/ Membership.mem S2 v := by
    intro v; simpa [S1] using hSunion v
  have hT2 : (S2.filter (fun v => side v = true)).card = m' := by
    have hTall : (S.filter (fun v => side v = true)).card = m' + 1 := by
      symm; rw [<- Fintype.card_fin (m' + 1), <- Finset.card_univ]
      refine Finset.card_bij (fun a _ => yIdx a)
        (fun a _ => Finset.mem_filter.mpr (And.intro ((hp.2.2.2 _).mpr (Or.inl (Exists.intro a rfl))) (hsideY a)))
        (fun _ _ _ _ h => hp.1 h) (fun v hv => by
          have hv' := Finset.mem_filter.mp hv
          cases (hp.2.2.2 v).mp hv'.1 with
          | inl ha => cases ha with | intro a ha => exact Exists.intro a (Exists.intro (Finset.mem_univ a) ha)
          | inr hb => cases hb with | intro b hb =>
              have h1 := hsideZ b; rw [hb, hv'.2] at h1; exact False.elim (Bool.noConfusion h1))
    have hT1 : (S1.filter (fun v => side v = true)).card = 1 := by
      cases hsi : side vi <;> cases hsj : side vj
      . exact False.elim (hopp' (by rw [hsi, hsj]))
      . have hf : S1.filter (fun v => side v = true) = {vj} := by
          ext v; simp only [S1, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          . intro h; cases h.1 with
            | inl hv => rw [hv, hsi] at h; exact False.elim (Bool.noConfusion h.2)
            | inr hv => exact hv
          . intro hv; rw [hv]; exact And.intro (Or.inr rfl) hsj
        rw [hf, Finset.card_singleton]
      . have hf : S1.filter (fun v => side v = true) = {vi} := by
          ext v; simp only [S1, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          . intro h; cases h.1 with
            | inl hv => exact hv
            | inr hv => rw [hv, hsj] at h; exact False.elim (Bool.noConfusion h.2)
          . intro hv; rw [hv]; exact And.intro (Or.inl rfl) hsi
        rw [hf, Finset.card_singleton]
      . exact False.elim (hopp' (by rw [hsi, hsj]))
    have hd12 : Disjoint (S1.filter (fun v => side v = true)) (S2.filter (fun v => side v = true)) :=
      Finset.disjoint_left.mpr (fun v h1 h2 =>
        hdisj v (hS1_sub v (Finset.mem_filter.mp h1).1) (hS2_sub v (Finset.mem_filter.mp h2).1))
    have hu12 : S.filter (fun v => side v = true) =
        Union.union (S1.filter (fun v => side v = true)) (S2.filter (fun v => side v = true)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_union, hSunion' v]; tauto
    rw [hu12, Finset.card_union_of_disjoint hd12, hT1] at hTall
    omega
  have hF2 : (S2.filter (fun v => side v = false)).card = m' := by
    have hsplit : (S2.filter (fun v => side v = true)).card +
        (S2.filter (fun v => side v = false)).card = S2.card := by
      rw [<- Finset.card_union_of_disjoint]
      . congr 1; ext v; simp only [Finset.mem_union, Finset.mem_filter]; cases side v <;> simp
      . exact Finset.disjoint_left.mpr (fun v h1 h2 => by
          have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
          rw [a] at b; exact Bool.noConfusion b)
    omega
  cases exists_exactPartition_of_balanced S2 side hT2 hF2 with | intro y2 hy2 =>
  cases hy2 with | intro z2 hz2 =>
  have hdep1 : DependsOnlyOn I1 (1 + MvPolynomial.X vi * MvPolynomial.X vj : MvPolynomial (Fin N) R) :=
    dependsOnlyOn_add (dependsOnlyOn_one I1)
      (dependsOnlyOn_mul (dependsOnlyOn_X (P := I1) (Or.inl rfl)) (dependsOnlyOn_X (P := I1) (Or.inr rfl)))
  have hY2_in : forall a, exists a0, yIdx a0 = y2 a := fun a => by
    have h := hz2.2.1 a; simp only [side, decide_eq_true_eq] at h; exact h
  have hZ2_in : forall b, exists b0, zIdx b0 = z2 b := fun b => by
    have hm : Membership.mem S (z2 b) :=
      (hSunion' _).mpr (Or.inr ((hz2.1.2.2.2 _).mpr (Or.inr (Exists.intro b rfl))))
    cases (hp.2.2.2 _).mp hm with
    | inl ha =>
        have h := hz2.2.2 b; simp only [side, decide_eq_false_iff_not] at h; exact False.elim (h ha)
    | inr hb => exact hb
  cases hsi : side vi
  . have hsj : side vj = true := by
      cases hsj' : side vj
      . exact False.elim (hopp' (by rw [hsi, hsj']))
      . rfl
    have hviZ : exists b0, zIdx b0 = vi := by
      cases (hp.2.2.2 vi).mp ((hSunion vi).mpr (Or.inl (Or.inl rfl))) with
      | inl ha => simp only [side, decide_eq_false_iff_not] at hsi; exact False.elim (hsi ha)
      | inr hb => exact hb
    have hvjY : exists a0, yIdx a0 = vj := by simp only [side, decide_eq_true_eq] at hsj; exact hsj
    have hp1 : IsExactPartition S1 (fun _ : Fin 1 => vj) (fun _ : Fin 1 => vi) := by
      refine And.intro (fun _ _ _ => Fin.ext (by omega)) (And.intro (fun _ _ _ => Fin.ext (by omega))
        (And.intro (fun _ _ h => hvivj h.symm) (fun v => ?_)))
      simp only [S1, Finset.mem_insert, Finset.mem_singleton]
      exact Iff.intro
        (fun h => h.elim (fun h1 => Or.inr (Exists.intro 0 h1.symm)) (fun h2 => Or.inl (Exists.intro 0 h2.symm)))
        (fun h => h.elim (fun h1 => by cases h1 with | intro _ h1 => exact Or.inr h1.symm)
          (fun h2 => by cases h2 with | intro _ h2 => exact Or.inl h2.symm))
    have hdet1 : Ne (blockPDMat (fun _ : Fin 1 => vj) (fun _ : Fin 1 => vi)
        (1 + MvPolynomial.X vi * MvPolynomial.X vj : MvPolynomial (Fin N) R)).det 0 := by
      rw [mul_comm (MvPolynomial.X vi) (MvPolynomial.X vj)]
      exact blockPDMat_one_add_mul_X_det_ne_zero (fun h => hvivj h.symm)
    exact blockPDMat_split_det_ne_zero hdisj hS1_sub hS2_sub hSunion' hp hp1 hz2.1
      (fun _ => hvjY) (fun _ => hviZ) hY2_in hZ2_in hdep1 hq_dep hdet1 (hq_det y2 z2 hz2.1)
  . have hsj : side vj = false := by
      cases hsj' : side vj
      . rfl
      . exact False.elim (hopp' (by rw [hsi, hsj']))
    have hviY : exists a0, yIdx a0 = vi := by simp only [side, decide_eq_true_eq] at hsi; exact hsi
    have hvjZ : exists b0, zIdx b0 = vj := by
      cases (hp.2.2.2 vj).mp ((hSunion vj).mpr (Or.inl (Or.inr rfl))) with
      | inl ha => simp only [side, decide_eq_false_iff_not] at hsj; exact False.elim (hsj ha)
      | inr hb => exact hb
    have hp1 : IsExactPartition S1 (fun _ : Fin 1 => vi) (fun _ : Fin 1 => vj) := by
      refine And.intro (fun _ _ _ => Fin.ext (by omega)) (And.intro (fun _ _ _ => Fin.ext (by omega))
        (And.intro (fun _ _ h => hvivj h) (fun v => ?_)))
      simp only [S1, Finset.mem_insert, Finset.mem_singleton]
      exact Iff.intro
        (fun h => h.elim (fun h1 => Or.inl (Exists.intro 0 h1.symm)) (fun h2 => Or.inr (Exists.intro 0 h2.symm)))
        (fun h => h.elim (fun h1 => by cases h1 with | intro _ h1 => exact Or.inl h1.symm)
          (fun h2 => by cases h2 with | intro _ h2 => exact Or.inr h2.symm))
    exact blockPDMat_split_det_ne_zero hdisj hS1_sub hS2_sub hSunion' hp hp1 hz2.1
      (fun _ => hviY) (fun _ => hvjZ) hY2_in hZ2_in hdep1 hq_dep
      (blockPDMat_one_add_mul_X_det_ne_zero hvivj) (hq_det y2 z2 hz2.1)

/-- Shared Case-2 walk-splitting helper: given a balanced walk `u` of length `2 * m` splitting at
`2 * t` into disjoint sets `S1` and `S2`, nonzero determinants of `p` on `S1` and `q` on `S2` imply
nonzero determinant of `p * q` on `S`. -/
theorem blockPDMat_walk_factor_det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {N m t : Nat}
    (ht : t <= m) {S S1 S2 : Finset (Fin N)} {I1 I2 : Fin N -> Prop}
    (hdisj : forall v, I1 v -> I2 v -> False)
    (hS1_sub : forall v, Membership.mem S1 v -> I1 v)
    (hS2_sub : forall v, Membership.mem S2 v -> I2 v)
    (hSunion : forall v, Membership.mem S v <-> Membership.mem S1 v \/ Membership.mem S2 v)
    (u : Nat -> Fin N)
    (hu_inj : forall r1 r2, r1 < 2 * m -> r2 < 2 * m -> u r1 = u r2 -> r1 = r2)
    (hS1u : forall v : Fin N, Membership.mem S1 v <-> exists r, r < 2 * t /\ u r = v)
    (hS2u : forall v : Fin N, Membership.mem S2 v <-> exists r, r < 2 * (m - t) /\ u (2 * t + r) = v)
    {yIdx zIdx : Fin m -> Fin N} (hp : IsExactPartition S yIdx zIdx)
    (hwalk_all : walkSum (fun r => decide (exists a, yIdx a = u r)) (2 * m) = 0)
    (hwalk_pref : walkSum (fun r => decide (exists a, yIdx a = u r)) (2 * t) = 0)
    {p q : MvPolynomial (Fin N) R} (hp_dep : DependsOnlyOn I1 p) (hq_dep : DependsOnlyOn I2 q)
    (hp_det : forall y1 z1 : Fin t -> Fin N, IsExactPartition S1 y1 z1 -> Ne (blockPDMat y1 z1 p).det 0)
    (hq_det : forall y2 z2 : Fin (m - t) -> Fin N, IsExactPartition S2 y2 z2 -> Ne (blockPDMat y2 z2 q).det 0) :
    Ne (blockPDMat yIdx zIdx (p * q)).det 0 := by
  let side : Fin N -> Bool := fun v => decide (exists a, yIdx a = v)
  have hwalk2 : walkSum (fun r => side (u (2 * t + r))) (2 * (m - t)) = 0 := by
    have htot := walkSum_add (fun r => side (u r)) (2 * t) (2 * (m - t))
    have hadd_eq : 2 * t + 2 * (m - t) = 2 * m := by omega
    rw [hadd_eq, hwalk_all, hwalk_pref, zero_add] at htot
    exact htot.symm
  have hbal1 := balanced_counts_of_walkSum_zero u
    (fun r1 r2 hr1 hr2 h => hu_inj r1 r2 (by omega) (by omega) h) side S1 hS1u hwalk_pref
  have hbal2 := balanced_counts_of_walkSum_zero (fun r => u (2 * t + r))
    (fun r1 r2 hr1 hr2 h => by have := hu_inj (2 * t + r1) (2 * t + r2) (by omega) (by omega) h; omega)
    side S2 hS2u hwalk2
  cases exists_exactPartition_of_balanced S1 side hbal1.1 hbal1.2 with | intro y1 hy1 =>
  cases hy1 with | intro z1 hz1 =>
  cases exists_exactPartition_of_balanced S2 side hbal2.1 hbal2.2 with | intro y2 hy2 =>
  cases hy2 with | intro z2 hz2 =>
  have hY1 : forall a, exists a0, yIdx a0 = y1 a := fun a => by
    have h := hz1.2.1 a; simp only [side, decide_eq_true_eq] at h; exact h
  have hZ1 : forall b, exists b0, zIdx b0 = z1 b := fun b => by
    have hm : Membership.mem S (z1 b) :=
      (hSunion _).mpr (Or.inl ((hz1.1.2.2.2 _).mpr (Or.inr (Exists.intro b rfl))))
    cases (hp.2.2.2 _).mp hm with
    | inl ha =>
        have h := hz1.2.2 b; simp only [side, decide_eq_false_iff_not] at h; exact False.elim (h ha)
    | inr hb => exact hb
  have hY2 : forall a, exists a0, yIdx a0 = y2 a := fun a => by
    have h := hz2.2.1 a; simp only [side, decide_eq_true_eq] at h; exact h
  have hZ2 : forall b, exists b0, zIdx b0 = z2 b := fun b => by
    have hm : Membership.mem S (z2 b) :=
      (hSunion _).mpr (Or.inr ((hz2.1.2.2.2 _).mpr (Or.inr (Exists.intro b rfl))))
    cases (hp.2.2.2 _).mp hm with
    | inl ha =>
        have h := hz2.2.2 b; simp only [side, decide_eq_false_iff_not] at h; exact False.elim (h ha)
    | inr hb => exact hb
  exact blockPDMat_split_det_ne_zero hdisj hS1_sub hS2_sub hSunion hp hz1.1 hz2.1
    hY1 hZ1 hY2 hZ2 hp_dep hq_dep (hp_det y1 z1 hz1.1) (hq_det y2 z2 hz2.1)

/-- Cardinality of `intervalFinset N i len` equals `len` whenever `i + len <= N`. -/
theorem card_intervalFinset (N i len : Nat) (h : i + len <= N) :
    (intervalFinset N i len).card = len := by
  trans (Finset.univ : Finset (Fin len)).card
  . symm
    refine Finset.card_bij (fun r _ => Fin.mk (i + r.val) (by omega))
      (fun r _ => by simp [intervalFinset])
      (fun r1 _ r2 _ heq => Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega))
      (fun v hv => by
        simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact Exists.intro (Fin.mk (v.val - i) (by omega))
          (Exists.intro (Finset.mem_univ _) (Fin.ext (by dsimp only; omega))))
  . simp [Fintype.card_fin]

/-- Even-length top-weight killing specialization for `intervalPoly F N (2 * (m' + 1)) i`. -/
theorem map_zeroWHom_intervalPoly_even (F : Type*) [CommSemiring F] (N m' i : Nat)
    (hiN : i + 2 * (m' + 1) <= N) :
    let j := i + 2 * m' + 1
    let kill : WIdx N -> Bool := fun w => decide (w.1.val = i /\ w.2.2.val = j)
    MvPolynomial.map (zeroWHom F kill) (intervalPoly F N (2 * (m' + 1)) i) =
      (1 + MvPolynomial.X (Fin.mk i (by omega)) * MvPolynomial.X (Fin.mk j (by omega))) *
        intervalPoly F N (2 * m') (i + 1) := by
  intro j kill
  have hiLt : i < N := by omega
  have hjLt : j < N := by omega
  have hlen2 : 2 * (m' + 1) = 2 * m' + 2 := by omega
  rw [hlen2, intervalPoly]
  have hev : (2 * m' + 2) % 2 = 0 := by omega
  simp only [hev, ite_true, map_add, map_mul, map_one, map_sum]
  have hxi : MvPolynomial.map (zeroWHom F kill) (xVar F N i) = MvPolynomial.X (Fin.mk i hiLt) := by
    simp [xVar, hiLt]
  have hxj : MvPolynomial.map (zeroWHom F kill) (xVar F N (i + 2 * m' + 1)) =
      MvPolynomial.X (Fin.mk j hjLt) := by
    simp [xVar, hjLt, j]
  have hinner : MvPolynomial.map (zeroWHom F kill) (intervalPoly F N (2 * m') (i + 1)) =
      intervalPoly F N (2 * m') (i + 1) :=
    map_zeroWHom_of_not_killed kill (polyDependsOnlyOnW_mono
      (fun w hw => by simp only [kill, decide_eq_false_iff_not]; omega)
      (intervalPoly_dependsOnlyOn_W F N (2 * m') (i + 1)))
  have hsum0 : Finset.sum (Finset.univ : Finset (Fin (2 * m' / 2))) (fun s =>
      MvPolynomial.map (zeroWHom F kill)
        (MvPolynomial.C (wCoeff F N i (i + 2 * (s.val + 1) - 1) (i + 2 * m' + 1))) *
      MvPolynomial.map (zeroWHom F kill) (intervalPoly F N (2 * (s.val + 1)) i) *
      MvPolynomial.map (zeroWHom F kill)
        (intervalPoly F N (2 * m' + 2 - 2 * (s.val + 1)) (i + 2 * (s.val + 1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    have hlLt : i + 2 * (s.val + 1) - 1 < N := by omega
    have hj' : i + 2 * m' + 1 < N := hjLt
    have hkillW : zeroWHom F kill (wCoeff F N i (i + 2 * (s.val + 1) - 1) (i + 2 * m' + 1)) = 0 := by
      have hw : i < N /\ i + 2 * (s.val + 1) - 1 < N /\ i + 2 * m' + 1 < N :=
        And.intro hiLt (And.intro hlLt hj')
      unfold wCoeff
      simp only [hw]
      exact zeroWHom_X_true F kill (by simp [kill, j])
    rw [MvPolynomial.map_C, hkillW, map_zero, zero_mul, zero_mul]
  rw [hxi, hxj, hinner, hsum0, add_zero]

/-- Odd-length top-weight killing specialization for `intervalPoly F N (2 * (m' + 1) + 1) i`. -/
theorem map_zeroWHom_intervalPoly_odd (F : Type*) [CommSemiring F] (N m' i : Nat)
    (hiN : i + (2 * (m' + 1) + 1) <= N) :
    let j := i + 2 * m' + 2
    let kill : WIdx N -> Bool := fun w => decide (w.1.val = i /\ w.2.2.val = j)
    MvPolynomial.map (zeroWHom F kill) (intervalPoly F N (2 * (m' + 1) + 1) i) =
      (1 + MvPolynomial.X (Fin.mk i (by omega)) * MvPolynomial.X (Fin.mk j (by omega))) *
        intervalPoly F N (2 * m' + 1) (i + 1) := by
  intro j kill
  have hiLt : i < N := by omega
  have hjLt : j < N := by omega
  have hlen2 : 2 * (m' + 1) + 1 = (2 * m' + 1) + 2 := by omega
  have hodd : Not (((2 * m' + 1) + 2) % 2 = 0) := by omega
  rw [hlen2, intervalPoly]
  simp only [hodd, ite_false, map_add, map_mul, map_one, map_sum]
  have hxi : MvPolynomial.map (zeroWHom F kill) (xVar F N i) = MvPolynomial.X (Fin.mk i hiLt) := by
    simp [xVar, hiLt]
  have hxj : MvPolynomial.map (zeroWHom F kill) (xVar F N (i + (2 * m' + 1) + 1)) =
      MvPolynomial.X (Fin.mk j hjLt) := by
    have hjeq : i + (2 * m' + 1) + 1 = j := by simp only [j]; omega
    rw [hjeq]; simp [xVar, hjLt]
  have hinner : MvPolynomial.map (zeroWHom F kill) (intervalPoly F N (2 * m' + 1) (i + 1)) =
      intervalPoly F N (2 * m' + 1) (i + 1) :=
    map_zeroWHom_of_not_killed kill (polyDependsOnlyOnW_mono
      (fun w hw => by simp only [kill, decide_eq_false_iff_not]; omega)
      (intervalPoly_dependsOnlyOn_W F N (2 * m' + 1) (i + 1)))
  have hsum0 : Finset.sum (Finset.univ : Finset (Fin (2 * m' + 2))) (fun s =>
      MvPolynomial.map (zeroWHom F kill)
        (MvPolynomial.C (wCoeff F N i (i + (s.val + 1) - 1) (i + (2 * m' + 1) + 1))) *
      MvPolynomial.map (zeroWHom F kill) (intervalPoly F N (s.val + 1) i) *
      MvPolynomial.map (zeroWHom F kill)
        (intervalPoly F N ((2 * m' + 1) + 2 - (s.val + 1)) (i + (s.val + 1)))) = 0 := by
    apply Finset.sum_eq_zero
    intro s _
    have hlLt : i + (s.val + 1) - 1 < N := by omega
    have hjeq : i + (2 * m' + 1) + 1 = j := by simp only [j]; omega
    have hkillW : zeroWHom F kill (wCoeff F N i (i + (s.val + 1) - 1) (i + (2 * m' + 1) + 1)) = 0 := by
      rw [hjeq]; simp only [wCoeff, hiLt, hlLt, hjLt, and_self, dite_true]
      exact zeroWHom_X_true F kill (by simp [kill])
    rw [MvPolynomial.map_C, hkillW, map_zero, zero_mul, zero_mul]
  rw [hxi, hxj, hinner, hsum0, add_zero]

/-- Even-length leading-`w` term isolation for `intervalPoly F N (2 * (m' + 1)) i`. -/
theorem intervalPoly_even_isolate_det_ne_zero (F : Type*) [Field F] (N m' i t : Nat)
    (hiN : i + 2 * (m' + 1) <= N) (ht1 : 1 <= t) (ht2 : t <= m')
    (yIdx zIdx : Fin (m' + 1) -> Fin N)
    (hdet : Ne (blockPDMat yIdx zIdx
      (intervalPoly F N (2 * t) i * intervalPoly F N (2 * (m' + 1 - t)) (i + 2 * t))).det 0) :
    Ne (blockPDMat yIdx zIdx (intervalPoly F N (2 * (m' + 1)) i)).det 0 := by
  let j := i + 2 * m' + 1
  have hiLt : i < N := by omega
  have hjLt : j < N := by omega
  let sStar : Fin (2 * m' / 2) := Fin.mk (t - 1) (by omega)
  let lStar : Nat := i + 2 * t - 1
  have hlLt : lStar < N := by omega
  let wStar : WIdx N := Prod.mk (Fin.mk i hiLt) (Prod.mk (Fin.mk lStar hlLt) (Fin.mk j hjLt))
  let P1 := intervalPoly F N (2 * t) i * intervalPoly F N (2 * (m' + 1 - t)) (i + 2 * t)
  let P0 := (1 + xVar F N i * xVar F N j) * intervalPoly F N (2 * m') (i + 1) +
    Finset.sum ((Finset.univ : Finset (Fin (2 * m' / 2))).erase sStar) (fun s =>
      let ts := 2 * (s.val + 1)
      MvPolynomial.C (wCoeff F N i (i + ts - 1) j) *
        intervalPoly F N ts i * intervalPoly F N (2 * m' + 2 - ts) (i + ts))
  have hdecomp : intervalPoly F N (2 * (m' + 1)) i = P0 + MvPolynomial.C (MvPolynomial.X wStar) * P1 := by
    have hlen2 : 2 * (m' + 1) = 2 * m' + 2 := by omega
    rw [hlen2, intervalPoly]
    have hev : (2 * m' + 2) % 2 = 0 := by omega
    simp only [hev, ite_true]
    rw [<- Finset.add_sum_erase _ _ (Finset.mem_univ sStar)]
    have ht_eq : 2 * (sStar.val + 1) = 2 * t := by simp only [sStar]; omega
    have hrem : 2 * m' + 2 - 2 * t = 2 * (m' + 1 - t) := by omega
    have hl_eq : i + 2 * (sStar.val + 1) - 1 = lStar := by simp only [sStar, lStar]; omega
    have hw : wCoeff F N i lStar (i + 2 * m' + 1) = MvPolynomial.X wStar := by
      have hwb : i < N /\ lStar < N /\ i + 2 * m' + 1 < N := And.intro hiLt (And.intro hlLt hjLt)
      unfold wCoeff; simp only [hwb]; rfl
    rw [hl_eq, ht_eq, hrem, hw]
    simp only [P0, P1, j]
    ring
  have hP0_dep : PolyDependsOnlyOnW (fun w => Ne w wStar) P0 := by
    apply polyDependsOnlyOnW_add
    . apply polyDependsOnlyOnW_mul
      . apply polyDependsOnlyOnW_add (polyDependsOnlyOnW_one (fun w => Ne w wStar))
        apply polyDependsOnlyOnW_mul
        . unfold xVar; simp only [hiLt, dite_true]; exact polyDependsOnlyOnW_X (fun w => Ne w wStar) _
        . unfold xVar; simp only [hjLt, dite_true]; exact polyDependsOnlyOnW_X (fun w => Ne w wStar) _
      . exact polyDependsOnlyOnW_mono
          (fun w hw hEq => by rw [hEq] at hw; simp only [wStar] at hw; omega)
          (intervalPoly_dependsOnlyOn_W F N (2 * m') (i + 1))
    . apply polyDependsOnlyOnW_finset_sum
      intro s hs
      have hsne : Ne s sStar := (Finset.mem_erase.mp hs).1
      apply polyDependsOnlyOnW_mul
      . apply polyDependsOnlyOnW_mul
        . apply polyDependsOnlyOnW_C
          unfold wCoeff
          by_cases hw : i < N /\ i + 2 * (s.val + 1) - 1 < N /\ j < N
          . simp only [hw]
            exact dependsOnlyOnW_X (fun hEq => by
              have hmid := congrArg (fun p : WIdx N => p.2.1.val) hEq
              simp only [wStar, lStar] at hmid; exact hsne (Fin.ext (by simp only [sStar]; omega)))
          . simp only [hw, dite_false]; exact dependsOnlyOnW_zero _
        . exact polyDependsOnlyOnW_mono
            (fun w hw hEq => by rw [hEq] at hw; simp only [wStar, j] at hw; omega)
            (intervalPoly_dependsOnlyOn_W F N (2 * (s.val + 1)) i)
      . exact polyDependsOnlyOnW_mono
          (fun w hw hEq => by rw [hEq] at hw; simp only [wStar] at hw; omega)
          (intervalPoly_dependsOnlyOn_W F N (2 * m' + 2 - 2 * (s.val + 1)) (i + 2 * (s.val + 1)))
  have hP1_dep : PolyDependsOnlyOnW (fun w => Ne w wStar) P1 :=
    polyDependsOnlyOnW_mul
      (polyDependsOnlyOnW_mono (fun w hw hEq => by rw [hEq] at hw; simp only [wStar, j] at hw; omega)
        (intervalPoly_dependsOnlyOn_W F N (2 * t) i))
      (polyDependsOnlyOnW_mono (fun w hw hEq => by rw [hEq] at hw; simp only [wStar] at hw; omega)
        (intervalPoly_dependsOnlyOn_W F N (2 * (m' + 1 - t)) (i + 2 * t)))
  rw [hdecomp, blockPDMat_add, blockPDMat_C_mul]
  exact det_add_smul_ne_zero (splitVarHom F wStar) (MvPolynomial.X wStar)
    (splitVarHom_X_self F wStar) (blockPDMat yIdx zIdx P0) (blockPDMat yIdx zIdx P1)
    (fun _ _ => splitVarHom_apply_of_not_dep F wStar (hP0_dep _))
    (fun _ _ => splitVarHom_apply_of_not_dep F wStar (hP1_dep _)) hdet

/-- Odd-length leading-`w` term isolation for `pderiv vk (intervalPoly F N (2 * (m' + 1) + 1) i)`. -/
theorem intervalPoly_odd_isolate_det_ne_zero (F : Type*) [Field F] (N m' i : Nat) (vk : Fin N)
    (hiN : i + (2 * (m' + 1) + 1) <= N) (sStar : Fin (2 * m' + 2))
    (yIdx zIdx : Fin (m' + 1) -> Fin N)
    (hdet : Ne (blockPDMat yIdx zIdx
      (MvPolynomial.pderiv vk
        (intervalPoly F N (sStar.val + 1) i *
          intervalPoly F N (2 * m' + 3 - (sStar.val + 1)) (i + (sStar.val + 1))))).det 0) :
    Ne (blockPDMat yIdx zIdx (MvPolynomial.pderiv vk (intervalPoly F N (2 * (m' + 1) + 1) i))).det 0 := by
  let j := i + 2 * m' + 2
  have hiLt : i < N := by omega
  have hjLt : j < N := by omega
  let lStar := i + sStar.val
  have hlLt : lStar < N := by omega
  let wStar : WIdx N := Prod.mk (Fin.mk i hiLt) (Prod.mk (Fin.mk lStar hlLt) (Fin.mk j hjLt))
  let t := sStar.val + 1
  let P1 := intervalPoly F N t i * intervalPoly F N (2 * m' + 3 - t) (i + t)
  let P0 := (1 + xVar F N i * xVar F N j) * intervalPoly F N (2 * m' + 1) (i + 1) +
    Finset.sum ((Finset.univ : Finset (Fin (2 * m' + 2))).erase sStar) (fun s =>
      let ts := s.val + 1
      MvPolynomial.C (wCoeff F N i (i + ts - 1) j) *
        intervalPoly F N ts i * intervalPoly F N (2 * m' + 3 - ts) (i + ts))
  have hdecomp : intervalPoly F N (2 * (m' + 1) + 1) i =
      P0 + MvPolynomial.C (MvPolynomial.X wStar) * P1 := by
    have hlen2 : 2 * (m' + 1) + 1 = (2 * m' + 1) + 2 := by omega
    have hodd : Not (((2 * m' + 1) + 2) % 2 = 0) := by omega
    rw [hlen2, intervalPoly]
    simp only [hodd, ite_false]
    rw [<- Finset.add_sum_erase _ _ (Finset.mem_univ sStar)]
    have hl_eq : i + (sStar.val + 1) - 1 = lStar := by simp only [lStar]; omega
    have hj_eq : i + (2 * m' + 1) + 1 = j := by simp only [j]; omega
    have hw : wCoeff F N i lStar j = MvPolynomial.X wStar := by
      simp only [wCoeff, hiLt, hlLt, hjLt, and_self, dite_true, wStar]
    rw [hl_eq, hj_eq, hw]
    simp only [P0, P1, t, j]
    ring
  have hpderiv_eq : MvPolynomial.pderiv vk (intervalPoly F N (2 * (m' + 1) + 1) i) =
      MvPolynomial.pderiv vk P0 + MvPolynomial.C (MvPolynomial.X wStar) * MvPolynomial.pderiv vk P1 := by
    rw [hdecomp, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add]
  have hP0_dep : PolyDependsOnlyOnW (fun w => Ne w wStar) (MvPolynomial.pderiv vk P0) := by
    apply polyDependsOnlyOnW_pderiv
    apply polyDependsOnlyOnW_add
    . apply polyDependsOnlyOnW_mul
      . apply polyDependsOnlyOnW_add (polyDependsOnlyOnW_one (fun w => Ne w wStar))
        apply polyDependsOnlyOnW_mul
        . unfold xVar; simp only [hiLt, dite_true]; exact polyDependsOnlyOnW_X (fun w => Ne w wStar) _
        . unfold xVar; simp only [hjLt, dite_true]; exact polyDependsOnlyOnW_X (fun w => Ne w wStar) _
      . exact polyDependsOnlyOnW_mono
          (fun w hw hEq => by rw [hEq] at hw; simp only [wStar] at hw; omega)
          (intervalPoly_dependsOnlyOn_W F N (2 * m' + 1) (i + 1))
    . apply polyDependsOnlyOnW_finset_sum
      intro s hs
      have hsne : Ne s sStar := (Finset.mem_erase.mp hs).1
      apply polyDependsOnlyOnW_mul
      . apply polyDependsOnlyOnW_mul
        . apply polyDependsOnlyOnW_C
          unfold wCoeff
          by_cases hw : i < N /\ i + (s.val + 1) - 1 < N /\ j < N
          . simp only [hw]
            exact dependsOnlyOnW_X (fun hEq => by
              have hmid := congrArg (fun p : WIdx N => p.2.1.val) hEq
              simp only [wStar, lStar] at hmid; exact hsne (Fin.ext (by omega)))
          . simp only [hw, dite_false]; exact dependsOnlyOnW_zero _
        . exact polyDependsOnlyOnW_mono
            (fun w hw hEq => by rw [hEq] at hw; simp only [wStar, j] at hw; omega)
            (intervalPoly_dependsOnlyOn_W F N (s.val + 1) i)
      . exact polyDependsOnlyOnW_mono
          (fun w hw hEq => by rw [hEq] at hw; simp only [wStar] at hw; omega)
          (intervalPoly_dependsOnlyOn_W F N (2 * m' + 3 - (s.val + 1)) (i + (s.val + 1)))
  have hP1_dep : PolyDependsOnlyOnW (fun w => Ne w wStar) (MvPolynomial.pderiv vk P1) :=
    polyDependsOnlyOnW_pderiv vk (polyDependsOnlyOnW_mul
      (polyDependsOnlyOnW_mono (fun w hw hEq => by rw [hEq] at hw; simp only [wStar, j] at hw; omega)
        (intervalPoly_dependsOnlyOn_W F N t i))
      (polyDependsOnlyOnW_mono (fun w hw hEq => by rw [hEq] at hw; simp only [wStar] at hw; omega)
        (intervalPoly_dependsOnlyOn_W F N (2 * m' + 3 - t) (i + t))))
  rw [hpderiv_eq, blockPDMat_add, blockPDMat_C_mul]
  exact det_add_smul_ne_zero (splitVarHom F wStar) (MvPolynomial.X wStar)
    (splitVarHom_X_self F wStar)
    (blockPDMat yIdx zIdx (MvPolynomial.pderiv vk P0))
    (blockPDMat yIdx zIdx (MvPolynomial.pderiv vk P1))
    (fun _ _ => splitVarHom_apply_of_not_dep F wStar (hP0_dep _))
    (fun _ _ => splitVarHom_apply_of_not_dep F wStar (hP1_dep _)) hdet

/-- Unified even-and-odd full-rank induction in `R = MvPolynomial (WIdx N) F` (Theorem 1 and
Appendix A Claim 3, completely self-contained without external black boxes). -/
theorem intervalPoly_full_rank_det_ne_zero (F : Type*) [Field F] (N : Nat) :
    forall len : Nat,
      (forall (m i : Nat), len = 2 * m -> i + 2 * m <= N ->
        forall (yIdx zIdx : Fin m -> Fin N),
          IsExactPartition (intervalFinset N i (2 * m)) yIdx zIdx ->
          Ne (blockPDMat yIdx zIdx (intervalPoly F N (2 * m) i)).det 0) /\
      (forall (m i k : Nat) (hkN : k < N),
        len = 2 * m + 1 -> i + (2 * m + 1) <= N -> i <= k -> k < i + (2 * m + 1) ->
        forall (yIdx zIdx : Fin m -> Fin N),
          IsExactPartition ((intervalFinset N i (2 * m + 1)).erase (Fin.mk k hkN)) yIdx zIdx ->
          Ne (blockPDMat yIdx zIdx
            (MvPolynomial.pderiv (Fin.mk k hkN) (intervalPoly F N (2 * m + 1) i))).det 0) := by
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
      constructor
      . intro m i hlen hiN yIdx zIdx hp
        cases m with
        | zero =>
            simp only [Nat.mul_zero, intervalPoly]
            exact blockPDMat_one_det_ne_zero yIdx zIdx
        | succ m' =>
            let j := i + 2 * m' + 1
            have hiLt : i < N := by omega
            have hjLt : j < N := by omega
            let vi : Fin N := Fin.mk i hiLt
            let vj : Fin N := Fin.mk j hjLt
            have hvivj : Ne vi vj := fun h => by have := congrArg Fin.val h; simp only [vi, vj, j] at this; omega
            let side : Fin N -> Bool := fun v => decide (exists a, yIdx a = v)
            by_cases hopp : Ne (side vi) (side vj)
            . let kill : WIdx N -> Bool := fun w => decide (w.1.val = i /\ w.2.2.val = j)
              apply det_ne_zero_of_map_det_ne_zero (zeroWHom F kill)
              rw [<- blockPDMat_map, map_zeroWHom_intervalPoly_even F N m' i hiN]
              exact blockPDMat_pair_factor_det_ne_zero
                (I2 := fun v => i + 1 <= v.val /\ v.val < i + 1 + 2 * m')
                hvivj (fun v hv => by simpa [intervalFinset] using hv)
                (by simp only [vi]; omega) (by simp only [vj, j]; omega)
                (card_intervalFinset N (i + 1) (2 * m') (by omega))
                (fun v => by
                  simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and]
                  constructor
                  . intro hv
                    by_cases h1 : v = vi
                    . exact Or.inl (Or.inl h1)
                    . by_cases h2 : v = vj
                      . exact Or.inl (Or.inr h2)
                      . have n1 : Ne v.val i := fun h => h1 (Fin.ext h)
                        have n2 : Ne v.val j := fun h => h2 (Fin.ext h)
                        exact Or.inr (by omega)
                  . intro hv; cases hv with
                    | inl h => cases h with
                      | inl h1 => rw [h1]; simp only [vi]; omega
                      | inr h2 => rw [h2]; simp only [vj, j]; omega
                    | inr h => omega)
                hp hopp (intervalPoly_dependsOnlyOn_X F N (2 * m') (i + 1))
                (fun y2 z2 hp2 => (ih (2 * m') (by omega)).1 m' (i + 1) rfl (by omega) y2 z2 hp2)
            . have hsame : side vi = side vj := Classical.byContradiction hopp
              let u : Nat -> Fin N := fun r => if hr : i + r < N then Fin.mk (i + r) hr else vi
              have hu_inj : forall r1 r2, r1 < 2 * (m' + 1) -> r2 < 2 * (m' + 1) -> u r1 = u r2 -> r1 = r2 := by
                intro r1 r2 hr1 hr2 h
                have h1 : i + r1 < N := by omega
                have h2 : i + r2 < N := by omega
                simp only [u, h1, h2, dite_true] at h
                have := congrArg Fin.val h; dsimp only at this; omega
              have hSu : forall v : Fin N,
                  Membership.mem (intervalFinset N i (2 * (m' + 1))) v <-> exists r, r < 2 * (m' + 1) /\ u r = v := by
                intro v; simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                . intro hv
                  refine Exists.intro (v.val - i) (And.intro (by omega) ?_)
                  have hlt : i + (v.val - i) < N := by omega
                  simp only [u, hlt, dite_true]; exact Fin.ext (by dsimp only; omega)
                . intro hr; cases hr with | intro r hr =>
                  have hlt : i + r < N := by omega
                  simp only [u, hlt, dite_true] at hr; rw [<- hr.2]; dsimp only; omega
              have hbal : walkSum (fun r => side (u r)) (2 * (m' + 1)) = 0 :=
                walkSum_zero_of_exactPartition u hu_inj hSu hp side
                  (fun a => decide_eq_true (Exists.intro a rfl))
                  (fun b => decide_eq_false (fun hex => by cases hex with | intro a ha => exact hp.2.2.1 a b ha))
              have hu0 : u 0 = vi := by simp [u, hiLt, vi]
              have hulast : u (2 * (m' + 1) - 1) = vj := by
                have hlt : i + (2 * (m' + 1) - 1) < N := by omega
                simp only [u, hlt, dite_true]; exact Fin.ext (by simp only [vj, j]; omega)
              have hm2 : 2 <= m' + 1 := by
                by_cases hm1 : m' = 0
                . exfalso; subst hm1
                  have h2 : walkSum (fun r => side (u r)) 2 = boolSign (side (u 0)) + boolSign (side (u 1)) := by
                    rw [show (2 : Nat) = 0 + 1 + 1 from rfl, walkSum_succ, walkSum_succ, walkSum_zero, zero_add]
                  rw [show 2 * (0 + 1) = 2 from rfl, h2, hu0, hulast, hsame] at hbal
                  cases side vj <;> simp [boolSign] at hbal <;> omega
                . omega
              cases even_balanced_walk_split (fun r => side (u r)) (m' + 1) hm2 hbal
                  (by rw [hu0, hulast]; exact hsame) with
              | intro t ht =>
                  apply intervalPoly_even_isolate_det_ne_zero F N m' i t hiN ht.1 (by omega) yIdx zIdx
                  exact blockPDMat_walk_factor_det_ne_zero (by omega)
                    (I1 := fun v => i <= v.val /\ v.val < i + 2 * t)
                    (I2 := fun v => i + 2 * t <= v.val /\ v.val < i + 2 * t + 2 * (m' + 1 - t))
                    (fun _ h1 h2 => by omega)
                    (fun v hv => by simpa [intervalFinset] using hv)
                    (fun v hv => by simpa [intervalFinset] using hv)
                    (fun v => by simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
                    u hu_inj
                    (fun v => by
                      simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and]
                      exact Iff.intro
                        (fun hv => Exists.intro (v.val - i) (And.intro (by omega) (by
                          have hlt : i + (v.val - i) < N := by omega
                          simp only [u, hlt, dite_true]; exact Fin.ext (by dsimp only; omega))))
                        (fun hr => by cases hr with | intro r hr =>
                          have hlt : i + r < N := by omega
                          simp only [u, hlt, dite_true] at hr; rw [<- hr.2]; dsimp only; omega))
                    (fun v => by
                      simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and]
                      exact Iff.intro
                        (fun hv => Exists.intro (v.val - (i + 2 * t)) (And.intro (by omega) (by
                          have hlt : i + (2 * t + (v.val - (i + 2 * t))) < N := by omega
                          simp only [u, hlt, dite_true]; exact Fin.ext (by dsimp only; omega))))
                        (fun hr => by cases hr with | intro r hr =>
                          have hlt : i + (2 * t + r) < N := by omega
                          simp only [u, hlt, dite_true] at hr; rw [<- hr.2]; dsimp only; omega))
                    hp hbal ht.2.2
                    (intervalPoly_dependsOnlyOn_X F N (2 * t) i)
                    (intervalPoly_dependsOnlyOn_X F N (2 * (m' + 1 - t)) (i + 2 * t))
                    (fun y1 z1 hp1 => (ih (2 * t) (by omega)).1 t i rfl (by omega) y1 z1 hp1)
                    (fun y2 z2 hp2 =>
                      (ih (2 * (m' + 1 - t)) (by omega)).1 (m' + 1 - t) (i + 2 * t) rfl (by omega) y2 z2 hp2)
      . intro m i k hkN hlen hiN hik hkj yIdx zIdx hp
        cases m with
        | zero =>
            have hki : k = i := by omega
            subst hki
            simp only [Nat.mul_zero, Nat.zero_add, intervalPoly, xVar, hkN, dite_true,
              MvPolynomial.pderiv_X, Pi.single_eq_same]
            exact blockPDMat_one_det_ne_zero yIdx zIdx
        | succ m' =>
            let j := i + 2 * m' + 2
            have hiLt : i < N := by omega
            have hjLt : j < N := by omega
            let vi : Fin N := Fin.mk i hiLt
            let vj : Fin N := Fin.mk j hjLt
            let vk : Fin N := Fin.mk k hkN
            have hvivj : Ne vi vj := fun h => by have := congrArg Fin.val h; simp only [vi, vj, j] at this; omega
            by_cases hki : k = i
            . apply intervalPoly_odd_isolate_det_ne_zero F N m' i vk hiN (Fin.mk 0 (by omega)) yIdx zIdx
              have hvk : vk = vi := Fin.ext hki
              have h1 : intervalPoly F N 1 i = MvPolynomial.X vi := by simp [intervalPoly, xVar, hiLt, vi]
              have hpd2 : MvPolynomial.pderiv vk (intervalPoly F N (2 * m' + 2) (i + 1)) = 0 :=
                pderiv_eq_zero_of_dependsOnlyOn (intervalPoly_dependsOnlyOn_X F N (2 * m' + 2) (i + 1))
                  (by simp only [vk]; omega)
              simp only [Nat.zero_add, show 2 * m' + 3 - 1 = 2 * m' + 2 from by omega, h1,
                MvPolynomial.pderiv_mul, hvk, MvPolynomial.pderiv_X, Pi.single_eq_same, one_mul]
              rw [<- hvk, hpd2, mul_zero, add_zero]
              have hS_eq : (intervalFinset N i (2 * (m' + 1) + 1)).erase vk =
                  intervalFinset N (i + 1) (2 * (m' + 1)) := by
                ext v; simp only [intervalFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
                exact Iff.intro
                  (fun h => by have hne : Ne v.val i := fun hv => h.1 (Fin.ext (by simp only [vk]; omega)); omega)
                  (fun h => And.intro
                    (fun hv => by have := congrArg Fin.val hv; simp only [vk] at this; omega) (by omega))
              rw [hS_eq] at hp
              exact (ih (2 * (m' + 1)) (by omega)).1 (m' + 1) (i + 1) rfl (by omega) yIdx zIdx hp
            . by_cases hkj_eq : k = j
              . apply intervalPoly_odd_isolate_det_ne_zero F N m' i vk hiN (Fin.mk (2 * m' + 1) (by omega)) yIdx zIdx
                have hvk : vk = vj := Fin.ext hkj_eq
                have hrem : 2 * m' + 3 - (2 * m' + 1 + 1) = 1 := by omega
                have hidx : i + (2 * m' + 1 + 1) = j := by simp only [j]; omega
                have h2 : intervalPoly F N 1 j = MvPolynomial.X vj := by simp [intervalPoly, xVar, hjLt, vj]
                have hpd1 : MvPolynomial.pderiv vk (intervalPoly F N (2 * m' + 2) i) = 0 :=
                  pderiv_eq_zero_of_dependsOnlyOn (intervalPoly_dependsOnlyOn_X F N (2 * m' + 2) i)
                    (by simp only [vk]; omega)
                dsimp only
                rw [hrem, hidx, h2, MvPolynomial.pderiv_mul, hpd1, zero_mul, zero_add, hvk,
                  MvPolynomial.pderiv_X, Pi.single_eq_same, mul_one]
                have hS_eq : (intervalFinset N i (2 * (m' + 1) + 1)).erase vk = intervalFinset N i (2 * (m' + 1)) := by
                  ext v; simp only [intervalFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
                  exact Iff.intro
                    (fun h => by have hne : Ne v.val j := fun hv => h.1 (Fin.ext (by simp only [vk]; omega)); omega)
                    (fun h => And.intro
                      (fun hv => by have := congrArg Fin.val hv; simp only [vk] at this; omega) (by omega))
                rw [hS_eq] at hp
                exact (ih (2 * (m' + 1)) (by omega)).1 (m' + 1) i rfl (by omega) yIdx zIdx hp
              . let side : Fin N -> Bool := fun v => decide (exists a, yIdx a = v)
                by_cases hopp : Ne (side vi) (side vj)
                . let kill : WIdx N -> Bool := fun w => decide (w.1.val = i /\ w.2.2.val = j)
                  apply det_ne_zero_of_map_det_ne_zero (zeroWHom F kill)
                  rw [<- blockPDMat_map, map_pderiv_comm, map_zeroWHom_intervalPoly_odd F N m' i hiN,
                    MvPolynomial.pderiv_mul]
                  have hpd_pair : MvPolynomial.pderiv vk
                      (1 + MvPolynomial.X vi * MvPolynomial.X vj :
                        MvPolynomial (Fin N) (MvPolynomial (WIdx N) F)) = 0 :=
                    pderiv_eq_zero_of_dependsOnlyOn (P := fun v => v = vi \/ v = vj)
                      (dependsOnlyOn_add (dependsOnlyOn_one _)
                        (dependsOnlyOn_mul (dependsOnlyOn_X (Or.inl rfl)) (dependsOnlyOn_X (Or.inr rfl))))
                      (fun h => h.elim
                        (fun h1 => by have := congrArg Fin.val h1; simp only [vk, vi] at this; omega)
                        (fun h2 => by have := congrArg Fin.val h2; simp only [vk, vj, j] at this; omega))
                  rw [hpd_pair, zero_mul, zero_add]
                  have hvk_mem : Membership.mem (intervalFinset N (i + 1) (2 * m' + 1)) vk := by
                    simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and, vk]; omega
                  have hS2_card : ((intervalFinset N (i + 1) (2 * m' + 1)).erase vk).card = 2 * m' := by
                    rw [Finset.card_erase_of_mem hvk_mem, card_intervalFinset N (i + 1) (2 * m' + 1) (by omega)]
                    omega
                  exact blockPDMat_pair_factor_det_ne_zero
                    (I2 := fun v => i + 1 <= v.val /\ v.val < i + 1 + (2 * m' + 1))
                    hvivj (fun v hv => by have h := (Finset.mem_erase.mp hv).2; simpa [intervalFinset] using h)
                    (by simp only [vi]; omega) (by simp only [vj, j]; omega) hS2_card
                    (fun v => by
                      simp only [intervalFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
                      constructor
                      . intro hv
                        by_cases h1 : v = vi
                        . exact Or.inl (Or.inl h1)
                        . by_cases h2 : v = vj
                          . exact Or.inl (Or.inr h2)
                          . have n1 : Ne v.val i := fun h => h1 (Fin.ext h)
                            have n2 : Ne v.val j := fun h => h2 (Fin.ext h)
                            exact Or.inr (And.intro hv.1 (by omega))
                      . intro hv; cases hv with
                        | inl h => cases h with
                          | inl h1 => rw [h1]; exact And.intro (fun heq => by
                              have := congrArg Fin.val heq; simp only [vi] at this; omega) (by simp only [vi]; omega)
                          | inr h2 =>
                              rw [h2]
                              exact And.intro
                                (fun heq => by have := congrArg Fin.val heq; simp only [vj, j] at this; omega)
                                (by simp only [vj, j]; omega)
                        | inr h => exact And.intro h.1 (by omega))
                    hp hopp
                    (dependsOnlyOn_pderiv vk (intervalPoly_dependsOnlyOn_X F N (2 * m' + 1) (i + 1)))
                    (fun y2 z2 hp2 => (ih (2 * m' + 1) (by omega)).2 m' (i + 1) k hkN rfl
                      (by omega) (by omega) (by omega) y2 z2 hp2)
                . have hsame : side vi = side vj := Classical.byContradiction hopp
                  let uNat : Nat -> Nat := fun r => if i + r < k then i + r else i + r + 1
                  let u : Nat -> Fin N := fun r => if hr : uNat r < N then Fin.mk (uNat r) hr else vi
                  have hu_inj : forall r1 r2, r1 < 2 * (m' + 1) -> r2 < 2 * (m' + 1) -> u r1 = u r2 -> r1 = r2 := by
                    intro r1 r2 hr1 hr2 h
                    have h1 : uNat r1 < N := by simp only [uNat]; by_cases c : i + r1 < k <;> simp [c] <;> omega
                    have h2 : uNat r2 < N := by simp only [uNat]; by_cases c : i + r2 < k <;> simp [c] <;> omega
                    simp only [u, h1, h2, dite_true] at h
                    have hv := congrArg Fin.val h; dsimp only [uNat] at hv
                    by_cases c1 : i + r1 < k <;> by_cases c2 : i + r2 < k <;> simp [c1, c2] at hv <;> omega
                  have hSu : forall v : Fin N,
                      Membership.mem ((intervalFinset N i (2 * (m' + 1) + 1)).erase vk) v <->
                        exists r, r < 2 * (m' + 1) /\ u r = v := by
                    intro v
                    simp only [intervalFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor
                    . intro hv
                      have hne : Ne v.val k := fun h => hv.1 (Fin.ext h)
                      by_cases hlt_k : v.val < k
                      . refine Exists.intro (v.val - i) (And.intro (by omega) ?_)
                        have hc : i + (v.val - i) < k := by omega
                        have hlt : uNat (v.val - i) < N := by simp only [uNat, hc, ite_true]; omega
                        simp only [u, hlt, dite_true]; exact Fin.ext (by simp only [uNat, hc, ite_true]; omega)
                      . refine Exists.intro (v.val - i - 1) (And.intro (by omega) ?_)
                        have hc : Not (i + (v.val - i - 1) < k) := by omega
                        have hlt : uNat (v.val - i - 1) < N := by simp only [uNat, hc, ite_false]; omega
                        simp only [u, hlt, dite_true]; exact Fin.ext (by simp only [uNat, hc, ite_false]; omega)
                    . intro hr; cases hr with | intro r hr =>
                      have hlt : uNat r < N := by simp only [uNat]; by_cases c : i + r < k <;> simp [c] <;> omega
                      simp only [u, hlt, dite_true] at hr; rw [<- hr.2]
                      refine And.intro (fun h => by
                        have := congrArg Fin.val h; dsimp only [uNat, vk] at this
                        by_cases c : i + r < k <;> simp [c] at this <;> omega) ?_
                      dsimp only [uNat]; by_cases c : i + r < k <;> simp [c] <;> omega
                  have hbal : walkSum (fun r => side (u r)) (2 * (m' + 1)) = 0 :=
                    walkSum_zero_of_exactPartition u hu_inj hSu hp side
                      (fun a => decide_eq_true (Exists.intro a rfl))
                      (fun b => decide_eq_false (fun hex => by cases hex with | intro a ha => exact hp.2.2.1 a b ha))
                  have hu0 : u 0 = vi := by
                    have hc : i < k := by omega
                    have hc0 : i + 0 < k := by omega
                    have hlt : uNat 0 < N := by simp only [uNat, hc0, ite_true]; omega
                    simp only [u, hlt, dite_true]; exact Fin.ext (by simp only [uNat, hc0, ite_true, vi]; omega)
                  have hulast : u (2 * (m' + 1) - 1) = vj := by
                    have hc : Not (i + (2 * (m' + 1) - 1) < k) := by omega
                    have hlt : uNat (2 * (m' + 1) - 1) < N := by simp only [uNat, hc, ite_false]; omega
                    simp only [u, hlt, dite_true]; exact Fin.ext (by simp only [uNat, hc, ite_false, vj, j]; omega)
                  have hm2 : 2 <= m' + 1 := by
                    by_cases hm1 : m' = 0
                    . exfalso; subst hm1
                      have h2 : walkSum (fun r => side (u r)) 2 = boolSign (side (u 0)) + boolSign (side (u 1)) := by
                        rw [show (2 : Nat) = 0 + 1 + 1 from rfl, walkSum_succ, walkSum_succ, walkSum_zero, zero_add]
                      rw [show 2 * (0 + 1) = 2 from rfl, h2, hu0, hulast, hsame] at hbal
                      cases side vj <;> simp [boolSign] at hbal <;> omega
                    . omega
                  cases even_balanced_walk_split (fun r => side (u r)) (m' + 1) hm2 hbal
                      (by rw [hu0, hulast]; exact hsame) with
                  | intro t ht =>
                      by_cases htk : i + 2 * t <= k
                      . apply intervalPoly_odd_isolate_det_ne_zero F N m' i vk hiN
                          (Fin.mk (2 * t - 1) (by omega)) yIdx zIdx
                        dsimp only
                        have ht_eq : 2 * t - 1 + 1 = 2 * t := by omega
                        have hrem : 2 * m' + 3 - 2 * t = 2 * (m' + 1 - t) + 1 := by omega
                        rw [ht_eq, hrem, MvPolynomial.pderiv_mul]
                        have hpd1 : MvPolynomial.pderiv vk (intervalPoly F N (2 * t) i) = 0 :=
                          pderiv_eq_zero_of_dependsOnlyOn (intervalPoly_dependsOnlyOn_X F N (2 * t) i)
                            (by simp only [vk]; omega)
                        rw [hpd1, zero_mul, zero_add]
                        exact blockPDMat_walk_factor_det_ne_zero (by omega)
                          (I1 := fun v => i <= v.val /\ v.val < i + 2 * t)
                          (I2 := fun v => i + 2 * t <= v.val /\ v.val < i + 2 * t + (2 * (m' + 1 - t) + 1))
                          (fun _ h1 h2 => by omega)
                          (fun v hv => by simpa [intervalFinset] using hv)
                          (fun v hv => by have h := (Finset.mem_erase.mp hv).2; simpa [intervalFinset] using h)
                          (fun v => by
                            simp only [intervalFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
                            constructor
                            . intro hv; by_cases hlt : v.val < i + 2 * t
                              . exact Or.inl (And.intro hv.2.1 hlt)
                              . exact Or.inr (And.intro hv.1 (by omega))
                            . intro hv; cases hv with
                              | inl h1 => exact And.intro (fun heq => by
                                  have := congrArg Fin.val heq; dsimp only at this; omega) (by omega)
                              | inr h2 => exact And.intro h2.1 (by omega))
                          u hu_inj
                          (fun v => by
                            simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and]
                            exact Iff.intro
                              (fun hv => Exists.intro (v.val - i) (And.intro (by omega) (by
                                have hc : i + (v.val - i) < k := by omega
                                have hlt : uNat (v.val - i) < N := by simp only [uNat, hc, ite_true]; omega
                                simp only [u, hlt, dite_true]
                                exact Fin.ext (by simp only [uNat, hc, ite_true]; omega))))
                              (fun hr => by cases hr with | intro r hr =>
                                have hc : i + r < k := by omega
                                have hlt : uNat r < N := by simp only [uNat, hc, ite_true]; omega
                                simp only [u, hlt, dite_true] at hr; rw [<- hr.2]
                                simp only [uNat, hc, ite_true]; omega))
                          (fun v => by
                            simp only [intervalFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
                            constructor
                            . intro hv; have hne : Ne v.val k := fun h => hv.1 (Fin.ext h)
                              by_cases hlt_k : v.val < k
                              . refine Exists.intro (v.val - (i + 2 * t)) (And.intro (by omega) ?_)
                                have hc : i + (2 * t + (v.val - (i + 2 * t))) < k := by omega
                                have hlt : uNat (2 * t + (v.val - (i + 2 * t))) < N := by
                                  simp only [uNat, hc, ite_true]; omega
                                simp only [u, hlt, dite_true]; exact Fin.ext (by simp only [uNat, hc, ite_true]; omega)
                              . refine Exists.intro (v.val - (i + 2 * t) - 1) (And.intro (by omega) ?_)
                                have hc : Not (i + (2 * t + (v.val - (i + 2 * t) - 1)) < k) := by omega
                                have hlt : uNat (2 * t + (v.val - (i + 2 * t) - 1)) < N := by
                                  simp only [uNat, hc, ite_false]; omega
                                simp only [u, hlt, dite_true]; exact Fin.ext (by simp only [uNat, hc, ite_false]; omega)
                            . intro hr; cases hr with | intro r hr =>
                              have hlt : uNat (2 * t + r) < N := by
                                simp only [uNat]; by_cases c : i + (2 * t + r) < k <;> simp [c] <;> omega
                              simp only [u, hlt, dite_true] at hr; rw [<- hr.2]
                              refine And.intro (fun h => by
                                have := congrArg Fin.val h; dsimp only [uNat, vk] at this
                                by_cases c : i + (2 * t + r) < k <;> simp [c] at this <;> omega) ?_
                              dsimp only [uNat]; by_cases c : i + (2 * t + r) < k <;> simp [c] <;> omega)
                          hp hbal ht.2.2
                          (intervalPoly_dependsOnlyOn_X F N (2 * t) i)
                          (dependsOnlyOn_pderiv vk
                            (intervalPoly_dependsOnlyOn_X F N (2 * (m' + 1 - t) + 1) (i + 2 * t)))
                          (fun y1 z1 hp1 => (ih (2 * t) (by omega)).1 t i rfl (by omega) y1 z1 hp1)
                          (fun y2 z2 hp2 => (ih (2 * (m' + 1 - t) + 1) (by omega)).2 (m' + 1 - t)
                            (i + 2 * t) k hkN rfl (by omega) (by omega) (by omega) y2 z2 hp2)
                      . apply intervalPoly_odd_isolate_det_ne_zero F N m' i vk hiN (Fin.mk (2 * t) (by omega)) yIdx zIdx
                        dsimp only
                        have hrem : 2 * m' + 3 - (2 * t + 1) = 2 * (m' + 1 - t) := by omega
                        rw [hrem, MvPolynomial.pderiv_mul]
                        have hpd2 : MvPolynomial.pderiv vk
                            (intervalPoly F N (2 * (m' + 1 - t)) (i + (2 * t + 1))) = 0 :=
                          pderiv_eq_zero_of_dependsOnlyOn
                            (intervalPoly_dependsOnlyOn_X F N (2 * (m' + 1 - t)) (i + (2 * t + 1)))
                            (by simp only [vk]; omega)
                        rw [hpd2, mul_zero, add_zero]
                        exact blockPDMat_walk_factor_det_ne_zero (by omega)
                          (I1 := fun v => i <= v.val /\ v.val < i + (2 * t + 1))
                          (I2 := fun v => i + (2 * t + 1) <= v.val /\ v.val < i + (2 * t + 1) + 2 * (m' + 1 - t))
                          (fun _ h1 h2 => by omega)
                          (fun v hv => by have h := (Finset.mem_erase.mp hv).2; simpa [intervalFinset] using h)
                          (fun v hv => by simpa [intervalFinset] using hv)
                          (fun v => by
                            simp only [intervalFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
                            constructor
                            . intro hv; by_cases hlt : v.val < i + (2 * t + 1)
                              . exact Or.inl (And.intro hv.1 (And.intro hv.2.1 hlt))
                              . exact Or.inr (by omega)
                            . intro hv; cases hv with
                              | inl h1 => exact And.intro h1.1 (by omega)
                              | inr h2 => exact And.intro (fun heq => by
                                  have := congrArg Fin.val heq; dsimp only at this; omega) (by omega))
                          u hu_inj
                          (fun v => by
                            simp only [intervalFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
                            constructor
                            . intro hv; have hne : Ne v.val k := fun h => hv.1 (Fin.ext h)
                              by_cases hlt_k : v.val < k
                              . refine Exists.intro (v.val - i) (And.intro (by omega) ?_)
                                have hc : i + (v.val - i) < k := by omega
                                have hlt : uNat (v.val - i) < N := by simp only [uNat, hc, ite_true]; omega
                                simp only [u, hlt, dite_true]; exact Fin.ext (by simp only [uNat, hc, ite_true]; omega)
                              . refine Exists.intro (v.val - i - 1) (And.intro (by omega) ?_)
                                have hc : Not (i + (v.val - i - 1) < k) := by omega
                                have hlt : uNat (v.val - i - 1) < N := by simp only [uNat, hc, ite_false]; omega
                                simp only [u, hlt, dite_true]; exact Fin.ext (by simp only [uNat, hc, ite_false]; omega)
                            . intro hr; cases hr with | intro r hr =>
                              have hlt : uNat r < N := by
                                simp only [uNat]; by_cases c : i + r < k <;> simp [c] <;> omega
                              simp only [u, hlt, dite_true] at hr; rw [<- hr.2]
                              refine And.intro (fun h => by
                                have := congrArg Fin.val h; dsimp only [uNat, vk] at this
                                by_cases c : i + r < k <;> simp [c] at this <;> omega) ?_
                              dsimp only [uNat]; by_cases c : i + r < k <;> simp [c] <;> omega)
                          (fun v => by
                            simp only [intervalFinset, Finset.mem_filter, Finset.mem_univ, true_and]
                            exact Iff.intro
                              (fun hv => Exists.intro (v.val - (i + 2 * t + 1)) (And.intro (by omega) (by
                                have hc : Not (i + (2 * t + (v.val - (i + 2 * t + 1))) < k) := by omega
                                have hlt : uNat (2 * t + (v.val - (i + 2 * t + 1))) < N := by
                                  simp only [uNat, hc, ite_false]; omega
                                simp only [u, hlt, dite_true]
                                exact Fin.ext (by simp only [uNat, hc, ite_false]; omega))))
                              (fun hr => by cases hr with | intro r hr =>
                                have hc : Not (i + (2 * t + r) < k) := by omega
                                have hlt : uNat (2 * t + r) < N := by simp only [uNat, hc, ite_false]; omega
                                simp only [u, hlt, dite_true] at hr; rw [<- hr.2]
                                simp only [uNat, hc, ite_false]; omega))
                          hp hbal ht.2.2
                          (dependsOnlyOn_pderiv vk (intervalPoly_dependsOnlyOn_X F N (2 * t + 1) i))
                          (intervalPoly_dependsOnlyOn_X F N (2 * (m' + 1 - t)) (i + (2 * t + 1)))
                          (fun y1 z1 hp1 => (ih (2 * t + 1) (by omega)).2 t i k hkN rfl
                            (by omega) (by omega) (by omega) y1 z1 hp1)
                          (fun y2 z2 hp2 => (ih (2 * (m' + 1 - t)) (by omega)).1 (m' + 1 - t)
                            (i + (2 * t + 1)) rfl (by omega) y2 z2 hp2)

/-- Rational function field `F(W)` in `(2 * n + 1)^3` weight indeterminates `WIdx (2 * n + 1)`. -/
abbrev OddIntervalField (F : Type*) [Field F] (n : Nat) : Type _ :=
  FractionRing (MvPolynomial (WIdx (2 * n + 1)) F)

/-- Universal odd-length full-rank polynomial `f_{1, 2n+1}` lifted into `F(W)[x_0, ..., x_{2n}]`. -/
noncomputable def fullRankOddPoly (F : Type*) [Field F] (n : Nat) :
    MvPolynomial (Fin (2 * n + 1)) (OddIntervalField F n) :=
  MvPolynomial.map (algebraMap (MvPolynomial (WIdx (2 * n + 1)) F) (OddIntervalField F n))
    (intervalPoly F (2 * n + 1) (2 * n + 1) 0)

/-- Entrywise identity relating `partialDerivMat (middleSplitEquiv n) (middleDropHom G n pi q)`
to `blockPDMat` on the left/right `pi`-prefix/suffix variable embeddings. -/
theorem partialDerivMat_middleDropHom_eq_blockPDMat {G : Type*} [CommSemiring G] (n : Nat)
    (pi : Equiv.Perm (Fin (2 * n + 1))) (q : MvPolynomial (Fin (2 * n + 1)) G) :
    let yIdx : Fin n -> Fin (2 * n + 1) := fun a => pi.symm (Fin.mk a.val (by omega))
    let zIdx : Fin n -> Fin (2 * n + 1) := fun b => pi.symm (Fin.mk (n + 1 + b.val) (by omega))
    partialDerivMat (middleSplitEquiv n) (middleDropHom G n pi q) = blockPDMat yIdx zIdx q := by
  intro yIdx zIdx
  ext e f
  simp only [partialDerivMat, blockPDMat]
  let ym := pi.symm (Fin.mk n (by omega))
  have hblkY : forall a : Fin n, blockExp yIdx zIdx e f (yIdx a) = if e a then 1 else 0 := by
    intro a; unfold blockExp; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single a]
    . have hne : Ne (zIdx a) (yIdx a) := fun h => by
        have := congrArg (fun x => (pi x).val) h; simp only [yIdx, zIdx, Equiv.apply_symm_apply] at this; omega
      cases e a <;> cases f a <;> simp [hne]
    . intro a' _ hne
      have h1 : Ne (yIdx a') (yIdx a) := fun h => hne (Fin.ext (by
        have := congrArg (fun x => (pi x).val) h; simpa [yIdx] using this))
      have h2 : Ne (zIdx a') (yIdx a) := fun h => by
        have := congrArg (fun x => (pi x).val) h; simp only [yIdx, zIdx, Equiv.apply_symm_apply] at this; omega
      cases e a' <;> cases f a' <;> simp [h1, h2]
    . intro hnot; exact False.elim (hnot (Finset.mem_univ a))
  have hblkZ : forall b : Fin n, blockExp yIdx zIdx e f (zIdx b) = if f b then 1 else 0 := by
    intro b; unfold blockExp; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single b]
    . have hne : Ne (yIdx b) (zIdx b) := fun h => by
        have := congrArg (fun x => (pi x).val) h; simp only [yIdx, zIdx, Equiv.apply_symm_apply] at this; omega
      cases e b <;> cases f b <;> simp [hne]
    . intro b' _ hne
      have h1 : Ne (yIdx b') (zIdx b) := fun h => by
        have := congrArg (fun x => (pi x).val) h; simp only [yIdx, zIdx, Equiv.apply_symm_apply] at this; omega
      have h2 : Ne (zIdx b') (zIdx b) := fun h => hne (Fin.ext (by
        have := congrArg (fun x => (pi x).val) h; simp only [zIdx, Equiv.apply_symm_apply] at this; omega))
      cases e b' <;> cases f b' <;> simp [h1, h2]
    . intro hnot; exact False.elim (hnot (Finset.mem_univ b))
  have hblkM : blockExp yIdx zIdx e f ym = 0 := by
    unfold blockExp; rw [Finsupp.finsetSum_apply]; apply Finset.sum_eq_zero; intro a _
    have h1 : Ne (yIdx a) ym := fun h => by
      have := congrArg (fun x => (pi x).val) h; simp only [yIdx, ym, Equiv.apply_symm_apply] at this; omega
    have h2 : Ne (zIdx a) ym := fun h => by
      have := congrArg (fun x => (pi x).val) h; simp only [zIdx, ym, Equiv.apply_symm_apply] at this; omega
    cases e a <;> cases f a <;> simp [h1, h2]
  have hmon : forall d : Finsupp (Fin (2 * n + 1)) Nat,
      (middleDropHom G n pi (MvPolynomial.monomial d (q.coeff d))).coeff
        (boolExp (middleSplitEquiv n) e f) =
        if d = blockExp yIdx zIdx e f then q.coeff d else 0 := by
    intro d
    rw [MvPolynomial.monomial_eq, map_mul]
    have hC : middleDropHom G n pi (MvPolynomial.C (q.coeff d)) = MvPolynomial.C (q.coeff d) := by
      simp [middleDropHom, MvPolynomial.algebraMap_eq]
    rw [hC, MvPolynomial.coeff_C_mul, map_finsuppProd, Finsupp.prod]
    by_cases hym : d ym = 0
    . let dropExp : Fin (2 * n + 1) -> Finsupp (Fin (2 * n)) Nat := fun v =>
        if h1 : (pi v).val < n then Finsupp.single (Fin.mk (pi v).val (by omega)) (d v)
        else if h2 : (pi v).val = n then 0
        else Finsupp.single (Fin.mk ((pi v).val - 1) (by omega)) (d v)
      have hprod_mon : Finset.prod d.support
          (fun v => middleDropHom G n pi (MvPolynomial.X v) ^ d v) =
          MvPolynomial.monomial (Finset.sum d.support dropExp) 1 := by
        have hstep : forall s : Finset (Fin (2 * n + 1)),
            (forall v, Membership.mem s v -> Ne v ym) ->
            Finset.prod s (fun v => middleDropHom G n pi (MvPolynomial.X v) ^ d v) =
              MvPolynomial.monomial (Finset.sum s dropExp) 1 := by
          intro s hs; classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a t ha iht =>
              have hne_a : Ne a ym := hs a (Finset.mem_insert_self a t)
              have hpi_ne : Ne (pi a).val n := fun h => hne_a (pi.injective (by
                simp only [ym, Equiv.apply_symm_apply]; exact Fin.ext h))
              rw [Finset.prod_insert ha, iht (fun v hv => hs v (Finset.mem_insert_of_mem hv)),
                Finset.sum_insert ha]
              have hXa : middleDropHom G n pi (MvPolynomial.X a) =
                  if h1 : (pi a).val < n then MvPolynomial.X (Fin.mk (pi a).val (by omega))
                  else MvPolynomial.X (Fin.mk ((pi a).val - 1) (by omega)) := by
                change MvPolynomial.aeval (R := G) _ (MvPolynomial.X a) = _
                rw [MvPolynomial.aeval_X]
                simp only [hpi_ne, dite_false]
              rw [hXa]
              simp only [dropExp, hpi_ne, dite_false]
              by_cases h1 : (pi a).val < n
              . simp only [h1, dite_true, MvPolynomial.X_pow_eq_monomial,
                  MvPolynomial.monomial_mul_monomial, one_mul]
              . simp only [h1, dite_false, MvPolynomial.X_pow_eq_monomial,
                  MvPolynomial.monomial_mul_monomial, one_mul]
        exact hstep d.support (fun v hv heq => by rw [heq] at hv; exact Finsupp.mem_support_iff.mp hv hym)
      have hdrop_eval : forall w : Fin (2 * n),
          (Finset.sum d.support dropExp) w =
            if hw : w.val < n then d (yIdx (Fin.mk w.val hw))
            else d (zIdx (Fin.mk (w.val - n) (by omega))) := by
        intro w
        rw [Finsupp.finsetSum_apply]
        let v0 : Fin (2 * n + 1) :=
          if hw : w.val < n then yIdx (Fin.mk w.val hw) else zIdx (Fin.mk (w.val - n) (by omega))
        have hterm0 : dropExp v0 w = d v0 := by
          by_cases hw : w.val < n
          . have hpi0 : (pi v0).val = w.val := by simp [v0, hw, yIdx]
            have hlt0 : (pi v0).val < n := by omega
            have hfeq : Fin.mk (pi v0).val (by omega) = w := Fin.ext hpi0
            simp [dropExp, hlt0, hfeq]
          . have hpi0 : (pi v0).val = n + 1 + (w.val - n) := by simp [v0, hw, zIdx]
            have hlt0 : Not ((pi v0).val < n) := by omega
            have hne0 : Ne (pi v0).val n := by omega
            have hfeq : Fin.mk ((pi v0).val - 1) (by omega) = w := Fin.ext (by dsimp only; omega)
            simp [dropExp, hlt0, hne0, hfeq]
        have hterm_other : forall v, Ne v v0 -> dropExp v w = 0 := by
          intro v hne
          unfold dropExp
          by_cases h1 : (pi v).val < n
          . simp only [h1, dite_true]
            have hneq : Ne (Fin.mk (pi v).val (by omega) : Fin (2 * n)) w := fun heq => by
              have hvval : (pi v).val = w.val := congrArg Fin.val heq
              have hw : w.val < n := by omega
              exact hne (pi.injective (by
                simp only [v0, hw, dite_true, yIdx, Equiv.apply_symm_apply]; exact Fin.ext hvval))
            simp [hneq]
          . by_cases h2 : (pi v).val = n
            . simp [h2]
            . simp only [h1, h2, dite_false]
              have hneq : Ne (Fin.mk ((pi v).val - 1) (by omega) : Fin (2 * n)) w := fun heq => by
                have hvval : (pi v).val - 1 = w.val := congrArg Fin.val heq
                have hw : Not (w.val < n) := by omega
                exact hne (pi.injective (by
                  simp only [v0, hw, dite_false, zIdx, Equiv.apply_symm_apply]
                  exact Fin.ext (by dsimp only; omega)))
              simp [hneq]
        have hsum_v0 : Finset.sum d.support (fun v => dropExp v w) = d v0 := by
          by_cases hv0 : Membership.mem d.support v0
          . rw [Finset.sum_eq_single v0 (fun v _ hne => hterm_other v hne) (fun h => False.elim (h hv0)), hterm0]
          . have hd0 : d v0 = 0 := Classical.byContradiction (fun h => hv0 (Finsupp.mem_support_iff.mpr h))
            rw [hd0]
            exact Finset.sum_eq_zero (fun v hv => hterm_other v (fun h => by rw [h] at hv; exact hv0 hv))
        rw [hsum_v0]
        by_cases hw : w.val < n <;> simp [v0, hw]
      have hiff : Finset.sum d.support dropExp = boolExp (middleSplitEquiv n) e f <->
          d = blockExp yIdx zIdx e f := by
        constructor
        . intro h
          ext v
          by_cases h1 : (pi v).val < n
          . let a : Fin n := Fin.mk (pi v).val h1
            have hv : v = yIdx a := pi.injective (by simp [yIdx, a])
            have hw := congrArg (fun g => g (Fin.mk a.val (by omega))) h
            rw [hdrop_eval, boolExp_apply] at hw
            simp only [a.isLt, dite_true, middleSplitEquiv, Equiv.coe_fn_mk] at hw
            rw [hv, hblkY a, hw]
          . by_cases h2 : (pi v).val = n
            . have hv : v = ym := pi.injective (by simp only [ym, Equiv.apply_symm_apply]; exact Fin.ext h2)
              rw [hv, hym, hblkM]
            . let b : Fin n := Fin.mk ((pi v).val - (n + 1)) (by omega)
              have hv : v = zIdx b := pi.injective (by
                simp only [zIdx, Equiv.apply_symm_apply]; exact Fin.ext (by simp only [b]; omega))
              have hnot : Not (n + b.val < n) := by omega
              have hw := congrArg (fun g => g (Fin.mk (n + b.val) (by omega))) h
              rw [hdrop_eval, boolExp_apply] at hw
              simp only [hnot, dite_false, middleSplitEquiv, Equiv.coe_fn_mk] at hw
              have hsub : Fin.mk (n + b.val - n) (by omega) = b := Fin.ext (by dsimp only; omega)
              rw [hsub] at hw; rw [hv, hblkZ b, hw]
        . intro hd; ext w; rw [hdrop_eval, hd, boolExp_apply]
          simp only [middleSplitEquiv, Equiv.coe_fn_mk]
          by_cases hw : w.val < n
          . simp only [hw, dite_true, hblkY]
          . simp only [hw, dite_false, hblkZ]
      have hprod_eq : Finset.prod d.support (fun v => middleDropHom G n pi (MvPolynomial.X v ^ d v)) =
          Finset.prod d.support (fun v => middleDropHom G n pi (MvPolynomial.X v) ^ d v) :=
        Finset.prod_congr rfl (fun v _ => map_pow _ _ _)
      rw [hprod_eq, hprod_mon, MvPolynomial.coeff_monomial]
      by_cases hd : d = blockExp yIdx zIdx e f
      . have heq : Finset.sum d.support dropExp = boolExp (middleSplitEquiv n) e f := hiff.mpr hd
        rw [heq]; simp only [ite_true, hd, mul_one]
      . have hne : Ne (Finset.sum d.support dropExp) (boolExp (middleSplitEquiv n) e f) :=
          fun h => hd (hiff.mp h)
        simp only [hne, ite_false, hd, mul_zero]
    . have hzero : middleDropHom G n pi (MvPolynomial.X ym) ^ d ym = 0 := by
        have hX0 : middleDropHom G n pi (MvPolynomial.X ym) = 0 := by
          have heq : (pi ym).val = n := by simp [ym]
          simp [middleDropHom, heq]
        rw [hX0, zero_pow hym]
      have hprod0 : Finset.prod d.support (fun v => middleDropHom G n pi (MvPolynomial.X v) ^ d v) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hym) hzero
      have hd_ne : Ne d (blockExp yIdx zIdx e f) := fun h => hym (by rw [h, hblkM])
      simp [hprod0, hd_ne]
  conv_lhs => rw [q.as_sum, map_sum, MvPolynomial.coeff_sum]
  trans Finset.sum q.support (fun d => if d = blockExp yIdx zIdx e f then q.coeff d else 0)
  . exact Finset.sum_congr rfl (fun d _ => hmon d)
  . by_cases hmem : Membership.mem q.support (blockExp yIdx zIdx e f)
    . rw [Finset.sum_eq_single (blockExp yIdx zIdx e f) (fun d _ hne => by simp [hne])
        (fun h => False.elim (h hmem))]
      simp
    . rw [Finset.sum_eq_zero (fun d hd => by
        have hne : Ne d (blockExp yIdx zIdx e f) := fun h => by rw [h] at hd; exact hmem hd
        simp [hne])]
      symm
      exact Classical.byContradiction (fun h => hmem (Finsupp.mem_support_iff.mpr h))

/-- Theorem 1 and Appendix A Claim 3 (Jansen-Qiao-Sarma 2010): for every field `F`, every `n`, and
every variable ordering `pi` on `2 * n + 1` variables, the middle partial-derivative matrix of
`pderiv (pi.symm n) (fullRankOddPoly F n)` over `F(W)` attains full rank `2 ^ n`. -/
theorem theorem1_claim3_full_rank (F : Type*) [Field F] (n : Nat)
    (pi : Equiv.Perm (Fin (2 * n + 1))) :
    let G := OddIntervalField F n
    let y := pi.symm (Fin.mk n (by omega))
    (partialDerivMat (middleSplitEquiv n)
      (middleDropHom G n pi (MvPolynomial.pderiv y (fullRankOddPoly F n)))).rank = 2 ^ n := by
  intro G y
  let yIdx : Fin n -> Fin (2 * n + 1) := fun a => pi.symm (Fin.mk a.val (by omega))
  let zIdx : Fin n -> Fin (2 * n + 1) := fun b => pi.symm (Fin.mk (n + 1 + b.val) (by omega))
  have hp : IsExactPartition ((intervalFinset (2 * n + 1) 0 (2 * n + 1)).erase y) yIdx zIdx := by
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro a1 a2 h
      exact Fin.ext (by have := congrArg (fun x => (pi x).val) h; simpa [yIdx] using this)
    . intro b1 b2 h
      exact Fin.ext (by
        have := congrArg (fun x => (pi x).val) h
        simp only [zIdx, Equiv.apply_symm_apply] at this; omega)
    . intro a b h
      have := congrArg (fun x => (pi x).val) h; simp only [yIdx, zIdx, Equiv.apply_symm_apply] at this; omega
    . intro v
      simp only [intervalFinset, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.zero_le, Nat.zero_add, v.isLt, and_self, and_true]
      constructor
      . intro hne
        have hpi_ne : Ne (pi v).val n := fun h => hne (pi.injective (by
          simp only [y, Equiv.apply_symm_apply]; exact Fin.ext h))
        by_cases hlt : (pi v).val < n
        . exact Or.inl (Exists.intro (Fin.mk (pi v).val hlt) (by simp [yIdx]))
        . exact Or.inr (Exists.intro (Fin.mk ((pi v).val - (n + 1)) (by omega)) (pi.injective (by
            simp only [zIdx, Equiv.apply_symm_apply]; exact Fin.ext (by dsimp only; omega))))
      . intro h; cases h with
        | inl ha => cases ha with | intro a ha =>
            intro heq; rw [<- ha] at heq
            have := congrArg (fun x => (pi x).val) heq; simp only [yIdx, y, Equiv.apply_symm_apply] at this; omega
        | inr hb => cases hb with | intro b hb =>
            intro heq; rw [<- hb] at heq
            have := congrArg (fun x => (pi x).val) heq; simp only [zIdx, y, Equiv.apply_symm_apply] at this; omega
  have hdetR : Ne (blockPDMat yIdx zIdx
      (MvPolynomial.pderiv y (intervalPoly F (2 * n + 1) (2 * n + 1) 0))).det 0 :=
    (intervalPoly_full_rank_det_ne_zero F (2 * n + 1) (2 * n + 1)).2 n 0 y.val y.isLt rfl
      (by omega) (Nat.zero_le _) (by omega) yIdx zIdx hp
  let alg : RingHom (MvPolynomial (WIdx (2 * n + 1)) F) G := algebraMap _ G
  have halg_inj : Function.Injective alg := IsFractionRing.injective _ G
  have hdetG : Ne (blockPDMat yIdx zIdx (MvPolynomial.pderiv y (fullRankOddPoly F n))).det 0 := by
    unfold fullRankOddPoly
    rw [<- map_pderiv_comm, blockPDMat_map, <- RingHom.map_det]
    intro h0; exact hdetR (halg_inj (by rw [h0, map_zero]))
  rw [partialDerivMat_middleDropHom_eq_blockPDMat]
  have hu : IsUnit (blockPDMat yIdx zIdx (MvPolynomial.pderiv y (fullRankOddPoly F n))) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdetG)
  rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Theorem 5 and Corollary 3 over `F(W)`: every `pi`-ordered ABP over `OddIntervalField F n`
computing `fullRankOddPoly F n` reads the middle variable `pi.symm n` at least `2 ^ n` times
(and hence has `maxRead >= 2 ^ n`), for every field `F` and every variable ordering `pi`. -/
theorem theorem5_universal_read_lb_fracField (F : Type*) [Field F] (n : Nat)
    (pi : Equiv.Perm (Fin (2 * n + 1)))
    (A : OrderedABP (OddIntervalField F n) (2 * n + 1))
    (hord : A.IsPiOrdered pi)
    (heval : A.evalPoly = fullRankOddPoly F n) :
    2 ^ n <= A.readCount (pi.symm (Fin.mk n (by omega))) /\ 2 ^ n <= A.maxRead := by
  have hread := read_ge_pderivMat_rank A pi hord
  dsimp only at hread
  rw [heval, theorem1_claim3_full_rank F n pi] at hread
  exact And.intro hread (Nat.le_trans hread (A.readCount_le_maxRead _))

/-- Explicit equivalence between `WIdx N` and `Fin (N * N * N)`. -/
def wIdxFinEquiv (N : Nat) : Equiv (WIdx N) (Fin (N * N * N)) where
  toFun w := Fin.mk ((w.1.val * N + w.2.1.val) * N + w.2.2.val) (by
    have h1 : w.1.val + 1 <= N := w.1.isLt
    have h2 : w.2.1.val + 1 <= N := w.2.1.isLt
    have h3 : w.2.2.val < N := w.2.2.isLt
    have hm1 : (w.1.val + 1) * N <= N * N := Nat.mul_le_mul_right N h1
    have h12 : w.1.val * N + w.2.1.val + 1 <= N * N := by
      have : w.1.val * N + N = (w.1.val + 1) * N := by ring
      omega
    have hm2 : (w.1.val * N + w.2.1.val + 1) * N <= N * N * N := Nat.mul_le_mul_right N h12
    have : (w.1.val * N + w.2.1.val) * N + N = (w.1.val * N + w.2.1.val + 1) * N := by ring
    omega)
  invFun k :=
    have hNpos : 0 < N := by
      by_cases h0 : N = 0
      . subst h0; exact False.elim (Nat.not_lt_zero _ k.isLt)
      . omega
    have hq : k.val / N < N * N := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using k.isLt)
    have hqq : k.val / N / N < N := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hq)
    Prod.mk (Fin.mk (k.val / N / N) hqq)
      (Prod.mk (Fin.mk (k.val / N % N) (Nat.mod_lt _ hNpos))
        (Fin.mk (k.val % N) (Nat.mod_lt _ hNpos)))
  left_inv w := by
    have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) w.1.isLt
    have hdiv1 : ((w.1.val * N + w.2.1.val) * N + w.2.2.val) / N = w.1.val * N + w.2.1.val := by
      rw [Nat.mul_comm _ N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt w.2.2.isLt, Nat.add_zero]
    have hmod1 : ((w.1.val * N + w.2.1.val) * N + w.2.2.val) % N = w.2.2.val := by
      rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt w.2.2.isLt]
    have hdiv2 : (w.1.val * N + w.2.1.val) / N = w.1.val := by
      rw [Nat.mul_comm _ N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt w.2.1.isLt, Nat.add_zero]
    have hmod2 : (w.1.val * N + w.2.1.val) % N = w.2.1.val := by
      rw [Nat.mul_comm _ N, Nat.mul_add_mod, Nat.mod_eq_of_lt w.2.1.isLt]
    apply Prod.ext
    . exact Fin.ext (by dsimp only; rw [hdiv1, hdiv2])
    . apply Prod.ext
      . exact Fin.ext (by dsimp only; rw [hdiv1, hmod2])
      . exact Fin.ext (by dsimp only; exact hmod1)
  right_inv k := by
    apply Fin.ext; dsimp only
    have h1 : k.val / N / N * N + k.val / N % N = k.val / N := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod (k.val / N) N
    rw [h1, Nat.mul_comm]
    exact Nat.div_add_mod k.val N

/-- Flattening homomorphism from `(F[W])[X]` to `F[X, W]` over `Fin (N + N * N * N)` built purely
from `MvPolynomial.map` and `MvPolynomial.eval`. -/
noncomputable def flattenIntervalHom (F : Type*) [CommSemiring F] (N : Nat) :
    RingHom (MvPolynomial (Fin N) (MvPolynomial (WIdx N) F))
      (MvPolynomial (Fin (N + N * N * N)) F) :=
  let liftW : RingHom (MvPolynomial (WIdx N) F) (MvPolynomial (Fin (N + N * N * N)) F) :=
    (MvPolynomial.aeval (R := F) (fun w : WIdx N =>
      MvPolynomial.X (Fin.natAdd N (wIdxFinEquiv N w)))).toRingHom
  (MvPolynomial.eval (fun i : Fin N => MvPolynomial.X (Fin.castAdd (N * N * N) i))).comp
    (MvPolynomial.map liftW)

/-- Flattened polynomial `fullRankOddFlatPoly F n` in `F[X, W]` with `X` of size `2 * n + 1` and
`W` of size `(2 * n + 1)^3`. -/
noncomputable def fullRankOddFlatPoly (F : Type*) [Field F] (n : Nat) :
    MvPolynomial (Fin ((2 * n + 1) + (2 * n + 1) * (2 * n + 1) * (2 * n + 1))) F :=
  flattenIntervalHom F (2 * n + 1) (intervalPoly F (2 * n + 1) (2 * n + 1) 0)

/-- Evaluation homomorphism from `F[X, W]` to `F(W)[X]` substituting each `W`-variable into
`OddIntervalField F n` while keeping `X`-variables symbolic. -/
noncomputable def evalWToFracHom (F : Type*) [Field F] (n : Nat) :
    RingHom (MvPolynomial (Fin ((2 * n + 1) + (2 * n + 1) * (2 * n + 1) * (2 * n + 1))) F)
      (MvPolynomial (Fin (2 * n + 1)) (OddIntervalField F n)) :=
  let N := 2 * n + 1
  let alg : RingHom (MvPolynomial (WIdx N) F) (OddIntervalField F n) :=
    algebraMap (MvPolynomial (WIdx N) F) (OddIntervalField F n)
  let baseHom : RingHom F (MvPolynomial (Fin N) (OddIntervalField F n)) :=
    MvPolynomial.C.comp (alg.comp MvPolynomial.C)
  (MvPolynomial.eval (fun v : Fin (N + N * N * N) =>
    if hv : v.val < N then MvPolynomial.X (Fin.mk v.val hv)
    else MvPolynomial.C (alg (MvPolynomial.X
      ((wIdxFinEquiv N).symm (Fin.mk (v.val - N) (by omega))))))).comp
    (MvPolynomial.map baseHom)

/-- Evaluating `W`-variables into `F(W)` recovers `fullRankOddPoly F n` from
`fullRankOddFlatPoly F n`. -/
theorem evalWToFracHom_fullRankOddFlatPoly (F : Type*) [Field F] (n : Nat) :
    evalWToFracHom F n (fullRankOddFlatPoly F n) = fullRankOddPoly F n := by
  let alg : RingHom (MvPolynomial (WIdx (2 * n + 1)) F) (OddIntervalField F n) :=
    algebraMap (MvPolynomial (WIdx (2 * n + 1)) F) (OddIntervalField F n)
  have hW : forall r : MvPolynomial (WIdx (2 * n + 1)) F,
      evalWToFracHom F n (MvPolynomial.aeval (R := F) (fun w : WIdx (2 * n + 1) =>
        MvPolynomial.X (Fin.natAdd (2 * n + 1) (wIdxFinEquiv (2 * n + 1) w))) r) =
      MvPolynomial.C (alg r) := by
    intro r
    induction r using MvPolynomial.induction_on with
    | C c =>
        simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, evalWToFracHom,
          RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C]
        rfl
    | add r1 r2 ih1 ih2 => simp only [map_add, ih1, ih2]
    | mul_X r1 w ih1 =>
        rw [map_mul, map_mul, ih1, map_mul, MvPolynomial.aeval_X]
        have hnot : Not ((Fin.natAdd (2 * n + 1) (wIdxFinEquiv (2 * n + 1) w)).val < 2 * n + 1) := by
          simp only [Fin.val_natAdd]; omega
        simp only [evalWToFracHom, RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X,
          hnot, dite_false]
        have hsub : Fin.mk ((Fin.natAdd (2 * n + 1) (wIdxFinEquiv (2 * n + 1) w)).val - (2 * n + 1))
            (by simp only [Fin.val_natAdd]; omega) =
            wIdxFinEquiv (2 * n + 1) w := Fin.ext (by simp only [Fin.val_natAdd]; omega)
        rw [hsub, Equiv.symm_apply_apply, <- map_mul MvPolynomial.C]
  have hX : forall i : Fin (2 * n + 1),
      evalWToFracHom F n (MvPolynomial.X (Fin.castAdd ((2 * n + 1) * (2 * n + 1) * (2 * n + 1)) i)) =
      MvPolynomial.X i := by
    intro i
    have hlt : (Fin.castAdd ((2 * n + 1) * (2 * n + 1) * (2 * n + 1)) i).val < 2 * n + 1 := i.isLt
    dsimp only [evalWToFracHom, RingHom.comp_apply]
    rw [MvPolynomial.map_X, MvPolynomial.eval_X]
    simp only [hlt, dite_true]
    have hieq : Fin.mk (Fin.castAdd ((2 * n + 1) * (2 * n + 1) * (2 * n + 1)) i).val hlt = i :=
      Fin.ext rfl
    rw [hieq]
  have hcomp : forall p : MvPolynomial (Fin (2 * n + 1)) (MvPolynomial (WIdx (2 * n + 1)) F),
      evalWToFracHom F n (flattenIntervalHom F (2 * n + 1) p) = MvPolynomial.map alg p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r =>
        have hflatC : flattenIntervalHom F (2 * n + 1) (MvPolynomial.C r) =
            MvPolynomial.aeval (R := F) (fun w : WIdx (2 * n + 1) =>
              MvPolynomial.X (Fin.natAdd (2 * n + 1) (wIdxFinEquiv (2 * n + 1) w))) r := by
          simp only [flattenIntervalHom, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C]
          rfl
        rw [hflatC, MvPolynomial.map_C]
        exact hW r
    | add p1 p2 ih1 ih2 => simp only [map_add, ih1, ih2]
    | mul_X p1 i ih1 =>
        have hflatX : flattenIntervalHom F (2 * n + 1) (MvPolynomial.X i) =
            MvPolynomial.X (Fin.castAdd ((2 * n + 1) * (2 * n + 1) * (2 * n + 1)) i) := by
          simp only [flattenIntervalHom, RingHom.comp_apply, MvPolynomial.map_X, MvPolynomial.eval_X]
        rw [map_mul, map_mul, ih1, hflatX, hX i, map_mul, MvPolynomial.map_X]
  exact hcomp (intervalPoly F (2 * n + 1) (2 * n + 1) 0)

/-- Relative ordering permutation `restrictPermPrefix pi` induced on `Fin N` by restricting a
permutation `pi : Equiv.Perm (Fin (N + M))` to the first `N` coordinates. -/
noncomputable def restrictPermPrefix {N M : Nat} (pi : Equiv.Perm (Fin (N + M))) :
    Equiv.Perm (Fin N) :=
  let rankFn : Fin N -> Nat := fun i =>
    ((Finset.univ : Finset (Fin N)).filter
      (fun j => (pi (Fin.castAdd M j)).val < (pi (Fin.castAdd M i)).val)).card
  have hlt : forall i : Fin N, rankFn i < N := by
    intro i
    have hss : Finset.filter (fun j : Fin N =>
        (pi (Fin.castAdd M j)).val < (pi (Fin.castAdd M i)).val) Finset.univ < Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine And.intro (Finset.filter_subset _ _) ?_
      intro heq
      have hi : Membership.mem (Finset.filter (fun j : Fin N =>
          (pi (Fin.castAdd M j)).val < (pi (Fin.castAdd M i)).val) Finset.univ) i := by
        rw [heq]; exact Finset.mem_univ i
      have hbad := (Finset.mem_filter.mp hi).2
      omega
    have hlt_card : (Finset.filter (fun j : Fin N =>
        (pi (Fin.castAdd M j)).val < (pi (Fin.castAdd M i)).val) Finset.univ).card < N := by
      simpa [Fintype.card_fin] using Finset.card_lt_card hss
    exact hlt_card
  have hmono : forall i j : Fin N,
      (pi (Fin.castAdd M i)).val < (pi (Fin.castAdd M j)).val -> rankFn i < rankFn j := by
    intro i j hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    . intro x hx
      exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ x)
        (Nat.lt_trans (Finset.mem_filter.mp hx).2 hij))
    . intro heq
      have hi_mem : Membership.mem (Finset.filter (fun x : Fin N =>
          (pi (Fin.castAdd M x)).val < (pi (Fin.castAdd M j)).val) Finset.univ) i :=
        Finset.mem_filter.mpr (And.intro (Finset.mem_univ i) hij)
      rw [<- heq] at hi_mem
      have hbad := (Finset.mem_filter.mp hi_mem).2
      omega
  have hinj : Function.Injective (fun i : Fin N => Fin.mk (rankFn i) (hlt i)) := by
    intro i j h
    by_cases h1 : (pi (Fin.castAdd M i)).val < (pi (Fin.castAdd M j)).val
    . have hm := hmono i j h1; have hv := congrArg Fin.val h; dsimp only at hv; omega
    . by_cases h2 : (pi (Fin.castAdd M j)).val < (pi (Fin.castAdd M i)).val
      . have hm := hmono j i h2; have hv := congrArg Fin.val h; dsimp only at hv; omega
      . have heq : pi (Fin.castAdd M i) = pi (Fin.castAdd M j) := Fin.ext (by omega)
        exact Fin.ext (by simpa using congrArg Fin.val (pi.injective heq))
  Equiv.ofBijective (fun i : Fin N => Fin.mk (rankFn i) (hlt i))
    ((Finite.injective_iff_bijective).mp hinj)

/-- `restrictPermPrefix pi` strictly preserves relative order of `Fin N` coordinates under `pi`. -/
theorem restrictPermPrefix_lt_iff {N M : Nat} (pi : Equiv.Perm (Fin (N + M))) (i j : Fin N) :
    (restrictPermPrefix pi i).val < (restrictPermPrefix pi j).val <->
      (pi (Fin.castAdd M i)).val < (pi (Fin.castAdd M j)).val := by
  have hmono : forall a b : Fin N,
      (pi (Fin.castAdd M a)).val < (pi (Fin.castAdd M b)).val ->
        (restrictPermPrefix pi a).val < (restrictPermPrefix pi b).val := by
    intro a b hab
    change ((Finset.univ : Finset (Fin N)).filter
        (fun x => (pi (Fin.castAdd M x)).val < (pi (Fin.castAdd M a)).val)).card <
      ((Finset.univ : Finset (Fin N)).filter
        (fun x => (pi (Fin.castAdd M x)).val < (pi (Fin.castAdd M b)).val)).card
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    . intro x hx
      exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ x)
        (Nat.lt_trans (Finset.mem_filter.mp hx).2 hab))
    . intro heq
      have ha : Membership.mem (Finset.filter (fun x : Fin N =>
          (pi (Fin.castAdd M x)).val < (pi (Fin.castAdd M b)).val) Finset.univ) a :=
        Finset.mem_filter.mpr (And.intro (Finset.mem_univ a) hab)
      rw [<- heq] at ha
      have hbad := (Finset.mem_filter.mp ha).2
      omega
  constructor
  . intro hlt
    by_cases h1 : (pi (Fin.castAdd M i)).val < (pi (Fin.castAdd M j)).val
    . exact h1
    . by_cases h2 : (pi (Fin.castAdd M j)).val < (pi (Fin.castAdd M i)).val
      . have := hmono j i h2; omega
      . have heq : i = j := by
          have hpi : pi (Fin.castAdd M i) = pi (Fin.castAdd M j) := Fin.ext (by omega)
          exact Fin.ext (by simpa using congrArg Fin.val (pi.injective hpi))
        rw [heq] at hlt; omega
  . exact hmono i j

/-- Edge map specializing `W`-labeled edges into constants in `OddIntervalField F n`. -/
noncomputable def specializeWEdge (F : Type*) [Field F] (n s : Nat)
    (e : ABPEdge F ((2 * n + 1) + (2 * n + 1) * (2 * n + 1) * (2 * n + 1)) s) :
    ABPEdge (OddIntervalField F n) (2 * n + 1) s :=
  let alg := algebraMap (MvPolynomial (WIdx (2 * n + 1)) F) (OddIntervalField F n)
  { src := e.src
    dst := e.dst
    label := match e.label with
      | .const c => .const (alg (MvPolynomial.C c))
      | .var v =>
          if hv : v.val < 2 * n + 1 then .var (Fin.mk v.val hv)
          else .const (alg (MvPolynomial.X
            ((wIdxFinEquiv (2 * n + 1)).symm (Fin.mk (v.val - (2 * n + 1)) (by omega))))) }

/-- Specializing `W`-labeled edges of an `OrderedABP F (N + N^3)` into constants in
`OddIntervalField F n` while keeping `X`-labeled edges as `Fin N` variables. -/
noncomputable def specializeWEdges (F : Type*) [Field F] (n : Nat)
    (A : OrderedABP F ((2 * n + 1) + (2 * n + 1) * (2 * n + 1) * (2 * n + 1))) :
    OrderedABP (OddIntervalField F n) (2 * n + 1) where
  numVerts := A.numVerts
  depth := A.depth
  src := A.src
  sink := A.sink
  level := A.level
  edges := A.edges.map (specializeWEdge F n A.numVerts)
  level_src := A.level_src
  level_sink := A.level_sink
  level_le := A.level_le
  src_unique := A.src_unique
  sink_unique := A.sink_unique
  edge_layered := fun e he => by
    cases List.mem_map.mp he with
    | intro e0 he0 =>
        rw [<- he0.2]
        exact A.edge_layered e0 he0.1

/-- Theorem 5 over `F[X, W]` (Jansen-Qiao-Sarma 2010): any `pi`-ordered ABP over `F` on variables
`X` (`2 * n + 1`) and `W` (`(2 * n + 1)^3`) computing `fullRankOddFlatPoly F n` reads some
`X`-variable at least `2 ^ n` times (hence `2 ^ n <= A.maxRead`). -/
theorem theorem5_universal_read_lb_over_F (F : Type*) [Field F] (n : Nat)
    (pi : Equiv.Perm (Fin ((2 * n + 1) + (2 * n + 1) * (2 * n + 1) * (2 * n + 1))))
    (A : OrderedABP F ((2 * n + 1) + (2 * n + 1) * (2 * n + 1) * (2 * n + 1)))
    (hord : A.IsPiOrdered pi)
    (heval : A.evalPoly = fullRankOddFlatPoly F n) :
    let N := 2 * n + 1
    let piX := restrictPermPrefix pi
    let yX := piX.symm (Fin.mk n (by omega))
    2 ^ n <= A.readCount (Fin.castAdd (N * N * N) yX) /\ 2 ^ n <= A.maxRead := by
  intro N piX yX
  have hpath : forall u v : Fin (specializeWEdges F n A).numVerts,
      (specializeWEdges F n A).HasPath u v -> A.HasPath u v := by
    intro u v hp
    induction hp with
    | refl x => exact @OrderedABP.HasPath.refl _ _ A x
    | @step u0 v0 w0 e he hsrc hdst _ ih =>
        cases List.mem_map.mp he with
        | intro e0 he0 =>
            have hsrc0 : e0.src = u0 := by rw [<- he0.2] at hsrc; exact hsrc
            have hdst0 : e0.dst = v0 := by rw [<- he0.2] at hdst; exact hdst
            exact OrderedABP.HasPath.step e0 he0.1 hsrc0 hdst0 ih
  have hAG_ord : (specializeWEdges F n A).IsPiOrdered piX := by
    intro e1 e2 he1 he2 i1 i2 hl1 hl2 hp
    cases List.mem_map.mp he1 with | intro a1 ha1 =>
    cases List.mem_map.mp he2 with | intro a2 ha2 =>
    have ha1_lab : a1.label = .var (Fin.castAdd (N * N * N) i1) := by
      rw [<- ha1.2] at hl1
      cases hlab : a1.label with
      | const c => simp [specializeWEdge, hlab] at hl1
      | var v =>
          simp only [specializeWEdge, hlab] at hl1
          by_cases hv : v.val < 2 * n + 1
          . simp only [hv, dite_true, ABPLabel.var.injEq] at hl1
            rw [<- hl1]; congr 1
          . simp [hv] at hl1
    have ha2_lab : a2.label = .var (Fin.castAdd (N * N * N) i2) := by
      rw [<- ha2.2] at hl2
      cases hlab : a2.label with
      | const c => simp [specializeWEdge, hlab] at hl2
      | var v =>
          simp only [specializeWEdge, hlab] at hl2
          by_cases hv : v.val < 2 * n + 1
          . simp only [hv, dite_true, ABPLabel.var.injEq] at hl2
            rw [<- hl2]; congr 1
          . simp [hv] at hl2
    have hpA : A.HasPath a1.dst a2.src := by
      rw [<- ha1.2, <- ha2.2] at hp
      exact hpath a1.dst a2.src hp
    exact (restrictPermPrefix_lt_iff pi i1 i2).mpr (hord a1 a2 ha1.1 ha2.1 _ _ ha1_lab ha2_lab hpA)
  have hAG_eval : (specializeWEdges F n A).evalPoly = fullRankOddPoly F n := by
    have hlab : forall e : ABPEdge F (N + N * N * N) A.numVerts,
        (specializeWEdge F n A.numVerts e).label.toPoly = evalWToFracHom F n e.label.toPoly := by
      intro e
      cases hl : e.label with
      | const c =>
          simp only [specializeWEdge, hl, ABPLabel.toPoly, evalWToFracHom, RingHom.comp_apply,
            MvPolynomial.map_C, MvPolynomial.eval_C]
      | var v =>
          simp only [specializeWEdge, hl, ABPLabel.toPoly, evalWToFracHom, RingHom.comp_apply,
            MvPolynomial.map_X, MvPolynomial.eval_X]
          by_cases hv : v.val < 2 * n + 1
          . simp [hv]
          . simp [hv]
    have hsteps : forall t (u v : Fin A.numVerts),
        (specializeWEdges F n A).evalSteps t u v = evalWToFracHom F n (A.evalSteps t u v) := by
      intro t
      induction t with
      | zero =>
          intro u v
          change (if u = v then (1 : MvPolynomial (Fin (2 * n + 1)) (OddIntervalField F n)) else 0) =
            evalWToFracHom F n (if u = v then 1 else 0)
          by_cases huv : u = v
          . subst huv; simp
          . simp [huv]
      | succ t ih =>
          intro u v
          simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt, ite_true, map_list_sum, List.map_map]
          change ((A.edges.map (specializeWEdge F n A.numVerts)).map (fun e =>
            if e.src = u then e.label.toPoly * (specializeWEdges F n A).evalSteps t e.dst v else 0)).sum =
            (A.edges.map (fun e => evalWToFracHom F n
              (if e.src = u then e.label.toPoly * A.evalSteps t e.dst v else 0))).sum
          rw [List.map_map]
          apply list_sum_map_congr
          intro e _
          simp only [Function.comp_apply]
          have hsrc_eq : (specializeWEdge F n A.numVerts e).src = e.src := rfl
          have hdst_eq : (specializeWEdge F n A.numVerts e).dst = e.dst := rfl
          rw [hsrc_eq, hdst_eq]
          by_cases hsrc : e.src = u
          . simp only [hsrc, ite_true, map_mul, hlab e, ih e.dst v]
          . simp [hsrc]
    have htop := hsteps A.depth A.src A.sink
    exact htop.trans (by
      have hev : A.evalSteps A.depth A.src A.sink = A.evalPoly := rfl
      rw [hev, heval, evalWToFracHom_fullRankOddFlatPoly F n])
  have hAG_read : (specializeWEdges F n A).readCount yX = A.readCount (Fin.castAdd (N * N * N) yX) := by
    simp only [OrderedABP.readCount, specializeWEdges, List.filter_map, List.length_map]
    congr 1
    induction A.edges with
    | nil => rfl
    | cons e tl ih =>
        simp only [List.filter_cons, Function.comp_apply]
        have hb : (specializeWEdge F n A.numVerts e).label.isVar yX =
            e.label.isVar (Fin.castAdd (N * N * N) yX) := by
          cases hl : e.label with
          | const c => simp [specializeWEdge, hl, ABPLabel.isVar]
          | var v =>
              simp only [specializeWEdge, hl, ABPLabel.isVar]
              by_cases hv : v.val < 2 * n + 1
              . simp only [hv, dite_true]
                by_cases heq : Fin.mk v.val hv = yX
                . have hveq : v = Fin.castAdd (N * N * N) yX := Fin.ext (by
                    have := congrArg Fin.val heq; simpa using this)
                  simp [hveq]
                . have hvne : Ne v (Fin.castAdd (N * N * N) yX) := fun h =>
                    heq (Fin.ext (by have := congrArg Fin.val h; simpa using this))
                  simp [heq, hvne]
              . have hvne : Ne v (Fin.castAdd (N * N * N) yX) := fun h => by
                  have := congrArg Fin.val h; simp only [Fin.val_castAdd] at this; exact hv (by omega)
                simp [hv, hvne]
        simp only [hb, ih]
  have hlb := theorem5_universal_read_lb_fracField F n piX (specializeWEdges F n A) hAG_ord hAG_eval
  rw [hAG_read] at hlb
  exact And.intro hlb.1 (Nat.le_trans hlb.1 (A.readCount_le_maxRead _))

end OddIntervalFullRank

end PNP.JansenQS10OddIntervalAndPermDetLB
