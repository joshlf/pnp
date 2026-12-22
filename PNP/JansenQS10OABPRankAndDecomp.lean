/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.JansenQS10OABPCore
import PNP.Nisan91NonCommABPCore

/-!
# Partial Derivative Rank Calculus, Decompositions, and Cut Bounds for Ordered ABPs

This module builds the algebraic lower-bound machinery for Maurice Jansen, Youming Qiao, and
Jayalal Sarma M.N., *"Bounding the Width of Ordered Algebraic Branching Programs"* (FSTTCS 2010,
LIPIcs Vol. 8, pp. 296-307; full version arXiv:1002.1496v1, Section 3), continuing
`PNP.JansenQS10OABPCore`:

1. **Non-Commutative Correspondence Bridge (`Section 3`):**
   - Bridges `OrderedABP F n` to `PNP.Nisan91NonCommABPCore` (`ABPLabel.toNCPoly`,
     `OrderedABP.evalNCSteps`, `OrderedABP.evalNCPoly`, `OrderedABP.ncToMvPoly_evalNCPoly`),
     proving that a `pi`-ordered ABP computes `0` commutatively if and only if it computes `0`
     non-commutatively (`OrderedABP.evalPoly_eq_zero_iff_evalNCPoly_eq_zero`).
2. **Partial Derivative Matrices and Rank Calculus (`Section 4`, Lemma 3):**
   - Defines `partialDerivMat` indexed by Boolean multilinear monomials across a bipartition,
     proving rank subadditivity (`matrix_rank_add_le`), rank-one bound for separable products
     (`rank_partialDerivMat_mul_separable_le_one`), inline Kronecker product (`kroneckerProd`)
     with mixed-product, unit, and rank laws (`kroneckerProd_mul`, `isUnit_kroneckerProd`,
     `rank_kroneckerProd_le`), and disjoint-variable multiplicativity
     (`partialDerivMat_mul_disjoint_kronecker`).
3. **Independent-Family Decompositions, Partial Derivatives, and Cut Bounds (`Section 5`):**
   - Proves Lemma 6 (`indepSet_decomp`), Corollary 1 (`pderiv_decomp`), Lemma 7
     (`read_ge_pderivMat_rank`), and the direct unhomogenized last-prefix-edge cut rank bounds
     (`cut_decomp_rank_le_after_eval`, `cut_decomp_rank_le`).
-/

set_option autoImplicit false

namespace PNP.JansenQS10OABPCore

open PNP.Nisan91NonCommABPCore

/-! ## Section 3: Non-Commutative Correspondence Bridge (`PNP.Nisan91NonCommABPCore`) -/

section NonCommBridge

/-- Non-commutative label weight in `NCPoly F n`. -/
noncomputable def ABPLabel.toNCPoly {F : Type*} [Semiring F] {n : Nat} :
    ABPLabel F n -> NCPoly F n
  | .var v => ncVar F v
  | .const c => ncConst c

/-- Abelianization `ncToMvPoly` sends `ABPLabel.toNCPoly` to `ABPLabel.toPoly`. -/
theorem ncToMvPoly_label {F : Type*} [CommSemiring F] {n : Nat} (l : ABPLabel F n) :
    ncToMvPoly l.toNCPoly = l.toPoly := by
  cases l with
  | var v => simp [ABPLabel.toNCPoly, ABPLabel.toPoly, ncVar, ncToMvPoly_ncMonomial]
  | const c => simp [ABPLabel.toNCPoly, ABPLabel.toPoly, ncConst, ncToMvPoly_ncMonomial]

/-- Non-commutative `t`-step path sum in `NCPoly F n`. -/
noncomputable def OrderedABP.evalNCSteps {F : Type*} [Semiring F] {n : Nat}
    (A : OrderedABP F n) :
    Nat -> Fin A.numVerts -> Fin A.numVerts -> NCPoly F n
  | 0, u, v => if u = v then 1 else 0
  | t + 1, u, v =>
      (A.edges.map (fun e =>
        if e.src = u then e.label.toNCPoly * A.evalNCSteps t e.dst v else 0)).sum

/-- Non-commutative polynomial computed by `A` in `NCPoly F n`. -/
noncomputable def OrderedABP.evalNCPoly {F : Type*} [Semiring F] {n : Nat}
    (A : OrderedABP F n) : NCPoly F n :=
  A.evalNCSteps A.depth A.src A.sink

/-- Abelianization of `A.evalNCPoly` equals `A.evalPoly`. -/
theorem OrderedABP.ncToMvPoly_evalNCPoly {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) : ncToMvPoly A.evalNCPoly = A.evalPoly := by
  have hsteps : forall t u v, ncToMvPoly (A.evalNCSteps t u v) = A.evalSteps t u v := by
    intro t
    induction t with
    | zero =>
        intro u v
        simp only [OrderedABP.evalNCSteps, OrderedABP.evalSteps, OrderedABP.evalStepsFilt]
        by_cases huv : u = v <;> simp [huv]
    | succ t ih =>
        intro u v
        simp only [OrderedABP.evalNCSteps, OrderedABP.evalSteps, OrderedABP.evalStepsFilt,
          ite_true, map_list_sum, List.map_map]
        apply list_sum_map_congr
        intro e _
        simp only [Function.comp_apply]
        by_cases hsrc : e.src = u
        . simp [hsrc, map_mul, ncToMvPoly_label, ih, OrderedABP.evalSteps]
        . simp [hsrc]
  exact hsteps A.depth A.src A.sink

/-- Predicate asserting that a word `w : List (Fin n)` is strictly increasing under `pi`. -/
def IsPiSortedWord {n : Nat} (pi : Equiv.Perm (Fin n)) : List (Fin n) -> Prop
  | [] => True
  | a :: tl => (forall b, Membership.mem tl b -> (pi a).val < (pi b).val) /\ IsPiSortedWord pi tl

/-- Word exponent multiset in `Finsupp (Fin n) Nat`. -/
noncomputable def ncWordExp {n : Nat} (w : List (Fin n)) : Finsupp (Fin n) Nat :=
  (w.map (fun i => Finsupp.single i 1)).sum

/-- Two strictly `pi`-sorted words with the same exponent vector are identical. -/
theorem isPiSortedWord_inj_of_exp {n : Nat} (pi : Equiv.Perm (Fin n)) :
    forall w1 w2 : List (Fin n),
      IsPiSortedWord pi w1 -> IsPiSortedWord pi w2 ->
      ncWordExp w1 = ncWordExp w2 -> w1 = w2 := by
  have hmem : forall (x : Fin n) (l : List (Fin n)), 0 < (ncWordExp l) x -> Membership.mem l x := by
    intro x l
    induction l with
    | nil => intro h; simp [ncWordExp] at h
    | cons c t ihc =>
        intro h
        simp only [ncWordExp, List.map_cons, List.sum_cons, Finsupp.add_apply,
          Finsupp.single_apply] at h
        by_cases hcx : c = x
        . subst hcx; exact List.mem_cons_self ..
        . simp only [hcx, ite_false, Nat.zero_add] at h
          exact List.mem_cons_of_mem c (ihc h)
  intro w1
  induction w1 with
  | nil =>
      intro w2 _ _ hexp
      cases w2 with
      | nil => rfl
      | cons b tl2 =>
          have hval : (ncWordExp (b :: tl2)) b = 0 := by rw [<- hexp]; rfl
          simp only [ncWordExp, List.map_cons, List.sum_cons, Finsupp.add_apply,
            Finsupp.single_eq_same] at hval
          omega
  | cons a tl1 ih =>
      intro w2 hs1 hs2 hexp
      cases w2 with
      | nil =>
          have hval : (ncWordExp (a :: tl1)) a = 0 := by rw [hexp]; rfl
          simp only [ncWordExp, List.map_cons, List.sum_cons, Finsupp.add_apply,
            Finsupp.single_eq_same] at hval
          omega
      | cons b tl2 =>
          have ha_in := hmem a (b :: tl2) (by
            rw [<- hexp]
            simp only [ncWordExp, List.map_cons, List.sum_cons, Finsupp.add_apply,
              Finsupp.single_eq_same]; omega)
          have hb_in := hmem b (a :: tl1) (by
            rw [hexp]
            simp only [ncWordExp, List.map_cons, List.sum_cons, Finsupp.add_apply,
              Finsupp.single_eq_same]; omega)
          have hab : a = b := by
            rcases List.mem_cons.mp ha_in with rfl | ha_tl2
            . rfl
            . rcases List.mem_cons.mp hb_in with rfl | hb_tl1
              . rfl
              . have h1 := hs1.1 b hb_tl1; have h2 := hs2.1 a ha_tl2; omega
          subst hab
          have hexp_tl : ncWordExp tl1 = ncWordExp tl2 := by
            ext x
            have hfx := congrArg (fun f => f x) hexp
            simp only [ncWordExp, List.map_cons, List.sum_cons, Finsupp.add_apply] at hfx
            exact Nat.add_left_cancel hfx
          rw [ih tl2 hs1.2 hs2.2 hexp_tl]

/-- Every word with nonzero coefficient in `A.evalNCSteps` of a `pi`-ordered ABP is strictly
`pi`-sorted, and every variable in it has a witness edge reachable from `u`. -/
theorem OrderedABP.evalNCSteps_support_sorted {F : Type*} [Semiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hord : A.IsPiOrdered pi) (t : Nat) :
    forall u v : Fin A.numVerts, forall w : List (Fin n),
      Ne (ncCoeff w (A.evalNCSteps t u v)) 0 ->
      IsPiSortedWord pi w /\
      forall x, Membership.mem w x ->
        exists e : ABPEdge F n A.numVerts,
          Membership.mem A.edges e /\ e.label = .var x /\ A.HasPath u e.src := by
  induction t with
  | zero =>
      intro u v w hnz
      simp only [OrderedABP.evalNCSteps] at hnz
      by_cases huv : u = v
      . simp only [huv, ite_true] at hnz
        have hw : w = [] := by
          by_cases hnil : w = []
          . exact hnil
          . have h1 : (1 : NCPoly F n) = ncMonomial [] 1 := rfl
            rw [h1, ncCoeff_ncMonomial] at hnz
            have hne : Ne ([] : List (Fin n)) w := fun h => hnil h.symm
            exact False.elim (hnz (by simp [hne]))
        subst hw
        exact And.intro trivial (fun _ hx => False.elim (List.not_mem_nil hx))
      . simp [huv] at hnz
  | succ t ih =>
      intro u v w hnz
      simp only [OrderedABP.evalNCSteps] at hnz
      have hex : exists e : ABPEdge F n A.numVerts,
          Membership.mem A.edges e /\ e.src = u /\
          Ne (ncCoeff w (e.label.toNCPoly * A.evalNCSteps t e.dst v)) 0 := by
        by_cases hall : forall e : ABPEdge F n A.numVerts, Membership.mem A.edges e ->
            ncCoeff w (if e.src = u then e.label.toNCPoly * A.evalNCSteps t e.dst v else 0) = 0
        . have hlin : forall l : List (ABPEdge F n A.numVerts),
              (forall e, Membership.mem l e ->
                ncCoeff w (if e.src = u then e.label.toNCPoly * A.evalNCSteps t e.dst v else 0) = 0) ->
              ncCoeff w (l.map (fun e =>
                if e.src = u then e.label.toNCPoly * A.evalNCSteps t e.dst v else 0)).sum = 0 := by
            intro l hl
            induction l with
            | nil => simp
            | cons a tl ihl =>
                simp only [List.map_cons, List.sum_cons, ncCoeff_add,
                  hl a (List.mem_cons_self ..), zero_add]
                exact ihl (fun x hx => hl x (List.mem_cons_of_mem a hx))
          exact False.elim (hnz (hlin A.edges hall))
        . cases Classical.not_forall.mp hall with
          | intro e he =>
              have hpair := Classical.not_imp.mp he
              by_cases hsrc : e.src = u
              . have he_nz := hpair.2
                simp only [hsrc, ite_true] at he_nz
                exact Exists.intro e (And.intro hpair.1 (And.intro hsrc he_nz))
              . exact False.elim (hpair.2 (by simp [hsrc]))
      cases hex with
      | intro e he =>
          have he_mem := he.1
          have hsrc := he.2.1
          have hmul_nz := he.2.2
          cases hl : e.label with
          | const _ =>
              simp only [hl, ABPLabel.toNCPoly] at hmul_nz
              rw [ncCoeff_mul] at hmul_nz
              have hnz' : Ne (ncCoeff w (A.evalNCSteps t e.dst v)) 0 := by
                intro h0
                apply hmul_nz
                apply Finset.sum_eq_zero
                intro k _
                by_cases hk0 : k.val = 0
                . simp [hk0, h0]
                . have htake : Ne (w.take k.val) [] := by
                    intro hnil
                    have hlen := congrArg List.length hnil
                    rw [List.length_take] at hlen
                    have hle : k.val <= w.length := Nat.lt_succ_iff.mp k.isLt
                    simp only [List.length_nil] at hlen
                    omega
                  simp [ncCoeff_ncConst, htake]
              have hres := ih e.dst v w hnz'
              refine And.intro hres.1 ?_
              intro x hx
              cases hres.2 x hx with
              | intro e' he' =>
                  exact Exists.intro e' (And.intro he'.1 (And.intro he'.2.1
                    (OrderedABP.HasPath.step e he_mem hsrc rfl he'.2.2)))
          | var i =>
              simp only [hl, ABPLabel.toNCPoly] at hmul_nz
              rw [ncCoeff_mul] at hmul_nz
              cases w with
              | nil =>
                  apply False.elim
                  apply hmul_nz
                  apply Finset.sum_eq_zero
                  intro k _
                  simp [ncCoeff_ncVar]
              | cons a tl =>
                  have h1 : Finset.sum Finset.univ (fun k : Fin ((a :: tl).length + 1) =>
                      ncCoeff ((a :: tl).take k.val) (ncVar F i) *
                      ncCoeff ((a :: tl).drop k.val) (A.evalNCSteps t e.dst v)) =
                      (if [a] = [i] then 1 else 0) * ncCoeff tl (A.evalNCSteps t e.dst v) := by
                    rw [Finset.sum_eq_single (Fin.mk 1 (by simp))]
                    . simp [ncCoeff_ncVar]
                    . intro k _ hk1
                      have hkval : Ne k.val 1 := fun h => hk1 (Fin.ext h)
                      have hne : Ne ((a :: tl).take k.val) [i] := by
                        intro heq
                        have hlen := congrArg List.length heq
                        rw [List.length_take] at hlen
                        have hle : k.val <= (a :: tl).length := Nat.lt_succ_iff.mp k.isLt
                        simp only [List.length_singleton] at hlen
                        omega
                      simp [ncCoeff_ncVar, hne]
                    . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
                  rw [h1] at hmul_nz
                  by_cases hai : a = i
                  . subst hai
                    simp only [ite_true, one_mul] at hmul_nz
                    have hres := ih e.dst v tl hmul_nz
                    constructor
                    . refine And.intro ?_ hres.1
                      intro b hb
                      cases hres.2 b hb with
                      | intro e' he' => exact hord e e' he_mem he'.1 a b hl he'.2.1 he'.2.2
                    . intro x hx
                      rcases List.mem_cons.mp hx with rfl | hxtl
                      . exact Exists.intro e (And.intro he_mem (And.intro hl
                          (by rw [hsrc]; exact OrderedABP.HasPath.refl u)))
                      . cases hres.2 x hxtl with
                        | intro e' he' =>
                            exact Exists.intro e' (And.intro he'.1 (And.intro he'.2.1
                              (OrderedABP.HasPath.step e he_mem hsrc rfl he'.2.2)))
                  . have hne : Ne [a] [i] := fun h => hai (List.cons.inj h).1
                    simp [hne] at hmul_nz

/-- Paper Section 1 identity-testing equivalence: for any `pi`-ordered ABP `A`, `A.evalPoly = 0`
if and only if its non-commutative lift `A.evalNCPoly = 0`. -/
theorem OrderedABP.evalPoly_eq_zero_iff_evalNCPoly_eq_zero {F : Type*} [CommRing F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hord : A.IsPiOrdered pi) :
    A.evalPoly = 0 <-> A.evalNCPoly = 0 := by
  have hlist : forall l : List (Fin n),
      (l.map (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) F))).prod =
        MvPolynomial.monomial (ncWordExp l) 1 := by
    intro l
    induction l with
    | nil => simp [ncWordExp]
    | cons a tl ihl =>
        rw [List.map_cons, List.prod_cons, ihl]
        unfold ncWordExp
        rw [List.map_cons, List.sum_cons, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
          one_mul]
  constructor
  . intro h0
    apply ncCoeff_ext
    intro w
    rw [ncCoeff_zero]
    by_cases hnz : ncCoeff w A.evalNCPoly = 0
    . exact hnz
    . have hsorted : IsPiSortedWord pi w :=
        (A.evalNCSteps_support_sorted pi hord A.depth A.src A.sink w hnz).1
      have hcoeff : A.evalPoly.coeff (ncWordExp w) = ncCoeff w A.evalNCPoly := by
        rw [<- A.ncToMvPoly_evalNCPoly]
        have hf : A.evalNCPoly =
            Finset.sum A.evalNCPoly.coeff.support (fun m =>
              ncMonomial (FreeMonoid.toList m) (A.evalNCPoly.coeff m)) := by
          apply ncCoeff_ext
          intro u
          rw [ncCoeff_sum]
          by_cases hu : Membership.mem A.evalNCPoly.coeff.support (FreeMonoid.ofList u)
          . rw [Finset.sum_eq_single (FreeMonoid.ofList u)]
            . simp only [ncCoeff_ncMonomial, FreeMonoid.toList_ofList, ite_true]; rfl
            . intro m _ hne
              have hne' : Ne (FreeMonoid.toList m) u := fun h => hne (by rw [<- h]; rfl)
              simp [hne']
            . intro hnot; exact False.elim (hnot hu)
          . have h0c : ncCoeff u A.evalNCPoly = 0 := Finsupp.notMem_support_iff.mp hu
            rw [h0c]
            symm
            apply Finset.sum_eq_zero
            intro m hm
            have hne' : Ne (FreeMonoid.toList m) u := fun h => hu (by rw [<- h]; exact hm)
            simp [hne']
        conv_lhs => rw [hf]
        rw [map_sum, MvPolynomial.coeff_sum]
        rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
        . rw [ncToMvPoly_ncMonomial]
          have hto : FreeMonoid.toList (FreeMonoid.ofList w) = w := rfl
          rw [hto, hlist w, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
          simp only [ite_true]; rfl
        . intro m hm hne
          rw [ncToMvPoly_ncMonomial, hlist _, MvPolynomial.C_mul_monomial, mul_one,
            MvPolynomial.coeff_monomial]
          have hm_nz : Ne (ncCoeff (FreeMonoid.toList m) A.evalNCPoly) 0 :=
            Finsupp.mem_support_iff.mp hm
          have hm_sorted := (A.evalNCSteps_support_sorted pi hord A.depth A.src A.sink _ hm_nz).1
          have hne_list : Ne (FreeMonoid.toList m) w := fun h => hne (by rw [<- h]; rfl)
          have hne_exp : Ne (ncWordExp (FreeMonoid.toList m)) (ncWordExp w) :=
            fun hexp => hne_list (isPiSortedWord_inj_of_exp pi _ _ hm_sorted hsorted hexp)
          simp [hne_exp]
        . intro hnot
          exact False.elim (hnz (Finsupp.notMem_support_iff.mp hnot))
      rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
      exact False.elim (hnz hcoeff.symm)
  . intro hnc
    rw [<- A.ncToMvPoly_evalNCPoly, hnc, map_zero]

/-- Cumulative vertex count before stage `k` when compiling a homogeneous `NCABP F n d` into a
single-label `OrderedABP F n` (Lemma 1 part 1). -/
def ncLayerOffset {F : Type*} {n d : Nat} (B : NCABP F n d) : Nat -> Nat
  | 0 => 1
  | k + 1 =>
      if hk : k < d then
        ncLayerOffset B k + B.width (Fin.mk k (Nat.lt_succ_of_lt hk)) +
          B.width (Fin.mk k (Nat.lt_succ_of_lt hk)) * n
      else ncLayerOffset B k

/-- Total vertex count of the compiled `OrderedABP` for `B : NCABP F n d` (Lemma 1 part 1). -/
def ncCompiledVerts {F : Type*} {n d : Nat} (B : NCABP F n d) : Nat :=
  ncLayerOffset B d + B.width (Fin.mk d (Nat.lt_succ_self d)) + 1

/-- Upper bound `ncCompiledVerts B <= (n + 1) * B.totalSize + 2` (Lemma 1 part 1 size bound). -/
theorem ncCompiledVerts_le {F : Type*} {n d : Nat} (B : NCABP F n d) :
    ncCompiledVerts B <= (n + 1) * B.totalSize + 2 := by
  have hoff : forall k : Nat, k <= d ->
      ncLayerOffset B k <=
        1 + (n + 1) * Finset.sum (Finset.range k) (fun j =>
          if hj : j < d + 1 then B.width (Fin.mk j hj) else 0) := by
    intro k
    induction k with
    | zero => intro _; simp [ncLayerOffset]
    | succ k ih =>
        intro hk1
        have hk : k < d := Nat.lt_of_succ_le hk1
        have hih := ih (Nat.le_of_lt hk)
        simp only [ncLayerOffset, hk, dite_true, Finset.sum_range_succ, Nat.lt_succ_of_lt hk]
        have hmul : (n + 1) * B.width (Fin.mk k (Nat.lt_succ_of_lt hk)) =
            B.width (Fin.mk k (Nat.lt_succ_of_lt hk)) +
              B.width (Fin.mk k (Nat.lt_succ_of_lt hk)) * n := by ring
        have hdist : (n + 1) * (Finset.sum (Finset.range k) (fun j =>
            if hj : j < d + 1 then B.width (Fin.mk j hj) else 0) +
            B.width (Fin.mk k (Nat.lt_succ_of_lt hk))) =
            (n + 1) * Finset.sum (Finset.range k) (fun j =>
              if hj : j < d + 1 then B.width (Fin.mk j hj) else 0) +
            (n + 1) * B.width (Fin.mk k (Nat.lt_succ_of_lt hk)) := by ring
        omega
  have htot : B.totalSize =
      Finset.sum (Finset.range (d + 1)) (fun j =>
        if hj : j < d + 1 then B.width (Fin.mk j hj) else 0) := by
    rw [NCABP.totalSize, <- Fin.sum_univ_eq_sum_range
      (fun j => if hj : j < d + 1 then B.width (Fin.mk j hj) else 0) (d + 1)]
    apply Finset.sum_congr rfl
    intro j _
    simp [j.isLt]
  have hd := hoff d (Nat.le_refl d)
  simp only [ncCompiledVerts]
  rw [htot, Finset.sum_range_succ]
  simp only [Nat.lt_succ_self d, dite_true]
  have hlast : B.width (Fin.mk d (Nat.lt_succ_self d)) <=
      (n + 1) * B.width (Fin.mk d (Nat.lt_succ_self d)) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have hdist : (n + 1) * (Finset.sum (Finset.range d) (fun j =>
      if hj : j < d + 1 then B.width (Fin.mk j hj) else 0) +
      B.width (Fin.mk d (Nat.lt_succ_self d))) =
      (n + 1) * Finset.sum (Finset.range d) (fun j =>
        if hj : j < d + 1 then B.width (Fin.mk j hj) else 0) +
      (n + 1) * B.width (Fin.mk d (Nat.lt_succ_self d)) := by ring
  omega

end NonCommBridge

/-! ## Section 4: Partial Derivative Matrices and Rank Calculus (Lemma 3) -/

section PartialDerivMatrix

/-- Multilinear exponent vector associated to bipartition `part` and Boolean vectors `e, f`. -/
noncomputable def boolExp {n m1 m2 : Nat} (part : Equiv (Fin n) (Sum (Fin m1) (Fin m2)))
    (e : Fin m1 -> Bool) (f : Fin m2 -> Bool) : Finsupp (Fin n) Nat :=
  Finsupp.equivFunOnFinite.symm (fun v =>
    match part v with
    | Sum.inl i => if e i then 1 else 0
    | Sum.inr j => if f j then 1 else 0)

/-- Evaluation of `boolExp` at a variable `v : Fin n`. -/
@[simp] theorem boolExp_apply {n m1 m2 : Nat} (part : Equiv (Fin n) (Sum (Fin m1) (Fin m2)))
    (e : Fin m1 -> Bool) (f : Fin m2 -> Bool) (v : Fin n) :
    boolExp part e f v =
      match part v with
      | Sum.inl i => if e i then 1 else 0
      | Sum.inr j => if f j then 1 else 0 := rfl

/-- Partial derivative matrix `M_p` of `p : MvPolynomial (Fin n) F` with respect to bipartition
`part : Equiv (Fin n) (Sum (Fin m1) (Fin m2))` (Section 2.2). -/
noncomputable def partialDerivMat {F : Type*} [CommSemiring F] {n m1 m2 : Nat}
    (part : Equiv (Fin n) (Sum (Fin m1) (Fin m2))) (p : MvPolynomial (Fin n) F) :
    Matrix (Fin m1 -> Bool) (Fin m2 -> Bool) F :=
  fun e f => p.coeff (boolExp part e f)

/-- Lemma 3 (part 1): `partialDerivMat` is additive. -/
theorem partialDerivMat_add {F : Type*} [CommSemiring F] {n m1 m2 : Nat}
    (part : Equiv (Fin n) (Sum (Fin m1) (Fin m2))) (p q : MvPolynomial (Fin n) F) :
    partialDerivMat part (p + q) = partialDerivMat part p + partialDerivMat part q := by
  ext e f
  simp only [partialDerivMat, Matrix.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]

/-- `partialDerivMat` of `0` is `0`. -/
theorem partialDerivMat_zero {F : Type*} [CommSemiring F] {n m1 m2 : Nat}
    (part : Equiv (Fin n) (Sum (Fin m1) (Fin m2))) :
    partialDerivMat part (0 : MvPolynomial (Fin n) F) = 0 := by
  ext e f
  simp only [partialDerivMat, Matrix.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- `partialDerivMat` commutes with scalar multiplication. -/
theorem partialDerivMat_smul {F : Type*} [CommSemiring F] {n m1 m2 : Nat}
    (part : Equiv (Fin n) (Sum (Fin m1) (Fin m2))) (c : F) (p : MvPolynomial (Fin n) F) :
    partialDerivMat part (HSMul.hSMul c p) = HSMul.hSMul c (partialDerivMat part p) := by
  ext e f
  exact MvPolynomial.coeff_smul (boolExp part e f) c p

/-- Matrix rank subadditivity over a field: `rank (A + B) <= rank A + rank B`. -/
theorem matrix_rank_add_le {F : Type*} [Field F] {m n : Type*} [Fintype n]
    (A B : Matrix m n F) : (A + B).rank <= A.rank + B.rank := by
  simp only [Matrix.rank]
  have hle : LinearMap.range (A + B).mulVecLin <=
      max (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin) := by
    intro y hy
    cases hy with
    | intro x hx =>
        rw [<- hx]
        have hadd : (A + B).mulVecLin x = A.mulVecLin x + B.mulVecLin x := by
          ext i; simp
        rw [hadd]
        exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x) (LinearMap.mem_range_self _ x)
  have hsurjA : Function.Surjective A.mulVecLin.rangeRestrict := fun y => by
    cases y.2 with | intro x hx => exact Exists.intro x (Subtype.ext hx)
  have hsurjB : Function.Surjective B.mulVecLin.rangeRestrict := fun y => by
    cases y.2 with | intro x hx => exact Exists.intro x (Subtype.ext hx)
  have _ : FiniteDimensional F (LinearMap.range A.mulVecLin) :=
    FiniteDimensional.of_surjective A.mulVecLin.rangeRestrict hsurjA
  have _ : FiniteDimensional F (LinearMap.range B.mulVecLin) :=
    FiniteDimensional.of_surjective B.mulVecLin.rangeRestrict hsurjB
  let Ssup : Submodule F (m -> F) :=
    max (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have _ : FiniteDimensional F Ssup := Submodule.finiteDimensional_sup _ _
  have hmono : Module.finrank F (LinearMap.range (A + B).mulVecLin) <=
      Module.finrank F Ssup := Submodule.finrank_mono hle
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  change Module.finrank F Ssup + _ = _ at hgrass
  omega

/-- Matrix rank subadditivity for finite sums over a field. -/
theorem matrix_rank_finset_sum_le {F : Type*} [Field F] {iota m n : Type*} [Fintype n]
    (s : Finset iota) (M : iota -> Matrix m n F) :
    (Finset.sum s M).rank <= Finset.sum s (fun i => (M i).rank) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact Nat.le_trans (matrix_rank_add_le (M a) (Finset.sum s M))
        (Nat.add_le_add_left ih _)

/-- Matrix rank subadditivity for list sums over a field. -/
theorem matrix_rank_list_sum_le {F : Type*} [Field F] {alpha m n : Type*} [Fintype n]
    (l : List alpha) (M : alpha -> Matrix m n F) :
    (l.map M).sum.rank <= (l.map (fun a => (M a).rank)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.le_trans (matrix_rank_add_le (M a) (tl.map M).sum)
        (Nat.add_le_add_left ih _)

/-- Rank of a rank-one outer product `Matrix.vecMulVec u v` is at most `1`. -/
theorem matrix_rank_vecMulVec_le_one {F : Type*} [Field F] {m n : Type*} [Fintype n]
    (u : m -> F) (v : n -> F) : (Matrix.vecMulVec u v).rank <= 1 := by
  have hfac : Matrix.vecMulVec u v =
      Matrix.of (fun i (_ : Fin 1) => u i) * Matrix.of (fun (_ : Fin 1) j => v j) := by
    ext i j; simp [Matrix.vecMulVec_apply, Matrix.mul_apply]
  rw [hfac]
  have hw : (Matrix.of (fun i (_ : Fin 1) => u i)).rank <= 1 := by
    simpa [Fintype.card_fin] using Matrix.rank_le_card_width (Matrix.of (fun i (_ : Fin 1) => u i))
  exact Nat.le_trans (Matrix.rank_mul_le_left _ _) hw

/-- Lower bound on matrix rank from an invertible `r x r` submatrix. -/
theorem matrix_rank_ge_of_isUnit_submatrix {F : Type*} [Field F] {m n : Type*} [Fintype n]
    {r : Nat} (A : Matrix m n F) (rowIdx : Fin r -> m) (colIdx : Fin r -> n)
    (hu : IsUnit (A.submatrix rowIdx colIdx)) : r <= A.rank := by
  have h1 : (A.submatrix rowIdx colIdx).rank = r := by
    rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]
  rw [<- h1]
  exact Matrix.rank_submatrix_le A rowIdx colIdx

/-- Lower bound on matrix rank from an `r x r` submatrix with nonzero determinant over a field. -/
theorem matrix_rank_ge_of_det_ne_zero_submatrix {F : Type*} [Field F] {m n : Type*} [Fintype n]
    {r : Nat} (A : Matrix m n F) (rowIdx : Fin r -> m) (colIdx : Fin r -> n)
    (hdet : Ne (A.submatrix rowIdx colIdx).det 0) : r <= A.rank :=
  matrix_rank_ge_of_isUnit_submatrix A rowIdx colIdx
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))

/-- Lemma 3 (part 3): if `p` depends only on `Y` variables and `q` depends only on `Z` variables,
then `partialDerivMat part (p * q)` is an outer product `vecMulVec`. -/
theorem partialDerivMat_mul_separable {F : Type*} [CommSemiring F] {n m1 m2 : Nat}
    (part : Equiv (Fin n) (Sum (Fin m1) (Fin m2)))
    {p q : MvPolynomial (Fin n) F}
    (hp : DependsOnlyOn (fun v => (part v).isLeft = true) p)
    (hq : DependsOnlyOn (fun v => (part v).isRight = true) q) :
    partialDerivMat part (p * q) =
      Matrix.vecMulVec
        (fun e => p.coeff (boolExp part e (fun _ => false)))
        (fun f => q.coeff (boolExp part (fun _ => false) f)) := by
  ext e f
  simp only [partialDerivMat, Matrix.vecMulVec_apply, MvPolynomial.coeff_mul]
  let dL := boolExp part e (fun _ => false)
  let dR := boolExp part (fun _ => false) f
  have hsum : dL + dR = boolExp part e f := by
    ext v
    simp only [Finsupp.add_apply, dL, dR, boolExp_apply]
    cases part v <;> simp
  rw [Finset.sum_eq_single (Prod.mk dL dR)]
  . intro pair hmem hne
    have hadd : pair.1 + pair.2 = boolExp part e f := Finset.mem_antidiagonal.mp hmem
    by_cases hp0 : p.coeff pair.1 = 0
    . simp [hp0]
    . by_cases hq0 : q.coeff pair.2 = 0
      . simp [hq0]
      . have hp1 : pair.1 = dL := by
          ext v
          have hv_add : pair.1 v + pair.2 v = boolExp part e f v := by rw [<- hadd]; rfl
          cases hpart : part v with
          | inl i =>
              have hq2 : pair.2 v = 0 := by
                by_cases hz : pair.2 v = 0
                . exact hz
                . have hr := hq pair.2 hq0 v hz; simp [hpart] at hr
              simp only [boolExp_apply, hpart] at hv_add
              simp only [dL, boolExp_apply, hpart]; omega
          | inr j =>
              have hp2 : pair.1 v = 0 := by
                by_cases hz : pair.1 v = 0
                . exact hz
                . have hl := hp pair.1 hp0 v hz; simp [hpart] at hl
              simp only [dL, boolExp_apply, hpart]; exact hp2
        have hq1 : pair.2 = dR := by
          ext v
          have hv_add : pair.1 v + pair.2 v = boolExp part e f v := by rw [<- hadd]; rfl
          rw [hp1] at hv_add
          have hv_sum : dL v + dR v = boolExp part e f v := by rw [<- hsum]; rfl
          omega
        exact False.elim (hne (Prod.ext hp1 hq1))
  . intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr hsum))

/-- Lemma 3 (part 3, rank bound): `(partialDerivMat part (p * q)).rank <= 1`. -/
theorem rank_partialDerivMat_mul_separable_le_one {F : Type*} [Field F] {n m1 m2 : Nat}
    (part : Equiv (Fin n) (Sum (Fin m1) (Fin m2)))
    {p q : MvPolynomial (Fin n) F}
    (hp : DependsOnlyOn (fun v => (part v).isLeft = true) p)
    (hq : DependsOnlyOn (fun v => (part v).isRight = true) q) :
    (partialDerivMat part (p * q)).rank <= 1 := by
  rw [partialDerivMat_mul_separable part hp hq]
  exact matrix_rank_vecMulVec_le_one _ _

/-- Inline Kronecker product of two matrices over any commutative semiring. -/
def kroneckerProd {R : Type*} [CommSemiring R] {m1 n1 m2 n2 : Type*}
    (A : Matrix m1 n1 R) (B : Matrix m2 n2 R) :
    Matrix (Prod m1 m2) (Prod n1 n2) R :=
  fun i j => A i.1 j.1 * B i.2 j.2

/-- Mixed-product law for `kroneckerProd`: `kroneckerProd A B * kroneckerProd C D`. -/
theorem kroneckerProd_mul {R : Type*} [CommSemiring R]
    {m1 k1 n1 m2 k2 n2 : Type*} [Fintype k1] [Fintype k2]
    (A : Matrix m1 k1 R) (B : Matrix m2 k2 R)
    (C : Matrix k1 n1 R) (D : Matrix k2 n2 R) :
    kroneckerProd A B * kroneckerProd C D = kroneckerProd (A * C) (B * D) := by
  ext i j
  cases i with
  | mk i1 i2 =>
      cases j with
      | mk j1 j2 =>
          simp only [Matrix.mul_apply, kroneckerProd, Fintype.sum_prod_type]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a1 _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a2 _
          ring

/-- Kronecker product of identity matrices is the identity matrix. -/
theorem kroneckerProd_one {R : Type*} [CommSemiring R] {m1 m2 : Type*}
    [DecidableEq m1] [DecidableEq m2] :
    kroneckerProd (1 : Matrix m1 m1 R) (1 : Matrix m2 m2 R) = 1 := by
  ext i j
  cases i with
  | mk i1 i2 =>
      cases j with
      | mk j1 j2 =>
          simp only [kroneckerProd, Matrix.one_apply, Prod.mk.injEq]
          by_cases h1 : i1 = j1
          . by_cases h2 : i2 = j2 <;> simp [h1, h2]
          . simp [h1]

/-- Kronecker product of two invertible square matrices is invertible. -/
theorem isUnit_kroneckerProd {R : Type*} [CommSemiring R] {m1 m2 : Type*}
    [Fintype m1] [Fintype m2] [DecidableEq m1] [DecidableEq m2]
    {A : Matrix m1 m1 R} {B : Matrix m2 m2 R} (hA : IsUnit A) (hB : IsUnit B) :
    IsUnit (kroneckerProd A B) := by
  cases hA with
  | intro uA huA =>
      cases hB with
      | intro uB huB =>
          rw [<- huA, <- huB]
          refine isUnit_iff_exists.mpr
            (Exists.intro (kroneckerProd (uA.inv : Matrix m1 m1 R)
              (uB.inv : Matrix m2 m2 R)) (And.intro ?_ ?_))
          . rw [kroneckerProd_mul, uA.val_inv, uB.val_inv, kroneckerProd_one]
          . rw [kroneckerProd_mul, uA.inv_val, uB.inv_val, kroneckerProd_one]

/-- Rank factorization of any matrix `M : Matrix m n F` over a field through `Fin M.rank`. -/
theorem matrix_rank_factor {F : Type*} [Field F] {m n : Type*} [Fintype n]
    (M : Matrix m n F) :
    exists (U : Matrix m (Fin M.rank) F) (V : Matrix (Fin M.rank) n F), M = U * V := by
  classical
  have hsurj : Function.Surjective M.mulVecLin.rangeRestrict := fun y => by
    cases y.2 with | intro x hx => exact Exists.intro x (Subtype.ext hx)
  have _ : FiniteDimensional F (LinearMap.range M.mulVecLin) :=
    FiniteDimensional.of_surjective M.mulVecLin.rangeRestrict hsurj
  let b := Module.finBasis F (LinearMap.range M.mulVecLin)
  let U : Matrix m (Fin M.rank) F := fun i r => (b r : m -> F) i
  let V : Matrix (Fin M.rank) n F := fun r j =>
    b.repr (Subtype.mk (M.mulVecLin (Pi.single j 1)) (LinearMap.mem_range_self _ _)) r
  refine Exists.intro U (Exists.intro V ?_)
  ext i j
  have hsum := b.sum_repr (Subtype.mk (M.mulVecLin (Pi.single j 1)) (LinearMap.mem_range_self _ _))
  have hval := congrArg (fun x : LinearMap.range M.mulVecLin => (x : m -> F) i) hsum
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at hval
  have hcol : M.mulVecLin (Pi.single j 1) i = M i j := by
    change (M.mulVec (Pi.single j 1)) i = M i j
    simp [Matrix.mulVec_single]
  rw [hcol] at hval
  rw [<- hval, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp only [U, V, mul_comm]

/-- Rank of a Kronecker product over a field is at most the product of ranks. -/
theorem rank_kroneckerProd_le {F : Type*} [Field F] {m1 n1 m2 n2 : Type*}
    [Fintype n1] [Fintype n2] (A : Matrix m1 n1 F) (B : Matrix m2 n2 F) :
    (kroneckerProd A B).rank <= A.rank * B.rank := by
  cases matrix_rank_factor A with
  | intro U1 h1 =>
      cases h1 with
      | intro V1 hA =>
          cases matrix_rank_factor B with
          | intro U2 h2 =>
              cases h2 with
              | intro V2 hB =>
                  conv_lhs => rw [hA, hB, <- kroneckerProd_mul]
                  calc (kroneckerProd U1 U2 * kroneckerProd V1 V2).rank
                      <= (kroneckerProd U1 U2).rank := Matrix.rank_mul_le_left _ _
                    _ <= Fintype.card (Prod (Fin A.rank) (Fin B.rank)) :=
                        Matrix.rank_le_card_width _
                    _ = A.rank * B.rank := by
                        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Reindexing rows and columns by equivalences preserves matrix rank. -/
theorem matrix_rank_submatrix_equiv {F : Type*} [Field F] {m1 m2 n1 n2 : Type*}
    [Fintype n1] [Fintype n2] (A : Matrix m1 n1 F) (em : Equiv m2 m1) (en : Equiv n2 n1) :
    (A.submatrix em en).rank = A.rank := by
  apply Nat.le_antisymm
  . exact Matrix.rank_submatrix_le A em en
  . have hback : A = (A.submatrix em en).submatrix em.symm en.symm := by ext i j; simp
    conv_lhs => rw [hback]
    exact Matrix.rank_submatrix_le (A.submatrix em en) em.symm en.symm

/-- Disjoint-variable product factorization (Lemma 3 part 2): `partialDerivMat` of a product on
disjoint variable blocks equals the Kronecker product up to canonical row/column equivalences. -/
theorem partialDerivMat_mul_disjoint_kronecker {F : Type*} [CommSemiring F]
    {n1 n2 m1a m1b m2a m2b : Nat}
    (part1 : Equiv (Fin n1) (Sum (Fin m1a) (Fin m2a)))
    (part2 : Equiv (Fin n2) (Sum (Fin m1b) (Fin m2b)))
    (partAll : Equiv (Fin (n1 + n2)) (Sum (Fin (m1a + m1b)) (Fin (m2a + m2b))))
    (hpartL : forall i : Fin n1,
      partAll (Fin.castAdd n2 i) =
        match part1 i with
        | Sum.inl a => Sum.inl (Fin.castAdd m1b a)
        | Sum.inr a => Sum.inr (Fin.castAdd m2b a))
    (hpartR : forall j : Fin n2,
      partAll (Fin.natAdd n1 j) =
        match part2 j with
        | Sum.inl b => Sum.inl (Fin.natAdd m1a b)
        | Sum.inr b => Sum.inr (Fin.natAdd m2a b))
    (p : MvPolynomial (Fin n1) F) (q : MvPolynomial (Fin n2) F) :
    let eRow : Equiv (Prod (Fin m1a -> Bool) (Fin m1b -> Bool)) (Fin (m1a + m1b) -> Bool) :=
      { toFun := fun pair => Fin.append pair.1 pair.2
        invFun := fun f => Prod.mk (fun a => f (Fin.castAdd m1b a)) (fun b => f (Fin.natAdd m1a b))
        left_inv := fun pair => by
          cases pair with | mk f1 f2 =>
            apply Prod.ext <;> funext x <;> simp [Fin.append_left, Fin.append_right]
        right_inv := fun f => by
          funext x
          refine Fin.addCases (fun a => by simp [Fin.append_left])
            (fun b => by simp [Fin.append_right]) x }
    let eCol : Equiv (Prod (Fin m2a -> Bool) (Fin m2b -> Bool)) (Fin (m2a + m2b) -> Bool) :=
      { toFun := fun pair => Fin.append pair.1 pair.2
        invFun := fun f => Prod.mk (fun a => f (Fin.castAdd m2b a)) (fun b => f (Fin.natAdd m2a b))
        left_inv := fun pair => by
          cases pair with | mk f1 f2 =>
            apply Prod.ext <;> funext x <;> simp [Fin.append_left, Fin.append_right]
        right_inv := fun f => by
          funext x
          refine Fin.addCases (fun a => by simp [Fin.append_left])
            (fun b => by simp [Fin.append_right]) x }
    (partialDerivMat partAll
      (MvPolynomial.rename (Fin.castAdd n2) p * MvPolynomial.rename (Fin.natAdd n1) q)).submatrix
        eRow eCol =
      kroneckerProd (partialDerivMat part1 p) (partialDerivMat part2 q) := by
  intro eRow eCol
  ext r c
  cases r with
  | mk e1 e2 =>
      cases c with
      | mk f1 f2 =>
          simp only [Matrix.submatrix_apply, partialDerivMat, kroneckerProd, MvPolynomial.coeff_mul]
          let d1 : Finsupp (Fin (n1 + n2)) Nat := (boolExp part1 e1 f1).mapDomain (Fin.castAdd n2)
          let d2 : Finsupp (Fin (n1 + n2)) Nat := (boolExp part2 e2 f2).mapDomain (Fin.natAdd n1)
          have hd1_apply : forall v : Fin (n1 + n2),
              d1 v = Fin.addCases (fun i => boolExp part1 e1 f1 i) (fun _ => 0) v := by
            intro v
            refine Fin.addCases (fun i => ?_) (fun j => ?_) v
            . simp only [d1, Fin.addCases_left]
              exact Finsupp.mapDomain_apply_of_injective (Fin.castAdd_injective n1 n2) _ i
            . simp only [d1, Fin.addCases_right]
              apply Finsupp.mapDomain_of_notMem_range
              intro hmem
              cases hmem with
              | intro i hi =>
                  have hval := congrArg Fin.val hi
                  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
          have hd2_apply : forall v : Fin (n1 + n2),
              d2 v = Fin.addCases (fun _ => 0) (fun j => boolExp part2 e2 f2 j) v := by
            intro v
            refine Fin.addCases (fun i => ?_) (fun j => ?_) v
            . simp only [d2, Fin.addCases_left]
              apply Finsupp.mapDomain_of_notMem_range
              intro hmem
              cases hmem with
              | intro j hj =>
                  have hval := congrArg Fin.val hj
                  simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; omega
            . simp only [d2, Fin.addCases_right]
              exact Finsupp.mapDomain_apply_of_injective (Fin.natAdd_injective n2 n1) _ j
          have hsum : d1 + d2 = boolExp partAll (eRow (Prod.mk e1 e2)) (eCol (Prod.mk f1 f2)) := by
            ext v
            simp only [Finsupp.add_apply, hd1_apply, hd2_apply, boolExp_apply]
            refine Fin.addCases (fun i => ?_) (fun j => ?_) v
            . simp only [Fin.addCases_left, Nat.add_zero, hpartL i]
              cases part1 i with
              | inl _ => simp [eRow, Fin.append_left]
              | inr _ => simp [eCol, Fin.append_left]
            . simp only [Fin.addCases_right, Nat.zero_add, hpartR j]
              cases part2 j with
              | inl _ => simp [eRow, Fin.append_right]
              | inr _ => simp [eCol, Fin.append_right]
          have hcoeff1 : (MvPolynomial.rename (Fin.castAdd n2) p).coeff d1 =
              p.coeff (boolExp part1 e1 f1) :=
            MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective n1 n2) _ _
          have hcoeff2 : (MvPolynomial.rename (Fin.natAdd n1) q).coeff d2 =
              q.coeff (boolExp part2 e2 f2) :=
            MvPolynomial.coeff_rename_mapDomain _ (Fin.natAdd_injective n2 n1) _ _
          rw [Finset.sum_eq_single (Prod.mk d1 d2)]
          . rw [hcoeff1, hcoeff2]
          . intro pair hmem hne
            have hadd : pair.1 + pair.2 =
                boolExp partAll (eRow (Prod.mk e1 e2)) (eCol (Prod.mk f1 f2)) :=
              Finset.mem_antidiagonal.mp hmem
            by_cases hp0 : (MvPolynomial.rename (Fin.castAdd n2) p).coeff pair.1 = 0
            . simp [hp0]
            . by_cases hq0 : (MvPolynomial.rename (Fin.natAdd n1) q).coeff pair.2 = 0
              . simp [hq0]
              . have hp_supp : forall j : Fin n2, pair.1 (Fin.natAdd n1 j) = 0 := by
                  intro j
                  by_cases hj : pair.1 (Fin.natAdd n1 j) = 0
                  . exact hj
                  . have hdep_all : forall p0 : MvPolynomial (Fin n1) F,
                        DependsOnlyOn (fun v : Fin (n1 + n2) => v.val < n1)
                          (MvPolynomial.rename (Fin.castAdd n2) p0) := by
                      intro p0
                      induction p0 using MvPolynomial.induction_on with
                      | C c => simp only [MvPolynomial.rename_C]; exact dependsOnlyOn_C _ c
                      | add f g ihf ihg =>
                          simp only [map_add]; exact dependsOnlyOn_add ihf ihg
                      | mul_X f i ihf =>
                          simp only [map_mul, MvPolynomial.rename_X]
                          exact dependsOnlyOn_mul ihf (dependsOnlyOn_X i.isLt)
                    have hlt := hdep_all p pair.1 hp0 (Fin.natAdd n1 j) hj
                    simp only [Fin.val_natAdd] at hlt; omega
                have hq_supp : forall i : Fin n1, pair.2 (Fin.castAdd n2 i) = 0 := by
                  intro i
                  by_cases hi : pair.2 (Fin.castAdd n2 i) = 0
                  . exact hi
                  . have hdep_all : forall q0 : MvPolynomial (Fin n2) F,
                        DependsOnlyOn (fun v : Fin (n1 + n2) => n1 <= v.val)
                          (MvPolynomial.rename (Fin.natAdd n1) q0) := by
                      intro q0
                      induction q0 using MvPolynomial.induction_on with
                      | C c => simp only [MvPolynomial.rename_C]; exact dependsOnlyOn_C _ c
                      | add f g ihf ihg =>
                          simp only [map_add]; exact dependsOnlyOn_add ihf ihg
                      | mul_X f j ihf =>
                          simp only [map_mul, MvPolynomial.rename_X]
                          exact dependsOnlyOn_mul ihf (dependsOnlyOn_X (by simp))
                    have hge := hdep_all q pair.2 hq0 (Fin.castAdd n2 i) hi
                    simp only [Fin.val_castAdd] at hge; omega
                have h1eq : pair.1 = d1 := by
                  ext v
                  refine Fin.addCases (fun i => ?_) (fun j => ?_) v
                  . have hv_add : pair.1 (Fin.castAdd n2 i) + pair.2 (Fin.castAdd n2 i) =
                        (d1 + d2) (Fin.castAdd n2 i) := by rw [hsum, <- hadd]; rfl
                    simp only [Finsupp.add_apply, hd1_apply, hd2_apply, Fin.addCases_left,
                      hq_supp i, Nat.add_zero] at hv_add
                    simp only [hd1_apply, Fin.addCases_left]; exact hv_add
                  . simp only [hd1_apply, Fin.addCases_right, hp_supp j]
                have h2eq : pair.2 = d2 := by
                  ext v
                  have hv_add : pair.1 v + pair.2 v = (d1 + d2) v := by rw [hsum, <- hadd]; rfl
                  rw [h1eq] at hv_add
                  simp only [Finsupp.add_apply] at hv_add; omega
                exact False.elim (hne (Prod.ext h1eq h2eq))
          . intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr hsum))

end PartialDerivMatrix

/-! ## Section 5: Independent-Set Decomposition, Partial Derivatives, and Cut Rank Bounds -/

section DecompositionsAndCutBounds

/-- Constructive finite extraction of a linearly independent spanning subset of `f : Fin w -> V`
over a field `F`, with exact identity coordinates on the chosen basis indices. -/
theorem exists_indep_span_subset {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (w : Nat) :
    forall f : Fin w -> V,
      exists (k : Nat) (idx : Fin k -> Fin w) (c : Fin w -> Fin k -> F),
        k <= w /\
        Function.Injective idx /\
        LinearIndependent F (fun a : Fin k => f (idx a)) /\
        (forall j : Fin w, f j = Finset.sum Finset.univ (fun a : Fin k =>
          HSMul.hSMul (c j a) (f (idx a)))) /\
        (forall a b : Fin k, c (idx a) b = if a = b then 1 else 0) := by
  induction w with
  | zero =>
      intro f
      exact Exists.intro 0 (Exists.intro Fin.elim0 (Exists.intro (fun j => Fin.elim0 j)
        (And.intro (Nat.le_refl 0) (And.intro (fun a => Fin.elim0 a)
          (And.intro linearIndependent_empty_type
            (And.intro (fun j => Fin.elim0 j) (fun a => Fin.elim0 a)))))))
  | succ w ih =>
      intro f
      cases ih (fun j : Fin w => f j.castSucc) with
      | intro k hk =>
          cases hk with
          | intro idx hidx =>
              cases hidx with
              | intro c hc =>
                  have hk_le := hc.1
                  have hinj := hc.2.1
                  have hlind := hc.2.2.1
                  have hspan := hc.2.2.2.1
                  have hdiag := hc.2.2.2.2
                  by_cases hmem : Membership.mem
                      (Submodule.span F (Set.range (fun a : Fin k => f (idx a).castSucc)))
                      (f (Fin.last w))
                  . rw [Submodule.mem_span_range_iff_exists_fun] at hmem
                    cases hmem with
                    | intro alpha halpha =>
                        refine Exists.intro k (Exists.intro (fun a => (idx a).castSucc)
                          (Exists.intro (fun j => Fin.lastCases alpha (fun j0 => c j0) j)
                            (And.intro (Nat.le_succ_of_le hk_le)
                              (And.intro (fun a b hab => hinj (Fin.castSucc_inj.mp hab))
                                (And.intro hlind (And.intro ?_ ?_))))))
                        . intro j
                          refine Fin.lastCases ?_ (fun j0 => ?_) j
                          . simp only [Fin.lastCases_last]; exact halpha.symm
                          . simp only [Fin.lastCases_castSucc]; exact hspan j0
                        . intro a b; simp only [Fin.lastCases_castSucc]; exact hdiag a b
                  . let idx' : Fin (k + 1) -> Fin (w + 1) :=
                      Fin.lastCases (Fin.last w) (fun a => (idx a).castSucc)
                    let c' : Fin (w + 1) -> Fin (k + 1) -> F :=
                      Fin.lastCases
                        (Fin.lastCases 1 (fun _ => 0))
                        (fun j0 => Fin.lastCases 0 (fun a => c j0 a))
                    refine Exists.intro (k + 1) (Exists.intro idx' (Exists.intro c'
                      (And.intro (Nat.succ_le_succ hk_le) (And.intro ?_ (And.intro ?_
                        (And.intro ?_ ?_))))))
                    . intro a b
                      refine Fin.lastCases ?_ (fun a0 => ?_) a
                      . refine Fin.lastCases (fun _ => rfl) (fun b0 hb => ?_) b
                        simp only [idx', Fin.lastCases_last, Fin.lastCases_castSucc] at hb
                        exact False.elim (Fin.castSucc_ne_last (idx b0) hb.symm)
                      . refine Fin.lastCases (fun hb => ?_) (fun b0 hb => ?_) b
                        . simp only [idx', Fin.lastCases_last, Fin.lastCases_castSucc] at hb
                          exact False.elim (Fin.castSucc_ne_last (idx a0) hb)
                        . simp only [idx', Fin.lastCases_castSucc] at hb
                          exact congrArg Fin.castSucc (hinj (Fin.castSucc_inj.mp hb))
                    . rw [Fintype.linearIndependent_iff]
                      intro g hg
                      rw [Fin.sum_univ_castSucc] at hg
                      have hlast_idx : idx' (Fin.last k) = Fin.last w := by simp [idx']
                      have hcs_idx : forall a : Fin k, idx' a.castSucc = (idx a).castSucc :=
                        fun a => by simp [idx']
                      simp only [hlast_idx, hcs_idx] at hg
                      have hlast0 : g (Fin.last k) = 0 := by
                        by_cases hgz : g (Fin.last k) = 0
                        . exact hgz
                        . apply False.elim
                          apply hmem
                          rw [Submodule.mem_span_range_iff_exists_fun]
                          refine Exists.intro (fun a => -(Inv.inv (g (Fin.last k))) * g a.castSucc) ?_
                          have h1 : HSMul.hSMul (g (Fin.last k)) (f (Fin.last w)) =
                              -(Finset.sum Finset.univ (fun a : Fin k =>
                                HSMul.hSMul (g a.castSucc) (f (idx a).castSucc))) :=
                            eq_neg_of_add_eq_zero_right hg
                          have h2 := congrArg (fun v : V => HSMul.hSMul (Inv.inv (g (Fin.last k))) v) h1
                          have hinv : Inv.inv (g (Fin.last k)) * g (Fin.last k) = 1 := by
                            rw [mul_comm]; exact Field.mul_inv_cancel _ hgz
                          simp only [smul_smul, hinv, one_smul, smul_neg,
                            <- neg_smul] at h2
                          rw [h2, Finset.smul_sum]
                          apply Finset.sum_congr rfl
                          intro a _; rw [smul_smul]
                      simp only [hlast0, zero_smul, add_zero] at hg
                      have hrest := (Fintype.linearIndependent_iff.mp hlind) (fun a => g a.castSucc) hg
                      intro a; exact Fin.lastCases hlast0 hrest a
                    . intro j
                      refine Fin.lastCases ?_ (fun j0 => ?_) j
                      . rw [Fin.sum_univ_castSucc]
                        have hz : Finset.sum Finset.univ (fun a : Fin k =>
                            HSMul.hSMul (c' (Fin.last w) a.castSucc) (f (idx' a.castSucc))) = 0 :=
                          Finset.sum_eq_zero (fun a _ => by simp [c'])
                        rw [hz, zero_add]; simp [c', idx']
                      . rw [Fin.sum_univ_castSucc]
                        simp only [c', idx', Fin.lastCases_castSucc, Fin.lastCases_last,
                          zero_smul, add_zero]
                        exact hspan j0
                    . intro a b
                      refine Fin.lastCases ?_ (fun a0 => ?_) a
                      . refine Fin.lastCases ?_ (fun b0 => ?_) b
                        . simp [c', idx']
                        . simp [c', idx', (Fin.castSucc_ne_last b0).symm]
                      . refine Fin.lastCases ?_ (fun b0 => ?_) b
                        . simp [c', idx', Fin.castSucc_ne_last a0]
                        . simp only [c', idx', Fin.lastCases_castSucc, Fin.castSucc_inj]
                          exact hdiag a0 b0

/-- Reusable two-phase bilinear basis reduction: given `f0, g0 : Fin w -> MvPolynomial (Fin n) F`
with `sum f0 * g0 != 0`, produces `1 <= w' <= w`, linearly independent `f2, g2 : Fin w' -> ...`,
and scalar combination matrices `M1, M2 : Fin w' -> Fin w -> F` expressing `f2, g2` in terms of
`f0, g0`. -/
theorem bilinear_indep_decomp {F : Type*} [Field F] {n w : Nat}
    (f0 g0 : Fin w -> MvPolynomial (Fin n) F)
    (hnz : Ne (Finset.sum Finset.univ (fun u : Fin w => f0 u * g0 u)) 0) :
    exists (w' : Nat) (f2 g2 : Fin w' -> MvPolynomial (Fin n) F)
      (M1 M2 : Fin w' -> Fin w -> F),
      1 <= w' /\ w' <= w /\
      Finset.sum Finset.univ (fun u : Fin w => f0 u * g0 u) =
        Finset.sum Finset.univ (fun b : Fin w' => f2 b * g2 b) /\
      LinearIndependent F f2 /\
      LinearIndependent F g2 /\
      (forall b : Fin w', f2 b = Finset.sum Finset.univ (fun u : Fin w =>
        MvPolynomial.C (M1 b u) * f0 u)) /\
      (forall b : Fin w', g2 b = Finset.sum Finset.univ (fun u : Fin w =>
        MvPolynomial.C (M2 b u) * g0 u)) := by
  classical
  cases exists_indep_span_subset (F := F) w f0 with
  | intro k hk =>
      cases hk with
      | intro idx1 hidx1 =>
          cases hidx1 with
          | intro c1 hc1 =>
              have hk_le := hc1.1
              have hlind1 := hc1.2.2.1
              have hspan1 := hc1.2.2.2.1
              let g1 : Fin k -> MvPolynomial (Fin n) F := fun a =>
                Finset.sum Finset.univ (fun u : Fin w => HSMul.hSMul (c1 u a) (g0 u))
              have hsplit1 : Finset.sum Finset.univ (fun u : Fin w => f0 u * g0 u) =
                  Finset.sum Finset.univ (fun a : Fin k => f0 (idx1 a) * g1 a) := by
                trans Finset.sum Finset.univ (fun u : Fin w =>
                    Finset.sum Finset.univ (fun a : Fin k =>
                      HSMul.hSMul (c1 u a) (f0 (idx1 a) * g0 u)))
                . apply Finset.sum_congr rfl
                  intro u _
                  rw [hspan1 u, Finset.sum_mul]
                  exact Finset.sum_congr rfl (fun a _ => smul_mul_assoc _ _ _)
                . rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl
                  intro a _
                  simp only [g1, Finset.mul_sum]
                  exact Finset.sum_congr rfl (fun u _ => (mul_smul_comm _ _ _).symm)
              cases exists_indep_span_subset (F := F) k g1 with
              | intro w' hw' =>
                  cases hw' with
                  | intro idx2 hidx2 =>
                      cases hidx2 with
                      | intro c2 hc2 =>
                          have hw'_le := hc2.1
                          have hlind2 := hc2.2.2.1
                          have hspan2 := hc2.2.2.2.1
                          have hdiag2 := hc2.2.2.2.2
                          let f2 : Fin w' -> MvPolynomial (Fin n) F := fun b =>
                            Finset.sum Finset.univ (fun a : Fin k =>
                              HSMul.hSMul (c2 a b) (f0 (idx1 a)))
                          let g2 : Fin w' -> MvPolynomial (Fin n) F := fun b => g1 (idx2 b)
                          have hsplit2 : Finset.sum Finset.univ (fun u : Fin w => f0 u * g0 u) =
                              Finset.sum Finset.univ (fun b : Fin w' => f2 b * g2 b) := by
                            rw [hsplit1]
                            trans Finset.sum Finset.univ (fun a : Fin k =>
                                Finset.sum Finset.univ (fun b : Fin w' =>
                                  HSMul.hSMul (c2 a b) (f0 (idx1 a) * g2 b)))
                            . apply Finset.sum_congr rfl
                              intro a _
                              rw [hspan2 a, Finset.mul_sum]
                              exact Finset.sum_congr rfl (fun b _ => mul_smul_comm _ _ _)
                            . rw [Finset.sum_comm]
                              apply Finset.sum_congr rfl
                              intro b _
                              simp only [f2, Finset.sum_mul]
                              exact Finset.sum_congr rfl (fun a _ => (smul_mul_assoc _ _ _).symm)
                          have hw'_pos : 1 <= w' := by
                            by_cases h0 : w' = 0
                            . subst h0
                              simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsplit2
                              exact False.elim (hnz hsplit2)
                            . omega
                          have hlind_f2 : LinearIndependent F f2 := by
                            rw [Fintype.linearIndependent_iff]
                            intro alpha hsum
                            have hlin : Finset.sum Finset.univ (fun a : Fin k =>
                                HSMul.hSMul (Finset.sum Finset.univ (fun b : Fin w' =>
                                  alpha b * c2 a b)) (f0 (idx1 a))) = 0 := by
                              rw [<- hsum]
                              trans Finset.sum Finset.univ (fun b : Fin w' =>
                                  Finset.sum Finset.univ (fun a : Fin k =>
                                    HSMul.hSMul (alpha b * c2 a b) (f0 (idx1 a))))
                              . rw [Finset.sum_comm]
                                exact Finset.sum_congr rfl (fun a _ => Finset.sum_smul ..)
                              . apply Finset.sum_congr rfl
                                intro b _
                                simp only [f2, Finset.smul_sum]
                                exact Finset.sum_congr rfl (fun a _ => (smul_smul ..).symm)
                            have hcoeff0 := (Fintype.linearIndependent_iff.mp hlind1) _ hlin
                            intro b
                            have hb := hcoeff0 (idx2 b)
                            rw [Finset.sum_eq_single b] at hb
                            . simp only [hdiag2 b b, ite_true, mul_one] at hb; exact hb
                            . intro b' _ hb'
                              have hne : Ne b b' := fun h => hb' h.symm
                              simp [hdiag2 b b', hne]
                            . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
                          let M1 : Fin w' -> Fin w -> F := fun b u =>
                            Finset.sum Finset.univ (fun a : Fin k => if idx1 a = u then c2 a b else 0)
                          let M2 : Fin w' -> Fin w -> F := fun b u => c1 u (idx2 b)
                          refine Exists.intro w' (Exists.intro f2 (Exists.intro g2
                            (Exists.intro M1 (Exists.intro M2
                              (And.intro hw'_pos (And.intro (Nat.le_trans hw'_le hk_le)
                                (And.intro hsplit2 (And.intro hlind_f2 (And.intro hlind2
                                  (And.intro ?_ ?_))))))))))
                          . intro b
                            simp only [f2, M1]
                            trans Finset.sum Finset.univ (fun a : Fin k =>
                                Finset.sum Finset.univ (fun u : Fin w =>
                                  if idx1 a = u then MvPolynomial.C (c2 a b) * f0 u else 0))
                            . apply Finset.sum_congr rfl
                              intro a _
                              rw [Finset.sum_eq_single (idx1 a)]
                              . simp [MvPolynomial.smul_eq_C_mul]
                              . intro u _ hu
                                have hne : Ne (idx1 a) u := fun h => hu h.symm
                                simp [hne]
                              . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
                            . rw [Finset.sum_comm]
                              apply Finset.sum_congr rfl
                              intro u _
                              rw [map_sum, Finset.sum_mul]
                              apply Finset.sum_congr rfl
                              intro a _
                              by_cases ha : idx1 a = u <;> simp [ha]
                          . intro b
                            simp only [g2, g1, M2]
                            exact Finset.sum_congr rfl (fun u _ => MvPolynomial.smul_eq_C_mul _ _)

/-- Prefix evaluation of an `OrderedABP` with `A.level v <= ell` depends only on variables
appearing on layers strictly before `ell`. -/
theorem OrderedABP.evalSteps_dependsOnlyOn_prefix {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (ell : Nat) (P : Fin n -> Prop)
    (hP : forall e : ABPEdge F n A.numVerts, Membership.mem A.edges e ->
      A.level e.src < ell -> forall i : Fin n, e.label = .var i -> P i) (t : Nat) :
    forall u v : Fin A.numVerts, A.level v <= ell ->
      DependsOnlyOn P (A.evalSteps t u v) := by
  induction t with
  | zero =>
      intro u v _
      simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt]
      by_cases huv : u = v <;> simp [huv, dependsOnlyOn_one, dependsOnlyOn_zero]
  | succ t ih =>
      intro u v hv
      simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt, ite_true]
      apply dependsOnlyOn_list_sum_map
      intro e he
      by_cases hsrc : e.src = u
      . by_cases hstep : A.level e.dst + t = A.level v
        . have hlay := A.edge_layered e he
          have hlt : A.level e.src < ell := by omega
          have hlab : DependsOnlyOn P e.label.toPoly := by
            cases hl : e.label with
            | const c => exact dependsOnlyOn_C P c
            | var i => exact dependsOnlyOn_X (hP e he hlt i hl)
          simp only [hsrc, ite_true]
          exact dependsOnlyOn_mul hlab (ih e.dst v hv)
        . have hz := A.evalStepsFilt_eq_zero_of_level_ne (fun _ => true) t e.dst v hstep
          simp [hsrc, hz, dependsOnlyOn_zero]
      . simp [hsrc, dependsOnlyOn_zero]

/-- Suffix evaluation of an `OrderedABP` from `u` with `ell <= A.level u` depends only on variables
appearing on layers `>= ell`. -/
theorem OrderedABP.evalSteps_dependsOnlyOn_suffix {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (ell : Nat) (Q : Fin n -> Prop)
    (hQ : forall e : ABPEdge F n A.numVerts, Membership.mem A.edges e ->
      ell <= A.level e.src -> forall i : Fin n, e.label = .var i -> Q i) (t : Nat) :
    forall u v : Fin A.numVerts, ell <= A.level u ->
      DependsOnlyOn Q (A.evalSteps t u v) := by
  induction t with
  | zero =>
      intro u v _
      simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt]
      by_cases huv : u = v <;> simp [huv, dependsOnlyOn_one, dependsOnlyOn_zero]
  | succ t ih =>
      intro u v hu
      simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt, ite_true]
      apply dependsOnlyOn_list_sum_map
      intro e he
      by_cases hsrc : e.src = u
      . have hlay := A.edge_layered e he
        have hge : ell <= A.level e.src := by rw [hsrc]; exact hu
        have hdst : ell <= A.level e.dst := by omega
        have hlab : DependsOnlyOn Q e.label.toPoly := by
          cases hl : e.label with
          | const c => exact dependsOnlyOn_C Q c
          | var i => exact dependsOnlyOn_X (hQ e he hge i hl)
        simp only [hsrc, ite_true]
        exact dependsOnlyOn_mul hlab (ih e.dst v hdst)
      . simp [hsrc, dependsOnlyOn_zero]

/-- Exact partial derivative formula for a `pi`-oblivious ABP `A`. -/
theorem OrderedABP.oblivious_pderiv_eq_sum {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hobl : A.IsPiOblivious pi) (y : Fin n) :
    MvPolynomial.pderiv y A.evalPoly =
      (A.edges.map (fun e =>
        if e.label.isVar y then A.evalSub A.src e.src * A.evalSub e.dst A.sink else 0)).sum := by
  by_cases hex : exists e0 : ABPEdge F n A.numVerts, Membership.mem A.edges e0 /\ e0.label = .var y
  . cases hex with
    | intro e0 he0_pair =>
        have he0 := he0_pair.1
        have hl0 := he0_pair.2
        let ell := A.level e0.src
        have hell : ell < A.depth := by
          have hstep := A.edge_layered e0 he0
          have hle := A.level_le e0.dst; omega
        rw [A.evalPoly_edge_split ell hell, map_list_sum, List.map_map]
        apply list_sum_map_congr
        intro e he
        simp only [Function.comp_apply]
        by_cases hsrc_l : A.level e.src = ell
        . have hpref : DependsOnlyOn (fun v : Fin n => (pi v).val < (pi y).val)
              (A.evalSub A.src e.src) := by
            simp only [OrderedABP.evalSub, OrderedABP.evalSubFilt, A.level_src, Nat.zero_le,
              ite_true, Nat.sub_zero]
            refine A.evalSteps_dependsOnlyOn_prefix ell _ ?_ _ A.src e.src (le_of_eq hsrc_l)
            intro e' he' hlt i hi
            by_cases hcmp : (pi i).val < (pi y).val
            . exact hcmp
            . by_cases heq : (pi i).val = (pi y).val
              . have hiy : i = y := pi.injective (Fin.ext heq)
                have hle := (hobl e' e0 he' he0 i y hi hl0).2 hiy; omega
              . have hgt : (pi y).val < (pi i).val := by omega
                have hl := (hobl e0 e' he0 he' y i hl0 hi).1 hgt; omega
          have hsuff : DependsOnlyOn (fun v : Fin n => (pi y).val < (pi v).val)
              (A.evalSub e.dst A.sink) := by
            have hstep := A.edge_layered e he
            simp only [OrderedABP.evalSub, OrderedABP.evalSubFilt, A.level_sink, A.level_le e.dst,
              ite_true]
            refine A.evalSteps_dependsOnlyOn_suffix (ell + 1) _ ?_ _ e.dst A.sink (by omega)
            intro e' he' hge i hi
            by_cases hcmp : (pi y).val < (pi i).val
            . exact hcmp
            . by_cases heq : (pi i).val = (pi y).val
              . have hiy : i = y := pi.injective (Fin.ext heq)
                have hle := (hobl e' e0 he' he0 i y hi hl0).2 hiy; omega
              . have hlt : (pi i).val < (pi y).val := by omega
                have hl := (hobl e' e0 he' he0 i y hi hl0).1 hlt; omega
          have hdp := pderiv_eq_zero_of_dependsOnlyOn hpref (Nat.lt_irrefl _)
          have hds := pderiv_eq_zero_of_dependsOnlyOn hsuff (Nat.lt_irrefl _)
          simp only [hsrc_l, ite_true, MvPolynomial.pderiv_mul, hdp, hds, zero_mul, mul_zero,
            zero_add, add_zero]
          cases e with
          | mk es ed elabel =>
              cases elabel with
              | const _ => simp [ABPLabel.toPoly, ABPLabel.isVar]
              | var i =>
                  dsimp only [ell] at hsrc_l
                  have hi_eq : i = y := by
                    by_cases hcmp : (pi i).val < (pi y).val
                    . have hlt := (hobl { src := es, dst := ed, label := .var i } e0 he he0 i y rfl hl0).1 hcmp
                      dsimp only at hlt; omega
                    . by_cases hgt : (pi y).val < (pi i).val
                      . have hlt := (hobl e0 { src := es, dst := ed, label := .var i } he0 he y i hl0 rfl).1 hgt
                        dsimp only at hlt; omega
                      . exact pi.injective (Fin.ext (by omega))
                  subst hi_eq; simp [ABPLabel.toPoly, ABPLabel.isVar, MvPolynomial.pderiv_X]
        . have hne_y : e.label.isVar y = false := by
            cases hl : e.label with
            | const _ => rfl
            | var i =>
                by_cases hiy : i = y
                . subst hiy
                  exact False.elim (hsrc_l ((hobl e e0 he he0 i i hl hl0).2 rfl))
                . simp [ABPLabel.isVar, hiy]
          simp [hsrc_l, hne_y]
  . have hno_y : forall e : ABPEdge F n A.numVerts, Membership.mem A.edges e ->
        Ne e.label (.var y) := fun e he hl => hex (Exists.intro e (And.intro he hl))
    have hdep : DependsOnlyOn (fun v : Fin n => Ne v y) A.evalPoly := by
      rw [OrderedABP.evalPoly]
      refine A.evalSteps_dependsOnlyOn_prefix (A.depth + 1) _ ?_ A.depth A.src A.sink
        (by rw [A.level_sink]; exact Nat.le_succ _)
      intro e he _ i hi heqi; subst heqi; exact hno_y e he hi
    rw [pderiv_eq_zero_of_dependsOnlyOn hdep (fun h => h rfl)]
    symm
    refine list_sum_map_eq_zero A.edges _ (fun e he => ?_)
    have hfalse : e.label.isVar y = false := by
      cases hl : e.label with
      | const _ => rfl
      | var i =>
          by_cases hiy : i = y
          . subst hiy; exact False.elim (hno_y e he hl)
          . simp [ABPLabel.isVar, hiy]
    simp [hfalse]

/-- Positive-level branch of `prefixLinearCombGuarded` (when `0 < ell`). -/
noncomputable def OrderedABP.prefixLinearCombPos {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (ell : Nat) (_h0 : 0 < ell) (coeff : Fin A.numVerts -> F) :
    OrderedABP F n :=
  let act := { v : Fin A.numVerts // A.level v <= ell }
  let eqv : Equiv act (Fin (Fintype.card act)) := Fintype.equivFin act
  let emb : act -> Fin (Fintype.card act + 1) := fun x => Fin.castSucc (eqv x)
  let srcA : act := Subtype.mk A.src (by rw [A.level_src]; exact Nat.zero_le ell)
  { numVerts := Fintype.card act + 1
    depth := ell + 1
    src := emb srcA
    sink := Fin.last (Fintype.card act)
    level := Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1)
    edges :=
      (A.edges.filterMap (fun e =>
        if hlt : A.level e.src < ell then
          if hdst : A.level e.dst <= ell then
            some { src := emb (Subtype.mk e.src (Nat.le_of_lt hlt))
                   dst := emb (Subtype.mk e.dst hdst)
                   label := e.label }
          else none
        else none)) ++
      ((List.finRange A.numVerts).filterMap (fun v =>
        if hveq : A.level v = ell then
          some { src := emb (Subtype.mk v (le_of_eq hveq))
                 dst := Fin.last (Fintype.card act)
                 label := .const (coeff v) }
        else none))
    level_src := by simp [emb, srcA, A.level_src]
    level_sink := by simp
    level_le := fun v => Fin.lastCases (by simp) (fun u => by
      simp only [Fin.lastCases_castSucc]; exact Nat.le_succ_of_le (eqv.symm u).2) v
    src_unique := by
      intro v hv
      refine Fin.lastCases (fun h => by simp at h) (fun u h => ?_) v hv
      simp only [Fin.lastCases_castSucc] at h
      have hsub : eqv.symm u = srcA := Subtype.ext (A.src_unique _ h)
      have hu : u = eqv srcA := by rw [<- hsub, Equiv.apply_symm_apply]
      rw [hu]
    sink_unique := by
      intro v hv
      refine Fin.lastCases (fun _ => rfl) (fun u h => ?_) v hv
      simp only [Fin.lastCases_castSucc] at h
      have hle := (eqv.symm u).2; omega
    edge_layered := by
      intro e he
      simp only [List.mem_append, List.mem_filterMap] at he
      rcases he with h1 | h2
      . cases h1 with
        | intro e0 h0' =>
            have hopt := h0'.2
            by_cases hlt : A.level e0.src < ell
            . have hlay := A.edge_layered e0 h0'.1
              have hdst : A.level e0.dst <= ell := by omega
              simp only [hlt, hdst, dite_true, Option.some.injEq] at hopt
              rw [<- hopt]; simp only [emb, Fin.lastCases_castSucc, Equiv.symm_apply_apply]
              exact hlay
            . simp [hlt] at hopt
      . cases h2 with
        | intro v0 hv0 =>
            have hopt := hv0.2
            by_cases hveq : A.level v0 = ell
            . simp only [hveq, dite_true, Option.some.injEq] at hopt
              rw [<- hopt]; simp [emb, hveq]
            . simp [hveq] at hopt }

/-- Zero-level branch of `prefixLinearCombGuarded` (single constant edge of weight `coeff A.src`). -/
def OrderedABP.prefixLinearCombZero {F : Type*} {n : Nat} (A : OrderedABP F n)
    (coeff : Fin A.numVerts -> F) : OrderedABP F n :=
  { numVerts := 2
    depth := 1
    src := Fin.mk 0 (by decide)
    sink := Fin.mk 1 (by decide)
    level := fun v => v.val
    edges := [{ src := Fin.mk 0 (by decide)
                dst := Fin.mk 1 (by decide)
                label := .const (coeff A.src) }]
    level_src := rfl
    level_sink := rfl
    level_le := fun v => Nat.le_of_lt_succ v.isLt
    src_unique := fun v hv => Fin.ext hv
    sink_unique := fun v hv => Fin.ext hv
    edge_layered := by intro e he; rcases List.mem_singleton.mp he with rfl; rfl }

/-- Width-preserving prefix-slice ABP computing `sum_{v : level v = ell} C (coeff v) * evalSub src v`. -/
noncomputable def OrderedABP.prefixLinearCombGuarded {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (ell : Nat) (_hell : ell <= A.depth) (coeff : Fin A.numVerts -> F) :
    OrderedABP F n :=
  if h0 : 0 < ell then A.prefixLinearCombPos ell h0 coeff else A.prefixLinearCombZero coeff

/-- Evaluation, obliviousness, width, and read bounds for `prefixLinearCombGuarded`. -/
theorem OrderedABP.prefixLinearCombGuarded_spec {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hobl : A.IsPiOblivious pi)
    (ell : Nat) (hell : ell <= A.depth) (coeff : Fin A.numVerts -> F) :
    let P := A.prefixLinearCombGuarded ell hell coeff
    P.IsPiOblivious pi /\ P.width <= A.width /\
    (forall i : Fin n, P.readCount i <= A.readCount i) /\
    P.evalPoly = Finset.sum (Finset.univ.filter (fun v : Fin A.numVerts => A.level v = ell))
      (fun v => MvPolynomial.C (coeff v) * A.evalSub A.src v) := by
  have h1w : 1 <= A.width := by
    have h0card : 1 <= A.levelCard 0 := Finset.card_pos.mpr
      (Exists.intro A.src (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) A.level_src)))
    exact Nat.le_trans h0card (A.levelCard_le_width 0 (Nat.zero_le _))
  dsimp only
  by_cases h0 : 0 < ell
  . have hdef : A.prefixLinearCombGuarded ell hell coeff = A.prefixLinearCombPos ell h0 coeff := by
      unfold OrderedABP.prefixLinearCombGuarded; simp [h0]
    rw [hdef]
    let act := { v : Fin A.numVerts // A.level v <= ell }
    let eqv : Equiv act (Fin (Fintype.card act)) := Fintype.equivFin act
    let emb : act -> Fin (Fintype.card act + 1) := fun x => Fin.castSucc (eqv x)
    have hemb_inj : Function.Injective emb := fun a b h => eqv.injective (Fin.castSucc_inj.mp h)
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro e1 e2 he1 he2 i j hi hj
      have hextract : forall (e : ABPEdge F n (A.prefixLinearCombPos ell h0 coeff).numVerts)
          (k : Fin n),
          Membership.mem (A.prefixLinearCombPos ell h0 coeff).edges e ->
          e.label = .var k ->
          exists e0, Membership.mem A.edges e0 /\ e0.label = .var k /\
            (A.prefixLinearCombPos ell h0 coeff).level e.src = A.level e0.src := by
        intro e k hmem hk
        change Membership.mem (_ ++ _) e at hmem
        rcases List.mem_append.mp hmem with hm1 | hm2
        . cases List.mem_filterMap.mp hm1 with | intro e0 h0' =>
            have hopt := h0'.2
            by_cases hlt : A.level e0.src < ell
            . by_cases hdst : A.level e0.dst <= ell
              . simp only [hlt, hdst, dite_true] at hopt
                injection hopt with heq; subst heq
                exact Exists.intro e0 (And.intro h0'.1 (And.intro hk (by
                  simp [OrderedABP.prefixLinearCombPos])))
              . simp [hlt, hdst] at hopt
            . simp [hlt] at hopt
        . cases List.mem_filterMap.mp hm2 with | intro v0 hv0 =>
            have hopt := hv0.2
            by_cases hveq : A.level v0 = ell
            . simp only [hveq, dite_true] at hopt; injection hopt with heq; subst heq; cases hk
            . simp [hveq] at hopt
      cases hextract e1 i he1 hi with | intro e10 h1 =>
        cases hextract e2 j he2 hj with | intro e20 h2 =>
          rw [h1.2.2, h2.2.2]; exact hobl e10 e20 h1.1 h2.1 i j h1.2.1 h2.2.1
    . apply OrderedABP.width_le_of_forall
      intro k hk
      change k <= ell + 1 at hk
      change (Finset.univ.filter (fun v : Fin (Fintype.card act + 1) =>
        Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) v = k)).card <= A.width
      by_cases hk1 : k = ell + 1
      . subst hk1
        have hsub : Finset.univ.filter (fun v : Fin (Fintype.card act + 1) =>
              Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) v = ell + 1) <=
            {Fin.last (Fintype.card act)} := by
          intro v hv
          rw [Finset.mem_singleton]
          refine Fin.lastCases (fun _ => rfl) (fun u hu => ?_) v (Finset.mem_filter.mp hv).2
          simp only [Fin.lastCases_castSucc] at hu; have hle := (eqv.symm u).2; omega
        calc (Finset.univ.filter _).card
            <= ({Fin.last (Fintype.card act)} : Finset (Fin (Fintype.card act + 1))).card :=
              Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
          _ <= A.width := h1w
      . have hk_le : k <= ell := by omega
        let f : Fin (Fintype.card act + 1) -> Fin A.numVerts :=
          Fin.lastCases A.src (fun u => (eqv.symm u).1)
        have hcard : (Finset.univ.filter (fun v : Fin (Fintype.card act + 1) =>
              Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) v = k)).card <=
            (Finset.univ.filter (fun v : Fin A.numVerts => A.level v = k)).card := by
          apply Finset.card_le_card_of_injOn f
          . intro v hv
            have hvk : Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) v = k :=
              (Finset.mem_filter.mp hv).2
            revert hvk
            refine Fin.lastCases (motive := fun v =>
              Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) v = k ->
              Membership.mem (Finset.univ.filter (fun w => A.level w = k)) (f v))
              (fun h => by simp only [Fin.lastCases_last] at h; omega)
              (fun u hu => ?_) v
            simp only [Fin.lastCases_castSucc] at hu
            exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (by
              simp only [f, Fin.lastCases_castSucc]; exact hu))
          . intro v1 hv1 v2 hv2 heq
            have h1 : Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) v1 = k :=
              (Finset.mem_filter.mp hv1).2
            have h2 : Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) v2 = k :=
              (Finset.mem_filter.mp hv2).2
            have hmain : forall w1 w2 : Fin (Fintype.card act + 1),
                Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) w1 = k ->
                Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) w2 = k ->
                f w1 = f w2 -> w1 = w2 := by
              intro w1 w2
              refine Fin.lastCases (motive := fun w1 =>
                Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) w1 = k ->
                Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) w2 = k ->
                f w1 = f w2 -> w1 = w2)
                (fun hw1 _ _ => by simp only [Fin.lastCases_last] at hw1; omega)
                (fun u1 => ?_) w1
              refine Fin.lastCases (motive := fun w2 =>
                Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) u1.castSucc = k ->
                Fin.lastCases (ell + 1) (fun u => A.level (eqv.symm u).1) w2 = k ->
                f u1.castSucc = f w2 -> u1.castSucc = w2)
                (fun _ hw2 _ => by simp only [Fin.lastCases_last] at hw2; omega)
                (fun u2 _ _ hfeq => ?_) w2
              simp only [f, Fin.lastCases_castSucc] at hfeq
              exact congrArg Fin.castSucc (eqv.symm.injective (Subtype.ext hfeq))
            exact hmain v1 v2 h1 h2 heq
        exact Nat.le_trans hcard (A.levelCard_le_width k (Nat.le_trans hk_le hell))
    . intro i
      unfold OrderedABP.readCount OrderedABP.prefixLinearCombPos
      dsimp only
      rw [List.filter_append, List.length_append]
      have hc0 : (((List.finRange A.numVerts).filterMap (fun v =>
          if hveq : A.level v = ell then
            some ({ src := emb (Subtype.mk v (le_of_eq hveq))
                    dst := Fin.last (Fintype.card act)
                    label := .const (coeff v) } : ABPEdge F n (Fintype.card act + 1))
          else none)).filter (fun e => e.label.isVar i)).length = 0 := by
        have hnil : forall l : List (Fin A.numVerts),
            ((l.filterMap (fun v =>
              if hveq : A.level v = ell then
                some ({ src := emb (Subtype.mk v (le_of_eq hveq))
                        dst := Fin.last (Fintype.card act)
                        label := .const (coeff v) } : ABPEdge F n (Fintype.card act + 1))
              else none)).filter (fun e => e.label.isVar i)) = [] := by
          intro l
          induction l with
          | nil => rfl
          | cons v tl ihl =>
              simp only [List.filterMap_cons]
              by_cases hveq : A.level v = ell
              . simp only [hveq, dite_true, List.filter_cons]; exact ihl
              . simp only [hveq, dite_false]; exact ihl
        rw [hnil]; rfl
      rw [hc0, Nat.add_zero]
      have hlen : forall l : List (ABPEdge F n A.numVerts),
          ((l.filterMap (fun e =>
            if hlt : A.level e.src < ell then
              if hdst : A.level e.dst <= ell then
                some ({ src := emb (Subtype.mk e.src (Nat.le_of_lt hlt))
                        dst := emb (Subtype.mk e.dst hdst)
                        label := e.label } : ABPEdge F n (Fintype.card act + 1))
              else none
            else none)).filter (fun e => e.label.isVar i)).length <=
          (l.filter (fun e => e.label.isVar i)).length := by
        intro l
        induction l with
        | nil => exact Nat.le_refl 0
        | cons e tl ihl =>
            simp only [List.filterMap_cons, List.filter_cons]
            by_cases hlt : A.level e.src < ell
            . by_cases hdst : A.level e.dst <= ell
              . simp only [hlt, hdst, dite_true, List.filter_cons]
                cases e.label.isVar i <;> simp <;> omega
              . simp only [hlt, hdst, dite_true, dite_false]
                cases e.label.isVar i <;> simp <;> omega
            . simp only [hlt, dite_false]
              cases e.label.isVar i <;> simp <;> omega
      exact hlen A.edges
    . let P := A.prefixLinearCombPos ell h0 coeff
      let embP : act -> Fin P.numVerts := fun x => emb x
      let sinkP : Fin P.numVerts := Fin.last (Fintype.card act)
      have hembP_inj : Function.Injective embP := hemb_inj
      have hembP_ne_sink : forall x : act, Ne (embP x) sinkP := fun x => Fin.castSucc_ne_last (eqv x)
      have hsteps : forall (t : Nat) (u v : act),
          A.level u.1 + t <= ell -> P.evalSteps t (embP u) (embP v) = A.evalSteps t u.1 v.1 := by
        intro t
        induction t with
        | zero =>
            intro u v _
            change (if embP u = embP v then (1 : MvPolynomial (Fin n) F) else 0) =
              if u.1 = v.1 then 1 else 0
            by_cases huv : u = v
            . subst huv; simp
            . have hne1 : Not (embP u = embP v) := fun h => huv (hembP_inj h)
              have hne2 : Not (u.1 = v.1) := fun h => huv (Subtype.ext h)
              simp only [hne1, hne2, ite_false]
        | succ t iht =>
            intro u v huv
            have hL : P.evalSteps (t + 1) (embP u) (embP v) =
                (P.edges.map (fun e =>
                  if e.src = embP u then e.label.toPoly * P.evalSteps t e.dst (embP v) else 0)).sum := by
              simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt, ite_true]
            have hR : A.evalSteps (t + 1) u.1 v.1 =
                (A.edges.map (fun e =>
                  if e.src = u.1 then e.label.toPoly * A.evalSteps t e.dst v.1 else 0)).sum := by
              simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt, ite_true]
            rw [hL, hR]
            have hE : P.edges =
                (A.edges.filterMap (fun e =>
                  if hlt : A.level e.src < ell then
                    if hdst : A.level e.dst <= ell then
                      some ({ src := embP (Subtype.mk e.src (Nat.le_of_lt hlt))
                              dst := embP (Subtype.mk e.dst hdst)
                              label := e.label } : ABPEdge F n P.numVerts)
                    else none
                  else none)) ++
                ((List.finRange A.numVerts).filterMap (fun w =>
                  if hweq : A.level w = ell then
                    some ({ src := embP (Subtype.mk w (le_of_eq hweq))
                            dst := sinkP
                            label := .const (coeff w) } : ABPEdge F n P.numVerts)
                  else none)) := rfl
            rw [hE, List.map_append, List.sum_append, list_sum_map_filterMap, list_sum_map_filterMap]
            have hadd : forall {x y z : MvPolynomial (Fin n) F}, y = 0 -> x = z -> x + y = z :=
              fun hy hxz => by rw [hy, add_zero, hxz]
            refine hadd ?_ ?_
            . apply list_sum_map_eq_zero
              intro w _
              by_cases hweq : A.level w = ell
              . simp only [hweq, dite_true]
                have hne : Ne (embP (Subtype.mk w (le_of_eq hweq))) (embP u) := fun h => by
                  have hsub : w = u.1 := congrArg Subtype.val (hembP_inj h)
                  rw [hsub] at hweq; omega
                simp [hne]
              . simp [hweq]
            apply list_sum_map_congr
            intro e he
            have hlay := A.edge_layered e he
            by_cases hlt : A.level e.src < ell
            . have hdst : A.level e.dst <= ell := by omega
              simp only [hlt, hdst, dite_true]
              by_cases hsrc : e.src = u.1
              . have hsub : Subtype.mk e.src (Nat.le_of_lt hlt) = u := Subtype.ext hsrc
                have heq : embP (Subtype.mk e.src (Nat.le_of_lt hlt)) = embP u := congrArg embP hsub
                rw [heq]
                simp only [hsrc, ite_true]
                rw [iht (Subtype.mk e.dst hdst) v (by change A.level e.dst + t <= ell; rw [hsrc] at hlay; omega)]
              . have hne : Ne (embP (Subtype.mk e.src (Nat.le_of_lt hlt))) (embP u) := fun h =>
                  hsrc (congrArg Subtype.val (hembP_inj h))
                simp [hsrc, hne]
            . have hne : Ne e.src u.1 := fun h => by rw [h] at hlt; omega
              simp [hlt, hne]
      let srcA : act := Subtype.mk A.src (by rw [A.level_src]; exact Nat.zero_le ell)
      change P.evalPoly = _
      rw [OrderedABP.evalPoly]
      change P.evalSteps (ell + 1) (embP srcA) sinkP = _
      rw [P.evalSteps_succ_right ell (embP srcA) sinkP]
      have hE : P.edges =
          (A.edges.filterMap (fun e =>
            if hlt : A.level e.src < ell then
              if hdst : A.level e.dst <= ell then
                some ({ src := embP (Subtype.mk e.src (Nat.le_of_lt hlt))
                        dst := embP (Subtype.mk e.dst hdst)
                        label := e.label } : ABPEdge F n P.numVerts)
              else none
            else none)) ++
          ((List.finRange A.numVerts).filterMap (fun w =>
            if hweq : A.level w = ell then
              some ({ src := embP (Subtype.mk w (le_of_eq hweq))
                      dst := sinkP
                      label := .const (coeff w) } : ABPEdge F n P.numVerts)
            else none)) := rfl
      rw [hE, List.map_append, List.sum_append]
      rw [list_sum_map_filterMap, list_sum_map_filterMap]
      have hadd : forall {x y z : MvPolynomial (Fin n) F}, x = 0 -> y = z -> x + y = z :=
        fun hx hyz => by rw [hx, zero_add, hyz]
      refine hadd ?_ ?_
      . apply list_sum_map_eq_zero
        intro e _
        by_cases hlt : A.level e.src < ell
        . by_cases hdst : A.level e.dst <= ell <;> simp [hlt, hdst, hembP_ne_sink]
        . simp [hlt]
      trans ((List.finRange A.numVerts).map (fun v =>
          if A.level v = ell then MvPolynomial.C (coeff v) * A.evalSub A.src v else 0)).sum
      . apply list_sum_map_congr
        intro v _
        by_cases hveq : A.level v = ell
        . simp only [hveq, dite_true, ite_true, ABPLabel.toPoly]
          have hev := hsteps ell srcA (Subtype.mk v (le_of_eq hveq))
            (by simp [srcA, A.level_src])
          have hsub : A.evalSub A.src v = A.evalSteps ell A.src v := by
            simp [OrderedABP.evalSub, OrderedABP.evalSubFilt, OrderedABP.evalSteps,
              A.level_src, hveq]
          rw [hev, <- hsub, mul_comm]
        . simp [hveq]
      . rw [list_sum_map_finRange, <- Finset.sum_filter]
  . have h0eq : ell = 0 := by omega
    subst h0eq
    have hdef : A.prefixLinearCombGuarded 0 hell coeff = A.prefixLinearCombZero coeff := by
      unfold OrderedABP.prefixLinearCombGuarded; simp
    rw [hdef]
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro e1 _ he1 _ i _ hi _
      rcases List.mem_singleton.mp he1 with rfl; cases hi
    . apply OrderedABP.width_le_of_forall
      intro k hk
      change k <= 1 at hk
      change (Finset.univ.filter (fun v : Fin 2 => v.val = k)).card <= A.width
      have hsub : Finset.univ.filter (fun v : Fin 2 => v.val = k) <=
          {Fin.mk k (Nat.lt_succ_of_le hk)} := by
        intro v hv; rw [Finset.mem_singleton]; exact Fin.ext (Finset.mem_filter.mp hv).2
      calc (Finset.univ.filter _).card
          <= ({Fin.mk k (Nat.lt_succ_of_le hk)} : Finset (Fin 2)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ <= A.width := h1w
    . intro i; simp [OrderedABP.prefixLinearCombZero, OrderedABP.readCount, ABPLabel.isVar]
    . simp only [OrderedABP.prefixLinearCombZero, OrderedABP.evalPoly, OrderedABP.evalSteps,
        OrderedABP.evalStepsFilt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ite_true, add_zero, ABPLabel.toPoly, mul_one]
      rw [Finset.sum_eq_single A.src]
      . simp [OrderedABP.evalSub, OrderedABP.evalSubFilt, OrderedABP.evalStepsFilt, A.level_src]
      . intro v hv hne; exact False.elim (hne (A.src_unique v (Finset.mem_filter.mp hv).2))
      . intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) A.level_src)))

/-- Interior-level branch of `suffixLinearCombGuarded` (when `ell < A.depth`). -/
noncomputable def OrderedABP.suffixLinearCombPos {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (ell : Nat) (hlt : ell < A.depth) (coeff : Fin A.numVerts -> F) :
    OrderedABP F n :=
  let act := { v : Fin A.numVerts // ell <= A.level v }
  let eqv : Equiv act (Fin (Fintype.card act)) := Fintype.equivFin act
  let emb : act -> Fin (Fintype.card act + 1) := fun x => Fin.castSucc (eqv x)
  let sinkA : act := Subtype.mk A.sink (by rw [A.level_sink]; exact Nat.le_of_lt hlt)
  { numVerts := Fintype.card act + 1
    depth := A.depth - ell + 1
    src := Fin.last (Fintype.card act)
    sink := emb sinkA
    level := Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1)
    edges :=
      ((List.finRange A.numVerts).filterMap (fun v =>
        if hveq : A.level v = ell then
          some { src := Fin.last (Fintype.card act)
                 dst := emb (Subtype.mk v (le_of_eq hveq.symm))
                 label := .const (coeff v) }
        else none)) ++
      (A.edges.filterMap (fun e =>
        if hge : ell <= A.level e.src then
          if hdst : ell <= A.level e.dst then
            some { src := emb (Subtype.mk e.src hge)
                   dst := emb (Subtype.mk e.dst hdst)
                   label := e.label }
          else none
        else none))
    level_src := by simp
    level_sink := by simp [emb, sinkA, A.level_sink]
    level_le := fun v => Fin.lastCases (by simp) (fun u => by
      simp only [Fin.lastCases_castSucc]
      have h1 := A.level_le (eqv.symm u).1; have h2 := (eqv.symm u).2; omega) v
    src_unique := by
      intro v hv
      refine Fin.lastCases (fun _ => rfl) (fun u h => ?_) v hv
      simp only [Fin.lastCases_castSucc] at h; omega
    sink_unique := by
      intro v hv
      refine Fin.lastCases (fun h => by simp at h) (fun u h => ?_) v hv
      simp only [Fin.lastCases_castSucc] at h
      have h1 := A.level_le (eqv.symm u).1; have h2 := (eqv.symm u).2
      have hsub : eqv.symm u = sinkA := Subtype.ext (A.sink_unique _ (by omega))
      have hu : u = eqv sinkA := by rw [<- hsub, Equiv.apply_symm_apply]
      rw [hu]
    edge_layered := by
      intro e he
      simp only [List.mem_append, List.mem_filterMap] at he
      rcases he with h1 | h2
      . cases h1 with | intro v0 hv0 =>
          have hopt := hv0.2
          by_cases hveq : A.level v0 = ell
          . simp only [hveq, dite_true, Option.some.injEq] at hopt; rw [<- hopt]; simp [emb, hveq]
          . simp [hveq] at hopt
      . cases h2 with | intro e0 he0 =>
          have hopt := he0.2
          by_cases hge : ell <= A.level e0.src
          . have hlay := A.edge_layered e0 he0.1
            have hdst : ell <= A.level e0.dst := by omega
            simp only [hge, hdst, dite_true, Option.some.injEq] at hopt
            rw [<- hopt]; simp only [emb, Fin.lastCases_castSucc, Equiv.symm_apply_apply]; omega
          . simp [hge] at hopt }

/-- Sink-level branch of `suffixLinearCombGuarded` (single constant edge of weight `coeff A.sink`). -/
def OrderedABP.suffixLinearCombZero {F : Type*} {n : Nat} (A : OrderedABP F n)
    (coeff : Fin A.numVerts -> F) : OrderedABP F n :=
  { numVerts := 2
    depth := 1
    src := Fin.mk 0 (by decide)
    sink := Fin.mk 1 (by decide)
    level := fun v => v.val
    edges := [{ src := Fin.mk 0 (by decide)
                dst := Fin.mk 1 (by decide)
                label := .const (coeff A.sink) }]
    level_src := rfl
    level_sink := rfl
    level_le := fun v => Nat.le_of_lt_succ v.isLt
    src_unique := fun v hv => Fin.ext hv
    sink_unique := fun v hv => Fin.ext hv
    edge_layered := by intro e he; rcases List.mem_singleton.mp he with rfl; rfl }

/-- Width-preserving suffix-slice ABP computing `sum_{v : level v = ell} C (coeff v) * evalSub v sink`. -/
noncomputable def OrderedABP.suffixLinearCombGuarded {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (ell : Nat) (_hell : ell <= A.depth) (coeff : Fin A.numVerts -> F) :
    OrderedABP F n :=
  if hlt : ell < A.depth then A.suffixLinearCombPos ell hlt coeff else A.suffixLinearCombZero coeff

/-- Evaluation, obliviousness, width, and read bounds for `suffixLinearCombGuarded`. -/
theorem OrderedABP.suffixLinearCombGuarded_spec {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hobl : A.IsPiOblivious pi)
    (ell : Nat) (hell : ell <= A.depth) (coeff : Fin A.numVerts -> F) :
    let Q := A.suffixLinearCombGuarded ell hell coeff
    Q.IsPiOblivious pi /\ Q.width <= A.width /\
    (forall i : Fin n, Q.readCount i <= A.readCount i) /\
    Q.evalPoly = Finset.sum (Finset.univ.filter (fun v : Fin A.numVerts => A.level v = ell))
      (fun v => MvPolynomial.C (coeff v) * A.evalSub v A.sink) := by
  have h1w : 1 <= A.width := by
    have h0card : 1 <= A.levelCard 0 := Finset.card_pos.mpr
      (Exists.intro A.src (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) A.level_src)))
    exact Nat.le_trans h0card (A.levelCard_le_width 0 (Nat.zero_le _))
  dsimp only
  by_cases hlt : ell < A.depth
  . have hdef : A.suffixLinearCombGuarded ell hell coeff = A.suffixLinearCombPos ell hlt coeff := by
      unfold OrderedABP.suffixLinearCombGuarded; simp [hlt]
    rw [hdef]
    let act := { v : Fin A.numVerts // ell <= A.level v }
    let eqv : Equiv act (Fin (Fintype.card act)) := Fintype.equivFin act
    let emb : act -> Fin (Fintype.card act + 1) := fun x => Fin.castSucc (eqv x)
    have hemb_inj : Function.Injective emb := fun a b h => eqv.injective (Fin.castSucc_inj.mp h)
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro e1 e2 he1 he2 i j hi hj
      have hextract : forall (e : ABPEdge F n (A.suffixLinearCombPos ell hlt coeff).numVerts)
          (k : Fin n),
          Membership.mem (A.suffixLinearCombPos ell hlt coeff).edges e ->
          e.label = .var k ->
          exists e0, Membership.mem A.edges e0 /\ e0.label = .var k /\ ell <= A.level e0.src /\
            (A.suffixLinearCombPos ell hlt coeff).level e.src = A.level e0.src - ell + 1 := by
        intro e k hmem hk
        change Membership.mem (_ ++ _) e at hmem
        rcases List.mem_append.mp hmem with hm1 | hm2
        . cases List.mem_filterMap.mp hm1 with | intro v0 hv0 =>
            have hopt := hv0.2
            by_cases hveq : A.level v0 = ell
            . simp only [hveq, dite_true] at hopt; injection hopt with heq; subst heq; cases hk
            . simp [hveq] at hopt
        . cases List.mem_filterMap.mp hm2 with | intro e0 h0' =>
            have hopt := h0'.2
            by_cases hge : ell <= A.level e0.src
            . by_cases hdst : ell <= A.level e0.dst
              . simp only [hge, hdst, dite_true] at hopt
                injection hopt with heq; subst heq
                exact Exists.intro e0 (And.intro h0'.1 (And.intro hk (And.intro hge (by
                  simp [OrderedABP.suffixLinearCombPos]))))
              . simp [hge, hdst] at hopt
            . simp [hge] at hopt
      cases hextract e1 i he1 hi with | intro e10 h1 =>
        cases hextract e2 j he2 hj with | intro e20 h2 =>
          have hpair := hobl e10 e20 h1.1 h2.1 i j h1.2.1 h2.2.1
          have hg1 := h1.2.2.1; have hg2 := h2.2.2.1
          rw [h1.2.2.2, h2.2.2.2]
          exact And.intro (fun h => by have := hpair.1 h; omega)
            (fun h => by have := hpair.2 h; omega)
    . apply OrderedABP.width_le_of_forall
      intro k hk
      change k <= A.depth - ell + 1 at hk
      change (Finset.univ.filter (fun v : Fin (Fintype.card act + 1) =>
        Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) v = k)).card <= A.width
      by_cases hk0 : k = 0
      . subst hk0
        have hsub : Finset.univ.filter (fun v : Fin (Fintype.card act + 1) =>
              Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) v = 0) <=
            {Fin.last (Fintype.card act)} := by
          intro v hv
          rw [Finset.mem_singleton]
          refine Fin.lastCases (fun _ => rfl) (fun u hu => ?_) v (Finset.mem_filter.mp hv).2
          simp only [Fin.lastCases_castSucc] at hu; omega
        calc (Finset.univ.filter _).card
            <= ({Fin.last (Fintype.card act)} : Finset (Fin (Fintype.card act + 1))).card :=
              Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton _
          _ <= A.width := h1w
      . let f : Fin (Fintype.card act + 1) -> Fin A.numVerts :=
          Fin.lastCases A.src (fun u => (eqv.symm u).1)
        have hcard : (Finset.univ.filter (fun v : Fin (Fintype.card act + 1) =>
              Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) v = k)).card <=
            (Finset.univ.filter (fun v : Fin A.numVerts => A.level v = ell + k - 1)).card := by
          apply Finset.card_le_card_of_injOn f
          . intro v hv
            have hvk : Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) v = k :=
              (Finset.mem_filter.mp hv).2
            revert hvk
            refine Fin.lastCases (motive := fun v =>
              Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) v = k ->
              Membership.mem (Finset.univ.filter (fun w => A.level w = ell + k - 1)) (f v))
              (fun h => by simp only [Fin.lastCases_last] at h; omega)
              (fun u hu => ?_) v
            simp only [Fin.lastCases_castSucc] at hu
            have hge := (eqv.symm u).2
            exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (by
              simp only [f, Fin.lastCases_castSucc]; omega))
          . intro v1 hv1 v2 hv2 heq
            have h1 : Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) v1 = k :=
              (Finset.mem_filter.mp hv1).2
            have h2 : Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) v2 = k :=
              (Finset.mem_filter.mp hv2).2
            have hmain : forall w1 w2 : Fin (Fintype.card act + 1),
                Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) w1 = k ->
                Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) w2 = k ->
                f w1 = f w2 -> w1 = w2 := by
              intro w1 w2
              refine Fin.lastCases (motive := fun w1 =>
                Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) w1 = k ->
                Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) w2 = k ->
                f w1 = f w2 -> w1 = w2)
                (fun hw1 _ _ => by simp only [Fin.lastCases_last] at hw1; omega)
                (fun u1 => ?_) w1
              refine Fin.lastCases (motive := fun w2 =>
                Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) u1.castSucc = k ->
                Fin.lastCases 0 (fun u => A.level (eqv.symm u).1 - ell + 1) w2 = k ->
                f u1.castSucc = f w2 -> u1.castSucc = w2)
                (fun _ hw2 _ => by simp only [Fin.lastCases_last] at hw2; omega)
                (fun u2 _ _ hfeq => ?_) w2
              simp only [f, Fin.lastCases_castSucc] at hfeq
              exact congrArg Fin.castSucc (eqv.symm.injective (Subtype.ext hfeq))
            exact hmain v1 v2 h1 h2 heq
        exact Nat.le_trans hcard (A.levelCard_le_width (ell + k - 1) (by omega))
    . intro i
      unfold OrderedABP.readCount OrderedABP.suffixLinearCombPos
      dsimp only
      rw [List.filter_append, List.length_append]
      have hc0 : (((List.finRange A.numVerts).filterMap (fun v =>
          if hveq : A.level v = ell then
            some ({ src := Fin.last (Fintype.card act)
                    dst := emb (Subtype.mk v (le_of_eq hveq.symm))
                    label := .const (coeff v) } : ABPEdge F n (Fintype.card act + 1))
          else none)).filter (fun e => e.label.isVar i)).length = 0 := by
        have hnil : forall l : List (Fin A.numVerts),
            ((l.filterMap (fun v =>
              if hveq : A.level v = ell then
                some ({ src := Fin.last (Fintype.card act)
                        dst := emb (Subtype.mk v (le_of_eq hveq.symm))
                        label := .const (coeff v) } : ABPEdge F n (Fintype.card act + 1))
              else none)).filter (fun e => e.label.isVar i)) = [] := by
          intro l
          induction l with
          | nil => rfl
          | cons v tl ihl =>
              simp only [List.filterMap_cons]
              by_cases hveq : A.level v = ell
              . simp only [hveq, dite_true, List.filter_cons]; exact ihl
              . simp only [hveq, dite_false]; exact ihl
        rw [hnil]; rfl
      rw [hc0, Nat.zero_add]
      have hlen : forall l : List (ABPEdge F n A.numVerts),
          ((l.filterMap (fun e =>
            if hge : ell <= A.level e.src then
              if hdst : ell <= A.level e.dst then
                some ({ src := emb (Subtype.mk e.src hge)
                        dst := emb (Subtype.mk e.dst hdst)
                        label := e.label } : ABPEdge F n (Fintype.card act + 1))
              else none
            else none)).filter (fun e => e.label.isVar i)).length <=
          (l.filter (fun e => e.label.isVar i)).length := by
        intro l
        induction l with
        | nil => exact Nat.le_refl 0
        | cons e tl ihl =>
            simp only [List.filterMap_cons, List.filter_cons]
            by_cases hge : ell <= A.level e.src
            . by_cases hdst : ell <= A.level e.dst
              . simp only [hge, hdst, dite_true, List.filter_cons]
                cases e.label.isVar i <;> simp <;> omega
              . simp only [hge, hdst, dite_true, dite_false]
                cases e.label.isVar i <;> simp <;> omega
            . simp only [hge, dite_false]
              cases e.label.isVar i <;> simp <;> omega
      exact hlen A.edges
    . let Q := A.suffixLinearCombPos ell hlt coeff
      let embQ : act -> Fin Q.numVerts := fun x => emb x
      let srcQ : Fin Q.numVerts := Fin.last (Fintype.card act)
      have hembQ_inj : Function.Injective embQ := hemb_inj
      have hembQ_ne_src : forall x : act, Ne (embQ x) srcQ := fun x => Fin.castSucc_ne_last (eqv x)
      have hsteps : forall (t : Nat) (u v : act),
          Q.evalSteps t (embQ u) (embQ v) = A.evalSteps t u.1 v.1 := by
        intro t
        induction t with
        | zero =>
            intro u v
            change (if embQ u = embQ v then (1 : MvPolynomial (Fin n) F) else 0) =
              if u.1 = v.1 then 1 else 0
            by_cases huv : u = v
            . subst huv; simp
            . have hne1 : Not (embQ u = embQ v) := fun h => huv (hembQ_inj h)
              have hne2 : Not (u.1 = v.1) := fun h => huv (Subtype.ext h)
              simp only [hne1, hne2, ite_false]
        | succ t iht =>
            intro u v
            have hL : Q.evalSteps (t + 1) (embQ u) (embQ v) =
                (Q.edges.map (fun e =>
                  if e.src = embQ u then e.label.toPoly * Q.evalSteps t e.dst (embQ v) else 0)).sum := by
              simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt, ite_true]
            have hR : A.evalSteps (t + 1) u.1 v.1 =
                (A.edges.map (fun e =>
                  if e.src = u.1 then e.label.toPoly * A.evalSteps t e.dst v.1 else 0)).sum := by
              simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt, ite_true]
            rw [hL, hR]
            have hE : Q.edges =
                ((List.finRange A.numVerts).filterMap (fun w =>
                  if hweq : A.level w = ell then
                    some ({ src := srcQ
                            dst := embQ (Subtype.mk w (le_of_eq hweq.symm))
                            label := .const (coeff w) } : ABPEdge F n Q.numVerts)
                  else none)) ++
                (A.edges.filterMap (fun e =>
                  if hge : ell <= A.level e.src then
                    if hdst : ell <= A.level e.dst then
                      some ({ src := embQ (Subtype.mk e.src hge)
                              dst := embQ (Subtype.mk e.dst hdst)
                              label := e.label } : ABPEdge F n Q.numVerts)
                    else none
                  else none)) := rfl
            rw [hE, List.map_append, List.sum_append, list_sum_map_filterMap, list_sum_map_filterMap]
            have hadd : forall {x y z : MvPolynomial (Fin n) F}, x = 0 -> y = z -> x + y = z :=
              fun hx hyz => by rw [hx, zero_add, hyz]
            refine hadd ?_ ?_
            . apply list_sum_map_eq_zero
              intro w _
              by_cases hweq : A.level w = ell
              . simp [hweq, (hembQ_ne_src u).symm]
              . simp [hweq]
            apply list_sum_map_congr
            intro e he
            have hlay := A.edge_layered e he
            by_cases hge : ell <= A.level e.src
            . have hdst : ell <= A.level e.dst := by omega
              simp only [hge, hdst, dite_true]
              by_cases hsrc : e.src = u.1
              . have hsub : Subtype.mk e.src hge = u := Subtype.ext hsrc
                have heq : embQ (Subtype.mk e.src hge) = embQ u := congrArg embQ hsub
                rw [heq]
                simp only [hsrc, ite_true]; rw [iht (Subtype.mk e.dst hdst) v]
              . have hne : Ne (embQ (Subtype.mk e.src hge)) (embQ u) := fun h =>
                  hsrc (congrArg Subtype.val (hembQ_inj h))
                simp [hsrc, hne]
            . have hne : Ne e.src u.1 := fun h => hge (by rw [h]; exact u.2)
              simp [hge, hne]
      let sinkA : act := Subtype.mk A.sink (by rw [A.level_sink]; exact Nat.le_of_lt hlt)
      change Q.evalPoly = _
      rw [OrderedABP.evalPoly]
      change Q.evalSteps (A.depth - ell + 1) srcQ (embQ sinkA) = _
      have hQ1 : Q.evalSteps (A.depth - ell + 1) srcQ (embQ sinkA) =
          (Q.edges.map (fun e =>
            if e.src = srcQ then
              e.label.toPoly * Q.evalSteps (A.depth - ell) e.dst (embQ sinkA) else 0)).sum := by
        simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt, ite_true]
      rw [hQ1]
      have hE : Q.edges =
          ((List.finRange A.numVerts).filterMap (fun w =>
            if hweq : A.level w = ell then
              some ({ src := srcQ
                      dst := embQ (Subtype.mk w (le_of_eq hweq.symm))
                      label := .const (coeff w) } : ABPEdge F n Q.numVerts)
            else none)) ++
          (A.edges.filterMap (fun e =>
            if hge : ell <= A.level e.src then
              if hdst : ell <= A.level e.dst then
                some ({ src := embQ (Subtype.mk e.src hge)
                        dst := embQ (Subtype.mk e.dst hdst)
                        label := e.label } : ABPEdge F n Q.numVerts)
              else none
            else none)) := rfl
      rw [hE, List.map_append, List.sum_append]
      rw [list_sum_map_filterMap, list_sum_map_filterMap]
      have hadd : forall {x y z : MvPolynomial (Fin n) F}, y = 0 -> x = z -> x + y = z :=
        fun hy hxz => by rw [hy, add_zero, hxz]
      refine hadd ?_ ?_
      . apply list_sum_map_eq_zero
        intro e _
        by_cases hge : ell <= A.level e.src
        . by_cases hdst : ell <= A.level e.dst <;> simp [hge, hdst, hembQ_ne_src]
        . simp [hge]
      trans ((List.finRange A.numVerts).map (fun v =>
          if A.level v = ell then MvPolynomial.C (coeff v) * A.evalSub v A.sink else 0)).sum
      . apply list_sum_map_congr
        intro v _
        by_cases hveq : A.level v = ell
        . simp only [hveq, dite_true, ite_true, ABPLabel.toPoly]
          have hev := hsteps (A.depth - ell) (Subtype.mk v (le_of_eq hveq.symm)) sinkA
          have hsub : A.evalSub v A.sink = A.evalSteps (A.depth - ell) v A.sink := by
            simp [OrderedABP.evalSub, OrderedABP.evalSubFilt, OrderedABP.evalSteps,
              A.level_sink, hveq, hell]
          rw [hev, <- hsub]
        . simp [hveq]
      . rw [list_sum_map_finRange, <- Finset.sum_filter]
  . have heq : ell = A.depth := by omega
    subst heq
    have hdef : A.suffixLinearCombGuarded A.depth hell coeff = A.suffixLinearCombZero coeff := by
      unfold OrderedABP.suffixLinearCombGuarded; simp
    rw [hdef]
    refine And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))
    . intro e1 _ he1 _ i _ hi _
      rcases List.mem_singleton.mp he1 with rfl; cases hi
    . apply OrderedABP.width_le_of_forall
      intro k hk
      change k <= 1 at hk
      change (Finset.univ.filter (fun v : Fin 2 => v.val = k)).card <= A.width
      have hsub : Finset.univ.filter (fun v : Fin 2 => v.val = k) <=
          {Fin.mk k (Nat.lt_succ_of_le hk)} := by
        intro v hv; rw [Finset.mem_singleton]; exact Fin.ext (Finset.mem_filter.mp hv).2
      calc (Finset.univ.filter _).card
          <= ({Fin.mk k (Nat.lt_succ_of_le hk)} : Finset (Fin 2)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ <= A.width := h1w
    . intro i; simp [OrderedABP.suffixLinearCombZero, OrderedABP.readCount, ABPLabel.isVar]
    . simp only [OrderedABP.suffixLinearCombZero, OrderedABP.evalPoly, OrderedABP.evalSteps,
        OrderedABP.evalStepsFilt, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        ite_true, add_zero, ABPLabel.toPoly, mul_one]
      rw [Finset.sum_eq_single A.sink]
      . simp [OrderedABP.evalSub, OrderedABP.evalSubFilt, OrderedABP.evalStepsFilt, A.level_sink]
      . intro v hv hne; exact False.elim (hne (A.sink_unique v (Finset.mem_filter.mp hv).2))
      . intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) A.level_sink)))

/-- Lemma 6 (Jansen-Qiao-Sarma 2010): independent-family decomposition across any cut level `ell`
of a `pi`-oblivious ABP computing a nonzero polynomial. -/
theorem indepSet_decomp {F : Type*} [Field F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hobl : A.IsPiOblivious pi)
    (ell : Nat) (hell : ell <= A.depth) (P Q : Fin n -> Prop)
    (hP : forall e : ABPEdge F n A.numVerts, Membership.mem A.edges e ->
      A.level e.src < ell -> forall i : Fin n, e.label = .var i -> P i)
    (hQ : forall e : ABPEdge F n A.numVerts, Membership.mem A.edges e ->
      ell <= A.level e.src -> forall i : Fin n, e.label = .var i -> Q i)
    (hnz : Ne A.evalPoly 0) :
    exists (w' : Nat) (f g : Fin w' -> MvPolynomial (Fin n) F),
      1 <= w' /\ w' <= A.width /\
      A.evalPoly = Finset.sum Finset.univ (fun j : Fin w' => f j * g j) /\
      LinearIndependent F f /\ LinearIndependent F g /\
      (forall j : Fin w', DependsOnlyOn P (f j)) /\
      (forall j : Fin w', DependsOnlyOn Q (g j)) /\
      (forall a : Fin w' -> F, exists B : OrderedABP F n,
        B.IsPiOblivious pi /\ B.width <= A.width /\
        (forall i : Fin n, B.readCount i <= A.readCount i) /\
        B.evalPoly = Finset.sum Finset.univ (fun j : Fin w' => MvPolynomial.C (a j) * f j)) /\
      (forall a : Fin w' -> F, exists B : OrderedABP F n,
        B.IsPiOblivious pi /\ B.width <= A.width /\
        (forall i : Fin n, B.readCount i <= A.readCount i) /\
        B.evalPoly = Finset.sum Finset.univ (fun j : Fin w' => MvPolynomial.C (a j) * g j)) := by
  classical
  let L := Finset.univ.filter (fun v : Fin A.numVerts => A.level v = ell)
  let eqL : Equiv { v : Fin A.numVerts // Membership.mem L v } (Fin L.card) :=
    Fintype.equivFinOfCardEq (Fintype.card_coe L)
  let f0 : Fin L.card -> MvPolynomial (Fin n) F := fun u => A.evalSub A.src (eqL.symm u).1
  let g0 : Fin L.card -> MvPolynomial (Fin n) F := fun u => A.evalSub (eqL.symm u).1 A.sink
  have hsplit : A.evalPoly = Finset.sum Finset.univ (fun u : Fin L.card => f0 u * g0 u) := by
    rw [A.evalPoly_level_split ell hell, <- Finset.sum_coe_sort L]
    exact Fintype.sum_equiv eqL _ _ (fun x => by simp [f0, g0])
  cases bilinear_indep_decomp f0 g0 (by rw [<- hsplit]; exact hnz) with
  | intro w' hw' =>
      cases hw' with | intro f2 hf2 =>
      cases hf2 with | intro g2 hg2 =>
      cases hg2 with | intro M1 hM1 =>
      cases hM1 with | intro M2 hM2 =>
        have hpos := hM2.1
        have hwle := Nat.le_trans hM2.2.1 (A.levelCard_le_width ell hell)
        have hsum := hsplit.trans hM2.2.2.1
        have hlf := hM2.2.2.2.1
        have hlg := hM2.2.2.2.2.1
        have hM1f := hM2.2.2.2.2.2.1
        have hM2g := hM2.2.2.2.2.2.2
        refine Exists.intro w' (Exists.intro f2 (Exists.intro g2
          (And.intro hpos (And.intro hwle (And.intro hsum (And.intro hlf (And.intro hlg
            (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))))))
        . intro b
          rw [hM1f b]
          apply dependsOnlyOn_finset_sum
          intro u _
          apply dependsOnlyOn_mul (dependsOnlyOn_C P _)
          have hlv : A.level (eqL.symm u).1 = ell := (Finset.mem_filter.mp (eqL.symm u).2).2
          simp only [f0, OrderedABP.evalSub, OrderedABP.evalSubFilt, A.level_src, Nat.zero_le,
            ite_true, Nat.sub_zero]
          exact A.evalSteps_dependsOnlyOn_prefix ell P hP _ A.src _ (le_of_eq hlv)
        . intro b
          rw [hM2g b]
          apply dependsOnlyOn_finset_sum
          intro u _
          apply dependsOnlyOn_mul (dependsOnlyOn_C Q _)
          have hlv : A.level (eqL.symm u).1 = ell := (Finset.mem_filter.mp (eqL.symm u).2).2
          simp only [g0, OrderedABP.evalSub, OrderedABP.evalSubFilt, A.level_sink, hlv, hell,
            ite_true]
          exact A.evalSteps_dependsOnlyOn_suffix ell Q hQ _ _ A.sink (le_of_eq hlv.symm)
        . intro a
          let coeff : Fin A.numVerts -> F := fun v =>
            if hv : Membership.mem L v then
              Finset.sum Finset.univ (fun b : Fin w' => a b * M1 b (eqL (Subtype.mk v hv)))
            else 0
          have hsp := A.prefixLinearCombGuarded_spec pi hobl ell hell coeff
          refine Exists.intro (A.prefixLinearCombGuarded ell hell coeff)
            (And.intro hsp.1 (And.intro hsp.2.1 (And.intro hsp.2.2.1 ?_)))
          rw [hsp.2.2.2, <- Finset.sum_coe_sort L]
          rw [Fintype.sum_equiv eqL _ (fun u : Fin L.card =>
            MvPolynomial.C (coeff (eqL.symm u).1) * f0 u) (fun x => by simp [f0])]
          trans Finset.sum Finset.univ (fun u : Fin L.card =>
              Finset.sum Finset.univ (fun b : Fin w' =>
                MvPolynomial.C (a b) * (MvPolynomial.C (M1 b u) * f0 u)))
          . apply Finset.sum_congr rfl
            intro u _
            have hm : Membership.mem L (eqL.symm u).1 := (eqL.symm u).2
            simp only [coeff, hm, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply, map_sum,
              Finset.sum_mul]
            exact Finset.sum_congr rfl (fun b _ => by rw [map_mul, mul_assoc])
          . rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun b _ => by rw [hM1f b, Finset.mul_sum])
        . intro a
          let coeff : Fin A.numVerts -> F := fun v =>
            if hv : Membership.mem L v then
              Finset.sum Finset.univ (fun b : Fin w' => a b * M2 b (eqL (Subtype.mk v hv)))
            else 0
          have hsp := A.suffixLinearCombGuarded_spec pi hobl ell hell coeff
          refine Exists.intro (A.suffixLinearCombGuarded ell hell coeff)
            (And.intro hsp.1 (And.intro hsp.2.1 (And.intro hsp.2.2.1 ?_)))
          rw [hsp.2.2.2, <- Finset.sum_coe_sort L]
          rw [Fintype.sum_equiv eqL _ (fun u : Fin L.card =>
            MvPolynomial.C (coeff (eqL.symm u).1) * g0 u) (fun x => by simp [g0])]
          trans Finset.sum Finset.univ (fun u : Fin L.card =>
              Finset.sum Finset.univ (fun b : Fin w' =>
                MvPolynomial.C (a b) * (MvPolynomial.C (M2 b u) * g0 u)))
          . apply Finset.sum_congr rfl
            intro u _
            have hm : Membership.mem L (eqL.symm u).1 := (eqL.symm u).2
            simp only [coeff, hm, dite_true, Subtype.coe_eta, Equiv.apply_symm_apply, map_sum,
              Finset.sum_mul]
            exact Finset.sum_congr rfl (fun b _ => by rw [map_mul, mul_assoc])
          . rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun b _ => by rw [hM2g b, Finset.mul_sum])

/-- Corollary 1 (Jansen-Qiao-Sarma 2010): independent-family decomposition of `pderiv y A.evalPoly`
for a read-`r` `pi`-oblivious ABP `A`. -/
theorem pderiv_decomp {F : Type*} [Field F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hobl : A.IsPiOblivious pi)
    (r : Nat) (hr : A.IsReadR r) (y : Fin n)
    (hnz : Ne (MvPolynomial.pderiv y A.evalPoly) 0) :
    exists (r' : Nat) (p q : Fin r' -> MvPolynomial (Fin n) F),
      1 <= r' /\ r' <= A.readCount y /\ r' <= r /\
      MvPolynomial.pderiv y A.evalPoly = Finset.sum Finset.univ (fun j : Fin r' => p j * q j) /\
      LinearIndependent F p /\ LinearIndependent F q /\
      (forall j : Fin r', DependsOnlyOn (fun v => (pi v).val < (pi y).val) (p j)) /\
      (forall j : Fin r', DependsOnlyOn (fun v => (pi y).val < (pi v).val) (q j)) /\
      (forall a : Fin r' -> F, exists B : OrderedABP F n,
        B.IsPiOblivious pi /\ B.IsReadR r /\
        B.evalPoly = Finset.sum Finset.univ (fun j : Fin r' => MvPolynomial.C (a j) * p j)) /\
      (forall a : Fin r' -> F, exists B : OrderedABP F n,
        B.IsPiOblivious pi /\ B.IsReadR r /\
        B.evalPoly = Finset.sum Finset.univ (fun j : Fin r' => MvPolynomial.C (a j) * q j)) := by
  classical
  let yEdges := A.edges.filter (fun e => e.label.isVar y)
  have hex : exists e0 : ABPEdge F n A.numVerts, Membership.mem A.edges e0 /\ e0.label = .var y := by
    by_cases hnone : forall e : ABPEdge F n A.numVerts, Membership.mem A.edges e -> Ne e.label (.var y)
    . exact False.elim (hnz (by
        rw [A.oblivious_pderiv_eq_sum pi hobl y]
        exact list_sum_map_eq_zero A.edges _ (fun e he => by
          cases hl : e.label with
          | const _ => simp [ABPLabel.isVar]
          | var j =>
              by_cases hj : j = y
              . subst hj; exact False.elim (hnone e he hl)
              . simp [ABPLabel.isVar, hj])))
    . cases Classical.not_forall.mp hnone with
      | intro e0 he0 =>
          have hp := Classical.not_imp.mp he0
          exact Exists.intro e0 (And.intro hp.1 (Classical.not_not.mp hp.2))
  cases hex with
  | intro e0 he0_pair =>
      have he0 := he0_pair.1
      have hl0 := he0_pair.2
      let ell := A.level e0.src
      have hell_lt : ell < A.depth := by
        have hstep := A.edge_layered e0 he0; have hle := A.level_le e0.dst; omega
      have hell_le : ell <= A.depth := Nat.le_of_lt hell_lt
      let f0 : Fin yEdges.length -> MvPolynomial (Fin n) F := fun u =>
        A.evalSub A.src (yEdges.get u).src
      let g0 : Fin yEdges.length -> MvPolynomial (Fin n) F := fun u =>
        A.evalSub (yEdges.get u).dst A.sink
      have hpd_split : MvPolynomial.pderiv y A.evalPoly =
          Finset.sum Finset.univ (fun u : Fin yEdges.length => f0 u * g0 u) := by
        rw [A.oblivious_pderiv_eq_sum pi hobl y]
        have hfilt : forall l : List (ABPEdge F n A.numVerts),
            (l.map (fun e => if e.label.isVar y then A.evalSub A.src e.src * A.evalSub e.dst A.sink
              else 0)).sum =
            ((l.filter (fun e => e.label.isVar y)).map
              (fun e => A.evalSub A.src e.src * A.evalSub e.dst A.sink)).sum := by
          intro l
          induction l with
          | nil => rfl
          | cons e tl ihl =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons]
              cases e.label.isVar y <;> simp [ihl]
        rw [hfilt A.edges, <- list_sum_map_finRange]
        have hget : (yEdges.map (fun e => A.evalSub A.src e.src * A.evalSub e.dst A.sink)).sum =
            ((List.finRange yEdges.length).map (fun u : Fin yEdges.length => f0 u * g0 u)).sum := by
          have hmf : (List.finRange yEdges.length).map yEdges.get = yEdges := List.map_get_finRange yEdges
          conv_lhs => rw [<- hmf]
          rw [List.map_map]; rfl
        exact hget
      have hy_src_lvl : forall u : Fin yEdges.length, A.level (yEdges.get u).src = ell := by
        intro u
        have hmem : Membership.mem yEdges (yEdges.get u) := List.get_mem yEdges u
        have hm := List.mem_filter.mp hmem
        have hlab : (yEdges.get u).label = .var y := by
          cases hl : (yEdges.get u).label with
          | const _ => have := hm.2; rw [hl] at this; cases this
          | var j =>
              have h2 := hm.2; rw [hl] at h2
              simp only [ABPLabel.isVar, decide_eq_true_eq] at h2; rw [h2]
        exact (hobl _ e0 hm.1 he0 y y hlab hl0).2 rfl
      have hy_dst_lvl : forall u : Fin yEdges.length, A.level (yEdges.get u).dst = ell + 1 := by
        intro u
        have hm := (List.mem_filter.mp (List.get_mem yEdges u)).1
        have hlay := A.edge_layered _ hm; rw [<- hlay, hy_src_lvl u]
      cases bilinear_indep_decomp f0 g0 (by rw [<- hpd_split]; exact hnz) with
      | intro r' hr' =>
          cases hr' with | intro p2 hp2 =>
          cases hp2 with | intro q2 hq2 =>
          cases hq2 with | intro M1 hM1 =>
          cases hM1 with | intro M2 hM2 =>
            have hpos := hM2.1
            have hrread : r' <= A.readCount y := hM2.2.1
            have hsum := hpd_split.trans hM2.2.2.1
            have hlp := hM2.2.2.2.1
            have hlq := hM2.2.2.2.2.1
            have hM1p := hM2.2.2.2.2.2.1
            have hM2q := hM2.2.2.2.2.2.2
            refine Exists.intro r' (Exists.intro p2 (Exists.intro q2
              (And.intro hpos (And.intro hrread (And.intro (Nat.le_trans hrread (hr y))
                (And.intro hsum (And.intro hlp (And.intro hlq
                  (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))))))))
            . intro b
              rw [hM1p b]
              apply dependsOnlyOn_finset_sum
              intro u _
              refine dependsOnlyOn_mul (dependsOnlyOn_C _ _) ?_
              simp only [f0, OrderedABP.evalSub, OrderedABP.evalSubFilt, A.level_src, Nat.zero_le,
                ite_true, Nat.sub_zero]
              refine A.evalSteps_dependsOnlyOn_prefix ell _ ?_ _ A.src _ (le_of_eq (hy_src_lvl u))
              intro e' he' hlt i hi
              by_cases hcmp : (pi i).val < (pi y).val
              . exact hcmp
              . by_cases heq : (pi i).val = (pi y).val
                . have hle := (hobl e' e0 he' he0 i y hi hl0).2 (pi.injective (Fin.ext heq)); omega
                . have hgt : (pi y).val < (pi i).val := by omega
                  have hl := (hobl e0 e' he0 he' y i hl0 hi).1 hgt; omega
            . intro b
              rw [hM2q b]
              apply dependsOnlyOn_finset_sum
              intro u _
              refine dependsOnlyOn_mul (dependsOnlyOn_C _ _) ?_
              have hdst_le : ell + 1 <= A.depth := Nat.succ_le_of_lt hell_lt
              simp only [g0, OrderedABP.evalSub, OrderedABP.evalSubFilt, A.level_sink,
                hy_dst_lvl u, hdst_le, ite_true]
              refine A.evalSteps_dependsOnlyOn_suffix (ell + 1) _ ?_ _ _ A.sink
                (le_of_eq (hy_dst_lvl u).symm)
              intro e' he' hge i hi
              by_cases hcmp : (pi y).val < (pi i).val
              . exact hcmp
              . by_cases heq : (pi i).val = (pi y).val
                . have hle := (hobl e' e0 he' he0 i y hi hl0).2 (pi.injective (Fin.ext heq)); omega
                . have hlt : (pi i).val < (pi y).val := by omega
                  have hl := (hobl e' e0 he' he0 i y hi hl0).1 hlt; omega
            . intro a
              let coeff : Fin A.numVerts -> F := fun v =>
                Finset.sum Finset.univ (fun u : Fin yEdges.length =>
                  if (yEdges.get u).src = v then
                    Finset.sum Finset.univ (fun b : Fin r' => a b * M1 b u)
                  else 0)
              have hsp := A.prefixLinearCombGuarded_spec pi hobl ell hell_le coeff
              refine Exists.intro (A.prefixLinearCombGuarded ell hell_le coeff)
                (And.intro hsp.1 (And.intro (fun i => Nat.le_trans (hsp.2.2.1 i) (hr i)) ?_))
              rw [hsp.2.2.2]
              trans Finset.sum (Finset.univ.filter (fun v : Fin A.numVerts => A.level v = ell))
                  (fun v => Finset.sum Finset.univ (fun u : Fin yEdges.length =>
                    if (yEdges.get u).src = v then
                      Finset.sum Finset.univ (fun b : Fin r' =>
                        MvPolynomial.C (a b) * (MvPolynomial.C (M1 b u) * A.evalSub A.src v))
                    else 0))
              . apply Finset.sum_congr rfl
                intro v _
                simp only [coeff, map_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro u _
                by_cases hv : (yEdges.get u).src = v
                . simp only [hv, ite_true, map_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl (fun b _ => by rw [map_mul, mul_assoc])
                . simp only [hv, ite_false, map_zero, zero_mul]
              . rw [Finset.sum_comm]
                trans Finset.sum Finset.univ (fun u : Fin yEdges.length =>
                    Finset.sum Finset.univ (fun b : Fin r' =>
                      MvPolynomial.C (a b) * (MvPolynomial.C (M1 b u) * f0 u)))
                . apply Finset.sum_congr rfl
                  intro u _
                  rw [Finset.sum_eq_single (yEdges.get u).src]
                  . simp only [ite_true]; rfl
                  . intro v _ hv
                    have hne : Ne (yEdges.get u).src v := fun h => hv h.symm
                    simp only [hne, ite_false]
                  . intro hnot
                    exact False.elim (hnot (Finset.mem_filter.mpr
                      (And.intro (Finset.mem_univ _) (hy_src_lvl u))))
                . rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl (fun b _ => by rw [hM1p b, Finset.mul_sum])
            . intro a
              let coeff : Fin A.numVerts -> F := fun v =>
                Finset.sum Finset.univ (fun u : Fin yEdges.length =>
                  if (yEdges.get u).dst = v then
                    Finset.sum Finset.univ (fun b : Fin r' => a b * M2 b u)
                  else 0)
              have hsp := A.suffixLinearCombGuarded_spec pi hobl (ell + 1) hell_lt coeff
              refine Exists.intro (A.suffixLinearCombGuarded (ell + 1) hell_lt coeff)
                (And.intro hsp.1 (And.intro (fun i => Nat.le_trans (hsp.2.2.1 i) (hr i)) ?_))
              rw [hsp.2.2.2]
              trans Finset.sum (Finset.univ.filter (fun v : Fin A.numVerts => A.level v = ell + 1))
                  (fun v => Finset.sum Finset.univ (fun u : Fin yEdges.length =>
                    if (yEdges.get u).dst = v then
                      Finset.sum Finset.univ (fun b : Fin r' =>
                        MvPolynomial.C (a b) * (MvPolynomial.C (M2 b u) * A.evalSub v A.sink))
                    else 0))
              . apply Finset.sum_congr rfl
                intro v _
                simp only [coeff, map_sum, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro u _
                by_cases hv : (yEdges.get u).dst = v
                . simp only [hv, ite_true, map_sum, Finset.sum_mul]
                  exact Finset.sum_congr rfl (fun b _ => by rw [map_mul, mul_assoc])
                . simp only [hv, ite_false, map_zero, zero_mul]
              . rw [Finset.sum_comm]
                trans Finset.sum Finset.univ (fun u : Fin yEdges.length =>
                    Finset.sum Finset.univ (fun b : Fin r' =>
                      MvPolynomial.C (a b) * (MvPolynomial.C (M2 b u) * g0 u)))
                . apply Finset.sum_congr rfl
                  intro u _
                  rw [Finset.sum_eq_single (yEdges.get u).dst]
                  . simp only [ite_true]; rfl
                  . intro v _ hv
                    have hne : Ne (yEdges.get u).dst v := fun h => hv h.symm
                    simp only [hne, ite_false]
                  . intro hnot
                    exact False.elim (hnot (Finset.mem_filter.mpr
                      (And.intro (Finset.mem_univ _) (hy_dst_lvl u))))
                . rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl (fun b _ => by rw [hM2q b, Finset.mul_sum])

/-- Canonical middle bipartition `Equiv (Fin (2 * n)) (Sum (Fin n) (Fin n))` (Definition 4). -/
def middleSplitEquiv (n : Nat) : Equiv (Fin (2 * n)) (Sum (Fin n) (Fin n)) where
  toFun k :=
    if hk : k.val < n then Sum.inl (Fin.mk k.val hk)
    else Sum.inr (Fin.mk (k.val - n) (by omega))
  invFun s :=
    match s with
    | Sum.inl i => Fin.mk i.val (by omega)
    | Sum.inr j => Fin.mk (n + j.val) (by omega)
  left_inv k := by
    by_cases hk : k.val < n
    . simp [hk]
    . apply Fin.ext; simp only [hk, dite_false]; omega
  right_inv s := by
    cases s with
    | inl i => simp [i.isLt]
    | inr j =>
        have hnot : Not (n + j.val < n) := by omega
        simp only [hnot, dite_false, Sum.inr.injEq]
        apply Fin.ext; change n + j.val - n = j.val; omega

/-- Middle-variable projection homomorphism `RingHom (MvPolynomial (Fin (2 * n + 1)) F)
(MvPolynomial (Fin (2 * n)) F)` sending `pi.symm n` to `0`, the first `n` variables in `pi`-order
to `0 .. n - 1`, and the last `n` variables to `n .. 2 * n - 1`. -/
noncomputable def middleDropHom (F : Type*) [CommSemiring F] (n : Nat)
    (pi : Equiv.Perm (Fin (2 * n + 1))) :
    RingHom (MvPolynomial (Fin (2 * n + 1)) F) (MvPolynomial (Fin (2 * n)) F) :=
  (MvPolynomial.aeval (R := F) (fun v =>
    if h1 : (pi v).val < n then MvPolynomial.X (Fin.mk (pi v).val (by omega))
    else if h2 : (pi v).val = n then 0
    else MvPolynomial.X (Fin.mk ((pi v).val - 1) (by omega)))).toRingHom

/-- General support transport through `MvPolynomial.aeval assign`. -/
theorem aeval_dependsOnlyOn {F : Type*} [CommSemiring F] {n n' : Nat}
    {P : Fin n -> Prop} {Q : Fin n' -> Prop}
    (assign : Fin n -> MvPolynomial (Fin n') F)
    (hassign : forall v : Fin n, P v -> DependsOnlyOn Q (assign v))
    {p : MvPolynomial (Fin n) F} (hp : DependsOnlyOn P p) :
    DependsOnlyOn Q (MvPolynomial.aeval (R := F) assign p) := by
  rw [p.as_sum, map_sum]
  apply dependsOnlyOn_finset_sum
  intro d hd
  have hdnz : Ne (p.coeff d) 0 := Finsupp.mem_support_iff.mp hd
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    map_finsuppProd]
  apply dependsOnlyOn_mul (dependsOnlyOn_C Q _)
  rw [Finsupp.prod]
  apply dependsOnlyOn_finset_prod
  intro v hv
  have hbase : DependsOnlyOn Q (MvPolynomial.aeval (R := F) assign (MvPolynomial.X v)) := by
    simp only [MvPolynomial.aeval_X]
    exact hassign v (hp d hdnz v (Finsupp.mem_support_iff.mp hv))
  rw [map_pow]
  induction (d v) with
  | zero => simp [dependsOnlyOn_one]
  | succ m ihm => rw [pow_succ]; exact dependsOnlyOn_mul ihm hbase

/-- Lemma 7 (Jansen-Qiao-Sarma 2010): for any `pi`-OABP `A` on `2 * n + 1` variables over any
field `F`, the partial derivative matrix of `pderiv (pi.symm n) A.evalPoly` under the middle
partition has rank at most `A.readCount (pi.symm n)`. -/
theorem read_ge_pderivMat_rank {F : Type*} [Field F] {n : Nat}
    (A : OrderedABP F (2 * n + 1)) (pi : Equiv.Perm (Fin (2 * n + 1))) (hord : A.IsPiOrdered pi) :
    let y := pi.symm (Fin.mk n (by omega))
    (partialDerivMat (middleSplitEquiv n)
      (middleDropHom F n pi (MvPolynomial.pderiv y A.evalPoly))).rank <= A.readCount y := by
  intro y
  let B := obliviousify A pi
  have hB_obl : B.IsPiOblivious pi := obliviousify_isPiOblivious A pi
  rw [<- obliviousify_evalPoly A pi hord, <- obliviousify_readCount A pi y,
    B.oblivious_pderiv_eq_sum pi hB_obl y, map_list_sum, List.map_map]
  simp only [Function.comp_def]
  have hmat_sum : forall l : List (ABPEdge F (2 * n + 1) B.numVerts),
      partialDerivMat (middleSplitEquiv n)
        (l.map (fun e => middleDropHom F n pi
          (if e.label.isVar y then B.evalSub B.src e.src * B.evalSub e.dst B.sink else 0))).sum =
      (l.map (fun e => partialDerivMat (middleSplitEquiv n)
        (middleDropHom F n pi
          (if e.label.isVar y then B.evalSub B.src e.src * B.evalSub e.dst B.sink else 0)))).sum := by
    intro l
    induction l with
    | nil => simp [partialDerivMat_zero]
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, partialDerivMat_add, ih]
  rw [hmat_sum B.edges]
  calc Matrix.rank (B.edges.map (fun e => partialDerivMat (middleSplitEquiv n)
        (middleDropHom F n pi
          (if e.label.isVar y then B.evalSub B.src e.src * B.evalSub e.dst B.sink else 0)))).sum
      <= (B.edges.map (fun e => (partialDerivMat (middleSplitEquiv n)
          (middleDropHom F n pi
            (if e.label.isVar y then B.evalSub B.src e.src * B.evalSub e.dst B.sink else 0))).rank)).sum :=
        matrix_rank_list_sum_le B.edges _
    _ <= (B.edges.map (fun e => if e.label.isVar y then 1 else 0)).sum := by
        have hle : forall l : List (ABPEdge F (2 * n + 1) B.numVerts),
            (forall e, Membership.mem l e -> Membership.mem B.edges e) ->
            (l.map (fun e => (partialDerivMat (middleSplitEquiv n)
              (middleDropHom F n pi
                (if e.label.isVar y then B.evalSub B.src e.src * B.evalSub e.dst B.sink
                  else 0))).rank)).sum <=
            (l.map (fun e => if e.label.isVar y then 1 else 0)).sum := by
          intro l hl
          induction l with
          | nil => exact Nat.le_refl 0
          | cons e tl ihl =>
              have he := hl e (List.mem_cons_self ..)
              have htl := ihl (fun x hx => hl x (List.mem_cons_of_mem e hx))
              simp only [List.map_cons, List.sum_cons]
              apply Nat.add_le_add _ htl
              cases hisv : e.label.isVar y
              . simp [partialDerivMat_zero]
              . have hlab : e.label = .var y := by
                  cases hl' : e.label with
                  | const _ => simp [hl', ABPLabel.isVar] at hisv
                  | var j => simp only [hl', ABPLabel.isVar, decide_eq_true_eq] at hisv; rw [hisv]
                simp only [ite_true, map_mul]
                have hpiy : (pi y).val = n := by simp [y]
                have hpref : DependsOnlyOn (fun v => (pi v).val < n) (B.evalSub B.src e.src) := by
                  simp only [OrderedABP.evalSub, OrderedABP.evalSubFilt, B.level_src, Nat.zero_le,
                    ite_true, Nat.sub_zero]
                  refine B.evalSteps_dependsOnlyOn_prefix (B.level e.src) _ ?_ _ B.src e.src (Nat.le_refl _)
                  intro e' he' hlt i hi
                  by_cases hcmp : (pi i).val < n
                  . exact hcmp
                  . by_cases heq : (pi i).val = n
                    . have hle := (hB_obl e' e he' he i y hi hlab).2 (pi.injective (Fin.ext (by omega)))
                      omega
                    . have hgt : (pi y).val < (pi i).val := by omega
                      have hle := (hB_obl e e' he he' y i hlab hi).1 hgt; omega
                have hsuff : DependsOnlyOn (fun v => n < (pi v).val) (B.evalSub e.dst B.sink) := by
                  have hstep := B.edge_layered e he
                  simp only [OrderedABP.evalSub, OrderedABP.evalSubFilt, B.level_sink,
                    B.level_le e.dst, ite_true]
                  refine B.evalSteps_dependsOnlyOn_suffix (B.level e.src + 1) _ ?_ _ e.dst B.sink (by omega)
                  intro e' he' hge i hi
                  by_cases hcmp : n < (pi i).val
                  . exact hcmp
                  . by_cases heq : (pi i).val = n
                    . have hle := (hB_obl e' e he' he i y hi hlab).2 (pi.injective (Fin.ext (by omega)))
                      omega
                    . have hlt : (pi i).val < (pi y).val := by omega
                      have hle := (hB_obl e' e he' he i y hi hlab).1 hlt; omega
                apply rank_partialDerivMat_mul_separable_le_one (middleSplitEquiv n)
                . exact aeval_dependsOnlyOn _ (fun v hv => by
                    simp only [hv, dite_true]; exact dependsOnlyOn_X (by simp [middleSplitEquiv, hv])) hpref
                . exact aeval_dependsOnlyOn _ (fun v hv => by
                    have h1 : Not ((pi v).val < n) := by omega
                    have h2 : Ne (pi v).val n := by omega
                    have h3 : Not ((pi v).val - 1 < n) := by omega
                    simp only [h1, h2, dite_false]
                    exact dependsOnlyOn_X (by simp [middleSplitEquiv, h3])) hsuff
        exact hle B.edges (fun _ h => h)
    _ = B.readCount y := by
        simp only [OrderedABP.readCount]
        induction B.edges with
        | nil => rfl
        | cons e tl ih =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            cases e.label.isVar y <;> simp [ih, Nat.add_comm]

/-- Boolean predicate checking whether an edge is labeled by a variable satisfying `isP`. -/
def isPEdge {F : Type*} {n s : Nat} (isP : Fin n -> Bool) (e : ABPEdge F n s) : Bool :=
  match e.label with
  | .var i => isP i
  | .const _ => false

/-- `evalStepsFilt (fun e => !isPEdge isP e)` depends only on variables with `isP v = false`. -/
theorem OrderedABP.evalStepsFilt_noP_dependsOnlyOn {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (isP : Fin n -> Bool) (t : Nat) :
    forall u v : Fin A.numVerts,
      DependsOnlyOn (fun i => isP i = false) (A.evalStepsFilt (fun e => !(isPEdge isP e)) t u v) := by
  induction t with
  | zero =>
      intro u v
      simp only [OrderedABP.evalStepsFilt]
      by_cases huv : u = v <;> simp [huv, dependsOnlyOn_one, dependsOnlyOn_zero]
  | succ t ih =>
      intro u v
      simp only [OrderedABP.evalStepsFilt]
      apply dependsOnlyOn_list_sum_map
      intro e _
      by_cases hsrc : e.src = u
      . cases hl : e.label with
        | const c =>
            simp only [hsrc, isPEdge, hl, Bool.not_false, ite_true, ABPLabel.toPoly]
            exact dependsOnlyOn_mul (dependsOnlyOn_C _ c) (ih e.dst v)
        | var i =>
            cases hi : isP i
            . simp only [hsrc, isPEdge, hl, hi, Bool.not_false, ite_true, ABPLabel.toPoly]
              exact dependsOnlyOn_mul (dependsOnlyOn_X hi) (ih e.dst v)
            . simp [hsrc, isPEdge, hl, hi, dependsOnlyOn_zero]
      . simp [hsrc, dependsOnlyOn_zero]

/-- For a `pi`-ordered ABP `A`, if `eP` is a `P`-edge with `(pi iP).val < cut` and `v` can reach
`eP.src`, then `A.evalSteps t u v` depends only on variables with `(pi i).val < cut`. -/
theorem OrderedABP.evalSteps_dependsOnlyOn_P_of_reach_P {F : Type*} [CommSemiring F] {n : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hord : A.IsPiOrdered pi)
    (cut : Nat) (eP : ABPEdge F n A.numVerts) (heP : Membership.mem A.edges eP)
    (hp_edge : isPEdge (fun v => decide ((pi v).val < cut)) eP = true) (t : Nat) :
    forall u v : Fin A.numVerts, A.HasPath v eP.src ->
      DependsOnlyOn (fun i => (pi i).val < cut) (A.evalSteps t u v) := by
  have hex_i : exists iP : Fin n, eP.label = .var iP /\ (pi iP).val < cut := by
    cases hl : eP.label with
    | const _ => simp [isPEdge, hl] at hp_edge
    | var iP =>
        simp only [isPEdge, hl, decide_eq_true_eq] at hp_edge
        exact Exists.intro iP (And.intro rfl hp_edge)
  cases hex_i with
  | intro iP hiP =>
      induction t with
      | zero =>
          intro u v _
          simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt]
          by_cases huv : u = v <;> simp [huv, dependsOnlyOn_one, dependsOnlyOn_zero]
      | succ t ih =>
          intro u v hreach
          simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt, ite_true]
          apply dependsOnlyOn_list_sum_map
          intro e he
          by_cases hsrc : e.src = u
          . by_cases hdst_path : A.HasPath e.dst v
            . have hlab : DependsOnlyOn (fun i => (pi i).val < cut) e.label.toPoly := by
                cases hl : e.label with
                | const c => exact dependsOnlyOn_C _ c
                | var j =>
                    have hlt := hord e eP he heP j iP hl hiP.1 (hdst_path.trans hreach)
                    exact dependsOnlyOn_X (Nat.lt_trans hlt hiP.2)
              simp only [hsrc, ite_true]
              exact dependsOnlyOn_mul hlab (ih e.dst v hreach)
            . have hz : A.evalSteps t e.dst v = 0 := by
                have hno : forall s x y, Not (A.HasPath x y) -> A.evalSteps s x y = 0 := by
                  intro s
                  induction s with
                  | zero =>
                      intro x y hnp
                      simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt]
                      by_cases hxy : x = y
                      . subst hxy; exact False.elim (hnp (OrderedABP.HasPath.refl x))
                      . simp [hxy]
                  | succ s ihs =>
                      intro x y hnp
                      simp only [OrderedABP.evalSteps, OrderedABP.evalStepsFilt, ite_true]
                      apply list_sum_map_eq_zero
                      intro e' he'
                      by_cases hs' : e'.src = x
                      . have hsub0 := ihs e'.dst y (fun hp' =>
                          hnp (OrderedABP.HasPath.step e' he' hs' rfl hp'))
                        simp only [OrderedABP.evalSteps] at hsub0
                        simp [hs', hsub0]
                      . simp [hs']
                exact hno t e.dst v hdst_path
              simp only [OrderedABP.evalSteps] at hz
              simp [hsrc, hz, dependsOnlyOn_zero]
          . simp [hsrc, dependsOnlyOn_zero]

/-- Direct last-prefix-edge cut rank bound (without homogenization): for ANY `pi`-OABP `A` and
any specialization `phi = MvPolynomial.aeval assign` preserving left/right bipartition sides,
`rank (partialDerivMat part' (phi A.evalPoly)) <= min (|E_P| + 1) A.numVerts`. -/
theorem cut_decomp_rank_le_after_eval {F : Type*} [Field F] {n n' m1 m2 : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hord : A.IsPiOrdered pi)
    (cut : Nat) (part' : Equiv (Fin n') (Sum (Fin m1) (Fin m2)))
    (assign : Fin n -> MvPolynomial (Fin n') F)
    (hassignL : forall v : Fin n, (pi v).val < cut ->
      DependsOnlyOn (fun w => (part' w).isLeft = true) (assign v))
    (hassignR : forall v : Fin n, cut <= (pi v).val ->
      DependsOnlyOn (fun w => (part' w).isRight = true) (assign v)) :
    let phi := MvPolynomial.aeval (R := F) assign
    let isP : Fin n -> Bool := fun v => decide ((pi v).val < cut)
    (partialDerivMat part' (phi A.evalPoly)).rank <=
      (A.edges.filter (isPEdge isP)).length + 1 /\
    (partialDerivMat part' (phi A.evalPoly)).rank <= A.numVerts := by
  intro phi isP
  let qNoP : ABPEdge F n A.numVerts -> Bool := fun e => !(isPEdge isP e)
  have hphiL : forall p, DependsOnlyOn (fun v => (pi v).val < cut) p ->
      DependsOnlyOn (fun w => (part' w).isLeft = true) (phi p) :=
    fun p hp => aeval_dependsOnlyOn assign hassignL hp
  have hphiR : forall p, DependsOnlyOn (fun v => isP v = false) p ->
      DependsOnlyOn (fun w => (part' w).isRight = true) (phi p) :=
    fun p hp => aeval_dependsOnlyOn assign (fun v hv => by
      simp only [isP, decide_eq_false_iff_not] at hv
      exact hassignR v (Nat.le_of_not_lt hv)) hp
  have hnoP_dep : forall u : Fin A.numVerts,
      DependsOnlyOn (fun w => (part' w).isRight = true) (phi (A.evalSubFilt qNoP u A.sink)) := by
    intro u
    apply hphiR
    simp only [OrderedABP.evalSubFilt, A.level_sink, A.level_le u, ite_true]
    exact A.evalStepsFilt_noP_dependsOnlyOn isP _ u A.sink
  have hnoP_rank : forall u : Fin A.numVerts,
      (partialDerivMat part' (phi (A.evalSubFilt qNoP u A.sink))).rank <= 1 := by
    intro u
    rw [<- one_mul (phi (A.evalSubFilt qNoP u A.sink))]
    exact rank_partialDerivMat_mul_separable_le_one part' (dependsOnlyOn_one _) (hnoP_dep u)
  have hterm_depL : forall e : ABPEdge F n A.numVerts, Membership.mem A.edges e ->
      isPEdge isP e = true ->
      DependsOnlyOn (fun w => (part' w).isLeft = true)
        (phi (A.evalSub A.src e.src * e.label.toPoly)) := by
    intro e he hpe
    apply hphiL
    apply dependsOnlyOn_mul
    . simp only [OrderedABP.evalSub, OrderedABP.evalSubFilt, A.level_src, Nat.zero_le,
        ite_true, Nat.sub_zero]
      exact A.evalSteps_dependsOnlyOn_P_of_reach_P pi hord cut e he hpe _ A.src e.src
        (OrderedABP.HasPath.refl e.src)
    . cases hl : e.label with
      | const _ => simp [isPEdge, hl] at hpe
      | var i => simp only [isPEdge, hl, isP, decide_eq_true_eq] at hpe; exact dependsOnlyOn_X hpe
  have hdecomp : A.evalPoly =
      A.evalSubFilt qNoP A.src A.sink +
      (A.edges.map (fun e =>
        if isPEdge isP e then
          (A.evalSub A.src e.src * e.label.toPoly) * A.evalSubFilt qNoP e.dst A.sink
        else 0)).sum := by
    rw [A.evalPoly_eq_evalSub, OrderedABP.evalSub,
      A.evalSubFilt_last_split (fun _ => true) qNoP (fun _ _ => rfl) A.sink]
    congr 1
    apply list_sum_map_congr
    intro e _
    simp [qNoP, OrderedABP.evalSub]
  rw [hdecomp, map_add, map_list_sum, List.map_map, partialDerivMat_add]
  simp only [Function.comp_def]
  have hmat_sum : forall l : List (ABPEdge F n A.numVerts),
      partialDerivMat part' (l.map (fun e => phi
        (if isPEdge isP e then (A.evalSub A.src e.src * e.label.toPoly) * A.evalSubFilt qNoP e.dst A.sink
          else 0))).sum =
      (l.map (fun e => partialDerivMat part' (phi
        (if isPEdge isP e then (A.evalSub A.src e.src * e.label.toPoly) * A.evalSubFilt qNoP e.dst A.sink
          else 0)))).sum := by
    intro l
    induction l with
    | nil => simp [partialDerivMat_zero]
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, partialDerivMat_add, ih]
  constructor
  . apply Nat.le_trans (matrix_rank_add_le _ _)
    rw [Nat.add_comm]
    apply Nat.add_le_add _ (hnoP_rank A.src)
    rw [hmat_sum A.edges]
    apply Nat.le_trans (matrix_rank_list_sum_le A.edges _)
    have hle : forall l : List (ABPEdge F n A.numVerts),
        (forall e, Membership.mem l e -> Membership.mem A.edges e) ->
        (l.map (fun e => (partialDerivMat part' (phi
          (if isPEdge isP e then
            (A.evalSub A.src e.src * e.label.toPoly) * A.evalSubFilt qNoP e.dst A.sink
          else 0))).rank)).sum <= (l.filter (isPEdge isP)).length := by
      intro l hl
      induction l with
      | nil => exact Nat.le_refl 0
      | cons e tl ihl =>
          have he := hl e (List.mem_cons_self ..)
          have htl := ihl (fun x hx => hl x (List.mem_cons_of_mem e hx))
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases hpe : isPEdge isP e
          . simp only [Bool.false_eq_true, ite_false, map_zero, partialDerivMat_zero,
              Matrix.rank_zero, Nat.zero_add]; exact htl
          . simp only [ite_true, List.length_cons]
            rw [map_mul]
            have hr1 := rank_partialDerivMat_mul_separable_le_one part' (hterm_depL e he hpe)
              (hnoP_dep e.dst)
            omega
    exact hle A.edges (fun _ h => h)
  . have hgroup : (A.edges.map (fun e => phi
        (if isPEdge isP e then
          (A.evalSub A.src e.src * e.label.toPoly) * A.evalSubFilt qNoP e.dst A.sink
        else 0))).sum =
      Finset.sum (Finset.univ.erase A.src) (fun v : Fin A.numVerts =>
        (A.edges.map (fun e =>
          if isPEdge isP e then
            if e.dst = v then phi (A.evalSub A.src e.src * e.label.toPoly) else 0
          else 0)).sum * phi (A.evalSubFilt qNoP v A.sink)) := by
      trans Finset.sum (Finset.univ.erase A.src) (fun v : Fin A.numVerts =>
          (A.edges.map (fun e =>
            if isPEdge isP e then
              if e.dst = v then
                phi (A.evalSub A.src e.src * e.label.toPoly) * phi (A.evalSubFilt qNoP v A.sink)
              else 0
            else 0)).sum)
      . rw [finset_sum_list_sum_map]
        apply list_sum_map_congr
        intro e he
        by_cases hpe : isPEdge isP e = true
        . have hne_src : Ne e.dst A.src := fun hsrc_eq => by
            have hlay := A.edge_layered e he; rw [hsrc_eq, A.level_src] at hlay; omega
          simp only [hpe, ite_true, map_mul]
          symm
          rw [Finset.sum_eq_single e.dst]
          . simp
          . intro v _ hv; have hne : Ne e.dst v := fun h => hv h.symm; simp [hne]
          . intro hnot
            exact False.elim (hnot (Finset.mem_erase.mpr (And.intro hne_src (Finset.mem_univ _))))
        . simp only [hpe]
          symm; exact Finset.sum_eq_zero (fun _ _ => rfl)
      . apply Finset.sum_congr rfl
        intro v _
        rw [list_sum_map_mul]
        apply list_sum_map_congr
        intro e _
        by_cases hpe : isPEdge isP e = true
        . by_cases hdv : e.dst = v <;> simp [hpe, hdv]
        . simp [hpe]
    have hmat_finset : forall (s : Finset (Fin A.numVerts)) (g : Fin A.numVerts -> MvPolynomial (Fin n') F),
        partialDerivMat part' (Finset.sum s g) = Finset.sum s (fun v => partialDerivMat part' (g v)) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [partialDerivMat_zero]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, partialDerivMat_add, ih]
    rw [hgroup, hmat_finset]
    apply Nat.le_trans (matrix_rank_add_le _ _)
    apply Nat.le_trans (Nat.add_le_add (hnoP_rank A.src) (matrix_rank_finset_sum_le _ _))
    have hsum_le : Finset.sum (Finset.univ.erase A.src) (fun v : Fin A.numVerts =>
        (partialDerivMat part'
          ((A.edges.map (fun e =>
            if isPEdge isP e then
              if e.dst = v then phi (A.evalSub A.src e.src * e.label.toPoly) else 0
            else 0)).sum * phi (A.evalSubFilt qNoP v A.sink))).rank) <=
        (Finset.univ.erase A.src).card := by
      calc Finset.sum (Finset.univ.erase A.src) _
          <= Finset.sum (Finset.univ.erase A.src) (fun _ => 1) := by
            apply Finset.sum_le_sum
            intro v _
            apply rank_partialDerivMat_mul_separable_le_one part' _ (hnoP_dep v)
            apply dependsOnlyOn_list_sum_map
            intro e he
            by_cases hpe : isPEdge isP e = true
            . by_cases hdv : e.dst = v
              . simp only [hpe, hdv, ite_true]; exact hterm_depL e he hpe
              . simp [hpe, hdv, dependsOnlyOn_zero]
            . simp [hpe, dependsOnlyOn_zero]
        _ = (Finset.univ.erase A.src).card := by simp
    have hcard : (Finset.univ.erase A.src).card + 1 = A.numVerts := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ A.src), Finset.card_univ, Fintype.card_fin]
      have hpos : 1 <= A.numVerts := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) A.src.isLt)
      omega
    omega

/-- Unspecialized cut rank bound: `rank (partialDerivMat part A.evalPoly) <= min (|E_P| + 1) A.numVerts`. -/
theorem cut_decomp_rank_le {F : Type*} [Field F] {n m1 m2 : Nat}
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hord : A.IsPiOrdered pi)
    (cut : Nat) (part : Equiv (Fin n) (Sum (Fin m1) (Fin m2)))
    (hpartL : forall v : Fin n, (pi v).val < cut -> (part v).isLeft = true)
    (hpartR : forall v : Fin n, cut <= (pi v).val -> (part v).isRight = true) :
    let isP : Fin n -> Bool := fun v => decide ((pi v).val < cut)
    (partialDerivMat part A.evalPoly).rank <= (A.edges.filter (isPEdge isP)).length + 1 /\
    (partialDerivMat part A.evalPoly).rank <= A.numVerts := by
  have hid_all : forall p : MvPolynomial (Fin n) F,
      MvPolynomial.aeval (R := F) (fun v : Fin n => MvPolynomial.X v) p = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp [MvPolynomial.algebraMap_eq]
    | add p q ihp ihq => simp [map_add, ihp, ihq]
    | mul_X p i ihp => simp [map_mul, MvPolynomial.aeval_X, ihp]
  have hid := hid_all A.evalPoly
  have h := cut_decomp_rank_le_after_eval A pi hord cut part (fun v => MvPolynomial.X v)
    (fun v hlt => dependsOnlyOn_X (hpartL v hlt)) (fun v hge => dependsOnlyOn_X (hpartR v hge))
  simp only [hid] at h
  exact h

end DecompositionsAndCutBounds

end PNP.JansenQS10OABPCore
