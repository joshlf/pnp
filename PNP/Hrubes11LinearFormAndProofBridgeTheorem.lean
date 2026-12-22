/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import PNP.Hrubes11QuadraticCommComplexityTheorem
import PNP.HWYNCStructureAndTensorDecompCore

/-!
# Linear-Form Upper Bound, `C_n`/`ID_n` Reduction, Circuit Stability, and Proof Complexity Bridges

This module completes the formalization of Pavel Hrubes, *"How much commutativity is needed to
prove polynomial identities?"* (ECCC Report No. 88, 2011, `TR11-088`, Sections 3-4), anchored on
`PNP.Hrubes11CommutatorIdealCore`, `PNP.Hrubes11QuadraticCommComplexityTheorem`,
`PNP.Nisan91NonCommABPCore`, and `PNP.HWYNCStructureAndTensorDecompCore`.

## Main Results

1. **Linear-Form Tensor-Rank Obstacle (`Section 1`, Proposition 4):**
   - Defines products of linear forms `linProd` and coordinate-slot word permutations `permPoly`.
   - Proves `sum_permPoly_eq_zero_of_ncToMvPoly_eq_zero` over every commutative ring (handling
     repeated variables cleanly via stabilizer cosets) and `linProd_sub_perm_mem_ideal` via
     `List.Perm` induction.
   - Proves `proposition4_linear_form_decomp`: whenever `(Nat.factorial d : F) != 0`, any
     abelianization-zero sum of `m` products of `d` homogeneous linear forms satisfies
     `commComplexity f <= d.choose 2 * m`, together with the characteristic-zero and degree-3
     tensor-rank corollaries.
2. **Degree-4 Candidate `C_n` and `ID_n` Reduction (`Section 2`, Proposition 5):**
   - Defines `polyFn`, `polyCn`, `polyIDn`, and the homogeneous degree-2 ideal complexity
     `idDegTwoComplexity F n` (`S(n)`).
   - Proves `homogPart_three_ncComm` and `degThree_commIdeal_subset_degTwoIdeal` (explicit
     factor-of-3 homogeneous degree-2 generator reduction).
   - Combines `lemma2_witness_zComb` with the degree-3 reduction to prove
     `proposition5_id_le_nine_mul_cn_add_one : idDegTwoComplexity F n <= 9 * commComplexity (polyCn F n) + 1`,
     the guarded homogeneous bound `idDegTwoComplexity F n <= 10 * commComplexity (polyCn F n)`
     for `2 <= n`, and the exact `n = 1` boundary refutation (`polyCn F 1 = 0`, `Q(C_1) = 0`,
     `S(1) = 1`).
3. **Non-Commutative Circuit Multiplication-Order Stability (`Section 3`, Section 3 p. 10):**
   - Anchored on `PNP.HWYNCStructureAndTensorDecompCore.NCCircuit`, defines
     `SameCommCircuitStructure` capturing circuits differing only by operand order at addition and
     multiplication gates.
   - Proves `ncCircuit_mulOrder_commComplexity_stability`:
     `commComplexity C1.evalOut <= commComplexity C2.evalOut + C1.size` and
     `Int.natAbs ((commComplexity C1.evalOut : Int) - commComplexity C2.evalOut) <= C1.size`.
4. **Proof Complexity Bridges (`Section 4`, Observations 1-2 and `GF(2)` Identity (4)):**
   - Formalizes syntactic arithmetic Frege (`ArithFregeProof` over `NCFormula`) and shared-DAG
     arithmetic circuit Frege (`ArithCircuitFregeProof` over `NCCircuit`), proving Observation 1
     (`commComplexity <= pi.commSteps <= pi.length`).
   - Over `ZMod 2`, proves Identity (4) (`boolAx (g + h) = boolAx g + boolAx h + ncComm g h`),
     the Boolean tautology ideal characterizations, `boolCommComplexity_le_choose_two`,
     `boolIdealComplexity_le_three_mul_add_n` (`R(f) <= 3 * Q*(f) + n`), and
     `boolIdealComplexity_le_choose_two_add_n` (`R(f) <= n.choose 2 + n`).
   - Proves `m2_gf2_non_membership_witness` via a `2 x 2` matrix representation over `ZMod 2`:
     `(x_0 + x_1)^2 + (x_0 + x_1)` does not lie in `I(x_0^2 + x_0, x_1^2 + x_1)` and has
     `boolCommComplexity = 1` and `boolIdealComplexity = 1`.
   - Formalizes `GF(2)` circuit Extended Frege (`GF2ExtFregeProof`) and proves Observation 2:
     `boolIdealComplexity C.evalOut <= 3 * pi.length` and `boolCommComplexity C.evalOut <= C.size`.
-/

set_option autoImplicit false

namespace PNP.Hrubes11LinearFormAndProofBridgeTheorem

open PNP.Nisan91NonCommABPCore
open PNP.Hrubes11CommutatorIdealCore
open PNP.Hrubes11QuadraticCommComplexityTheorem

/-! ## Section 1: Linear-Form Products and Proposition 4 -/

section Proposition4

/-- Helper: homogeneity of a negation. -/
theorem isHomogNCPoly_neg {F : Type*} [Ring F] {n d : Nat} {f : NCPoly F n}
    (hf : IsHomogNCPoly d f) : IsHomogNCPoly d (-f) := by
  intro w hw
  rw [ncCoeff_neg] at hw
  exact hf w (fun h0 => hw (by rw [h0, neg_zero]))

/-- Helper: homogeneity of a difference. -/
theorem isHomogNCPoly_sub {F : Type*} [Ring F] {n d : Nat} {f g : NCPoly F n}
    (hf : IsHomogNCPoly d f) (hg : IsHomogNCPoly d g) : IsHomogNCPoly d (f - g) := by
  rw [sub_eq_add_neg]
  exact isHomogNCPoly_add hf (isHomogNCPoly_neg hg)

/-- Helper: homogeneity of a product of homogeneous polynomials. -/
theorem isHomogNCPoly_mul {F : Type*} [Semiring F] {n d1 d2 : Nat} {f g : NCPoly F n}
    (hf : IsHomogNCPoly d1 f) (hg : IsHomogNCPoly d2 g) : IsHomogNCPoly (d1 + d2) (f * g) := by
  intro w hw
  rw [ncCoeff_mul] at hw
  have hex : exists k : Fin (w.length + 1),
      Ne (ncCoeff (w.take k.val) f * ncCoeff (w.drop k.val) g) 0 := by
    by_cases h : exists k : Fin (w.length + 1),
        Ne (ncCoeff (w.take k.val) f * ncCoeff (w.drop k.val) g) 0
    . exact h
    . exfalso
      apply hw
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : ncCoeff (w.take k.val) f * ncCoeff (w.drop k.val) g = 0
      . exact hk
      . exact False.elim (h (Exists.intro k hk))
  cases hex with
  | intro k hk =>
      have hf' : Ne (ncCoeff (w.take k.val) f) 0 := fun h0 => hk (by rw [h0, zero_mul])
      have hg' : Ne (ncCoeff (w.drop k.val) g) 0 := fun h0 => hk (by rw [h0, mul_zero])
      have hl1 : (w.take k.val).length = d1 := hf (w.take k.val) hf'
      have hl2 : (w.drop k.val).length = d2 := hg (w.drop k.val) hg'
      have htot : w.length = (w.take k.val).length + (w.drop k.val).length := by
        rw [<- List.length_append, List.take_append_drop]
      rw [htot, hl1, hl2]

/-- Helper: homogeneity of a commutator of homogeneous polynomials. -/
theorem isHomogNCPoly_ncComm {F : Type*} [Ring F] {n d1 d2 : Nat} {f g : NCPoly F n}
    (hf : IsHomogNCPoly d1 f) (hg : IsHomogNCPoly d2 g) :
    IsHomogNCPoly (d1 + d2) (ncComm f g) := by
  rw [ncComm]
  have h2 : IsHomogNCPoly (d1 + d2) (g * f) := by
    rw [Nat.add_comm]
    exact isHomogNCPoly_mul hg hf
  exact isHomogNCPoly_sub (isHomogNCPoly_mul hf hg) h2

/-- Helper: `ncVar F i` is homogeneous of degree `1`. -/
theorem isHomogNCPoly_ncVar {F : Type*} [Semiring F] {n : Nat} (i : Fin n) :
    IsHomogNCPoly 1 (ncVar F i) :=
  isHomogNCPoly_ncMonomial [i] (1 : F)

/-- Helper: `1 : NCPoly F n` is homogeneous of degree `0`. -/
theorem isHomogNCPoly_one {F : Type*} [Semiring F] {n : Nat} :
    IsHomogNCPoly 0 (1 : NCPoly F n) := by
  rw [<- ncConst_one]
  exact isHomogNCPoly_ncMonomial [] (1 : F)

/-- Product `g 0 * g 1 * ... * g (d - 1)` of an indexed tuple of polynomials. -/
noncomputable def linProd {F : Type*} [Semiring F] {n d : Nat}
    (g : Fin d -> NCPoly F n) : NCPoly F n :=
  (List.ofFn g).prod

/-- `linProd` of `0` factors is `1`. -/
theorem linProd_zero {F : Type*} [Semiring F] {n : Nat}
    (g : Fin 0 -> NCPoly F n) : linProd g = 1 := by
  simp [linProd]

/-- Recursive unfolding of `linProd` on `d + 1` factors. -/
theorem linProd_succ {F : Type*} [Semiring F] {n d : Nat}
    (g : Fin (d + 1) -> NCPoly F n) :
    linProd g = g (Fin.mk 0 (Nat.zero_lt_succ d)) * linProd (fun j : Fin d => g j.succ) := by
  unfold linProd
  rw [List.ofFn_succ, List.prod_cons]
  rfl

/-- A product of `d` homogeneous linear forms is homogeneous of degree `d`. -/
theorem linProd_isHomog {F : Type*} [Semiring F] {n : Nat} :
    forall (d : Nat) (g : Fin d -> NCPoly F n),
      (forall j : Fin d, IsHomogNCPoly 1 (g j)) -> IsHomogNCPoly d (linProd g)
  | 0, g, _ => by
      rw [linProd_zero]
      exact isHomogNCPoly_one
  | d + 1, g, hg => by
      rw [linProd_succ]
      have hrest : IsHomogNCPoly d (linProd (fun j : Fin d => g j.succ)) :=
        linProd_isHomog d (fun j => g j.succ) (fun j => hg j.succ)
      have hmul : IsHomogNCPoly (1 + d)
          (g (Fin.mk 0 (Nat.zero_lt_succ d)) * linProd (fun j : Fin d => g j.succ)) :=
        isHomogNCPoly_mul (hg (Fin.mk 0 (Nat.zero_lt_succ d))) hrest
      rw [Nat.add_comm] at hmul
      exact hmul

/-- Coefficient of a length-`d` word in a product of `d` homogeneous linear forms equals the
product of the factor coefficients along the word. -/
theorem ncCoeff_linProd {F : Type*} [CommSemiring F] {n : Nat} :
    forall (d : Nat) (g : Fin d -> NCPoly F n),
      (forall j : Fin d, IsHomogNCPoly 1 (g j)) ->
      forall w : Fin d -> Fin n,
        ncCoeff (List.ofFn w) (linProd g) =
          Finset.prod Finset.univ (fun j : Fin d => ncCoeff [w j] (g j))
  | 0, g, _, w => by
      rw [linProd_zero, <- ncConst_one, List.ofFn_zero, ncCoeff_ncConst]
      simp
  | d + 1, g, hg, w => by
      rw [linProd_succ, ncCoeff_mul, Fin.prod_univ_succ]
      have hlen : (List.ofFn w).length = d + 1 := List.length_ofFn
      have h1lt : 1 < (List.ofFn w).length + 1 := by omega
      rw [Finset.sum_eq_single (Fin.mk 1 h1lt)]
      . have htake : (List.ofFn w).take 1 = [w (Fin.mk 0 (Nat.zero_lt_succ d))] := by
          rw [List.ofFn_succ]
          rfl
        have hdrop : (List.ofFn w).drop 1 = List.ofFn (fun j : Fin d => w j.succ) := by
          rw [List.ofFn_succ]
          rfl
        rw [htake, hdrop, ncCoeff_linProd d (fun j => g j.succ) (fun j => hg j.succ)]
        rfl
      . intro k _ hk
        have hkval : Ne k.val 1 := fun h => hk (Fin.ext h)
        have hle : k.val <= (List.ofFn w).length := Nat.lt_succ_iff.mp k.isLt
        have hlen_take : Ne ((List.ofFn w).take k.val).length 1 := by
          rw [List.length_take]
          omega
        have hcz : ncCoeff ((List.ofFn w).take k.val) (g (Fin.mk 0 (Nat.zero_lt_succ d))) = 0 := by
          by_cases h0 : ncCoeff ((List.ofFn w).take k.val) (g (Fin.mk 0 (Nat.zero_lt_succ d))) = 0
          . exact h0
          . exact False.elim (hlen_take (hg (Fin.mk 0 (Nat.zero_lt_succ d)) _ h0))
        rw [hcz, zero_mul]
      . intro hmem
        exact False.elim (hmem (Finset.mem_univ _))

/-- Coordinate-slot permutation `f^sigma` acting on the degree-`d` component of `f`:
each length-`d` word `w` with coefficient `c` is mapped to the permuted word `j |-> w (sigma j)`
with coefficient `c`. -/
noncomputable def permPoly {F : Type*} [Semiring F] {n : Nat}
    (d : Nat) (sigma : Equiv.Perm (Fin d)) (f : NCPoly F n) : NCPoly F n :=
  Finset.sum (Finset.univ : Finset (Fin d -> Fin n)) (fun w =>
    ncMonomial (List.ofFn (fun j : Fin d => w (sigma j))) (ncCoeff (List.ofFn w) f))

/-- `permPoly d sigma f` is always homogeneous of degree `d`. -/
theorem permPoly_isHomog {F : Type*} [Semiring F] {n : Nat}
    (d : Nat) (sigma : Equiv.Perm (Fin d)) (f : NCPoly F n) :
    IsHomogNCPoly d (permPoly d sigma f) := by
  unfold permPoly
  apply isHomogNCPoly_sum
  intro w _
  have hlen : (List.ofFn (fun j : Fin d => w (sigma j))).length = d := List.length_ofFn
  intro u hu
  rw [<- hlen]
  exact isHomogNCPoly_ncMonomial _ _ u hu

/-- Word coefficient of `permPoly d sigma f` at any length-`d` word `List.ofFn u`. -/
theorem ncCoeff_permPoly_ofFn {F : Type*} [Semiring F] {n : Nat}
    (d : Nat) (sigma : Equiv.Perm (Fin d)) (f : NCPoly F n) (u : Fin d -> Fin n) :
    ncCoeff (List.ofFn u) (permPoly d sigma f) =
      ncCoeff (List.ofFn (fun j : Fin d => u (sigma.symm j))) f := by
  unfold permPoly
  rw [ncCoeff_sum]
  rw [Finset.sum_eq_single (fun j : Fin d => u (sigma.symm j))]
  . have hfun : (fun j : Fin d => u (sigma.symm (sigma j))) = u := by
      funext j
      simp
    rw [hfun, ncCoeff_ncMonomial]
    simp
  . intro w _ hw
    rw [ncCoeff_ncMonomial]
    have hne : Ne (List.ofFn (fun j : Fin d => w (sigma j))) (List.ofFn u) := by
      intro heq
      apply hw
      have hfun := List.ofFn_injective heq
      funext j
      have hj := congrFun hfun (sigma.symm j)
      simpa using hj
    simp only [hne, ite_false]
  . intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- `permPoly d sigma` vanishes on `0`. -/
theorem permPoly_zero {F : Type*} [Semiring F] {n : Nat}
    (d : Nat) (sigma : Equiv.Perm (Fin d)) :
    permPoly d sigma (0 : NCPoly F n) = 0 := by
  unfold permPoly
  apply Finset.sum_eq_zero
  intro w _
  simp [ncMonomial]

/-- `permPoly d sigma` is additive. -/
theorem permPoly_add {F : Type*} [Semiring F] {n : Nat}
    (d : Nat) (sigma : Equiv.Perm (Fin d)) (f g : NCPoly F n) :
    permPoly d sigma (f + g) = permPoly d sigma f + permPoly d sigma g := by
  apply eq_of_isHomog_of_ncCoeff_ofFn
    (permPoly_isHomog d sigma (f + g))
    (isHomogNCPoly_add (permPoly_isHomog d sigma f) (permPoly_isHomog d sigma g))
  intro u
  rw [ncCoeff_add, ncCoeff_permPoly_ofFn, ncCoeff_permPoly_ofFn, ncCoeff_permPoly_ofFn, ncCoeff_add]

/-- `permPoly d sigma` commutes with finite sums. -/
theorem permPoly_sum {F : Type*} [Semiring F] {n : Nat} {Alpha : Type*}
    (d : Nat) (sigma : Equiv.Perm (Fin d)) (s : Finset Alpha) (g : Alpha -> NCPoly F n) :
    permPoly d sigma (Finset.sum s g) = Finset.sum s (fun i => permPoly d sigma (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty, Finset.sum_empty, permPoly_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, permPoly_add, ih]

/-- Permuting a product of `d` homogeneous linear forms permutes the factors in order:
`permPoly d sigma (linProd g) = linProd (fun j => g (sigma j))`. -/
theorem permPoly_linProd {F : Type*} [CommSemiring F] {n d : Nat}
    (sigma : Equiv.Perm (Fin d)) (g : Fin d -> NCPoly F n)
    (hg : forall j : Fin d, IsHomogNCPoly 1 (g j)) :
    permPoly d sigma (linProd g) = linProd (fun j : Fin d => g (sigma j)) := by
  apply eq_of_isHomog_of_ncCoeff_ofFn
    (permPoly_isHomog d sigma (linProd g))
    (linProd_isHomog d (fun j => g (sigma j)) (fun j => hg (sigma j)))
  intro u
  rw [ncCoeff_permPoly_ofFn, ncCoeff_linProd d g hg,
    ncCoeff_linProd d (fun j => g (sigma j)) (fun j => hg (sigma j))]
  have hcomp := Equiv.prod_comp sigma (fun j : Fin d => ncCoeff [u (sigma.symm j)] (g j))
  simpa using hcomp.symm

/-- Count of an element `a` in `List.ofFn v` equals the cardinality of the fiber `{j | v j = a}`. -/
private theorem list_ofFn_count_eq_card_filter {n : Nat} :
    forall (d : Nat) (v : Fin d -> Fin n) (a : Fin n),
      (List.ofFn v).count a = (Finset.univ.filter (fun j : Fin d => v j = a)).card
  | 0, v, a => by
      simp
  | d + 1, v, a => by
      rw [List.ofFn_succ, List.count_cons,
        list_ofFn_count_eq_card_filter d (fun j : Fin d => v j.succ) a]
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      by_cases h : v 0 = a
      . have hbeq : (v 0 == a) = true := beq_iff_eq.mpr h
        rw [hbeq]
        simp only [h, ite_true]
        omega
      . have hbeq : (v 0 == a) = false := beq_false_of_ne h
        rw [hbeq]
        simp only [h, ite_false, Bool.false_eq_true]
        omega

/-- Two length-`d` words are list permutations iff one arises from the other by a permutation
`sigma : Equiv.Perm (Fin d)` of coordinate indices. -/
private theorem exists_perm_comp_eq_of_list_perm {n d : Nat} {u v : Fin d -> Fin n}
    (hperm : List.Perm (List.ofFn v) (List.ofFn u)) :
    exists sigma : Equiv.Perm (Fin d), (fun j : Fin d => u (sigma j)) = v := by
  have hcard : forall a : Fin n,
      Fintype.card {j : Fin d // v j = a} = Fintype.card {j : Fin d // u j = a} := by
    intro a
    rw [Fintype.card_subtype, Fintype.card_subtype,
      <- list_ofFn_count_eq_card_filter d v a,
      <- list_ofFn_count_eq_card_filter d u a]
    exact hperm.count_eq a
  let e : forall a : Fin n, Equiv {j : Fin d // v j = a} {j : Fin d // u j = a} :=
    fun a => Fintype.equivOfCardEq (hcard a)
  let sigma : Equiv.Perm (Fin d) :=
    (Equiv.sigmaFiberEquiv v).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv u))
  refine Exists.intro sigma ?_
  funext j
  exact (e (v j) (Subtype.mk j rfl)).property

/-- Every coordinate permutation `sigma : Equiv.Perm (Fin d)` preserves word-count multiplicity, so
`List.ofFn (fun j => u (sigma j))` is a permutation of `List.ofFn u`. -/
private theorem list_ofFn_comp_perm {n d : Nat} (u : Fin d -> Fin n)
    (sigma : Equiv.Perm (Fin d)) :
    List.Perm (List.ofFn (fun j : Fin d => u (sigma j))) (List.ofFn u) := by
  rw [List.perm_iff_count]
  intro a
  rw [list_ofFn_count_eq_card_filter, list_ofFn_count_eq_card_filter,
    Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp sigma (fun j : Fin d => if u j = a then 1 else 0)

/-- The stabilizer fiber `{sigma | u o sigma = v}` has the same cardinality for every `v` in the
permutation orbit of `u`. -/
private theorem card_perm_orbit_fiber {n d : Nat} (u v : Fin d -> Fin n)
    (tau0 : Equiv.Perm (Fin d)) (htau0 : (fun j : Fin d => u (tau0 j)) = v) :
    (Finset.univ.filter (fun sigma : Equiv.Perm (Fin d) => (fun j => u (sigma j)) = v)).card =
      (Finset.univ.filter (fun rho : Equiv.Perm (Fin d) => (fun j => u (rho j)) = u)).card := by
  apply Finset.card_bij (fun sigma _ => sigma * tau0.symm)
  . intro sigma hsigma
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsigma
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    funext j
    have h1 : u (sigma (tau0.symm j)) = v (tau0.symm j) := congrFun hsigma (tau0.symm j)
    have h2 : u (tau0 (tau0.symm j)) = v (tau0.symm j) := congrFun htau0 (tau0.symm j)
    change u (sigma (tau0.symm j)) = u j
    rw [h1, <- h2]
    simp
  . intro s1 _ s2 _ heq
    have := congrArg (fun x => x * tau0) heq
    have hinv : tau0.symm * tau0 = 1 := by
      ext x
      simp
    simpa [mul_assoc, hinv] using this
  . intro rho hrho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hrho
    refine Exists.intro (rho * tau0) ?_
    refine Exists.intro ?_ ?_
    . simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      funext j
      change u (rho (tau0 j)) = v j
      have h1 : u (rho (tau0 j)) = u (tau0 j) := congrFun hrho (tau0 j)
      rw [h1]
      exact congrFun htau0 j
    . have hinv : tau0 * tau0.symm = 1 := by
        ext x
        simp
      simp [mul_assoc, hinv]

/-- Sum of `permPoly d sigma f` over all permutations `sigma : Equiv.Perm (Fin d)` vanishes
whenever `f` is homogeneous of degree `d` and `ncToMvPoly f = 0`. -/
theorem sum_permPoly_eq_zero_of_ncToMvPoly_eq_zero {F : Type*} [CommRing F] {n d : Nat}
    {f : NCPoly F n} (hhom : IsHomogNCPoly d f) (hcomm : ncToMvPoly f = 0) :
    Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin d))) (fun sigma => permPoly d sigma f) = 0 := by
  classical
  have hsum_hom : IsHomogNCPoly d
      (Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin d))) (fun sigma => permPoly d sigma f)) :=
    isHomogNCPoly_sum Finset.univ _ (fun sigma _ => permPoly_isHomog d sigma f)
  apply eq_of_isHomog_of_ncCoeff_ofFn hsum_hom (isHomogNCPoly_zero d)
  intro u
  rw [ncCoeff_zero, ncCoeff_sum]
  have hsimp :
      Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin d)))
          (fun sigma => ncCoeff (List.ofFn u) (permPoly d sigma f)) =
        Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin d)))
          (fun sigma => ncCoeff (List.ofFn (fun j : Fin d => u (sigma j))) f) := by
    have h1 :
        Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin d)))
            (fun sigma => ncCoeff (List.ofFn u) (permPoly d sigma f)) =
          Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin d)))
            (fun sigma => ncCoeff (List.ofFn (fun j : Fin d => u (sigma.symm j))) f) := by
      apply Finset.sum_congr rfl
      intro sigma _
      exact ncCoeff_permPoly_ofFn d sigma f u
    rw [h1]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin d)))
      (fun sigma : Equiv.Perm (Fin d) => ncCoeff (List.ofFn (fun j : Fin d => u (sigma j))) f)
  rw [hsimp]
  let orbit : Finset (Fin d -> Fin n) :=
    Finset.univ.filter (fun v : Fin d -> Fin n => wordToExp (List.ofFn v) = wordToExp (List.ofFn u))
  let stabCard : Nat :=
    (Finset.univ.filter (fun rho : Equiv.Perm (Fin d) => (fun j : Fin d => u (rho j)) = u)).card
  have hmaps : forall sigma : Equiv.Perm (Fin d),
      Membership.mem (Finset.univ : Finset (Equiv.Perm (Fin d))) sigma ->
      Membership.mem orbit (fun j : Fin d => u (sigma j)) := by
    intro sigma _
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (wordToExp_eq_iff_perm _ _).mpr (list_ofFn_comp_perm u sigma)
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun sigma : Equiv.Perm (Fin d) => ncCoeff (List.ofFn (fun j : Fin d => u (sigma j))) f)
  rw [<- hfib]
  have hinner :
      Finset.sum orbit (fun v =>
        Finset.sum (Finset.univ.filter (fun sigma : Equiv.Perm (Fin d) =>
          (fun j : Fin d => u (sigma j)) = v))
          (fun sigma => ncCoeff (List.ofFn (fun j : Fin d => u (sigma j))) f)) =
      (stabCard : F) * Finset.sum orbit (fun v => ncCoeff (List.ofFn v) f) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hperm : List.Perm (List.ofFn v) (List.ofFn u) := (wordToExp_eq_iff_perm _ _).mp hv
    cases exists_perm_comp_eq_of_list_perm hperm with
    | intro tau0 htau0 =>
        have hconst :
            Finset.sum (Finset.univ.filter (fun sigma : Equiv.Perm (Fin d) =>
              (fun j : Fin d => u (sigma j)) = v))
              (fun sigma => ncCoeff (List.ofFn (fun j : Fin d => u (sigma j))) f) =
            Finset.sum (Finset.univ.filter (fun sigma : Equiv.Perm (Fin d) =>
              (fun j : Fin d => u (sigma j)) = v))
              (fun _ => ncCoeff (List.ofFn v) f) := by
          apply Finset.sum_congr rfl
          intro sigma hsigma
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsigma
          rw [hsigma]
        rw [hconst, Finset.sum_const, nsmul_eq_mul, card_perm_orbit_fiber u v tau0 htau0]
  rw [hinner]
  have horbit_zero : Finset.sum orbit (fun v => ncCoeff (List.ofFn v) f) = 0 := by
    have hmv : (ncToMvPoly f).coeff (wordToExp (List.ofFn u)) = 0 := by
      rw [hcomm]
      simp
    rw [<- hmv]
    have hcoeff_mv :
        (ncToMvPoly f).coeff (wordToExp (List.ofFn u)) =
          Finset.sum f.coeff.support (fun m =>
            if wordToExp (FreeMonoid.toList m) = wordToExp (List.ofFn u) then f.coeff m else 0) := by
      conv_lhs => rw [ncPoly_eq_sum_support f]
      rw [map_sum, MvPolynomial.coeff_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [ncToMvPoly_ncMonomial_eq_monomial, MvPolynomial.coeff_monomial]
    rw [hcoeff_mv]
    let suppOrbit : Finset (FreeMonoid (Fin n)) :=
      f.coeff.support.filter (fun m => wordToExp (FreeMonoid.toList m) = wordToExp (List.ofFn u))
    have hfilter_eq :
        Finset.sum f.coeff.support (fun m =>
            if wordToExp (FreeMonoid.toList m) = wordToExp (List.ofFn u) then f.coeff m else 0) =
          Finset.sum suppOrbit (fun m => f.coeff m) := by
      rw [Finset.sum_filter]
    rw [hfilter_eq]
    have horbit_eq :
        Finset.sum orbit (fun v => ncCoeff (List.ofFn v) f) =
          Finset.sum (orbit.filter (fun v => Membership.mem f.coeff.support (FreeMonoid.ofList (List.ofFn v))))
            (fun v => ncCoeff (List.ofFn v) f) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro v _ hvnot
      simp only [Finset.mem_filter] at hvnot
      have hns : Not (Membership.mem f.coeff.support (FreeMonoid.ofList (List.ofFn v))) := by
        intro hmem
        exact hvnot (And.intro (by assumption) hmem)
      rw [Finsupp.notMem_support_iff] at hns
      exact hns
    rw [horbit_eq]
    apply Finset.sum_bij (fun v _ => FreeMonoid.ofList (List.ofFn v))
    . intro v hv
      simp only [Finset.mem_filter] at hv
      have hv1 : wordToExp (List.ofFn v) = wordToExp (List.ofFn u) := by
        simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact hv.1
      simp only [suppOrbit, Finset.mem_filter]
      exact And.intro hv.2 hv1
    . intro v1 _ v2 _ heq
      exact List.ofFn_injective (FreeMonoid.ofList.injective heq)
    . intro m hm
      simp only [suppOrbit, Finset.mem_filter] at hm
      have hne : Ne (ncCoeff (FreeMonoid.toList m) f) 0 := by
        have hnz := (Finsupp.mem_support_iff.mp hm.1)
        exact hnz
      have hlen : (FreeMonoid.toList m).length = d := hhom (FreeMonoid.toList m) hne
      let v : Fin d -> Fin n := fun j => (FreeMonoid.toList m)[j.val]'(by rw [hlen]; exact j.isLt)
      have hv_list : List.ofFn v = FreeMonoid.toList m := by
        apply List.ext_getElem
        . rw [List.length_ofFn, hlen]
        . intro i hi1 hi2
          simp [v]
      refine Exists.intro v ?_
      refine Exists.intro ?_ ?_
      . simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and]
        refine And.intro ?_ ?_
        . rw [hv_list]; exact hm.2
        . rw [hv_list]; exact hm.1
      . rw [hv_list]; rfl
    . intro v _
      rfl
  rw [horbit_zero, mul_zero]

/-- Pairwise commutators `[g j1, g j2]` (`j1 < j2`) of a `d`-tuple of polynomials `g`. -/
noncomputable def linPairCommGen {F : Type*} [Ring F] {n d : Nat}
    (g : Fin d -> NCPoly F n) : PairIdx d -> NCPoly F n :=
  fun p => ncComm (g p.val.1) (g p.val.2)

/-- Any single commutator `[g a, g b]` lies in `I(linPairCommGen g)`. -/
private theorem ncComm_linForm_mem_ideal {F : Type*} [Ring F] {n d : Nat}
    (g : Fin d -> NCPoly F n) (a b : Fin d) :
    InTwoSidedIdeal (linPairCommGen g) (ncComm (g a) (g b)) := by
  rcases lt_trichotomy a b with hlt | heq | hgt
  . exact inTwoSidedIdeal_gen (linPairCommGen g) (Subtype.mk (a, b) hlt)
  . subst heq
    rw [ncComm_self]
    exact inTwoSidedIdeal_zero _
  . rw [ncComm_anticomm]
    exact inTwoSidedIdeal_neg (inTwoSidedIdeal_gen (linPairCommGen g) (Subtype.mk (b, a) hgt))

/-- Reordering a list product of factors `g` changes the product by an element of
`I([g j1, g j2] : j1 < j2)`. -/
private theorem perm_list_prod_sub_mem_ideal {F : Type*} [Ring F] {n d : Nat}
    (g : Fin d -> NCPoly F n) {l1 l2 : List (Fin d)} (hperm : List.Perm l1 l2) :
    InTwoSidedIdeal (linPairCommGen g) ((l1.map g).prod - (l2.map g).prod) := by
  induction hperm with
  | nil =>
      simp only [List.map_nil, List.prod_nil, sub_self]
      exact inTwoSidedIdeal_zero _
  | @cons a l1 l2 _ ih =>
      simp only [List.map_cons, List.prod_cons]
      rw [<- mul_sub]
      exact inTwoSidedIdeal_mul_left (g a) ih
  | swap x y l =>
      simp only [List.map_cons, List.prod_cons]
      have hrew : g y * (g x * (l.map g).prod) - g x * (g y * (l.map g).prod) =
          ncComm (g y) (g x) * (l.map g).prod := by
        rw [ncComm, sub_mul, mul_assoc, mul_assoc]
      rw [hrew]
      exact inTwoSidedIdeal_mul_right (l.map g).prod (ncComm_linForm_mem_ideal g y x)
  | @trans l1 l2 l3 _ _ ih1 ih2 =>
      have hsplit : (l1.map g).prod - (l3.map g).prod =
          ((l1.map g).prod - (l2.map g).prod) + ((l2.map g).prod - (l3.map g).prod) := by
        abel
      rw [hsplit]
      exact inTwoSidedIdeal_add ih1 ih2

/-- For every permutation `sigma : Equiv.Perm (Fin d)`, `linProd g - linProd (g o sigma)` lies in
the two-sided ideal generated by the `C(d, 2)` pairwise commutators `[g j1, g j2]` (`j1 < j2`). -/
theorem linProd_sub_perm_mem_ideal {F : Type*} [Ring F] {n d : Nat}
    (g : Fin d -> NCPoly F n) (sigma : Equiv.Perm (Fin d)) :
    InTwoSidedIdeal (linPairCommGen g) (linProd g - linProd (fun j : Fin d => g (sigma j))) := by
  have hperm : List.Perm (List.ofFn (fun j : Fin d => j)) (List.ofFn (fun j : Fin d => sigma j)) :=
    (list_ofFn_comp_perm (fun j : Fin d => j) sigma).symm
  have h1 : (List.ofFn (fun j : Fin d => j)).map g = List.ofFn g := by
    rw [List.map_ofFn]
    rfl
  have h2 : (List.ofFn (fun j : Fin d => sigma j)).map g =
      List.ofFn (fun j : Fin d => g (sigma j)) := by
    rw [List.map_ofFn]
    rfl
  have hmem := perm_list_prod_sub_mem_ideal g hperm
  rw [h1, h2] at hmem
  exact hmem

/-- **Proposition 4 (Hrubes 2011, Section 3, p. 7):**
Over any field `F` where `(Nat.factorial d : F) != 0` (in particular, any field of characteristic
zero or characteristic `p > d`), if `f = sum_{i=0}^{m-1} g_{i,0} * ... * g_{i,d-1}` is a sum of `m`
products of `d` homogeneous linear forms with `ncToMvPoly f = 0`, then
`commComplexity f <= d.choose 2 * m`. -/
theorem proposition4_linear_form_decomp {F : Type*} [Field F] {n d m : Nat}
    (hfact : Ne (Nat.factorial d : F) 0)
    (g : Fin m -> Fin d -> NCPoly F n)
    (hlin : forall (i : Fin m) (j : Fin d), IsHomogNCPoly 1 (g i j))
    (f : NCPoly F n)
    (hf : f = Finset.sum Finset.univ (fun i : Fin m => linProd (g i)))
    (hcomm : ncToMvPoly f = 0) :
    commComplexity f <= d.choose 2 * m := by
  have hhom : IsHomogNCPoly d f := by
    rw [hf]
    exact isHomogNCPoly_sum Finset.univ _ (fun i _ => linProd_isHomog d (g i) (hlin i))
  let idxEquiv : Equiv (Prod (PairIdx d) (Fin m)) (Fin (d.choose 2 * m)) :=
    (Equiv.prodCongr (pairIdxEquiv d) (Equiv.refl (Fin m))).trans finProdFinEquiv
  let genL : Fin (d.choose 2 * m) -> NCPoly F n :=
    fun t => g (idxEquiv.symm t).2 (idxEquiv.symm t).1.val.1
  let genR : Fin (d.choose 2 * m) -> NCPoly F n :=
    fun t => g (idxEquiv.symm t).2 (idxEquiv.symm t).1.val.2
  have hstep : forall sigma : Equiv.Perm (Fin d),
      InCommIdeal genL genR (f - permPoly d sigma f) := by
    intro sigma
    have hperm_f : permPoly d sigma f =
        Finset.sum Finset.univ (fun i : Fin m => linProd (fun j : Fin d => g i (sigma j))) := by
      rw [hf, permPoly_sum]
      apply Finset.sum_congr rfl
      intro i _
      exact permPoly_linProd sigma (g i) (hlin i)
    rw [hperm_f, hf, <- Finset.sum_sub_distrib]
    apply inTwoSidedIdeal_sum
    intro i _
    have hmem_i := linProd_sub_perm_mem_ideal (g i) sigma
    have hreidx :
        InTwoSidedIdeal (fun t : Fin (d.choose 2 * m) => ncComm (genL t) (genR t))
          (linProd (g i) - linProd (fun j : Fin d => g i (sigma j))) := by
      have hphi : (fun p : PairIdx d =>
          ncComm (genL (idxEquiv (p, i))) (genR (idxEquiv (p, i)))) = linPairCommGen (g i) := by
        funext p
        simp [genL, genR, linPairCommGen]
      rw [<- hphi] at hmem_i
      exact inTwoSidedIdeal_reindex (fun p : PairIdx d => idxEquiv (p, i)) hmem_i
    exact hreidx
  have hsum_mem :
      InCommIdeal genL genR
        (Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin d)))
          (fun sigma => f - permPoly d sigma f)) :=
    inTwoSidedIdeal_sum Finset.univ _ (fun sigma _ => hstep sigma)
  have hsum_eq :
      Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin d)))
          (fun sigma => f - permPoly d sigma f) =
        ncScale (Nat.factorial d : F) f := by
    rw [Finset.sum_sub_distrib, sum_permPoly_eq_zero_of_ncToMvPoly_eq_zero hhom hcomm, sub_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    have hnsmul : forall (k : Nat) (p : NCPoly F n),
        HSMul.hSMul k p = ncScale (k : F) p := by
      intro k p
      induction k with
      | zero =>
          rw [zero_nsmul, Nat.cast_zero, ncScale_eq_smul, zero_smul]
      | succ k ih =>
          rw [succ_nsmul, ih, Nat.cast_succ, ncScale_add_left]
          congr 1
          rw [ncScale_eq_smul, one_smul]
    exact hnsmul (Nat.factorial d) f
  rw [hsum_eq] at hsum_mem
  have hf_mem : InCommIdeal genL genR f := by
    cases isUnit_iff_ne_zero.mpr hfact with
    | intro u hu =>
        have hsc := inTwoSidedIdeal_ncScale u.inv hsum_mem
        have huval : (Nat.factorial d : F) = u.val := hu.symm
        rw [huval, ncScale_ncScale, u.inv_val, ncScale_eq_smul, one_smul] at hsc
        exact hsc
  exact commComplexity_le_of_witness (Exists.intro genL (Exists.intro genR hf_mem))

/-- **Proposition 4 (Characteristic-Zero Corollary):**
Over any field of characteristic zero, `f = sum_{i=0}^{m-1} g_{i,0} * ... * g_{i,d-1}` with
`ncToMvPoly f = 0` satisfies `commComplexity f <= d.choose 2 * m`. -/
theorem proposition4_charZero {F : Type*} [Field F] [CharZero F] {n d m : Nat}
    (g : Fin m -> Fin d -> NCPoly F n)
    (hlin : forall (i : Fin m) (j : Fin d), IsHomogNCPoly 1 (g i j))
    (f : NCPoly F n)
    (hf : f = Finset.sum Finset.univ (fun i : Fin m => linProd (g i)))
    (hcomm : ncToMvPoly f = 0) :
    commComplexity f <= d.choose 2 * m := by
  have hfact : Ne (Nat.factorial d : F) 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  exact proposition4_linear_form_decomp hfact g hlin f hf hcomm

/-- **Proposition 4 (Degree-3 Tensor-Rank Obstacle):**
Whenever `(6 : F) != 0`, any degree-3 abelianization-zero polynomial written as a sum of `m`
products of `3` homogeneous linear forms satisfies `commComplexity f <= 3 * m`. -/
theorem proposition4_degThree_tensor_rank_bound {F : Type*} [Field F] {n m : Nat}
    (h6 : Ne (6 : F) 0)
    (g : Fin m -> Fin 3 -> NCPoly F n)
    (hlin : forall (i : Fin m) (j : Fin 3), IsHomogNCPoly 1 (g i j))
    (f : NCPoly F n)
    (hf : f = Finset.sum Finset.univ (fun i : Fin m => linProd (g i)))
    (hcomm : ncToMvPoly f = 0) :
    commComplexity f <= 3 * m := by
  have hfact : Ne (Nat.factorial 3 : F) 0 := by
    change Ne ((6 : Nat) : F) 0
    simpa using h6
  have hbound := proposition4_linear_form_decomp hfact g hlin f hf hcomm
  simpa using hbound

end Proposition4

/-! ## Section 2: Degree-4 Candidate `C_n`, `ID_n`, and Proposition 5 -/

section Proposition5

/-- Degree-3 polynomial `f_i = sum_j x_j * [x_i, x_j]` in `n` variables (Hrubes 2011, p. 9). -/
noncomputable def polyFn (F : Type*) [Ring F] (n : Nat) (i : Fin n) : NCPoly F n :=
  Finset.sum Finset.univ (fun j : Fin n => ncVar F j * ncComm (ncVar F i) (ncVar F j))

/-- Degree-4 candidate `C_n = sum_{i,j} z_i * x_j * [x_i, x_j]` in `2 * n` variables
(Hrubes 2011, Section 3, p. 8), constructed as `zComb (polyFn F n)`. -/
noncomputable def polyCn (F : Type*) [CommRing F] (n : Nat) : NCPoly F (n + n) :=
  zComb (polyFn F n)

/-- Degree-4 non-commutative identity polynomial `ID_n = sum_{i,j} x_i * x_j * x_i * x_j`
(Hrubes-Wigderson-Yehudayoff 2010 / Hrubes 2011, p. 8). -/
noncomputable def polyIDn (F : Type*) [Semiring F] (n : Nat) : NCPoly F n :=
  Finset.sum Finset.univ (fun i : Fin n =>
    Finset.sum Finset.univ (fun j : Fin n =>
      ncVar F i * ncVar F j * ncVar F i * ncVar F j))

/-- Each `polyFn F n i` is homogeneous of degree `3`. -/
theorem polyFn_isHomog_three (F : Type*) [Ring F] (n : Nat) (i : Fin n) :
    IsHomogNCPoly 3 (polyFn F n i) := by
  unfold polyFn
  apply isHomogNCPoly_sum
  intro j _
  have h1 : IsHomogNCPoly 1 (ncVar F j) := isHomogNCPoly_ncVar j
  have h2 : IsHomogNCPoly 2 (ncComm (ncVar F i) (ncVar F j)) :=
    isHomogNCPoly_ncComm (isHomogNCPoly_ncVar i) (isHomogNCPoly_ncVar j)
  exact isHomogNCPoly_mul h1 h2

/-- Each `polyFn F n i` vanishes under abelianization. -/
theorem polyFn_ncToMvPoly_eq_zero (F : Type*) [CommRing F] (n : Nat) (i : Fin n) :
    ncToMvPoly (polyFn F n i) = 0 := by
  unfold polyFn
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [map_mul, ncToMvPoly_ncComm, mul_zero]

/-- `polyCn F n` is homogeneous of degree `4`. -/
theorem polyCn_isHomog_four (F : Type*) [CommRing F] (n : Nat) :
    IsHomogNCPoly 4 (polyCn F n) :=
  zComb_isHomog (polyFn_isHomog_three F n)

/-- `polyCn F n` vanishes under abelianization. -/
theorem polyCn_ncToMvPoly_eq_zero (F : Type*) [CommRing F] (n : Nat) :
    ncToMvPoly (polyCn F n) = 0 := by
  unfold polyCn zComb
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_mul, ncToMvPoly_embedX, polyFn_ncToMvPoly_eq_zero, map_zero, mul_zero]

/-- `polyIDn F n` is homogeneous of degree `4`. -/
theorem polyIDn_isHomog_four (F : Type*) [Semiring F] (n : Nat) :
    IsHomogNCPoly 4 (polyIDn F n) := by
  unfold polyIDn
  apply isHomogNCPoly_sum
  intro i _
  apply isHomogNCPoly_sum
  intro j _
  have h12 : IsHomogNCPoly 2 (ncVar F i * ncVar F j) :=
    isHomogNCPoly_mul (isHomogNCPoly_ncVar i) (isHomogNCPoly_ncVar j)
  have h123 : IsHomogNCPoly 3 (ncVar F i * ncVar F j * ncVar F i) :=
    isHomogNCPoly_mul h12 (isHomogNCPoly_ncVar i)
  exact isHomogNCPoly_mul h123 (isHomogNCPoly_ncVar j)

/-- Existence of `k` homogeneous degree-2 polynomials whose two-sided ideal contains `f`. -/
def HasDegTwoIdealWitness {F : Type*} [Ring F] {n : Nat} (k : Nat) (f : NCPoly F n) : Prop :=
  exists h : Fin k -> NCPoly F n,
    (forall t : Fin k, IsHomogNCPoly 2 (h t)) /\ InTwoSidedIdeal h f

/-- Smallest `k` such that `f` lies in a two-sided ideal generated by `k` homogeneous degree-2
polynomials (defaulting to `0` if no witness exists). -/
noncomputable def degTwoIdealComplexity {F : Type*} [Ring F] {n : Nat} (f : NCPoly F n) : Nat :=
  open Classical in
  if h : exists k, HasDegTwoIdealWitness k f then Nat.find h else 0

/-- Homogeneous degree-2 ideal complexity `S(n)` of `ID_n` (Hrubes 2011, Section 3, p. 8). -/
noncomputable def idDegTwoComplexity (F : Type*) [Ring F] (n : Nat) : Nat :=
  degTwoIdealComplexity (polyIDn F n)

/-- Upper-bound introduction lemma for `degTwoIdealComplexity`. -/
theorem degTwoIdealComplexity_le_of_witness {F : Type*} [Ring F] {n k : Nat}
    {f : NCPoly F n} (hw : HasDegTwoIdealWitness k f) :
    degTwoIdealComplexity f <= k := by
  classical
  have hex : exists m, HasDegTwoIdealWitness m f := Exists.intro k hw
  unfold degTwoIdealComplexity
  simp only [hex, dite_true]
  exact Nat.find_min' hex hw

/-- Degree-3 part of `[g, h]` equals `[g^(1), h^(2)] + [g^(2), h^(1)]` over a commutative ring. -/
theorem homogPart_three_ncComm {F : Type*} [CommRing F] {n : Nat}
    (g h : NCPoly F n) :
    homogPart 3 (ncComm g h) =
      ncComm (homogPart 1 g) (homogPart 2 h) + ncComm (homogPart 2 g) (homogPart 1 h) := by
  rw [ncComm, homogPart_sub, homogPart_mul, homogPart_mul]
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  have h3 : (3 : Fin 4).val = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, Nat.sub_zero, Nat.sub_self,
    homogPart_zero_eq_ncConst]
  rw [show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
    ncConst_mul_eq_ncScale, mul_ncConst_eq_ncScale,
    ncConst_mul_eq_ncScale, mul_ncConst_eq_ncScale]
  simp only [ncComm]
  abel

/-- Degree-3 part of `u * [g, h] * v` lies in the two-sided ideal generated by the three
homogeneous degree-2 polynomials `[g^(1), h^(1)]`, `g^(2)`, and `h^(2)`. -/
private theorem homogPart_three_mul_ncComm_mul_mem {F : Type*} [CommRing F] {n : Nat}
    (u g h v : NCPoly F n) :
    let H : Fin 3 -> NCPoly F n := fun e =>
      if e.val = 0 then ncComm (homogPart 1 g) (homogPart 1 h)
      else if e.val = 1 then homogPart 2 g
      else homogPart 2 h
    InTwoSidedIdeal H (homogPart 3 (u * ncComm g h * v)) := by
  intro H
  have hH0 : InTwoSidedIdeal H (ncComm (homogPart 1 g) (homogPart 1 h)) :=
    inTwoSidedIdeal_gen H (Fin.mk 0 (by decide))
  have hH1 : InTwoSidedIdeal H (homogPart 2 g) :=
    inTwoSidedIdeal_gen H (Fin.mk 1 (by decide))
  have hH2 : InTwoSidedIdeal H (homogPart 2 h) :=
    inTwoSidedIdeal_gen H (Fin.mk 2 (by decide))
  have hcomm3 : InTwoSidedIdeal H (homogPart 3 (ncComm g h)) := by
    rw [homogPart_three_ncComm, ncComm, ncComm]
    refine inTwoSidedIdeal_add ?_ ?_
    . exact inTwoSidedIdeal_sub
        (inTwoSidedIdeal_mul_left (homogPart 1 g) hH2)
        (inTwoSidedIdeal_mul_right (homogPart 1 g) hH2)
    . exact inTwoSidedIdeal_sub
        (inTwoSidedIdeal_mul_right (homogPart 1 h) hH1)
        (inTwoSidedIdeal_mul_left (homogPart 1 h) hH1)
  have hu0 : homogPart 0 (u * ncComm g h) = 0 := by
    rw [homogPart_mul, Fin.sum_univ_one]
    simp
  have hu1 : homogPart 1 (u * ncComm g h) = 0 := by
    rw [homogPart_mul, Fin.sum_univ_two]
    simp
  have hu2 : InTwoSidedIdeal H (homogPart 2 (u * ncComm g h)) := by
    rw [homogPart_mul, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero, Nat.sub_self]
    rw [show 2 - 1 = 1 from rfl, homogPart_zero_ncComm, homogPart_one_ncComm,
      homogPart_two_ncComm, mul_zero, mul_zero, add_zero, add_zero]
    exact inTwoSidedIdeal_mul_left (homogPart 0 u) hH0
  have h3 : (3 : Fin 4).val = 3 := rfl
  have hu3 : InTwoSidedIdeal H (homogPart 3 (u * ncComm g h)) := by
    rw [homogPart_mul, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, Nat.sub_zero, Nat.sub_self]
    rw [show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
      homogPart_zero_ncComm, homogPart_one_ncComm, homogPart_two_ncComm,
      mul_zero, mul_zero, add_zero, add_zero]
    exact inTwoSidedIdeal_add
      (inTwoSidedIdeal_mul_left (homogPart 0 u) hcomm3)
      (inTwoSidedIdeal_mul_left (homogPart 1 u) hH0)
  rw [homogPart_mul, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3, Nat.sub_zero, Nat.sub_self]
  rw [hu0, hu1, zero_mul, zero_mul, zero_add, zero_add]
  exact inTwoSidedIdeal_add
    (inTwoSidedIdeal_mul_right (homogPart (3 - 2) v) hu2)
    (inTwoSidedIdeal_mul_right (homogPart 0 v) hu3)

/-- **Degree-3 Commutator-to-Degree-2 Ideal Reduction (Hrubes 2011, Proposition 5 proof):**
If a family of homogeneous degree-3 polynomials `fs` lies in `I([g_1, h_1], ..., [g_k, h_k])`,
then `fs` lies in a two-sided ideal generated by `3 * k` homogeneous degree-2 polynomials
(explicitly `[g_t^(1), h_t^(1)]`, `g_t^(2)`, and `h_t^(2)` for each `t : Fin k`). -/
theorem degThree_commIdeal_subset_degTwoIdeal {F : Type*} [CommRing F] {n m k : Nat}
    {fs : Fin m -> NCPoly F n}
    (hfs : forall r : Fin m, IsHomogNCPoly 3 (fs r))
    (hw : HasFamilyCommWitness k fs) :
    exists H : Fin (3 * k) -> NCPoly F n,
      (forall s : Fin (3 * k), IsHomogNCPoly 2 (H s)) /\
      (forall r : Fin m, InTwoSidedIdeal H (fs r)) := by
  cases hw with
  | intro g hwg =>
  cases hwg with
  | intro h hmem =>
  let e : Equiv (Prod (Fin 3) (Fin k)) (Fin (3 * k)) := finProdFinEquiv
  let H : Fin (3 * k) -> NCPoly F n := fun s =>
    let p := e.symm s
    if p.1.val = 0 then ncComm (homogPart 1 (g p.2)) (homogPart 1 (h p.2))
    else if p.1.val = 1 then homogPart 2 (g p.2)
    else homogPart 2 (h p.2)
  refine Exists.intro H (And.intro ?_ ?_)
  . intro s
    dsimp only [H]
    by_cases h0 : (e.symm s).1.val = 0
    . simp only [h0, ite_true]
      exact isHomogNCPoly_ncComm (homogPart_isHomog 1 _) (homogPart_isHomog 1 _)
    . simp only [h0, ite_false]
      by_cases h1 : (e.symm s).1.val = 1
      . simp only [h1, ite_true]
        exact homogPart_isHomog 2 _
      . simp only [h1, ite_false]
        exact homogPart_isHomog 2 _
  . intro r
    cases hmem r with
    | intro terms hterms =>
    have hdeg3 : fs r = homogPart 3 (fs r) := (homogPart_eq_self_of_isHomog (hfs r)).symm
    rw [hdeg3, hterms, homogPart_list_sum]
    apply inTwoSidedIdeal_list_sum
    intro q hq
    rw [List.mem_map] at hq
    cases hq with
    | intro term htermPair =>
    cases htermPair with
    | intro hterm hqeq =>
    rw [List.mem_map] at hterm
    cases hterm with
    | intro t htPair =>
    cases htPair with
    | intro _ hteq =>
    rw [<- hqeq, <- hteq]
    have hloc := homogPart_three_mul_ncComm_mul_mem t.2.1 (g t.1) (h t.1) t.2.2
    have hphi : (fun a : Fin 3 => H (e (a, t.1))) =
        (fun a : Fin 3 =>
          if a.val = 0 then ncComm (homogPart 1 (g t.1)) (homogPart 1 (h t.1))
          else if a.val = 1 then homogPart 2 (g t.1)
          else homogPart 2 (h t.1)) := by
      funext a
      simp [H]
    rw [<- hphi] at hloc
    exact inTwoSidedIdeal_reindex (fun a : Fin 3 => e (a, t.1)) hloc

/-- Exact algebraic decomposition relating `ID_n`, `polyFn`, and `sum_j x_j^2`:
`ID_n = sum_i x_i * polyFn_i + sum_i x_i * (sum_j x_j^2) * x_i`. -/
theorem polyIDn_eq_sum_polyFn_add_sqSum (F : Type*) [Ring F] (n : Nat) :
    polyIDn F n =
      Finset.sum Finset.univ (fun i : Fin n => ncVar F i * polyFn F n i) +
      Finset.sum Finset.univ (fun i : Fin n =>
        ncVar F i * (Finset.sum Finset.univ (fun j : Fin n => ncVar F j * ncVar F j)) * ncVar F i) := by
  rw [<- Finset.sum_add_distrib]
  unfold polyIDn polyFn
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [ncComm, mul_sub, mul_sub, mul_assoc, mul_assoc, mul_assoc, mul_assoc, sub_add_cancel]

/-- **Proposition 5 (Hrubes 2011, Section 3, p. 8 -- Explicit Unconditional Form):**
For every commutative ring `F` and every `n : Nat`,
`idDegTwoComplexity F n <= 9 * commComplexity (polyCn F n) + 1`. -/
theorem proposition5_id_le_nine_mul_cn_add_one (F : Type*) [CommRing F] (n : Nat) :
    idDegTwoComplexity F n <= 9 * commComplexity (polyCn F n) + 1 := by
  have hexCn : exists k, HasCommWitness k (polyCn F n) :=
    Exists.intro ((n + n).choose 2) (hasCommWitness_choose_two (polyCn_ncToMvPoly_eq_zero F n))
  have hwCn : HasCommWitness (commComplexity (polyCn F n)) (polyCn F n) :=
    commComplexity_spec hexCn
  have hwFn : HasFamilyCommWitness (3 * commComplexity (polyCn F n)) (polyFn F n) :=
    lemma2_witness_zComb (polyFn F n) hwCn
  cases degThree_commIdeal_subset_degTwoIdeal (polyFn_isHomog_three F n) hwFn with
  | intro H hHpair =>
  cases hHpair with
  | intro hHhom hHmem =>
  have h9 : 3 * (3 * commComplexity (polyCn F n)) = 9 * commComplexity (polyCn F n) := by omega
  let sqSum : NCPoly F n := Finset.sum Finset.univ (fun j : Fin n => ncVar F j * ncVar F j)
  have hsq_hom : IsHomogNCPoly 2 sqSum :=
    isHomogNCPoly_sum Finset.univ _ (fun j _ =>
      isHomogNCPoly_mul (isHomogNCPoly_ncVar j) (isHomogNCPoly_ncVar j))
  let Hext : Fin (9 * commComplexity (polyCn F n) + 1) -> NCPoly F n := fun s =>
    if hs : s.val < 9 * commComplexity (polyCn F n) then
      H (Fin.mk s.val (by omega))
    else
      sqSum
  have hHext_hom : forall s : Fin (9 * commComplexity (polyCn F n) + 1),
      IsHomogNCPoly 2 (Hext s) := by
    intro s
    dsimp only [Hext]
    by_cases hs : s.val < 9 * commComplexity (polyCn F n)
    . simp only [hs, dite_true]
      exact hHhom _
    . simp only [hs, dite_false]
      exact hsq_hom
  have hH_sub : forall i : Fin n, InTwoSidedIdeal Hext (polyFn F n i) := by
    intro i
    have hi := hHmem i
    let emb : Fin (3 * (3 * commComplexity (polyCn F n))) ->
        Fin (9 * commComplexity (polyCn F n) + 1) :=
      fun t => Fin.mk t.val (by omega)
    have hcomp : (fun t => Hext (emb t)) = H := by
      funext t
      have hlt : t.val < 9 * commComplexity (polyCn F n) := by omega
      dsimp only [Hext, emb]
      simp only [hlt, dite_true]
    rw [<- hcomp] at hi
    exact inTwoSidedIdeal_reindex emb hi
  have hsq_mem : InTwoSidedIdeal Hext sqSum := by
    have hlast := inTwoSidedIdeal_gen Hext
      (Fin.mk (9 * commComplexity (polyCn F n)) (Nat.lt_succ_self _))
    have hnot : Not (9 * commComplexity (polyCn F n) < 9 * commComplexity (polyCn F n)) :=
      Nat.lt_irrefl _
    dsimp only [Hext] at hlast
    simp only [hnot, dite_false] at hlast
    exact hlast
  have hID_mem : InTwoSidedIdeal Hext (polyIDn F n) := by
    rw [polyIDn_eq_sum_polyFn_add_sqSum]
    refine inTwoSidedIdeal_add ?_ ?_
    . exact inTwoSidedIdeal_sum Finset.univ _ (fun i _ =>
        inTwoSidedIdeal_mul_left (ncVar F i) (hH_sub i))
    . exact inTwoSidedIdeal_sum Finset.univ _ (fun i _ =>
        inTwoSidedIdeal_mul_right (ncVar F i) (inTwoSidedIdeal_mul_left (ncVar F i) hsq_mem))
  exact degTwoIdealComplexity_le_of_witness (Exists.intro Hext (And.intro hHext_hom hID_mem))

/-- Whenever `2 <= n` over a nontrivial commutative ring, `polyCn F n` is nonzero and hence
satisfies `1 <= commComplexity (polyCn F n)`. -/
theorem one_le_commComplexity_polyCn (F : Type*) [CommRing F] [Nontrivial F] {n : Nat}
    (hn : 2 <= n) : 1 <= commComplexity (polyCn F n) := by
  have hexCn : exists k, HasCommWitness k (polyCn F n) :=
    Exists.intro ((n + n).choose 2) (hasCommWitness_choose_two (polyCn_ncToMvPoly_eq_zero F n))
  apply one_le_commComplexity_of_ne_zero hexCn
  intro hzero
  let i0 : Fin n := Fin.mk 0 (by omega)
  let i1 : Fin n := Fin.mk 1 (by omega)
  have hstrip : polyFn F n i0 = 0 := by
    have hs := stripZ_zComb (polyFn F n) i0
    change stripZ i0 (polyCn F n) = polyFn F n i0 at hs
    rw [hzero] at hs
    have hsz : stripZ i0 (0 : NCPoly F (n + n)) = 0 := by
      unfold stripZ
      simp
    rw [hsz] at hs
    exact hs.symm
  have hcoeff : ncCoeff [i1, i0, i1] (polyFn F n i0) = (1 : F) := by
    unfold polyFn
    rw [ncCoeff_sum, Finset.sum_eq_single i1]
    . rw [ncComm, mul_sub]
      have h1 : ncVar F i1 * (ncVar F i0 * ncVar F i1) = ncMonomial [i1, i0, i1] (1 : F) := by
        simp only [ncVar, ncMonomial_mul_ncMonomial, one_mul]
        rfl
      have h2 : ncVar F i1 * (ncVar F i1 * ncVar F i0) = ncMonomial [i1, i1, i0] (1 : F) := by
        simp only [ncVar, ncMonomial_mul_ncMonomial, one_mul]
        rfl
      rw [h1, h2, ncCoeff_sub, ncCoeff_ncMonomial, ncCoeff_ncMonomial]
      have hne : Ne ([i1, i1, i0] : List (Fin n)) [i1, i0, i1] := by
        intro heq
        have h10 : i1 = i0 := by
          have := congrArg (fun l : List (Fin n) => l.getD 1 i0) heq
          simpa using this
        have hval := congrArg Fin.val h10
        exact Nat.one_ne_zero hval
      simp only [ite_true, hne, ite_false, sub_zero]
    . intro j _ hji1
      rw [ncComm, mul_sub]
      have h1 : ncVar F j * (ncVar F i0 * ncVar F j) = ncMonomial [j, i0, j] (1 : F) := by
        simp only [ncVar, ncMonomial_mul_ncMonomial, one_mul]
        rfl
      have h2 : ncVar F j * (ncVar F j * ncVar F i0) = ncMonomial [j, j, i0] (1 : F) := by
        simp only [ncVar, ncMonomial_mul_ncMonomial, one_mul]
        rfl
      rw [h1, h2, ncCoeff_sub, ncCoeff_ncMonomial, ncCoeff_ncMonomial]
      have hne1 : Ne ([j, i0, j] : List (Fin n)) [i1, i0, i1] := by
        intro heq
        apply hji1
        have := congrArg (fun l : List (Fin n) => l.getD 0 i0) heq
        simpa using this
      have hne2 : Ne ([j, j, i0] : List (Fin n)) [i1, i0, i1] := by
        intro heq
        apply hji1
        have := congrArg (fun l : List (Fin n) => l.getD 0 i0) heq
        simpa using this
      simp only [hne1, hne2, ite_false, sub_self]
    . intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hstrip, ncCoeff_zero] at hcoeff
  exact zero_ne_one hcoeff

/-- **Proposition 5 (Guarded Homogeneous Linear Bound, `2 <= n`):**
Over every nontrivial commutative ring `F`, for all `n >= 2`,
`idDegTwoComplexity F n <= 10 * commComplexity (polyCn F n)`. -/
theorem proposition5_id_le_ten_mul_cn (F : Type*) [CommRing F] [Nontrivial F] {n : Nat}
    (hn : 2 <= n) :
    idDegTwoComplexity F n <= 10 * commComplexity (polyCn F n) := by
  have h1 := proposition5_id_le_nine_mul_cn_add_one F n
  have h2 := one_le_commComplexity_polyCn F hn
  omega

/-- **Proposition 5 Boundary Refutation (`n = 1`):**
At `n = 1` over any nontrivial commutative ring `F`, `polyCn F 1 = 0` and
`commComplexity (polyCn F 1) = 0`, whereas `idDegTwoComplexity F 1 = 1`, refuting any unguarded
homogeneous inequality `c * S(n) <= Q(C_n)` with `c > 0` at `n = 1`. -/
theorem proposition5_n_eq_one_refutation (F : Type*) [CommRing F] [Nontrivial F] :
    polyCn F 1 = 0 /\ commComplexity (polyCn F 1) = 0 /\ idDegTwoComplexity F 1 = 1 := by
  let z0 : Fin 1 := (0 : Fin 1)
  have hFn : forall i : Fin 1, polyFn F 1 i = 0 := by
    intro i
    unfold polyFn
    rw [Fin.sum_univ_one]
    have hi : i = z0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    rw [hi]
    change ncVar F z0 * ncComm (ncVar F z0) (ncVar F z0) = 0
    rw [ncComm_self, mul_zero]
  have hCn : polyCn F 1 = 0 := by
    unfold polyCn zComb
    rw [Fin.sum_univ_one, hFn, map_zero, mul_zero]
  have hQCn : commComplexity (polyCn F 1) = 0 := by
    rw [hCn, commComplexity_zero]
  have hIDle : idDegTwoComplexity F 1 <= 1 := by
    have h := proposition5_id_le_nine_mul_cn_add_one F 1
    rw [hQCn] at h
    simpa using h
  have hIDge : 1 <= idDegTwoComplexity F 1 := by
    have hne : Ne (polyIDn F 1) 0 := by
      intro hz
      have h0 : ncCoeff [z0, z0, z0, z0] (polyIDn F 1) = (1 : F) := by
        unfold polyIDn
        rw [Fin.sum_univ_one, Fin.sum_univ_one]
        have hmon : ncVar F z0 * ncVar F z0 * ncVar F z0 * ncVar F z0 =
            ncMonomial [z0, z0, z0, z0] (1 : F) := by
          simp only [ncVar, ncMonomial_mul_ncMonomial, one_mul]
          rfl
        change ncCoeff [z0, z0, z0, z0] (ncVar F z0 * ncVar F z0 * ncVar F z0 * ncVar F z0) = 1
        rw [hmon, ncCoeff_ncMonomial]
        simp
      rw [hz, ncCoeff_zero] at h0
      exact zero_ne_one h0
    have hex : exists k, HasDegTwoIdealWitness k (polyIDn F 1) := by
      refine Exists.intro 1 ?_
      refine Exists.intro (fun _ => ncVar F z0 * ncVar F z0) ?_
      refine And.intro ?_ ?_
      . intro _
        exact isHomogNCPoly_mul (isHomogNCPoly_ncVar z0) (isHomogNCPoly_ncVar z0)
      . unfold polyIDn
        rw [Fin.sum_univ_one, Fin.sum_univ_one]
        change InTwoSidedIdeal (fun _ : Fin 1 => ncVar F z0 * ncVar F z0)
          (ncVar F z0 * ncVar F z0 * ncVar F z0 * ncVar F z0)
        have hrew : ncVar F z0 * ncVar F z0 * ncVar F z0 * ncVar F z0 =
            (ncVar F z0 * ncVar F z0) * (ncVar F z0 * ncVar F z0) := by
          rw [mul_assoc]
        rw [hrew]
        exact inTwoSidedIdeal_mul_right _
          (inTwoSidedIdeal_gen (fun _ : Fin 1 => ncVar F z0 * ncVar F z0) z0)
    unfold idDegTwoComplexity degTwoIdealComplexity
    classical
    simp only [hex, dite_true]
    by_cases h0 : Nat.find hex = 0
    . exfalso
      have hw0 : HasDegTwoIdealWitness 0 (polyIDn F 1) :=
        Eq.mp (congrArg (fun k => HasDegTwoIdealWitness k (polyIDn F 1)) h0) (Nat.find_spec hex)
      cases hw0 with
      | intro H hHpair =>
      cases hHpair with
      | intro _ hmem0 =>
      cases hmem0 with
      | intro terms hterms =>
      cases terms with
      | nil =>
          simp only [List.map_nil, List.sum_nil] at hterms
          exact hne hterms
      | cons t _ =>
          exact Fin.elim0 t.1
    . omega
  refine And.intro hCn (And.intro hQCn ?_)
  omega

end Proposition5

/-! ## Section 3: Non-Commutative Circuit Multiplication-Order Stability -/

section CircuitStability

open PNP.HWYNCStructureAndTensorDecompCore

/-- Gate-level structural equivalence modulo operand order at addition and multiplication gates. -/
inductive SameCommGate {F : Type*} {n k : Nat} : NCGate F n k -> NCGate F n k -> Prop where
  | const (c : F) : SameCommGate (.const c) (.const c)
  | var (i : Fin n) : SameCommGate (.var i) (.var i)
  | add_same (a b : Fin k) : SameCommGate (.add a b) (.add a b)
  | add_swap (a b : Fin k) : SameCommGate (.add a b) (.add b a)
  | mul_same (a b : Fin k) : SameCommGate (.mul a b) (.mul a b)
  | mul_swap (a b : Fin k) : SameCommGate (.mul a b) (.mul b a)

/-- Symmetry of `SameCommGate`. -/
theorem SameCommGate.symm {F : Type*} {n k : Nat} {g1 g2 : NCGate F n k}
    (h : SameCommGate g1 g2) : SameCommGate g2 g1 := by
  cases h with
  | const c => exact SameCommGate.const c
  | var i => exact SameCommGate.var i
  | add_same a b => exact SameCommGate.add_same a b
  | add_swap a b => exact SameCommGate.add_swap b a
  | mul_same a b => exact SameCommGate.mul_same a b
  | mul_swap a b => exact SameCommGate.mul_swap b a

/-- Two `NCCircuit`s share the same underlying commutative circuit structure if they have equal
size, equal output index, and agree gate-by-gate up to swapping operands of addition or
multiplication gates (Hrubes 2011, Section 3, p. 10). -/
structure SameCommCircuitStructure {F : Type*} {n : Nat} (C1 C2 : NCCircuit F n) : Prop where
  size_eq : C1.size = C2.size
  out_eq : C1.out.val = C2.out.val
  gate_rel : forall (k : Nat) (hk1 : k < C1.size) (hk2 : k < C2.size),
    SameCommGate (C1.gate (Fin.mk k hk1)) (C2.gate (Fin.mk k hk2))

/-- Symmetry of `SameCommCircuitStructure`. -/
theorem SameCommCircuitStructure.symm {F : Type*} {n : Nat} {C1 C2 : NCCircuit F n}
    (h : SameCommCircuitStructure C1 C2) : SameCommCircuitStructure C2 C1 where
  size_eq := h.size_eq.symm
  out_eq := h.out_eq.symm
  gate_rel := fun k hk2 hk1 => (h.gate_rel k hk1 hk2).symm

/-- Left input polynomial of a multiplication gate in `C` (and `0` at non-multiplication gates). -/
noncomputable def ncCircuitMulLeft {F : Type*} [Ring F] {n : Nat}
    (C : NCCircuit F n) (v : Fin C.size) : NCPoly F n :=
  match C.gate v with
  | .mul a _ => C.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt v.isLt))
  | _ => 0

/-- Right input polynomial of a multiplication gate in `C` (and `0` at non-multiplication gates). -/
noncomputable def ncCircuitMulRight {F : Type*} [Ring F] {n : Nat}
    (C : NCCircuit F n) (v : Fin C.size) : NCPoly F n :=
  match C.gate v with
  | .mul _ b => C.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt v.isLt))
  | _ => 0

/-- Strong induction on gate index `k`: every gate difference `C1.evalGate k - C2.evalGate k` lies
in the commutator ideal generated by the `C1.size` multiplication-gate commutators of `C1`. -/
theorem ncCircuit_gate_diff_mem_commIdeal {F : Type*} [Ring F] {n : Nat}
    {C1 C2 : NCCircuit F n} (h : SameCommCircuitStructure C1 C2) :
    forall (k : Nat) (hk1 : k < C1.size) (hk2 : k < C2.size),
      InCommIdeal (ncCircuitMulLeft C1) (ncCircuitMulRight C1)
        (C1.evalGate (Fin.mk k hk1) - C2.evalGate (Fin.mk k hk2)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk1 hk2
      have hrel := h.gate_rel k hk1 hk2
      generalize h1 : C1.gate (Fin.mk k hk1) = g1 at hrel
      generalize h2 : C2.gate (Fin.mk k hk2) = g2 at hrel
      cases hrel with
      | const c =>
          rw [C1.evalGate_const _ c h1, C2.evalGate_const _ c h2, sub_self]
          exact inTwoSidedIdeal_zero _
      | var i =>
          rw [C1.evalGate_var _ i h1, C2.evalGate_var _ i h2, sub_self]
          exact inTwoSidedIdeal_zero _
      | add_same a b =>
          rw [C1.evalGate_add _ a b h1, C2.evalGate_add _ a b h2]
          have hia := ih a.val a.isLt (Nat.lt_trans a.isLt hk1) (Nat.lt_trans a.isLt hk2)
          have hib := ih b.val b.isLt (Nat.lt_trans b.isLt hk1) (Nat.lt_trans b.isLt hk2)
          have hsplit :
              (C1.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk1)) +
                C1.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk1))) -
              (C2.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk2)) +
                C2.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk2))) =
              (C1.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk1)) -
                C2.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk2))) +
              (C1.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk1)) -
                C2.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk2))) := by
            abel
          rw [hsplit]
          exact inTwoSidedIdeal_add hia hib
      | add_swap a b =>
          rw [C1.evalGate_add _ a b h1, C2.evalGate_add _ b a h2]
          have hia := ih a.val a.isLt (Nat.lt_trans a.isLt hk1) (Nat.lt_trans a.isLt hk2)
          have hib := ih b.val b.isLt (Nat.lt_trans b.isLt hk1) (Nat.lt_trans b.isLt hk2)
          have hsplit :
              (C1.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk1)) +
                C1.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk1))) -
              (C2.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk2)) +
                C2.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk2))) =
              (C1.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk1)) -
                C2.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk2))) +
              (C1.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk1)) -
                C2.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk2))) := by
            abel
          rw [hsplit]
          exact inTwoSidedIdeal_add hia hib
      | mul_same a b =>
          rw [C1.evalGate_mul _ a b h1, C2.evalGate_mul _ a b h2]
          have hia := ih a.val a.isLt (Nat.lt_trans a.isLt hk1) (Nat.lt_trans a.isLt hk2)
          have hib := ih b.val b.isLt (Nat.lt_trans b.isLt hk1) (Nat.lt_trans b.isLt hk2)
          let A1 := C1.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk1))
          let B1 := C1.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk1))
          let A2 := C2.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk2))
          let B2 := C2.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk2))
          have hsplit : A1 * B1 - A2 * B2 = (A1 - A2) * B1 + A2 * (B1 - B2) := by
            rw [sub_mul, mul_sub]
            abel
          change InCommIdeal (ncCircuitMulLeft C1) (ncCircuitMulRight C1) (A1 * B1 - A2 * B2)
          rw [hsplit]
          exact inTwoSidedIdeal_add
            (inTwoSidedIdeal_mul_right B1 hia)
            (inTwoSidedIdeal_mul_left A2 hib)
      | mul_swap a b =>
          rw [C1.evalGate_mul _ a b h1, C2.evalGate_mul _ b a h2]
          have hia := ih a.val a.isLt (Nat.lt_trans a.isLt hk1) (Nat.lt_trans a.isLt hk2)
          have hib := ih b.val b.isLt (Nat.lt_trans b.isLt hk1) (Nat.lt_trans b.isLt hk2)
          let A1 := C1.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk1))
          let B1 := C1.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk1))
          let A2 := C2.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk2))
          let B2 := C2.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk2))
          have hgen : InCommIdeal (ncCircuitMulLeft C1) (ncCircuitMulRight C1) (ncComm A1 B1) := by
            have hg := inTwoSidedIdeal_gen
              (fun v : Fin C1.size => ncComm (ncCircuitMulLeft C1 v) (ncCircuitMulRight C1 v))
              (Fin.mk k hk1)
            have hL : ncCircuitMulLeft C1 (Fin.mk k hk1) = A1 := by
              unfold ncCircuitMulLeft
              rw [h1]
            have hR : ncCircuitMulRight C1 (Fin.mk k hk1) = B1 := by
              unfold ncCircuitMulRight
              rw [h1]
            rw [hL, hR] at hg
            exact hg
          have hsplit : A1 * B1 - B2 * A2 =
              ncComm A1 B1 + (B1 - B2) * A1 + B2 * (A1 - A2) := by
            rw [ncComm, sub_mul, mul_sub]
            abel
          change InCommIdeal (ncCircuitMulLeft C1) (ncCircuitMulRight C1) (A1 * B1 - B2 * A2)
          rw [hsplit]
          exact inTwoSidedIdeal_add
            (inTwoSidedIdeal_add hgen (inTwoSidedIdeal_mul_right A1 hib))
            (inTwoSidedIdeal_mul_left B2 hia)

/-- The output difference `C1.evalOut - C2.evalOut` of two circuits with the same commutative
structure has a commutator-ideal witness of size `C1.size`. -/
theorem ncCircuit_evalOut_sub_hasCommWitness {F : Type*} [Ring F] {n : Nat}
    {C1 C2 : NCCircuit F n} (h : SameCommCircuitStructure C1 C2) :
    HasCommWitness C1.size (C1.evalOut - C2.evalOut) := by
  refine Exists.intro (ncCircuitMulLeft C1) (Exists.intro (ncCircuitMulRight C1) ?_)
  have hk1 : C1.out.val < C1.size := C1.out.isLt
  have hk2 : C1.out.val < C2.size := by
    rw [<- h.size_eq]
    exact hk1
  have hmem := ncCircuit_gate_diff_mem_commIdeal h C1.out.val hk1 hk2
  have hout1 : Fin.mk C1.out.val hk1 = C1.out := Fin.ext rfl
  have hout2 : Fin.mk C1.out.val hk2 = C2.out := Fin.ext h.out_eq
  rw [hout1, hout2] at hmem
  exact hmem

/-- Circuits with the same commutative structure compute the same commutative polynomial. -/
theorem ncToMvPoly_eq_of_sameCommCircuitStructure {F : Type*} [CommRing F] {n : Nat}
    {C1 C2 : NCCircuit F n} (h : SameCommCircuitStructure C1 C2) :
    ncToMvPoly C1.evalOut = ncToMvPoly C2.evalOut := by
  cases ncCircuit_evalOut_sub_hasCommWitness h with
  | intro g hg =>
  cases hg with
  | intro g' hmem =>
  have hzero : ncToMvPoly (C1.evalOut - C2.evalOut) = 0 :=
    ncToMvPoly_eq_zero_of_inTwoSidedIdeal_comm hmem
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

/-- **Circuit Multiplication-Order Stability (Hrubes 2011, Section 3, p. 10):**
If two `NCCircuit`s `C1, C2` share the same underlying commutative circuit structure and compute
the zero commutative polynomial, then their commutative complexities differ by at most `C1.size`. -/
theorem ncCircuit_mulOrder_commComplexity_stability {F : Type*} [CommRing F] {n : Nat}
    {C1 C2 : NCCircuit F n} (h : SameCommCircuitStructure C1 C2)
    (hcomm : ncToMvPoly C1.evalOut = 0) :
    ncToMvPoly C2.evalOut = 0 /\
    commComplexity C1.evalOut <= commComplexity C2.evalOut + C1.size /\
    commComplexity C2.evalOut <= commComplexity C1.evalOut + C1.size /\
    Int.natAbs ((commComplexity C1.evalOut : Int) - (commComplexity C2.evalOut : Int)) <=
      C1.size := by
  have hcomm2 : ncToMvPoly C2.evalOut = 0 := by
    rw [<- ncToMvPoly_eq_of_sameCommCircuitStructure h]
    exact hcomm
  have hex1 : exists k, HasCommWitness k C1.evalOut :=
    Exists.intro (n.choose 2) (hasCommWitness_choose_two hcomm)
  have hex2 : exists k, HasCommWitness k C2.evalOut :=
    Exists.intro (n.choose 2) (hasCommWitness_choose_two hcomm2)
  have hdiff12 : HasCommWitness C1.size (C1.evalOut - C2.evalOut) :=
    ncCircuit_evalOut_sub_hasCommWitness h
  have hdiff21 : HasCommWitness C2.size (C2.evalOut - C1.evalOut) :=
    ncCircuit_evalOut_sub_hasCommWitness h.symm
  have hle1 : commComplexity C1.evalOut <= commComplexity C2.evalOut + C1.size := by
    have heq : C1.evalOut = C2.evalOut + (C1.evalOut - C2.evalOut) := by abel
    rw [heq]
    have hadd := commComplexity_add_le hex2 (Exists.intro C1.size hdiff12)
    have hcd := commComplexity_le_of_witness hdiff12
    omega
  have hle2 : commComplexity C2.evalOut <= commComplexity C1.evalOut + C1.size := by
    have heq : C2.evalOut = C1.evalOut + (C2.evalOut - C1.evalOut) := by abel
    rw [heq]
    have hadd := commComplexity_add_le hex1 (Exists.intro C2.size hdiff21)
    have hcd := commComplexity_le_of_witness hdiff21
    have hsz : C2.size = C1.size := h.size_eq.symm
    omega
  refine And.intro hcomm2 (And.intro hle1 (And.intro hle2 ?_))
  omega

end CircuitStability

/-! ## Section 4: Proof Complexity Bridges (Observations 1-2 and `GF(2)` Identity (4)) -/

section ProofComplexityBridge

open PNP.HWYNCStructureAndTensorDecompCore

/-- Syntactic inference rules of arithmetic Frege over non-commutative algebraic formulas
`NCFormula F n`, separating non-commutative ring laws from explicit multiplicative commutativity
`mulComm`. -/
inductive ArithFregeRule (F : Type*) (n : Nat) : Type _ where
  | addAssoc (a b c : NCFormula F n)
  | addComm (a b : NCFormula F n)
  | addZero (a : NCFormula F n)
  | addNeg (a : NCFormula F n)
  | mulAssoc (a b c : NCFormula F n)
  | mulOneLeft (a : NCFormula F n)
  | mulOneRight (a : NCFormula F n)
  | leftDistrib (a b c : NCFormula F n)
  | rightDistrib (a b c : NCFormula F n)
  | constAdd (a b : F)
  | constMul (a b : F)
  | constComm (c : F) (a : NCFormula F n)
  | mulComm (a b : NCFormula F n)
  | refl (a : NCFormula F n)
  | symm (i : Nat)
  | trans (i j : Nat)
  | addCong (i j : Nat)
  | mulCong (i j : Nat)

/-- A single line in an arithmetic Frege proof deriving the equation `lhs = rhs` by `rule`. -/
structure ArithFregeLine (F : Type*) (n : Nat) : Type _ where
  lhs : NCFormula F n
  rhs : NCFormula F n
  rule : ArithFregeRule F n

/-- Local syntactic validity of line `k` inside a line sequence `lines` of an arithmetic Frege
proof. -/
def ArithFregeLineValid {F : Type*} [Ring F] {n : Nat}
    (lines : List (ArithFregeLine F n)) (k : Nat) (line : ArithFregeLine F n) : Prop :=
  match line.rule with
  | .addAssoc a b c => line.lhs = .add (.add a b) c /\ line.rhs = .add a (.add b c)
  | .addComm a b => line.lhs = .add a b /\ line.rhs = .add b a
  | .addZero a => line.lhs = .add a (.const 0) /\ line.rhs = a
  | .addNeg a => line.lhs = .add a (.mul (.const (-1)) a) /\ line.rhs = .const 0
  | .mulAssoc a b c => line.lhs = .mul (.mul a b) c /\ line.rhs = .mul a (.mul b c)
  | .mulOneLeft a => line.lhs = .mul (.const 1) a /\ line.rhs = a
  | .mulOneRight a => line.lhs = .mul a (.const 1) /\ line.rhs = a
  | .leftDistrib a b c => line.lhs = .mul a (.add b c) /\ line.rhs = .add (.mul a b) (.mul a c)
  | .rightDistrib a b c => line.lhs = .mul (.add a b) c /\ line.rhs = .add (.mul a c) (.mul b c)
  | .constAdd a b => line.lhs = .add (.const a) (.const b) /\ line.rhs = .const (a + b)
  | .constMul a b => line.lhs = .mul (.const a) (.const b) /\ line.rhs = .const (a * b)
  | .constComm c a => line.lhs = .mul (.const c) a /\ line.rhs = .mul a (.const c)
  | .mulComm a b => line.lhs = .mul a b /\ line.rhs = .mul b a
  | .refl a => line.lhs = a /\ line.rhs = a
  | .symm i =>
      i < k /\ exists hil : i < lines.length,
        line.lhs = (lines[i]'hil).rhs /\ line.rhs = (lines[i]'hil).lhs
  | .trans i j =>
      i < k /\ j < k /\
        exists hil : i < lines.length, exists hjl : j < lines.length,
          (lines[i]'hil).rhs = (lines[j]'hjl).lhs /\
          line.lhs = (lines[i]'hil).lhs /\ line.rhs = (lines[j]'hjl).rhs
  | .addCong i j =>
      i < k /\ j < k /\
        exists hil : i < lines.length, exists hjl : j < lines.length,
          line.lhs = .add (lines[i]'hil).lhs (lines[j]'hjl).lhs /\
          line.rhs = .add (lines[i]'hil).rhs (lines[j]'hjl).rhs
  | .mulCong i j =>
      i < k /\ j < k /\
        exists hil : i < lines.length, exists hjl : j < lines.length,
          line.lhs = .mul (lines[i]'hil).lhs (lines[j]'hjl).lhs /\
          line.rhs = .mul (lines[i]'hil).rhs (lines[j]'hjl).rhs

/-- A complete syntactic arithmetic Frege proof over `NCFormula F n`. -/
structure ArithFregeProof (F : Type*) [Ring F] (n : Nat) : Type _ where
  lines : List (ArithFregeLine F n)
  valid : forall (k : Nat) (hk : k < lines.length), ArithFregeLineValid lines k (lines[k]'hk)

/-- All multiplicative commutativity pairs `(a, b)` invoked by `.mulComm` lines in `pi`. -/
def ArithFregeProof.commPairs {F : Type*} [Ring F] {n : Nat}
    (pi : ArithFregeProof F n) : List (Prod (NCFormula F n) (NCFormula F n)) :=
  pi.lines.filterMap (fun l =>
    match l.rule with
    | .mulComm a b => some (a, b)
    | _ => none)

/-- Number of multiplicative commutativity rule invocations in `pi`. -/
def ArithFregeProof.commSteps {F : Type*} [Ring F] {n : Nat}
    (pi : ArithFregeProof F n) : Nat :=
  pi.commPairs.length

/-- The number of commutativity steps never exceeds the total line count. -/
theorem ArithFregeProof.commSteps_le_length {F : Type*} [Ring F] {n : Nat}
    (pi : ArithFregeProof F n) : pi.commSteps <= pi.lines.length := by
  unfold ArithFregeProof.commSteps ArithFregeProof.commPairs
  exact List.length_filterMap_le _ _

/-- `pi` proves `phi = 0` if some line of `pi` derives `(phi, .const 0)`. -/
def ArithFregeProof.ProvesZero {F : Type*} [Ring F] {n : Nat}
    (pi : ArithFregeProof F n) (phi : NCFormula F n) : Prop :=
  exists k : Nat, exists hk : k < pi.lines.length,
    (pi.lines[k]'hk).lhs = phi /\ (pi.lines[k]'hk).rhs = .const 0

/-- Every line `(lhs, rhs)` of an arithmetic Frege proof satisfies `lhs.eval - rhs.eval` in the
commutator ideal generated by the `pi.commSteps` commutativity steps of `pi`. -/
theorem arithFrege_line_mem_commIdeal {F : Type*} [CommRing F] {n : Nat}
    (pi : ArithFregeProof F n) :
    let genL : Fin pi.commSteps -> NCPoly F n := fun t => (pi.commPairs[t.val]'t.isLt).1.eval
    let genR : Fin pi.commSteps -> NCPoly F n := fun t => (pi.commPairs[t.val]'t.isLt).2.eval
    forall (k : Nat) (hk : k < pi.lines.length),
      InCommIdeal genL genR ((pi.lines[k]'hk).lhs.eval - (pi.lines[k]'hk).rhs.eval) := by
  intro genL genR k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      have hv := pi.valid k hk
      unfold ArithFregeLineValid at hv
      generalize hr : (pi.lines[k]'hk).rule = r at hv
      cases r with
      | addAssoc a b c =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval, add_assoc, sub_self]
          exact inTwoSidedIdeal_zero _
      | addComm a b =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval, add_comm, sub_self]
          exact inTwoSidedIdeal_zero _
      | addZero a =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval, ncConst, ncMonomial, MonoidAlgebra.single_zero,
            add_zero, sub_self]
          exact inTwoSidedIdeal_zero _
      | addNeg a =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval]
          have h0 : ncConst (0 : F) = (0 : NCPoly F n) := by
            simp [ncConst, ncMonomial]
          rw [h0, ncConst_mul_eq_ncScale, neg_ncScale, ncScale_eq_smul, one_smul,
            add_neg_cancel, sub_self]
          exact inTwoSidedIdeal_zero _
      | mulAssoc a b c =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval, mul_assoc, sub_self]
          exact inTwoSidedIdeal_zero _
      | mulOneLeft a =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval, ncConst_one, one_mul, sub_self]
          exact inTwoSidedIdeal_zero _
      | mulOneRight a =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval, ncConst_one, mul_one, sub_self]
          exact inTwoSidedIdeal_zero _
      | leftDistrib a b c =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval, mul_add, sub_self]
          exact inTwoSidedIdeal_zero _
      | rightDistrib a b c =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval, add_mul, sub_self]
          exact inTwoSidedIdeal_zero _
      | constAdd a b =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval, ncConst, ncMonomial, <- MonoidAlgebra.single_add, sub_self]
          exact inTwoSidedIdeal_zero _
      | constMul a b =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval, ncConst, ncMonomial_mul_ncMonomial, List.append_nil, sub_self]
          exact inTwoSidedIdeal_zero _
      | constComm c a =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval, ncConst_mul_eq_ncScale, mul_ncConst_eq_ncScale, sub_self]
          exact inTwoSidedIdeal_zero _
      | mulComm a b =>
          rw [hv.1, hv.2]
          simp only [NCFormula.eval]
          have hmem_pairs : Membership.mem pi.commPairs (a, b) := by
            unfold ArithFregeProof.commPairs
            rw [List.mem_filterMap]
            refine Exists.intro (pi.lines[k]'hk) (And.intro (List.getElem_mem hk) ?_)
            rw [hr]
          rw [List.mem_iff_getElem] at hmem_pairs
          cases hmem_pairs with
          | intro idx hidxPair =>
          cases hidxPair with
          | intro hidx heq =>
          have hgen := inTwoSidedIdeal_gen
            (fun t : Fin pi.commSteps => ncComm (genL t) (genR t)) (Fin.mk idx hidx)
          have hL : genL (Fin.mk idx hidx) = a.eval := by
            change (pi.commPairs[idx]'hidx).1.eval = a.eval
            rw [heq]
          have hR : genR (Fin.mk idx hidx) = b.eval := by
            change (pi.commPairs[idx]'hidx).2.eval = b.eval
            rw [heq]
          rw [hL, hR] at hgen
          exact hgen
      | refl a =>
          rw [hv.1, hv.2, sub_self]
          exact inTwoSidedIdeal_zero _
      | symm i =>
          cases hv with
          | intro hi hv1 =>
          cases hv1 with
          | intro hil hv2 =>
          rw [hv2.1, hv2.2]
          have hneg : (pi.lines[i]'hil).rhs.eval - (pi.lines[i]'hil).lhs.eval =
              -((pi.lines[i]'hil).lhs.eval - (pi.lines[i]'hil).rhs.eval) := by
            abel
          rw [hneg]
          exact inTwoSidedIdeal_neg (ih i hi hil)
      | trans i j =>
          cases hv with
          | intro hi hv1 =>
          cases hv1 with
          | intro hj hv2 =>
          cases hv2 with
          | intro hil hv3 =>
          cases hv3 with
          | intro hjl hv4 =>
          rw [hv4.2.1, hv4.2.2]
          have hsplit : (pi.lines[i]'hil).lhs.eval - (pi.lines[j]'hjl).rhs.eval =
              ((pi.lines[i]'hil).lhs.eval - (pi.lines[i]'hil).rhs.eval) +
              ((pi.lines[j]'hjl).lhs.eval - (pi.lines[j]'hjl).rhs.eval) := by
            rw [hv4.1]
            abel
          rw [hsplit]
          exact inTwoSidedIdeal_add (ih i hi hil) (ih j hj hjl)
      | addCong i j =>
          cases hv with
          | intro hi hv1 =>
          cases hv1 with
          | intro hj hv2 =>
          cases hv2 with
          | intro hil hv3 =>
          cases hv3 with
          | intro hjl hv4 =>
          rw [hv4.1, hv4.2]
          simp only [NCFormula.eval]
          have hsplit :
              ((pi.lines[i]'hil).lhs.eval + (pi.lines[j]'hjl).lhs.eval) -
              ((pi.lines[i]'hil).rhs.eval + (pi.lines[j]'hjl).rhs.eval) =
              ((pi.lines[i]'hil).lhs.eval - (pi.lines[i]'hil).rhs.eval) +
              ((pi.lines[j]'hjl).lhs.eval - (pi.lines[j]'hjl).rhs.eval) := by
            abel
          rw [hsplit]
          exact inTwoSidedIdeal_add (ih i hi hil) (ih j hj hjl)
      | mulCong i j =>
          cases hv with
          | intro hi hv1 =>
          cases hv1 with
          | intro hj hv2 =>
          cases hv2 with
          | intro hil hv3 =>
          cases hv3 with
          | intro hjl hv4 =>
          rw [hv4.1, hv4.2]
          simp only [NCFormula.eval]
          have hsplit :
              (pi.lines[i]'hil).lhs.eval * (pi.lines[j]'hjl).lhs.eval -
              (pi.lines[i]'hil).rhs.eval * (pi.lines[j]'hjl).rhs.eval =
              ((pi.lines[i]'hil).lhs.eval - (pi.lines[i]'hil).rhs.eval) *
                (pi.lines[j]'hjl).lhs.eval +
              (pi.lines[i]'hil).rhs.eval *
                ((pi.lines[j]'hjl).lhs.eval - (pi.lines[j]'hjl).rhs.eval) := by
            rw [sub_mul, mul_sub]
            abel
          rw [hsplit]
          exact inTwoSidedIdeal_add
            (inTwoSidedIdeal_mul_right _ (ih i hi hil))
            (inTwoSidedIdeal_mul_left _ (ih j hj hjl))

/-- **Observation 1 (Arithmetic Frege, Hrubes 2011, Section 4, p. 11):**
Any arithmetic Frege proof `pi` of `phi = 0` uses at least `commComplexity phi.eval`
multiplicative commutativity steps and hence at least `commComplexity phi.eval` proof lines. -/
theorem observation1_arithFrege_commComplexity_le {F : Type*} [CommRing F] {n : Nat}
    {phi : NCFormula F n} (pi : ArithFregeProof F n) (hpr : pi.ProvesZero phi) :
    ncToMvPoly phi.eval = 0 /\
    commComplexity phi.eval <= pi.commSteps /\
    pi.commSteps <= pi.lines.length := by
  cases hpr with
  | intro k hkPair =>
  cases hkPair with
  | intro hk heq =>
  have hmem := arithFrege_line_mem_commIdeal pi k hk
  rw [heq.1, heq.2] at hmem
  have h0 : (NCFormula.const (0 : F) : NCFormula F n).eval = 0 := by
    simp [NCFormula.eval, ncConst, ncMonomial]
  rw [h0, sub_zero] at hmem
  have hcomm : ncToMvPoly phi.eval = 0 := ncToMvPoly_eq_zero_of_inTwoSidedIdeal_comm hmem
  have hw : HasCommWitness pi.commSteps phi.eval :=
    Exists.intro _ (Exists.intro _ hmem)
  exact And.intro hcomm (And.intro (commComplexity_le_of_witness hw) pi.commSteps_le_length)

/-- Inference rules for shared-DAG arithmetic circuit Frege over `C : NCCircuit F n`. -/
inductive ArithCircuitFregeRule {F : Type*} {n : Nat} (C : NCCircuit F n) : Type where
  | ncRingLaw
  | mulComm (a b : Fin C.size)
  | symm (i : Nat)
  | trans (i j : Nat)
  | addCong (i j : Nat)
  | mulCong (i j : Nat)

/-- A proof line deriving gate equality `lhs = rhs` in a shared DAG `C : NCCircuit F n`. -/
structure ArithCircuitFregeLine {F : Type*} {n : Nat} (C : NCCircuit F n) : Type where
  lhs : Fin C.size
  rhs : Fin C.size
  rule : ArithCircuitFregeRule C

/-- Local validity of line `k` inside an arithmetic circuit Frege proof over `C`. -/
def ArithCircuitFregeLineValid {F : Type*} [Ring F] {n : Nat} (C : NCCircuit F n)
    (lines : List (ArithCircuitFregeLine C)) (k : Nat) (line : ArithCircuitFregeLine C) : Prop :=
  match line.rule with
  | .ncRingLaw => C.evalGate line.lhs = C.evalGate line.rhs
  | .mulComm a b =>
      exists ha1 : a.val < line.lhs.val, exists hb1 : b.val < line.lhs.val,
        exists hb2 : b.val < line.rhs.val, exists ha2 : a.val < line.rhs.val,
          C.gate line.lhs = .mul (Fin.mk a.val ha1) (Fin.mk b.val hb1) /\
          C.gate line.rhs = .mul (Fin.mk b.val hb2) (Fin.mk a.val ha2)
  | .symm i =>
      i < k /\ exists hil : i < lines.length,
        line.lhs = (lines[i]'hil).rhs /\ line.rhs = (lines[i]'hil).lhs
  | .trans i j =>
      i < k /\ j < k /\
        exists hil : i < lines.length, exists hjl : j < lines.length,
          (lines[i]'hil).rhs = (lines[j]'hjl).lhs /\
          line.lhs = (lines[i]'hil).lhs /\ line.rhs = (lines[j]'hjl).rhs
  | .addCong i j =>
      i < k /\ j < k /\
        exists hil : i < lines.length, exists hjl : j < lines.length,
          exists a1 b1 : Fin line.lhs.val, exists a2 b2 : Fin line.rhs.val,
            C.gate line.lhs = .add a1 b1 /\ C.gate line.rhs = .add a2 b2 /\
            a1.val = (lines[i]'hil).lhs.val /\ a2.val = (lines[i]'hil).rhs.val /\
            b1.val = (lines[j]'hjl).lhs.val /\ b2.val = (lines[j]'hjl).rhs.val
  | .mulCong i j =>
      i < k /\ j < k /\
        exists hil : i < lines.length, exists hjl : j < lines.length,
          exists a1 b1 : Fin line.lhs.val, exists a2 b2 : Fin line.rhs.val,
            C.gate line.lhs = .mul a1 b1 /\ C.gate line.rhs = .mul a2 b2 /\
            a1.val = (lines[i]'hil).lhs.val /\ a2.val = (lines[i]'hil).rhs.val /\
            b1.val = (lines[j]'hjl).lhs.val /\ b2.val = (lines[j]'hjl).rhs.val

/-- A shared-DAG arithmetic circuit Frege proof over `C : NCCircuit F n`. -/
structure ArithCircuitFregeProof {F : Type*} [Ring F] {n : Nat} (C : NCCircuit F n) : Type where
  lines : List (ArithCircuitFregeLine C)
  valid : forall (k : Nat) (hk : k < lines.length),
    ArithCircuitFregeLineValid C lines k (lines[k]'hk)

/-- Multiplicative commutativity gate pairs invoked in an arithmetic circuit Frege proof. -/
def ArithCircuitFregeProof.commPairs {F : Type*} [Ring F] {n : Nat} {C : NCCircuit F n}
    (pi : ArithCircuitFregeProof C) : List (Prod (Fin C.size) (Fin C.size)) :=
  pi.lines.filterMap (fun l =>
    match l.rule with
    | .mulComm a b => some (a, b)
    | _ => none)

/-- Number of multiplicative commutativity steps in an arithmetic circuit Frege proof. -/
def ArithCircuitFregeProof.commSteps {F : Type*} [Ring F] {n : Nat} {C : NCCircuit F n}
    (pi : ArithCircuitFregeProof C) : Nat :=
  pi.commPairs.length

/-- `pi` proves `C.evalOut = 0` if some line derives `C.out = z` for a zero constant gate `z`. -/
def ArithCircuitFregeProof.ProvesOutZero {F : Type*} [Ring F] {n : Nat} {C : NCCircuit F n}
    (pi : ArithCircuitFregeProof C) : Prop :=
  exists k : Nat, exists hk : k < pi.lines.length,
    (pi.lines[k]'hk).lhs = C.out /\ C.gate (pi.lines[k]'hk).rhs = .const 0

/-- **Observation 1 (Arithmetic Circuit Frege, Hrubes 2011, Section 4, p. 11):**
Any arithmetic circuit Frege proof `pi` of `C.out = 0` uses at least `commComplexity C.evalOut`
commutativity steps and hence at least `commComplexity C.evalOut` proof lines. -/
theorem observation1_arithCircuitFrege_commComplexity_le {F : Type*} [CommRing F] {n : Nat}
    {C : NCCircuit F n} (pi : ArithCircuitFregeProof C) (hpr : pi.ProvesOutZero) :
    ncToMvPoly C.evalOut = 0 /\
    commComplexity C.evalOut <= pi.commSteps /\
    pi.commSteps <= pi.lines.length := by
  let genL : Fin pi.commSteps -> NCPoly F n := fun t => C.evalGate (pi.commPairs[t.val]'t.isLt).1
  let genR : Fin pi.commSteps -> NCPoly F n := fun t => C.evalGate (pi.commPairs[t.val]'t.isLt).2
  have hline : forall (k : Nat) (hk : k < pi.lines.length),
      InCommIdeal genL genR
        (C.evalGate (pi.lines[k]'hk).lhs - C.evalGate (pi.lines[k]'hk).rhs) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        have hv := pi.valid k hk
        unfold ArithCircuitFregeLineValid at hv
        generalize hr : (pi.lines[k]'hk).rule = r at hv
        cases r with
        | ncRingLaw =>
            rw [hv, sub_self]
            exact inTwoSidedIdeal_zero _
        | mulComm a b =>
            cases hv with
            | intro ha1 hv1 =>
            cases hv1 with
            | intro hb1 hv2 =>
            cases hv2 with
            | intro hb2 hv3 =>
            cases hv3 with
            | intro ha2 hv4 =>
            rw [C.evalGate_mul _ _ _ hv4.1, C.evalGate_mul _ _ _ hv4.2]
            change InCommIdeal genL genR (ncComm (C.evalGate a) (C.evalGate b))
            have hmem_pairs : Membership.mem pi.commPairs (a, b) := by
              unfold ArithCircuitFregeProof.commPairs
              rw [List.mem_filterMap]
              refine Exists.intro (pi.lines[k]'hk) (And.intro (List.getElem_mem hk) ?_)
              rw [hr]
            rw [List.mem_iff_getElem] at hmem_pairs
            cases hmem_pairs with
            | intro idx hidxPair =>
            cases hidxPair with
            | intro hidx heq =>
            have hgen := inTwoSidedIdeal_gen
              (fun t : Fin pi.commSteps => ncComm (genL t) (genR t)) (Fin.mk idx hidx)
            have hL : genL (Fin.mk idx hidx) = C.evalGate a := by
              change C.evalGate (pi.commPairs[idx]'hidx).1 = C.evalGate a
              rw [heq]
            have hR : genR (Fin.mk idx hidx) = C.evalGate b := by
              change C.evalGate (pi.commPairs[idx]'hidx).2 = C.evalGate b
              rw [heq]
            rw [hL, hR] at hgen
            exact hgen
        | symm i =>
            cases hv with
            | intro hi hv1 =>
            cases hv1 with
            | intro hil hv2 =>
            rw [hv2.1, hv2.2]
            have hneg : C.evalGate (pi.lines[i]'hil).rhs - C.evalGate (pi.lines[i]'hil).lhs =
                -(C.evalGate (pi.lines[i]'hil).lhs - C.evalGate (pi.lines[i]'hil).rhs) := by
              abel
            rw [hneg]
            exact inTwoSidedIdeal_neg (ih i hi hil)
        | trans i j =>
            cases hv with
            | intro hi hv1 =>
            cases hv1 with
            | intro hj hv2 =>
            cases hv2 with
            | intro hil hv3 =>
            cases hv3 with
            | intro hjl hv4 =>
            rw [hv4.2.1, hv4.2.2]
            have hsplit : C.evalGate (pi.lines[i]'hil).lhs - C.evalGate (pi.lines[j]'hjl).rhs =
                (C.evalGate (pi.lines[i]'hil).lhs - C.evalGate (pi.lines[i]'hil).rhs) +
                (C.evalGate (pi.lines[j]'hjl).lhs - C.evalGate (pi.lines[j]'hjl).rhs) := by
              rw [hv4.1]
              abel
            rw [hsplit]
            exact inTwoSidedIdeal_add (ih i hi hil) (ih j hj hjl)
        | addCong i j =>
            cases hv with
            | intro hi hv1 =>
            cases hv1 with
            | intro hj hv2 =>
            cases hv2 with
            | intro hil hv3 =>
            cases hv3 with
            | intro hjl hv4 =>
            cases hv4 with
            | intro a1 hv5 =>
            cases hv5 with
            | intro b1 hv6 =>
            cases hv6 with
            | intro a2 hv7 =>
            cases hv7 with
            | intro b2 hv8 =>
            rw [C.evalGate_add _ a1 b1 hv8.1, C.evalGate_add _ a2 b2 hv8.2.1]
            have ha1 : Fin.mk a1.val (Nat.lt_trans a1.isLt (pi.lines[k]'hk).lhs.isLt) =
                (pi.lines[i]'hil).lhs := Fin.ext hv8.2.2.1
            have ha2 : Fin.mk a2.val (Nat.lt_trans a2.isLt (pi.lines[k]'hk).rhs.isLt) =
                (pi.lines[i]'hil).rhs := Fin.ext hv8.2.2.2.1
            have hb1 : Fin.mk b1.val (Nat.lt_trans b1.isLt (pi.lines[k]'hk).lhs.isLt) =
                (pi.lines[j]'hjl).lhs := Fin.ext hv8.2.2.2.2.1
            have hb2 : Fin.mk b2.val (Nat.lt_trans b2.isLt (pi.lines[k]'hk).rhs.isLt) =
                (pi.lines[j]'hjl).rhs := Fin.ext hv8.2.2.2.2.2
            rw [ha1, ha2, hb1, hb2]
            have hsplit :
                (C.evalGate (pi.lines[i]'hil).lhs + C.evalGate (pi.lines[j]'hjl).lhs) -
                (C.evalGate (pi.lines[i]'hil).rhs + C.evalGate (pi.lines[j]'hjl).rhs) =
                (C.evalGate (pi.lines[i]'hil).lhs - C.evalGate (pi.lines[i]'hil).rhs) +
                (C.evalGate (pi.lines[j]'hjl).lhs - C.evalGate (pi.lines[j]'hjl).rhs) := by
              abel
            rw [hsplit]
            exact inTwoSidedIdeal_add (ih i hi hil) (ih j hj hjl)
        | mulCong i j =>
            cases hv with
            | intro hi hv1 =>
            cases hv1 with
            | intro hj hv2 =>
            cases hv2 with
            | intro hil hv3 =>
            cases hv3 with
            | intro hjl hv4 =>
            cases hv4 with
            | intro a1 hv5 =>
            cases hv5 with
            | intro b1 hv6 =>
            cases hv6 with
            | intro a2 hv7 =>
            cases hv7 with
            | intro b2 hv8 =>
            rw [C.evalGate_mul _ a1 b1 hv8.1, C.evalGate_mul _ a2 b2 hv8.2.1]
            have ha1 : Fin.mk a1.val (Nat.lt_trans a1.isLt (pi.lines[k]'hk).lhs.isLt) =
                (pi.lines[i]'hil).lhs := Fin.ext hv8.2.2.1
            have ha2 : Fin.mk a2.val (Nat.lt_trans a2.isLt (pi.lines[k]'hk).rhs.isLt) =
                (pi.lines[i]'hil).rhs := Fin.ext hv8.2.2.2.1
            have hb1 : Fin.mk b1.val (Nat.lt_trans b1.isLt (pi.lines[k]'hk).lhs.isLt) =
                (pi.lines[j]'hjl).lhs := Fin.ext hv8.2.2.2.2.1
            have hb2 : Fin.mk b2.val (Nat.lt_trans b2.isLt (pi.lines[k]'hk).rhs.isLt) =
                (pi.lines[j]'hjl).rhs := Fin.ext hv8.2.2.2.2.2
            rw [ha1, ha2, hb1, hb2]
            have hsplit :
                C.evalGate (pi.lines[i]'hil).lhs * C.evalGate (pi.lines[j]'hjl).lhs -
                C.evalGate (pi.lines[i]'hil).rhs * C.evalGate (pi.lines[j]'hjl).rhs =
                (C.evalGate (pi.lines[i]'hil).lhs - C.evalGate (pi.lines[i]'hil).rhs) *
                  C.evalGate (pi.lines[j]'hjl).lhs +
                C.evalGate (pi.lines[i]'hil).rhs *
                  (C.evalGate (pi.lines[j]'hjl).lhs - C.evalGate (pi.lines[j]'hjl).rhs) := by
              rw [sub_mul, mul_sub]
              abel
            rw [hsplit]
            exact inTwoSidedIdeal_add
              (inTwoSidedIdeal_mul_right _ (ih i hi hil))
              (inTwoSidedIdeal_mul_left _ (ih j hj hjl))
  cases hpr with
  | intro k hkPair =>
  cases hkPair with
  | intro hk heq =>
  have hmem := hline k hk
  rw [heq.1, C.evalGate_const _ 0 heq.2] at hmem
  have h0 : ncConst (0 : F) = (0 : NCPoly F n) := by
    simp [ncConst, ncMonomial]
  rw [h0, sub_zero] at hmem
  have hcomm : ncToMvPoly C.evalOut = 0 := ncToMvPoly_eq_zero_of_inTwoSidedIdeal_comm hmem
  have hw : HasCommWitness pi.commSteps C.evalOut := Exists.intro genL (Exists.intro genR hmem)
  have hlen : pi.commSteps <= pi.lines.length := List.length_filterMap_le _ _
  exact And.intro hcomm (And.intro (commComplexity_le_of_witness hw) hlen)

/-! ### `GF(2)` (`ZMod 2`) Boolean Ring Identities, `R`, `Q*`, `M_2(F_2)`, and Observation 2 -/

/-- Every element of `ZMod 2` is either `0` or `1`. -/
theorem zmod2_cases (a : ZMod 2) : a = 0 \/ a = 1 := by
  cases a with
  | mk v hv =>
      have hv2 : v < 2 := hv
      cases v with
      | zero => exact Or.inl rfl
      | succ v' =>
          cases v' with
          | zero => exact Or.inr rfl
          | succ v'' => exact False.elim (by omega)

/-- In `ZMod 2`, `a + a = 0`. -/
theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  cases zmod2_cases a with
  | inl h => rw [h]; decide
  | inr h => rw [h]; decide

/-- In `ZMod 2`, `-a = a`. -/
theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  cases zmod2_cases a with
  | inl h => rw [h]; decide
  | inr h => rw [h]; decide

/-- In `ZMod 2`, `a * a + a = 0`. -/
theorem zmod2_sq_add_self (a : ZMod 2) : a * a + a = 0 := by
  cases zmod2_cases a with
  | inl h => rw [h]; decide
  | inr h => rw [h]; decide

/-- In `NCPoly (ZMod 2) n`, `f + f = 0`. -/
theorem ncPoly_zmod2_add_self {n : Nat} (f : NCPoly (ZMod 2) n) : f + f = 0 := by
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_add, ncCoeff_zero]
  exact zmod2_add_self (ncCoeff w f)

/-- In `NCPoly (ZMod 2) n`, `-f = f`. -/
theorem ncPoly_zmod2_neg {n : Nat} (f : NCPoly (ZMod 2) n) : -f = f := by
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_neg]
  exact zmod2_neg_eq (ncCoeff w f)

/-- In `NCPoly (ZMod 2) n`, subtraction coincides with addition. -/
theorem ncPoly_zmod2_sub {n : Nat} (f g : NCPoly (ZMod 2) n) : f - g = f + g := by
  rw [sub_eq_add_neg, ncPoly_zmod2_neg]

/-- Boolean idempotence polynomial `g^2 + g` in `NCPoly (ZMod 2) n`. -/
noncomputable def boolAx {n : Nat} (g : NCPoly (ZMod 2) n) : NCPoly (ZMod 2) n :=
  g * g + g

/-- **Identity (4) (Hrubes 2011, Section 4, p. 11):**
Over `GF(2)`, `(g + h)^2 + (g + h) = (g^2 + g) + (h^2 + h) + [g, h]`. -/
theorem gf2_identity_four {n : Nat} (g h : NCPoly (ZMod 2) n) :
    boolAx (g + h) = boolAx g + boolAx h + ncComm g h := by
  unfold boolAx ncComm
  rw [ncPoly_zmod2_sub, add_mul, mul_add, mul_add]
  abel

/-- Over `GF(2)`, every commutator `[g, h]` is a sum of three Boolean idempotence generators. -/
theorem ncComm_eq_boolAx_sum {n : Nat} (g h : NCPoly (ZMod 2) n) :
    ncComm g h = boolAx (g + h) + boolAx g + boolAx h := by
  have h4 := gf2_identity_four g h
  have hcancel : boolAx (g + h) + boolAx g + boolAx h =
      (boolAx g + boolAx g) + (boolAx h + boolAx h) + ncComm g h := by
    rw [h4]
    abel
  rw [hcancel, ncPoly_zmod2_add_self, ncPoly_zmod2_add_self, zero_add, zero_add]

/-- Over `GF(2)`, the Boolean idempotence polynomial of a product satisfies
`(g * h)^2 + g * h = g * [g, h] * h + (g^2 + g) * h^2 + g * (h^2 + h)`. -/
theorem boolAx_mul_eq {n : Nat} (g h : NCPoly (ZMod 2) n) :
    boolAx (g * h) = g * ncComm g h * h + boolAx g * (h * h) + g * boolAx h := by
  unfold boolAx ncComm
  rw [ncPoly_zmod2_sub]
  have hexp :
      g * (g * h + h * g) * h + (g * g + g) * (h * h) + g * (h * h + h) =
        (g * g * h * h + g * g * h * h) + (g * h * h + g * h * h) + (g * h * (g * h) + g * h) := by
    rw [mul_add, add_mul, add_mul, mul_add]
    simp only [mul_assoc]
    abel
  rw [hexp, ncPoly_zmod2_add_self, ncPoly_zmod2_add_self, zero_add, zero_add]

/-- A non-commutative polynomial `f : NCPoly (ZMod 2) n` is a Boolean tautology (in the
zero-vanishing algebraic encoding of Hrubes 2011, p. 11) if its commutative evaluation vanishes on
every `0/1` assignment `a : Fin n -> ZMod 2`. -/
def IsBoolTautology {n : Nat} (f : NCPoly (ZMod 2) n) : Prop :=
  forall a : Fin n -> ZMod 2, MvPolynomial.eval a (ncToMvPoly f) = 0

/-- Existence of `k` Boolean idempotence generators `g_t^2 + g_t` whose two-sided ideal contains
`f` (Hrubes 2011, p. 12, condition (i)). -/
def HasBoolIdealWitness {n : Nat} (k : Nat) (f : NCPoly (ZMod 2) n) : Prop :=
  exists g : Fin k -> NCPoly (ZMod 2) n, InTwoSidedIdeal (fun t => boolAx (g t)) f

/-- Boolean ideal complexity `R(f)` (Hrubes 2011, Section 4, p. 12). -/
noncomputable def boolIdealComplexity {n : Nat} (f : NCPoly (ZMod 2) n) : Nat :=
  open Classical in
  if h : exists k, HasBoolIdealWitness k f then Nat.find h else 0

/-- Combined generator family `[g_t, h_t]` (`t : Fin k`) and `x_i^2 + x_i` (`i : Fin n`). -/
noncomputable def boolCommGen {n k : Nat} (g h : Fin k -> NCPoly (ZMod 2) n) :
    Sum (Fin k) (Fin n) -> NCPoly (ZMod 2) n :=
  Sum.elim (fun t => ncComm (g t) (h t)) (fun i => boolAx (ncVar (ZMod 2) i))

/-- Existence of `k` commutators `[g_t, h_t]` which together with `x_i^2 + x_i` generate an ideal
containing `f` (Hrubes 2011, p. 12, condition (ii)). -/
def HasBoolCommWitness {n : Nat} (k : Nat) (f : NCPoly (ZMod 2) n) : Prop :=
  exists g h : Fin k -> NCPoly (ZMod 2) n, InTwoSidedIdeal (boolCommGen g h) f

/-- Boolean commutative complexity `Q*(f)` (Hrubes 2011, Section 4, p. 12). -/
noncomputable def boolCommComplexity {n : Nat} (f : NCPoly (ZMod 2) n) : Nat :=
  open Classical in
  if h : exists k, HasBoolCommWitness k f then Nat.find h else 0

/-- Upper-bound introduction lemma for `boolIdealComplexity`. -/
theorem boolIdealComplexity_le_of_witness {n k : Nat} {f : NCPoly (ZMod 2) n}
    (hw : HasBoolIdealWitness k f) : boolIdealComplexity f <= k := by
  classical
  have hex : exists m, HasBoolIdealWitness m f := Exists.intro k hw
  unfold boolIdealComplexity
  simp only [hex, dite_true]
  exact Nat.find_min' hex hw

/-- Upper-bound introduction lemma for `boolCommComplexity`. -/
theorem boolCommComplexity_le_of_witness {n k : Nat} {f : NCPoly (ZMod 2) n}
    (hw : HasBoolCommWitness k f) : boolCommComplexity f <= k := by
  classical
  have hex : exists m, HasBoolCommWitness m f := Exists.intro k hw
  unfold boolCommComplexity
  simp only [hex, dite_true]
  exact Nat.find_min' hex hw

/-- Every Boolean idempotence polynomial vanishes under commutative evaluation on `ZMod 2`. -/
theorem eval_ncToMvPoly_boolAx {n : Nat} (a : Fin n -> ZMod 2) (g : NCPoly (ZMod 2) n) :
    MvPolynomial.eval a (ncToMvPoly (boolAx g)) = 0 := by
  unfold boolAx
  rw [map_add, map_mul, map_add, map_mul]
  exact zmod2_sq_add_self (MvPolynomial.eval a (ncToMvPoly g))

/-- Soundness: `HasBoolIdealWitness k f` implies `IsBoolTautology f`. -/
theorem isBoolTautology_of_hasBoolIdealWitness {n k : Nat} {f : NCPoly (ZMod 2) n}
    (hw : HasBoolIdealWitness k f) : IsBoolTautology f := by
  intro a
  cases hw with
  | intro g hmem =>
  let phi : RingHom (NCPoly (ZMod 2) n) (ZMod 2) :=
    (MvPolynomial.eval a).comp ncToMvPoly.toRingHom
  have hG : forall t : Fin k, phi (boolAx (g t)) = 0 := fun t => eval_ncToMvPoly_boolAx a (g t)
  exact inTwoSidedIdeal_ringHom_eq_zero phi hG hmem

/-- Soundness: `HasBoolCommWitness k f` implies `IsBoolTautology f`. -/
theorem isBoolTautology_of_hasBoolCommWitness {n k : Nat} {f : NCPoly (ZMod 2) n}
    (hw : HasBoolCommWitness k f) : IsBoolTautology f := by
  intro a
  cases hw with
  | intro g hwg =>
  cases hwg with
  | intro h hmem =>
  let phi : RingHom (NCPoly (ZMod 2) n) (ZMod 2) :=
    (MvPolynomial.eval a).comp ncToMvPoly.toRingHom
  have hG : forall s : Sum (Fin k) (Fin n), phi (boolCommGen g h s) = 0 := by
    intro s
    cases s with
    | inl t =>
        change MvPolynomial.eval a (ncToMvPoly (ncComm (g t) (h t))) = 0
        rw [ncToMvPoly_ncComm, map_zero]
    | inr i =>
        exact eval_ncToMvPoly_boolAx a (ncVar (ZMod 2) i)
  exact inTwoSidedIdeal_ringHom_eq_zero phi hG hmem

/-- Remove consecutive equal variables from a word. -/
def dedupAdjacent {n : Nat} : List (Fin n) -> List (Fin n)
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if a = b then dedupAdjacent (b :: rest) else a :: dedupAdjacent (b :: rest)

/-- Canonical strictly increasing multilinear word associated to `w : List (Fin n)`. -/
def canonBoolWord {n : Nat} (w : List (Fin n)) : List (Fin n) :=
  dedupAdjacent (sortWord w)

/-- `dedupAdjacent` preserves element membership. -/
private theorem mem_dedupAdjacent_iff {n : Nat} :
    forall (l : List (Fin n)) (x : Fin n),
      Membership.mem (dedupAdjacent l) x <-> Membership.mem l x
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | a :: b :: rest, x => by
      unfold dedupAdjacent
      by_cases h : a = b
      . simp only [h, ite_true]
        rw [mem_dedupAdjacent_iff (b :: rest) x]
        constructor
        . intro hx
          exact List.mem_cons_of_mem b hx
        . intro hx
          rcases List.mem_cons.mp hx with rfl | htail
          . exact List.mem_cons_self
          . exact htail
      . simp only [h, ite_false]
        rw [List.mem_cons, List.mem_cons, mem_dedupAdjacent_iff (b :: rest) x]

/-- `dedupAdjacent` turns any non-decreasing list into a strictly increasing list. -/
private theorem dedupAdjacent_pairwise_lt {n : Nat} :
    forall (l : List (Fin n)),
      l.Pairwise (fun x y => x <= y) -> (dedupAdjacent l).Pairwise (fun x y => x < y)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, hpw => by
      unfold dedupAdjacent
      have htail : (b :: rest).Pairwise (fun x y => x <= y) := (List.pairwise_cons.mp hpw).2
      have hhead : forall y, Membership.mem (b :: rest) y -> a <= y := (List.pairwise_cons.mp hpw).1
      by_cases h : a = b
      . simp only [h, ite_true]
        exact dedupAdjacent_pairwise_lt (b :: rest) htail
      . simp only [h, ite_false]
        rw [List.pairwise_cons]
        refine And.intro ?_ (dedupAdjacent_pairwise_lt (b :: rest) htail)
        intro y hy
        have hymem : Membership.mem (b :: rest) y := (mem_dedupAdjacent_iff (b :: rest) y).mp hy
        have hab : a < b := lt_of_le_of_ne (hhead b List.mem_cons_self) h
        have hby : b <= y := by
          rcases List.mem_cons.mp hymem with hEq | hrest
          . rw [hEq]
          . exact (List.pairwise_cons.mp htail).1 y hrest
        exact lt_of_lt_of_le hab hby

/-- `canonBoolWord w` is strictly increasing. -/
private theorem canonBoolWord_pairwise_lt {n : Nat} (w : List (Fin n)) :
    (canonBoolWord w).Pairwise (fun x y => x < y) :=
  dedupAdjacent_pairwise_lt (sortWord w) (sortWord_pairwise w)

/-- `canonBoolWord w` has the same elements as `w`. -/
private theorem mem_canonBoolWord_iff {n : Nat} (w : List (Fin n)) (x : Fin n) :
    Membership.mem (canonBoolWord w) x <-> Membership.mem w x := by
  unfold canonBoolWord
  rw [mem_dedupAdjacent_iff]
  exact (sortWord_perm w).symm.mem_iff

/-- Two strictly increasing lists with the same elements are equal. -/
private theorem eq_of_pairwise_lt_of_mem_iff {n : Nat} :
    forall (l1 l2 : List (Fin n)),
      l1.Pairwise (fun x y => x < y) ->
      l2.Pairwise (fun x y => x < y) ->
      (forall x : Fin n, Membership.mem l1 x <-> Membership.mem l2 x) ->
      l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem =>
      False.elim (List.not_mem_nil ((hmem b).mpr List.mem_cons_self))
  | a :: _, [], _, _, hmem =>
      False.elim (List.not_mem_nil ((hmem a).mp List.mem_cons_self))
  | a :: as, b :: bs, h1, h2, hmem => by
      have ha_in : Membership.mem (b :: bs) a := (hmem a).mp List.mem_cons_self
      have hb_in : Membership.mem (a :: as) b := (hmem b).mpr List.mem_cons_self
      have hba : b <= a := by
        rcases List.mem_cons.mp ha_in with hEq | htail
        . rw [hEq]
        . exact le_of_lt ((List.pairwise_cons.mp h2).1 a htail)
      have hab : a <= b := by
        rcases List.mem_cons.mp hb_in with hEq | htail
        . rw [hEq]
        . exact le_of_lt ((List.pairwise_cons.mp h1).1 b htail)
      have heq : a = b := le_antisymm hab hba
      subst heq
      have htail_eq : as = bs := by
        apply eq_of_pairwise_lt_of_mem_iff as bs
          (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
        intro x
        constructor
        . intro hx
          have hlt : a < x := (List.pairwise_cons.mp h1).1 x hx
          have hmem2 := (hmem x).mp (List.mem_cons_of_mem a hx)
          rcases List.mem_cons.mp hmem2 with rfl | htail
          . exact False.elim (lt_irrefl x hlt)
          . exact htail
        . intro hx
          have hlt : a < x := (List.pairwise_cons.mp h2).1 x hx
          have hmem1 := (hmem x).mpr (List.mem_cons_of_mem a hx)
          rcases List.mem_cons.mp hmem1 with rfl | htail
          . exact False.elim (lt_irrefl x hlt)
          . exact htail
      rw [htail_eq]

/-- Collapsing adjacent duplicate variables changes a monomial by an element of
`I(x_0^2 + x_0, ..., x_{n-1}^2 + x_{n-1})`. -/
private theorem dedupAdjacent_monomial_sub_mem {n : Nat} :
    forall (l : List (Fin n)),
      InTwoSidedIdeal (fun i : Fin n => boolAx (ncVar (ZMod 2) i))
        (ncMonomial l (1 : ZMod 2) - ncMonomial (dedupAdjacent l) 1)
  | [] => by
      rw [dedupAdjacent, sub_self]
      exact inTwoSidedIdeal_zero _
  | [a] => by
      rw [dedupAdjacent, sub_self]
      exact inTwoSidedIdeal_zero _
  | a :: b :: rest => by
      unfold dedupAdjacent
      by_cases h : a = b
      . subst h
        simp only [ite_true]
        have hstep :
            ncMonomial (a :: a :: rest) (1 : ZMod 2) - ncMonomial (a :: rest) 1 =
              boolAx (ncVar (ZMod 2) a) * ncMonomial rest 1 := by
          unfold boolAx
          rw [ncPoly_zmod2_sub, add_mul]
          have h1 : ncVar (ZMod 2) a * ncVar (ZMod 2) a * ncMonomial rest (1 : ZMod 2) =
              ncMonomial (a :: a :: rest) 1 := by
            simp only [ncVar, ncMonomial_mul_ncMonomial, one_mul]
            rfl
          have h2 : ncVar (ZMod 2) a * ncMonomial rest (1 : ZMod 2) =
              ncMonomial (a :: rest) 1 := by
            simp only [ncVar, ncMonomial_mul_ncMonomial, one_mul]
            rfl
          rw [h1, h2]
        have hsplit :
            ncMonomial (a :: a :: rest) (1 : ZMod 2) - ncMonomial (dedupAdjacent (a :: rest)) 1 =
              (ncMonomial (a :: a :: rest) 1 - ncMonomial (a :: rest) 1) +
              (ncMonomial (a :: rest) 1 - ncMonomial (dedupAdjacent (a :: rest)) 1) := by
          abel
        rw [hsplit, hstep]
        exact inTwoSidedIdeal_add
          (inTwoSidedIdeal_mul_right _ (inTwoSidedIdeal_gen _ a))
          (dedupAdjacent_monomial_sub_mem (a :: rest))
      . simp only [h, ite_false]
        have h1 : forall u : List (Fin n),
            ncMonomial (a :: u) (1 : ZMod 2) = ncVar (ZMod 2) a * ncMonomial u 1 := by
          intro u
          simp only [ncVar, ncMonomial_mul_ncMonomial, one_mul]
          rfl
        rw [h1 (b :: rest), h1 (dedupAdjacent (b :: rest)), <- mul_sub]
        exact inTwoSidedIdeal_mul_left (ncVar (ZMod 2) a)
          (dedupAdjacent_monomial_sub_mem (b :: rest))

/-- Canonical multilinear normal form of a polynomial over `ZMod 2`. -/
noncomputable def boolCanonPoly {n : Nat} (f : NCPoly (ZMod 2) n) : NCPoly (ZMod 2) n :=
  Finset.sum f.coeff.support (fun m =>
    ncMonomial (canonBoolWord (FreeMonoid.toList m)) (f.coeff m))

/-- Every polynomial over `ZMod 2` differs from `boolCanonPoly f` by an element of
`I([x_i, x_j] (i < j), x_i^2 + x_i)`. -/
private theorem sub_boolCanonPoly_mem_pairBoolIdeal {n : Nat} (f : NCPoly (ZMod 2) n) :
    InTwoSidedIdeal (boolCommGen (pairCommLeft (ZMod 2) n) (pairCommRight (ZMod 2) n))
      (f - boolCanonPoly f) := by
  have hsub : f - boolCanonPoly f =
      Finset.sum f.coeff.support (fun m =>
        ncMonomial (FreeMonoid.toList m) (f.coeff m) -
          ncMonomial (canonBoolWord (FreeMonoid.toList m)) (f.coeff m)) := by
    rw [Finset.sum_sub_distrib, <- ncPoly_eq_sum_support f]
    rfl
  rw [hsub]
  apply inTwoSidedIdeal_sum
  intro m _
  have h1 : ncMonomial (FreeMonoid.toList m) (f.coeff m) =
      ncScale (f.coeff m) (ncMonomial (FreeMonoid.toList m) 1) := by
    rw [ncScale_ncMonomial, mul_one]
  have h2 : ncMonomial (canonBoolWord (FreeMonoid.toList m)) (f.coeff m) =
      ncScale (f.coeff m) (ncMonomial (canonBoolWord (FreeMonoid.toList m)) 1) := by
    rw [ncScale_ncMonomial, mul_one]
  rw [h1, h2, sub_eq_add_neg, <- ncScale_neg, <- ncScale_add_right, <- sub_eq_add_neg]
  apply inTwoSidedIdeal_ncScale (f.coeff m)
  have hsplit :
      ncMonomial (FreeMonoid.toList m) (1 : ZMod 2) -
        ncMonomial (canonBoolWord (FreeMonoid.toList m)) 1 =
      (ncMonomial (FreeMonoid.toList m) 1 - ncMonomial (sortWord (FreeMonoid.toList m)) 1) +
      (ncMonomial (sortWord (FreeMonoid.toList m)) 1 -
        ncMonomial (dedupAdjacent (sortWord (FreeMonoid.toList m))) 1) := by
    unfold canonBoolWord
    abel
  rw [hsplit]
  refine inTwoSidedIdeal_add ?_ ?_
  . have hperm := perm_monomial_sub_mem_pairCommIdeal (F := ZMod 2)
      (sortWord_perm (FreeMonoid.toList m))
    have hphi : (fun p : PairIdx n =>
        boolCommGen (pairCommLeft (ZMod 2) n) (pairCommRight (ZMod 2) n)
          (Sum.inl (pairIdxEquiv n p))) = pairCommGen (ZMod 2) n := by
      funext p
      simp [boolCommGen, pairCommLeft, pairCommRight, pairCommGen]
    rw [<- hphi] at hperm
    exact inTwoSidedIdeal_reindex (fun p : PairIdx n => Sum.inl (pairIdxEquiv n p)) hperm
  . have hdedup := dedupAdjacent_monomial_sub_mem (sortWord (FreeMonoid.toList m))
    exact inTwoSidedIdeal_reindex (fun i : Fin n => Sum.inr i) hdedup

/-- Every nonzero coefficient of `boolCanonPoly f` sits on a strictly increasing word. -/
private theorem boolCanonPoly_support_pairwise_lt {n : Nat} (f : NCPoly (ZMod 2) n)
    (w : List (Fin n)) (hw : Ne (ncCoeff w (boolCanonPoly f)) 0) :
    w.Pairwise (fun x y => x < y) := by
  unfold boolCanonPoly at hw
  rw [ncCoeff_sum] at hw
  have hex : exists m : FreeMonoid (Fin n),
      Membership.mem f.coeff.support m /\
      Ne (ncCoeff w (ncMonomial (canonBoolWord (FreeMonoid.toList m)) (f.coeff m))) 0 := by
    by_cases h : exists m : FreeMonoid (Fin n),
        Membership.mem f.coeff.support m /\
        Ne (ncCoeff w (ncMonomial (canonBoolWord (FreeMonoid.toList m)) (f.coeff m))) 0
    . exact h
    . exfalso
      apply hw
      apply Finset.sum_eq_zero
      intro m hm
      by_cases hz : ncCoeff w (ncMonomial (canonBoolWord (FreeMonoid.toList m)) (f.coeff m)) = 0
      . exact hz
      . exact False.elim (h (Exists.intro m (And.intro hm hz)))
  cases hex with
  | intro m hmPair =>
  cases hmPair with
  | intro _ hnz =>
  rw [ncCoeff_ncMonomial] at hnz
  by_cases heq : canonBoolWord (FreeMonoid.toList m) = w
  . rw [<- heq]
    exact canonBoolWord_pairwise_lt _
  . simp only [heq, ite_false] at hnz
    exact False.elim (hnz rfl)

/-- A strictly increasing list is duplicate-free (`Nodup`), hence its length equals the cardinality
of its `Finset` of elements. -/
private theorem pairwise_lt_nodup {n : Nat} {l : List (Fin n)}
    (hpw : l.Pairwise (fun x y => x < y)) : l.Nodup :=
  hpw.imp (fun h => ne_of_lt h)

/-- A multilinear polynomial supported exclusively on strictly increasing words that vanishes on all
`0/1` assignments over `ZMod 2` must be identically zero. -/
private theorem eq_zero_of_pairwise_lt_of_isBoolTautology {n : Nat} (g : NCPoly (ZMod 2) n)
    (hsupp : forall w : List (Fin n), Ne (ncCoeff w g) 0 -> w.Pairwise (fun x y => x < y))
    (htaut : IsBoolTautology g) : g = 0 := by
  have hlen : forall (k : Nat) (w : List (Fin n)), w.length = k -> ncCoeff w g = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro w hwk
        by_cases hpw : w.Pairwise (fun x y => x < y)
        . let a : Fin n -> ZMod 2 := fun i => if Membership.mem w i then 1 else 0
          have heval : MvPolynomial.eval a (ncToMvPoly g) = 0 := htaut a
          have hexp : MvPolynomial.eval a (ncToMvPoly g) = ncCoeff w g := by
            conv_lhs => rw [ncPoly_eq_sum_support g]
            rw [map_sum, map_sum]
            have hterm : forall m : FreeMonoid (Fin n),
                MvPolynomial.eval a (ncToMvPoly (ncMonomial (FreeMonoid.toList m) (g.coeff m))) =
                  g.coeff m * ((FreeMonoid.toList m).map a).prod := by
              intro m
              rw [ncToMvPoly_ncMonomial, map_mul, MvPolynomial.eval_C, map_list_prod]
              congr 1
              rw [List.map_map]
              congr 1
              apply List.map_congr_left
              intro x _
              simp
            have hprod_one : forall u : List (Fin n),
                (forall x, Membership.mem u x -> Membership.mem w x) -> (u.map a).prod = 1 := by
              intro u
              induction u with
              | nil => intro _; simp
              | cons b t iht =>
                  intro hall
                  rw [List.map_cons, List.prod_cons]
                  have hb : Membership.mem w b := hall b List.mem_cons_self
                  have ht : forall x, Membership.mem t x -> Membership.mem w x :=
                    fun x hx => hall x (List.mem_cons_of_mem b hx)
                  rw [iht ht]
                  dsimp only [a]
                  simp only [hb, ite_true, one_mul]
            have hprod_zero : forall u : List (Fin n),
                Not (forall x, Membership.mem u x -> Membership.mem w x) -> (u.map a).prod = 0 := by
              intro u
              induction u with
              | nil =>
                  intro hnot
                  exact False.elim (hnot (fun _ hx => False.elim (List.not_mem_nil hx)))
              | cons b t iht =>
                  intro hnot
                  rw [List.map_cons, List.prod_cons]
                  by_cases hb : Membership.mem w b
                  . have hnt : Not (forall x, Membership.mem t x -> Membership.mem w x) := by
                      intro ht
                      apply hnot
                      intro x hx
                      rcases List.mem_cons.mp hx with hEq | hxt
                      . rw [hEq]; exact hb
                      . exact ht x hxt
                    rw [iht hnt, mul_zero]
                  . dsimp only [a]
                    simp only [hb, ite_false, zero_mul]
            have hvanish : forall m : FreeMonoid (Fin n),
                Membership.mem g.coeff.support m ->
                Ne m (FreeMonoid.ofList w) ->
                MvPolynomial.eval a (ncToMvPoly (ncMonomial (FreeMonoid.toList m) (g.coeff m))) = 0 := by
              intro m hm hne
              rw [hterm]
              by_cases hsub : forall x, Membership.mem (FreeMonoid.toList m) x -> Membership.mem w x
              . rw [hprod_one _ hsub, mul_one]
                have hnz : Ne (ncCoeff (FreeMonoid.toList m) g) 0 :=
                  Finsupp.mem_support_iff.mp hm
                have hpw_m : (FreeMonoid.toList m).Pairwise (fun x y => x < y) :=
                  hsupp (FreeMonoid.toList m) hnz
                have hle : (FreeMonoid.toList m).length <= w.length := by
                  have hsub_fs : (FreeMonoid.toList m).toFinset <= w.toFinset := by
                    intro x hx
                    rw [List.mem_toFinset] at hx
                    rw [List.mem_toFinset]
                    exact hsub x hx
                  have hcard := Finset.card_le_card hsub_fs
                  rw [List.toFinset_card_of_nodup (pairwise_lt_nodup hpw_m),
                    List.toFinset_card_of_nodup (pairwise_lt_nodup hpw)] at hcard
                  exact hcard
                by_cases hlt : (FreeMonoid.toList m).length < w.length
                . exact ih (FreeMonoid.toList m).length (by omega) (FreeMonoid.toList m) rfl
                . have hlen_eq : (FreeMonoid.toList m).length = w.length := by omega
                  have hfs_eq : (FreeMonoid.toList m).toFinset = w.toFinset := by
                    apply Finset.eq_of_subset_of_card_le
                    . intro x hx
                      rw [List.mem_toFinset] at hx
                      rw [List.mem_toFinset]
                      exact hsub x hx
                    . rw [List.toFinset_card_of_nodup (pairwise_lt_nodup hpw_m),
                        List.toFinset_card_of_nodup (pairwise_lt_nodup hpw), hlen_eq]
                  have hmem_iff : forall x, Membership.mem (FreeMonoid.toList m) x <->
                      Membership.mem w x := by
                    intro x
                    rw [<- List.mem_toFinset, <- List.mem_toFinset, hfs_eq]
                  have hlist_eq : FreeMonoid.toList m = w :=
                    eq_of_pairwise_lt_of_mem_iff _ _ hpw_m hpw hmem_iff
                  exfalso
                  apply hne
                  rw [<- hlist_eq]
                  rfl
              . rw [hprod_zero _ hsub, mul_zero]
            by_cases hmem : Membership.mem g.coeff.support (FreeMonoid.ofList w)
            . rw [Finset.sum_eq_single (FreeMonoid.ofList w)]
              . rw [hterm]
                have hto : FreeMonoid.toList (FreeMonoid.ofList w) = w := rfl
                rw [hto, hprod_one w (fun _ hx => hx), mul_one]
                rfl
              . exact hvanish
              . intro hn; exact False.elim (hn hmem)
            . have hz : ncCoeff w g = 0 := Finsupp.notMem_support_iff.mp hmem
              rw [hz]
              apply Finset.sum_eq_zero
              intro m hm
              have hne : Ne m (FreeMonoid.ofList w) := by
                intro heq
                apply hmem
                rw [<- heq]
                exact hm
              exact hvanish m hm hne
          rw [<- hexp, heval]
        . by_cases hz : ncCoeff w g = 0
          . exact hz
          . exact False.elim (hpw (hsupp w hz))
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_zero]
  exact hlen w.length w rfl

/-- **Boolean Tautology Ideal Characterization (Hrubes 2011, Section 4, p. 12):**
`f : NCPoly (ZMod 2) n` is a Boolean tautology iff `f` lies in the two-sided ideal generated by
all pairwise variable commutators `[x_i, x_j]` (`i < j`) and `x_i^2 + x_i`. -/
theorem isBoolTautology_iff_mem_pairBoolIdeal {n : Nat} (f : NCPoly (ZMod 2) n) :
    IsBoolTautology f <->
      InTwoSidedIdeal (boolCommGen (pairCommLeft (ZMod 2) n) (pairCommRight (ZMod 2) n)) f := by
  constructor
  . intro htaut
    have hdiff := sub_boolCanonPoly_mem_pairBoolIdeal f
    have hdiff_taut : IsBoolTautology (f - boolCanonPoly f) :=
      isBoolTautology_of_hasBoolCommWitness
        (Exists.intro (pairCommLeft (ZMod 2) n) (Exists.intro (pairCommRight (ZMod 2) n) hdiff))
    have hcanon_taut : IsBoolTautology (boolCanonPoly f) := by
      intro a
      have hd := hdiff_taut a
      rw [map_sub, map_sub, htaut a, zero_sub, neg_eq_zero] at hd
      exact hd
    have hcanon_zero : boolCanonPoly f = 0 :=
      eq_zero_of_pairwise_lt_of_isBoolTautology (boolCanonPoly f)
        (boolCanonPoly_support_pairwise_lt f) hcanon_taut
    rw [hcanon_zero, sub_zero] at hdiff
    exact hdiff
  . intro hmem
    exact isBoolTautology_of_hasBoolCommWitness
      (Exists.intro (pairCommLeft (ZMod 2) n) (Exists.intro (pairCommRight (ZMod 2) n) hmem))

/-- Generic upper bound `Q*(f) <= C(n, 2)` for every Boolean tautology `f` over `ZMod 2`
(Hrubes 2011, Section 4, p. 12). -/
theorem boolCommComplexity_le_choose_two {n : Nat} {f : NCPoly (ZMod 2) n}
    (htaut : IsBoolTautology f) :
    boolCommComplexity f <= n.choose 2 := by
  have hmem := (isBoolTautology_iff_mem_pairBoolIdeal f).mp htaut
  exact boolCommComplexity_le_of_witness
    (Exists.intro (pairCommLeft (ZMod 2) n) (Exists.intro (pairCommRight (ZMod 2) n) hmem))

/-- Every `HasBoolCommWitness k f` converts via Identity (4) to a `HasBoolIdealWitness (3 * k + n) f`. -/
theorem hasBoolIdealWitness_of_hasBoolCommWitness {n k : Nat} {f : NCPoly (ZMod 2) n}
    (hw : HasBoolCommWitness k f) : HasBoolIdealWitness (3 * k + n) f := by
  cases hw with
  | intro g hwg =>
  cases hwg with
  | intro h hmem =>
  let e : Equiv (Sum (Prod (Fin 3) (Fin k)) (Fin n)) (Fin (3 * k + n)) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin n))).trans finSumFinEquiv
  let G : Fin (3 * k + n) -> NCPoly (ZMod 2) n := fun idx =>
    match e.symm idx with
    | Sum.inl p =>
        if p.1.val = 0 then g p.2 + h p.2
        else if p.1.val = 1 then g p.2
        else h p.2
    | Sum.inr i => ncVar (ZMod 2) i
  refine Exists.intro G ?_
  apply inTwoSidedIdeal_trans _ hmem
  intro s
  cases s with
  | inl t =>
      change InTwoSidedIdeal (fun idx => boolAx (G idx)) (ncComm (g t) (h t))
      rw [ncComm_eq_boolAx_sum]
      have h0 : InTwoSidedIdeal (fun idx => boolAx (G idx)) (boolAx (g t + h t)) := by
        have hgen := inTwoSidedIdeal_gen (fun idx => boolAx (G idx))
          (e (Sum.inl (Fin.mk 0 (by decide), t)))
        have heq : G (e (Sum.inl (Fin.mk 0 (by decide), t))) = g t + h t := by
          simp [G]
        rw [heq] at hgen
        exact hgen
      have h1 : InTwoSidedIdeal (fun idx => boolAx (G idx)) (boolAx (g t)) := by
        have hgen := inTwoSidedIdeal_gen (fun idx => boolAx (G idx))
          (e (Sum.inl (Fin.mk 1 (by decide), t)))
        have heq : G (e (Sum.inl (Fin.mk 1 (by decide), t))) = g t := by
          simp [G]
        rw [heq] at hgen
        exact hgen
      have h2 : InTwoSidedIdeal (fun idx => boolAx (G idx)) (boolAx (h t)) := by
        have hgen := inTwoSidedIdeal_gen (fun idx => boolAx (G idx))
          (e (Sum.inl (Fin.mk 2 (by decide), t)))
        have heq : G (e (Sum.inl (Fin.mk 2 (by decide), t))) = h t := by
          simp [G]
        rw [heq] at hgen
        exact hgen
      exact inTwoSidedIdeal_add (inTwoSidedIdeal_add h0 h1) h2
  | inr i =>
      change InTwoSidedIdeal (fun idx => boolAx (G idx)) (boolAx (ncVar (ZMod 2) i))
      have hgen := inTwoSidedIdeal_gen (fun idx => boolAx (G idx)) (e (Sum.inr i))
      have heq : G (e (Sum.inr i)) = ncVar (ZMod 2) i := by
        simp [G]
      rw [heq] at hgen
      exact hgen

/-- **Identity (4) Complexity Bridge (`R(f) <= 3 * Q*(f) + n`, Hrubes 2011, p. 12):**
Unconditionally for every `f : NCPoly (ZMod 2) n`,
`boolIdealComplexity f <= 3 * boolCommComplexity f + n`. -/
theorem boolIdealComplexity_le_three_mul_add_n {n : Nat} (f : NCPoly (ZMod 2) n) :
    boolIdealComplexity f <= 3 * boolCommComplexity f + n := by
  classical
  by_cases h : exists k, HasBoolCommWitness k f
  . have hw : HasBoolCommWitness (boolCommComplexity f) f := by
      unfold boolCommComplexity
      simp only [h, dite_true]
      exact Nat.find_spec h
    exact boolIdealComplexity_le_of_witness (hasBoolIdealWitness_of_hasBoolCommWitness hw)
  . have hno : Not (exists k, HasBoolIdealWitness k f) := by
      intro hex
      cases hex with
      | intro k hk =>
      have htaut := isBoolTautology_of_hasBoolIdealWitness hk
      have hmem := (isBoolTautology_iff_mem_pairBoolIdeal f).mp htaut
      exact h (Exists.intro (n.choose 2)
        (Exists.intro (pairCommLeft (ZMod 2) n) (Exists.intro (pairCommRight (ZMod 2) n) hmem)))
    unfold boolIdealComplexity
    simp only [hno, dite_false]
    exact Nat.zero_le _

/-- **Tight Pairwise Boolean Ideal Bound (`R(f) <= C(n, 2) + n`, Hrubes 2011, p. 12):**
Using Identity (4) on pairs `(x_i, x_j)` shares the `n` variable generators `x_i^2 + x_i`, so
every Boolean tautology satisfies `boolIdealComplexity f <= n.choose 2 + n`. -/
theorem boolIdealComplexity_le_choose_two_add_n {n : Nat} {f : NCPoly (ZMod 2) n}
    (htaut : IsBoolTautology f) :
    boolIdealComplexity f <= n.choose 2 + n := by
  have hmem := (isBoolTautology_iff_mem_pairBoolIdeal f).mp htaut
  let e : Equiv (Sum (Fin (n.choose 2)) (Fin n)) (Fin (n.choose 2 + n)) := finSumFinEquiv
  let G : Fin (n.choose 2 + n) -> NCPoly (ZMod 2) n := fun idx =>
    match e.symm idx with
    | Sum.inl t => pairCommLeft (ZMod 2) n t + pairCommRight (ZMod 2) n t
    | Sum.inr i => ncVar (ZMod 2) i
  apply boolIdealComplexity_le_of_witness (Exists.intro G ?_)
  apply inTwoSidedIdeal_trans _ hmem
  intro s
  cases s with
  | inl t =>
      change InTwoSidedIdeal (fun idx => boolAx (G idx))
        (ncComm (pairCommLeft (ZMod 2) n t) (pairCommRight (ZMod 2) n t))
      rw [ncComm_eq_boolAx_sum]
      have h0 : InTwoSidedIdeal (fun idx => boolAx (G idx))
          (boolAx (pairCommLeft (ZMod 2) n t + pairCommRight (ZMod 2) n t)) := by
        have hgen := inTwoSidedIdeal_gen (fun idx => boolAx (G idx)) (e (Sum.inl t))
        have heq : G (e (Sum.inl t)) = pairCommLeft (ZMod 2) n t + pairCommRight (ZMod 2) n t := by
          simp [G]
        rw [heq] at hgen
        exact hgen
      have h1 : InTwoSidedIdeal (fun idx => boolAx (G idx))
          (boolAx (pairCommLeft (ZMod 2) n t)) := by
        have hgen := inTwoSidedIdeal_gen (fun idx => boolAx (G idx))
          (e (Sum.inr ((pairIdxEquiv n).symm t).val.1))
        have heq : G (e (Sum.inr ((pairIdxEquiv n).symm t).val.1)) =
            pairCommLeft (ZMod 2) n t := by
          simp [G, pairCommLeft]
        rw [heq] at hgen
        exact hgen
      have h2 : InTwoSidedIdeal (fun idx => boolAx (G idx))
          (boolAx (pairCommRight (ZMod 2) n t)) := by
        have hgen := inTwoSidedIdeal_gen (fun idx => boolAx (G idx))
          (e (Sum.inr ((pairIdxEquiv n).symm t).val.2))
        have heq : G (e (Sum.inr ((pairIdxEquiv n).symm t).val.2)) =
            pairCommRight (ZMod 2) n t := by
          simp [G, pairCommRight]
        rw [heq] at hgen
        exact hgen
      exact inTwoSidedIdeal_add (inTwoSidedIdeal_add h0 h1) h2
  | inr i =>
      change InTwoSidedIdeal (fun idx => boolAx (G idx)) (boolAx (ncVar (ZMod 2) i))
      have hgen := inTwoSidedIdeal_gen (fun idx => boolAx (G idx)) (e (Sum.inr i))
      have heq : G (e (Sum.inr i)) = ncVar (ZMod 2) i := by
        simp [G]
      rw [heq] at hgen
      exact hgen

/-- Idempotent matrix `A = [[1, 0], [0, 0]]` over `ZMod 2` witnessing non-commutativity of
Boolean-ring quotients. -/
def matA : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  fun i j => if i.val = 0 /\ j.val = 0 then 1 else 0

/-- Idempotent matrix `B = [[1, 1], [0, 0]]` over `ZMod 2` with `A^2 + A = B^2 + B = 0` and
`(A + B)^2 + (A + B) != 0`. -/
def matB : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  fun i _ => if i.val = 0 then 1 else 0

/-- `ZMod 2`-algebra homomorphism from `NCPoly (ZMod 2) 2` into `M_2(ZMod 2)` sending
`x_0 |-> matA` and `x_1 |-> matB`. -/
noncomputable def m2GF2Hom :
    AlgHom (ZMod 2) (NCPoly (ZMod 2) 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  MonoidAlgebra.lift (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) (FreeMonoid (Fin 2))
    (FreeMonoid.lift (fun i : Fin 2 => if i.val = 0 then matA else matB))

/-- Every index in `Fin 2` is `0` or `1`. -/
private theorem fin2_cases (i : Fin 2) : i = 0 \/ i = 1 := by
  have hv : i.val < 2 := i.isLt
  cases i with
  | mk v hv' =>
      cases v with
      | zero => exact Or.inl rfl
      | succ v' =>
          cases v' with
          | zero => exact Or.inr rfl
          | succ _ => exact False.elim (by omega)

/-- `matA * matA + matA = 0` in `M_2(ZMod 2)`. -/
private theorem matA_boolAx_zero : matA * matA + matA = 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two, matA]
  cases fin2_cases i with
  | inl hi =>
      subst hi
      cases fin2_cases j with
      | inl hj => subst hj; decide
      | inr hj => subst hj; decide
  | inr hi =>
      subst hi
      cases fin2_cases j with
      | inl hj => subst hj; decide
      | inr hj => subst hj; decide

/-- `matB * matB + matB = 0` in `M_2(ZMod 2)`. -/
private theorem matB_boolAx_zero : matB * matB + matB = 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two, matB]
  cases fin2_cases i with
  | inl hi =>
      subst hi
      cases fin2_cases j with
      | inl hj => subst hj; decide
      | inr hj => subst hj; decide
  | inr hi =>
      subst hi
      cases fin2_cases j with
      | inl hj => subst hj; decide
      | inr hj => subst hj; decide

/-- `(matA + matB)^2 + (matA + matB)` has `(0, 1)` entry equal to `1 != 0` in `ZMod 2`. -/
private theorem matAB_boolAx_ne_zero :
    Ne ((matA + matB) * (matA + matB) + (matA + matB)) 0 := by
  intro hzero
  have h01 := congrFun (congrFun hzero (0 : Fin 2)) (1 : Fin 2)
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two,
    matA, matB] at h01
  revert h01
  decide

/-- **Non-Membership Witness over `M_2(F_2)` (Hrubes 2011, Section 4, p. 11):**
The Boolean tautology `(x_0 + x_1)^2 + (x_0 + x_1)` does NOT lie in the two-sided ideal
`I(x_0^2 + x_0, x_1^2 + x_1)`, and satisfies exact complexities `Q* = 1` and `R = 1`. -/
theorem m2_gf2_non_membership_witness :
    let x0 : NCPoly (ZMod 2) 2 := ncVar (ZMod 2) (0 : Fin 2)
    let x1 : NCPoly (ZMod 2) 2 := ncVar (ZMod 2) (1 : Fin 2)
    let f : NCPoly (ZMod 2) 2 := boolAx (x0 + x1)
    IsBoolTautology f /\
    Not (InTwoSidedIdeal (fun j : Fin 2 => boolAx (ncVar (ZMod 2) j)) f) /\
    boolCommComplexity f = 1 /\
    boolIdealComplexity f = 1 := by
  intro x0 x1 f
  have hvar0 : m2GF2Hom x0 = matA := by
    simp [m2GF2Hom, x0, ncVar, ncMonomial]
  have hvar1 : m2GF2Hom x1 = matB := by
    simp [m2GF2Hom, x1, ncVar, ncMonomial]
  have htaut : IsBoolTautology f := fun a => eval_ncToMvPoly_boolAx a (x0 + x1)
  have hnot : Not (InTwoSidedIdeal (fun j : Fin 2 => boolAx (ncVar (ZMod 2) j)) f) := by
    intro hmem
    have hG : forall j : Fin 2, m2GF2Hom.toRingHom (boolAx (ncVar (ZMod 2) j)) = 0 := by
      intro j
      cases j with
      | mk jv hjv =>
          cases jv with
          | zero =>
              change m2GF2Hom (boolAx x0) = 0
              unfold boolAx
              rw [map_add, map_mul, hvar0]
              exact matA_boolAx_zero
          | succ jv' =>
              cases jv' with
              | zero =>
                  change m2GF2Hom (boolAx x1) = 0
                  unfold boolAx
                  rw [map_add, map_mul, hvar1]
                  exact matB_boolAx_zero
              | succ _ => exact False.elim (by omega)
    have hzero := inTwoSidedIdeal_ringHom_eq_zero m2GF2Hom.toRingHom hG hmem
    change m2GF2Hom (boolAx (x0 + x1)) = 0 at hzero
    unfold boolAx at hzero
    rw [map_add, map_mul, map_add, hvar0, hvar1] at hzero
    exact matAB_boolAx_ne_zero hzero
  have hQle : boolCommComplexity f <= 1 := by
    apply boolCommComplexity_le_of_witness
    refine Exists.intro (fun _ : Fin 1 => x0) (Exists.intro (fun _ : Fin 1 => x1) ?_)
    change InTwoSidedIdeal (boolCommGen (fun _ : Fin 1 => x0) (fun _ : Fin 1 => x1))
      (boolAx (x0 + x1))
    rw [gf2_identity_four]
    have h0 := inTwoSidedIdeal_gen
      (boolCommGen (fun _ : Fin 1 => x0) (fun _ : Fin 1 => x1)) (Sum.inr (0 : Fin 2))
    have h1 := inTwoSidedIdeal_gen
      (boolCommGen (fun _ : Fin 1 => x0) (fun _ : Fin 1 => x1)) (Sum.inr (1 : Fin 2))
    have hc := inTwoSidedIdeal_gen
      (boolCommGen (fun _ : Fin 1 => x0) (fun _ : Fin 1 => x1)) (Sum.inl (0 : Fin 1))
    exact inTwoSidedIdeal_add (inTwoSidedIdeal_add h0 h1) hc
  have hQge : 1 <= boolCommComplexity f := by
    classical
    have hex : exists k, HasBoolCommWitness k f :=
      Exists.intro (Nat.choose 2 2)
        (Exists.intro (pairCommLeft (ZMod 2) 2)
          (Exists.intro (pairCommRight (ZMod 2) 2)
            ((isBoolTautology_iff_mem_pairBoolIdeal f).mp htaut)))
    unfold boolCommComplexity
    simp only [hex, dite_true]
    by_cases h0 : Nat.find hex = 0
    . exfalso
      have hw0 : HasBoolCommWitness 0 f :=
        Eq.mp (congrArg (fun k => HasBoolCommWitness k f) h0) (Nat.find_spec hex)
      cases hw0 with
      | intro g hwg =>
      cases hwg with
      | intro h hmem0 =>
      apply hnot
      apply inTwoSidedIdeal_trans _ hmem0
      intro s
      cases s with
      | inl t => exact Fin.elim0 t
      | inr j => exact inTwoSidedIdeal_gen _ j
    . omega
  have hRle : boolIdealComplexity f <= 1 := by
    apply boolIdealComplexity_le_of_witness
    refine Exists.intro (fun _ : Fin 1 => x0 + x1) ?_
    exact inTwoSidedIdeal_gen _ (0 : Fin 1)
  have hRge : 1 <= boolIdealComplexity f := by
    classical
    have hex : exists k, HasBoolIdealWitness k f :=
      Exists.intro 1 (Exists.intro (fun _ : Fin 1 => x0 + x1) (inTwoSidedIdeal_gen _ (0 : Fin 1)))
    unfold boolIdealComplexity
    simp only [hex, dite_true]
    by_cases h0 : Nat.find hex = 0
    . exfalso
      have hw0 : HasBoolIdealWitness 0 f :=
        Eq.mp (congrArg (fun k => HasBoolIdealWitness k f) h0) (Nat.find_spec hex)
      cases hw0 with
      | intro g hmem0 =>
      cases hmem0 with
      | intro terms hterms =>
      cases terms with
      | nil =>
          simp only [List.map_nil, List.sum_nil] at hterms
          apply matAB_boolAx_ne_zero
          have hm := congrArg m2GF2Hom hterms
          change m2GF2Hom (boolAx (x0 + x1)) = m2GF2Hom 0 at hm
          unfold boolAx at hm
          rw [map_add, map_mul, map_add, hvar0, hvar1, map_zero] at hm
          exact hm
      | cons t _ => exact Fin.elim0 t.1
    . omega
  refine And.intro htaut (And.intro hnot (And.intro ?_ ?_))
  . omega
  . omega

/-- Inference rules for `GF(2)` circuit Extended Frege over a shared DAG `C : NCCircuit (ZMod 2) n`
(where DAG gates natively represent Extended Frege extension variables). -/
inductive GF2ExtFregeRule {n : Nat} (C : NCCircuit (ZMod 2) n) : Type where
  | ncRingLaw
  | mulComm (a b : Fin C.size)
  | boolIdem (g sq : Fin C.size)
  | symm (i : Nat)
  | trans (i j : Nat)
  | addCong (i j : Nat)
  | mulCong (i j : Nat)

/-- A proof line deriving gate equality `lhs = rhs` in a `GF(2)` Extended Frege proof. -/
structure GF2ExtFregeLine {n : Nat} (C : NCCircuit (ZMod 2) n) : Type where
  lhs : Fin C.size
  rhs : Fin C.size
  rule : GF2ExtFregeRule C

/-- Local validity of line `k` in a `GF(2)` circuit Extended Frege proof over `C`. -/
def GF2ExtFregeLineValid {n : Nat} (C : NCCircuit (ZMod 2) n)
    (lines : List (GF2ExtFregeLine C)) (k : Nat) (line : GF2ExtFregeLine C) : Prop :=
  match line.rule with
  | .ncRingLaw => C.evalGate line.lhs = C.evalGate line.rhs
  | .mulComm a b =>
      exists ha1 : a.val < line.lhs.val, exists hb1 : b.val < line.lhs.val,
        exists hb2 : b.val < line.rhs.val, exists ha2 : a.val < line.rhs.val,
          C.gate line.lhs = .mul (Fin.mk a.val ha1) (Fin.mk b.val hb1) /\
          C.gate line.rhs = .mul (Fin.mk b.val hb2) (Fin.mk a.val ha2)
  | .boolIdem g sq =>
      exists hg_sq : g.val < sq.val, exists hsq_lhs : sq.val < line.lhs.val,
        exists hg_lhs : g.val < line.lhs.val,
          C.gate sq = .mul (Fin.mk g.val hg_sq) (Fin.mk g.val hg_sq) /\
          C.gate line.lhs = .add (Fin.mk sq.val hsq_lhs) (Fin.mk g.val hg_lhs) /\
          C.gate line.rhs = .const 0
  | .symm i =>
      i < k /\ exists hil : i < lines.length,
        line.lhs = (lines[i]'hil).rhs /\ line.rhs = (lines[i]'hil).lhs
  | .trans i j =>
      i < k /\ j < k /\
        exists hil : i < lines.length, exists hjl : j < lines.length,
          (lines[i]'hil).rhs = (lines[j]'hjl).lhs /\
          line.lhs = (lines[i]'hil).lhs /\ line.rhs = (lines[j]'hjl).rhs
  | .addCong i j =>
      i < k /\ j < k /\
        exists hil : i < lines.length, exists hjl : j < lines.length,
          exists a1 b1 : Fin line.lhs.val, exists a2 b2 : Fin line.rhs.val,
            C.gate line.lhs = .add a1 b1 /\ C.gate line.rhs = .add a2 b2 /\
            a1.val = (lines[i]'hil).lhs.val /\ a2.val = (lines[i]'hil).rhs.val /\
            b1.val = (lines[j]'hjl).lhs.val /\ b2.val = (lines[j]'hjl).rhs.val
  | .mulCong i j =>
      i < k /\ j < k /\
        exists hil : i < lines.length, exists hjl : j < lines.length,
          exists a1 b1 : Fin line.lhs.val, exists a2 b2 : Fin line.rhs.val,
            C.gate line.lhs = .mul a1 b1 /\ C.gate line.rhs = .mul a2 b2 /\
            a1.val = (lines[i]'hil).lhs.val /\ a2.val = (lines[i]'hil).rhs.val /\
            b1.val = (lines[j]'hjl).lhs.val /\ b2.val = (lines[j]'hjl).rhs.val

/-- A `GF(2)` circuit Extended Frege proof over a shared DAG `C : NCCircuit (ZMod 2) n`. -/
structure GF2ExtFregeProof {n : Nat} (C : NCCircuit (ZMod 2) n) : Type where
  lines : List (GF2ExtFregeLine C)
  valid : forall (k : Nat) (hk : k < lines.length),
    GF2ExtFregeLineValid C lines k (lines[k]'hk)

/-- Multiplicative commutativity gate pairs invoked in a `GF(2)` Extended Frege proof. -/
def GF2ExtFregeProof.commPairs {n : Nat} {C : NCCircuit (ZMod 2) n}
    (pi : GF2ExtFregeProof C) : List (Prod (Fin C.size) (Fin C.size)) :=
  pi.lines.filterMap (fun l =>
    match l.rule with
    | .mulComm a b => some (a, b)
    | _ => none)

/-- Boolean idempotence gates invoked in a `GF(2)` Extended Frege proof. -/
def GF2ExtFregeProof.boolGates {n : Nat} {C : NCCircuit (ZMod 2) n}
    (pi : GF2ExtFregeProof C) : List (Fin C.size) :=
  pi.lines.filterMap (fun l =>
    match l.rule with
    | .boolIdem g _ => some g
    | _ => none)

/-- Number of `.mulComm` steps in a `GF(2)` Extended Frege proof. -/
def GF2ExtFregeProof.commSteps {n : Nat} {C : NCCircuit (ZMod 2) n}
    (pi : GF2ExtFregeProof C) : Nat :=
  pi.commPairs.length

/-- Number of `.boolIdem` steps in a `GF(2)` Extended Frege proof. -/
def GF2ExtFregeProof.boolSteps {n : Nat} {C : NCCircuit (ZMod 2) n}
    (pi : GF2ExtFregeProof C) : Nat :=
  pi.boolGates.length

/-- `pi` proves `C.evalOut = 0` if some line derives `C.out = z` for a zero constant gate `z`. -/
def GF2ExtFregeProof.ProvesOutZero {n : Nat} {C : NCCircuit (ZMod 2) n}
    (pi : GF2ExtFregeProof C) : Prop :=
  exists k : Nat, exists hk : k < pi.lines.length,
    (pi.lines[k]'hk).lhs = C.out /\ C.gate (pi.lines[k]'hk).rhs = .const 0

/-- Left operand of any binary gate (`.add` or `.mul`) in `C` (and `0` at leaves). -/
noncomputable def ncCircuitBinLeft {n : Nat} (C : NCCircuit (ZMod 2) n)
    (v : Fin C.size) : NCPoly (ZMod 2) n :=
  match C.gate v with
  | .add a _ => C.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt v.isLt))
  | .mul a _ => C.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt v.isLt))
  | _ => 0

/-- Right operand of any binary gate (`.add` or `.mul`) in `C` (and `0` at leaves). -/
noncomputable def ncCircuitBinRight {n : Nat} (C : NCCircuit (ZMod 2) n)
    (v : Fin C.size) : NCPoly (ZMod 2) n :=
  match C.gate v with
  | .add _ b => C.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt v.isLt))
  | .mul _ b => C.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt v.isLt))
  | _ => 0

/-- Strong induction on gates of `C : NCCircuit (ZMod 2) n`: for every gate `v`, the Boolean
idempotence polynomial `boolAx (C.evalGate v)` lies in the two-sided ideal generated by the
`C.size` binary-gate commutators of `C` and the `n` variable idempotence generators `x_i^2 + x_i`. -/
theorem boolAx_evalGate_mem_gateCommBoolIdeal {n : Nat} (C : NCCircuit (ZMod 2) n) :
    forall (k : Nat) (hk : k < C.size),
      InTwoSidedIdeal (boolCommGen (ncCircuitBinLeft C) (ncCircuitBinRight C))
        (boolAx (C.evalGate (Fin.mk k hk))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      generalize hg : C.gate (Fin.mk k hk) = g
      cases g with
      | const c =>
          rw [C.evalGate_const _ c hg]
          unfold boolAx
          have hmul : (ncConst c : NCPoly (ZMod 2) n) * ncConst c = ncConst (c * c) := by
            simp only [ncConst, ncMonomial_mul_ncMonomial, List.append_nil]
          have hadd : (ncConst (c * c) : NCPoly (ZMod 2) n) + ncConst c = ncConst (c * c + c) := by
            simp only [ncConst, ncMonomial, <- MonoidAlgebra.single_add]
          rw [hmul, hadd, zmod2_sq_add_self c]
          have h0 : ncConst (0 : ZMod 2) = (0 : NCPoly (ZMod 2) n) := by
            simp [ncConst, ncMonomial]
          rw [h0]
          exact inTwoSidedIdeal_zero _
      | var i =>
          rw [C.evalGate_var _ i hg]
          exact inTwoSidedIdeal_gen
            (boolCommGen (ncCircuitBinLeft C) (ncCircuitBinRight C)) (Sum.inr i)
      | add a b =>
          rw [C.evalGate_add _ a b hg, gf2_identity_four]
          have ha := ih a.val a.isLt (Nat.lt_trans a.isLt hk)
          have hb := ih b.val b.isLt (Nat.lt_trans b.isLt hk)
          have hcomm := inTwoSidedIdeal_gen
            (boolCommGen (ncCircuitBinLeft C) (ncCircuitBinRight C)) (Sum.inl (Fin.mk k hk))
          have hL : ncCircuitBinLeft C (Fin.mk k hk) =
              C.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk)) := by
            unfold ncCircuitBinLeft; rw [hg]
          have hR : ncCircuitBinRight C (Fin.mk k hk) =
              C.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk)) := by
            unfold ncCircuitBinRight; rw [hg]
          change InTwoSidedIdeal (boolCommGen (ncCircuitBinLeft C) (ncCircuitBinRight C))
            (ncComm (ncCircuitBinLeft C (Fin.mk k hk)) (ncCircuitBinRight C (Fin.mk k hk))) at hcomm
          rw [hL, hR] at hcomm
          exact inTwoSidedIdeal_add (inTwoSidedIdeal_add ha hb) hcomm
      | mul a b =>
          rw [C.evalGate_mul _ a b hg, boolAx_mul_eq]
          have ha := ih a.val a.isLt (Nat.lt_trans a.isLt hk)
          have hb := ih b.val b.isLt (Nat.lt_trans b.isLt hk)
          have hcomm := inTwoSidedIdeal_gen
            (boolCommGen (ncCircuitBinLeft C) (ncCircuitBinRight C)) (Sum.inl (Fin.mk k hk))
          have hL : ncCircuitBinLeft C (Fin.mk k hk) =
              C.evalGate (Fin.mk a.val (Nat.lt_trans a.isLt hk)) := by
            unfold ncCircuitBinLeft; rw [hg]
          have hR : ncCircuitBinRight C (Fin.mk k hk) =
              C.evalGate (Fin.mk b.val (Nat.lt_trans b.isLt hk)) := by
            unfold ncCircuitBinRight; rw [hg]
          change InTwoSidedIdeal (boolCommGen (ncCircuitBinLeft C) (ncCircuitBinRight C))
            (ncComm (ncCircuitBinLeft C (Fin.mk k hk)) (ncCircuitBinRight C (Fin.mk k hk))) at hcomm
          rw [hL, hR] at hcomm
          exact inTwoSidedIdeal_add
            (inTwoSidedIdeal_add
              (inTwoSidedIdeal_mul_right _ (inTwoSidedIdeal_mul_left _ hcomm))
              (inTwoSidedIdeal_mul_right _ ha))
            (inTwoSidedIdeal_mul_left _ hb)

/-- Helper: `commSteps + boolSteps <= lines.length` since `.mulComm` and `.boolIdem` are disjoint
line tags. -/
private theorem gf2ExtFrege_steps_le_length {n : Nat} {C : NCCircuit (ZMod 2) n}
    (L : List (GF2ExtFregeLine C)) :
    (L.filterMap (fun l => match l.rule with | .mulComm a b => some (a, b) | _ => none)).length +
    (L.filterMap (fun l => match l.rule with | .boolIdem g _ => some g | _ => none)).length <=
      L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      simp only [List.filterMap_cons, List.length_cons]
      cases x.rule <;> simp <;> omega

/-- Shared strong-induction soundness engine for `GF2ExtFregeProof`: any two-sided ideal containing
every `.mulComm` commutator and every `.boolIdem` generator invoked by `pi` contains every derived
line difference `C.evalGate lhs - C.evalGate rhs`. -/
private theorem gf2ExtFrege_line_mem_ideal {n : Nat} {C : NCCircuit (ZMod 2) n}
    {Idx : Type*} (G : Idx -> NCPoly (ZMod 2) n) (pi : GF2ExtFregeProof C)
    (hmul : forall (k : Nat) (hk : k < pi.lines.length) (a b : Fin C.size),
      (pi.lines[k]'hk).rule = .mulComm a b ->
      (exists ha1 : a.val < (pi.lines[k]'hk).lhs.val, exists hb1 : b.val < (pi.lines[k]'hk).lhs.val,
        C.gate (pi.lines[k]'hk).lhs = .mul (Fin.mk a.val ha1) (Fin.mk b.val hb1)) ->
      InTwoSidedIdeal G (ncComm (C.evalGate a) (C.evalGate b)))
    (hbool : forall (k : Nat) (hk : k < pi.lines.length) (g sq : Fin C.size),
      (pi.lines[k]'hk).rule = .boolIdem g sq ->
      InTwoSidedIdeal G (boolAx (C.evalGate g))) :
    forall (k : Nat) (hk : k < pi.lines.length),
      InTwoSidedIdeal G
        (C.evalGate (pi.lines[k]'hk).lhs - C.evalGate (pi.lines[k]'hk).rhs) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      have hv := pi.valid k hk
      unfold GF2ExtFregeLineValid at hv
      generalize hr : (pi.lines[k]'hk).rule = r at hv
      cases r with
      | ncRingLaw =>
          rw [hv, sub_self]
          exact inTwoSidedIdeal_zero _
      | mulComm a b =>
          cases hv with
          | intro ha1 hv1 =>
          cases hv1 with
          | intro hb1 hv2 =>
          cases hv2 with
          | intro hb2 hv3 =>
          cases hv3 with
          | intro ha2 hv4 =>
          rw [C.evalGate_mul _ _ _ hv4.1, C.evalGate_mul _ _ _ hv4.2]
          change InTwoSidedIdeal G (ncComm (C.evalGate a) (C.evalGate b))
          exact hmul k hk a b hr (Exists.intro ha1 (Exists.intro hb1 hv4.1))
      | boolIdem g sq =>
          cases hv with
          | intro hgsq hv1 =>
          cases hv1 with
          | intro hsqlhs hv2 =>
          cases hv2 with
          | intro hglhs hv3 =>
          rw [C.evalGate_add _ _ _ hv3.2.1, C.evalGate_const _ 0 hv3.2.2]
          have hsqEq : Fin.mk sq.val (Nat.lt_trans hsqlhs (pi.lines[k]'hk).lhs.isLt) = sq :=
            Fin.ext rfl
          have hgEq : Fin.mk g.val (Nat.lt_trans hglhs (pi.lines[k]'hk).lhs.isLt) = g :=
            Fin.ext rfl
          rw [hsqEq, hgEq, C.evalGate_mul _ _ _ hv3.1]
          have hgEq2 : Fin.mk g.val (Nat.lt_trans hgsq sq.isLt) = g := Fin.ext rfl
          rw [hgEq2]
          have h0 : ncConst (0 : ZMod 2) = (0 : NCPoly (ZMod 2) n) := by
            simp [ncConst, ncMonomial]
          rw [h0, sub_zero]
          exact hbool k hk g sq hr
      | symm i =>
          cases hv with
          | intro hi hv1 =>
          cases hv1 with
          | intro hil hv2 =>
          rw [hv2.1, hv2.2]
          have hneg : C.evalGate (pi.lines[i]'hil).rhs - C.evalGate (pi.lines[i]'hil).lhs =
              -(C.evalGate (pi.lines[i]'hil).lhs - C.evalGate (pi.lines[i]'hil).rhs) := by
            abel
          rw [hneg]
          exact inTwoSidedIdeal_neg (ih i hi hil)
      | trans i j =>
          cases hv with
          | intro hi hv1 =>
          cases hv1 with
          | intro hj hv2 =>
          cases hv2 with
          | intro hil hv3 =>
          cases hv3 with
          | intro hjl hv4 =>
          rw [hv4.2.1, hv4.2.2]
          have hsplit : C.evalGate (pi.lines[i]'hil).lhs - C.evalGate (pi.lines[j]'hjl).rhs =
              (C.evalGate (pi.lines[i]'hil).lhs - C.evalGate (pi.lines[i]'hil).rhs) +
              (C.evalGate (pi.lines[j]'hjl).lhs - C.evalGate (pi.lines[j]'hjl).rhs) := by
            rw [hv4.1]
            abel
          rw [hsplit]
          exact inTwoSidedIdeal_add (ih i hi hil) (ih j hj hjl)
      | addCong i j =>
          cases hv with
          | intro hi hv1 =>
          cases hv1 with
          | intro hj hv2 =>
          cases hv2 with
          | intro hil hv3 =>
          cases hv3 with
          | intro hjl hv4 =>
          cases hv4 with
          | intro a1 hv5 =>
          cases hv5 with
          | intro b1 hv6 =>
          cases hv6 with
          | intro a2 hv7 =>
          cases hv7 with
          | intro b2 hv8 =>
          rw [C.evalGate_add _ a1 b1 hv8.1, C.evalGate_add _ a2 b2 hv8.2.1]
          have ha1 : Fin.mk a1.val (Nat.lt_trans a1.isLt (pi.lines[k]'hk).lhs.isLt) =
              (pi.lines[i]'hil).lhs := Fin.ext hv8.2.2.1
          have ha2 : Fin.mk a2.val (Nat.lt_trans a2.isLt (pi.lines[k]'hk).rhs.isLt) =
              (pi.lines[i]'hil).rhs := Fin.ext hv8.2.2.2.1
          have hb1 : Fin.mk b1.val (Nat.lt_trans b1.isLt (pi.lines[k]'hk).lhs.isLt) =
              (pi.lines[j]'hjl).lhs := Fin.ext hv8.2.2.2.2.1
          have hb2 : Fin.mk b2.val (Nat.lt_trans b2.isLt (pi.lines[k]'hk).rhs.isLt) =
              (pi.lines[j]'hjl).rhs := Fin.ext hv8.2.2.2.2.2
          rw [ha1, ha2, hb1, hb2]
          have hsplit :
              (C.evalGate (pi.lines[i]'hil).lhs + C.evalGate (pi.lines[j]'hjl).lhs) -
              (C.evalGate (pi.lines[i]'hil).rhs + C.evalGate (pi.lines[j]'hjl).rhs) =
              (C.evalGate (pi.lines[i]'hil).lhs - C.evalGate (pi.lines[i]'hil).rhs) +
              (C.evalGate (pi.lines[j]'hjl).lhs - C.evalGate (pi.lines[j]'hjl).rhs) := by
            abel
          rw [hsplit]
          exact inTwoSidedIdeal_add (ih i hi hil) (ih j hj hjl)
      | mulCong i j =>
          cases hv with
          | intro hi hv1 =>
          cases hv1 with
          | intro hj hv2 =>
          cases hv2 with
          | intro hil hv3 =>
          cases hv3 with
          | intro hjl hv4 =>
          cases hv4 with
          | intro a1 hv5 =>
          cases hv5 with
          | intro b1 hv6 =>
          cases hv6 with
          | intro a2 hv7 =>
          cases hv7 with
          | intro b2 hv8 =>
          rw [C.evalGate_mul _ a1 b1 hv8.1, C.evalGate_mul _ a2 b2 hv8.2.1]
          have ha1 : Fin.mk a1.val (Nat.lt_trans a1.isLt (pi.lines[k]'hk).lhs.isLt) =
              (pi.lines[i]'hil).lhs := Fin.ext hv8.2.2.1
          have ha2 : Fin.mk a2.val (Nat.lt_trans a2.isLt (pi.lines[k]'hk).rhs.isLt) =
              (pi.lines[i]'hil).rhs := Fin.ext hv8.2.2.2.1
          have hb1 : Fin.mk b1.val (Nat.lt_trans b1.isLt (pi.lines[k]'hk).lhs.isLt) =
              (pi.lines[j]'hjl).lhs := Fin.ext hv8.2.2.2.2.1
          have hb2 : Fin.mk b2.val (Nat.lt_trans b2.isLt (pi.lines[k]'hk).rhs.isLt) =
              (pi.lines[j]'hjl).rhs := Fin.ext hv8.2.2.2.2.2
          rw [ha1, ha2, hb1, hb2]
          have hsplit :
              C.evalGate (pi.lines[i]'hil).lhs * C.evalGate (pi.lines[j]'hjl).lhs -
              C.evalGate (pi.lines[i]'hil).rhs * C.evalGate (pi.lines[j]'hjl).rhs =
              (C.evalGate (pi.lines[i]'hil).lhs - C.evalGate (pi.lines[i]'hil).rhs) *
                C.evalGate (pi.lines[j]'hjl).lhs +
              C.evalGate (pi.lines[i]'hil).rhs *
                (C.evalGate (pi.lines[j]'hjl).lhs - C.evalGate (pi.lines[j]'hjl).rhs) := by
            rw [sub_mul, mul_sub]
            abel
          rw [hsplit]
          exact inTwoSidedIdeal_add
            (inTwoSidedIdeal_mul_right _ (ih i hi hil))
            (inTwoSidedIdeal_mul_left _ (ih j hj hjl))

/-- **Observation 2 (`GF(2)` Extended Frege Lower Bounds, Hrubes 2011, Section 4, p. 12):**
For any `GF(2)` circuit Extended Frege proof `pi` of `C.out = 0`:
1. `C.evalOut` is a Boolean tautology.
2. Line-count lower bound: `R(C.evalOut) <= 3 * pi.commSteps + pi.boolSteps <= 3 * pi.lines.length`.
3. Size lower bound: `Q*(C.evalOut) <= C.size` (hence `Q*(C.evalOut) <= C.size + pi.lines.length`). -/
theorem observation2_gf2_extendedFrege_lower_bound {n : Nat} {C : NCCircuit (ZMod 2) n}
    (pi : GF2ExtFregeProof C) (hpr : pi.ProvesOutZero) :
    IsBoolTautology C.evalOut /\
    boolIdealComplexity C.evalOut <= 3 * pi.commSteps + pi.boolSteps /\
    boolIdealComplexity C.evalOut <= 3 * pi.lines.length /\
    boolCommComplexity C.evalOut <= C.size := by
  let eR : Equiv (Sum (Prod (Fin 3) (Fin pi.commSteps)) (Fin pi.boolSteps))
      (Fin (3 * pi.commSteps + pi.boolSteps)) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl (Fin pi.boolSteps))).trans finSumFinEquiv
  let GR : Fin (3 * pi.commSteps + pi.boolSteps) -> NCPoly (ZMod 2) n := fun idx =>
    match eR.symm idx with
    | Sum.inl p =>
        let pr := pi.commPairs[p.2.val]'p.2.isLt
        if p.1.val = 0 then C.evalGate pr.1 + C.evalGate pr.2
        else if p.1.val = 1 then C.evalGate pr.1
        else C.evalGate pr.2
    | Sum.inr t => C.evalGate (pi.boolGates[t.val]'t.isLt)
  have hlineR : forall (k : Nat) (hk : k < pi.lines.length),
      InTwoSidedIdeal (fun idx => boolAx (GR idx))
        (C.evalGate (pi.lines[k]'hk).lhs - C.evalGate (pi.lines[k]'hk).rhs) := by
    apply gf2ExtFrege_line_mem_ideal (fun idx => boolAx (GR idx)) pi
    . intro k hk a b hr _
      rw [ncComm_eq_boolAx_sum]
      have hmem_pairs : Membership.mem pi.commPairs (a, b) := by
        unfold GF2ExtFregeProof.commPairs
        rw [List.mem_filterMap]
        refine Exists.intro (pi.lines[k]'hk) (And.intro (List.getElem_mem hk) ?_)
        rw [hr]
      rw [List.mem_iff_getElem] at hmem_pairs
      cases hmem_pairs with
      | intro idx hidxPair =>
      cases hidxPair with
      | intro hidx heq =>
      have h0 : InTwoSidedIdeal (fun idx => boolAx (GR idx))
          (boolAx (C.evalGate a + C.evalGate b)) := by
        have hgen := inTwoSidedIdeal_gen (fun idx => boolAx (GR idx))
          (eR (Sum.inl (Fin.mk 0 (by decide), Fin.mk idx hidx)))
        have hg : GR (eR (Sum.inl (Fin.mk 0 (by decide), Fin.mk idx hidx))) =
            C.evalGate a + C.evalGate b := by
          simp only [GR, Equiv.symm_apply_apply]
          change C.evalGate (pi.commPairs[idx]'hidx).1 + C.evalGate (pi.commPairs[idx]'hidx).2 = _
          rw [heq]
        rw [hg] at hgen
        exact hgen
      have h1 : InTwoSidedIdeal (fun idx => boolAx (GR idx)) (boolAx (C.evalGate a)) := by
        have hgen := inTwoSidedIdeal_gen (fun idx => boolAx (GR idx))
          (eR (Sum.inl (Fin.mk 1 (by decide), Fin.mk idx hidx)))
        have hg : GR (eR (Sum.inl (Fin.mk 1 (by decide), Fin.mk idx hidx))) = C.evalGate a := by
          simp only [GR, Equiv.symm_apply_apply]
          change C.evalGate (pi.commPairs[idx]'hidx).1 = _
          rw [heq]
        rw [hg] at hgen
        exact hgen
      have h2 : InTwoSidedIdeal (fun idx => boolAx (GR idx)) (boolAx (C.evalGate b)) := by
        have hgen := inTwoSidedIdeal_gen (fun idx => boolAx (GR idx))
          (eR (Sum.inl (Fin.mk 2 (by decide), Fin.mk idx hidx)))
        have hg : GR (eR (Sum.inl (Fin.mk 2 (by decide), Fin.mk idx hidx))) = C.evalGate b := by
          simp only [GR, Equiv.symm_apply_apply]
          change C.evalGate (pi.commPairs[idx]'hidx).2 = _
          rw [heq]
        rw [hg] at hgen
        exact hgen
      exact inTwoSidedIdeal_add (inTwoSidedIdeal_add h0 h1) h2
    . intro k hk g sq hr
      have hmem_b : Membership.mem pi.boolGates g := by
        unfold GF2ExtFregeProof.boolGates
        rw [List.mem_filterMap]
        refine Exists.intro (pi.lines[k]'hk) (And.intro (List.getElem_mem hk) ?_)
        rw [hr]
      rw [List.mem_iff_getElem] at hmem_b
      cases hmem_b with
      | intro idx hidxPair =>
      cases hidxPair with
      | intro hidx heq =>
      have hgen := inTwoSidedIdeal_gen (fun idx => boolAx (GR idx))
        (eR (Sum.inr (Fin.mk idx hidx)))
      have hg : GR (eR (Sum.inr (Fin.mk idx hidx))) = C.evalGate g := by
        simp only [GR, Equiv.symm_apply_apply]
        exact congrArg C.evalGate heq
      rw [hg] at hgen
      exact hgen
  have hlineQ : forall (k : Nat) (hk : k < pi.lines.length),
      InTwoSidedIdeal (boolCommGen (ncCircuitBinLeft C) (ncCircuitBinRight C))
        (C.evalGate (pi.lines[k]'hk).lhs - C.evalGate (pi.lines[k]'hk).rhs) := by
    apply gf2ExtFrege_line_mem_ideal (boolCommGen (ncCircuitBinLeft C) (ncCircuitBinRight C)) pi
    . intro k hk a b _ hgate
      cases hgate with
      | intro ha1 hgate1 =>
      cases hgate1 with
      | intro hb1 hgate2 =>
      have hgen := inTwoSidedIdeal_gen
        (boolCommGen (ncCircuitBinLeft C) (ncCircuitBinRight C))
        (Sum.inl (pi.lines[k]'hk).lhs)
      have hL : ncCircuitBinLeft C (pi.lines[k]'hk).lhs = C.evalGate a := by
        unfold ncCircuitBinLeft
        rw [hgate2]
      have hR : ncCircuitBinRight C (pi.lines[k]'hk).lhs = C.evalGate b := by
        unfold ncCircuitBinRight
        rw [hgate2]
      change InTwoSidedIdeal (boolCommGen (ncCircuitBinLeft C) (ncCircuitBinRight C))
        (ncComm (ncCircuitBinLeft C (pi.lines[k]'hk).lhs)
          (ncCircuitBinRight C (pi.lines[k]'hk).lhs)) at hgen
      rw [hL, hR] at hgen
      exact hgen
    . intro _ _ g _ _
      have hbg := boolAx_evalGate_mem_gateCommBoolIdeal C g.val g.isLt
      have hgMk : Fin.mk g.val g.isLt = g := Fin.ext rfl
      rw [hgMk] at hbg
      exact hbg
  cases hpr with
  | intro k hkPair =>
  cases hkPair with
  | intro hk heq =>
  have hmemR := hlineR k hk
  have hmemQ := hlineQ k hk
  rw [heq.1, C.evalGate_const _ 0 heq.2] at hmemR hmemQ
  have h0 : ncConst (0 : ZMod 2) = (0 : NCPoly (ZMod 2) n) := by
    simp [ncConst, ncMonomial]
  rw [h0, sub_zero] at hmemR hmemQ
  have hwR : HasBoolIdealWitness (3 * pi.commSteps + pi.boolSteps) C.evalOut :=
    Exists.intro GR hmemR
  have hwQ : HasBoolCommWitness C.size C.evalOut :=
    Exists.intro (ncCircuitBinLeft C) (Exists.intro (ncCircuitBinRight C) hmemQ)
  have htaut : IsBoolTautology C.evalOut := isBoolTautology_of_hasBoolIdealWitness hwR
  have hR1 : boolIdealComplexity C.evalOut <= 3 * pi.commSteps + pi.boolSteps :=
    boolIdealComplexity_le_of_witness hwR
  have hsteps : pi.commSteps + pi.boolSteps <= pi.lines.length :=
    gf2ExtFrege_steps_le_length pi.lines
  have hR2 : boolIdealComplexity C.evalOut <= 3 * pi.lines.length := by omega
  have hQ : boolCommComplexity C.evalOut <= C.size := boolCommComplexity_le_of_witness hwQ
  exact And.intro htaut (And.intro hR1 (And.intro hR2 hQ))

end ProofComplexityBridge

end PNP.Hrubes11LinearFormAndProofBridgeTheorem
