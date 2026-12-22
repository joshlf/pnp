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
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.JansenQS10OABPCore
import PNP.JansenQS10OABPRankAndDecomp

/-!
# Strict Read Hierarchy and Exponential Variable-Order Separation for Ordered ABPs

This module formalizes Section 6.2 and Section 6.3 of Maurice Jansen, Youming Qiao, and Jayalal
Sarma M.N., *"Bounding the Width of Ordered Algebraic Branching Programs"* (FSTTCS 2010, LIPIcs
Vol. 8, pp. 296-307; full version arXiv:1002.1496v1) over every field `F`:

1. **Elementary Symmetric Polynomials and Sharp Lemma 9 Upper Bound (`Section 1`):**
   - Defines `elemSymPoly F n k` (`S_n^k`) and suffix sums `elemSymSuffix F n j d`.
   - Constructs the strictly layered, `id`-oblivious `(a, b)` diagonal dynamic-programming grid
     `elemSymGridABP F n k hk hkn` of exact size `(k + 1) * (n - k + 1)` and per-variable read
     count `<= min k (n - k + 1)` (**Lemma 9**), simultaneously establishing sharpness of the
     threshold `n >= 2 * k - 1` (`S_{2k-2}^k` lies in `R_{k-1}`).
   - Proves the concrete refutation of the literal boundary typo on page 12 (`x_{n-k+1} * s^{k-1}_{n-k+1}`
     produces a non-multilinear square term over every nontrivial commutative semiring).
2. **Lemma 8 and Theorem 6 Strict Read Hierarchy (`Section 2`):**
   - Reduces any `pi`-ordered ABP for `S_n^k` (`n >= 2 * k - 1`) to an `id`-ordered ABP for
     `S_{2k-1}^k` via `renameVars` and `restrictPrefix`.
   - Extracts a `k x k` anti-diagonal involution submatrix `S` (`S * S = 1`, hence a unit over
     every field `F`) of the middle partial-derivative matrix and applies Lemma 7
     (`read_ge_pderivMat_rank`) to prove `k <= A.maxRead` (**Lemma 8**) and the strict hierarchy
     `R_{k-1} != R_k` (**Theorem 6**).
3. **Theorem 7 Exponential Order-Sensitivity (`Section 3`):**
   - Defines `orderSepPoly F n = x_0 * prod_{i=0}^{n-1} (x_{2i+1} + x_{2i+2} + x_{2i+1} * x_{2i+2})`
     and the `2 * n`-variable product `orderSepCorePoly F n`.
   - Constructs a width-`2`, size-`5 * n + 2`, read-`1` strictly layered `id`-oblivious ABP using
     the 3-level `join_z` gadget (`orderSepRead1ABP`).
   - Proves that under the separated order `pi_bad`, the `2^n x 2^n` partial-derivative matrix `M`
     has explicit two-sided inverse `N` (`M * N = 1` and `N * M = 1` over every commutative ring),
     yielding both `2^n <= A.readCount 0 <= A.maxRead` (exact **Theorem 7**) and `2^n <= A.size`.
-/

set_option autoImplicit false

namespace PNP.JansenQS10HierarchyAndOrderLB

open PNP.JansenQS10OABPCore

/-! ## Section 1: Elementary Symmetric Polynomials and Repaired Lemma 9 Grid -/

section ElemSymAndLemma9

/-- Polynomial class `R_k`: polynomials computable by some read-`k` `pi`-ordered ABP. -/
def InReadKClass (F : Type*) [CommSemiring F] (n k : Nat) (p : MvPolynomial (Fin n) F) : Prop :=
  exists (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)),
    A.IsPiOrdered pi /\ A.IsReadR k /\ A.evalPoly = p

/-- Polynomial class of strictly `pi`-oblivious read-`k` OABP polynomials. -/
def InObliviousReadKClass (F : Type*) [CommSemiring F] (n k : Nat)
    (p : MvPolynomial (Fin n) F) : Prop :=
  exists (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)),
    A.IsPiOblivious pi /\ A.IsReadR k /\ A.evalPoly = p

/-- Characteristic exponent vector in `Finsupp (Fin n) Nat` of a finite subset `s : Finset (Fin n)`. -/
noncomputable def subsetExp {n : Nat} (s : Finset (Fin n)) : Finsupp (Fin n) Nat :=
  Finset.sum s (fun i => Finsupp.single i 1)

/-- Entry evaluation of `subsetExp s`: `1` on members of `s` and `0` outside `s`. -/
theorem subsetExp_apply {n : Nat} (s : Finset (Fin n)) (i : Fin n) :
    subsetExp s i = if Membership.mem s i then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subsetExp]
  | insert a t ha ih =>
      simp only [subsetExp, Finset.sum_insert ha, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert]
      change (if a = i then 1 else 0) + subsetExp t i = _
      rw [ih]
      by_cases hia : i = a
      . subst hia
        simp only [ha, ite_true, ite_false, Nat.add_zero, true_or]
      . have hai : Not (a = i) := fun h => hia h.symm
        simp only [hai, hia, false_or, ite_false, Nat.zero_add]

/-- `subsetExp` is injective on `Finset (Fin n)`. -/
theorem subsetExp_injective {n : Nat} : Function.Injective (subsetExp (n := n)) := by
  intro s1 s2 h
  ext i
  have hi := congrArg (fun d => d i) h
  rw [subsetExp_apply, subsetExp_apply] at hi
  by_cases h1 : Membership.mem s1 i
  . by_cases h2 : Membership.mem s2 i
    . exact Iff.intro (fun _ => h2) (fun _ => h1)
    . simp [h1, h2] at hi
  . by_cases h2 : Membership.mem s2 i
    . simp [h1, h2] at hi
    . exact Iff.intro (fun h' => False.elim (h1 h')) (fun h' => False.elim (h2 h'))

/-- Product of distinct variables `X i` over `i in s` equals `monomial (subsetExp s) 1`. -/
theorem finset_prod_X_eq_monomial {F : Type*} [CommSemiring F] {n : Nat} (s : Finset (Fin n)) :
    Finset.prod s (fun i => (MvPolynomial.X i : MvPolynomial (Fin n) F)) =
      MvPolynomial.monomial (subsetExp s) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [subsetExp]
  | insert a t ha ih =>
      rw [Finset.prod_insert ha, ih]
      unfold subsetExp
      rw [Finset.sum_insert ha, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

/-- Elementary symmetric polynomial `S_n^k` of degree `k` in `n` variables. -/
noncomputable def elemSymPoly (F : Type*) [CommSemiring F] (n k : Nat) :
    MvPolynomial (Fin n) F :=
  Finset.sum (Finset.powersetCard k (Finset.univ : Finset (Fin n))) (fun s =>
    Finset.prod s (fun i => MvPolynomial.X i))

/-- Suffix elementary symmetric polynomial `s_j^d(x_j, ..., x_{n-1})` on variables with index `>= j`. -/
noncomputable def elemSymSuffix (F : Type*) [CommSemiring F] (n j d : Nat) :
    MvPolynomial (Fin n) F :=
  Finset.sum (Finset.powersetCard d (Finset.univ.filter (fun v : Fin n => j <= v.val))) (fun s =>
    Finset.prod s (fun i => MvPolynomial.X i))

/-- At `j = 0`, `elemSymSuffix F n 0 k` coincides with `elemSymPoly F n k`. -/
theorem elemSymSuffix_zero_start (F : Type*) [CommSemiring F] (n k : Nat) :
    elemSymSuffix F n 0 k = elemSymPoly F n k := by
  unfold elemSymSuffix elemSymPoly
  have hfilt : Finset.univ.filter (fun v : Fin n => 0 <= v.val) = Finset.univ := by
    ext v; simp
  rw [hfilt]

/-- Degree-`0` suffix elementary symmetric polynomial equals `1`. -/
theorem elemSymSuffix_deg_zero (F : Type*) [CommSemiring F] (n j : Nat) :
    elemSymSuffix F n j 0 = 1 := by
  simp [elemSymSuffix]

/-- Exact cardinality of the suffix variable window `{v : Fin n | j <= v.val}`. -/
theorem card_filter_ge (n j : Nat) :
    (Finset.univ.filter (fun v : Fin n => j <= v.val)).card = n - j := by
  by_cases hjn : j <= n
  . let f : Fin (n - j) -> Fin n := fun t => Fin.mk (j + t.val) (by omega)
    have hcard : (Finset.univ.filter (fun v : Fin n => j <= v.val)).card =
        (Finset.univ : Finset (Fin (n - j))).card := by
      symm
      apply Finset.card_bij (fun (t : Fin (n - j)) _ => f t)
      . intro t _
        exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (by simp [f]))
      . intro t1 _ t2 _ heq
        apply Fin.ext
        have hv := congrArg Fin.val heq
        simp only [f] at hv; omega
      . intro v hv
        have hge : j <= v.val := (Finset.mem_filter.mp hv).2
        exact Exists.intro (Fin.mk (v.val - j) (by omega))
          (Exists.intro (Finset.mem_univ _) (Fin.ext (by simp [f]; omega)))
    rw [hcard, Finset.card_univ, Fintype.card_fin]
  . have hemp : (Finset.univ.filter (fun v : Fin n => j <= v.val)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _; have hv := v.isLt; omega
    rw [hemp]; omega

/-- When `n < j + d`, `elemSymSuffix F n j d = 0`. -/
theorem elemSymSuffix_eq_zero_of_lt (F : Type*) [CommSemiring F] {n j d : Nat}
    (hd : 0 < d) (h : n < j + d) : elemSymSuffix F n j d = 0 := by
  unfold elemSymSuffix
  have hcard : (Finset.univ.filter (fun v : Fin n => j <= v.val)).card < d := by
    rw [card_filter_ge]; omega
  rw [Finset.powersetCard_eq_empty.mpr hcard, Finset.sum_empty]

/-- Pascal-style suffix recurrence:
`elemSymSuffix F n j (d + 1) = X j * elemSymSuffix F n (j + 1) d + elemSymSuffix F n (j + 1) (d + 1)`. -/
theorem elemSymSuffix_succ (F : Type*) [CommSemiring F] {n j : Nat} (hj : j < n) (d : Nat) :
    elemSymSuffix F n j (d + 1) =
      MvPolynomial.X (Fin.mk j hj) * elemSymSuffix F n (j + 1) d +
        elemSymSuffix F n (j + 1) (d + 1) := by
  classical
  let vj : Fin n := Fin.mk j hj
  let S0 := Finset.univ.filter (fun v : Fin n => j <= v.val)
  let S1 := Finset.univ.filter (fun v : Fin n => j + 1 <= v.val)
  have hS : S0 = insert vj S1 := by
    ext v
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, vj]
    omega
  have hnotmem : Not (Membership.mem S1 vj) := by
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, vj]; omega
  unfold elemSymSuffix
  change Finset.sum (Finset.powersetCard (d + 1) S0) _ =
    MvPolynomial.X vj * Finset.sum (Finset.powersetCard d S1) _ +
      Finset.sum (Finset.powersetCard (d + 1) S1) _
  rw [hS, Finset.powersetCard_succ_insert hnotmem, Finset.sum_union]
  . rw [add_comm]
    congr 1
    rw [Finset.sum_image]
    . rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have hsub : s <= S1 := (Finset.mem_powersetCard.mp hs).1
      have hv_not : Not (Membership.mem s vj) := fun h => hnotmem (hsub h)
      exact Finset.prod_insert hv_not
    . intro s1 hs1 s2 hs2 heq
      have h1 : Not (Membership.mem s1 vj) := fun h => hnotmem ((Finset.mem_powersetCard.mp hs1).1 h)
      have h2 : Not (Membership.mem s2 vj) := fun h => hnotmem ((Finset.mem_powersetCard.mp hs2).1 h)
      have her := congrArg (fun t => t.erase vj) heq
      rw [Finset.erase_insert h1, Finset.erase_insert h2] at her
      exact her
  . rw [Finset.disjoint_left]
    intro s hs1 hs2
    have hsub : s <= S1 := (Finset.mem_powersetCard.mp hs1).1
    cases Finset.mem_image.mp hs2 with
    | intro t ht =>
        have hmem : Membership.mem s vj := by rw [<- ht.2]; exact Finset.mem_insert_self vj t
        exact hnotmem (hsub hmem)

/-- Coefficient of `subsetExp s` in `elemSymSuffix F n j d` is `1` when `s` is a valid `d`-subset
of `{v | j <= v.val}`, and `0` otherwise. -/
theorem elemSymSuffix_coeff (F : Type*) [CommSemiring F] (n j d : Nat) (e : Finsupp (Fin n) Nat) :
    (elemSymSuffix F n j d).coeff e =
      Finset.sum (Finset.powersetCard d (Finset.univ.filter (fun v : Fin n => j <= v.val)))
        (fun s => if subsetExp s = e then (1 : F) else 0) := by
  unfold elemSymSuffix
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [finset_prod_X_eq_monomial, MvPolynomial.coeff_monomial]

/-- Coefficient of any monomial `e` in `elemSymPoly F n k`: equals `1` if `e = subsetExp s` for a
`k`-element subset `s`, and `0` otherwise. -/
theorem elemSymPoly_coeff_subsetExp (F : Type*) [CommSemiring F] (n k : Nat)
    (s : Finset (Fin n)) :
    (elemSymPoly F n k).coeff (subsetExp s) = if s.card = k then 1 else 0 := by
  classical
  rw [<- elemSymSuffix_zero_start, elemSymSuffix_coeff]
  have hfilt : Finset.univ.filter (fun v : Fin n => 0 <= v.val) = Finset.univ := by ext v; simp
  rw [hfilt]
  by_cases hcard : s.card = k
  . simp only [hcard, ite_true]
    rw [Finset.sum_eq_single s]
    . simp
    . intro t _ hne
      have hne_exp : Not (subsetExp t = subsetExp s) := fun h => hne (subsetExp_injective h)
      simp [hne_exp]
    . intro hnot
      exact False.elim (hnot (Finset.mem_powersetCard.mpr (And.intro (Finset.subset_univ s) hcard)))
  . simp only [hcard, ite_false]
    apply Finset.sum_eq_zero
    intro t ht
    have htc : t.card = k := (Finset.mem_powersetCard.mp ht).2
    have hne : Not (subsetExp t = subsetExp s) := fun h => by
      have hts := subsetExp_injective h; subst hts; exact hcard htc
    simp [hne]

/-- Concrete refutation of the literal boundary typo on page 12 of Jansen-Qiao-Sarma (2010):
multiplying `X (n - k)` by `elemSymSuffix F n (n - k) (k - 1)` (instead of `n - k + 1`) creates
a nonzero square coefficient on `X (n - k) ^ 2` over every nontrivial commutative semiring,
hence never equals `elemSymSuffix F n (n - k) k` for any `2 <= k <= n`. -/
theorem lemma9_page12_typo_refutation (F : Type*) [CommSemiring F] [Nontrivial F]
    {n k : Nat} (hk : 2 <= k) (hkn : k <= n) :
    let j := n - k
    let vj : Fin n := Fin.mk j (by omega)
    Ne (MvPolynomial.X vj * elemSymSuffix F n j (k - 1)) (elemSymSuffix F n j k) := by
  intro j vj heq
  let s : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => j <= v.val /\ v.val < n - 1)
  have hscard : s.card = k - 1 := by
    let f : Fin (k - 1) -> Fin n := fun t => Fin.mk (j + t.val) (by omega)
    have hbij : s.card = (Finset.univ : Finset (Fin (k - 1))).card := by
      symm
      apply Finset.card_bij (fun (t : Fin (k - 1)) _ => f t)
      . intro t _
        exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (by simp [f]; omega))
      . intro t1 _ t2 _ h12
        apply Fin.ext
        have hv := congrArg Fin.val h12; simp only [f] at hv; omega
      . intro v hv
        have hp := (Finset.mem_filter.mp hv).2
        exact Exists.intro (Fin.mk (v.val - j) (by omega))
          (Exists.intro (Finset.mem_univ _) (Fin.ext (by simp [f]; omega)))
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hs_sub : s <= Finset.univ.filter (fun v : Fin n => j <= v.val) := by
    intro v hv
    exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (Finset.mem_filter.mp hv).2.1)
  have hvj_in_s : Membership.mem s vj := by
    exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (by simp [vj, j]; omega))
  let dBad : Finsupp (Fin n) Nat := Finsupp.single vj 1 + subsetExp s
  have hdBad_vj : dBad vj = 2 := by
    simp only [dBad, Finsupp.add_apply, Finsupp.single_eq_same, subsetExp_apply, hvj_in_s, ite_true]
  have hL : (MvPolynomial.X vj * elemSymSuffix F n j (k - 1)).coeff dBad = 1 := by
    have hd_comm : dBad = subsetExp s + Finsupp.single vj 1 := add_comm _ _
    rw [mul_comm, hd_comm, MvPolynomial.coeff_mul_X, elemSymSuffix_coeff]
    rw [Finset.sum_eq_single s]
    . simp
    . intro t _ hne
      have hne_exp : Not (subsetExp t = subsetExp s) := fun h => hne (subsetExp_injective h)
      simp [hne_exp]
    . intro hnot
      exact False.elim (hnot (Finset.mem_powersetCard.mpr (And.intro hs_sub hscard)))
  have hR : (elemSymSuffix F n j k).coeff dBad = 0 := by
    rw [elemSymSuffix_coeff]
    apply Finset.sum_eq_zero
    intro t _
    have hne : Not (subsetExp t = dBad) := fun h => by
      have hv := congrArg (fun d => d vj) h
      rw [subsetExp_apply, hdBad_vj] at hv
      by_cases hmem : Membership.mem t vj <;> simp [hmem] at hv
    simp [hne]
  have h10 : (1 : F) = 0 := by
    rw [<- hL, heq, hR]
  exact one_ne_zero h10

/-- Vertex index encoder `(a, b) -> a * (r + 1) + b` for the `(k + 1) x (r + 1)` DP grid. -/
def gridIdx (k r : Nat) (a : Nat) (b : Nat) (ha : a <= k) (hb : b <= r) :
    Fin ((k + 1) * (r + 1)) :=
  Fin.mk (a * (r + 1) + b) (by
    have h1 : a * (r + 1) <= k * (r + 1) := Nat.mul_le_mul_right (r + 1) ha
    have h2 : (k + 1) * (r + 1) = k * (r + 1) + (r + 1) := by ring
    omega)

/-- Row coordinate `a` recovered from a grid vertex index via division by `r + 1`. -/
def gridRow (k r : Nat) (v : Fin ((k + 1) * (r + 1))) : Nat := v.val / (r + 1)

/-- Column coordinate `b` recovered from a grid vertex index via modulo `r + 1`. -/
def gridCol (k r : Nat) (v : Fin ((k + 1) * (r + 1))) : Nat := v.val % (r + 1)

/-- Row coordinate of `gridIdx k r a b ha hb` is `a`. -/
theorem gridRow_gridIdx (k r a b : Nat) (ha : a <= k) (hb : b <= r) :
    gridRow k r (gridIdx k r a b ha hb) = a := by
  unfold gridRow gridIdx
  dsimp only
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos r), Nat.div_eq_of_lt (Nat.lt_succ_of_le hb),
    Nat.add_zero]

/-- Column coordinate of `gridIdx k r a b ha hb` is `b`. -/
theorem gridCol_gridIdx (k r a b : Nat) (ha : a <= k) (hb : b <= r) :
    gridCol k r (gridIdx k r a b ha hb) = b := by
  unfold gridCol gridIdx
  dsimp only
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hb)]

/-- Upper bound `gridRow k r v <= k`. -/
theorem gridRow_le (k r : Nat) (v : Fin ((k + 1) * (r + 1))) : gridRow k r v <= k := by
  unfold gridRow
  have hlt : v.val / (r + 1) < k + 1 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos r)).mpr v.isLt
  omega

/-- Upper bound `gridCol k r v <= r`. -/
theorem gridCol_le (k r : Nat) (v : Fin ((k + 1) * (r + 1))) : gridCol k r v <= r := by
  unfold gridCol
  have hlt : v.val % (r + 1) < r + 1 := Nat.mod_lt v.val (Nat.succ_pos r)
  omega

/-- Grid index reconstruction from row and column coordinates. -/
theorem gridIdx_gridRow_gridCol (k r : Nat) (v : Fin ((k + 1) * (r + 1))) :
    gridIdx k r (gridRow k r v) (gridCol k r v) (gridRow_le k r v) (gridCol_le k r v) = v := by
  apply Fin.ext
  unfold gridIdx gridRow gridCol
  dsimp only
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- Vertical variable-labeled edges `(a, b) -(x_{a+b})-> (a + 1, b)` for `a < k, b <= n - k`. -/
def elemSymVertEdges (F : Type*) (n k : Nat) (hkn : k <= n) :
    List (ABPEdge F n ((k + 1) * (n - k + 1))) :=
  let r := n - k
  (List.finRange ((k + 1) * (r + 1))).filterMap (fun v =>
    let a := gridRow k r v
    let b := gridCol k r v
    if ha : a < k then
      some { src := v
             dst := gridIdx k r (a + 1) b ha (gridCol_le k r v)
             label := .var (Fin.mk (a + b) (by have := gridCol_le k r v; omega)) }
    else none)

/-- Horizontal constant-`1` edges `(a, b) -(1)-> (a, b + 1)` for `a <= k, b < n - k`. -/
def elemSymHorizEdges (F : Type*) [CommSemiring F] (n k : Nat) (_hkn : k <= n) :
    List (ABPEdge F n ((k + 1) * (n - k + 1))) :=
  let r := n - k
  (List.finRange ((k + 1) * (r + 1))).filterMap (fun v =>
    let a := gridRow k r v
    let b := gridCol k r v
    if hb : b < r then
      some { src := v
             dst := gridIdx k r a (b + 1) (gridRow_le k r v) hb
             label := .const 1 }
    else none)

/-- Repaired Lemma 9 `(a, b)` diagonal DP grid `OrderedABP F n` computing `S_n^k` for `k <= n`. -/
def elemSymGridABP (F : Type*) [CommSemiring F] (n k : Nat) (hkn : k <= n) : OrderedABP F n where
  numVerts := (k + 1) * (n - k + 1)
  depth := n
  src := gridIdx k (n - k) 0 0 (Nat.zero_le k) (Nat.zero_le (n - k))
  sink := gridIdx k (n - k) k (n - k) (Nat.le_refl k) (Nat.le_refl (n - k))
  level := fun v => gridRow k (n - k) v + gridCol k (n - k) v
  edges := elemSymVertEdges F n k hkn ++ elemSymHorizEdges F n k hkn
  level_src := by simp [gridRow_gridIdx, gridCol_gridIdx]
  level_sink := by simp [gridRow_gridIdx, gridCol_gridIdx]; omega
  level_le := fun v => by
    have h1 := gridRow_le k (n - k) v
    have h2 := gridCol_le k (n - k) v
    omega
  src_unique := fun v hv => by
    have hr : gridRow k (n - k) v = 0 := by omega
    have hc : gridCol k (n - k) v = 0 := by omega
    rw [<- gridIdx_gridRow_gridCol k (n - k) v]
    apply Fin.ext; simp [gridIdx, hr, hc]
  sink_unique := fun v hv => by
    have h1 := gridRow_le k (n - k) v
    have h2 := gridCol_le k (n - k) v
    have hr : gridRow k (n - k) v = k := by omega
    have hc : gridCol k (n - k) v = n - k := by omega
    rw [<- gridIdx_gridRow_gridCol k (n - k) v]
    apply Fin.ext; simp [gridIdx, hr, hc]
  edge_layered := by
    intro e he
    rcases List.mem_append.mp he with hv | hh
    . cases List.mem_filterMap.mp hv with
      | intro v hv0 =>
          have hopt := hv0.2
          by_cases ha : gridRow k (n - k) v < k
          . simp only [ha, dite_true] at hopt
            injection hopt with heq; subst heq
            simp only [gridRow_gridIdx, gridCol_gridIdx]; omega
          . simp [ha] at hopt
    . cases List.mem_filterMap.mp hh with
      | intro v hv0 =>
          have hopt := hv0.2
          by_cases hb : gridCol k (n - k) v < n - k
          . simp only [hb, dite_true] at hopt
            injection hopt with heq; subst heq
            simp only [gridRow_gridIdx, gridCol_gridIdx]; omega
          . simp [hb] at hopt

/-- Every variable-labeled edge in `elemSymGridABP` lies strictly at level `i.val`. -/
theorem elemSymGridABP_var_level (F : Type*) [CommSemiring F] (n k : Nat) (hkn : k <= n)
    (e : ABPEdge F n (elemSymGridABP F n k hkn).numVerts)
    (he : Membership.mem (elemSymGridABP F n k hkn).edges e)
    (i : Fin n) (hi : e.label = .var i) :
    (elemSymGridABP F n k hkn).level e.src = i.val := by
  rcases List.mem_append.mp he with hv | hh
  . cases List.mem_filterMap.mp hv with
    | intro v hv0 =>
        have hopt := hv0.2
        by_cases ha : gridRow k (n - k) v < k
        . simp only [ha, dite_true] at hopt
          injection hopt with heq; subst heq
          simp only [ABPLabel.var.injEq] at hi
          have hval := congrArg Fin.val hi
          exact hval
        . simp [ha] at hopt
  . cases List.mem_filterMap.mp hh with
    | intro v hv0 =>
        have hopt := hv0.2
        by_cases hb : gridCol k (n - k) v < n - k
        . simp only [hb, dite_true] at hopt
          injection hopt with heq; subst heq; cases hi
        . simp [hb] at hopt

/-- `elemSymGridABP` is strictly `Equiv.refl (Fin n)`-oblivious. -/
theorem elemSymGridABP_isPiOblivious (F : Type*) [CommSemiring F] (n k : Nat) (hkn : k <= n) :
    (elemSymGridABP F n k hkn).IsPiOblivious (Equiv.refl (Fin n)) := by
  intro e1 e2 he1 he2 i j hi hj
  have h1 := elemSymGridABP_var_level F n k hkn e1 he1 i hi
  have h2 := elemSymGridABP_var_level F n k hkn e2 he2 j hj
  rw [h1, h2]
  exact And.intro (fun h => h) (fun h => congrArg Fin.val h)

/-- Exact vertex size of `elemSymGridABP`: `(k + 1) * (n - k + 1)`. -/
theorem elemSymGridABP_size (F : Type*) [CommSemiring F] (n k : Nat) (hkn : k <= n) :
    (elemSymGridABP F n k hkn).size = (k + 1) * (n - k + 1) := rfl

/-- Sharp per-variable read count bound for `elemSymGridABP`: `readCount i <= min k (n - k + 1)`. -/
theorem elemSymGridABP_readCount_le (F : Type*) [CommSemiring F] (n k : Nat) (hkn : k <= n)
    (i : Fin n) :
    (elemSymGridABP F n k hkn).readCount i <= min k (n - k + 1) := by
  let r := n - k
  have hhoriz0 : ((elemSymHorizEdges F n k hkn).filter (fun e => e.label.isVar i)).length = 0 := by
    have hnil : forall l : List (Fin ((k + 1) * (r + 1))),
        ((l.filterMap (fun v =>
          if hb : gridCol k r v < r then
            some ({ src := v
                    dst := gridIdx k r (gridRow k r v) (gridCol k r v + 1) (gridRow_le k r v) hb
                    label := .const 1 } : ABPEdge F n ((k + 1) * (r + 1)))
          else none)).filter (fun e => e.label.isVar i)) = [] := by
      intro l
      induction l with
      | nil => rfl
      | cons v tl ih =>
          simp only [List.filterMap_cons]
          by_cases hb : gridCol k r v < r
          . simp only [hb, dite_true, List.filter_cons]; exact ih
          . simp only [hb, dite_false]; exact ih
    rw [elemSymHorizEdges, hnil]; rfl
  have hread_eq : (elemSymGridABP F n k hkn).readCount i =
      ((List.finRange ((k + 1) * (r + 1))).filter (fun v =>
        decide (gridRow k r v < k /\ gridRow k r v + gridCol k r v = i.val))).length := by
    unfold OrderedABP.readCount elemSymGridABP
    dsimp only
    rw [List.filter_append, List.length_append, hhoriz0, Nat.add_zero]
    have hfilt : forall l : List (Fin ((k + 1) * (r + 1))),
        ((l.filterMap (fun v =>
          if ha : gridRow k r v < k then
            some ({ src := v
                    dst := gridIdx k r (gridRow k r v + 1) (gridCol k r v) ha (gridCol_le k r v)
                    label := .var (Fin.mk (gridRow k r v + gridCol k r v)
                      (by have := gridCol_le k r v; omega)) } :
                      ABPEdge F n ((k + 1) * (r + 1)))
          else none)).filter (fun e => e.label.isVar i)).length =
        (l.filter (fun v =>
          decide (gridRow k r v < k /\ gridRow k r v + gridCol k r v = i.val))).length := by
      intro l
      induction l with
      | nil => rfl
      | cons v tl ih =>
          simp only [List.filterMap_cons, List.filter_cons]
          by_cases ha : gridRow k r v < k
          . simp only [ha, dite_true, List.filter_cons]
            by_cases heq : gridRow k r v + gridCol k r v = i.val
            . have hfeq : Fin.mk (gridRow k r v + gridCol k r v)
                  (by have := gridCol_le k r v; omega) = i := Fin.ext heq
              have hv_true : (ABPLabel.var (Fin.mk (gridRow k r v + gridCol k r v)
                  (by have := gridCol_le k r v; omega)) : ABPLabel F n).isVar i = true := by
                simp [ABPLabel.isVar, hfeq]
              rw [hv_true]
              simp [heq, ih]
            . have hfne : Not (Fin.mk (gridRow k r v + gridCol k r v)
                  (by have := gridCol_le k r v; omega) = i) := fun h => heq (congrArg Fin.val h)
              have hv_false : (ABPLabel.var (Fin.mk (gridRow k r v + gridCol k r v)
                  (by have := gridCol_le k r v; omega)) : ABPLabel F n).isVar i = false := by
                simp [ABPLabel.isVar, hfne]
              rw [hv_false]
              simp [heq, ih]
          . simp [ha, ih]
    exact hfilt (List.finRange ((k + 1) * (r + 1)))
  rw [hread_eq]
  have hcard_eq : ((List.finRange ((k + 1) * (r + 1))).filter (fun v =>
        decide (gridRow k r v < k /\ gridRow k r v + gridCol k r v = i.val))).length =
      (Finset.univ.filter (fun v : Fin ((k + 1) * (r + 1)) =>
        gridRow k r v < k /\ gridRow k r v + gridCol k r v = i.val)).card := by
    have hnodup : ((List.finRange ((k + 1) * (r + 1))).filter (fun v =>
        decide (gridRow k r v < k /\ gridRow k r v + gridCol k r v = i.val))).Nodup :=
      (List.nodup_finRange _).filter _
    rw [<- List.toFinset_card_of_nodup hnodup]
    congr 1
    ext v
    simp
  rw [hcard_eq]
  apply Nat.le_min.mpr
  constructor
  . have hle : (Finset.univ.filter (fun v : Fin ((k + 1) * (r + 1)) =>
        gridRow k r v < k /\ gridRow k r v + gridCol k r v = i.val)).card <=
        (Finset.range k).card := by
      apply Finset.card_le_card_of_injOn (gridRow k r)
      . intro v hv
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hv).2.1
      . intro v1 hv1 v2 hv2 hreq
        have h1 := (Finset.mem_filter.mp hv1).2.2
        have h2 := (Finset.mem_filter.mp hv2).2.2
        have hceq : gridCol k r v1 = gridCol k r v2 := by omega
        rw [<- gridIdx_gridRow_gridCol k r v1, <- gridIdx_gridRow_gridCol k r v2]
        apply Fin.ext; simp [gridIdx, hreq, hceq]
    rw [Finset.card_range] at hle; exact hle
  . have hle : (Finset.univ.filter (fun v : Fin ((k + 1) * (r + 1)) =>
        gridRow k r v < k /\ gridRow k r v + gridCol k r v = i.val)).card <=
        (Finset.range (r + 1)).card := by
      apply Finset.card_le_card_of_injOn (gridCol k r)
      . intro v _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (gridCol_le k r v))
      . intro v1 hv1 v2 hv2 hceq
        have h1 := (Finset.mem_filter.mp hv1).2.2
        have h2 := (Finset.mem_filter.mp hv2).2.2
        have hreq : gridRow k r v1 = gridRow k r v2 := by omega
        rw [<- gridIdx_gridRow_gridCol k r v1, <- gridIdx_gridRow_gridCol k r v2]
        apply Fin.ext; simp [gridIdx, hreq, hceq]
    rw [Finset.card_range] at hle; exact hle

/-- Exact evaluation of `elemSymGridABP`: computes `elemSymPoly F n k` over every commutative
semiring `F`. -/
theorem elemSymGridABP_evalPoly (F : Type*) [CommSemiring F] (n k : Nat) (hkn : k <= n) :
    (elemSymGridABP F n k hkn).evalPoly = elemSymPoly F n k := by
  let r := n - k
  let A := elemSymGridABP F n k hkn
  have hsteps : forall (t : Nat) (a b : Nat) (ha : a <= k) (hb : b <= r),
      a + b + t = n ->
      A.evalSteps t (gridIdx k r a b ha hb) A.sink = elemSymSuffix F n (a + b) (k - a) := by
    intro t
    induction t with
    | zero =>
        intro a b ha hb hsum
        have hak : a = k := by omega
        have hbr : b = r := by omega
        have hsink : gridIdx k r a b ha hb = A.sink := by
          apply Fin.ext; simp [A, elemSymGridABP, gridIdx, hak, hbr, r]
        rw [hsink, hak, Nat.sub_self, elemSymSuffix_deg_zero]
        simp [OrderedABP.evalSteps, OrderedABP.evalStepsFilt]
    | succ t iht =>
        intro a b ha hb hsum
        have hstep_eq : A.evalSteps (t + 1) (gridIdx k r a b ha hb) A.sink =
            ((elemSymVertEdges F n k hkn ++ elemSymHorizEdges F n k hkn).map (fun e =>
              if e.src = gridIdx k r a b ha hb then
                e.label.toPoly * A.evalSteps t e.dst A.sink
              else 0)).sum := by
          change ((elemSymVertEdges F n k hkn ++ elemSymHorizEdges F n k hkn).map (fun e =>
            if e.src = gridIdx k r a b ha hb then
              if true = true then e.label.toPoly * A.evalSteps t e.dst A.sink else 0
            else 0)).sum = _
          simp
        rw [hstep_eq, List.map_append, List.sum_append]
        have hV : ((elemSymVertEdges F n k hkn).map (fun e =>
            if e.src = gridIdx k r a b ha hb then
              e.label.toPoly * A.evalSteps t e.dst A.sink
            else 0)).sum =
            if ha_lt : a < k then
              MvPolynomial.X (Fin.mk (a + b) (by omega)) * elemSymSuffix F n (a + b + 1) (k - (a + 1))
            else 0 := by
          unfold elemSymVertEdges
          dsimp only
          rw [list_sum_map_filterMap, list_sum_map_finRange]
          rw [Finset.sum_eq_single (gridIdx k r a b ha hb)]
          . have hgr : gridRow k (n - k) (gridIdx k r a b ha hb) = a := gridRow_gridIdx k (n - k) a b ha hb
            have hgc : gridCol k (n - k) (gridIdx k r a b ha hb) = b := gridCol_gridIdx k (n - k) a b ha hb
            simp only [hgr, hgc]
            by_cases ha_lt : a < k
            . simp only [ha_lt, dite_true, ite_true, ABPLabel.toPoly]
              rw [iht (a + 1) b ha_lt hb (by omega)]
              have hab : a + 1 + b = a + b + 1 := by omega
              rw [hab]
            . simp [ha_lt]
          . intro v _ hne
            by_cases hrv : gridRow k (n - k) v < k
            . simp only [hrv, dite_true, hne, ite_false]
            . simp only [hrv, dite_false]
          . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        have hH : ((elemSymHorizEdges F n k hkn).map (fun e =>
            if e.src = gridIdx k r a b ha hb then
              e.label.toPoly * A.evalSteps t e.dst A.sink
            else 0)).sum =
            if hb_lt : b < r then
              elemSymSuffix F n (a + b + 1) (k - a)
            else 0 := by
          unfold elemSymHorizEdges
          dsimp only
          rw [list_sum_map_filterMap, list_sum_map_finRange]
          rw [Finset.sum_eq_single (gridIdx k r a b ha hb)]
          . have hgr : gridRow k (n - k) (gridIdx k r a b ha hb) = a := gridRow_gridIdx k (n - k) a b ha hb
            have hgc : gridCol k (n - k) (gridIdx k r a b ha hb) = b := gridCol_gridIdx k (n - k) a b ha hb
            simp only [hgr, hgc]
            by_cases hb_lt : b < r
            . have hb_lt' : b < n - k := hb_lt
              simp only [hb_lt, hb_lt', dite_true, ite_true, ABPLabel.toPoly, map_one, one_mul]
              rw [iht a (b + 1) ha hb_lt (by omega)]
              have hab : a + (b + 1) = a + b + 1 := by omega
              rw [hab]
            . have hb_nlt' : Not (b < n - k) := hb_lt
              simp only [hb_lt, hb_nlt', dite_false]
          . intro v _ hne
            by_cases hcv : gridCol k (n - k) v < n - k
            . simp only [hcv, dite_true, hne, ite_false]
            . simp only [hcv, dite_false]
          . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
        rw [hV, hH]
        by_cases ha_lt : a < k
        . have hd : k - a = (k - (a + 1)) + 1 := by omega
          have hj_lt : a + b < n := by omega
          rw [hd, elemSymSuffix_succ F hj_lt (k - (a + 1)), <- hd]
          by_cases hb_lt : b < r
          . simp only [ha_lt, hb_lt, dite_true]
          . simp only [ha_lt, hb_lt, dite_true, dite_false]
            have hz : elemSymSuffix F n (a + b + 1) (k - a) = 0 :=
              elemSymSuffix_eq_zero_of_lt F (by omega) (by omega)
            rw [hz]
        . have hak : a = k := by omega
          have hb_lt : b < r := by omega
          simp only [ha_lt, hb_lt, dite_false, dite_true, zero_add]
          rw [hak, Nat.sub_self, elemSymSuffix_deg_zero, elemSymSuffix_deg_zero]
  have h0 := hsteps n 0 0 (Nat.zero_le k) (Nat.zero_le r) (by omega)
  simp only [Nat.zero_add, Nat.sub_zero, elemSymSuffix_zero_start] at h0
  exact h0

/-- Repaired Lemma 9 (Jansen-Qiao-Sarma 2010): for all `k <= n`, `elemSymPoly F n k` lies in
`InObliviousReadKClass F n (min k (n - k + 1))` (and hence in `InReadKClass F n k`), witnessed by
the `(a, b)` diagonal DP grid of size `(k + 1) * (n - k + 1)`. -/
theorem lemma9_elemSym_upper_bound (F : Type*) [CommSemiring F] (n k : Nat) (hkn : k <= n) :
    InObliviousReadKClass F n (min k (n - k + 1)) (elemSymPoly F n k) /\
    InObliviousReadKClass F n k (elemSymPoly F n k) := by
  constructor
  . exact Exists.intro (elemSymGridABP F n k hkn)
      (Exists.intro (Equiv.refl (Fin n))
        (And.intro (elemSymGridABP_isPiOblivious F n k hkn)
          (And.intro (fun i => elemSymGridABP_readCount_le F n k hkn i)
            (elemSymGridABP_evalPoly F n k hkn))))
  . exact Exists.intro (elemSymGridABP F n k hkn)
      (Exists.intro (Equiv.refl (Fin n))
        (And.intro (elemSymGridABP_isPiOblivious F n k hkn)
          (And.intro (fun i => Nat.le_trans (elemSymGridABP_readCount_le F n k hkn i) (Nat.min_le_left _ _))
            (elemSymGridABP_evalPoly F n k hkn))))

/-- Sharpness of the `n >= 2 * k - 1` threshold in Lemma 8 / Theorem 6: for every `k >= 2`,
`S_{2k-2}^k` is computed by an oblivious read-`(k - 1)` OABP of size `(k + 1) * (k - 1)`. -/
theorem lemma9_threshold_sharp (F : Type*) [CommSemiring F] {k : Nat} (hk : 2 <= k) :
    InObliviousReadKClass F (2 * k - 2) (k - 1) (elemSymPoly F (2 * k - 2) k) /\
    InReadKClass F (2 * k - 2) (k - 1) (elemSymPoly F (2 * k - 2) k) := by
  have hkn : k <= 2 * k - 2 := by omega
  have hmin : min k ((2 * k - 2) - k + 1) = k - 1 := by omega
  have hub := (lemma9_elemSym_upper_bound F (2 * k - 2) k hkn).1
  rw [hmin] at hub
  refine And.intro hub ?_
  cases hub with
  | intro A hA =>
      cases hA with
      | intro pi hpi =>
          exact Exists.intro A (Exists.intro pi
            (And.intro hpi.1.isPiOrdered (And.intro hpi.2.1 hpi.2.2)))

end ElemSymAndLemma9

/-! ## Section 2: Lemma 8 and Theorem 6 (Strict `R_{k-1} < R_k` Read Hierarchy) -/

section StrictReadHierarchy

/-- Symmetry of `elemSymPoly` under any permutation `pi` of `Fin n`. -/
theorem rename_elemSymPoly {F : Type*} [CommSemiring F] {n k : Nat} (pi : Equiv.Perm (Fin n)) :
    MvPolynomial.rename pi (elemSymPoly F n k) = elemSymPoly F n k := by
  classical
  unfold elemSymPoly
  rw [map_sum]
  apply Finset.sum_bij (fun (s : Finset (Fin n)) _ => s.map pi.toEmbedding)
  . intro s hs
    have hcard := (Finset.mem_powersetCard.mp hs).2
    exact Finset.mem_powersetCard.mpr (And.intro (Finset.subset_univ _) (by rw [Finset.card_map, hcard]))
  . intro s1 _ s2 _ h12
    ext v
    have hmem := congrArg (fun t => Membership.mem t (pi v)) h12
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hmem
    constructor
    . intro hv1
      have hex : exists a, Membership.mem s2 a /\ pi a = pi v :=
        hmem.mp (Exists.intro v (And.intro hv1 rfl))
      cases hex with | intro a ha => rw [<- pi.injective ha.2]; exact ha.1
    . intro hv2
      have hex : exists a, Membership.mem s1 a /\ pi a = pi v :=
        hmem.mpr (Exists.intro v (And.intro hv2 rfl))
      cases hex with | intro a ha => rw [<- pi.injective ha.2]; exact ha.1
  . intro t ht
    refine Exists.intro (t.map pi.symm.toEmbedding) (Exists.intro ?_ ?_)
    . have hcard := (Finset.mem_powersetCard.mp ht).2
      exact Finset.mem_powersetCard.mpr (And.intro (Finset.subset_univ _) (by rw [Finset.card_map, hcard]))
    . ext v
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      . intro h
        cases h with | intro a ha =>
          cases ha.1 with | intro b hb =>
            rw [<- ha.2, <- hb.2, Equiv.apply_symm_apply]; exact hb.1
      . intro hv
        exact Exists.intro (pi.symm v) (And.intro
          (Exists.intro v (And.intro hv rfl)) (Equiv.apply_symm_apply pi v))
  . intro s _
    rw [map_prod, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro i _
    exact MvPolynomial.rename_X pi i

/-- Zeroing out trailing variables `m .. n - 1` maps `elemSymPoly F n k` to `elemSymPoly F m k`. -/
theorem aeval_restrictPrefix_elemSymPoly {F : Type*} [CommSemiring F] {n m k : Nat}
    (hmn : m <= n) :
    MvPolynomial.aeval (R := F)
      (fun w : Fin n => if hw : w.val < m then
        (MvPolynomial.X (Fin.mk w.val hw) : MvPolynomial (Fin m) F) else 0)
      (elemSymPoly F n k) = elemSymPoly F m k := by
  classical
  let assign : Fin n -> MvPolynomial (Fin m) F := fun w =>
    if hw : w.val < m then MvPolynomial.X (Fin.mk w.val hw) else 0
  unfold elemSymPoly
  rw [map_sum]
  let P_all := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  let P_good := P_all.filter (fun s => forall w, Membership.mem s w -> w.val < m)
  have hfilt : Finset.sum P_all (fun s =>
        MvPolynomial.aeval (R := F) assign (Finset.prod s (fun i => MvPolynomial.X i))) =
      Finset.sum P_good (fun s =>
        MvPolynomial.aeval (R := F) assign (Finset.prod s (fun i => MvPolynomial.X i))) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ P_all)
    intro s hs hnot
    have hex : exists w, Membership.mem s w /\ Not (w.val < m) := by
      by_cases hall : forall w, Membership.mem s w -> w.val < m
      . exact False.elim (hnot (Finset.mem_filter.mpr (And.intro hs hall)))
      . cases Classical.not_forall.mp hall with
        | intro w hw => exact Exists.intro w (Classical.not_imp.mp hw)
    cases hex with
    | intro w hw =>
        rw [map_prod]
        apply Finset.prod_eq_zero hw.1
        simp only [MvPolynomial.aeval_X, assign, hw.2, dite_false]
  rw [hfilt]
  symm
  apply Finset.sum_bij (fun (t : Finset (Fin m)) _ => t.map (Fin.castLEEmb hmn))
  . intro t ht
    have hcard := (Finset.mem_powersetCard.mp ht).2
    refine Finset.mem_filter.mpr (And.intro
      (Finset.mem_powersetCard.mpr (And.intro (Finset.subset_univ _) (by rw [Finset.card_map, hcard]))) ?_)
    intro w hw
    cases Finset.mem_map.mp hw with
    | intro u hu => rw [<- hu.2]; exact u.isLt
  . intro t1 _ t2 _ h12
    ext u
    have hmem := congrArg (fun s => Membership.mem s (Fin.castLE hmn u)) h12
    simp only [Finset.mem_map, Fin.castLEEmb_apply] at hmem
    constructor
    . intro hu1
      cases hmem.mp (Exists.intro u (And.intro hu1 rfl)) with
      | intro a ha => rw [<- Fin.castLE_injective hmn ha.2]; exact ha.1
    . intro hu2
      cases hmem.mpr (Exists.intro u (And.intro hu2 rfl)) with
      | intro a ha => rw [<- Fin.castLE_injective hmn ha.2]; exact ha.1
  . intro s hs
    have hpair := Finset.mem_filter.mp hs
    have hcard := (Finset.mem_powersetCard.mp hpair.1).2
    have hlt := hpair.2
    let t : Finset (Fin m) := Finset.univ.filter (fun u => Membership.mem s (Fin.castLE hmn u))
    have htmap : t.map (Fin.castLEEmb hmn) = s := by
      ext w
      simp only [Finset.mem_map, Fin.castLEEmb_apply, t, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      . intro h; cases h with | intro u hu => rw [<- hu.2]; exact hu.1
      . intro hw
        have hwl : w.val < m := hlt w hw
        exact Exists.intro (Fin.mk w.val hwl)
          (And.intro (by convert hw; exact Fin.ext rfl) (Fin.ext rfl))
    refine Exists.intro t (Exists.intro ?_ htmap)
    have htc : t.card = k := by
      have hm := congrArg Finset.card htmap
      rw [Finset.card_map, hcard] at hm; exact hm
    exact Finset.mem_powersetCard.mpr (And.intro (Finset.subset_univ _) htc)
  . intro t _
    rw [map_prod, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro u _
    simp only [MvPolynomial.aeval_X, assign, Fin.castLEEmb_apply, Fin.val_castLE, u.isLt, dite_true]

/-- Applying `pderiv (Fin.mk m _)` followed by `middleDropHom F m (Equiv.refl _)` maps
`elemSymPoly F (2 * m + 1) (m + 1)` to `elemSymPoly F (2 * m) m`. -/
theorem middleDropHom_pderiv_elemSymPoly (F : Type*) [CommSemiring F] (m : Nat) :
    let y : Fin (2 * m + 1) := Fin.mk m (by omega)
    middleDropHom F m (Equiv.refl (Fin (2 * m + 1)))
      (MvPolynomial.pderiv y (elemSymPoly F (2 * m + 1) (m + 1))) =
      elemSymPoly F (2 * m) m := by
  classical
  intro y
  unfold elemSymPoly
  rw [map_sum, map_sum]
  let P_all := Finset.powersetCard (m + 1) (Finset.univ : Finset (Fin (2 * m + 1)))
  let P_y := P_all.filter (fun s => Membership.mem s y)
  have hfilt : Finset.sum P_all (fun s =>
        middleDropHom F m (Equiv.refl _)
          (MvPolynomial.pderiv y (Finset.prod s (fun i => MvPolynomial.X i)))) =
      Finset.sum P_y (fun s =>
        middleDropHom F m (Equiv.refl _)
          (MvPolynomial.pderiv y (Finset.prod s (fun i => MvPolynomial.X i)))) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ P_all)
    intro s hs hnot
    have hny : Not (Membership.mem s y) := fun hy => hnot (Finset.mem_filter.mpr (And.intro hs hy))
    have hdep : DependsOnlyOn (fun v : Fin (2 * m + 1) => Ne v y)
        (Finset.prod s (fun i => (MvPolynomial.X i : MvPolynomial (Fin (2 * m + 1)) F))) := by
      apply dependsOnlyOn_finset_prod
      intro i hi
      exact dependsOnlyOn_X (fun heq => hny (by rw [<- heq]; exact hi))
    rw [pderiv_eq_zero_of_dependsOnlyOn hdep (fun h => h rfl), map_zero]
  rw [hfilt]
  let lift : Fin (2 * m) -> Fin (2 * m + 1) := fun u =>
    if hu : u.val < m then Fin.mk u.val (by omega) else Fin.mk (u.val + 1) (by omega)
  have hlift_inj : Function.Injective lift := by
    intro u1 u2 h12
    apply Fin.ext
    have hv := congrArg Fin.val h12
    by_cases h1 : u1.val < m
    . by_cases h2 : u2.val < m
      . simp only [lift, h1, h2, dite_true] at hv; exact hv
      . simp only [lift, h1, h2, dite_true, dite_false] at hv; omega
    . by_cases h2 : u2.val < m
      . simp only [lift, h1, h2, dite_true, dite_false] at hv; omega
      . simp only [lift, h1, h2, dite_false] at hv; omega
  have hlift_ne_y : forall u : Fin (2 * m), Ne (lift u) y := by
    intro u h
    have hv := congrArg Fin.val h
    by_cases hu : u.val < m
    . simp only [lift, hu, dite_true, y] at hv; omega
    . simp only [lift, hu, dite_false, y] at hv; omega
  let liftEmb : Function.Embedding (Fin (2 * m)) (Fin (2 * m + 1)) :=
    Function.Embedding.mk lift hlift_inj
  symm
  apply Finset.sum_bij (fun (t : Finset (Fin (2 * m))) _ => insert y (t.map liftEmb))
  . intro t ht
    have hcard := (Finset.mem_powersetCard.mp ht).2
    have hnot : Not (Membership.mem (t.map liftEmb) y) := by
      intro hmem
      cases Finset.mem_map.mp hmem with | intro u hu => exact hlift_ne_y u hu.2
    refine Finset.mem_filter.mpr (And.intro (Finset.mem_powersetCard.mpr (And.intro
      (Finset.subset_univ _) (by rw [Finset.card_insert_of_notMem hnot, Finset.card_map, hcard])))
      (Finset.mem_insert_self y _))
  . intro t1 _ t2 _ h12
    have hnot1 : Not (Membership.mem (t1.map liftEmb) y) := by
      intro hmem; cases Finset.mem_map.mp hmem with | intro u hu => exact hlift_ne_y u hu.2
    have hnot2 : Not (Membership.mem (t2.map liftEmb) y) := by
      intro hmem; cases Finset.mem_map.mp hmem with | intro u hu => exact hlift_ne_y u hu.2
    have her := congrArg (fun s => s.erase y) h12
    rw [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at her
    ext u
    have hmem := congrArg (fun s => Membership.mem s (lift u)) her
    simp only [Finset.mem_map, liftEmb, Function.Embedding.coeFn_mk] at hmem
    constructor
    . intro hu1
      cases hmem.mp (Exists.intro u (And.intro hu1 rfl)) with
      | intro a ha => rw [<- hlift_inj ha.2]; exact ha.1
    . intro hu2
      cases hmem.mpr (Exists.intro u (And.intro hu2 rfl)) with
      | intro a ha => rw [<- hlift_inj ha.2]; exact ha.1
  . intro s hs
    have hpair := Finset.mem_filter.mp hs
    have hcard := (Finset.mem_powersetCard.mp hpair.1).2
    have hy_in : Membership.mem s y := hpair.2
    let t : Finset (Fin (2 * m)) := Finset.univ.filter (fun u => Membership.mem s (lift u))
    have hmap : t.map liftEmb = s.erase y := by
      ext v
      simp only [Finset.mem_map, liftEmb, Function.Embedding.coeFn_mk, t, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      . intro h
        cases h with | intro u hu => rw [<- hu.2]; exact And.intro (hlift_ne_y u) hu.1
      . intro hv
        have hne_val : Ne v.val m := fun h => hv.1 (Fin.ext h)
        by_cases hlt : v.val < m
        . exact Exists.intro (Fin.mk v.val (by omega))
            (And.intro (by
              have hl : lift (Fin.mk v.val (by omega)) = v := by
                apply Fin.ext; simp [lift, hlt]
              rw [hl]; exact hv.2)
              (by apply Fin.ext; simp [lift, hlt]))
        . exact Exists.intro (Fin.mk (v.val - 1) (by omega))
            (And.intro (by
              have hl : lift (Fin.mk (v.val - 1) (by omega)) = v := by
                have hge : Not (v.val - 1 < m) := by omega
                apply Fin.ext; simp only [lift, hge, dite_false]; omega
              rw [hl]; exact hv.2)
              (by
                have hge : Not (v.val - 1 < m) := by omega
                apply Fin.ext; simp only [lift, hge, dite_false]; omega))
    have hins : insert y (t.map liftEmb) = s := by
      rw [hmap, Finset.insert_erase hy_in]
    refine Exists.intro t (Exists.intro ?_ hins)
    have htc : t.card = m := by
      have hc := congrArg Finset.card hmap
      rw [Finset.card_map, Finset.card_erase_of_mem hy_in, hcard] at hc
      omega
    exact Finset.mem_powersetCard.mpr (And.intro (Finset.subset_univ _) htc)
  . intro t _
    have hnot : Not (Membership.mem (t.map liftEmb) y) := by
      intro hmem; cases Finset.mem_map.mp hmem with | intro u hu => exact hlift_ne_y u hu.2
    rw [Finset.prod_insert hnot, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul]
    have hdep : DependsOnlyOn (fun v : Fin (2 * m + 1) => Ne v y)
        (Finset.prod (t.map liftEmb) (fun i => (MvPolynomial.X i : MvPolynomial (Fin (2 * m + 1)) F))) := by
      apply dependsOnlyOn_finset_prod
      intro i hi
      exact dependsOnlyOn_X (fun heq => hnot (by rw [<- heq]; exact hi))
    rw [pderiv_eq_zero_of_dependsOnlyOn hdep (fun h => h rfl), mul_zero, add_zero]
    rw [map_prod, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro u _
    simp only [middleDropHom, liftEmb, Function.Embedding.coeFn_mk, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_X, Equiv.refl_apply]
    by_cases hu : u.val < m
    . simp only [lift, hu, dite_true]
    . have h1 : Not (u.val + 1 < m) := by omega
      have h2 : Ne (u.val + 1) m := by omega
      simp only [lift, hu, h1, h2, dite_false]
      congr 1

/-- Hamming weight of a Boolean vector `b : Fin m -> Bool`. -/
def hammingWeight {m : Nat} (b : Fin m -> Bool) : Nat :=
  (Finset.univ.filter (fun i : Fin m => b i = true)).card

/-- Exact entries of `partialDerivMat (middleSplitEquiv m) (elemSymPoly F (2 * m) m)`:
entry `(e, f)` equals `1` if `hammingWeight e + hammingWeight f = m` and `0` otherwise. -/
theorem partialDerivMat_elemSymPoly_apply {F : Type*} [CommSemiring F] (m : Nat)
    (e f : Fin m -> Bool) :
    partialDerivMat (middleSplitEquiv m) (elemSymPoly F (2 * m) m) e f =
      if hammingWeight e + hammingWeight f = m then 1 else 0 := by
  classical
  let s : Finset (Fin (2 * m)) := Finset.univ.filter (fun v : Fin (2 * m) =>
    match middleSplitEquiv m v with
    | Sum.inl i => e i = true
    | Sum.inr j => f j = true)
  have hexp : boolExp (middleSplitEquiv m) e f = subsetExp s := by
    ext v
    rw [boolExp_apply, subsetExp_apply]
    have hmem : Membership.mem s v <->
        (match middleSplitEquiv m v with
         | Sum.inl i => e i = true
         | Sum.inr j => f j = true) := by
      simp [s]
    cases hmv : middleSplitEquiv m v with
    | inl i =>
        rw [hmv] at hmem
        cases hei : e i <;> simp [hmem, hei]
    | inr j =>
        rw [hmv] at hmem
        cases hfj : f j <;> simp [hmem, hfj]
  have hscard : s.card = hammingWeight e + hammingWeight f := by
    let sL := s.filter (fun v : Fin (2 * m) => v.val < m)
    let sR := s.filter (fun v : Fin (2 * m) => Not (v.val < m))
    have hsplit : s.card = sL.card + sR.card := by
      have hunion : Union.union sL sR = s := by
        ext v; simp only [sL, sR, Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint sL sR := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [<- hunion, Finset.card_union_of_disjoint hdisj]
    have hL : sL.card = hammingWeight e := by
      symm
      apply Finset.card_bij (fun (i : Fin m) _ => Fin.mk i.val (by omega))
      . intro i hi
        have hei : e i = true := (Finset.mem_filter.mp hi).2
        refine Finset.mem_filter.mpr (And.intro (Finset.mem_filter.mpr (And.intro
          (Finset.mem_univ _) ?_)) (by exact i.isLt))
        change (match middleSplitEquiv m (Fin.mk i.val (by omega)) with
          | Sum.inl a => e a = true
          | Sum.inr b => f b = true)
        simp [middleSplitEquiv, i.isLt, hei]
      . intro i1 _ i2 _ h12
        have hv := congrArg Fin.val h12
        dsimp only at hv
        exact Fin.ext hv
      . intro v hv
        have hp := Finset.mem_filter.mp hv
        have hlt : v.val < m := hp.2
        have hms := (Finset.mem_filter.mp hp.1).2
        simp only [middleSplitEquiv, Equiv.coe_fn_mk, hlt, dite_true] at hms
        exact Exists.intro (Fin.mk v.val hlt)
          (Exists.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hms)) (Fin.ext rfl))
    have hR : sR.card = hammingWeight f := by
      symm
      apply Finset.card_bij (fun (j : Fin m) _ => Fin.mk (m + j.val) (by omega))
      . intro j hj
        have hfj : f j = true := (Finset.mem_filter.mp hj).2
        have hnot : Not (m + j.val < m) := by omega
        refine Finset.mem_filter.mpr (And.intro (Finset.mem_filter.mpr (And.intro
          (Finset.mem_univ _) ?_)) hnot)
        simp only [middleSplitEquiv, Equiv.coe_fn_mk, hnot, dite_false]
        have heq : Fin.mk (m + j.val - m) (by omega) = j := Fin.ext (by change m + j.val - m = j.val; omega)
        rw [heq]; exact hfj
      . intro j1 _ j2 _ h12
        apply Fin.ext
        have hv := congrArg Fin.val h12; dsimp only at hv; omega
      . intro v hv
        have hp := Finset.mem_filter.mp hv
        have hnot : Not (v.val < m) := hp.2
        have hms := (Finset.mem_filter.mp hp.1).2
        simp only [middleSplitEquiv, Equiv.coe_fn_mk, hnot, dite_false] at hms
        exact Exists.intro (Fin.mk (v.val - m) (by omega))
          (Exists.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hms))
            (Fin.ext (by dsimp only; omega)))
    rw [hsplit, hL, hR]
  unfold partialDerivMat
  rw [hexp, elemSymPoly_coeff_subsetExp, hscard]

/-- Rank lower bound `m + 1 <= (partialDerivMat (middleSplitEquiv m) (elemSymPoly F (2 * m) m)).rank`
over every field `F`, via an `(m + 1) x (m + 1)` anti-diagonal involution submatrix `S * S = 1`. -/
theorem elemSymPoly_middle_rank_ge {F : Type*} [Field F] (m : Nat) :
    m + 1 <= (partialDerivMat (middleSplitEquiv m) (elemSymPoly F (2 * m) m)).rank := by
  let vec : Fin (m + 1) -> (Fin m -> Bool) := fun j t => decide (t.val < j.val)
  have hwt : forall j : Fin (m + 1), hammingWeight (vec j) = j.val := by
    intro j
    unfold hammingWeight
    have hbij : (Finset.univ.filter (fun t : Fin m => vec j t = true)).card =
        (Finset.range j.val).card := by
      apply Finset.card_bij (fun (t : Fin m) _ => t.val)
      . intro t ht
        have hlt := (Finset.mem_filter.mp ht).2
        simp only [vec, decide_eq_true_eq] at hlt
        exact Finset.mem_range.mpr hlt
      . intro t1 _ t2 _ h12; exact Fin.ext h12
      . intro a ha
        have hlt : a < j.val := Finset.mem_range.mp ha
        have ham : a < m := by omega
        exact Exists.intro (Fin.mk a ham)
          (Exists.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (by simp [vec, hlt])))
            rfl)
    rw [hbij, Finset.card_range]
  let S : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
    (partialDerivMat (middleSplitEquiv m) (elemSymPoly F (2 * m) m)).submatrix vec vec
  have hS_apply : forall i j : Fin (m + 1), S i j = if i.val + j.val = m then 1 else 0 := by
    intro i j
    simp only [S, Matrix.submatrix_apply, partialDerivMat_elemSymPoly_apply, hwt]
  have hSS : S * S = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    let t0 : Fin (m + 1) := Fin.mk (m - i.val) (by omega)
    rw [Finset.sum_eq_single t0]
    . rw [hS_apply i t0, hS_apply t0 j]
      have h1 : i.val + t0.val = m := by simp only [t0]; omega
      simp only [h1, ite_true, one_mul]
      by_cases hij : i = j
      . subst hij
        have h2 : t0.val + i.val = m := by omega
        simp [h2]
      . have h2 : Not (t0.val + j.val = m) := fun h => hij (Fin.ext (by omega))
        simp [hij, h2]
    . intro t _ hne
      rw [hS_apply i t]
      have h1 : Not (i.val + t.val = m) := fun h => hne (Fin.ext (by simp only [t0]; omega))
      simp [h1]
    . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hunit : IsUnit S := isUnit_iff_exists.mpr (Exists.intro S (And.intro hSS hSS))
  exact matrix_rank_ge_of_isUnit_submatrix _ vec vec hunit

/-- Lemma 8 (Jansen-Qiao-Sarma 2010): for any `k >= 1` and `n >= 2 * k - 1`, any `pi`-ordered ABP
over any field `F` computing `elemSymPoly F n k` must read some variable at least `k` times. -/
theorem lemma8_elemSym_read_lb {F : Type*} [Field F] {n k : Nat}
    (hk : 1 <= k) (hn : 2 * k - 1 <= n)
    (A : OrderedABP F n) (pi : Equiv.Perm (Fin n)) (hord : A.IsPiOrdered pi)
    (heval : A.evalPoly = elemSymPoly F n k) :
    k <= A.maxRead := by
  let m := k - 1
  have hkm : m + 1 = k := by omega
  have hmn : 2 * m + 1 <= n := by omega
  let A1 := A.renameVars pi
  have hA1_ord : A1.IsPiOrdered (Equiv.refl (Fin n)) := A.renameVars_isPiOrdered pi hord
  have hA1_eval : A1.evalPoly = elemSymPoly F n k := by
    rw [A.renameVars_evalPoly pi, heval, rename_elemSymPoly pi]
  let A2 := A1.restrictPrefix hmn
  have hA2_ord : A2.IsPiOrdered (Equiv.refl (Fin (2 * m + 1))) :=
    A1.restrictPrefix_isPiOrdered hmn hA1_ord
  have hA2_eval : A2.evalPoly = elemSymPoly F (2 * m + 1) (m + 1) := by
    rw [A1.restrictPrefix_evalPoly hmn, hA1_eval, aeval_restrictPrefix_elemSymPoly hmn, hkm]
  let y : Fin (2 * m + 1) := Fin.mk m (by omega)
  have hlb := read_ge_pderivMat_rank A2 (Equiv.refl (Fin (2 * m + 1))) hA2_ord
  dsimp only [Equiv.refl_symm, Equiv.refl_apply] at hlb
  rw [hA2_eval, middleDropHom_pderiv_elemSymPoly F m] at hlb
  have hrank : m + 1 <= A2.readCount y := Nat.le_trans (elemSymPoly_middle_rank_ge m) hlb
  have hrc : A2.readCount y = A.readCount (pi.symm (Fin.castLE hmn y)) := by
    rw [A1.restrictPrefix_readCount hmn y]
    have h1 := A.renameVars_readCount pi (pi.symm (Fin.castLE hmn y))
    rw [Equiv.apply_symm_apply] at h1
    exact h1
  rw [hrc, hkm] at hrank
  exact Nat.le_trans hrank (A.readCount_le_maxRead _)

/-- Corollary of Lemma 8: `elemSymPoly F n k` is not in `InReadKClass F n (k - 1)` for `k >= 1`
and `n >= 2 * k - 1` over any field `F`. -/
theorem lemma8_elemSym_not_in_read_pred {F : Type*} [Field F] {n k : Nat}
    (hk : 1 <= k) (hn : 2 * k - 1 <= n) :
    Not (InReadKClass F n (k - 1) (elemSymPoly F n k)) := by
  intro hin
  cases hin with
  | intro A hA =>
      cases hA with
      | intro pi hpi =>
          have hlb := lemma8_elemSym_read_lb hk hn A pi hpi.1 hpi.2.2
          have hub : A.maxRead <= k - 1 := (A.isReadR_iff_maxRead_le (k - 1)).mp hpi.2.1
          omega

/-- Theorem 6 (Jansen-Qiao-Sarma 2010): strict read hierarchy `R_{k-1} != R_k` for every field `F`,
every `k >= 2`, and every `n >= 2 * k - 1`, witnessed by `elemSymPoly F n k`, together with
monotonicity `R_{k-1} <= R_k` and sharpness at `n = 2 * k - 2`. -/
theorem theorem6_strict_read_hierarchy (F : Type*) [Field F] {n k : Nat}
    (hk : 2 <= k) (hn : 2 * k - 1 <= n) :
    (forall p, InReadKClass F n (k - 1) p -> InReadKClass F n k p) /\
    InObliviousReadKClass F n k (elemSymPoly F n k) /\
    InReadKClass F n k (elemSymPoly F n k) /\
    Not (InReadKClass F n (k - 1) (elemSymPoly F n k)) /\
    InObliviousReadKClass F (2 * k - 2) (k - 1) (elemSymPoly F (2 * k - 2) k) := by
  have hkn : k <= n := by omega
  have hub_obl := (lemma9_elemSym_upper_bound F n k hkn).2
  have hub_ord : InReadKClass F n k (elemSymPoly F n k) := by
    cases hub_obl with
    | intro A hA =>
        cases hA with
        | intro pi hpi =>
            exact Exists.intro A (Exists.intro pi
              (And.intro hpi.1.isPiOrdered (And.intro hpi.2.1 hpi.2.2)))
  refine And.intro ?_ (And.intro hub_obl (And.intro hub_ord
    (And.intro (lemma8_elemSym_not_in_read_pred (by omega) hn) (lemma9_threshold_sharp F hk).1)))
  intro p hp
  cases hp with
  | intro A hA =>
      cases hA with
      | intro pi hpi =>
          exact Exists.intro A (Exists.intro pi
            (And.intro hpi.1 (And.intro (fun i => Nat.le_trans (hpi.2.1 i) (by omega)) hpi.2.2)))

end StrictReadHierarchy

/-! ## Section 3: Theorem 7 (`1` vs `2^n` Variable-Order Sensitivity) -/

section OrderSensitivity

/-- Core `2 * n`-variable product `prod_{i=0}^{n-1} (x_i + x_{n+i} + x_i * x_{n+i})` for
Theorem 7's separated-order rank lower bound. -/
noncomputable def orderSepCorePoly (F : Type*) [CommSemiring F] (n : Nat) :
    MvPolynomial (Fin (2 * n)) F :=
  Finset.prod (Finset.univ : Finset (Fin n)) (fun i =>
    MvPolynomial.X (Fin.mk i.val (by omega)) +
    MvPolynomial.X (Fin.mk (n + i.val) (by omega)) +
    MvPolynomial.X (Fin.mk i.val (by omega)) * MvPolynomial.X (Fin.mk (n + i.val) (by omega)))

/-- Paper Theorem 7 polynomial on `2 * n + 1` variables:
`x_0 * prod_{i=0}^{n-1} (x_{2i+1} + x_{2i+2} + x_{2i+1} * x_{2i+2})`. -/
noncomputable def orderSepPoly (F : Type*) [CommSemiring F] (n : Nat) :
    MvPolynomial (Fin (2 * n + 1)) F :=
  MvPolynomial.X (Fin.mk 0 (Nat.succ_pos _)) *
    Finset.prod (Finset.univ : Finset (Fin n)) (fun i =>
      MvPolynomial.X (Fin.mk (2 * i.val + 1) (by omega)) +
      MvPolynomial.X (Fin.mk (2 * i.val + 2) (by omega)) +
      MvPolynomial.X (Fin.mk (2 * i.val + 1) (by omega)) *
        MvPolynomial.X (Fin.mk (2 * i.val + 2) (by omega)))

/-- Anchor vertex `anchor i` (`0 <= i <= n`) at level `3 * i + 1` in `orderSepRead1ABP`. -/
def sepAnchorIdx (n i : Nat) (hi : i <= n) : Fin (5 * n + 2) :=
  Fin.mk (5 * i + 1) (by omega)

/-- Stage-`i` `a_y` vertex at level `3 * i + 2` reached via `x_{2i+1}`. -/
def sepAyIdx (n i : Nat) (hi : i < n) : Fin (5 * n + 2) :=
  Fin.mk (5 * i + 2) (by omega)

/-- Stage-`i` `a_1` vertex at level `3 * i + 2` reached via constant `1`. -/
def sepA1Idx (n i : Nat) (hi : i < n) : Fin (5 * n + 2) :=
  Fin.mk (5 * i + 3) (by omega)

/-- Stage-`i` `b_pass` vertex at level `3 * i + 3` bypassing `x_{2i+2}`. -/
def sepBPassIdx (n i : Nat) (hi : i < n) : Fin (5 * n + 2) :=
  Fin.mk (5 * i + 4) (by omega)

/-- Stage-`i` `b_join` vertex at level `3 * i + 3` feeding the single `x_{2i+2}` edge. -/
def sepBJoinIdx (n i : Nat) (hi : i < n) : Fin (5 * n + 2) :=
  Fin.mk (5 * i + 5) (by omega)

/-- Level assignment for `orderSepRead1ABP` (`src -> 0`, `anchor i -> 3i+1`, `a_y/a_1 -> 3i+2`,
`b_pass/b_join -> 3i+3`). -/
def sepLevel (n : Nat) (v : Fin (5 * n + 2)) : Nat :=
  if v.val = 0 then 0
  else
    let q := (v.val - 1) / 5
    let r := (v.val - 1) % 5
    if r = 0 then 3 * q + 1
    else if r <= 2 then 3 * q + 2
    else 3 * q + 3

/-- Level of `sepAnchorIdx n i hi` is `3 * i + 1`. -/
theorem sepLevel_anchor (n i : Nat) (hi : i <= n) :
    sepLevel n (sepAnchorIdx n i hi) = 3 * i + 1 := by
  unfold sepLevel sepAnchorIdx
  have hsub : 5 * i + 1 - 1 = 5 * i := by omega
  have hdiv : (5 * i) / 5 = i := by omega
  have hmod : (5 * i) % 5 = 0 := by omega
  simp [hsub, hdiv, hmod]

/-- Level of `sepAyIdx n i hi` is `3 * i + 2`. -/
theorem sepLevel_ay (n i : Nat) (hi : i < n) :
    sepLevel n (sepAyIdx n i hi) = 3 * i + 2 := by
  unfold sepLevel sepAyIdx
  have hsub : 5 * i + 2 - 1 = 5 * i + 1 := by omega
  have hdiv : (5 * i + 1) / 5 = i := by omega
  have hmod : (5 * i + 1) % 5 = 1 := by omega
  simp [hsub, hdiv, hmod]

/-- Level of `sepA1Idx n i hi` is `3 * i + 2`. -/
theorem sepLevel_a1 (n i : Nat) (hi : i < n) :
    sepLevel n (sepA1Idx n i hi) = 3 * i + 2 := by
  unfold sepLevel sepA1Idx
  have hsub : 5 * i + 3 - 1 = 5 * i + 2 := by omega
  have hdiv : (5 * i + 2) / 5 = i := by omega
  have hmod : (5 * i + 2) % 5 = 2 := by omega
  simp [hsub, hdiv, hmod]

/-- Level of `sepBPassIdx n i hi` is `3 * i + 3`. -/
theorem sepLevel_bpass (n i : Nat) (hi : i < n) :
    sepLevel n (sepBPassIdx n i hi) = 3 * i + 3 := by
  unfold sepLevel sepBPassIdx
  have hsub : 5 * i + 4 - 1 = 5 * i + 3 := by omega
  have hdiv : (5 * i + 3) / 5 = i := by omega
  have hmod : (5 * i + 3) % 5 = 3 := by omega
  simp [hsub, hdiv, hmod]

/-- Level of `sepBJoinIdx n i hi` is `3 * i + 3`. -/
theorem sepLevel_bjoin (n i : Nat) (hi : i < n) :
    sepLevel n (sepBJoinIdx n i hi) = 3 * i + 3 := by
  unfold sepLevel sepBJoinIdx
  have hsub : 5 * i + 5 - 1 = 5 * i + 4 := by omega
  have hdiv : (5 * i + 4) / 5 = i := by omega
  have hmod : (5 * i + 4) % 5 = 4 := by omega
  simp [hsub, hdiv, hmod]

/-- The 7 edges of the 3-level `join_z` read-once gadget for stage `i : Fin n` computing
`x_{2i+1} + x_{2i+2} + x_{2i+1} * x_{2i+2}` from `anchor i` to `anchor (i + 1)`. -/
def sepGadgetEdges (F : Type*) [CommSemiring F] (n : Nat) (i : Fin n) :
    List (ABPEdge F (2 * n + 1) (5 * n + 2)) :=
  [ { src := sepAnchorIdx n i.val (Nat.le_of_lt i.isLt)
      dst := sepAyIdx n i.val i.isLt
      label := .var (Fin.mk (2 * i.val + 1) (by omega)) },
    { src := sepAnchorIdx n i.val (Nat.le_of_lt i.isLt)
      dst := sepA1Idx n i.val i.isLt
      label := .const 1 },
    { src := sepAyIdx n i.val i.isLt
      dst := sepBPassIdx n i.val i.isLt
      label := .const 1 },
    { src := sepAyIdx n i.val i.isLt
      dst := sepBJoinIdx n i.val i.isLt
      label := .const 1 },
    { src := sepA1Idx n i.val i.isLt
      dst := sepBJoinIdx n i.val i.isLt
      label := .const 1 },
    { src := sepBPassIdx n i.val i.isLt
      dst := sepAnchorIdx n (i.val + 1) i.isLt
      label := .const 1 },
    { src := sepBJoinIdx n i.val i.isLt
      dst := sepAnchorIdx n (i.val + 1) i.isLt
      label := .var (Fin.mk (2 * i.val + 2) (by omega)) } ]

/-- Full edge list of `orderSepRead1ABP`: initial `x_0` edge plus all `n` `join_z` gadgets. -/
def sepAllEdges (F : Type*) [CommSemiring F] (n : Nat) :
    List (ABPEdge F (2 * n + 1) (5 * n + 2)) :=
  { src := Fin.mk 0 (by omega)
    dst := sepAnchorIdx n 0 (Nat.zero_le n)
    label := .var (Fin.mk 0 (Nat.succ_pos _)) } ::
    ((List.finRange n).map (sepGadgetEdges F n)).flatten

/-- Width-`2`, size-`5 * n + 2`, read-`1`, strictly layered `id`-oblivious ABP computing
`orderSepPoly F n` using the `join_z` gadget. -/
def orderSepRead1ABP (F : Type*) [CommSemiring F] (n : Nat) : OrderedABP F (2 * n + 1) where
  numVerts := 5 * n + 2
  depth := 3 * n + 1
  src := Fin.mk 0 (by omega)
  sink := sepAnchorIdx n n (Nat.le_refl n)
  level := sepLevel n
  edges := sepAllEdges F n
  level_src := by simp [sepLevel]
  level_sink := sepLevel_anchor n n (Nat.le_refl n)
  level_le := fun v => by
    unfold sepLevel
    by_cases hv0 : v.val = 0
    . simp [hv0]
    . simp only [hv0, ite_false]
      have hv_lt : v.val < 5 * n + 2 := v.isLt
      have hq : (v.val - 1) / 5 <= n := by omega
      by_cases hr0 : (v.val - 1) % 5 = 0
      . simp only [hr0, ite_true]; omega
      . have hq_lt : (v.val - 1) / 5 < n := by omega
        by_cases hr2 : (v.val - 1) % 5 <= 2
        . simp only [hr0, hr2, ite_false, ite_true]; omega
        . simp only [hr0, hr2, ite_false]; omega
  src_unique := fun v hv => by
    unfold sepLevel at hv
    by_cases hv0 : v.val = 0
    . exact Fin.ext hv0
    . simp only [hv0, ite_false] at hv
      by_cases hr0 : (v.val - 1) % 5 = 0
      . simp only [hr0, ite_true] at hv; omega
      . by_cases hr2 : (v.val - 1) % 5 <= 2
        . simp only [hr0, hr2, ite_false, ite_true] at hv; omega
        . simp only [hr0, hr2, ite_false] at hv; omega
  sink_unique := fun v hv => by
    unfold sepLevel at hv
    apply Fin.ext
    change v.val = 5 * n + 1
    have hv_lt : v.val < 5 * n + 2 := v.isLt
    by_cases hv0 : v.val = 0
    . simp only [hv0, ite_true] at hv; omega
    . simp only [hv0, ite_false] at hv
      by_cases hr0 : (v.val - 1) % 5 = 0
      . simp only [hr0, ite_true] at hv; omega
      . by_cases hr2 : (v.val - 1) % 5 <= 2
        . simp only [hr0, hr2, ite_false, ite_true] at hv; omega
        . simp only [hr0, hr2, ite_false] at hv; omega
  edge_layered := by
    intro e he
    simp only [sepAllEdges, List.mem_cons, List.mem_flatten, List.mem_map] at he
    rcases he with rfl | hrest
    . rw [sepLevel_anchor]; simp [sepLevel]
    . cases hrest with
      | intro l hl =>
          cases hl.1 with
          | intro i hi =>
              have he_in : Membership.mem (sepGadgetEdges F n i) e := by rw [hi.2]; exact hl.2
              simp only [sepGadgetEdges, List.mem_cons, List.not_mem_nil, or_false] at he_in
              rcases he_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              . rw [sepLevel_anchor, sepLevel_ay]
              . rw [sepLevel_anchor, sepLevel_a1]
              . rw [sepLevel_ay, sepLevel_bpass]
              . rw [sepLevel_ay, sepLevel_bjoin]
              . rw [sepLevel_a1, sepLevel_bjoin]
              . rw [sepLevel_bpass, sepLevel_anchor]; omega
              . rw [sepLevel_bjoin, sepLevel_anchor]; omega

/-- Level formula for variable-labeled edges in `orderSepRead1ABP`: every `.var j` edge sits at
the strictly monotone level `0` (for `j = 0`), `3 * i + 1` (for `j = 2i + 1`), or `3 * i + 3`
(for `j = 2i + 2`). -/
def sepVarLevel (j : Nat) : Nat :=
  if j = 0 then 0
  else if j % 2 = 1 then 3 * ((j - 1) / 2) + 1
  else 3 * ((j - 2) / 2) + 3

/-- `sepVarLevel` is strictly increasing on `Nat`. -/
theorem sepVarLevel_strictMono {a b : Nat} (h : a < b) : sepVarLevel a < sepVarLevel b := by
  unfold sepVarLevel
  by_cases ha0 : a = 0
  . subst ha0
    have hb0 : Not (b = 0) := by omega
    by_cases hbm : b % 2 = 1 <;> simp [hb0, hbm]
  . have hb0 : Not (b = 0) := by omega
    by_cases ham : a % 2 = 1
    . by_cases hbm : b % 2 = 1
      . simp only [ha0, hb0, ham, hbm, ite_false, ite_true]; omega
      . simp only [ha0, hb0, ham, hbm, ite_false, ite_true]; omega
    . by_cases hbm : b % 2 = 1
      . simp only [ha0, hb0, ham, hbm, ite_false, ite_true]; omega
      . simp only [ha0, hb0, ham, hbm, ite_false]; omega

/-- `orderSepRead1ABP` is strictly `Equiv.refl (Fin (2 * n + 1))`-oblivious. -/
theorem orderSepRead1ABP_isPiOblivious (F : Type*) [CommSemiring F] (n : Nat) :
    (orderSepRead1ABP F n).IsPiOblivious (Equiv.refl (Fin (2 * n + 1))) := by
  have hvar_lvl : forall (e : ABPEdge F (2 * n + 1) (5 * n + 2)) (j : Fin (2 * n + 1)),
      Membership.mem (sepAllEdges F n) e -> e.label = .var j ->
      sepLevel n e.src = sepVarLevel j.val := by
    intro e j he hj
    simp only [sepAllEdges, List.mem_cons, List.mem_flatten, List.mem_map] at he
    rcases he with rfl | hrest
    . simp only [ABPLabel.var.injEq] at hj
      have hv : j.val = 0 := (congrArg Fin.val hj).symm
      simp [sepLevel, sepVarLevel, hv]
    . cases hrest with
      | intro l hl =>
          cases hl.1 with
          | intro i hi =>
              have he_in : Membership.mem (sepGadgetEdges F n i) e := by rw [hi.2]; exact hl.2
              simp only [sepGadgetEdges, List.mem_cons, List.not_mem_nil, or_false] at he_in
              rcases he_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              . simp only [ABPLabel.var.injEq] at hj
                have hv : j.val = 2 * i.val + 1 := (congrArg Fin.val hj).symm
                rw [sepLevel_anchor, hv]
                unfold sepVarLevel
                have hm : (2 * i.val + 1) % 2 = 1 := by omega
                simp [hm]
              . cases hj
              . cases hj
              . cases hj
              . cases hj
              . cases hj
              . simp only [ABPLabel.var.injEq] at hj
                have hv : j.val = 2 * i.val + 2 := (congrArg Fin.val hj).symm
                rw [sepLevel_bjoin, hv]
                unfold sepVarLevel
                have hm : (2 * i.val + 2) % 2 = 0 := by omega
                simp [hm]
  intro e1 e2 he1 he2 i j hi hj
  have h1 := hvar_lvl e1 i he1 hi
  have h2 := hvar_lvl e2 j he2 hj
  change ((Equiv.refl (Fin (2 * n + 1)) i).val < (Equiv.refl (Fin (2 * n + 1)) j).val ->
    sepLevel n e1.src < sepLevel n e2.src) /\
    (i = j -> sepLevel n e1.src = sepLevel n e2.src)
  rw [h1, h2]
  exact And.intro (fun h => sepVarLevel_strictMono h) (fun h => by rw [h])

/-- Exact size of `orderSepRead1ABP F n`: `5 * n + 2`. -/
theorem orderSepRead1ABP_size (F : Type*) [CommSemiring F] (n : Nat) :
    (orderSepRead1ABP F n).size = 5 * n + 2 := rfl

/-- Width upper bound for `orderSepRead1ABP F n`: width is at most `2` for every `n`. -/
theorem orderSepRead1ABP_width_le (F : Type*) [CommSemiring F] (n : Nat) :
    (orderSepRead1ABP F n).width <= 2 := by
  apply OrderedABP.width_le_of_forall
  intro ell hell
  change ell <= 3 * n + 1 at hell
  change (Finset.univ.filter (fun v : Fin (5 * n + 2) => sepLevel n v = ell)).card <= 2
  by_cases h0 : ell = 0
  . subst h0
    have hsub : Finset.univ.filter (fun v : Fin (5 * n + 2) => sepLevel n v = 0) <=
        {Fin.mk 0 (by omega)} := by
      intro v hv
      rw [Finset.mem_singleton]
      exact (orderSepRead1ABP F n).src_unique v (Finset.mem_filter.mp hv).2
    calc (Finset.univ.filter _).card
        <= ({Fin.mk 0 (by omega)} : Finset (Fin (5 * n + 2))).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ <= 2 := by omega
  . let q := (ell - 1) / 3
    let rem := (ell - 1) % 3
    have hq_le : q <= n := by omega
    by_cases hr0 : rem = 0
    . have hsub : Finset.univ.filter (fun v : Fin (5 * n + 2) => sepLevel n v = ell) <=
          {sepAnchorIdx n q hq_le} := by
        intro v hv
        rw [Finset.mem_singleton]
        have hlv : sepLevel n v = ell := (Finset.mem_filter.mp hv).2
        unfold sepLevel at hlv
        have hv0 : Not (v.val = 0) := fun h => by simp [h] at hlv; omega
        simp only [hv0, ite_false] at hlv
        by_cases hvr0 : (v.val - 1) % 5 = 0
        . simp only [hvr0, ite_true] at hlv
          apply Fin.ext; change v.val = 5 * q + 1; omega
        . by_cases hvr2 : (v.val - 1) % 5 <= 2
          . simp only [hvr0, hvr2, ite_false, ite_true] at hlv; omega
          . simp only [hvr0, hvr2, ite_false] at hlv; omega
      calc (Finset.univ.filter _).card
          <= ({sepAnchorIdx n q hq_le} : Finset (Fin (5 * n + 2))).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ <= 2 := by omega
    . have hq_lt : q < n := by omega
      by_cases hr1 : rem = 1
      . have hsub : Finset.univ.filter (fun v : Fin (5 * n + 2) => sepLevel n v = ell) <=
            ({sepAyIdx n q hq_lt, sepA1Idx n q hq_lt} : Finset (Fin (5 * n + 2))) := by
          intro v hv
          have hlv : sepLevel n v = ell := (Finset.mem_filter.mp hv).2
          unfold sepLevel at hlv
          have hv0 : Not (v.val = 0) := fun h => by simp [h] at hlv; omega
          simp only [hv0, ite_false] at hlv
          by_cases hvr0 : (v.val - 1) % 5 = 0
          . simp only [hvr0, ite_true] at hlv; omega
          . by_cases hvr2 : (v.val - 1) % 5 <= 2
            . simp only [hvr0, hvr2, ite_false, ite_true] at hlv
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, sepAyIdx, sepA1Idx]
              omega
            . simp only [hvr0, hvr2, ite_false] at hlv; omega
        calc (Finset.univ.filter _).card
            <= ({sepAyIdx n q hq_lt, sepA1Idx n q hq_lt} : Finset (Fin (5 * n + 2))).card :=
              Finset.card_le_card hsub
          _ <= 2 := Finset.card_le_two
      . have hsub : Finset.univ.filter (fun v : Fin (5 * n + 2) => sepLevel n v = ell) <=
            ({sepBPassIdx n q hq_lt, sepBJoinIdx n q hq_lt} : Finset (Fin (5 * n + 2))) := by
          intro v hv
          have hlv : sepLevel n v = ell := (Finset.mem_filter.mp hv).2
          unfold sepLevel at hlv
          have hv0 : Not (v.val = 0) := fun h => by simp [h] at hlv; omega
          simp only [hv0, ite_false] at hlv
          by_cases hvr0 : (v.val - 1) % 5 = 0
          . simp only [hvr0, ite_true] at hlv; omega
          . by_cases hvr2 : (v.val - 1) % 5 <= 2
            . simp only [hvr0, hvr2, ite_false, ite_true] at hlv; omega
            . simp only [hvr0, hvr2, ite_false] at hlv
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, sepBPassIdx,
                sepBJoinIdx]
              omega
        calc (Finset.univ.filter _).card
            <= ({sepBPassIdx n q hq_lt, sepBJoinIdx n q hq_lt} : Finset (Fin (5 * n + 2))).card :=
              Finset.card_le_card hsub
          _ <= 2 := Finset.card_le_two

/-- Helper: filtering a flattened list of lists sums the filtered lengths. -/
theorem list_filter_flatten_length {alpha : Type*} (p : alpha -> Bool) (ls : List (List alpha)) :
    (ls.flatten.filter p).length = (ls.map (fun l => (l.filter p).length)).sum := by
  induction ls with
  | nil => rfl
  | cons l tl ih =>
      simp only [List.flatten_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, ih]

/-- Every variable in `orderSepRead1ABP F n` is read strictly once (`readCount j = 1`). -/
theorem orderSepRead1ABP_readCount (F : Type*) [CommSemiring F] (n : Nat) (j : Fin (2 * n + 1)) :
    (orderSepRead1ABP F n).readCount j = 1 := by
  unfold OrderedABP.readCount orderSepRead1ABP sepAllEdges
  dsimp only
  rw [List.filter_cons]
  have hflat : ((((List.finRange n).map (sepGadgetEdges F n)).flatten).filter
      (fun e => e.label.isVar j)).length =
      Finset.sum (Finset.univ : Finset (Fin n)) (fun i =>
        ((sepGadgetEdges F n i).filter (fun e => e.label.isVar j)).length) := by
    rw [list_filter_flatten_length, List.map_map, list_sum_map_finRange]
    rfl
  have hgadget : forall i : Fin n,
      ((sepGadgetEdges F n i).filter (fun e => e.label.isVar j)).length =
        (if 2 * i.val + 1 = j.val then 1 else 0) + (if 2 * i.val + 2 = j.val then 1 else 0) := by
    intro i
    simp only [sepGadgetEdges, List.filter_cons, List.filter_nil, ABPLabel.isVar]
    by_cases h1 : 2 * i.val + 1 = j.val
    . have h2 : Not (2 * i.val + 2 = j.val) := by omega
      simp [Fin.ext_iff, h1, h2]
    . by_cases h2 : 2 * i.val + 2 = j.val
      . simp [Fin.ext_iff, h1, h2]
      . simp [Fin.ext_iff, h1, h2]
  by_cases hj0 : j.val = 0
  . have hjf : Fin.mk 0 (Nat.succ_pos _) = j := Fin.ext hj0.symm
    have hvar0 : (ABPLabel.var (Fin.mk 0 (Nat.succ_pos _)) : ABPLabel F (2 * n + 1)).isVar j = true := by
      simp [ABPLabel.isVar, hjf]
    simp only [hvar0, ite_true, List.length_cons, hflat]
    have hz : Finset.sum (Finset.univ : Finset (Fin n)) (fun i =>
        ((sepGadgetEdges F n i).filter (fun e => e.label.isVar j)).length) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hgadget i]
      have h1 : Not (2 * i.val + 1 = j.val) := by omega
      have h2 : Not (2 * i.val + 2 = j.val) := by omega
      simp [h1, h2]
    rw [hz]
  . have hjf : Not ((0 : Fin (2 * n + 1)) = j) := fun h => hj0 (congrArg Fin.val h).symm
    have hvar0 : (ABPLabel.var (Fin.mk 0 (Nat.succ_pos _)) : ABPLabel F (2 * n + 1)).isVar j = false := by
      simp [ABPLabel.isVar, hjf]
    simp only [hvar0, Bool.false_eq_true, ite_false, hflat]
    let i0 : Fin n := Fin.mk ((j.val - 1) / 2) (by omega)
    rw [Finset.sum_eq_single i0]
    . rw [hgadget i0]
      by_cases hodd : j.val % 2 = 1
      . have h1 : 2 * i0.val + 1 = j.val := by simp only [i0]; omega
        have h2 : Not (2 * i0.val + 2 = j.val) := by omega
        simp [h1, h2]
      . have h1 : Not (2 * i0.val + 1 = j.val) := by simp only [i0]; omega
        have h2 : 2 * i0.val + 2 = j.val := by simp only [i0]; omega
        simp [h1, h2]
    . intro i _ hne
      rw [hgadget i]
      have h1 : Not (2 * i.val + 1 = j.val) := fun h => hne (Fin.ext (by simp only [i0]; omega))
      have h2 : Not (2 * i.val + 2 = j.val) := fun h => hne (Fin.ext (by simp only [i0]; omega))
      simp [h1, h2]
    . intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Helper: mapping and summing over a flattened list equals summing the mapped sublists. -/
theorem list_sum_map_flatten {R alpha : Type*} [AddCommMonoid R] (f : alpha -> R)
    (ls : List (List alpha)) :
    (ls.flatten.map f).sum = (ls.map (fun l => (l.map f).sum)).sum := by
  induction ls with
  | nil => rfl
  | cons l tl ih =>
      simp only [List.flatten_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- Outgoing edge sum from any vertex `u` belonging to stage `i0 : Fin n` (with
`5 * i0 + 1 <= u.val <= 5 * i0 + 5`) restricts exclusively to `sepGadgetEdges F n i0`. -/
theorem sepAllEdges_sum_at_stage {F : Type*} [CommSemiring F] (n : Nat) (i0 : Fin n)
    (u : Fin (5 * n + 2)) (hu_lo : 5 * i0.val + 1 <= u.val) (hu_hi : u.val <= 5 * i0.val + 5)
    (val : ABPEdge F (2 * n + 1) (5 * n + 2) -> MvPolynomial (Fin (2 * n + 1)) F) :
    ((sepAllEdges F n).map (fun e => if e.src = u then val e else 0)).sum =
      ((sepGadgetEdges F n i0).map (fun e => if e.src = u then val e else 0)).sum := by
  unfold sepAllEdges
  rw [List.map_cons, List.sum_cons]
  have hne0 : Not (Fin.mk 0 (by omega) = u) := fun h => by
    have hv := congrArg Fin.val h; dsimp only at hv; omega
  simp only [hne0, ite_false, zero_add]
  rw [list_sum_map_flatten, List.map_map, list_sum_map_finRange]
  rw [Finset.sum_eq_single i0]
  . rfl
  . intro i _ hne
    apply list_sum_map_eq_zero
    intro e he
    have hsrc_range : 5 * i.val + 1 <= e.src.val /\ e.src.val <= 5 * i.val + 5 := by
      simp only [sepGadgetEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [sepAnchorIdx, sepAyIdx, sepA1Idx, sepBPassIdx, sepBJoinIdx]
    have hne_src : Not (e.src = u) := fun h => by
      have hv := congrArg Fin.val h; rw [hv] at hsrc_range
      exact hne (Fin.ext (by omega))
    simp [hne_src]
  . intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- Exact evaluation of `orderSepRead1ABP F n`: computes `orderSepPoly F n` over every
commutative semiring `F`. -/
theorem orderSepRead1ABP_evalPoly (F : Type*) [CommSemiring F] (n : Nat) :
    (orderSepRead1ABP F n).evalPoly = orderSepPoly F n := by
  let A := orderSepRead1ABP F n
  let factor : Fin n -> MvPolynomial (Fin (2 * n + 1)) F := fun i =>
    MvPolynomial.X (Fin.mk (2 * i.val + 1) (by omega)) +
    MvPolynomial.X (Fin.mk (2 * i.val + 2) (by omega)) +
    MvPolynomial.X (Fin.mk (2 * i.val + 1) (by omega)) *
      MvPolynomial.X (Fin.mk (2 * i.val + 2) (by omega))
  have hstage : forall (d : Nat) (hd : d <= n),
      A.evalSteps (3 * d) (sepAnchorIdx n (n - d) (Nat.sub_le n d)) A.sink =
        Finset.prod (Finset.univ.filter (fun i : Fin n => n - d <= i.val)) factor := by
    intro d
    induction d with
    | zero =>
        intro _
        have hsink : sepAnchorIdx n (n - 0) (Nat.sub_le n 0) = A.sink := by
          apply Fin.ext; simp [A, orderSepRead1ABP, sepAnchorIdx]
        have hemp : Finset.univ.filter (fun i : Fin n => n - 0 <= i.val) = EmptyCollection.emptyCollection := by
          rw [Finset.filter_eq_empty_iff]; intro i _; have hi := i.isLt; omega
        rw [hsink, hemp, Finset.prod_empty]
        simp [OrderedABP.evalSteps, OrderedABP.evalStepsFilt]
    | succ d ihd =>
        intro hd1
        have hd : d <= n := Nat.le_of_succ_le hd1
        let i0 : Fin n := Fin.mk (n - (d + 1)) (by omega)
        have hi0_succ : i0.val + 1 = n - d := by simp only [i0]; omega
        have hnext_anchor : sepAnchorIdx n (i0.val + 1) i0.isLt =
            sepAnchorIdx n (n - d) (Nat.sub_le n d) := by
          apply Fin.ext; simp only [sepAnchorIdx, hi0_succ]
        have hstep1 : forall (t : Nat) (u : Fin (5 * n + 2)),
            5 * i0.val + 1 <= u.val -> u.val <= 5 * i0.val + 5 ->
            A.evalSteps (t + 1) u A.sink =
              ((sepGadgetEdges F n i0).map (fun e =>
                if e.src = u then e.label.toPoly * A.evalSteps t e.dst A.sink else 0)).sum := by
          intro t u hlo hhi
          have h0 : A.evalSteps (t + 1) u A.sink =
              ((sepAllEdges F n).map (fun e =>
                if e.src = u then e.label.toPoly * A.evalSteps t e.dst A.sink else 0)).sum := by
            change ((sepAllEdges F n).map (fun e =>
              if e.src = u then
                if true = true then e.label.toPoly * A.evalSteps t e.dst A.sink else 0
              else 0)).sum = _
            simp
          rw [h0]
          exact sepAllEdges_sum_at_stage n i0 u hlo hhi _
        let tailP := A.evalSteps (3 * d) (sepAnchorIdx n (n - d) (Nat.sub_le n d)) A.sink
        have hne_idx : forall (u v : Fin (5 * n + 2)), Ne u.val v.val -> Not (u = v) :=
          fun _ _ h heq => h (congrArg Fin.val heq)
        have hne_ab : forall (c1 c2 : Nat), c1 != c2 ->
            forall (u v : Fin (5 * n + 2)), u.val = 5 * i0.val + c1 -> v.val = 5 * i0.val + c2 ->
            Not (u = v) := fun _ _ hne _ _ h1 h2 heq => by
          have hv := congrArg Fin.val heq; rw [h1, h2] at hv
          simp only [bne_iff_ne] at hne; omega
        have hbpass : A.evalSteps (3 * d + 1) (sepBPassIdx n i0.val i0.isLt) A.sink = tailP := by
          rw [hstep1 (3 * d) (sepBPassIdx n i0.val i0.isLt)
            (by simp [sepBPassIdx]) (by simp [sepBPassIdx])]
          simp only [sepGadgetEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have h1 : Not (sepAnchorIdx n i0.val (Nat.le_of_lt i0.isLt) = sepBPassIdx n i0.val i0.isLt) :=
            hne_ab 1 4 (by decide) _ _ rfl rfl
          have h2 : Not (sepAyIdx n i0.val i0.isLt = sepBPassIdx n i0.val i0.isLt) :=
            hne_ab 2 4 (by decide) _ _ rfl rfl
          have h3 : Not (sepA1Idx n i0.val i0.isLt = sepBPassIdx n i0.val i0.isLt) :=
            hne_ab 3 4 (by decide) _ _ rfl rfl
          have h5 : Not (sepBJoinIdx n i0.val i0.isLt = sepBPassIdx n i0.val i0.isLt) :=
            hne_ab 5 4 (by decide) _ _ rfl rfl
          simp only [h1, h2, h3, h5, ite_false, ite_true, zero_add, add_zero, ABPLabel.toPoly,
            map_one, one_mul, hnext_anchor]
          rfl
        have hbjoin : A.evalSteps (3 * d + 1) (sepBJoinIdx n i0.val i0.isLt) A.sink =
            MvPolynomial.X (Fin.mk (2 * i0.val + 2) (by omega)) * tailP := by
          rw [hstep1 (3 * d) (sepBJoinIdx n i0.val i0.isLt)
            (by simp [sepBJoinIdx]) (by simp [sepBJoinIdx])]
          simp only [sepGadgetEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have h1 : Not (sepAnchorIdx n i0.val (Nat.le_of_lt i0.isLt) = sepBJoinIdx n i0.val i0.isLt) :=
            hne_ab 1 5 (by decide) _ _ rfl rfl
          have h2 : Not (sepAyIdx n i0.val i0.isLt = sepBJoinIdx n i0.val i0.isLt) :=
            hne_ab 2 5 (by decide) _ _ rfl rfl
          have h3 : Not (sepA1Idx n i0.val i0.isLt = sepBJoinIdx n i0.val i0.isLt) :=
            hne_ab 3 5 (by decide) _ _ rfl rfl
          have h4 : Not (sepBPassIdx n i0.val i0.isLt = sepBJoinIdx n i0.val i0.isLt) :=
            hne_ab 4 5 (by decide) _ _ rfl rfl
          simp only [h1, h2, h3, h4, ite_false, ite_true, zero_add, add_zero, ABPLabel.toPoly,
            hnext_anchor]
          rfl
        have hay : A.evalSteps (3 * d + 2) (sepAyIdx n i0.val i0.isLt) A.sink =
            tailP + MvPolynomial.X (Fin.mk (2 * i0.val + 2) (by omega)) * tailP := by
          rw [hstep1 (3 * d + 1) (sepAyIdx n i0.val i0.isLt)
            (by simp [sepAyIdx]) (by simp [sepAyIdx])]
          simp only [sepGadgetEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have h1 : Not (sepAnchorIdx n i0.val (Nat.le_of_lt i0.isLt) = sepAyIdx n i0.val i0.isLt) :=
            hne_ab 1 2 (by decide) _ _ rfl rfl
          have h3 : Not (sepA1Idx n i0.val i0.isLt = sepAyIdx n i0.val i0.isLt) :=
            hne_ab 3 2 (by decide) _ _ rfl rfl
          have h4 : Not (sepBPassIdx n i0.val i0.isLt = sepAyIdx n i0.val i0.isLt) :=
            hne_ab 4 2 (by decide) _ _ rfl rfl
          have h5 : Not (sepBJoinIdx n i0.val i0.isLt = sepAyIdx n i0.val i0.isLt) :=
            hne_ab 5 2 (by decide) _ _ rfl rfl
          simp only [h1, h3, h4, h5, ite_false, ite_true, zero_add, add_zero, ABPLabel.toPoly,
            map_one, one_mul, hbpass, hbjoin]
        have ha1 : A.evalSteps (3 * d + 2) (sepA1Idx n i0.val i0.isLt) A.sink =
            MvPolynomial.X (Fin.mk (2 * i0.val + 2) (by omega)) * tailP := by
          rw [hstep1 (3 * d + 1) (sepA1Idx n i0.val i0.isLt)
            (by simp [sepA1Idx]) (by simp [sepA1Idx])]
          simp only [sepGadgetEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have h1 : Not (sepAnchorIdx n i0.val (Nat.le_of_lt i0.isLt) = sepA1Idx n i0.val i0.isLt) :=
            hne_ab 1 3 (by decide) _ _ rfl rfl
          have h2 : Not (sepAyIdx n i0.val i0.isLt = sepA1Idx n i0.val i0.isLt) :=
            hne_ab 2 3 (by decide) _ _ rfl rfl
          have h4 : Not (sepBPassIdx n i0.val i0.isLt = sepA1Idx n i0.val i0.isLt) :=
            hne_ab 4 3 (by decide) _ _ rfl rfl
          have h5 : Not (sepBJoinIdx n i0.val i0.isLt = sepA1Idx n i0.val i0.isLt) :=
            hne_ab 5 3 (by decide) _ _ rfl rfl
          simp only [h1, h2, h4, h5, ite_false, ite_true, zero_add, add_zero, ABPLabel.toPoly,
            map_one, one_mul, hbjoin]
        have hanc : A.evalSteps (3 * (d + 1)) (sepAnchorIdx n i0.val (Nat.le_of_lt i0.isLt)) A.sink =
            factor i0 * tailP := by
          have h3d : 3 * (d + 1) = (3 * d + 2) + 1 := by omega
          rw [h3d, hstep1 (3 * d + 2) (sepAnchorIdx n i0.val (Nat.le_of_lt i0.isLt))
            (by simp [sepAnchorIdx]) (by simp [sepAnchorIdx])]
          simp only [sepGadgetEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have h2 : Not (sepAyIdx n i0.val i0.isLt = sepAnchorIdx n i0.val (Nat.le_of_lt i0.isLt)) :=
            hne_ab 2 1 (by decide) _ _ rfl rfl
          have h3 : Not (sepA1Idx n i0.val i0.isLt = sepAnchorIdx n i0.val (Nat.le_of_lt i0.isLt)) :=
            hne_ab 3 1 (by decide) _ _ rfl rfl
          have h4 : Not (sepBPassIdx n i0.val i0.isLt = sepAnchorIdx n i0.val (Nat.le_of_lt i0.isLt)) :=
            hne_ab 4 1 (by decide) _ _ rfl rfl
          have h5 : Not (sepBJoinIdx n i0.val i0.isLt = sepAnchorIdx n i0.val (Nat.le_of_lt i0.isLt)) :=
            hne_ab 5 1 (by decide) _ _ rfl rfl
          simp only [h2, h3, h4, h5, ite_false, ite_true, add_zero, ABPLabel.toPoly,
            map_one, one_mul, hay, ha1, factor]
          ring
        have hfilt_eq : Finset.univ.filter (fun i : Fin n => n - (d + 1) <= i.val) =
            insert i0 (Finset.univ.filter (fun i : Fin n => n - d <= i.val)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, i0]
          omega
        have hnotmem : Not (Membership.mem
            (Finset.univ.filter (fun i : Fin n => n - d <= i.val)) i0) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, i0]; omega
        rw [hfilt_eq, Finset.prod_insert hnotmem, <- ihd hd]
        exact hanc
  have hroot : A.evalPoly =
      MvPolynomial.X (Fin.mk 0 (Nat.succ_pos _)) *
        A.evalSteps (3 * n) (sepAnchorIdx n 0 (Nat.zero_le n)) A.sink := by
    have h0 : A.evalPoly =
        ((sepAllEdges F n).map (fun e =>
          if e.src = Fin.mk 0 (by omega) then
            e.label.toPoly * A.evalSteps (3 * n) e.dst A.sink
          else 0)).sum := by
      change ((sepAllEdges F n).map (fun e =>
        if e.src = Fin.mk 0 (by omega) then
          if true = true then e.label.toPoly * A.evalSteps (3 * n) e.dst A.sink else 0
        else 0)).sum = _
      simp only [ite_true]
    rw [h0]
    unfold sepAllEdges
    rw [List.map_cons, List.sum_cons]
    have hrest0 : ((((List.finRange n).map (sepGadgetEdges F n)).flatten).map (fun e =>
        if e.src = Fin.mk 0 (by omega) then
          e.label.toPoly * A.evalSteps (3 * n) e.dst A.sink
        else 0)).sum = 0 := by
      rw [list_sum_map_flatten]
      apply list_sum_map_eq_zero
      intro l hl
      cases List.mem_map.mp hl with
      | intro i hi =>
          rw [<- hi.2]
          apply list_sum_map_eq_zero
          intro e he
          have hpos : 0 < e.src.val := by
            simp only [sepGadgetEdges, List.mem_cons, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              simp [sepAnchorIdx, sepAyIdx, sepA1Idx, sepBPassIdx, sepBJoinIdx]
          have hne : Not (e.src = Fin.mk 0 (by omega)) := fun h => by
            have hv := congrArg Fin.val h; dsimp only at hv; omega
          simp only [hne, ite_false]
    rw [hrest0, add_zero]
    simp only [ite_true, ABPLabel.toPoly]
  rw [hroot]
  have hn := hstage n (Nat.le_refl n)
  simp only [Nat.sub_self] at hn
  have huniv : Finset.univ.filter (fun i : Fin n => 0 <= i.val) = Finset.univ := by ext i; simp
  rw [huniv] at hn
  rw [hn]
  rfl

/-- Separated variable ordering `pi_bad` for Theorem 7: maps `x_{2i+1} -> i`, `x_0 -> n`, and
`x_{2i+2} -> n + 1 + i`. -/
def sepBadPerm (n : Nat) : Equiv.Perm (Fin (2 * n + 1)) where
  toFun k :=
    if hk0 : k.val = 0 then Fin.mk n (by omega)
    else if hodd : k.val % 2 = 1 then Fin.mk ((k.val - 1) / 2) (by omega)
    else Fin.mk (n + 1 + (k.val - 2) / 2) (by omega)
  invFun p :=
    if hp1 : p.val < n then Fin.mk (2 * p.val + 1) (by omega)
    else if hp2 : p.val = n then Fin.mk 0 (by omega)
    else Fin.mk (2 * (p.val - n - 1) + 2) (by omega)
  left_inv k := by
    apply Fin.ext
    by_cases hk0 : k.val = 0
    . have hnot : Not (n < n) := Nat.lt_irrefl n
      simp only [hk0, dite_true, hnot, dite_false]
    . by_cases hodd : k.val % 2 = 1
      . have hlt : (k.val - 1) / 2 < n := by omega
        simp only [hk0, hodd, dite_false, dite_true, hlt]
        omega
      . have h1 : Not (n + 1 + (k.val - 2) / 2 < n) := by omega
        have h2 : Not (n + 1 + (k.val - 2) / 2 = n) := by omega
        simp only [hk0, hodd, dite_false, h1, h2]
        omega
  right_inv p := by
    apply Fin.ext
    by_cases hp1 : p.val < n
    . have hne : Not (2 * p.val + 1 = 0) := by omega
      have hodd : (2 * p.val + 1) % 2 = 1 := by omega
      simp only [hp1, dite_true, hne, hodd, dite_false]
      omega
    . by_cases hp2 : p.val = n
      . simp [hp2]
      . have hne : Not (2 * (p.val - n - 1) + 2 = 0) := by omega
        have hodd : Not ((2 * (p.val - n - 1) + 2) % 2 = 1) := by omega
        simp only [hp1, hp2, dite_false, hne, hodd]
        omega

/-- `sepBadPerm n` maps `x_0` to position `n` (`(sepBadPerm n).symm n = 0`). -/
theorem sepBadPerm_symm_middle (n : Nat) :
    (sepBadPerm n).symm (Fin.mk n (by omega)) = Fin.mk 0 (Nat.succ_pos _) := by
  apply Fin.ext
  change (if h1 : n < n then Fin.mk (2 * n + 1) (by omega)
    else if h2 : n = n then Fin.mk 0 (by omega)
    else Fin.mk (2 * (n - n - 1) + 2) (by omega)).val = 0
  simp

/-- Applying `pderiv 0` and `middleDropHom F n (sepBadPerm n)` to `orderSepPoly F n` yields
`orderSepCorePoly F n`. -/
theorem middleDropHom_pderiv_orderSepPoly (F : Type*) [CommSemiring F] (n : Nat) :
    middleDropHom F n (sepBadPerm n)
      (MvPolynomial.pderiv (Fin.mk 0 (Nat.succ_pos _)) (orderSepPoly F n)) =
      orderSepCorePoly F n := by
  unfold orderSepPoly orderSepCorePoly
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, one_mul]
  have hdep : DependsOnlyOn (fun v : Fin (2 * n + 1) => Ne v (Fin.mk 0 (Nat.succ_pos _)))
      (Finset.prod (Finset.univ : Finset (Fin n)) (fun i =>
        (MvPolynomial.X (Fin.mk (2 * i.val + 1) (by omega)) : MvPolynomial (Fin (2 * n + 1)) F) +
        MvPolynomial.X (Fin.mk (2 * i.val + 2) (by omega)) +
        MvPolynomial.X (Fin.mk (2 * i.val + 1) (by omega)) *
          MvPolynomial.X (Fin.mk (2 * i.val + 2) (by omega)))) := by
    apply dependsOnlyOn_finset_prod
    intro i _
    have h1 : DependsOnlyOn (fun v : Fin (2 * n + 1) => Ne v (Fin.mk 0 (Nat.succ_pos _)))
        (MvPolynomial.X (Fin.mk (2 * i.val + 1) (by omega)) : MvPolynomial (Fin (2 * n + 1)) F) :=
      dependsOnlyOn_X (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    have h2 : DependsOnlyOn (fun v : Fin (2 * n + 1) => Ne v (Fin.mk 0 (Nat.succ_pos _)))
        (MvPolynomial.X (Fin.mk (2 * i.val + 2) (by omega)) : MvPolynomial (Fin (2 * n + 1)) F) :=
      dependsOnlyOn_X (fun h => by have := congrArg Fin.val h; dsimp only at this; omega)
    exact dependsOnlyOn_add (dependsOnlyOn_add h1 h2) (dependsOnlyOn_mul h1 h2)
  rw [pderiv_eq_zero_of_dependsOnlyOn hdep (fun h => h rfl), mul_zero, add_zero, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [map_add, map_mul, middleDropHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X]
  have hp1 : (sepBadPerm n (Fin.mk (2 * i.val + 1) (by omega))).val = i.val := by
    have hne : Not (2 * i.val + 1 = 0) := by omega
    have hodd : (2 * i.val + 1) % 2 = 1 := by omega
    simp only [sepBadPerm, Equiv.coe_fn_mk, hne, hodd, dite_false, dite_true]; omega
  have hp2 : (sepBadPerm n (Fin.mk (2 * i.val + 2) (by omega))).val = n + 1 + i.val := by
    have hne : Not (2 * i.val + 2 = 0) := by omega
    have hodd : Not ((2 * i.val + 2) % 2 = 1) := by omega
    simp only [sepBadPerm, Equiv.coe_fn_mk, hne, hodd, dite_false]; omega
  have h1lt : (sepBadPerm n (Fin.mk (2 * i.val + 1) (by omega))).val < n := by rw [hp1]; exact i.isLt
  have h2nlt : Not ((sepBadPerm n (Fin.mk (2 * i.val + 2) (by omega))).val < n) := by rw [hp2]; omega
  have h2ne : Not ((sepBadPerm n (Fin.mk (2 * i.val + 2) (by omega))).val = n) := by rw [hp2]; omega
  simp only [h1lt, h2nlt, h2ne, dite_true, dite_false]
  congr 1
  . congr 1
    . congr 1; exact Fin.ext hp1
    . congr 1; apply Fin.ext; change (sepBadPerm n _).val - 1 = n + i.val; rw [hp2]; omega
  . congr 1
    . congr 1; exact Fin.ext hp1
    . congr 1; apply Fin.ext; change (sepBadPerm n _).val - 1 = n + i.val; rw [hp2]; omega

/-- Distributive law over all Boolean assignments `Fin n -> Bool`:
`sum_{b : Fin n -> Bool} prod_i g i (b i) = prod_i (g i false + g i true)`. -/
theorem sum_pi_bool_prod {R : Type*} [CommSemiring R] :
    forall (n : Nat) (g : Fin n -> Bool -> R),
      Finset.sum (Finset.univ : Finset (Fin n -> Bool))
        (fun b => Finset.prod Finset.univ (fun i => g i (b i))) =
      Finset.prod (Finset.univ : Finset (Fin n)) (fun i => g i false + g i true) := by
  intro n
  induction n with
  | zero =>
      intro g
      have h1 : (Finset.univ : Finset (Fin 0 -> Bool)) = {Fin.elim0} := by
        ext b; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        funext i; exact Fin.elim0 i
      rw [h1, Finset.sum_singleton]; simp
  | succ n ih =>
      intro g
      let eqv : Equiv (Prod (Fin n -> Bool) Bool) (Fin (n + 1) -> Bool) :=
        { toFun := fun pair => Fin.snoc pair.1 pair.2
          invFun := fun b => Prod.mk (fun i => b i.castSucc) (b (Fin.last n))
          left_inv := fun pair => by
            cases pair with | mk b0 blast =>
              apply Prod.ext
              . funext i; simp [Fin.snoc_castSucc]
              . simp [Fin.snoc_last]
          right_inv := fun b => by
            funext i
            refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j => by simp [Fin.snoc_castSucc]) i }
      rw [<- Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type]
      trans Finset.sum (Finset.univ : Finset (Fin n -> Bool)) (fun b0 =>
          Finset.prod Finset.univ (fun i : Fin n => g i.castSucc (b0 i)) *
            (g (Fin.last n) false + g (Fin.last n) true))
      . apply Finset.sum_congr rfl
        intro b0 _
        rw [Fintype.sum_bool, add_comm]
        simp only [eqv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
          mul_add]
      . rw [<- Finset.sum_mul, ih (fun i => g i.castSucc), Fin.prod_univ_castSucc]

/-- Elementary `2 x 2` factor matrix `M_2 = [[0, 1], [1, 1]]` indexed by `Bool`. -/
def sepFactorMat2 (R : Type*) [CommSemiring R] (a b : Bool) : R :=
  if a = false /\ b = false then 0 else 1

/-- Explicit two-sided inverse `N_2 = [[-1, 1], [1, 0]]` of `M_2` over every commutative ring. -/
def sepInvMat2 (R : Type*) [CommRing R] (a b : Bool) : R :=
  if a = false /\ b = false then -1
  else if a = true /\ b = true then 0
  else 1

/-- Two-sided inverse identity `M_2 * N_2 = I_2` entrywise over every commutative ring `R`. -/
theorem sepFactorMat2_mul_inv {R : Type*} [CommRing R] (a c : Bool) :
    sepFactorMat2 R a false * sepInvMat2 R false c +
      sepFactorMat2 R a true * sepInvMat2 R true c =
      if a = c then 1 else 0 := by
  cases a <;> cases c <;> simp [sepFactorMat2, sepInvMat2]

/-- Two-sided inverse identity `N_2 * M_2 = I_2` entrywise over every commutative ring `R`. -/
theorem sepInvMat2_mul_factor {R : Type*} [CommRing R] (a c : Bool) :
    sepInvMat2 R a false * sepFactorMat2 R false c +
      sepInvMat2 R a true * sepFactorMat2 R true c =
      if a = c then 1 else 0 := by
  cases a <;> cases c <;> simp [sepFactorMat2, sepInvMat2]

/-- `boolExp` is injective in `(e, f)`. -/
theorem boolExp_injective {n m1 m2 : Nat} (part : Equiv (Fin n) (Sum (Fin m1) (Fin m2)))
    {e1 e2 : Fin m1 -> Bool} {f1 f2 : Fin m2 -> Bool}
    (h : boolExp part e1 f1 = boolExp part e2 f2) : e1 = e2 /\ f1 = f2 := by
  constructor
  . funext i
    have hv := congrArg (fun d => d (part.symm (Sum.inl i))) h
    simp only [boolExp_apply, Equiv.apply_symm_apply] at hv
    cases h1 : e1 i <;> cases h2 : e2 i <;> simp [h1, h2] at hv <;> rfl
  . funext j
    have hv := congrArg (fun d => d (part.symm (Sum.inr j))) h
    simp only [boolExp_apply, Equiv.apply_symm_apply] at hv
    cases h1 : f1 j <;> cases h2 : f2 j <;> simp [h1, h2] at hv <;> rfl

/-- Exact entry formula for `partialDerivMat (middleSplitEquiv n) (orderSepCorePoly F n)`:
it is the `n`-fold Kronecker power of `M_2 = [[0, 1], [1, 1]]`. -/
theorem partialDerivMat_orderSepCorePoly_apply {F : Type*} [CommSemiring F] (n : Nat)
    (e f : Fin n -> Bool) :
    partialDerivMat (middleSplitEquiv n) (orderSepCorePoly F n) e f =
      Finset.prod (Finset.univ : Finset (Fin n)) (fun i => sepFactorMat2 F (e i) (f i)) := by
  let term : Fin n -> Bool -> Bool -> MvPolynomial (Fin (2 * n)) F := fun i a b =>
    MvPolynomial.C (sepFactorMat2 F a b) *
      (if a then MvPolynomial.X (Fin.mk i.val (by omega)) else 1) *
      (if b then MvPolynomial.X (Fin.mk (n + i.val) (by omega)) else 1)
  have hsingle : forall (i : Fin n) (a b : Bool),
      term i a b = MvPolynomial.monomial
        ((if a then Finsupp.single (Fin.mk i.val (by omega)) 1 else 0) +
         (if b then Finsupp.single (Fin.mk (n + i.val) (by omega)) 1 else 0))
        (sepFactorMat2 F a b) := by
    intro i a b
    cases a <;> cases b
    . simp [term, sepFactorMat2]
    . simp only [term, sepFactorMat2, Bool.true_eq_false, Bool.false_eq_true, and_false,
        ite_false, ite_true, one_mul, zero_add, map_one]; rfl
    . simp only [term, sepFactorMat2, Bool.true_eq_false, Bool.false_eq_true, false_and,
        ite_false, ite_true, mul_one, one_mul, add_zero, map_one]; rfl
    . simp only [term, sepFactorMat2, Bool.true_eq_false, and_self, ite_false, ite_true,
        one_mul, map_one, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hprod_mon : forall (e0 f0 : Fin n -> Bool),
      Finset.prod (Finset.univ : Finset (Fin n)) (fun i => term i (e0 i) (f0 i)) =
        MvPolynomial.monomial (boolExp (middleSplitEquiv n) e0 f0)
          (Finset.prod Finset.univ (fun i => sepFactorMat2 F (e0 i) (f0 i))) := by
    intro e0 f0
    have hgen : forall (s : Finset (Fin n)),
        Finset.prod s (fun i => term i (e0 i) (f0 i)) =
          MvPolynomial.monomial
            (Finset.sum s (fun i =>
              (if e0 i then Finsupp.single (Fin.mk i.val (by omega)) 1 else 0) +
              (if f0 i then Finsupp.single (Fin.mk (n + i.val) (by omega)) 1 else 0)))
            (Finset.prod s (fun i => sepFactorMat2 F (e0 i) (f0 i))) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
          rw [Finset.prod_insert ha, ih, hsingle a (e0 a) (f0 a),
            MvPolynomial.monomial_mul_monomial, Finset.sum_insert ha, Finset.prod_insert ha]
    rw [hgen Finset.univ]
    refine congrArg (fun d => MvPolynomial.monomial d _) ?_
    ext v
    rw [Finsupp.finsetSum_apply, boolExp_apply]
    by_cases hv : v.val < n
    . let iv : Fin n := Fin.mk v.val hv
      simp only [middleSplitEquiv, Equiv.coe_fn_mk, hv, dite_true]
      rw [Finset.sum_eq_single iv]
      . have h1 : Fin.mk iv.val (by omega) = v := Fin.ext rfl
        have h2 : Not (Fin.mk (n + iv.val) (by omega) = v) := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        cases hev : e0 iv <;> cases hfv : f0 iv <;> simp [h1, h2, iv]
      . intro i _ hne
        have h1 : Not (Fin.mk i.val (by omega) = v) := fun h => by
          have hv' : i.val = v.val := congrArg Fin.val h
          exact hne (Fin.ext hv')
        have h2 : Not (Fin.mk (n + i.val) (by omega) = v) := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        cases e0 i <;> cases f0 i <;> simp [h1, h2]
      . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    . let jv : Fin n := Fin.mk (v.val - n) (by omega)
      simp only [middleSplitEquiv, Equiv.coe_fn_mk, hv, dite_false]
      rw [Finset.sum_eq_single jv]
      . have h1 : Not (Fin.mk jv.val (by omega) = v) := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have h2 : Fin.mk (n + jv.val) (by omega) = v := Fin.ext (by simp only [jv]; omega)
        cases hev : e0 jv <;> cases hfv : f0 jv <;> simp [h1, h2, jv]
      . intro i _ hne
        have h1 : Not (Fin.mk i.val (by omega) = v) := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have h2 : Not (Fin.mk (n + i.val) (by omega) = v) := fun h => by
          have hval := congrArg Fin.val h; dsimp only at hval
          exact hne (Fin.ext (by simp only [jv]; omega))
        cases e0 i <;> cases f0 i <;> simp [h1, h2]
      . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hexpand : orderSepCorePoly F n =
      Finset.sum (Finset.univ : Finset (Fin n -> Bool)) (fun e0 =>
        Finset.sum (Finset.univ : Finset (Fin n -> Bool)) (fun f0 =>
          MvPolynomial.monomial (boolExp (middleSplitEquiv n) e0 f0)
            (Finset.prod Finset.univ (fun i => sepFactorMat2 F (e0 i) (f0 i))))) := by
    trans Finset.sum (Finset.univ : Finset (Fin n -> Bool)) (fun e0 =>
        Finset.prod (Finset.univ : Finset (Fin n)) (fun i =>
          term i (e0 i) false + term i (e0 i) true))
    . symm
      rw [sum_pi_bool_prod n (fun i b => term i b false + term i b true)]
      unfold orderSepCorePoly
      apply Finset.prod_congr rfl
      intro i _
      simp [term, sepFactorMat2]
      ring
    . apply Finset.sum_congr rfl
      intro e0 _
      rw [<- sum_pi_bool_prod n (fun i b => term i (e0 i) b)]
      exact Finset.sum_congr rfl (fun f0 _ => hprod_mon e0 f0)
  unfold partialDerivMat
  rw [hexpand, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single e]
  . rw [MvPolynomial.coeff_sum, Finset.sum_eq_single f]
    . simp only [MvPolynomial.coeff_monomial, ite_true]
    . intro f0 _ hfne
      rw [MvPolynomial.coeff_monomial]
      have hne : Not (boolExp (middleSplitEquiv n) e f0 = boolExp (middleSplitEquiv n) e f) :=
        fun h => hfne (boolExp_injective (middleSplitEquiv n) h).2
      simp [hne]
    . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  . intro e0 _ hene
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro f0 _
    rw [MvPolynomial.coeff_monomial]
    have hne : Not (boolExp (middleSplitEquiv n) e0 f0 = boolExp (middleSplitEquiv n) e f) :=
      fun h => hene (boolExp_injective (middleSplitEquiv n) h).1
    simp [hne]
  . intro hnot; exact False.elim (hnot (Finset.mem_univ _))


/-- Invertibility of `partialDerivMat (middleSplitEquiv n) (orderSepCorePoly F n)` over every
commutative ring `F`, via the explicit `n`-fold Kronecker inverse `N` (`M * N = 1` and
`N * M = 1`). -/
theorem partialDerivMat_orderSepCorePoly_isUnit {F : Type*} [CommRing F] (n : Nat) :
    IsUnit (partialDerivMat (middleSplitEquiv n) (orderSepCorePoly F n)) := by
  let M := partialDerivMat (middleSplitEquiv n) (orderSepCorePoly F n)
  let N : Matrix (Fin n -> Bool) (Fin n -> Bool) F := fun e f =>
    Finset.prod (Finset.univ : Finset (Fin n)) (fun i => sepInvMat2 F (e i) (f i))
  have hMN : M * N = 1 := by
    ext e f
    rw [Matrix.mul_apply, Matrix.one_apply]
    trans Finset.sum (Finset.univ : Finset (Fin n -> Bool)) (fun g =>
        Finset.prod Finset.univ (fun i => sepFactorMat2 F (e i) (g i) * sepInvMat2 F (g i) (f i)))
    . apply Finset.sum_congr rfl
      intro g _
      simp only [M, N, partialDerivMat_orderSepCorePoly_apply, <- Finset.prod_mul_distrib]
    . rw [sum_pi_bool_prod n (fun i b => sepFactorMat2 F (e i) b * sepInvMat2 F b (f i))]
      trans Finset.prod (Finset.univ : Finset (Fin n)) (fun i => if e i = f i then (1 : F) else 0)
      . exact Finset.prod_congr rfl (fun i _ => sepFactorMat2_mul_inv (e i) (f i))
      . by_cases hef : e = f
        . subst hef; simp
        . simp only [hef, ite_false]
          have hex : exists i : Fin n, Not (e i = f i) := by
            by_cases hall : forall i : Fin n, e i = f i
            . exact False.elim (hef (funext hall))
            . exact Classical.not_forall.mp hall
          cases hex with
          | intro i hi =>
              apply Finset.prod_eq_zero (Finset.mem_univ i)
              simp [hi]
  have hNM : N * M = 1 := by
    ext e f
    rw [Matrix.mul_apply, Matrix.one_apply]
    trans Finset.sum (Finset.univ : Finset (Fin n -> Bool)) (fun g =>
        Finset.prod Finset.univ (fun i => sepInvMat2 F (e i) (g i) * sepFactorMat2 F (g i) (f i)))
    . apply Finset.sum_congr rfl
      intro g _
      simp only [M, N, partialDerivMat_orderSepCorePoly_apply, <- Finset.prod_mul_distrib]
    . rw [sum_pi_bool_prod n (fun i b => sepInvMat2 F (e i) b * sepFactorMat2 F b (f i))]
      trans Finset.prod (Finset.univ : Finset (Fin n)) (fun i => if e i = f i then (1 : F) else 0)
      . exact Finset.prod_congr rfl (fun i _ => sepInvMat2_mul_factor (e i) (f i))
      . by_cases hef : e = f
        . subst hef; simp
        . simp only [hef, ite_false]
          have hex : exists i : Fin n, Not (e i = f i) := by
            by_cases hall : forall i : Fin n, e i = f i
            . exact False.elim (hef (funext hall))
            . exact Classical.not_forall.mp hall
          cases hex with
          | intro i hi =>
              apply Finset.prod_eq_zero (Finset.mem_univ i)
              simp [hi]
  exact isUnit_iff_exists.mpr (Exists.intro N (And.intro hMN hNM))

/-- Exact full rank `2 ^ n` of `partialDerivMat (middleSplitEquiv n) (orderSepCorePoly F n)` over
every field `F`. -/
theorem partialDerivMat_orderSepCorePoly_rank {F : Type*} [Field F] (n : Nat) :
    (partialDerivMat (middleSplitEquiv n) (orderSepCorePoly F n)).rank = 2 ^ n := by
  rw [Matrix.rank_of_isUnit _ (partialDerivMat_orderSepCorePoly_isUnit n), Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]

/-- Size lower bound `2 ^ n <= A.size` for any `Equiv.refl (Fin (2 * n))`-ordered ABP computing
`orderSepCorePoly F n` over any field `F`. -/
theorem orderSepCorePoly_size_lb {F : Type*} [Field F] (n : Nat)
    (A : OrderedABP F (2 * n)) (hord : A.IsPiOrdered (Equiv.refl (Fin (2 * n))))
    (heval : A.evalPoly = orderSepCorePoly F n) :
    2 ^ n <= A.size := by
  have hcut := cut_decomp_rank_le A (Equiv.refl (Fin (2 * n))) hord n (middleSplitEquiv n)
    (fun v hv => by
      simp only [Equiv.refl_apply] at hv
      simp [middleSplitEquiv, hv])
    (fun v hv => by
      simp only [Equiv.refl_apply] at hv
      have hnot : Not (v.val < n) := by omega
      simp [middleSplitEquiv, hnot])
  rw [heval, partialDerivMat_orderSepCorePoly_rank n] at hcut
  exact hcut.2

/-- Theorem 7 (Jansen-Qiao-Sarma 2010): exponential variable-order separation over every field `F`:
1. Under `Equiv.refl (Fin (2 * n + 1))`, `orderSepPoly F n` is computed by a strictly oblivious,
   read-once (`maxRead <= 1`), width-`<= 2`, size-`(5 * n + 2)` ABP (`orderSepRead1ABP F n`).
2. Under `sepBadPerm n`, every `(sepBadPerm n)`-ordered ABP computing `orderSepPoly F n` satisfies
   both `2 ^ n <= A.readCount 0 <= A.maxRead` and `2 ^ n <= A.size`. -/
theorem theorem7_order_separation (F : Type*) [Field F] (n : Nat) :
    (exists A : OrderedABP F (2 * n + 1),
      A.IsPiOblivious (Equiv.refl (Fin (2 * n + 1))) /\
      A.IsReadR 1 /\
      A.width <= 2 /\
      A.size = 5 * n + 2 /\
      A.evalPoly = orderSepPoly F n) /\
    (forall A : OrderedABP F (2 * n + 1),
      A.IsPiOrdered (sepBadPerm n) ->
      A.evalPoly = orderSepPoly F n ->
      2 ^ n <= A.readCount (Fin.mk 0 (Nat.succ_pos _)) /\
      2 ^ n <= A.maxRead /\
      2 ^ n <= A.size) := by
  constructor
  . exact Exists.intro (orderSepRead1ABP F n)
      (And.intro (orderSepRead1ABP_isPiOblivious F n)
        (And.intro (fun j => le_of_eq (orderSepRead1ABP_readCount F n j))
          (And.intro (orderSepRead1ABP_width_le F n)
            (And.intro (orderSepRead1ABP_size F n)
              (orderSepRead1ABP_evalPoly F n)))))
  . intro A hord heval
    have hread := read_ge_pderivMat_rank A (sepBadPerm n) hord
    dsimp only at hread
    rw [sepBadPerm_symm_middle n, heval, middleDropHom_pderiv_orderSepPoly F n,
      partialDerivMat_orderSepCorePoly_rank n] at hread
    have hmax : 2 ^ n <= A.maxRead :=
      Nat.le_trans hread (A.readCount_le_maxRead (Fin.mk 0 (Nat.succ_pos _)))
    let assign : Fin (2 * n + 1) -> MvPolynomial (Fin (2 * n)) F := fun v =>
      if h1 : (sepBadPerm n v).val < n then MvPolynomial.X (Fin.mk (sepBadPerm n v).val (by omega))
      else if h2 : (sepBadPerm n v).val = n then 1
      else MvPolynomial.X (Fin.mk ((sepBadPerm n v).val - 1) (by omega))
    have hcut := cut_decomp_rank_le_after_eval A (sepBadPerm n) hord n (middleSplitEquiv n) assign
      (fun v hv => by
        simp only [assign, hv, dite_true]
        exact dependsOnlyOn_X (by simp [middleSplitEquiv, hv]))
      (fun v hv => by
        have h1 : Not ((sepBadPerm n v).val < n) := by omega
        by_cases h2 : (sepBadPerm n v).val = n
        . have ha1 : assign v = 1 := by simp [assign, h2]
          rw [ha1]
          exact dependsOnlyOn_one (fun w : Fin (2 * n) => (middleSplitEquiv n w).isRight = true)
        . have h3 : Not ((sepBadPerm n v).val - 1 < n) := by omega
          simp only [assign, h1, h2, dite_false]
          exact dependsOnlyOn_X (by simp [middleSplitEquiv, h3]))
    dsimp only at hcut
    have haeval : MvPolynomial.aeval (R := F) assign (orderSepPoly F n) = orderSepCorePoly F n := by
      unfold orderSepPoly orderSepCorePoly
      rw [map_mul, MvPolynomial.aeval_X, map_prod]
      have h0 : assign (Fin.mk 0 (Nat.succ_pos _)) = 1 := by
        have hp0 : (sepBadPerm n (Fin.mk 0 (Nat.succ_pos _))).val = n := by
          unfold sepBadPerm; simp
        simp only [assign, hp0, Nat.lt_irrefl, dite_false, dite_true]
      rw [h0, one_mul]
      apply Finset.prod_congr rfl
      intro i _
      simp only [map_add, map_mul, MvPolynomial.aeval_X, assign]
      have hp1 : (sepBadPerm n (Fin.mk (2 * i.val + 1) (by omega))).val = i.val := by
        have hne : Not (2 * i.val + 1 = 0) := by omega
        have hodd : (2 * i.val + 1) % 2 = 1 := by omega
        simp only [sepBadPerm, Equiv.coe_fn_mk, hne, hodd, dite_false, dite_true]; omega
      have hp2 : (sepBadPerm n (Fin.mk (2 * i.val + 2) (by omega))).val = n + 1 + i.val := by
        have hne : Not (2 * i.val + 2 = 0) := by omega
        have hodd : Not ((2 * i.val + 2) % 2 = 1) := by omega
        simp only [sepBadPerm, Equiv.coe_fn_mk, hne, hodd, dite_false]; omega
      have h1lt : (sepBadPerm n (Fin.mk (2 * i.val + 1) (by omega))).val < n := by
        rw [hp1]; exact i.isLt
      have h2nlt : Not ((sepBadPerm n (Fin.mk (2 * i.val + 2) (by omega))).val < n) := by
        rw [hp2]; omega
      have h2ne : Not ((sepBadPerm n (Fin.mk (2 * i.val + 2) (by omega))).val = n) := by
        rw [hp2]; omega
      simp only [h1lt, h2nlt, h2ne, dite_true, dite_false]
      congr 1
      . congr 1
        . congr 1; exact Fin.ext hp1
        . congr 1; apply Fin.ext; change (sepBadPerm n _).val - 1 = n + i.val; rw [hp2]; omega
      . congr 1
        . congr 1; exact Fin.ext hp1
        . congr 1; apply Fin.ext; change (sepBadPerm n _).val - 1 = n + i.val; rw [hp2]; omega
    rw [heval, haeval, partialDerivMat_orderSepCorePoly_rank n] at hcut
    exact And.intro hread (And.intro hmax hcut.2)

end OrderSensitivity

end PNP.JansenQS10HierarchyAndOrderLB
