/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import PNP.Hrubes11CommutatorIdealCore

/-!
# Quadratic Lower Bound on Commutative Complexity over Every Field

This module formalizes the core quadratic lower-bound chain of Pavel Hrubes, *"How much
commutativity is needed to prove polynomial identities?"* (ECCC Report No. 88, 2011, `TR11-088`,
Section 2: Lemma 1, Lemma 2, and Theorem 3), completely self-contained over every field `F`
(including finite fields such as `GF(2)`) with zero external algebraic-geometry black boxes and
zero transcendental estimates.

## Main Results

1. **Pure-Algebra Multilinear Pullback Bound (`Section 1`):**
   - Formalizes bounded-degree exponent vectors `ExpsLe m D` and proves the stars-and-bars
     cardinality identity `card_expsLe : Fintype.card (ExpsLe m D) = (m + D).choose m`.
   - Proves `multilinPullback_card_bound`: if `q` multivariate polynomials of total degree at most
     `3` in `m` variables hit every `0/1` vector in `F^q`, then the linear pullback of multilinear
     polynomials has trivial kernel over every field `F`, yielding `2 ^ q <= (m + 3 * q).choose m`.
2. **Pure-`Nat` Binomial Bound and Lemma 1 (`Section 2`):**
   - Proves `nat_binomial_contradiction`: `1 <= q` and `2 ^ q <= (m + 3 * q).choose m` imply
     `q < 8 * m`, via `(1 + 15)^(m + 3q)` and `2 * 16^6 < 4 * 15^6`.
   - Proves `lemma1_quadratic_family_lower_bound`: for every field `F` and every `n >= 2`, there
     exist `n` homogeneous degree-`2` polynomials `f_1, ..., f_n` in `n` variables with `{0, 1, -1}`
     coefficients and `ncToMvPoly (fs r) = 0` satisfying `n * (n - 1) < 48 * Q(f_1, ..., f_n)`.
   - Proves `lemma1_n_eq_one_guard_necessary`: at `n = 1`, every homogeneous degree-`2` identity in
     one variable vanishes identically, so `n >= 2` is necessary for the `+ 1` lower bound.
3. **Cyclic Rotation `angleBracket`, Prefix Stripping, and Lemma 2 (`Section 3`):**
   - Formalizes `Z`-variable degree decomposition (`zDegWord`, `zPart`), cyclic rotation
     `angleBracket`, and left prefix stripping (`stripZ`, `projXPoly`).
   - Proves the corrected Eq. (3) commutator identity using right-to-left multiplier product
     `v_j * u_j` (together with `lemma2_eq3_reversal_counterexample`, showing that the reversed
     generator `[h, u * v]` fails ideal membership over every nontrivial ring `F`).
   - Proves `lemma2_zComb_lower_bound`: `Q(f_1, ..., f_m) <= 3 * Q(sum_r z_r * f_r)`.
4. **Main Theorem 3 (`Section 4`):**
   - Combines Lemma 1 and Lemma 2 to prove `theorem3_quadratic_commComplexity`: for every field `F`
     and `n >= 2`, there exists a homogeneous degree-`3` polynomial `f` in `2 * n` variables with
     `{0, 1, -1}` coefficients, `ncToMvPoly f = 0`, and `n * (n - 1) < 144 * Q(f)` (hence
     `Q(f) >= n * (n - 1) / 144 + 1`), together with the `N`-variable corollary for all `N >= 4`.
-/

set_option autoImplicit false

namespace PNP.Hrubes11QuadraticCommComplexityTheorem

open PNP.Nisan91NonCommABPCore
open PNP.Hrubes11CommutatorIdealCore

/-! ## Section 1: Bounded-Degree Exponent Vectors and Multilinear Pullback -/

section MultilinearPullback

/-- Exponent vectors `e : Fin m -> Fin (D + 1)` of total degree at most `D`. -/
abbrev ExpsLe (m D : Nat) : Type :=
  {e : Fin m -> Fin (D + 1) // Finset.sum Finset.univ (fun j : Fin m => (e j).val) <= D}

/-- Convert a bounded-degree exponent vector into a `Finsupp (Fin m) Nat` monomial exponent. -/
noncomputable def expOfVec {m D : Nat} (e : ExpsLe m D) : Finsupp (Fin m) Nat :=
  Finset.sum Finset.univ (fun j : Fin m => Finsupp.single j (e.val j).val)

/-- Evaluating `expOfVec e` at coordinate `j` recovers `(e.val j).val`. -/
theorem expOfVec_apply {m D : Nat} (e : ExpsLe m D) (j : Fin m) :
    expOfVec e j = (e.val j).val := by
  unfold expOfVec
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j]
  . exact Finsupp.single_eq_same
  . intro i _ hij
    exact Finsupp.single_eq_of_ne (Ne.symm hij)
  . intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Every `Finsupp (Fin m) Nat` whose coordinate sum is at most `D` arises from `ExpsLe m D`. -/
theorem exists_expsLe_of_sum_le {m D : Nat} (d : Finsupp (Fin m) Nat)
    (hd : Finset.sum Finset.univ (fun j : Fin m => d j) <= D) :
    exists e : ExpsLe m D, expOfVec e = d := by
  have hcoord : forall j : Fin m, d j < D + 1 := by
    intro j
    have hle : d j <= Finset.sum Finset.univ (fun i : Fin m => d i) :=
      Finset.single_le_sum (f := fun i : Fin m => d i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  refine Exists.intro (Subtype.mk (fun j => Fin.mk (d j) (hcoord j)) hd) ?_
  ext j
  rw [expOfVec_apply]

/-- Stars-and-bars cardinality: `Fintype.card (ExpsLe m D) = (m + D).choose m`. -/
theorem card_expsLe (m D : Nat) : Fintype.card (ExpsLe m D) = (m + D).choose m := by
  induction m generalizing D with
  | zero =>
      have hu : Unique (ExpsLe 0 D) :=
        { default := Subtype.mk Fin.elim0 (by simp)
          uniq := fun e => by
            apply Subtype.ext
            funext j
            exact Fin.elim0 j }
      rw [Fintype.card_unique]
      simp
  | succ m ihm =>
      induction D with
      | zero =>
          have hu : Unique (ExpsLe (m + 1) 0) :=
            { default := Subtype.mk (fun _ => Fin.mk 0 Nat.zero_lt_one) (by simp)
              uniq := fun e => by
                apply Subtype.ext
                funext j
                apply Fin.ext
                have hle : (e.val j).val <=
                    Finset.sum Finset.univ (fun i : Fin (m + 1) => (e.val i).val) :=
                  Finset.single_le_sum (f := fun i : Fin (m + 1) => (e.val i).val)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                have hprop := e.property
                change (e.val j).val = 0
                omega }
          rw [Fintype.card_unique]
          simp
      | succ D ihD =>
          let eEquiv : Equiv (ExpsLe (m + 1) (D + 1))
              (Sum (ExpsLe m (D + 1)) (ExpsLe (m + 1) D)) :=
            { toFun := fun e =>
                if h0 : (e.val 0).val = 0 then
                  Sum.inl (Subtype.mk (fun j : Fin m => e.val j.succ) (by
                    have hsum := e.property
                    rw [Fin.sum_univ_succ, h0, zero_add] at hsum
                    exact hsum))
                else
                  Sum.inr (Subtype.mk (fun i : Fin (m + 1) =>
                    if hi : i = 0 then
                      Fin.mk ((e.val 0).val - 1) (by
                        have hlt := (e.val 0).isLt
                        omega)
                    else
                      Fin.mk (e.val i).val (by
                        have hsum := e.property
                        rw [Fin.sum_univ_succ] at hsum
                        have hpos : 1 <= (e.val 0).val := by omega
                        have hle_i : (e.val i).val <=
                            Finset.sum Finset.univ (fun j : Fin m => (e.val j.succ).val) := by
                          let j0 : Fin m := Fin.mk (i.val - 1) (by
                            have hi0 : Ne i.val 0 := fun hz => hi (Fin.ext hz)
                            have hilt := i.isLt
                            omega)
                          have hj0 : j0.succ = i := by
                            apply Fin.ext
                            have hi0 : Ne i.val 0 := fun hz => hi (Fin.ext hz)
                            change (i.val - 1) + 1 = i.val
                            omega
                          rw [<- hj0]
                          exact Finset.single_le_sum
                            (f := fun j : Fin m => (e.val j.succ).val)
                            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
                        omega)) (by
                    have hsum := e.property
                    rw [Fin.sum_univ_succ] at hsum
                    rw [Fin.sum_univ_succ]
                    have hhead : (if hi : (0 : Fin (m + 1)) = 0 then
                        Fin.mk (n := D + 1) ((e.val 0).val - 1) (by have := (e.val 0).isLt; omega)
                      else Fin.mk (n := D + 1) (e.val 0).val (False.elim (hi rfl))).val =
                        (e.val 0).val - 1 := by
                      simp only [dite_true]
                    have htail :
                        Finset.sum Finset.univ (fun j : Fin m =>
                          (if hi : j.succ = (0 : Fin (m + 1)) then
                            Fin.mk (n := D + 1) ((e.val 0).val - 1) (by have := (e.val 0).isLt; omega)
                          else Fin.mk (n := D + 1) (e.val j.succ).val (by
                            have hle_j : (e.val j.succ).val <=
                                Finset.sum Finset.univ (fun k : Fin m => (e.val k.succ).val) :=
                              Finset.single_le_sum (f := fun k : Fin m => (e.val k.succ).val)
                                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
                            omega)).val) =
                        Finset.sum Finset.univ (fun j : Fin m => (e.val j.succ).val) := by
                      apply Finset.sum_congr rfl
                      intro j _
                      have hne : Ne j.succ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
                      simp only [hne, dite_false]
                    rw [hhead, htail]
                    omega))
              invFun := fun s =>
                match s with
                | Sum.inl a =>
                    Subtype.mk (Fin.cases (motive := fun _ => Fin (D + 2))
                      (Fin.mk 0 (Nat.zero_lt_succ (D + 1))) a.val) (by
                      rw [Fin.sum_univ_succ]
                      simp only [Fin.cases_zero, Fin.cases_succ, zero_add]
                      exact a.property)
                | Sum.inr b =>
                    Subtype.mk (Fin.cases (motive := fun _ => Fin (D + 2))
                      (Fin.mk ((b.val 0).val + 1) (Nat.succ_lt_succ (b.val 0).isLt))
                      (fun j => Fin.mk (b.val j.succ).val (Nat.lt_succ_of_lt (b.val j.succ).isLt))) (by
                      rw [Fin.sum_univ_succ]
                      simp only [Fin.cases_zero, Fin.cases_succ]
                      have hprop := b.property
                      rw [Fin.sum_univ_succ] at hprop
                      omega)
              left_inv := fun e => by
                by_cases h0 : (e.val 0).val = 0
                . simp only [h0, dite_true]
                  apply Subtype.ext
                  funext i
                  refine Fin.cases ?_ ?_ i
                  . simp only [Fin.cases_zero]
                    exact Fin.ext h0.symm
                  . intro j
                    simp only [Fin.cases_succ]
                . simp only [h0, dite_false]
                  apply Subtype.ext
                  funext i
                  refine Fin.cases ?_ ?_ i
                  . simp only [Fin.cases_zero, dite_true]
                    apply Fin.ext
                    change (e.val 0).val - 1 + 1 = (e.val 0).val
                    omega
                  . intro j
                    have hne : Ne j.succ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
                    simp only [Fin.cases_succ, hne, dite_false]
              right_inv := fun s => by
                cases s with
                | inl a =>
                    have h0 : (Fin.cases (motive := fun _ => Fin (D + 2))
                        (Fin.mk 0 (Nat.zero_lt_succ (D + 1))) a.val 0).val = 0 := rfl
                    simp only [h0, dite_true]
                    rfl
                | inr b =>
                    have h0 : Not ((Fin.cases (motive := fun _ => Fin (D + 2))
                        (Fin.mk ((b.val 0).val + 1) (Nat.succ_lt_succ (b.val 0).isLt))
                        (fun j => Fin.mk (b.val j.succ).val (Nat.lt_succ_of_lt (b.val j.succ).isLt))
                        0).val = 0) := by
                      change Ne ((b.val 0).val + 1) 0
                      exact Nat.succ_ne_zero _
                    simp only [h0, dite_false]
                    congr 1
                    apply Subtype.ext
                    funext i
                    refine Fin.cases ?_ ?_ i
                    . simp only [dite_true, Fin.cases_zero]
                      apply Fin.ext
                      change (b.val 0).val + 1 - 1 = (b.val 0).val
                      omega
                    . intro j
                      have hne : Ne j.succ (0 : Fin (m + 1)) := Fin.succ_ne_zero j
                      simp only [hne, dite_false, Fin.cases_succ] }
          rw [Fintype.card_congr eEquiv, Fintype.card_sum, ihm (D + 1), ihD]
          have hadd1 : m + (D + 1) = m + D + 1 := by omega
          have hadd2 : m + 1 + D = m + D + 1 := by omega
          have hadd3 : m + 1 + (D + 1) = (m + D + 1) + 1 := by omega
          rw [hadd1, hadd2, hadd3, Nat.choose_succ_succ (m + D + 1) m]

/-- Linear pullback of a multilinear coefficient table `c : Finset (Fin q) -> F` along a tuple
`mu : Fin q -> MvPolynomial (Fin m) F`. -/
noncomputable def pullbackPoly {F : Type*} [CommRing F] {m q : Nat}
    (mu : Fin q -> MvPolynomial (Fin m) F) (c : Finset (Fin q) -> F) :
    MvPolynomial (Fin m) F :=
  Finset.sum Finset.univ (fun S : Finset (Fin q) => MvPolynomial.C (c S) * Finset.prod S mu)

/-- `pullbackPoly mu` is additive in the multilinear coefficient table. -/
theorem pullbackPoly_add {F : Type*} [CommRing F] {m q : Nat}
    (mu : Fin q -> MvPolynomial (Fin m) F) (c1 c2 : Finset (Fin q) -> F) :
    pullbackPoly mu (c1 + c2) = pullbackPoly mu c1 + pullbackPoly mu c2 := by
  unfold pullbackPoly
  rw [<- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Pi.add_apply, map_add, add_mul]

/-- `pullbackPoly mu` is `F`-homogeneous in the multilinear coefficient table. -/
theorem pullbackPoly_smul {F : Type*} [CommRing F] {m q : Nat}
    (mu : Fin q -> MvPolynomial (Fin m) F) (a : F) (c : Finset (Fin q) -> F) :
    pullbackPoly mu (HSMul.hSMul a c) = HSMul.hSMul a (pullbackPoly mu c) := by
  unfold pullbackPoly
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, MvPolynomial.smul_eq_C_mul]

/-- If every `mu i` has total degree at most `3`, then `pullbackPoly mu c` has total degree at
most `3 * q`. -/
theorem pullbackPoly_totalDegree_le {F : Type*} [CommRing F] {m q : Nat}
    (mu : Fin q -> MvPolynomial (Fin m) F)
    (hdeg : forall i : Fin q, (mu i).totalDegree <= 3)
    (c : Finset (Fin q) -> F) :
    (pullbackPoly mu c).totalDegree <= 3 * q := by
  unfold pullbackPoly
  apply MvPolynomial.totalDegree_finsetSum_le
  intro S _
  have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C (c S)) (Finset.prod S mu)
  rw [MvPolynomial.totalDegree_C, zero_add] at h1
  have h2 := MvPolynomial.totalDegree_finsetProd S mu
  have h3 : Finset.sum S (fun i => (mu i).totalDegree) <= Finset.sum S (fun _ => 3) :=
    Finset.sum_le_sum (fun i _ => hdeg i)
  rw [Finset.sum_const, smul_eq_mul] at h3
  have hcard : S.card <= q := by
    have hle := Finset.card_le_univ S
    rw [Fintype.card_fin] at hle
    exact hle
  omega

/-- If a polynomial has total degree at most `D` and vanishes on all `ExpsLe m D` exponents, then
it is identically `0`. -/
theorem mvPoly_eq_zero_of_totalDegree_le_of_coeff_expsLe {F : Type*} [CommRing F] {m D : Nat}
    {p : MvPolynomial (Fin m) F} (hdeg : p.totalDegree <= D)
    (hcoeff : forall e : ExpsLe m D, p.coeff (expOfVec e) = 0) :
    p = 0 := by
  ext d
  simp only [AddMonoidAlgebra.coeff_zero]
  by_cases hmem : Membership.mem p.support d
  . have hsum_le : d.sum (fun _ k => k) <= p.totalDegree := by
      unfold MvPolynomial.totalDegree
      exact Finset.le_sup (f := fun s : Finsupp (Fin m) Nat => s.sum (fun _ e => e)) hmem
    have hfin_sum : Finset.sum Finset.univ (fun j : Fin m => d j) = d.sum (fun _ k => k) := by
      rw [Finsupp.sum_fintype]
      intro _; rfl
    have hd_le : Finset.sum Finset.univ (fun j : Fin m => d j) <= D := by omega
    cases exists_expsLe_of_sum_le d hd_le with
    | intro e he =>
        rw [<- he]
        exact hcoeff e
  . rw [MvPolynomial.notMem_support_iff] at hmem
    exact hmem

/-- **Pure-Algebra Multilinear Pullback Bound (0-BB, Every Field `F`):**
If `mu : Fin q -> MvPolynomial (Fin m) F` has total degree at most `3` in each coordinate and its
image over `F^m` covers the Boolean hypercube `{0, 1}^q`, then `2 ^ q <= (m + 3 * q).choose m`. -/
theorem multilinPullback_card_bound {F : Type*} [Field F] {m q : Nat}
    (mu : Fin q -> MvPolynomial (Fin m) F)
    (hdeg : forall i : Fin q, (mu i).totalDegree <= 3)
    (hsurj : forall b : Fin q -> Bool,
      exists y : Fin m -> F, forall i : Fin q,
        MvPolynomial.eval y (mu i) = if b i then (1 : F) else 0) :
    2 ^ q <= (m + 3 * q).choose m := by
  let Psi : LinearMap (RingHom.id F) (Finset (Fin q) -> F) (ExpsLe m (3 * q) -> F) :=
    { toFun := fun c e => (pullbackPoly mu c).coeff (expOfVec e)
      map_add' := fun c1 c2 => by
        funext e
        simp only [Pi.add_apply, pullbackPoly_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      map_smul' := fun a c => by
        funext e
        simp only [RingHom.id_apply, Pi.smul_apply, pullbackPoly_smul, MvPolynomial.coeff_smul] }
  have hinj : Function.Injective Psi := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hpoly : pullbackPoly mu c = 0 := by
      apply mvPoly_eq_zero_of_totalDegree_le_of_coeff_expsLe (pullbackPoly_totalDegree_le mu hdeg c)
      intro e
      exact congrFun hc e
    have hzero : forall k : Nat, forall S : Finset (Fin q), S.card = k -> c S = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
          intro S hScard
          let b : Fin q -> Bool := fun i => decide (Membership.mem S i)
          cases hsurj b with
          | intro y hy =>
              have hev : MvPolynomial.eval y (pullbackPoly mu c) = 0 := by
                rw [hpoly, map_zero]
              unfold pullbackPoly at hev
              rw [MvPolynomial.eval_sum] at hev
              have hterm : forall T : Finset (Fin q),
                  MvPolynomial.eval y (MvPolynomial.C (c T) * Finset.prod T mu) =
                    if T = S then c S else 0 := by
                intro T
                rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, MvPolynomial.eval_prod]
                by_cases hTS : T = S
                . subst hTS
                  simp only [ite_true]
                  have hprod : Finset.prod T (fun i => MvPolynomial.eval y (mu i)) = 1 := by
                    apply Finset.prod_eq_one
                    intro i hi
                    rw [hy i]
                    simp only [b, decide_eq_true hi, ite_true]
                  rw [hprod, mul_one]
                . simp only [eq_false hTS, ite_false]
                  by_cases hsub : T <= S
                  . have hlt : T.card < k := by
                      rw [<- hScard]
                      exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr (And.intro hsub hTS))
                    rw [ih T.card hlt T rfl, zero_mul]
                  . rw [Finset.not_subset] at hsub
                    cases hsub with
                    | intro i hi =>
                        cases hi with
                        | intro hiT hiS =>
                            have hprod0 : Finset.prod T (fun j => MvPolynomial.eval y (mu j)) = 0 := by
                              apply Finset.prod_eq_zero hiT
                              rw [hy i]
                              simp only [b, decide_eq_false hiS, Bool.false_eq_true, ite_false]
                            rw [hprod0, mul_zero]
              rw [Finset.sum_congr rfl (fun T _ => hterm T)] at hev
              rw [Finset.sum_eq_single S] at hev
              . simpa only [ite_true] using hev
              . intro T _ hTS; simp only [eq_false hTS, ite_false]
              . intro hm; exact False.elim (hm (Finset.mem_univ _))
    funext S
    exact hzero S.card S rfl
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_finset, Fintype.card_fin,
    card_expsLe] at hrank
  exact hrank

end MultilinearPullback

/-! ## Section 2: Pure-`Nat` Binomial Bound and Lemma 1 -/

section Lemma1

/-- Pure-`Nat` binomial bound: `(m + 3 * q).choose m * 15 ^ (3 * q) <= 16 ^ (m + 3 * q)`. -/
theorem choose_mul_fifteen_pow_le (m q : Nat) :
    (m + 3 * q).choose m * 15 ^ (3 * q) <= 16 ^ (m + 3 * q) := by
  have hpow : (1 + 15 : Nat) ^ (m + 3 * q) =
      Finset.sum (Finset.range (m + 3 * q + 1))
        (fun k => (1 : Nat) ^ k * 15 ^ (m + 3 * q - k) * (m + 3 * q).choose k) :=
    add_pow (1 : Nat) 15 (m + 3 * q)
  have hmem : Membership.mem (Finset.range (m + 3 * q + 1)) m :=
    Finset.mem_range.mpr (by omega)
  have hle := Finset.single_le_sum
    (f := fun k => (1 : Nat) ^ k * 15 ^ (m + 3 * q - k) * (m + 3 * q).choose k)
    (fun _ _ => Nat.zero_le _) hmem
  rw [<- hpow] at hle
  have hsub : m + 3 * q - m = 3 * q := by omega
  rw [one_pow, one_mul, hsub, mul_comm] at hle
  simpa only [show (1 + 15 : Nat) = 16 from rfl] using hle

/-- **Pure-`Nat` Chernoff/Binomial Contradiction:**
If `1 <= q` and `2 ^ q <= (m + 3 * q).choose m`, then `q < 8 * m`. -/
theorem nat_binomial_contradiction {m q : Nat} (hq : 1 <= q)
    (hbin : 2 ^ q <= (m + 3 * q).choose m) : q < 8 * m := by
  by_cases hlt : q < 8 * m
  . exact hlt
  . exfalso
    have hle : 8 * m <= q := Nat.le_of_not_lt hlt
    have hstep1 : (m + 3 * q).choose m * 15 ^ (3 * q) <= 16 ^ (m + 3 * q) :=
      choose_mul_fifteen_pow_le m q
    have hsq1 : ((m + 3 * q).choose m * 15 ^ (3 * q)) ^ 2 <= (16 ^ (m + 3 * q)) ^ 2 :=
      Nat.pow_le_pow_left hstep1 2
    have hsq2 : (2 ^ q * 15 ^ (3 * q)) ^ 2 <= ((m + 3 * q).choose m * 15 ^ (3 * q)) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hbin) 2
    have hchain : (2 ^ q * 15 ^ (3 * q)) ^ 2 <= (16 ^ (m + 3 * q)) ^ 2 :=
      le_trans hsq2 hsq1
    have hlhs : (2 ^ q * 15 ^ (3 * q)) ^ 2 = (4 * 15 ^ 6) ^ q := by
      calc (2 ^ q * 15 ^ (3 * q)) ^ 2
          = (2 ^ q) ^ 2 * (15 ^ (3 * q)) ^ 2 := mul_pow _ _ 2
        _ = 2 ^ (2 * q) * 15 ^ (6 * q) := by
            rw [<- pow_mul, <- pow_mul]
            have h1 : q * 2 = 2 * q := by omega
            have h2 : 3 * q * 2 = 6 * q := by omega
            rw [h1, h2]
        _ = (2 ^ 2) ^ q * (15 ^ 6) ^ q := by rw [pow_mul, pow_mul]
        _ = (4 * 15 ^ 6) ^ q := by rw [<- mul_pow]; rfl
    have hrhs : (16 ^ (m + 3 * q)) ^ 2 <= (2 * 16 ^ 6) ^ q := by
      have hpow16 : (16 ^ (m + 3 * q)) ^ 2 = 2 ^ (8 * m) * (16 ^ 6) ^ q := by
        calc (16 ^ (m + 3 * q)) ^ 2
            = 16 ^ (2 * m + 6 * q) := by
                rw [<- pow_mul]
                congr 1
                omega
          _ = 16 ^ (2 * m) * 16 ^ (6 * q) := pow_add 16 (2 * m) (6 * q)
          _ = (2 ^ 4) ^ (2 * m) * (16 ^ 6) ^ q := by
                have h16 : (16 : Nat) ^ (2 * m) = (2 ^ 4) ^ (2 * m) := rfl
                rw [h16]
                congr 1
                exact pow_mul 16 6 q
          _ = 2 ^ (8 * m) * (16 ^ 6) ^ q := by
                rw [<- pow_mul]
                have h8 : 4 * (2 * m) = 8 * m := by omega
                rw [h8]
      rw [hpow16, mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle)
    have hstrict : (2 * 16 ^ 6) ^ q < (4 * 15 ^ 6) ^ q := by
      have hbase : 2 * 16 ^ 6 < 4 * 15 ^ 6 := by decide
      exact Nat.pow_lt_pow_left hbase (by omega)
    rw [hlhs] at hchain
    omega

/-- Predicate stating that every monomial coefficient of `f` lies in `{0, 1, -1}`. -/
def HasZeroOneNegOneCoeffs {F : Type*} [Ring F] {n : Nat} (f : NCPoly F n) : Prop :=
  forall w : List (Fin n), ncCoeff w f = 0 \/ ncCoeff w f = 1 \/ ncCoeff w f = -1

/-- Binary degree-`2` commutator tuple `f_r = sum_{i < j} b(r, (i, j)) * [x_i, x_j]`. -/
noncomputable def binDegTwoFamily (F : Type*) [Ring F] (n : Nat)
    (b : Prod (Fin n) (PairIdx n) -> Bool) (r : Fin n) : NCPoly F n :=
  Finset.sum Finset.univ (fun p : PairIdx n => if b (r, p) then pairCommGen F n p else 0)

/-- Each polynomial in `binDegTwoFamily` is homogeneous of degree `2`. -/
theorem binDegTwoFamily_isHomog_two {F : Type*} [Ring F] (n : Nat)
    (b : Prod (Fin n) (PairIdx n) -> Bool) (r : Fin n) :
    IsHomogNCPoly 2 (binDegTwoFamily F n b r) := by
  unfold binDegTwoFamily
  apply isHomogNCPoly_sum
  intro p _
  cases h : b (r, p)
  . simpa only [Bool.false_eq_true, ite_false] using isHomogNCPoly_zero 2
  . simpa only [ite_true] using pairCommGen_isHomog_two p

/-- Each polynomial in `binDegTwoFamily` vanishes under abelianization. -/
theorem binDegTwoFamily_ncToMvPoly_eq_zero {F : Type*} [CommRing F] (n : Nat)
    (b : Prod (Fin n) (PairIdx n) -> Bool) (r : Fin n) :
    ncToMvPoly (binDegTwoFamily F n b r) = 0 := by
  unfold binDegTwoFamily
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro p _
  cases h : b (r, p)
  . simp
  . simp only [ite_true]
    exact ncToMvPoly_ncComm (ncVar F p.val.1) (ncVar F p.val.2)

/-- Exact coefficient of `binDegTwoFamily F n b r` on a strictly ordered pair `[q.1, q.2]`. -/
theorem ncCoeff_binDegTwoFamily_pair {F : Type*} [Ring F] (n : Nat)
    (b : Prod (Fin n) (PairIdx n) -> Bool) (r : Fin n) (q : PairIdx n) :
    ncCoeff [q.val.1, q.val.2] (binDegTwoFamily F n b r) =
      if b (r, q) then (1 : F) else 0 := by
  unfold binDegTwoFamily
  rw [ncCoeff_sum, Finset.sum_eq_single q]
  . cases h : b (r, q)
    . simp
    . simp [ncCoeff_pairCommGen_pair]
  . intro p _ hpq
    cases h : b (r, p)
    . simp
    . simp [ncCoeff_pairCommGen_pair, hpq]
  . intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Exact coefficient of `binDegTwoFamily F n b r` on a reversed pair `[q.2, q.1]` (`q.1 < q.2`). -/
theorem ncCoeff_binDegTwoFamily_pair_rev {F : Type*} [Ring F] (n : Nat)
    (b : Prod (Fin n) (PairIdx n) -> Bool) (r : Fin n) (q : PairIdx n) :
    ncCoeff [q.val.2, q.val.1] (binDegTwoFamily F n b r) =
      if b (r, q) then (-1 : F) else 0 := by
  unfold binDegTwoFamily
  rw [ncCoeff_sum, Finset.sum_eq_single q]
  . cases h : b (r, q)
    . simp
    . simp only [ite_true]
      unfold pairCommGen ncComm ncVar
      rw [ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, one_mul]
      simp only [List.cons_append, List.nil_append, ncCoeff_sub, ncCoeff_ncMonomial]
      have hne : Ne [q.val.1, q.val.2] [q.val.2, q.val.1] := by
        intro heq
        have h1 : q.val.1 = q.val.2 := (List.cons.inj heq).1
        exact ne_of_lt q.property h1
      simp only [eq_false hne, ite_false, ite_true, zero_sub]
  . intro p _ hpq
    cases h : b (r, p)
    . simp
    . simp only [ite_true]
      unfold pairCommGen ncComm ncVar
      rw [ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, one_mul]
      simp only [List.cons_append, List.nil_append, ncCoeff_sub, ncCoeff_ncMonomial]
      have hne1 : Ne [p.val.1, p.val.2] [q.val.2, q.val.1] := by
        intro heq
        have h1 : p.val.1 = q.val.2 := (List.cons.inj heq).1
        have h2 : p.val.2 = q.val.1 := (List.cons.inj (List.cons.inj heq).2).1
        have hp := p.property
        have hq := q.property
        rw [h1, h2] at hp
        exact lt_asymm hp hq
      have hne2 : Ne [p.val.2, p.val.1] [q.val.2, q.val.1] := by
        intro heq
        apply hpq
        apply Subtype.ext
        apply Prod.ext
        . exact (List.cons.inj (List.cons.inj heq).2).1
        . exact (List.cons.inj heq).1
      simp only [eq_false hne1, eq_false hne2, ite_false, sub_self]
  . intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Every polynomial in `binDegTwoFamily` has coefficients strictly in `{0, 1, -1}`. -/
theorem binDegTwoFamily_hasZeroOneNegOne {F : Type*} [Ring F] (n : Nat)
    (b : Prod (Fin n) (PairIdx n) -> Bool) (r : Fin n) :
    HasZeroOneNegOneCoeffs (binDegTwoFamily F n b r) := by
  intro w
  by_cases hlen : w.length = 2
  . cases w with
    | nil => simp at hlen
    | cons i rest =>
        cases rest with
        | nil => simp at hlen
        | cons j tail =>
            cases tail with
            | cons _ _ => simp at hlen
            | nil =>
                rcases lt_trichotomy i j with hij | heq | hji
                . let q : PairIdx n := Subtype.mk (i, j) hij
                  have h := ncCoeff_binDegTwoFamily_pair (F := F) n b r q
                  change ncCoeff [i, j] (binDegTwoFamily F n b r) = _ at h
                  rw [h]
                  cases b (r, q)
                  . left; simp
                  . right; left; simp
                . subst heq
                  left
                  unfold binDegTwoFamily
                  rw [ncCoeff_sum]
                  apply Finset.sum_eq_zero
                  intro p _
                  cases b (r, p)
                  . simp
                  . simp only [ite_true]
                    unfold pairCommGen ncComm ncVar
                    rw [ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, one_mul]
                    simp only [List.cons_append, List.nil_append, ncCoeff_sub, ncCoeff_ncMonomial]
                    have h1 : Ne [p.val.1, p.val.2] [i, i] := by
                      intro h
                      have ha := (List.cons.inj h).1
                      have hb := (List.cons.inj (List.cons.inj h).2).1
                      exact ne_of_lt p.property (ha.trans hb.symm)
                    have h2 : Ne [p.val.2, p.val.1] [i, i] := by
                      intro h; have := (List.cons.inj h).1; have := (List.cons.inj (List.cons.inj h).2).1
                      exact ne_of_lt p.property (by rw [this]; exact (List.cons.inj h).1.symm)
                    simp only [eq_false h1, eq_false h2, ite_false, sub_self]
                . let q : PairIdx n := Subtype.mk (j, i) hji
                  have h := ncCoeff_binDegTwoFamily_pair_rev (F := F) n b r q
                  change ncCoeff [i, j] (binDegTwoFamily F n b r) = _ at h
                  rw [h]
                  cases b (r, q)
                  . left; simp
                  . right; right; simp
  . left
    by_cases hz : ncCoeff w (binDegTwoFamily F n b r) = 0
    . exact hz
    . exact False.elim (hlen (binDegTwoFamily_isHomog_two n b r w hz))

/-- Parameter index equivalence `Fin 3 x Fin n x Fin p Equiv Fin (3 * n * p)`. -/
noncomputable def paramIdxEquiv (n p : Nat) :
    Equiv (Prod (Fin 3) (Prod (Fin n) (Fin p))) (Fin (3 * n * p)) :=
  (Fintype.equivFin (Prod (Fin 3) (Prod (Fin n) (Fin p)))).trans
    (finCongr (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, Nat.mul_assoc]))

/-- Output index equivalence `Fin n x PairIdx n Equiv Fin (n * n.choose 2)`. -/
noncomputable def outIdxEquiv (n : Nat) :
    Equiv (Prod (Fin n) (PairIdx n)) (Fin (n * n.choose 2)) :=
  (Fintype.equivFin (Prod (Fin n) (PairIdx n))).trans
    (finCongr (by rw [Fintype.card_prod, Fintype.card_fin, card_pairIdx]))

/-- Degree-`3` coordinate polynomial expressing `sum_{t=0}^{p-1} a_{r,t} (g_{t,u} h_{t,v} - g_{t,v} h_{t,u})`. -/
noncomputable def degThreeParamMap (F : Type*) [CommRing F] (n p : Nat)
    (idx : Fin (n * n.choose 2)) : MvPolynomial (Fin (3 * n * p)) F :=
  let rp := (outIdxEquiv n).symm idx
  let r : Fin n := rp.1
  let u : Fin n := rp.2.val.1
  let v : Fin n := rp.2.val.2
  let varA (t : Fin p) : MvPolynomial (Fin (3 * n * p)) F :=
    MvPolynomial.X (paramIdxEquiv n p (Fin.mk 0 (by decide), (r, t)))
  let varG (j : Fin n) (t : Fin p) : MvPolynomial (Fin (3 * n * p)) F :=
    MvPolynomial.X (paramIdxEquiv n p (Fin.mk 1 (by decide), (j, t)))
  let varH (j : Fin n) (t : Fin p) : MvPolynomial (Fin (3 * n * p)) F :=
    MvPolynomial.X (paramIdxEquiv n p (Fin.mk 2 (by decide), (j, t)))
  Finset.sum Finset.univ (fun t : Fin p =>
    varA t * (varG u t * varH v t - varG v t * varH u t))

/-- Every coordinate of `degThreeParamMap` has total degree at most `3`. -/
theorem degThreeParamMap_totalDegree_le (F : Type*) [CommRing F] [Nontrivial F] (n p : Nat)
    (idx : Fin (n * n.choose 2)) :
    (degThreeParamMap F n p idx).totalDegree <= 3 := by
  unfold degThreeParamMap
  apply MvPolynomial.totalDegree_finsetSum_le
  intro t _
  let rp := (outIdxEquiv n).symm idx
  let xA : MvPolynomial (Fin (3 * n * p)) F :=
    MvPolynomial.X (paramIdxEquiv n p (Fin.mk 0 (by decide), (rp.1, t)))
  let xGu : MvPolynomial (Fin (3 * n * p)) F :=
    MvPolynomial.X (paramIdxEquiv n p (Fin.mk 1 (by decide), (rp.2.val.1, t)))
  let xHv : MvPolynomial (Fin (3 * n * p)) F :=
    MvPolynomial.X (paramIdxEquiv n p (Fin.mk 2 (by decide), (rp.2.val.2, t)))
  let xGv : MvPolynomial (Fin (3 * n * p)) F :=
    MvPolynomial.X (paramIdxEquiv n p (Fin.mk 1 (by decide), (rp.2.val.2, t)))
  let xHu : MvPolynomial (Fin (3 * n * p)) F :=
    MvPolynomial.X (paramIdxEquiv n p (Fin.mk 2 (by decide), (rp.2.val.1, t)))
  change (xA * (xGu * xHv - xGv * xHu)).totalDegree <= 3
  have hmul := MvPolynomial.totalDegree_mul xA (xGu * xHv - xGv * xHu)
  have hx0 : xA.totalDegree = 1 := MvPolynomial.totalDegree_X _
  have ht1 : (xGu * xHv).totalDegree <= 2 := by
    have hm := MvPolynomial.totalDegree_mul xGu xHv
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X] at hm
    exact hm
  have ht2 : (-(xGv * xHu)).totalDegree <= 2 := by
    have hneg : (-(xGv * xHu)).totalDegree <= (xGv * xHu).totalDegree := by
      rw [<- neg_one_smul F]
      exact MvPolynomial.totalDegree_smul_le _ _
    have hm := MvPolynomial.totalDegree_mul xGv xHu
    rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X] at hm
    omega
  have hsub : (xGu * xHv - xGv * xHu).totalDegree <= 2 := by
    rw [sub_eq_add_neg]
    have ha := MvPolynomial.totalDegree_add (xGu * xHv) (-(xGv * xHu))
    omega
  omega

/-- If every `0/1` degree-`2` commutator `n`-tuple admits a size-`p` commutator witness, then
`n * (n - 1) < 48 * p` for all `n >= 2` over every field `F`. -/
theorem lemma1_uniform_upper_bound_implies {F : Type*} [Field F] {n p : Nat} (hn : 2 <= n)
    (hall : forall b : Prod (Fin n) (PairIdx n) -> Bool,
      HasFamilyCommWitness p (binDegTwoFamily F n b)) :
    n * (n - 1) < 48 * p := by
  let q : Nat := n * n.choose 2
  have hchoose_pos : 1 <= n.choose 2 := by
    rw [Nat.choose_two_right]
    have hmul : 2 <= n * (n - 1) := by
      have h1 : 1 <= n - 1 := by omega
      exact Nat.mul_le_mul hn h1
    omega
  have hq_pos : 1 <= q := by
    change 1 <= n * n.choose 2
    have h1 : 1 * 1 <= n * n.choose 2 := Nat.mul_le_mul (by omega) hchoose_pos
    simpa using h1
  have hsurj : forall b' : Fin q -> Bool,
      exists y : Fin (3 * n * p) -> F, forall idx : Fin q,
        MvPolynomial.eval y (degThreeParamMap F n p idx) = if b' idx then (1 : F) else 0 := by
    intro b'
    let b : Prod (Fin n) (PairIdx n) -> Bool := fun rp => b' (outIdxEquiv n rp)
    cases hall b with
    | intro g hg =>
        cases hg with
        | intro h hh =>
            have hhom : forall r : Fin n, IsHomogNCPoly 2 (binDegTwoFamily F n b r) :=
              fun r => binDegTwoFamily_isHomog_two n b r
            cases degTwo_family_mem_commIdeal_span hhom hh with
            | intro a ha =>
                let y : Fin (3 * n * p) -> F := fun k =>
                  let triple := (paramIdxEquiv n p).symm k
                  match triple.1.val with
                  | 0 => a triple.2.1 triple.2.2
                  | 1 => ncCoeff [triple.2.1] (g triple.2.2)
                  | _ => ncCoeff [triple.2.1] (h triple.2.2)
                refine Exists.intro y ?_
                intro idx
                let rp := (outIdxEquiv n).symm idx
                have hcoeff := congrArg (ncCoeff [rp.2.val.1, rp.2.val.2]) (ha rp.1)
                rw [ncCoeff_binDegTwoFamily_pair, ncCoeff_sum] at hcoeff
                have hb_eq : b (rp.1, rp.2) = b' idx := by
                  dsimp only [b, rp]
                  rw [Equiv.apply_symm_apply]
                rw [hb_eq] at hcoeff
                rw [hcoeff]
                unfold degThreeParamMap
                rw [MvPolynomial.eval_sum]
                apply Finset.sum_congr rfl
                intro t _
                rw [MvPolynomial.eval_mul, map_sub, MvPolynomial.eval_mul, MvPolynomial.eval_mul,
                  MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_X,
                  MvPolynomial.eval_X, MvPolynomial.eval_X]
                rw [ncCoeff_ncScale, ncCoeff_two_ncComm_homogOne]
                simp only [y, Equiv.symm_apply_apply]
                dsimp only [rp]
                ring
  have hcard : 2 ^ q <= (3 * n * p + 3 * q).choose (3 * n * p) :=
    multilinPullback_card_bound (degThreeParamMap F n p)
      (degThreeParamMap_totalDegree_le F n p) hsurj
  have hlt : q < 8 * (3 * n * p) := nat_binomial_contradiction hq_pos hcard
  have hchoose_lt : n.choose 2 < 24 * p := by
    have hmul : n * n.choose 2 < n * (24 * p) := by
      have hrhs : 8 * (3 * n * p) = n * (24 * p) := by ring
      rw [<- hrhs]
      exact hlt
    exact Nat.lt_of_mul_lt_mul_left hmul
  have h2choose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have heven : Dvd.dvd 2 (n * (n - 1)) := Nat.even_mul_pred_self n |>.two_dvd
    exact Nat.mul_div_cancel' heven
  omega

/-- **Lemma 1 (Hrubes 2011, Section 2 - Over Every Field `F`, `0`-BB):**
For every field `F` and every `n >= 2`, there exist `n` homogeneous degree-`2` polynomials
`f_1, ..., f_n` in `n` variables with coefficients in `{0, 1, -1}` and `ncToMvPoly (fs r) = 0`
such that `n * (n - 1) < 48 * Q(f_1, ..., f_n)` (and `Q(f_1, ..., f_n) >= n * (n - 1) / 48 + 1`). -/
theorem lemma1_quadratic_family_lower_bound {F : Type*} [Field F] {n : Nat} (hn : 2 <= n) :
    exists fs : Fin n -> NCPoly F n,
      (forall r : Fin n, IsHomogNCPoly 2 (fs r)) /\
      (forall r : Fin n, ncToMvPoly (fs r) = 0) /\
      (forall r : Fin n, HasZeroOneNegOneCoeffs (fs r)) /\
      n * (n - 1) < 48 * commComplexityFamily fs /\
      n * (n - 1) / 48 + 1 <= commComplexityFamily fs := by
  let p0 : Nat := n * (n - 1) / 48
  have hnotall : Not (forall b : Prod (Fin n) (PairIdx n) -> Bool,
      HasFamilyCommWitness p0 (binDegTwoFamily F n b)) := by
    intro hall
    have hlt := lemma1_uniform_upper_bound_implies (F := F) hn hall
    have hle : 48 * p0 <= n * (n - 1) := Nat.mul_div_le (n * (n - 1)) 48
    omega
  have hex : exists b : Prod (Fin n) (PairIdx n) -> Bool,
      Not (HasFamilyCommWitness p0 (binDegTwoFamily F n b)) :=
    Classical.not_forall.mp hnotall
  cases hex with
  | intro b hb =>
      refine Exists.intro (binDegTwoFamily F n b) ?_
      have hhom : forall r, IsHomogNCPoly 2 (binDegTwoFamily F n b r) :=
        binDegTwoFamily_isHomog_two n b
      have hmv : forall r, ncToMvPoly (binDegTwoFamily F n b r) = 0 :=
        binDegTwoFamily_ncToMvPoly_eq_zero n b
      have hcoeff : forall r, HasZeroOneNegOneCoeffs (binDegTwoFamily F n b r) :=
        binDegTwoFamily_hasZeroOneNegOne n b
      have hw_ex : exists k, HasFamilyCommWitness k (binDegTwoFamily F n b) := by
        refine Exists.intro (n.choose 2) (Exists.intro (pairCommLeft F n)
          (Exists.intro (pairCommRight F n) ?_))
        intro r
        have hmem := (ncToMvPoly_eq_zero_iff_mem_commIdeal (binDegTwoFamily F n b r)).mp (hmv r)
        have hre : InTwoSidedIdeal
            (fun p : PairIdx n =>
              ncComm (pairCommLeft F n (pairIdxEquiv n p)) (pairCommRight F n (pairIdxEquiv n p)))
            (binDegTwoFamily F n b r) := by
          have heq : (fun p : PairIdx n =>
              ncComm (pairCommLeft F n (pairIdxEquiv n p)) (pairCommRight F n (pairIdxEquiv n p))) =
              pairCommGen F n := by
            funext p; simp [pairCommLeft, pairCommRight, pairCommGen]
          rw [heq]; exact hmem
        exact inTwoSidedIdeal_reindex (pairIdxEquiv n) hre
      have hge : p0 + 1 <= commComplexityFamily (binDegTwoFamily F n b) := by
        apply le_commComplexityFamily_of_forall hw_ex
        intro k hk
        by_cases hkle : k <= p0
        . exfalso
          apply hb
          cases hk with
          | intro g hg =>
              cases hg with
              | intro h hh =>
                  let emb : Fin k -> Fin p0 := fun i => Fin.mk i.val (Nat.lt_of_lt_of_le i.isLt hkle)
                  let g' : Fin p0 -> NCPoly F n := fun j =>
                    if hj : j.val < k then g (Fin.mk j.val hj) else 0
                  let h' : Fin p0 -> NCPoly F n := fun j =>
                    if hj : j.val < k then h (Fin.mk j.val hj) else 0
                  refine Exists.intro g' (Exists.intro h' ?_)
                  intro r
                  have hsub : InTwoSidedIdeal (fun i : Fin k => ncComm (g' (emb i)) (h' (emb i)))
                      (binDegTwoFamily F n b r) := by
                    have heq : (fun i : Fin k => ncComm (g' (emb i)) (h' (emb i))) =
                        (fun i : Fin k => ncComm (g i) (h i)) := by
                      funext i
                      simp only [g', h', emb, i.isLt, dite_true]
                    rw [heq]; exact hh r
                  exact inTwoSidedIdeal_reindex emb hsub
        . omega
      have hstrict : n * (n - 1) < 48 * commComplexityFamily (binDegTwoFamily F n b) := by
        have hdiv : n * (n - 1) < 48 * (p0 + 1) := by
          dsimp only [p0]; omega
        omega
      exact And.intro hhom (And.intro hmv (And.intro hcoeff (And.intro hstrict hge)))

/-- Necessity of the `n >= 2` guard on Lemma 1: at `n = 1`, every homogeneous degree-`2`
polynomial `f` in `1` variable with `ncToMvPoly f = 0` is identically `0`, so
`commComplexityFamily fs = 0 < 1 = 1 * (1 - 1) / 48 + 1`. -/
theorem lemma1_n_eq_one_guard_necessary {F : Type*} [CommRing F]
    (fs : Fin 1 -> NCPoly F 1)
    (hhom : forall r : Fin 1, IsHomogNCPoly 2 (fs r))
    (hmv : forall r : Fin 1, ncToMvPoly (fs r) = 0) :
    (forall r : Fin 1, fs r = 0) /\ commComplexityFamily fs = 0 := by
  have hall0 : forall r : Fin 1, fs r = 0 := by
    intro r
    have hdiag := (degTwo_skew_of_ncToMvPoly_eq_zero (hhom r) (hmv r)).1
    rw [degTwo_eq_sum_pairs (hhom r)]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    have hij : i = j := Subsingleton.elim i j
    subst hij
    rw [hdiag i, ncScale_zero]
  refine And.intro hall0 ?_
  apply Nat.eq_zero_of_le_zero
  apply commComplexityFamily_le_of_witness
  refine Exists.intro Fin.elim0 (Exists.intro Fin.elim0 ?_)
  intro r
  rw [hall0 r]
  exact inTwoSidedIdeal_zero _

end Lemma1

/-! ## Section 3: Variable Split, Cyclic Rotation, Prefix Stripping, and Lemma 2 -/

section Lemma2

/-- Algebra homomorphism embedding `NCPoly F n` (`x`-variables) into `NCPoly F (n + m)` via
`Fin.castAdd m`. -/
noncomputable def embedX {F : Type*} [CommSemiring F] {n m : Nat} :
    AlgHom F (NCPoly F n) (NCPoly F (n + m)) :=
  MonoidAlgebra.lift F (NCPoly F (n + m)) (FreeMonoid (Fin n))
    (FreeMonoid.lift (fun i : Fin n => ncVar F (Fin.castAdd m i)))

/-- `embedX` maps a monomial `ncMonomial w c` to `ncMonomial (w.map (Fin.castAdd m)) c`. -/
theorem embedX_ncMonomial {F : Type*} [CommSemiring F] {n m : Nat}
    (w : List (Fin n)) (c : F) :
    embedX (m := m) (ncMonomial w c) = ncMonomial (w.map (Fin.castAdd m)) c := by
  unfold embedX ncMonomial
  rw [MonoidAlgebra.lift_single]
  have hprod :
      FreeMonoid.lift (fun i : Fin n => ncVar F (Fin.castAdd m i)) (FreeMonoid.ofList w) =
        ncMonomial (w.map (Fin.castAdd m)) (1 : F) := by
    induction w with
    | nil =>
        have h1 : FreeMonoid.ofList ([] : List (Fin n)) = 1 := rfl
        rw [h1, map_one, List.map_nil]
        exact ncConst_one.symm
    | cons a t ih =>
        have hof : FreeMonoid.ofList (a :: t) = FreeMonoid.of a * FreeMonoid.ofList t := rfl
        rw [hof, map_mul, FreeMonoid.lift_eval_of, ih, List.map_cons, ncVar,
          ncMonomial_mul_ncMonomial, one_mul]
        rfl
  rw [hprod]
  change ncScale c (ncMonomial (w.map (Fin.castAdd m)) 1) =
    ncMonomial (w.map (Fin.castAdd m)) c
  rw [ncScale_ncMonomial, mul_one]

/-- `embedX` maps `ncVar F i` to `ncVar F (Fin.castAdd m i)`. -/
@[simp] theorem embedX_ncVar {F : Type*} [CommSemiring F] {n m : Nat} (i : Fin n) :
    embedX (m := m) (ncVar F i) = ncVar F (Fin.castAdd m i) := by
  rw [ncVar, embedX_ncMonomial]
  rfl

/-- `embedX` maps `ncConst c` to `ncConst c`. -/
@[simp] theorem embedX_ncConst {F : Type*} [CommSemiring F] {n m : Nat} (c : F) :
    embedX (n := n) (m := m) (ncConst c) = ncConst c := by
  rw [ncConst, embedX_ncMonomial]
  rfl

/-- `embedX` commutes with `ncScale`. -/
theorem embedX_ncScale {F : Type*} [CommSemiring F] {n m : Nat}
    (c : F) (f : NCPoly F n) :
    embedX (m := m) (ncScale c f) = ncScale c (embedX (m := m) f) := by
  rw [<- ncConst_mul_eq_ncScale, map_mul, embedX_ncConst, ncConst_mul_eq_ncScale]

/-- `embedX` commutes with `ncComm`. -/
theorem embedX_ncComm {F : Type*} [CommRing F] {n m : Nat} (g h : NCPoly F n) :
    embedX (m := m) (ncComm g h) = ncComm (embedX (m := m) g) (embedX (m := m) h) := by
  simp only [ncComm, map_sub, map_mul]

/-- Abelianization of `embedX f` equals `MvPolynomial.rename (Fin.castAdd m) (ncToMvPoly f)`. -/
theorem ncToMvPoly_embedX {F : Type*} [CommSemiring F] {n m : Nat} (f : NCPoly F n) :
    ncToMvPoly (embedX (m := m) f) = MvPolynomial.rename (Fin.castAdd m) (ncToMvPoly f) := by
  conv_lhs => rw [ncPoly_eq_sum_support f]
  conv_rhs => rw [ncPoly_eq_sum_support f]
  rw [map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [embedX_ncMonomial, ncToMvPoly_ncMonomial, ncToMvPoly_ncMonomial, map_mul,
    MvPolynomial.rename_C]
  congr 1
  generalize FreeMonoid.toList w = l
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, MvPolynomial.rename_X, ih]

/-- Number of `Z`-variable occurrences (indices `>= n`) in a word `w : List (Fin (n + m))`. -/
def zDegWord (n : Nat) {m : Nat} (w : List (Fin (n + m))) : Nat :=
  (w.filter (fun a => decide (n <= a.val))).length

/-- `zDegWord` of the empty word is `0`. -/
@[simp] theorem zDegWord_nil (n m : Nat) : zDegWord n ([] : List (Fin (n + m))) = 0 := rfl

/-- `zDegWord` on a cons word. -/
theorem zDegWord_cons {n m : Nat} (a : Fin (n + m)) (t : List (Fin (n + m))) :
    zDegWord n (a :: t) = (if n <= a.val then 1 else 0) + zDegWord n t := by
  unfold zDegWord
  by_cases h : n <= a.val
  . simp [h, Nat.add_comm]
  . simp [h]

/-- `zDegWord` is additive under word concatenation. -/
theorem zDegWord_append {n m : Nat} (u v : List (Fin (n + m))) :
    zDegWord n (u ++ v) = zDegWord n u + zDegWord n v := by
  unfold zDegWord
  rw [List.filter_append, List.length_append]

/-- Every word mapped from `Fin n` via `Fin.castAdd m` has `Z`-degree `0`. -/
theorem zDegWord_map_castAdd {n m : Nat} (w : List (Fin n)) :
    zDegWord n (w.map (Fin.castAdd m)) = 0 := by
  induction w with
  | nil => rfl
  | cons a t ih =>
      rw [List.map_cons, zDegWord_cons, ih]
      simp

/-- A word has `Z`-degree `0` iff every letter has index `< n`. -/
theorem zDegWord_eq_zero_iff {n m : Nat} (w : List (Fin (n + m))) :
    zDegWord n w = 0 <-> forall a, Membership.mem w a -> a.val < n := by
  induction w with
  | nil => simp
  | cons b t ih =>
      rw [zDegWord_cons]
      constructor
      . intro hz a ha
        have hb : Not (n <= b.val) := by
          by_cases h : n <= b.val
          . simp only [h, ite_true] at hz; omega
          . exact h
        have ht : zDegWord n t = 0 := by
          simp only [hb, ite_false, zero_add] at hz; exact hz
        rcases List.mem_cons.mp ha with rfl | hmem
        . omega
        . exact (ih.mp ht) a hmem
      . intro hall
        have hb : Not (n <= b.val) := by
          have := hall b (List.mem_cons_self ..); omega
        have ht : zDegWord n t = 0 :=
          ih.mpr (fun a ha => hall a (List.mem_cons_of_mem b ha))
        simp [hb, ht]

/-- Predicate asserting `f : NCPoly F (n + m)` does not depend on any `Z`-variable. -/
def NoZVar {F : Type*} [Semiring F] (n : Nat) {m : Nat} (f : NCPoly F (n + m)) : Prop :=
  forall w : List (Fin (n + m)), Ne (ncCoeff w f) 0 -> zDegWord n w = 0

/-- Predicate asserting every nonzero monomial of `f : NCPoly F (n + m)` has `Z`-degree `1`. -/
def IsZDegOne {F : Type*} [Semiring F] (n : Nat) {m : Nat} (f : NCPoly F (n + m)) : Prop :=
  forall w : List (Fin (n + m)), Ne (ncCoeff w f) 0 -> zDegWord n w = 1

/-- Component of `f : NCPoly F (n + m)` consisting of words with exact `Z`-degree `d`. -/
noncomputable def zPart {F : Type*} [Semiring F] (n : Nat) {m : Nat}
    (d : Nat) (f : NCPoly F (n + m)) : NCPoly F (n + m) :=
  MonoidAlgebra.ofCoeff (f.coeff.filter (fun w => zDegWord n (FreeMonoid.toList w) = d))

/-- Word coefficient of `zPart n d f`. -/
@[simp] theorem ncCoeff_zPart {F : Type*} [Semiring F] {n m : Nat}
    (d : Nat) (f : NCPoly F (n + m)) (w : List (Fin (n + m))) :
    ncCoeff w (zPart n d f) = if zDegWord n w = d then ncCoeff w f else 0 := by
  by_cases h : zDegWord n w = d <;> simp [ncCoeff, zPart, h]

/-- `zPart n 0 f` is `Z`-free (`NoZVar n`). -/
theorem zPart_zero_noZVar {F : Type*} [Semiring F] {n m : Nat} (f : NCPoly F (n + m)) :
    NoZVar n (zPart n 0 f) := by
  intro w hw
  rw [ncCoeff_zPart] at hw
  by_cases h : zDegWord n w = 0
  . exact h
  . simp [h] at hw

/-- `zPart n 1 f` has exact `Z`-degree `1` (`IsZDegOne n`). -/
theorem zPart_one_isZDegOne {F : Type*} [Semiring F] {n m : Nat} (f : NCPoly F (n + m)) :
    IsZDegOne n (zPart n 1 f) := by
  intro w hw
  rw [ncCoeff_zPart] at hw
  by_cases h : zDegWord n w = 1
  . exact h
  . simp [h] at hw

/-- `NoZVar n` is closed under addition, negation, subtraction, multiplication, and `ncComm`. -/
theorem noZVar_zero {F : Type*} [Semiring F] {n m : Nat} :
    NoZVar n (0 : NCPoly F (n + m)) := by
  intro w hw; simp at hw

/-- `NoZVar n` is closed under addition. -/
theorem noZVar_add {F : Type*} [Semiring F] {n m : Nat} {f g : NCPoly F (n + m)}
    (hf : NoZVar n f) (hg : NoZVar n g) : NoZVar n (f + g) := by
  intro w hw
  rw [ncCoeff_add] at hw
  by_cases h1 : ncCoeff w f = 0
  . rw [h1, zero_add] at hw; exact hg w hw
  . exact hf w h1

/-- `NoZVar n` is closed under subtraction. -/
theorem noZVar_sub {F : Type*} [Ring F] {n m : Nat} {f g : NCPoly F (n + m)}
    (hf : NoZVar n f) (hg : NoZVar n g) : NoZVar n (f - g) := by
  intro w hw
  rw [ncCoeff_sub] at hw
  by_cases h1 : ncCoeff w f = 0
  . rw [h1, zero_sub] at hw
    exact hg w (fun h2 => hw (by rw [h2, neg_zero]))
  . exact hf w h1

/-- `NoZVar n` is closed under multiplication. -/
theorem noZVar_mul {F : Type*} [Semiring F] {n m : Nat} {f g : NCPoly F (n + m)}
    (hf : NoZVar n f) (hg : NoZVar n g) : NoZVar n (f * g) := by
  intro w hw
  rw [ncCoeff_mul] at hw
  by_cases hz : zDegWord n w = 0
  . exact hz
  . exfalso
    apply hw
    apply Finset.sum_eq_zero
    intro k _
    by_cases h1 : ncCoeff (w.take k.val) f = 0
    . simp [h1]
    . by_cases h2 : ncCoeff (w.drop k.val) g = 0
      . simp [h2]
      . exfalso
        have hz1 := hf (w.take k.val) h1
        have hz2 := hg (w.drop k.val) h2
        have htot : zDegWord n w = zDegWord n (w.take k.val) + zDegWord n (w.drop k.val) := by
          rw [<- zDegWord_append, List.take_append_drop]
        omega

/-- `NoZVar n` is closed under `ncComm`. -/
theorem noZVar_ncComm {F : Type*} [Ring F] {n m : Nat} {f g : NCPoly F (n + m)}
    (hf : NoZVar n f) (hg : NoZVar n g) : NoZVar n (ncComm f g) :=
  noZVar_sub (noZVar_mul hf hg) (noZVar_mul hg hf)

/-- `NoZVar n` is closed under `List.sum`. -/
theorem noZVar_list_sum {F : Type*} [Semiring F] {n m : Nat} (L : List (NCPoly F (n + m)))
    (hL : forall f, Membership.mem L f -> NoZVar n f) : NoZVar n L.sum := by
  induction L with
  | nil => exact noZVar_zero
  | cons a ts ih =>
      simp only [List.sum_cons]
      exact noZVar_add (hL a (List.mem_cons_self ..))
        (ih (fun f hf => hL f (List.mem_cons_of_mem a hf)))

/-- `zPart n d` is additive. -/
theorem zPart_add {F : Type*} [Semiring F] {n m : Nat} (d : Nat) (f g : NCPoly F (n + m)) :
    zPart n d (f + g) = zPart n d f + zPart n d g := by
  apply ncCoeff_ext; intro w; by_cases h : zDegWord n w = d <;> simp [h]

/-- `zPart n d` preserves subtraction. -/
theorem zPart_sub {F : Type*} [Ring F] {n m : Nat} (d : Nat) (f g : NCPoly F (n + m)) :
    zPart n d (f - g) = zPart n d f - zPart n d g := by
  apply ncCoeff_ext; intro w; by_cases h : zDegWord n w = d <;> simp [h]

/-- Exact `Z`-degree convolution for products. -/
theorem zPart_mul {F : Type*} [Semiring F] {n m : Nat}
    (d : Nat) (f g : NCPoly F (n + m)) :
    zPart n d (f * g) =
      Finset.sum Finset.univ (fun k : Fin (d + 1) => zPart n k.val f * zPart n (d - k.val) g) := by
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_zPart, ncCoeff_sum]
  by_cases hzd : zDegWord n w = d
  . simp only [hzd, ite_true]
    rw [ncCoeff_mul]
    have hswap :
        Finset.sum Finset.univ (fun k : Fin (d + 1) =>
          ncCoeff w (zPart n k.val f * zPart n (d - k.val) g)) =
        Finset.sum Finset.univ (fun j : Fin (w.length + 1) =>
          Finset.sum Finset.univ (fun k : Fin (d + 1) =>
            ncCoeff (w.take j.val) (zPart n k.val f) *
              ncCoeff (w.drop j.val) (zPart n (d - k.val) g))) := by
      have h1 :
          Finset.sum Finset.univ (fun k : Fin (d + 1) =>
            ncCoeff w (zPart n k.val f * zPart n (d - k.val) g)) =
          Finset.sum Finset.univ (fun k : Fin (d + 1) =>
            Finset.sum Finset.univ (fun j : Fin (w.length + 1) =>
              ncCoeff (w.take j.val) (zPart n k.val f) *
                ncCoeff (w.drop j.val) (zPart n (d - k.val) g))) :=
        Finset.sum_congr rfl (fun k _ => ncCoeff_mul w _ _)
      rw [h1, Finset.sum_comm]
    rw [hswap]
    apply Finset.sum_congr rfl
    intro j _
    have hsplit : zDegWord n (w.take j.val) + zDegWord n (w.drop j.val) = d := by
      rw [<- zDegWord_append, List.take_append_drop, hzd]
    have hlt : zDegWord n (w.take j.val) < d + 1 := by omega
    rw [Finset.sum_eq_single (Fin.mk (zDegWord n (w.take j.val)) hlt)]
    . have hsub : d - zDegWord n (w.take j.val) = zDegWord n (w.drop j.val) := by omega
      simp [hsub]
    . intro k _ hne
      have hnv : Ne (zDegWord n (w.take j.val)) k.val := fun heq => hne (Fin.ext heq.symm)
      rw [ncCoeff_zPart]
      simp [hnv]
    . intro hm; exact False.elim (hm (Finset.mem_univ _))
  . simp only [hzd, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro k _
    rw [ncCoeff_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [ncCoeff_zPart, ncCoeff_zPart]
    by_cases h1 : zDegWord n (w.take j.val) = k.val
    . by_cases h2 : zDegWord n (w.drop j.val) = d - k.val
      . exfalso
        have htot : zDegWord n w = zDegWord n (w.take j.val) + zDegWord n (w.drop j.val) := by
          rw [<- zDegWord_append, List.take_append_drop]
        have hk : k.val <= d := Nat.lt_succ_iff.mp k.isLt
        omega
      . simp only [h2, ite_false, mul_zero]
    . simp only [h1, ite_false, zero_mul]

/-- `zPart n 0` of a `NoZVar` polynomial is itself. -/
theorem zPart_zero_eq_self_of_noZVar {F : Type*} [Semiring F] {n m : Nat}
    {f : NCPoly F (n + m)} (hf : NoZVar n f) : zPart n 0 f = f := by
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_zPart]
  by_cases h : zDegWord n w = 0
  . simp [h]
  . simp only [h, ite_false]
    symm
    by_cases hz : ncCoeff w f = 0
    . exact hz
    . exact False.elim (h (hf w hz))

/-- `zPart n 1` of a `NoZVar` polynomial is `0`. -/
theorem zPart_one_eq_zero_of_noZVar {F : Type*} [Semiring F] {n m : Nat}
    {f : NCPoly F (n + m)} (hf : NoZVar n f) : zPart n 1 f = 0 := by
  apply ncCoeff_ext
  intro w
  rw [ncCoeff_zPart, ncCoeff_zero]
  by_cases h : zDegWord n w = 1
  . simp only [h, ite_true]
    by_cases hz : ncCoeff w f = 0
    . exact hz
    . have := hf w hz; omega
  . simp [h]

/-- Exact `Z`-degree-`1` decomposition of `u * [g, h] * v`: splits into the `Z`-free commutator
part plus the two mixed `Z`-degree-`1` commutator parts. -/
theorem zPart_one_mul_ncComm_mul {F : Type*} [Ring F] {n m : Nat}
    (u g h v : NCPoly F (n + m)) :
    zPart n 1 (u * ncComm g h * v) =
      zPart n 1 (u * ncComm (zPart n 0 g) (zPart n 0 h) * v) +
      zPart n 0 u * ncComm (zPart n 1 g) (zPart n 0 h) * zPart n 0 v +
      zPart n 0 u * ncComm (zPart n 0 g) (zPart n 1 h) * zPart n 0 v := by
  have hc0 : zPart n 0 (ncComm g h) = ncComm (zPart n 0 g) (zPart n 0 h) := by
    rw [ncComm, zPart_sub, zPart_mul, zPart_mul, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [ncComm]
  have hc1 : zPart n 1 (ncComm g h) =
      ncComm (zPart n 1 g) (zPart n 0 h) + ncComm (zPart n 0 g) (zPart n 1 h) := by
    rw [ncComm, zPart_sub, zPart_mul, zPart_mul, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, ncComm]
    abel
  have hlhs : zPart n 1 (u * ncComm g h * v) =
      zPart n 0 u * zPart n 0 (ncComm g h) * zPart n 1 v +
      zPart n 1 u * zPart n 0 (ncComm g h) * zPart n 0 v +
      zPart n 0 u * zPart n 1 (ncComm g h) * zPart n 0 v := by
    rw [zPart_mul, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self]
    rw [zPart_mul, Fin.sum_univ_one, zPart_mul, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self, add_mul]
    abel
  have hfirst : zPart n 1 (u * ncComm (zPart n 0 g) (zPart n 0 h) * v) =
      zPart n 0 u * ncComm (zPart n 0 g) (zPart n 0 h) * zPart n 1 v +
      zPart n 1 u * ncComm (zPart n 0 g) (zPart n 0 h) * zPart n 0 v := by
    have hnoz : NoZVar n (ncComm (zPart n 0 g) (zPart n 0 h)) :=
      noZVar_ncComm (zPart_zero_noZVar g) (zPart_zero_noZVar h)
    rw [zPart_mul, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self]
    rw [zPart_mul, Fin.sum_univ_one, zPart_mul, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self,
      zPart_zero_eq_self_of_noZVar hnoz, zPart_one_eq_zero_of_noZVar hnoz,
      mul_zero, zero_add]
  rw [hlhs, hfirst, hc0, hc1, mul_add, add_mul]
  abel

/-- Split a word at its first `Z`-variable (`>= n`), returning `(prefix, z, suffix)`. -/
def splitAtFirstZ {n m : Nat} :
    List (Fin (n + m)) ->
      Option (Prod (List (Fin (n + m))) (Prod (Fin (n + m)) (List (Fin (n + m)))))
  | [] => none
  | a :: rest =>
      if n <= a.val then some ([], (a, rest))
      else
        match splitAtFirstZ rest with
        | none => none
        | some (b, (z, g)) => some (a :: b, (z, g))

/-- `splitAtFirstZ` on `b ++ z :: g` (with `zDegWord n b = 0` and `n <= z.val`) recovers `(b, z, g)`. -/
theorem splitAtFirstZ_append {n m : Nat} (b g : List (Fin (n + m))) (z : Fin (n + m))
    (hb : zDegWord n b = 0) (hz : n <= z.val) :
    splitAtFirstZ (b ++ z :: g) = some (b, (z, g)) := by
  induction b with
  | nil =>
      simp only [List.nil_append, splitAtFirstZ, hz, ite_true]
  | cons a rest ih =>
      rw [zDegWord_cons] at hb
      have ha : Not (n <= a.val) := by
        by_cases h : n <= a.val
        . simp only [h, ite_true] at hb; omega
        . exact h
      have hrest : zDegWord n rest = 0 := by
        simp only [ha, ite_false, zero_add] at hb; exact hb
      simp only [List.cons_append, splitAtFirstZ, ha, ite_false, ih hrest]

/-- Every word of `Z`-degree `1` decomposes uniquely via `splitAtFirstZ`. -/
theorem splitAtFirstZ_of_zDegOne {n m : Nat} (w : List (Fin (n + m))) (hw : zDegWord n w = 1) :
    exists b g : List (Fin (n + m)), exists z : Fin (n + m),
      splitAtFirstZ w = some (b, (z, g)) /\
      w = b ++ z :: g /\ zDegWord n b = 0 /\ n <= z.val /\ zDegWord n g = 0 := by
  induction w with
  | nil => simp at hw
  | cons a rest ih =>
      rw [zDegWord_cons] at hw
      by_cases ha : n <= a.val
      . have hrest : zDegWord n rest = 0 := by simp only [ha, ite_true] at hw; omega
        refine Exists.intro [] (Exists.intro rest (Exists.intro a ?_))
        simp [splitAtFirstZ, ha, hrest]
      . have hrest : zDegWord n rest = 1 := by simp only [ha, ite_false, zero_add] at hw; exact hw
        cases ih hrest with
        | intro b hb =>
            cases hb with
            | intro g hg =>
                cases hg with
                | intro z hz =>
                    refine Exists.intro (a :: b) (Exists.intro g (Exists.intro z ?_))
                    refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro hz.2.2.2.1 hz.2.2.2.2)))
                    . simp only [splitAtFirstZ, ha, ite_false, hz.1]
                    . rw [List.cons_append, hz.2.1]
                    . rw [zDegWord_cons]; simp [ha, hz.2.2.1]

/-- Cyclic rotation of a `Z`-degree-`1` word `b ++ [z] ++ g` to `z :: (g ++ b)`. -/
def rotateWord {n m : Nat} (w : List (Fin (n + m))) : Option (List (Fin (n + m))) :=
  if zDegWord n w = 1 then
    match splitAtFirstZ w with
    | none => none
    | some (b, (z, g)) => some (z :: (g ++ b))
  else none

/-- Exact evaluation of `rotateWord` on a split `Z`-degree-`1` word `b ++ z :: g`. -/
theorem rotateWord_split {n m : Nat} (b g : List (Fin (n + m))) (z : Fin (n + m))
    (hb : zDegWord n b = 0) (hz : n <= z.val) (hg : zDegWord n g = 0) :
    rotateWord (b ++ z :: g) = some (z :: (g ++ b)) := by
  unfold rotateWord
  have hzd : zDegWord n (b ++ z :: g) = 1 := by
    rw [zDegWord_append, zDegWord_cons, hb, hg]
    simp [hz]
  simp only [eq_true hzd, ite_true, splitAtFirstZ_append b g z hb hz]

/-- Cyclic rotation map `<.>` (`angleBracket`) on `NCPoly F (n + m)`: rotates every `Z`-degree-`1`
monomial `b * z * g` to `z * g * b` and annihilates all other monomials. -/
noncomputable def angleBracket {F : Type*} [Semiring F] {n m : Nat}
    (f : NCPoly F (n + m)) : NCPoly F (n + m) :=
  Finset.sum f.coeff.support (fun w =>
    match rotateWord (FreeMonoid.toList w) with
    | none => 0
    | some r => ncMonomial r (f.coeff w))

/-- `angleBracket f` can be summed over any finset `s` containing `f.coeff.support`. -/
theorem angleBracket_eq_sum_of_subset {F : Type*} [Semiring F] {n m : Nat}
    {f : NCPoly F (n + m)} {s : Finset (FreeMonoid (Fin (n + m)))}
    (hs : f.coeff.support <= s) :
    angleBracket f = Finset.sum s (fun w =>
      match rotateWord (FreeMonoid.toList w) with
      | none => 0
      | some r => ncMonomial r (f.coeff w)) := by
  unfold angleBracket
  apply Finset.sum_subset hs
  intro w _ hw
  rw [Finsupp.notMem_support_iff] at hw
  cases rotateWord (FreeMonoid.toList w) with
  | none => rfl
  | some r =>
      rw [hw]
      apply ncCoeff_ext; intro u; simp

/-- `angleBracket 0 = 0`. -/
@[simp] theorem angleBracket_zero {F : Type*} [Semiring F] {n m : Nat} :
    angleBracket (0 : NCPoly F (n + m)) = 0 := by
  unfold angleBracket; simp

/-- `angleBracket` is additive. -/
theorem angleBracket_add {F : Type*} [Semiring F] {n m : Nat}
    (f g : NCPoly F (n + m)) :
    angleBracket (f + g) = angleBracket f + angleBracket g := by
  classical
  let s := Union.union f.coeff.support g.coeff.support
  have hfg : (f + g).coeff.support <= s := by
    intro w hw
    rw [Finsupp.mem_support_iff] at hw
    by_cases hf : f.coeff w = 0
    . apply Finset.mem_union_right
      rw [Finsupp.mem_support_iff]
      intro hg
      apply hw
      change f.coeff w + g.coeff w = 0
      rw [hf, hg, add_zero]
    . exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hf)
  rw [angleBracket_eq_sum_of_subset hfg,
    angleBracket_eq_sum_of_subset Finset.subset_union_left,
    angleBracket_eq_sum_of_subset Finset.subset_union_right,
    <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  cases rotateWord (FreeMonoid.toList w) with
  | none => simp
  | some r =>
      apply ncCoeff_ext; intro u
      simp only [ncCoeff_add, ncCoeff_ncMonomial]
      by_cases hu : r = u
      . simp [hu]
      . simp [hu]

/-- `angleBracket` preserves negation. -/
theorem angleBracket_neg {F : Type*} [Ring F] {n m : Nat}
    (f : NCPoly F (n + m)) : angleBracket (-f) = -angleBracket f := by
  have h : angleBracket f + angleBracket (-f) = 0 := by
    rw [<- angleBracket_add, add_neg_cancel, angleBracket_zero]
  exact eq_neg_of_add_eq_zero_right h

/-- `angleBracket` preserves subtraction. -/
theorem angleBracket_sub {F : Type*} [Ring F] {n m : Nat}
    (f g : NCPoly F (n + m)) : angleBracket (f - g) = angleBracket f - angleBracket g := by
  rw [sub_eq_add_neg, angleBracket_add, angleBracket_neg, <- sub_eq_add_neg]

/-- `angleBracket` commutes with `ncScale`. -/
theorem angleBracket_ncScale {F : Type*} [Semiring F] {n m : Nat}
    (c : F) (f : NCPoly F (n + m)) :
    angleBracket (ncScale c f) = ncScale c (angleBracket f) := by
  have hsub : (ncScale c f).coeff.support <= f.coeff.support := by
    intro w hw
    rw [Finsupp.mem_support_iff] at hw; rw [Finsupp.mem_support_iff]
    intro hf
    apply hw
    change c * f.coeff w = 0
    rw [hf, mul_zero]
  rw [angleBracket_eq_sum_of_subset hsub]
  unfold angleBracket
  rw [ncScale_sum]
  apply Finset.sum_congr rfl
  intro w _
  cases rotateWord (FreeMonoid.toList w) with
  | none => simp
  | some r =>
      rw [ncScale_ncMonomial]
      rfl

/-- `angleBracket` commutes with `List.sum`. -/
theorem angleBracket_list_sum {F : Type*} [Semiring F] {n m : Nat}
    (L : List (NCPoly F (n + m))) :
    angleBracket L.sum = (L.map angleBracket).sum := by
  induction L with
  | nil => simp
  | cons a ts ih => simp [angleBracket_add, ih]

/-- `angleBracket` commutes with `Finset.sum`. -/
theorem angleBracket_sum {F : Type*} [Semiring F] {n m : Nat} {Idx : Type*}
    (s : Finset Idx) (g : Idx -> NCPoly F (n + m)) :
    angleBracket (Finset.sum s g) = Finset.sum s (fun i => angleBracket (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, angleBracket_add, ih]

/-- Exact action of `angleBracket` on a single monomial `ncMonomial w c`. -/
theorem angleBracket_ncMonomial {F : Type*} [Semiring F] {n m : Nat}
    (w : List (Fin (n + m))) (c : F) :
    angleBracket (ncMonomial w c) =
      match rotateWord w with
      | none => 0
      | some r => ncMonomial r c := by
  have hsub : (ncMonomial w c).coeff.support <= ({FreeMonoid.ofList w} : Finset _) := by
    intro u hu
    rw [Finsupp.mem_support_iff] at hu
    rw [Finset.mem_singleton]
    by_cases heq : u = FreeMonoid.ofList w
    . exact heq
    . exfalso; apply hu
      have hne : Ne (FreeMonoid.ofList w) u := Ne.symm heq
      change (MonoidAlgebra.single (FreeMonoid.ofList w) c).coeff u = 0
      simp [MonoidAlgebra.coeff_single, hne]
  rw [angleBracket_eq_sum_of_subset hsub, Finset.sum_singleton]
  have hval : (ncMonomial w c).coeff (FreeMonoid.ofList w) = c := by
    change ncCoeff w (ncMonomial w c) = c
    simp
  rw [hval]
  rfl

/-- `angleBracket` depends only on the `Z`-degree-`1` component `zPart n 1 f`. -/
theorem angleBracket_zPart_one {F : Type*} [Semiring F] {n m : Nat}
    (f : NCPoly F (n + m)) : angleBracket (zPart n 1 f) = angleBracket f := by
  have hsub : (zPart n 1 f).coeff.support <= f.coeff.support := by
    intro w hw
    rw [Finsupp.mem_support_iff] at hw; rw [Finsupp.mem_support_iff]
    intro hf
    apply hw
    change ncCoeff (FreeMonoid.toList w) (zPart n 1 f) = 0
    rw [ncCoeff_zPart]
    by_cases h1 : zDegWord n (FreeMonoid.toList w) = 1
    . simp [h1, ncCoeff, hf]
    . simp [h1]
  rw [angleBracket_eq_sum_of_subset hsub]
  unfold angleBracket
  apply Finset.sum_congr rfl
  intro w _
  by_cases h1 : zDegWord n (FreeMonoid.toList w) = 1
  . have hcoeff : (zPart n 1 f).coeff w = f.coeff w := by
      change ncCoeff (FreeMonoid.toList w) (zPart n 1 f) = ncCoeff (FreeMonoid.toList w) f
      rw [ncCoeff_zPart]
      simp [h1]
    rw [hcoeff]
  . have hnone : rotateWord (FreeMonoid.toList w) = none := by
      unfold rotateWord
      simp [h1]
    rw [hnone]

/-- The `Z`-linear combination `z_0 * f_0 + ... + z_{m-1} * f_{m-1}` in `NCPoly F (n + m)`. -/
noncomputable def zComb {F : Type*} [CommSemiring F] {n m : Nat}
    (fs : Fin m -> NCPoly F n) : NCPoly F (n + m) :=
  Finset.sum Finset.univ (fun r : Fin m => ncVar F (Fin.natAdd n r) * embedX (m := m) (fs r))

/-- Property (i) of `angleBracket`: `angleBracket (zComb fs) = zComb fs`. -/
theorem angleBracket_zComb {F : Type*} [CommSemiring F] {n m : Nat}
    (fs : Fin m -> NCPoly F n) : angleBracket (zComb fs) = zComb fs := by
  unfold zComb
  rw [angleBracket_sum]
  apply Finset.sum_congr rfl
  intro r _
  conv_lhs => rw [ncPoly_eq_sum_support (fs r)]
  conv_rhs => rw [ncPoly_eq_sum_support (fs r)]
  rw [map_sum, Finset.mul_sum, angleBracket_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [embedX_ncMonomial, ncVar, ncMonomial_mul_ncMonomial, one_mul, angleBracket_ncMonomial]
  have hz : n <= (Fin.natAdd n r).val := by simp only [Fin.val_natAdd]; omega
  have hg : zDegWord n ((FreeMonoid.toList w).map (Fin.castAdd m)) = 0 :=
    zDegWord_map_castAdd _
  have hrot := rotateWord_split [] ((FreeMonoid.toList w).map (Fin.castAdd m)) (Fin.natAdd n r) rfl hz hg
  simp only [List.nil_append, List.append_nil] at hrot
  change (match rotateWord (Fin.natAdd n r :: (FreeMonoid.toList w).map (Fin.castAdd m)) with
    | none => 0
    | some s => ncMonomial s ((fs r).coeff w)) = _
  rw [hrot]
  rfl

/-- Eq. (2) of Lemma 2: if `g, h` are `Z`-free, then `angleBracket (u * [g, h] * v) in I([g, h])`
for all `u, v : NCPoly F (n + m)`. -/
theorem angleBracket_mem_ideal_noZ {F : Type*} [CommRing F] {n m : Nat}
    {g h : NCPoly F (n + m)} (hg : NoZVar n g) (hh : NoZVar n h)
    (u v : NCPoly F (n + m)) :
    InTwoSidedIdeal (fun _ : Fin 1 => ncComm g h) (angleBracket (u * ncComm g h * v)) := by
  have hc : NoZVar n (ncComm g h) := noZVar_ncComm hg hh
  rw [<- angleBracket_zPart_one, zPart_mul, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self]
  rw [zPart_mul, Fin.sum_univ_one, zPart_mul, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.sub_zero, Nat.sub_self,
    zPart_zero_eq_self_of_noZVar hc, zPart_one_eq_zero_of_noZVar hc,
    mul_zero, zero_add, angleBracket_add]
  apply inTwoSidedIdeal_add
  . -- Case 1: `zPart 0 u` (`NoZVar`), `ncComm g h` (`NoZVar`), `zPart 1 v` (`IsZDegOne`).
    let u0 := zPart n 0 u
    let v1 := zPart n 1 v
    have hu0 : NoZVar n u0 := zPart_zero_noZVar u
    have hv1 : IsZDegOne n v1 := zPart_one_isZDegOne v
    change InTwoSidedIdeal _ (angleBracket (u0 * ncComm g h * v1))
    rw [ncPoly_eq_sum_support u0, ncPoly_eq_sum_support v1]
    rw [Finset.sum_mul, Finset.sum_mul, angleBracket_sum]
    apply inTwoSidedIdeal_sum
    intro wu hwu
    rw [Finset.mul_sum, angleBracket_sum]
    apply inTwoSidedIdeal_sum
    intro wv hwv
    have hwu_z : zDegWord n (FreeMonoid.toList wu) = 0 :=
      hu0 _ (Finsupp.mem_support_iff.mp hwu)
    have hwv_z : zDegWord n (FreeMonoid.toList wv) = 1 :=
      hv1 _ (Finsupp.mem_support_iff.mp hwv)
    cases splitAtFirstZ_of_zDegOne (FreeMonoid.toList wv) hwv_z with
    | intro b hb =>
        cases hb with
        | intro gam hgam =>
            cases hgam with
            | intro z hz =>
                have hrot_eq :
                    angleBracket (ncMonomial (FreeMonoid.toList wu) (u0.coeff wu) *
                      ncComm g h * ncMonomial (FreeMonoid.toList wv) (v1.coeff wv)) =
                    ncMonomial (z :: (gam ++ FreeMonoid.toList wu)) (u0.coeff wu * v1.coeff wv) *
                      ncComm g h * ncMonomial b 1 := by
                  conv_lhs => rw [ncPoly_eq_sum_support (ncComm g h)]
                  conv_rhs => rw [ncPoly_eq_sum_support (ncComm g h)]
                  rw [Finset.mul_sum, Finset.sum_mul, angleBracket_sum, Finset.mul_sum,
                    Finset.sum_mul]
                  apply Finset.sum_congr rfl
                  intro wc hwc
                  have hwc_z : zDegWord n (FreeMonoid.toList wc) = 0 :=
                    hc _ (Finsupp.mem_support_iff.mp hwc)
                  rw [ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial,
                    ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial,
                    angleBracket_ncMonomial]
                  have hword : FreeMonoid.toList wu ++ FreeMonoid.toList wc ++ FreeMonoid.toList wv =
                      (FreeMonoid.toList wu ++ FreeMonoid.toList wc ++ b) ++ z :: gam := by
                    rw [hz.2.1]; simp [List.append_assoc]
                  have hpref_z : zDegWord n (FreeMonoid.toList wu ++ FreeMonoid.toList wc ++ b) = 0 := by
                    rw [zDegWord_append, zDegWord_append, hwu_z, hwc_z, hz.2.2.1]
                  rw [hword, rotateWord_split _ gam z hpref_z hz.2.2.2.1 hz.2.2.2.2]
                  simp only [List.cons_append, List.append_assoc]
                  congr 1
                  ring
                rw [hrot_eq]
                exact inTwoSidedIdeal_mul_right _
                  (inTwoSidedIdeal_mul_left _ (inTwoSidedIdeal_gen _ (Fin.mk 0 Nat.zero_lt_one)))
  . -- Case 2: `zPart 1 u` (`IsZDegOne`), `ncComm g h` (`NoZVar`), `zPart 0 v` (`NoZVar`).
    let u1 := zPart n 1 u
    let v0 := zPart n 0 v
    have hu1 : IsZDegOne n u1 := zPart_one_isZDegOne u
    have hv0 : NoZVar n v0 := zPart_zero_noZVar v
    change InTwoSidedIdeal _ (angleBracket (u1 * ncComm g h * v0))
    rw [ncPoly_eq_sum_support u1, ncPoly_eq_sum_support v0]
    rw [Finset.sum_mul, Finset.sum_mul, angleBracket_sum]
    apply inTwoSidedIdeal_sum
    intro wu hwu
    rw [Finset.mul_sum, angleBracket_sum]
    apply inTwoSidedIdeal_sum
    intro wv hwv
    have hwu_z : zDegWord n (FreeMonoid.toList wu) = 1 :=
      hu1 _ (Finsupp.mem_support_iff.mp hwu)
    have hwv_z : zDegWord n (FreeMonoid.toList wv) = 0 :=
      hv0 _ (Finsupp.mem_support_iff.mp hwv)
    cases splitAtFirstZ_of_zDegOne (FreeMonoid.toList wu) hwu_z with
    | intro b hb =>
        cases hb with
        | intro gam hgam =>
            cases hgam with
            | intro z hz =>
                have hrot_eq :
                    angleBracket (ncMonomial (FreeMonoid.toList wu) (u1.coeff wu) *
                      ncComm g h * ncMonomial (FreeMonoid.toList wv) (v0.coeff wv)) =
                    ncMonomial (z :: gam) (u1.coeff wu) * ncComm g h *
                      ncMonomial (FreeMonoid.toList wv ++ b) (v0.coeff wv) := by
                  conv_lhs => rw [ncPoly_eq_sum_support (ncComm g h)]
                  conv_rhs => rw [ncPoly_eq_sum_support (ncComm g h)]
                  rw [Finset.mul_sum, Finset.sum_mul, angleBracket_sum, Finset.mul_sum,
                    Finset.sum_mul]
                  apply Finset.sum_congr rfl
                  intro wc hwc
                  have hwc_z : zDegWord n (FreeMonoid.toList wc) = 0 :=
                    hc _ (Finsupp.mem_support_iff.mp hwc)
                  rw [ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial,
                    ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial,
                    angleBracket_ncMonomial]
                  have hword : FreeMonoid.toList wu ++ FreeMonoid.toList wc ++ FreeMonoid.toList wv =
                      b ++ z :: (gam ++ FreeMonoid.toList wc ++ FreeMonoid.toList wv) := by
                    rw [hz.2.1]; simp [List.append_assoc]
                  have hsuf_z : zDegWord n (gam ++ FreeMonoid.toList wc ++ FreeMonoid.toList wv) = 0 := by
                    rw [zDegWord_append, zDegWord_append, hz.2.2.2.2, hwc_z, hwv_z]
                  rw [hword, rotateWord_split b _ z hz.2.2.1 hz.2.2.2.1 hsuf_z]
                  simp [List.append_assoc]
                rw [hrot_eq]
                exact inTwoSidedIdeal_mul_right _
                  (inTwoSidedIdeal_mul_left _ (inTwoSidedIdeal_gen _ (Fin.mk 0 Nat.zero_lt_one)))

/-- Core monomial rotation identity for repaired Eq. (3) of Lemma 2:
for `Z`-free `u, v, h` and a `Z`-degree-`1` monomial `a1 * z * a2`,
`angleBracket (u * [a1 * z * a2, h] * v) = (z * a2) * [h, v * u] * a1` (with `v * u`). -/
theorem angleBracket_monomial_zDegOne_eq {F : Type*} [CommRing F] {n m : Nat}
    (a1 a2 : List (Fin (n + m))) (z : Fin (n + m)) (c : F)
    (ha1 : zDegWord n a1 = 0) (hz : n <= z.val) (ha2 : zDegWord n a2 = 0)
    {u h v : NCPoly F (n + m)} (hu : NoZVar n u) (hh : NoZVar n h) (hv : NoZVar n v) :
    angleBracket (u * ncComm (ncMonomial (a1 ++ z :: a2) c) h * v) =
      ncMonomial (z :: a2) c * ncComm h (v * u) * ncMonomial a1 1 := by
  conv_lhs => rw [ncPoly_eq_sum_support u, ncPoly_eq_sum_support h, ncPoly_eq_sum_support v]
  conv_rhs => rw [ncPoly_eq_sum_support u, ncPoly_eq_sum_support h, ncPoly_eq_sum_support v]
  rw [Finset.sum_mul, Finset.sum_mul, angleBracket_sum]
  have h1 :
      Finset.sum u.coeff.support (fun wu =>
        angleBracket (ncMonomial (FreeMonoid.toList wu) (u.coeff wu) *
          ncComm (ncMonomial (a1 ++ z :: a2) c)
            (Finset.sum h.coeff.support (fun wh => ncMonomial (FreeMonoid.toList wh) (h.coeff wh))) *
          Finset.sum v.coeff.support (fun wv => ncMonomial (FreeMonoid.toList wv) (v.coeff wv)))) =
      Finset.sum u.coeff.support (fun wu =>
        Finset.sum h.coeff.support (fun wh =>
          Finset.sum v.coeff.support (fun wv =>
            ncMonomial (z :: a2) c *
              ncComm (ncMonomial (FreeMonoid.toList wh) (h.coeff wh))
                (ncMonomial (FreeMonoid.toList wv) (v.coeff wv) *
                  ncMonomial (FreeMonoid.toList wu) (u.coeff wu)) *
              ncMonomial a1 1))) := by
    apply Finset.sum_congr rfl
    intro wu hwu
    rw [ncComm_sum_right, Finset.mul_sum (s := h.coeff.support), Finset.sum_mul, angleBracket_sum]
    apply Finset.sum_congr rfl
    intro wh hwh
    rw [Finset.mul_sum, angleBracket_sum]
    apply Finset.sum_congr rfl
    intro wv hwv
    have hwu_z : zDegWord n (FreeMonoid.toList wu) = 0 := hu _ (Finsupp.mem_support_iff.mp hwu)
    have hwh_z : zDegWord n (FreeMonoid.toList wh) = 0 := hh _ (Finsupp.mem_support_iff.mp hwh)
    have hwv_z : zDegWord n (FreeMonoid.toList wv) = 0 := hv _ (Finsupp.mem_support_iff.mp hwv)
    simp only [ncComm, mul_sub, sub_mul, angleBracket_sub]
    rw [ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial,
      ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial,
      ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial,
      ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial,
      ncMonomial_mul_ncMonomial,
      angleBracket_ncMonomial, angleBracket_ncMonomial]
    have hL : FreeMonoid.toList wu ++ (a1 ++ z :: a2 ++ FreeMonoid.toList wh) ++ FreeMonoid.toList wv =
        (FreeMonoid.toList wu ++ a1) ++ z :: (a2 ++ FreeMonoid.toList wh ++ FreeMonoid.toList wv) := by
      simp [List.append_assoc]
    have hR : FreeMonoid.toList wu ++ (FreeMonoid.toList wh ++ (a1 ++ z :: a2)) ++ FreeMonoid.toList wv =
        (FreeMonoid.toList wu ++ FreeMonoid.toList wh ++ a1) ++ z :: (a2 ++ FreeMonoid.toList wv) := by
      simp [List.append_assoc]
    have hLp : zDegWord n (FreeMonoid.toList wu ++ a1) = 0 := by
      rw [zDegWord_append, hwu_z, ha1]
    have hLs : zDegWord n (a2 ++ FreeMonoid.toList wh ++ FreeMonoid.toList wv) = 0 := by
      rw [zDegWord_append, zDegWord_append, ha2, hwh_z, hwv_z]
    have hRp : zDegWord n (FreeMonoid.toList wu ++ FreeMonoid.toList wh ++ a1) = 0 := by
      rw [zDegWord_append, zDegWord_append, hwu_z, hwh_z, ha1]
    have hRs : zDegWord n (a2 ++ FreeMonoid.toList wv) = 0 := by
      rw [zDegWord_append, ha2, hwv_z]
    rw [hL, rotateWord_split _ _ z hLp hz hLs, hR, rotateWord_split _ _ z hRp hz hRs]
    simp only [List.cons_append, List.append_assoc]
    congr 1 <;> congr 1 <;> ring
  rw [h1]
  symm
  rw [ncComm_sum_left, Finset.mul_sum, Finset.sum_mul]
  have hinner :
      Finset.sum h.coeff.support (fun wh =>
        ncMonomial (z :: a2) c *
          ncComm (ncMonomial (FreeMonoid.toList wh) (h.coeff wh))
            ((Finset.sum v.coeff.support (fun wv => ncMonomial (FreeMonoid.toList wv) (v.coeff wv))) *
              (Finset.sum u.coeff.support (fun wu => ncMonomial (FreeMonoid.toList wu) (u.coeff wu)))) *
          ncMonomial a1 1) =
      Finset.sum h.coeff.support (fun wh =>
        Finset.sum u.coeff.support (fun wu =>
          Finset.sum v.coeff.support (fun wv =>
            ncMonomial (z :: a2) c *
              ncComm (ncMonomial (FreeMonoid.toList wh) (h.coeff wh))
                (ncMonomial (FreeMonoid.toList wv) (v.coeff wv) *
                  ncMonomial (FreeMonoid.toList wu) (u.coeff wu)) *
              ncMonomial a1 1))) := by
    apply Finset.sum_congr rfl
    intro wh _
    rw [Finset.mul_sum (s := u.coeff.support), ncComm_sum_right, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro wu _
    rw [Finset.sum_mul, ncComm_sum_right, Finset.mul_sum, Finset.sum_mul]
  rw [hinner, Finset.sum_comm]

/-- **Repaired Eq. (3) of Lemma 2:**
If `g` has exact `Z`-degree `1`, `h` is `Z`-free, and every pair `(u, v)` in `uvs` is `Z`-free,
then `angleBracket (sum (u * [g, h] * v))` lies in the principal two-sided ideal generated by
`[h, sum (v * u)]` (using the right-to-left product `v * u`). -/
theorem angleBracket_sum_zDegOne_mem_ideal {F : Type*} [CommRing F] {n m : Nat}
    {g h : NCPoly F (n + m)} (hg : IsZDegOne n g) (hh : NoZVar n h)
    (uvs : List (Prod (NCPoly F (n + m)) (NCPoly F (n + m))))
    (huvs : forall uv, Membership.mem uvs uv -> NoZVar n uv.1 /\ NoZVar n uv.2) :
    InTwoSidedIdeal (fun _ : Fin 1 => ncComm h ((uvs.map (fun uv => uv.2 * uv.1)).sum))
      (angleBracket ((uvs.map (fun uv => uv.1 * ncComm g h * uv.2)).sum)) := by
  have hexp :
      angleBracket ((uvs.map (fun uv => uv.1 * ncComm g h * uv.2)).sum) =
        Finset.sum g.coeff.support (fun wg =>
          match splitAtFirstZ (FreeMonoid.toList wg) with
          | none => 0
          | some (a1, (z, a2)) =>
              ncMonomial (z :: a2) (g.coeff wg) *
                ncComm h ((uvs.map (fun uv => uv.2 * uv.1)).sum) * ncMonomial a1 1) := by
    induction uvs with
    | nil =>
        simp only [List.map_nil, List.sum_nil, angleBracket_zero, ncComm_zero_right, mul_zero,
          zero_mul]
        symm
        apply Finset.sum_eq_zero
        intro wg _
        cases splitAtFirstZ (FreeMonoid.toList wg) <;> rfl
    | cons uv rest ih =>
        have huv := huvs uv (List.mem_cons_self ..)
        have hrest : forall p, Membership.mem rest p -> NoZVar n p.1 /\ NoZVar n p.2 :=
          fun p hp => huvs p (List.mem_cons_of_mem uv hp)
        simp only [List.map_cons, List.sum_cons, angleBracket_add, ncComm_add_right, mul_add,
          add_mul]
        rw [ih hrest]
        have hhead :
            angleBracket (uv.1 * ncComm g h * uv.2) =
              Finset.sum g.coeff.support (fun wg =>
                match splitAtFirstZ (FreeMonoid.toList wg) with
                | none => 0
                | some (a1, (z, a2)) =>
                    ncMonomial (z :: a2) (g.coeff wg) * ncComm h (uv.2 * uv.1) *
                      ncMonomial a1 1) := by
          conv_lhs => rw [ncPoly_eq_sum_support g]
          rw [ncComm_sum_left, Finset.mul_sum, Finset.sum_mul, angleBracket_sum]
          apply Finset.sum_congr rfl
          intro wg hwg
          have hwg_z : zDegWord n (FreeMonoid.toList wg) = 1 :=
            hg _ (Finsupp.mem_support_iff.mp hwg)
          cases splitAtFirstZ_of_zDegOne (FreeMonoid.toList wg) hwg_z with
          | intro a1 ha1 =>
              cases ha1 with
              | intro a2 ha2 =>
                  cases ha2 with
                  | intro z hz =>
                      rw [hz.1, hz.2.1]
                      exact angleBracket_monomial_zDegOne_eq a1 a2 z (g.coeff wg)
                        hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2 huv.1 hh huv.2
        rw [hhead, <- Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro wg _
        cases splitAtFirstZ (FreeMonoid.toList wg) with
        | none => simp
        | some s =>
            cases s with
            | mk a1 za2 =>
                cases za2 with
                | mk z a2 => rfl
  rw [hexp]
  apply inTwoSidedIdeal_sum
  intro wg _
  cases splitAtFirstZ (FreeMonoid.toList wg) with
  | none => exact inTwoSidedIdeal_zero _
  | some s =>
      cases s with
      | mk a1 za2 =>
          cases za2 with
          | mk z a2 =>
              exact inTwoSidedIdeal_mul_right _
                (inTwoSidedIdeal_mul_left _ (inTwoSidedIdeal_gen _ (Fin.mk 0 Nat.zero_lt_one)))

/-- **Counterexample to the Reversed Eq. (3) Generator `[h, u * v]`:**
For `n = 3, m = 1`, `u = x_0, v = x_1, h = x_2, g = z_0`, the rotated polynomial
`angleBracket (u * [g, h] * v) = z_0 * [x_2, x_1 * x_0]` does NOT lie in `I([x_2, x_0 * x_1])`
over any nontrivial commutative ring `F`, whereas it lies in `I([x_2, x_1 * x_0])`. -/
theorem lemma2_eq3_reversal_counterexample {F : Type*} [CommRing F] [Nontrivial F] :
    let x0 : NCPoly F (3 + 1) := ncVar F (Fin.mk 0 (by decide))
    let x1 : NCPoly F (3 + 1) := ncVar F (Fin.mk 1 (by decide))
    let x2 : NCPoly F (3 + 1) := ncVar F (Fin.mk 2 (by decide))
    let z0 : NCPoly F (3 + 1) := ncVar F (Fin.mk 3 (by decide))
    angleBracket (n := 3) (m := 1) (x0 * ncComm z0 x2 * x1) = z0 * ncComm x2 (x1 * x0) /\
    InTwoSidedIdeal (fun _ : Fin 1 => ncComm x2 (x1 * x0))
      (angleBracket (n := 3) (m := 1) (x0 * ncComm z0 x2 * x1)) /\
    Not (InTwoSidedIdeal (fun _ : Fin 1 => ncComm x2 (x0 * x1))
      (angleBracket (n := 3) (m := 1) (x0 * ncComm z0 x2 * x1))) := by
  let x0 : NCPoly F (3 + 1) := ncVar F (Fin.mk 0 (by decide))
  let x1 : NCPoly F (3 + 1) := ncVar F (Fin.mk 1 (by decide))
  let x2 : NCPoly F (3 + 1) := ncVar F (Fin.mk 2 (by decide))
  let z0 : NCPoly F (3 + 1) := ncVar F (Fin.mk 3 (by decide))
  have hrot : angleBracket (n := 3) (m := 1) (x0 * ncComm z0 x2 * x1) = z0 * ncComm x2 (x1 * x0) := by
    have hnoz : forall k : Fin (3 + 1), k.val < 3 -> NoZVar 3 (ncVar F k) := by
      intro k hk w hw
      rw [ncCoeff_ncVar] at hw
      by_cases hwk : w = [k]
      . subst hwk
        rw [zDegWord_cons, zDegWord_nil]
        have hnot : Not (3 <= k.val) := by omega
        simp [hnot]
      . simp [hwk] at hw
    have h := angleBracket_monomial_zDegOne_eq (F := F) (n := 3) (m := 1) [] []
      (Fin.mk 3 (by decide)) (1 : F) rfl (by decide) rfl
      (hnoz (Fin.mk 0 (by decide)) (by decide))
      (hnoz (Fin.mk 2 (by decide)) (by decide))
      (hnoz (Fin.mk 1 (by decide)) (by decide))
    have h1 : ncMonomial ([] : List (Fin (3 + 1))) (1 : F) = 1 := ncConst_one
    simp only [List.nil_append, h1, mul_one] at h
    exact h
  refine And.intro hrot (And.intro ?_ ?_)
  . rw [hrot]
    exact inTwoSidedIdeal_mul_left z0 (inTwoSidedIdeal_gen _ (Fin.mk 0 Nat.zero_lt_one))
  . intro hmem
    rw [hrot] at hmem
    let target : List (Fin (3 + 1)) :=
      [Fin.mk 3 (by decide), Fin.mk 2 (by decide), Fin.mk 1 (by decide), Fin.mk 0 (by decide)]
    have hgen_zero : forall U V : NCPoly F (3 + 1),
        ncCoeff target (U * ncComm x2 (x0 * x1) * V) = 0 := by
      intro U V
      rw [ncCoeff_mul]
      apply Finset.sum_eq_zero
      intro k1 _
      have hmid : ncCoeff (target.take k1.val) (U * ncComm x2 (x0 * x1)) = 0 := by
        rw [ncCoeff_mul]
        apply Finset.sum_eq_zero
        intro k2 _
        have hdrop : ncCoeff ((target.take k1.val).drop k2.val) (ncComm x2 (x0 * x1)) = 0 := by
          dsimp only [ncComm, x0, x1, x2, ncVar]
          rw [ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial,
            one_mul, one_mul]
          simp only [List.cons_append, List.nil_append, ncCoeff_sub, ncCoeff_ncMonomial]
          have h1 : Ne [Fin.mk (n := 4) 2 (by decide), Fin.mk (n := 4) 0 (by decide),
              Fin.mk (n := 4) 1 (by decide)] ((target.take k1.val).drop k2.val) := by
            have hk1 : k1.val < 5 := k1.isLt
            have hk2 : k2.val < 5 := by
              have hlen : (target.take k1.val).length <= 4 := by
                rw [List.length_take]; exact min_le_right _ _
              have := k2.isLt; omega
            have hcases : forall a b : Fin 5,
                Ne [Fin.mk (n := 4) 2 (by decide), Fin.mk (n := 4) 0 (by decide),
                  Fin.mk (n := 4) 1 (by decide)] ((target.take a.val).drop b.val) := by decide
            exact hcases (Fin.mk k1.val hk1) (Fin.mk k2.val hk2)
          have h2 : Ne [Fin.mk (n := 4) 0 (by decide), Fin.mk (n := 4) 1 (by decide),
              Fin.mk (n := 4) 2 (by decide)] ((target.take k1.val).drop k2.val) := by
            have hk1 : k1.val < 5 := k1.isLt
            have hk2 : k2.val < 5 := by
              have hlen : (target.take k1.val).length <= 4 := by
                rw [List.length_take]; exact min_le_right _ _
              have := k2.isLt; omega
            have hcases : forall a b : Fin 5,
                Ne [Fin.mk (n := 4) 0 (by decide), Fin.mk (n := 4) 1 (by decide),
                  Fin.mk (n := 4) 2 (by decide)] ((target.take a.val).drop b.val) := by decide
            exact hcases (Fin.mk k1.val hk1) (Fin.mk k2.val hk2)
          simp only [eq_false h1, eq_false h2, ite_false, sub_self]
        rw [hdrop, mul_zero]
      rw [hmid, zero_mul]
    have hall_zero : ncCoeff target (z0 * ncComm x2 (x1 * x0)) = 0 := by
      cases hmem with
      | intro terms hterms =>
          rw [hterms, ncCoeff_list_sum]
          clear hterms
          have hmap : (List.map (fun f => ncCoeff target f)
              (List.map (fun t => t.2.1 * ncComm x2 (x0 * x1) * t.2.2) terms)).sum = 0 := by
            induction terms with
            | nil => simp
            | cons t ts ih =>
                simp only [List.map_cons, List.sum_cons, hgen_zero, zero_add]
                exact ih
          exact hmap
    have hcoeff_one : ncCoeff target (z0 * ncComm x2 (x1 * x0)) = (1 : F) := by
      dsimp only [ncComm, x0, x1, x2, z0, ncVar]
      rw [mul_sub, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial,
        ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial]
      simp only [one_mul, List.cons_append, List.nil_append, ncCoeff_sub, ncCoeff_ncMonomial]
      have h1 : [Fin.mk (n := 4) 3 (by decide), Fin.mk (n := 4) 2 (by decide),
          Fin.mk (n := 4) 1 (by decide), Fin.mk (n := 4) 0 (by decide)] = target := rfl
      have h2 : Ne [Fin.mk (n := 4) 3 (by decide), Fin.mk (n := 4) 1 (by decide),
          Fin.mk (n := 4) 0 (by decide), Fin.mk (n := 4) 2 (by decide)] target := by decide
      simp only [eq_true h1, eq_false h2, ite_true, ite_false, sub_zero]
    rw [hcoeff_one] at hall_zero
    exact one_ne_zero hall_zero

/-- Project a `Z`-free word `List (Fin (n + m))` back to `Option (List (Fin n))`. -/
def projXWord {n m : Nat} : List (Fin (n + m)) -> Option (List (Fin n))
  | [] => some []
  | a :: rest =>
      if h : a.val < n then
        match projXWord rest with
        | none => none
        | some t => some (Fin.mk a.val h :: t)
      else none

/-- `projXWord` on `w.map (Fin.castAdd m)` returns `some w`. -/
theorem projXWord_map_castAdd {n m : Nat} (w : List (Fin n)) :
    projXWord (w.map (Fin.castAdd m)) = some w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
      simp only [List.map_cons, projXWord, Fin.val_castAdd, a.isLt, dite_true, ih]

/-- `projXWord` on a concatenation of two words. -/
theorem projXWord_append {n m : Nat} (u v : List (Fin (n + m))) :
    projXWord (u ++ v) =
      match projXWord u, projXWord v with
      | some u', some v' => some (u' ++ v')
      | _, _ => none := by
  induction u with
  | nil =>
      simp only [List.nil_append, projXWord]
      cases projXWord v <;> simp
  | cons a rest ih =>
      simp only [List.cons_append, projXWord]
      by_cases h : a.val < n
      . simp only [h, dite_true, ih]
        cases projXWord rest with
        | none => simp
        | some u' =>
            cases projXWord v with
            | none => simp
            | some v' => simp
      . simp only [h, dite_false]

/-- `projXWord w` succeeds iff `zDegWord n w = 0`. -/
theorem projXWord_isSome_iff {n m : Nat} (w : List (Fin (n + m))) :
    (exists w' : List (Fin n), projXWord w = some w' /\ w = w'.map (Fin.castAdd m)) <->
      zDegWord n w = 0 := by
  induction w with
  | nil =>
      constructor
      . intro _; rfl
      . intro _; exact Exists.intro [] (And.intro rfl rfl)
  | cons a rest ih =>
      rw [zDegWord_cons]
      constructor
      . intro h
        cases h with
        | intro w' hw' =>
            cases w' with
            | nil => simp at hw'
            | cons b t =>
                have ha : a = Fin.castAdd m b := (List.cons.inj hw'.2).1
                have hrest : rest = t.map (Fin.castAdd m) := (List.cons.inj hw'.2).2
                have hlt : Not (n <= a.val) := by rw [ha]; simp only [Fin.val_castAdd]; omega
                have hzr : zDegWord n rest = 0 := by rw [hrest]; exact zDegWord_map_castAdd t
                simp [hlt, hzr]
      . intro hz
        have hlt : a.val < n := by
          by_cases h : n <= a.val
          . simp only [h, ite_true] at hz; omega
          . omega
        have hzr : zDegWord n rest = 0 := by
          have hnot : Not (n <= a.val) := by omega
          simp only [hnot, ite_false, zero_add] at hz; exact hz
        cases ih.mpr hzr with
        | intro t ht =>
            refine Exists.intro (Fin.mk a.val hlt :: t) (And.intro ?_ ?_)
            . simp only [projXWord, hlt, dite_true, ht.1]
            . rw [List.map_cons, <- ht.2]
              rfl

/-- Projection `projXPoly : NCPoly F (n + m) -> NCPoly F n` keeping only `Z`-free words. -/
noncomputable def projXPoly {F : Type*} [Semiring F] {n m : Nat}
    (f : NCPoly F (n + m)) : NCPoly F n :=
  Finset.sum f.coeff.support (fun w =>
    match projXWord (FreeMonoid.toList w) with
    | none => 0
    | some u => ncMonomial u (f.coeff w))

/-- `projXPoly f` can be summed over any finset containing `f.coeff.support`. -/
theorem projXPoly_eq_sum_of_subset {F : Type*} [Semiring F] {n m : Nat}
    {f : NCPoly F (n + m)} {s : Finset (FreeMonoid (Fin (n + m)))}
    (hs : f.coeff.support <= s) :
    projXPoly f = Finset.sum s (fun w =>
      match projXWord (FreeMonoid.toList w) with
      | none => 0
      | some u => ncMonomial u (f.coeff w)) := by
  unfold projXPoly
  apply Finset.sum_subset hs
  intro w _ hw
  rw [Finsupp.notMem_support_iff] at hw
  cases projXWord (FreeMonoid.toList w) with
  | none => rfl
  | some u => rw [hw]; apply ncCoeff_ext; intro x; simp

/-- `projXPoly` on a single monomial. -/
theorem projXPoly_ncMonomial {F : Type*} [Semiring F] {n m : Nat}
    (w : List (Fin (n + m))) (c : F) :
    projXPoly (ncMonomial w c) =
      match projXWord w with
      | none => 0
      | some u => ncMonomial u c := by
  have hsub : (ncMonomial w c).coeff.support <= ({FreeMonoid.ofList w} : Finset _) := by
    intro u hu
    rw [Finsupp.mem_support_iff] at hu
    rw [Finset.mem_singleton]
    by_cases heq : u = FreeMonoid.ofList w
    . exact heq
    . exfalso; apply hu
      have hne : Ne (FreeMonoid.ofList w) u := Ne.symm heq
      change (MonoidAlgebra.single (FreeMonoid.ofList w) c).coeff u = 0
      simp [MonoidAlgebra.coeff_single, hne]
  rw [projXPoly_eq_sum_of_subset hsub, Finset.sum_singleton]
  have hval : (ncMonomial w c).coeff (FreeMonoid.ofList w) = c := by
    change ncCoeff w (ncMonomial w c) = c; simp
  rw [hval]; rfl

/-- `embedX (projXPoly f) = f` whenever `NoZVar n f`. -/
theorem embedX_projXPoly_of_noZVar {F : Type*} [CommSemiring F] {n m : Nat}
    {f : NCPoly F (n + m)} (hf : NoZVar n f) :
    embedX (m := m) (projXPoly f) = f := by
  unfold projXPoly
  rw [map_sum]
  conv_rhs => rw [ncPoly_eq_sum_support f]
  apply Finset.sum_congr rfl
  intro w hw
  have hzw : zDegWord n (FreeMonoid.toList w) = 0 := hf _ (Finsupp.mem_support_iff.mp hw)
  cases (projXWord_isSome_iff (FreeMonoid.toList w)).mpr hzw with
  | intro u hu =>
      rw [hu.1, embedX_ncMonomial, <- hu.2]

/-- Left prefix-stripper on a word: strips a leading `z_r` when the remaining tail is `Z`-free. -/
def stripZWord {n m : Nat} (r : Fin m) : List (Fin (n + m)) -> Option (List (Fin n))
  | [] => none
  | a :: rest =>
      if a = Fin.natAdd n r then projXWord rest else none

/-- Left prefix-stripper `stripZ r : NCPoly F (n + m) -> NCPoly F n` extracting the coefficient
polynomial of leading `z_r` with `Z`-free tail. -/
noncomputable def stripZ {F : Type*} [Semiring F] {n m : Nat}
    (r : Fin m) (f : NCPoly F (n + m)) : NCPoly F n :=
  Finset.sum f.coeff.support (fun w =>
    match stripZWord r (FreeMonoid.toList w) with
    | none => 0
    | some u => ncMonomial u (f.coeff w))

/-- `stripZ r f` can be summed over any finset containing `f.coeff.support`. -/
theorem stripZ_eq_sum_of_subset {F : Type*} [Semiring F] {n m : Nat}
    (r : Fin m) {f : NCPoly F (n + m)} {s : Finset (FreeMonoid (Fin (n + m)))}
    (hs : f.coeff.support <= s) :
    stripZ r f = Finset.sum s (fun w =>
      match stripZWord r (FreeMonoid.toList w) with
      | none => 0
      | some u => ncMonomial u (f.coeff w)) := by
  unfold stripZ
  apply Finset.sum_subset hs
  intro w _ hw
  rw [Finsupp.notMem_support_iff] at hw
  cases stripZWord r (FreeMonoid.toList w) with
  | none => rfl
  | some u => rw [hw]; apply ncCoeff_ext; intro x; simp

/-- `stripZ r 0 = 0`. -/
@[simp] theorem stripZ_zero {F : Type*} [Semiring F] {n m : Nat} (r : Fin m) :
    stripZ r (0 : NCPoly F (n + m)) = 0 := by
  unfold stripZ; simp

/-- `stripZ r` is additive. -/
theorem stripZ_add {F : Type*} [Semiring F] {n m : Nat} (r : Fin m)
    (f g : NCPoly F (n + m)) : stripZ r (f + g) = stripZ r f + stripZ r g := by
  classical
  let s := Union.union f.coeff.support g.coeff.support
  have hfg : (f + g).coeff.support <= s := by
    intro w hw
    rw [Finsupp.mem_support_iff] at hw
    by_cases hf : f.coeff w = 0
    . apply Finset.mem_union_right
      rw [Finsupp.mem_support_iff]
      intro hg; apply hw; change f.coeff w + g.coeff w = 0; rw [hf, hg, add_zero]
    . exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hf)
  rw [stripZ_eq_sum_of_subset r hfg,
    stripZ_eq_sum_of_subset r Finset.subset_union_left,
    stripZ_eq_sum_of_subset r Finset.subset_union_right,
    <- Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro w _
  cases stripZWord r (FreeMonoid.toList w) with
  | none => simp
  | some u =>
      apply ncCoeff_ext; intro x
      simp only [ncCoeff_add, ncCoeff_ncMonomial]
      by_cases hx : u = x <;> simp [hx]

/-- `stripZ r` commutes with `List.sum`. -/
theorem stripZ_list_sum {F : Type*} [Semiring F] {n m : Nat} (r : Fin m)
    (L : List (NCPoly F (n + m))) : stripZ r L.sum = (L.map (stripZ r)).sum := by
  induction L with
  | nil => simp
  | cons a ts ih => simp [stripZ_add, ih]

/-- `stripZ r` commutes with `Finset.sum`. -/
theorem stripZ_sum {F : Type*} [Semiring F] {n m : Nat} {Idx : Type*}
    (r : Fin m) (s : Finset Idx) (g : Idx -> NCPoly F (n + m)) :
    stripZ r (Finset.sum s g) = Finset.sum s (fun i => stripZ r (g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, stripZ_add, ih]

/-- `stripZ r` on a single monomial. -/
theorem stripZ_ncMonomial {F : Type*} [Semiring F] {n m : Nat}
    (r : Fin m) (w : List (Fin (n + m))) (c : F) :
    stripZ r (ncMonomial w c) =
      match stripZWord r w with
      | none => 0
      | some u => ncMonomial u c := by
  have hsub : (ncMonomial w c).coeff.support <= ({FreeMonoid.ofList w} : Finset _) := by
    intro u hu
    rw [Finsupp.mem_support_iff] at hu
    rw [Finset.mem_singleton]
    by_cases heq : u = FreeMonoid.ofList w
    . exact heq
    . exfalso; apply hu
      have hne : Ne (FreeMonoid.ofList w) u := Ne.symm heq
      change (MonoidAlgebra.single (FreeMonoid.ofList w) c).coeff u = 0
      simp [MonoidAlgebra.coeff_single, hne]
  rw [stripZ_eq_sum_of_subset r hsub, Finset.sum_singleton]
  have hval : (ncMonomial w c).coeff (FreeMonoid.ofList w) = c := by
    change ncCoeff w (ncMonomial w c) = c; simp
  rw [hval]; rfl

/-- `stripZ r (zComb fs) = fs r`: stripping `z_r` recovers the `r`-th polynomial cleanly. -/
theorem stripZ_zComb {F : Type*} [CommSemiring F] {n m : Nat}
    (fs : Fin m -> NCPoly F n) (r : Fin m) :
    stripZ r (zComb fs) = fs r := by
  unfold zComb
  rw [stripZ_sum, Finset.sum_eq_single r]
  . conv_lhs => rw [ncPoly_eq_sum_support (fs r)]
    conv_rhs => rw [ncPoly_eq_sum_support (fs r)]
    rw [map_sum, Finset.mul_sum, stripZ_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [embedX_ncMonomial, ncVar, ncMonomial_mul_ncMonomial, one_mul, stripZ_ncMonomial]
    simp only [List.cons_append, List.nil_append, stripZWord, ite_true, projXWord_map_castAdd]
  . intro s _ hsr
    conv_lhs => rw [ncPoly_eq_sum_support (fs s)]
    rw [map_sum, Finset.mul_sum, stripZ_sum]
    apply Finset.sum_eq_zero
    intro w _
    rw [embedX_ncMonomial, ncVar, ncMonomial_mul_ncMonomial, one_mul, stripZ_ncMonomial]
    have hne : Ne (Fin.natAdd n s) (Fin.natAdd n r) := by
      intro heq
      apply hsr
      apply Fin.ext
      have := congrArg Fin.val heq
      simp only [Fin.val_natAdd] at this
      omega
    simp [stripZWord, hne]
  . intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- **Prefix-Stripping Multiplicativity Lemma:**
For any `Z`-free polynomial `C : NCPoly F n` with zero constant term (`ncCoeff [] C = 0`) and
arbitrary multipliers `U, V : NCPoly F (n + m)`, stripping `z_r` satisfies
`stripZ r (U * embedX C * V) = stripZ r U * C * projXPoly V`. -/
theorem stripZ_mul_embedX_mul {F : Type*} [CommSemiring F] {n m : Nat}
    (r : Fin m) (U V : NCPoly F (n + m)) {C : NCPoly F n} (hC0 : ncCoeff [] C = 0) :
    stripZ r (U * embedX (m := m) C * V) = stripZ r U * C * projXPoly V := by
  conv_lhs => rw [ncPoly_eq_sum_support U, ncPoly_eq_sum_support C, ncPoly_eq_sum_support V]
  conv_rhs => rw [ncPoly_eq_sum_support U, ncPoly_eq_sum_support C]
  rw [map_sum, Finset.sum_mul, Finset.sum_mul, stripZ_sum, stripZ_sum, Finset.sum_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro wu _
  rw [Finset.mul_sum (s := C.coeff.support), Finset.sum_mul, stripZ_sum,
    Finset.mul_sum (s := C.coeff.support), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro wc hwc
  unfold projXPoly
  rw [Finset.mul_sum, stripZ_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro wv _
  rw [embedX_ncMonomial, ncMonomial_mul_ncMonomial, ncMonomial_mul_ncMonomial,
    stripZ_ncMonomial, stripZ_ncMonomial]
  have hwc_ne : Ne (FreeMonoid.toList wc) [] := by
    intro hnil
    have hmem := Finsupp.mem_support_iff.mp hwc
    apply hmem
    change ncCoeff (FreeMonoid.toList wc) C = 0
    rw [hnil, hC0]
  cases hu : FreeMonoid.toList wu with
  | nil =>
      cases hcl : FreeMonoid.toList wc with
      | nil => exact False.elim (hwc_ne hcl)
      | cons c0 ct =>
          have hne : Ne (Fin.castAdd m c0) (Fin.natAdd n r) := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
            omega
          simp [stripZWord, hne]
  | cons a rest =>
      simp only [List.cons_append, stripZWord]
      by_cases har : a = Fin.natAdd n r
      . simp only [har, ite_true, projXWord_append, projXWord_map_castAdd]
        cases hpr : projXWord rest with
        | none => simp
        | some u' =>
            cases hpv : projXWord (FreeMonoid.toList wv) with
            | none => simp
            | some v' =>
                simp only [ncMonomial_mul_ncMonomial, List.append_assoc]
      . simp [har]

/-- **Lemma 2 (Witness Version - `Z`-Elimination with `3 * k` Commutators):**
If `zComb fs` lies in an ideal of `k` commutators in `NCPoly F (n + m)`, then every `fs r` lies in
a common ideal of `3 * k` commutators in `NCPoly F n`. -/
theorem lemma2_witness_zComb {F : Type*} [CommRing F] {n m k : Nat}
    (fs : Fin m -> NCPoly F n) (hw : HasCommWitness k (zComb fs)) :
    HasFamilyCommWitness (3 * k) fs := by
  cases hw with
  | intro g hg =>
      cases hg with
      | intro h hh =>
          have hgrp := (inTwoSidedIdeal_fin_iff (fun i => ncComm (g i) (h i)) (zComb fs)).mp hh
          cases hgrp with
          | intro terms hterms =>
              let uv0 (i : Fin k) : List (Prod (NCPoly F (n + m)) (NCPoly F (n + m))) :=
                (terms i).map (fun uv => (zPart n 0 uv.1, zPart n 0 uv.2))
              let sumVU (i : Fin k) : NCPoly F (n + m) :=
                ((uv0 i).map (fun uv => uv.2 * uv.1)).sum
              have hsumVU_noZ : forall i : Fin k, NoZVar n (sumVU i) := by
                intro i
                apply noZVar_list_sum
                intro x hx
                rw [List.mem_map] at hx
                cases hx with
                | intro uv huv =>
                    rw [<- huv.2]
                    have hmem := huv.1
                    rw [List.mem_map] at hmem
                    cases hmem with
                    | intro orig horig =>
                        rw [<- horig.2]
                        exact noZVar_mul (zPart_zero_noZVar orig.2) (zPart_zero_noZVar orig.1)
              let G_noZ : Fin (3 * k) -> NCPoly F n := fun idx =>
                let i : Fin k := Fin.mk (idx.val / 3) (by
                  have := idx.isLt; omega)
                match idx.val % 3 with
                | 0 => projXPoly (zPart n 0 (g i))
                | 1 => projXPoly (zPart n 0 (h i))
                | _ => projXPoly (zPart n 0 (g i))
              let H_noZ : Fin (3 * k) -> NCPoly F n := fun idx =>
                let i : Fin k := Fin.mk (idx.val / 3) (by
                  have := idx.isLt; omega)
                match idx.val % 3 with
                | 0 => projXPoly (zPart n 0 (h i))
                | 1 => projXPoly (sumVU i)
                | _ => projXPoly (sumVU i)
              have hzComb_in : InTwoSidedIdeal
                  (fun idx : Fin (3 * k) => embedX (m := m) (ncComm (G_noZ idx) (H_noZ idx)))
                  (zComb fs) := by
                rw [<- angleBracket_zComb fs, hterms, angleBracket_sum]
                apply inTwoSidedIdeal_sum
                intro i _
                let idx0 : Fin (3 * k) := Fin.mk (3 * i.val) (by have := i.isLt; omega)
                let idx1 : Fin (3 * k) := Fin.mk (3 * i.val + 1) (by have := i.isLt; omega)
                let idx2 : Fin (3 * k) := Fin.mk (3 * i.val + 2) (by have := i.isLt; omega)
                have hgen0 : embedX (m := m) (ncComm (G_noZ idx0) (H_noZ idx0)) =
                    ncComm (zPart n 0 (g i)) (zPart n 0 (h i)) := by
                  rw [embedX_ncComm]
                  have hd : (3 * i.val) / 3 = i.val := by omega
                  have hm : (3 * i.val) % 3 = 0 := by omega
                  dsimp only [G_noZ, H_noZ, idx0]
                  simp only [hm]
                  have hfi : Fin.mk ((3 * i.val) / 3) (by have := i.isLt; omega) = i := Fin.ext hd
                  rw [hfi, embedX_projXPoly_of_noZVar (zPart_zero_noZVar _),
                    embedX_projXPoly_of_noZVar (zPart_zero_noZVar _)]
                have hgen1 : embedX (m := m) (ncComm (G_noZ idx1) (H_noZ idx1)) =
                    ncComm (zPart n 0 (h i)) (sumVU i) := by
                  rw [embedX_ncComm]
                  have hd : (3 * i.val + 1) / 3 = i.val := by omega
                  have hm : (3 * i.val + 1) % 3 = 1 := by omega
                  dsimp only [G_noZ, H_noZ, idx1]
                  simp only [hm]
                  have hfi : Fin.mk ((3 * i.val + 1) / 3) (by have := i.isLt; omega) = i := Fin.ext hd
                  rw [hfi, embedX_projXPoly_of_noZVar (zPart_zero_noZVar _),
                    embedX_projXPoly_of_noZVar (hsumVU_noZ i)]
                have hgen2 : embedX (m := m) (ncComm (G_noZ idx2) (H_noZ idx2)) =
                    ncComm (zPart n 0 (g i)) (sumVU i) := by
                  rw [embedX_ncComm]
                  have hd : (3 * i.val + 2) / 3 = i.val := by omega
                  have hm : (3 * i.val + 2) % 3 = 2 := by omega
                  dsimp only [G_noZ, H_noZ, idx2]
                  simp only [hm]
                  have hfi : Fin.mk ((3 * i.val + 2) / 3) (by have := i.isLt; omega) = i := Fin.ext hd
                  rw [hfi, embedX_projXPoly_of_noZVar (zPart_zero_noZVar _),
                    embedX_projXPoly_of_noZVar (hsumVU_noZ i)]
                have hsplit_list :
                    angleBracket (((terms i).map (fun uv => uv.1 * ncComm (g i) (h i) * uv.2)).sum) =
                    angleBracket (((terms i).map
                      (fun uv => uv.1 * ncComm (zPart n 0 (g i)) (zPart n 0 (h i)) * uv.2)).sum) +
                    angleBracket (((uv0 i).map
                      (fun uv => uv.1 * ncComm (zPart n 1 (g i)) (zPart n 0 (h i)) * uv.2)).sum) +
                    angleBracket (((uv0 i).map
                      (fun uv => uv.1 * ncComm (zPart n 0 (g i)) (zPart n 1 (h i)) * uv.2)).sum) := by
                  dsimp only [uv0]
                  generalize terms i = L
                  induction L with
                  | nil => simp
                  | cons uv rest ihL =>
                      simp only [List.map_cons, List.sum_cons, angleBracket_add]
                      rw [ihL]
                      have h1 : angleBracket (uv.1 * ncComm (g i) (h i) * uv.2) =
                          angleBracket (uv.1 * ncComm (zPart n 0 (g i)) (zPart n 0 (h i)) * uv.2) +
                          angleBracket (zPart n 0 uv.1 * ncComm (zPart n 1 (g i)) (zPart n 0 (h i)) *
                            zPart n 0 uv.2) +
                          angleBracket (zPart n 0 uv.1 * ncComm (zPart n 0 (g i)) (zPart n 1 (h i)) *
                            zPart n 0 uv.2) := by
                        rw [<- angleBracket_zPart_one, zPart_one_mul_ncComm_mul,
                          angleBracket_add, angleBracket_add, angleBracket_zPart_one]
                      rw [h1]
                      abel
                rw [hsplit_list]
                have huv0_noZ : forall uv, Membership.mem (uv0 i) uv -> NoZVar n uv.1 /\ NoZVar n uv.2 := by
                  intro uv huv
                  rw [List.mem_map] at huv
                  cases huv with
                  | intro orig horig =>
                      rw [<- horig.2]
                      exact And.intro (zPart_zero_noZVar orig.1) (zPart_zero_noZVar orig.2)
                apply inTwoSidedIdeal_add
                . apply inTwoSidedIdeal_add
                  . -- First sum: in `I([g^(0), h^(0)])` via Eq. (2).
                    rw [angleBracket_list_sum]
                    apply inTwoSidedIdeal_list_sum
                    intro x hx
                    rw [List.mem_map] at hx
                    cases hx with
                    | intro y hy =>
                        rw [<- hy.2]
                        have hym := hy.1
                        rw [List.mem_map] at hym
                        cases hym with
                        | intro uv huv =>
                            rw [<- huv.2]
                            have h2 := angleBracket_mem_ideal_noZ
                              (zPart_zero_noZVar (g i)) (zPart_zero_noZVar (h i)) uv.1 uv.2
                            refine inTwoSidedIdeal_trans (fun _ => ?_) h2
                            rw [<- hgen0]
                            exact inTwoSidedIdeal_gen _ idx0
                  . -- Second sum: in `I([h^(0), sumVU i])` via repaired Eq. (3).
                    have h3 := angleBracket_sum_zDegOne_mem_ideal
                      (zPart_one_isZDegOne (g i)) (zPart_zero_noZVar (h i)) (uv0 i) huv0_noZ
                    refine inTwoSidedIdeal_trans (fun _ => ?_) h3
                    rw [<- hgen1]
                    exact inTwoSidedIdeal_gen _ idx1
                . -- Third sum: swap commutator sign to put `h^(1)` on the left, then apply Eq. (3).
                  have hswap :
                      angleBracket (((uv0 i).map
                        (fun uv => uv.1 * ncComm (zPart n 0 (g i)) (zPart n 1 (h i)) * uv.2)).sum) =
                      -angleBracket (((uv0 i).map
                        (fun uv => uv.1 * ncComm (zPart n 1 (h i)) (zPart n 0 (g i)) * uv.2)).sum) := by
                    rw [<- angleBracket_neg]
                    congr 1
                    generalize uv0 i = L
                    induction L with
                    | nil => simp
                    | cons uv rest ihL =>
                        simp only [List.map_cons, List.sum_cons, neg_add, ihL]
                        rw [ncComm_anticomm (zPart n 0 (g i)), mul_neg, neg_mul]
                  rw [hswap]
                  apply inTwoSidedIdeal_neg
                  have h3 := angleBracket_sum_zDegOne_mem_ideal
                    (zPart_one_isZDegOne (h i)) (zPart_zero_noZVar (g i)) (uv0 i) huv0_noZ
                  refine inTwoSidedIdeal_trans (fun _ => ?_) h3
                  rw [<- hgen2]
                  exact inTwoSidedIdeal_gen _ idx2
              refine Exists.intro G_noZ (Exists.intro H_noZ ?_)
              intro r
              cases hzComb_in with
              | intro rterms hrterms =>
                  have hstrip := congrArg (stripZ r) hrterms
                  rw [stripZ_zComb, stripZ_list_sum] at hstrip
                  rw [hstrip]
                  apply inTwoSidedIdeal_list_sum
                  intro x hx
                  rw [List.mem_map] at hx
                  cases hx with
                  | intro y hy =>
                      rw [<- hy.2]
                      have hym := hy.1
                      rw [List.mem_map] at hym
                      cases hym with
                      | intro t ht =>
                          rw [<- ht.2]
                          have hc0 : ncCoeff [] (ncComm (G_noZ t.1) (H_noZ t.1)) = 0 := by
                            have hz := congrArg (ncCoeff [])
                              (homogPart_zero_ncComm (G_noZ t.1) (H_noZ t.1))
                            rw [ncCoeff_homogPart, ncCoeff_zero] at hz
                            simpa using hz
                          rw [stripZ_mul_embedX_mul r t.2.1 t.2.2 hc0]
                          exact inTwoSidedIdeal_mul_right _
                            (inTwoSidedIdeal_mul_left _ (inTwoSidedIdeal_gen _ t.1))

/-- **Lemma 2 (Hrubes 2011, Section 2):**
For every commutative ring `F` and family `fs : Fin m -> NCPoly F n` vanishing under
abelianization, `Q(f_1, ..., f_m) <= 3 * Q(sum_r z_r * f_r)`. -/
theorem lemma2_zComb_lower_bound {F : Type*} [CommRing F] {n m : Nat}
    (fs : Fin m -> NCPoly F n) (hfs : forall r : Fin m, ncToMvPoly (fs r) = 0) :
    commComplexityFamily fs <= 3 * commComplexity (zComb fs) := by
  have hmv : ncToMvPoly (zComb fs) = 0 := by
    unfold zComb
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro r _
    rw [map_mul, ncToMvPoly_embedX, hfs r, map_zero, mul_zero]
  have hw_ex : exists k, HasCommWitness k (zComb fs) :=
    Exists.intro ((n + m).choose 2) (hasCommWitness_choose_two hmv)
  have hw := commComplexity_spec hw_ex
  exact commComplexityFamily_le_of_witness (lemma2_witness_zComb fs hw)

end Lemma2

/-! ## Section 4: Main Theorem 3 (`Q(f) = Omega(n^2)`) -/

section Theorem3

/-- `embedX` preserves homogeneity of any degree `d`. -/
theorem embedX_isHomog {F : Type*} [CommSemiring F] {n m d : Nat}
    {f : NCPoly F n} (hf : IsHomogNCPoly d f) :
    IsHomogNCPoly d (embedX (m := m) f) := by
  conv_rhs => rw [ncPoly_eq_sum_support f]
  rw [map_sum]
  apply isHomogNCPoly_sum
  intro w hw
  rw [embedX_ncMonomial]
  have hlen : (FreeMonoid.toList w).length = d := hf _ (Finsupp.mem_support_iff.mp hw)
  have hml : ((FreeMonoid.toList w).map (Fin.castAdd m)).length = d := by
    rw [List.length_map, hlen]
  rw [<- hml]
  exact isHomogNCPoly_ncMonomial _ _

/-- `zComb fs` is homogeneous of degree `d + 1` whenever every `fs r` is homogeneous of degree `d`. -/
theorem zComb_isHomog {F : Type*} [CommSemiring F] {n m d : Nat}
    {fs : Fin m -> NCPoly F n} (hfs : forall r : Fin m, IsHomogNCPoly d (fs r)) :
    IsHomogNCPoly (d + 1) (zComb fs) := by
  unfold zComb
  apply isHomogNCPoly_sum
  intro r _
  have h1 : IsHomogNCPoly 1 (ncVar F (Fin.natAdd n r)) := isHomogNCPoly_ncMonomial _ _
  have h2 : IsHomogNCPoly d (embedX (m := m) (fs r)) := embedX_isHomog (hfs r)
  intro w hw
  rw [ncCoeff_mul] at hw
  by_cases hlen : w.length = d + 1
  . exact hlen
  . exfalso
    apply hw
    apply Finset.sum_eq_zero
    intro k _
    by_cases ha : ncCoeff (w.take k.val) (ncVar F (Fin.natAdd n r)) = 0
    . simp [ha]
    . by_cases hb : ncCoeff (w.drop k.val) (embedX (m := m) (fs r)) = 0
      . simp [hb]
      . exfalso
        have hl1 := h1 _ ha
        have hl2 := h2 _ hb
        have htot : w.length = (w.take k.val).length + (w.drop k.val).length := by
          rw [<- List.length_append, List.take_append_drop]
        omega

/-- `zComb fs` preserves `{0, 1, -1}` coefficients. -/
theorem zComb_hasZeroOneNegOne {F : Type*} [CommRing F] {n m : Nat}
    {fs : Fin m -> NCPoly F n} (hfs : forall r : Fin m, HasZeroOneNegOneCoeffs (fs r)) :
    HasZeroOneNegOneCoeffs (zComb fs) := by
  intro w
  cases w with
  | nil =>
      left
      unfold zComb
      rw [ncCoeff_sum]
      apply Finset.sum_eq_zero
      intro r _
      rw [ncCoeff_mul]
      apply Finset.sum_eq_zero
      intro k _
      have hk : k.val = 0 := by have := k.isLt; simp only [List.length_nil] at this; omega
      rw [hk]
      simp
  | cons a rest =>
      by_cases ha : n <= a.val
      . let r0 : Fin m := Fin.mk (a.val - n) (by have := a.isLt; omega)
        have har0 : a = Fin.natAdd n r0 := by
          apply Fin.ext; simp only [Fin.val_natAdd, r0]; omega
        by_cases hrest : zDegWord n rest = 0
        . cases (projXWord_isSome_iff rest).mpr hrest with
          | intro u hu =>
              have hcoeff : ncCoeff (a :: rest) (zComb fs) = ncCoeff u (fs r0) := by
                have hst := congrArg (ncCoeff u) (stripZ_zComb fs r0)
                rw [<- hst]
                unfold stripZ
                rw [ncCoeff_sum]
                have hproj_eq : forall (bs : List (Fin (n + m))) (u' : List (Fin n)),
                    projXWord bs = some u' -> bs = u'.map (Fin.castAdd m) := by
                  intro bs
                  induction bs with
                  | nil =>
                      intro u' h
                      simp only [projXWord] at h
                      have heq := Option.some.inj h
                      rw [<- heq]
                      rfl
                  | cons c cs ihc =>
                      intro u' h
                      simp only [projXWord] at h
                      by_cases hc : c.val < n
                      . simp only [hc, dite_true] at h
                        cases hcs : projXWord cs with
                        | none => simp [hcs] at h
                        | some t =>
                            rw [hcs] at h
                            have heqt := Option.some.inj h
                            rw [<- heqt, List.map_cons, ihc t hcs]
                            rfl
                      . simp [hc] at h
                by_cases hmem : Membership.mem (zComb fs).coeff.support (FreeMonoid.ofList (a :: rest))
                . rw [Finset.sum_eq_single (FreeMonoid.ofList (a :: rest))]
                  . simp only [FreeMonoid.toList_ofList, stripZWord, har0, ite_true, hu.1,
                      ncCoeff_ncMonomial, ite_true]
                    rfl
                  . intro v _ hvne
                    cases hv : stripZWord r0 (FreeMonoid.toList v) with
                    | none => simp
                    | some u' =>
                        rw [ncCoeff_ncMonomial]
                        have hne : Ne u' u := by
                          intro heq
                          subst heq
                          apply hvne
                          cases hvl : FreeMonoid.toList v with
                          | nil => simp [hvl, stripZWord] at hv
                          | cons b bs =>
                              rw [hvl] at hv
                              simp only [stripZWord] at hv
                              by_cases hb : b = Fin.natAdd n r0
                              . simp only [hb, ite_true] at hv
                                have hbs := hproj_eq bs u' hv
                                have hvl_eq : FreeMonoid.toList v = a :: rest := by
                                  rw [hvl, hb, <- har0, hu.2, hbs]
                                exact FreeMonoid.toList.injective hvl_eq
                              . simp [hb] at hv
                        simp [hne]
                  . intro hn; exact False.elim (hn hmem)
                . have hzero : ncCoeff (a :: rest) (zComb fs) = 0 := by
                    rw [Finsupp.notMem_support_iff] at hmem; exact hmem
                  rw [hzero]
                  symm
                  apply Finset.sum_eq_zero
                  intro v hv
                  cases hst_v : stripZWord r0 (FreeMonoid.toList v) with
                  | none => simp
                  | some u' =>
                      rw [ncCoeff_ncMonomial]
                      have hne : Ne u' u := by
                        intro heq
                        subst heq
                        apply hmem
                        have hvl_eq : FreeMonoid.toList v = a :: rest := by
                          cases hvl : FreeMonoid.toList v with
                          | nil => simp [hvl, stripZWord] at hst_v
                          | cons b bs =>
                              rw [hvl] at hst_v
                              simp only [stripZWord] at hst_v
                              by_cases hb : b = Fin.natAdd n r0
                              . simp only [hb, ite_true] at hst_v
                                have hbs := hproj_eq bs u' hst_v
                                rw [hb, <- har0, hbs, <- hu.2]
                              . simp [hb] at hst_v
                        have heqv : v = FreeMonoid.ofList (a :: rest) :=
                          FreeMonoid.toList.injective hvl_eq
                        rw [<- heqv]
                        exact hv
                      simp [hne]
              rw [hcoeff]
              exact hfs r0 u
        . left
          unfold zComb
          rw [ncCoeff_sum]
          apply Finset.sum_eq_zero
          intro r _
          rw [ncCoeff_mul]
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k.val = 1
          . rw [hk]
            simp only [List.drop_succ_cons, List.drop_zero]
            have hz2 : ncCoeff rest (embedX (m := m) (fs r)) = 0 := by
              conv_lhs => rw [ncPoly_eq_sum_support (fs r)]
              rw [map_sum, ncCoeff_sum]
              apply Finset.sum_eq_zero
              intro w _
              rw [embedX_ncMonomial, ncCoeff_ncMonomial]
              have hne : Ne ((FreeMonoid.toList w).map (Fin.castAdd m)) rest := by
                intro heq
                apply hrest
                rw [<- heq]
                exact zDegWord_map_castAdd _
              simp [hne]
            rw [hz2, mul_zero]
          . have htake : Ne ((a :: rest).take k.val) [Fin.natAdd n r] := by
              intro heq
              have hlen := congrArg List.length heq
              have hkle : k.val <= (a :: rest).length := Nat.lt_succ_iff.mp k.isLt
              rw [List.length_take, Nat.min_eq_left hkle] at hlen
              simp only [List.length_cons, List.length_nil] at hlen
              omega
            rw [ncCoeff_ncVar]
            simp [htake]
      . left
        unfold zComb
        rw [ncCoeff_sum]
        apply Finset.sum_eq_zero
        intro r _
        rw [ncCoeff_mul]
        apply Finset.sum_eq_zero
        intro k _
        have htake : Ne ((a :: rest).take k.val) [Fin.natAdd n r] := by
          intro heq
          cases kval : k.val with
          | zero => simp [kval] at heq
          | succ j =>
              rw [kval] at heq
              have hae : a = Fin.natAdd n r := (List.cons.inj heq).1
              have hv := congrArg Fin.val hae
              simp only [Fin.val_natAdd] at hv
              omega
        rw [ncCoeff_ncVar]
        simp [htake]

/-- **Theorem 3 (Hrubes 2011, Section 2 - `2 * n` Variables, Over Every Field `F`, `0`-BB):**
For every field `F` and every `n >= 2`, there exists a homogeneous degree-`3` polynomial
`f : NCPoly F (2 * n)` with coefficients in `{0, 1, -1}` and `ncToMvPoly f = 0` such that
`n * (n - 1) < 144 * commComplexity f` (hence `commComplexity f >= n * (n - 1) / 144 + 1` and
`commComplexity f >= n * (n - 1) / 144`). -/
theorem theorem3_quadratic_commComplexity {F : Type*} [Field F] {n : Nat} (hn : 2 <= n) :
    exists f : NCPoly F (n + n),
      IsHomogNCPoly 3 f /\
      ncToMvPoly f = 0 /\
      HasZeroOneNegOneCoeffs f /\
      n * (n - 1) < 144 * commComplexity f /\
      n * (n - 1) / 144 + 1 <= commComplexity f /\
      n * (n - 1) / 144 <= commComplexity f := by
  cases lemma1_quadratic_family_lower_bound (F := F) hn with
  | intro fs hfs =>
      let f : NCPoly F (n + n) := zComb fs
      have hhom : IsHomogNCPoly 3 f := zComb_isHomog hfs.1
      have hmv : ncToMvPoly f = 0 := by
        unfold f zComb
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro r _
        rw [map_mul, ncToMvPoly_embedX, hfs.2.1 r, map_zero, mul_zero]
      have hcoeff : HasZeroOneNegOneCoeffs f := zComb_hasZeroOneNegOne hfs.2.2.1
      have hlem2 : commComplexityFamily fs <= 3 * commComplexity f :=
        lemma2_zComb_lower_bound fs hfs.2.1
      have hstrict : n * (n - 1) < 144 * commComplexity f := by
        have h1 := hfs.2.2.2.1
        omega
      have hge1 : n * (n - 1) / 144 + 1 <= commComplexity f := by omega
      have hge0 : n * (n - 1) / 144 <= commComplexity f := by omega
      exact Exists.intro f
        (And.intro hhom (And.intro hmv (And.intro hcoeff
          (And.intro hstrict (And.intro hge1 hge0)))))

/-- Variable-reindexing homomorphism along any injective map `phi : Fin a -> Fin b`. -/
noncomputable def mapVarsInj {F : Type*} [CommSemiring F] {a b : Nat}
    (phi : Fin a -> Fin b) : AlgHom F (NCPoly F a) (NCPoly F b) :=
  MonoidAlgebra.lift F (NCPoly F b) (FreeMonoid (Fin a))
    (FreeMonoid.lift (fun i : Fin a => ncVar F (phi i)))

/-- `mapVarsInj` on a monomial. -/
theorem mapVarsInj_ncMonomial {F : Type*} [CommSemiring F] {a b : Nat}
    (phi : Fin a -> Fin b) (w : List (Fin a)) (c : F) :
    mapVarsInj phi (ncMonomial w c) = ncMonomial (w.map phi) c := by
  unfold mapVarsInj ncMonomial
  rw [MonoidAlgebra.lift_single]
  have hprod :
      FreeMonoid.lift (fun i : Fin a => ncVar F (phi i)) (FreeMonoid.ofList w) =
        ncMonomial (w.map phi) (1 : F) := by
    induction w with
    | nil =>
        have h1 : FreeMonoid.ofList ([] : List (Fin a)) = 1 := rfl
        rw [h1, map_one, List.map_nil]
        exact ncConst_one.symm
    | cons x t ih =>
        have hof : FreeMonoid.ofList (x :: t) = FreeMonoid.of x * FreeMonoid.ofList t := rfl
        rw [hof, map_mul, FreeMonoid.lift_eval_of, ih, List.map_cons, ncVar,
          ncMonomial_mul_ncMonomial, one_mul]
        rfl
  rw [hprod]
  change ncScale c (ncMonomial (w.map phi) 1) = ncMonomial (w.map phi) c
  rw [ncScale_ncMonomial, mul_one]

/-- Left-inverse algebra retraction for an injective variable embedding `Fin a -> Fin b`. -/
noncomputable def retractVars {F : Type*} [CommSemiring F] {a b : Nat}
    (psi : Fin b -> Option (Fin a)) : AlgHom F (NCPoly F b) (NCPoly F a) :=
  MonoidAlgebra.lift F (NCPoly F a) (FreeMonoid (Fin b))
    (FreeMonoid.lift (fun j : Fin b =>
      match psi j with
      | none => 0
      | some i => ncVar F i))

/-- Retracting a padded embedding `Fin.castLE hle` recovers every polynomial identically. -/
theorem retract_embedLE {F : Type*} [CommSemiring F] {a b : Nat} (hle : a <= b)
    (f : NCPoly F a) :
    retractVars (fun j : Fin b => if h : j.val < a then some (Fin.mk j.val h) else none)
      (mapVarsInj (Fin.castLE hle) f) = f := by
  conv_lhs => rw [ncPoly_eq_sum_support f]
  conv_rhs => rw [ncPoly_eq_sum_support f]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [mapVarsInj_ncMonomial]
  unfold retractVars ncMonomial
  rw [MonoidAlgebra.lift_single]
  have hprod :
      FreeMonoid.lift (fun j : Fin b =>
          match (if h : j.val < a then some (Fin.mk j.val h) else none) with
          | none => (0 : NCPoly F a)
          | some i => ncVar F i)
        (FreeMonoid.ofList ((FreeMonoid.toList w).map (Fin.castLE hle))) =
      ncMonomial (FreeMonoid.toList w) (1 : F) := by
    generalize FreeMonoid.toList w = l
    induction l with
    | nil =>
        have h1 : FreeMonoid.ofList ([] : List (Fin b)) = 1 := rfl
        rw [List.map_nil, h1, map_one]
        exact ncConst_one.symm
    | cons x t ih =>
        have hof : FreeMonoid.ofList (Fin.castLE hle x :: t.map (Fin.castLE hle)) =
            FreeMonoid.of (Fin.castLE hle x) * FreeMonoid.ofList (t.map (Fin.castLE hle)) := rfl
        rw [List.map_cons, hof, map_mul, FreeMonoid.lift_eval_of, ih]
        simp only [Fin.val_castLE, x.isLt, dite_true]
        rw [ncVar, ncMonomial_mul_ncMonomial, one_mul]
        rfl
  rw [hprod]
  change ncScale (f.coeff w) (ncMonomial (FreeMonoid.toList w) 1) =
    ncMonomial (FreeMonoid.toList w) (f.coeff w)
  rw [ncScale_ncMonomial, mul_one]

/-- Padding variables preserves commutative complexity (`commComplexity (embed f) = commComplexity f`). -/
theorem commComplexity_embedLE {F : Type*} [CommRing F] {a b : Nat} (hle : a <= b)
    (f : NCPoly F a) :
    commComplexity (mapVarsInj (Fin.castLE hle) f) = commComplexity f := by
  let emb := mapVarsInj (F := F) (Fin.castLE hle)
  let ret := retractVars (F := F) (fun j : Fin b => if h : j.val < a then some (Fin.mk j.val h) else none)
  have hset : {k : Nat | HasCommWitness k (emb f)} = {k : Nat | HasCommWitness k f} := by
    ext k
    constructor
    . intro hk
      cases hk with
      | intro g hg =>
          cases hg with
          | intro h hh =>
              refine Exists.intro (fun i => ret (g i)) (Exists.intro (fun i => ret (h i)) ?_)
              cases hh with
              | intro terms hterms =>
                  refine Exists.intro (terms.map (fun t => (t.1, (ret t.2.1, ret t.2.2)))) ?_
                  have hret := congrArg ret hterms
                  rw [retract_embedLE hle f] at hret
                  rw [hret, List.map_map]
                  clear hret hterms
                  induction terms with
                  | nil => simp
                  | cons t ts ih =>
                      simp only [List.map_cons, List.sum_cons, Function.comp_apply, map_add,
                        map_mul]
                      rw [ih]
                      simp only [ncComm, map_sub, map_mul]
    . intro hk
      cases hk with
      | intro g hg =>
          cases hg with
          | intro h hh =>
              refine Exists.intro (fun i => emb (g i)) (Exists.intro (fun i => emb (h i)) ?_)
              cases hh with
              | intro terms hterms =>
                  refine Exists.intro (terms.map (fun t => (t.1, (emb t.2.1, emb t.2.2)))) ?_
                  have hemb := congrArg emb hterms
                  rw [hemb, List.map_map]
                  clear hemb hterms
                  induction terms with
                  | nil => simp
                  | cons t ts ih =>
                      simp only [List.map_cons, List.sum_cons, Function.comp_apply, map_add,
                        map_mul]
                      rw [ih]
                      simp only [ncComm, map_sub, map_mul]
  unfold commComplexity
  rw [hset]

/-- **Theorem 3 (`N`-Variable Formulation for All `N >= 4`):**
For every field `F` and every total variable count `N >= 4`, letting `n = N / 2 >= 2`, there
exists a homogeneous degree-`3` polynomial `f : NCPoly F N` with `{0, 1, -1}` coefficients and
`ncToMvPoly f = 0` satisfying `(N / 2) * (N / 2 - 1) < 144 * commComplexity f`. -/
theorem theorem3_quadratic_commComplexity_all_N {F : Type*} [Field F] {N : Nat} (hN : 4 <= N) :
    exists f : NCPoly F N,
      IsHomogNCPoly 3 f /\
      ncToMvPoly f = 0 /\
      HasZeroOneNegOneCoeffs f /\
      (N / 2) * (N / 2 - 1) < 144 * commComplexity f := by
  let n : Nat := N / 2
  have hn : 2 <= n := by dsimp only [n]; omega
  have hle : n + n <= N := by dsimp only [n]; omega
  cases theorem3_quadratic_commComplexity (F := F) hn with
  | intro f0 hf0 =>
      let f : NCPoly F N := mapVarsInj (Fin.castLE hle) f0
      have hhom : IsHomogNCPoly 3 f := by
        dsimp only [f]
        conv_rhs => rw [ncPoly_eq_sum_support f0]
        rw [map_sum]
        apply isHomogNCPoly_sum
        intro w hw
        rw [mapVarsInj_ncMonomial]
        have hlen : (FreeMonoid.toList w).length = 3 := hf0.1 _ (Finsupp.mem_support_iff.mp hw)
        have hml : ((FreeMonoid.toList w).map (Fin.castLE hle)).length = 3 := by
          rw [List.length_map, hlen]
        rw [<- hml]
        exact isHomogNCPoly_ncMonomial _ _
      have hmv : ncToMvPoly f = 0 := by
        have hcomm : ncToMvPoly f = MvPolynomial.rename (Fin.castLE hle) (ncToMvPoly f0) := by
          dsimp only [f]
          conv_lhs => rw [ncPoly_eq_sum_support f0]
          conv_rhs => rw [ncPoly_eq_sum_support f0]
          rw [map_sum, map_sum, map_sum, map_sum]
          apply Finset.sum_congr rfl
          intro w _
          rw [mapVarsInj_ncMonomial, ncToMvPoly_ncMonomial, ncToMvPoly_ncMonomial, map_mul,
            MvPolynomial.rename_C]
          congr 1
          generalize FreeMonoid.toList w = l
          induction l with
          | nil => simp
          | cons a t ih =>
              simp only [List.map_cons, List.prod_cons, map_mul, MvPolynomial.rename_X, ih]
        rw [hcomm, hf0.2.1, map_zero]
      have hcoeff : HasZeroOneNegOneCoeffs f := by
        intro w
        by_cases hall : forall a, Membership.mem w a -> a.val < n + n
        . have hwmap : exists u : List (Fin (n + n)), w = u.map (Fin.castLE hle) := by
            induction w with
            | nil => exact Exists.intro [] rfl
            | cons a rest ih =>
                have ha : a.val < n + n := hall a (List.mem_cons_self ..)
                cases ih (fun x hx => hall x (List.mem_cons_of_mem a hx)) with
                | intro t ht =>
                    refine Exists.intro (Fin.mk a.val ha :: t) ?_
                    rw [List.map_cons, <- ht]
                    rfl
          cases hwmap with
          | intro u hu =>
              have hceq : ncCoeff w f = ncCoeff u f0 := by
                dsimp only [f]
                conv_lhs => rw [ncPoly_eq_sum_support f0]
                rw [map_sum, ncCoeff_sum]
                by_cases hmem : Membership.mem f0.coeff.support (FreeMonoid.ofList u)
                . rw [Finset.sum_eq_single (FreeMonoid.ofList u)]
                  . rw [mapVarsInj_ncMonomial, ncCoeff_ncMonomial, hu]
                    simp [ncCoeff]
                  . intro v _ hvne
                    rw [mapVarsInj_ncMonomial, ncCoeff_ncMonomial]
                    have hne : Ne ((FreeMonoid.toList v).map (Fin.castLE hle)) w := by
                      intro heq
                      rw [hu] at heq
                      have hinj : Function.Injective (Fin.castLE hle) := Fin.castLE_injective hle
                      have hveq : FreeMonoid.toList v = u := List.map_injective_iff.mpr hinj heq
                      exact hvne (FreeMonoid.toList.injective hveq)
                    simp [hne]
                  . intro hn'; exact False.elim (hn' hmem)
                . have hzero : ncCoeff u f0 = 0 := by
                    rw [Finsupp.notMem_support_iff] at hmem; exact hmem
                  rw [hzero]
                  apply Finset.sum_eq_zero
                  intro v hv
                  rw [mapVarsInj_ncMonomial, ncCoeff_ncMonomial]
                  have hne : Ne ((FreeMonoid.toList v).map (Fin.castLE hle)) w := by
                    intro heq
                    rw [hu] at heq
                    have hinj : Function.Injective (Fin.castLE hle) := Fin.castLE_injective hle
                    have hveq : FreeMonoid.toList v = u := List.map_injective_iff.mpr hinj heq
                    apply hmem
                    rw [<- FreeMonoid.toList.injective hveq]
                    exact hv
                  simp [hne]
              rw [hceq]
              exact hf0.2.2.1 u
        . left
          dsimp only [f]
          conv_lhs => rw [ncPoly_eq_sum_support f0]
          rw [map_sum, ncCoeff_sum]
          apply Finset.sum_eq_zero
          intro v _
          rw [mapVarsInj_ncMonomial, ncCoeff_ncMonomial]
          have hne : Ne ((FreeMonoid.toList v).map (Fin.castLE hle)) w := by
            intro heq
            apply hall
            intro a ha
            rw [<- heq, List.mem_map] at ha
            cases ha with
            | intro x hx =>
                rw [<- hx.2]
                exact x.isLt
          simp [hne]
      have hq : commComplexity f = commComplexity f0 := commComplexity_embedLE hle f0
      refine Exists.intro f (And.intro hhom (And.intro hmv (And.intro hcoeff ?_)))
      rw [hq]
      exact hf0.2.2.2.1

end Theorem3

end PNP.Hrubes11QuadraticCommComplexityTheorem
