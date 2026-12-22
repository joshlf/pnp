/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import PNP.JansenQS10OABPCore
import PNP.JansenQS10OABPRankAndDecomp
import PNP.JansenQS10HierarchyAndOrderLB
import PNP.JansenQS10OddIntervalLB

/-!
# Exponential Permanent and Determinant Lower Bounds for Ordered ABPs (`Theorem 4`)

This module completes the Section 6.1 formalization of Maurice Jansen, Youming Qiao, and Jayalal
Sarma M.N., *"Bounding the Width of Ordered Algebraic Branching Programs"* (FSTTCS 2010, LIPIcs
Vol. 8, pp. 296-307; full version arXiv:1002.1496v1), continuing `PNP.JansenQS10OddIntervalLB`
with completely self-contained (zero external black-box assumptions) exponential lower bounds for
both the permanent and the determinant over every field `F`, including characteristic `2`:

1. **Exact `2R-2B` Submatrix Lemma (`exists_2r2b_2x2`):**
   - Proves that every Boolean coloring of a subgrid `R x C` (`|R| >= 2`, `|C| >= 2`) with at least
     `2` Red and `2` Blue entries contains a `2 x 2` submatrix with exact counts `2` Red and `2`
     Blue, together with the sharpness counterexample at `|Red| <= 1`
     (`not_exists_2r2b_of_single_red`).
2. **Greedy Disjoint Extraction (`greedy_2r2b_disjoint`):**
   - Extracts `floor(n / 8)` (and `max 1 (n / 8)` for `n >= 2`) row- and column-disjoint `2R-2B`
     blocks across the midpoint cut `(n * n) / 2` of any variable ordering `pi` on `Fin (n * n)`.
3. **Unified Permanent and Determinant Specialization (`theorem4_perm_and_det_oabp_lb`):**
   - Specializes `permPoly F n` and `detPoly F n` via an explicit 2-branch single-variable-per-side
     block gadget (`block2R2BAssign`) into a `k`-fold Kronecker unit matrix over every commutative
     ring `F` (`partialDerivMat_block2R2B_isUnit`), yielding unconditional `2 ^ (n / 8)` size and
     read lower bounds for both permanent and determinant over every field `F` including
     characteristic `2` (**Theorem 4**).
-/

set_option autoImplicit false

namespace PNP.JansenQS10OddIntervalAndPermDetLB

open PNP.JansenQS10OABPCore

/-! ## Section 3: Exact `2R-2B` Submatrix Lemma and Permanent/Determinant Lower Bounds (`Theorem 4`) -/

section PermDetLowerBounds

open PNP.JansenQS10HierarchyAndOrderLB

/-- Flattening `(r, c) : Fin n x Fin n` into a variable index `r * n + c : Fin (n * n)`. -/
def matVar (n : Nat) (r c : Fin n) : Fin (n * n) :=
  Fin.mk (r.val * n + c.val) (by
    have h1 : (r.val + 1) * n <= n * n := Nat.mul_le_mul_right n r.isLt
    have h2 : r.val * n + n = (r.val + 1) * n := by ring
    have hc : c.val < n := c.isLt
    omega)

/-- `matVar n` is injective in `(r, c)`. -/
theorem matVar_inj {n : Nat} {r1 r2 c1 c2 : Fin n}
    (h : matVar n r1 c1 = matVar n r2 c2) : r1 = r2 /\ c1 = c2 := by
  have hv : r1.val * n + c1.val = r2.val * n + c2.val := congrArg Fin.val h
  have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) r1.isLt
  have hr : r1.val = r2.val := by
    have h1 := congrArg (fun x => x / n) hv
    rw [Nat.mul_comm r1.val n, Nat.mul_comm r2.val n, Nat.mul_add_div hnpos, Nat.mul_add_div hnpos,
      Nat.div_eq_of_lt c1.isLt, Nat.div_eq_of_lt c2.isLt, Nat.add_zero, Nat.add_zero] at h1
    exact h1
  exact And.intro (Fin.ext hr) (Fin.ext (by rw [hr] at hv; omega))

/-- Equivalence between `Prod (Fin n) (Fin n)` and `Fin (n * n)` via `matVar`. -/
def matVarEquiv (n : Nat) : Equiv (Prod (Fin n) (Fin n)) (Fin (n * n)) where
  toFun p := matVar n p.1 p.2
  invFun k :=
    have hnpos : 0 < n := by
      by_cases h0 : n = 0
      . subst h0; exact False.elim (Nat.not_lt_zero _ k.isLt)
      . omega
    Prod.mk (Fin.mk (k.val / n) (Nat.div_lt_of_lt_mul k.isLt))
      (Fin.mk (k.val % n) (Nat.mod_lt _ hnpos))
  left_inv p := by
    have hnpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt
    apply Prod.ext
    . apply Fin.ext; dsimp only [matVar]
      rw [Nat.mul_comm p.1.val n, Nat.mul_add_div hnpos, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    . apply Fin.ext; dsimp only [matVar]
      rw [Nat.mul_comm p.1.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    apply Fin.ext; dsimp only [matVar]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod k.val n

/-- Generalized signed permanent polynomial `sum_sigma C (sgn sigma) * prod_r X (matVar n r (sigma r))`. -/
noncomputable def signedPermPoly (F : Type*) [CommRing F] (n : Nat)
    (sgn : Equiv.Perm (Fin n) -> F) : MvPolynomial (Fin (n * n)) F :=
  Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin n))) (fun sigma =>
    MvPolynomial.C (sgn sigma) *
      Finset.prod (Finset.univ : Finset (Fin n)) (fun r => MvPolynomial.X (matVar n r (sigma r))))

/-- Permanent polynomial `perm_n` of an `n x n` matrix of variables. -/
noncomputable def permPoly (F : Type*) [CommRing F] (n : Nat) : MvPolynomial (Fin (n * n)) F :=
  signedPermPoly F n (fun _ => 1)

/-- Determinant polynomial `det_n` of an `n x n` matrix of variables. -/
noncomputable def detPoly (F : Type*) [CommRing F] (n : Nat) : MvPolynomial (Fin (n * n)) F :=
  signedPermPoly F n (fun sigma => ((Equiv.Perm.sign sigma : Int) : F))

/-- Number of `true` (`Red`) cells inside a `2 x 2` block `(r0, r1) x (c0, c1)`. -/
def blockRedCount {n : Nat} (col : Fin n -> Fin n -> Bool) (r0 r1 c0 c1 : Fin n) : Nat :=
  (if col r0 c0 then 1 else 0) + (if col r0 c1 then 1 else 0) +
    (if col r1 c0 then 1 else 0) + (if col r1 c1 then 1 else 0)

/-- Exact `2R-2B` predicate on a `2 x 2` submatrix `(r0, r1) x (c0, c1)`. -/
def Is2R2B {n : Nat} (col : Fin n -> Fin n -> Bool) (r0 r1 c0 c1 : Fin n) : Prop :=
  Ne r0 r1 /\ Ne c0 c1 /\ blockRedCount col r0 r1 c0 c1 = 2

/-- Color-inversion symmetry of `Is2R2B`. -/
theorem is2R2B_not {n : Nat} {col : Fin n -> Fin n -> Bool} {r0 r1 c0 c1 : Fin n}
    (h : Is2R2B (fun r c => !(col r c)) r0 r1 c0 c1) : Is2R2B col r0 r1 c0 c1 := by
  refine And.intro h.1 (And.intro h.2.1 ?_)
  have haux : forall a b c d : Bool,
      (if !a then 1 else 0) + (if !b then 1 else 0) +
        (if !c then 1 else 0) + (if !d then 1 else 0) = 2 ->
      (if a then 1 else 0) + (if b then 1 else 0) +
        (if c then 1 else 0) + (if d then 1 else 0) = 2 := by
    intro a b c d; cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact haux (col r0 c0) (col r0 c1) (col r1 c0) (col r1 c1) h.2.2

/-- Helper for Case 2b of `exists_2r2b_2x2`: when row `r1` has `(c1 = true, c2 = false)`, every
other row in `R` has `(true, true)` on `{c1, c2}`, and `R x C` contains at least `2` `false` cells,
a `2R-2B` `2 x 2` submatrix exists in `R x C`. -/
theorem exists_2r2b_mono_other_true {n : Nat} (col : Fin n -> Fin n -> Bool)
    (R C : Finset (Fin n)) (hR : 2 <= R.card)
    (hB : 2 <= ((R.product C).filter (fun p => col p.1 p.2 = false)).card)
    (r1 c1 c2 : Fin n) (hr1 : Membership.mem R r1)
    (hc1 : Membership.mem C c1) (hc2 : Membership.mem C c2) (_hc12 : Ne c1 c2)
    (h11 : col r1 c1 = true) (h12 : col r1 c2 = false)
    (hother : forall r, Membership.mem R r -> Ne r r1 -> col r c1 = true /\ col r c2 = true) :
    exists r0 r1' c0 c1', Membership.mem R r0 /\ Membership.mem R r1' /\
      Membership.mem C c0 /\ Membership.mem C c1' /\ Is2R2B col r0 r1' c0 c1' := by
  have hex_r2 : exists r2, Membership.mem R r2 /\ Ne r2 r1 := by
    have hcard : 0 < (R.erase r1).card := by rw [Finset.card_erase_of_mem hr1]; omega
    cases Finset.card_pos.mp hcard with | intro r2 hr2 =>
      exact Exists.intro r2 (And.intro (Finset.mem_erase.mp hr2).2 (Finset.mem_erase.mp hr2).1)
  have hex_b : exists p : Prod (Fin n) (Fin n),
      Membership.mem ((R.product C).filter (fun q => col q.1 q.2 = false)) p /\ Ne p (Prod.mk r1 c2) := by
    have hmem1 : Membership.mem ((R.product C).filter (fun q => col q.1 q.2 = false)) (Prod.mk r1 c2) :=
      Finset.mem_filter.mpr (And.intro (Finset.mem_product.mpr (And.intro hr1 hc2)) h12)
    have hpos : 0 < (((R.product C).filter (fun q => col q.1 q.2 = false)).erase (Prod.mk r1 c2)).card := by
      rw [Finset.card_erase_of_mem hmem1]; omega
    cases Finset.card_pos.mp hpos with | intro p hp =>
      exact Exists.intro p (And.intro (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
  cases hex_b with | intro p hp =>
  have hpRC := Finset.mem_product.mp (Finset.mem_filter.mp hp.1).1
  have hpF : col p.1 p.2 = false := (Finset.mem_filter.mp hp.1).2
  have hc3_ne1 : Ne p.2 c1 := by
    intro heq
    by_cases hr : p.1 = r1
    . rw [hr, heq, h11] at hpF; exact Bool.noConfusion hpF
    . rw [heq, (hother p.1 hpRC.1 hr).1] at hpF; exact Bool.noConfusion hpF
  have hc3_ne2 : Ne p.2 c2 := by
    intro heq
    by_cases hr : p.1 = r1
    . exact hp.2 (Prod.ext hr heq)
    . rw [heq, (hother p.1 hpRC.1 hr).2] at hpF; exact Bool.noConfusion hpF
  by_cases hr : p.1 = r1
  . rw [hr] at hpF
    cases hex_r2 with | intro r2 hr2 =>
    cases h23 : col r2 p.2
    . exact Exists.intro r1 (Exists.intro r2 (Exists.intro c1 (Exists.intro p.2
        (And.intro hr1 (And.intro hr2.1 (And.intro hc1 (And.intro hpRC.2
          (And.intro (fun h => hr2.2 h.symm) (And.intro (fun h => hc3_ne1 h.symm)
            (by unfold blockRedCount; rw [h11, hpF, (hother r2 hr2.1 hr2.2).1, h23]; rfl))))))))))
    . exact Exists.intro r1 (Exists.intro r2 (Exists.intro c2 (Exists.intro p.2
        (And.intro hr1 (And.intro hr2.1 (And.intro hc2 (And.intro hpRC.2
          (And.intro (fun h => hr2.2 h.symm) (And.intro (fun h => hc3_ne2 h.symm)
            (by unfold blockRedCount; rw [h12, hpF, (hother r2 hr2.1 hr2.2).2, h23]; rfl))))))))))
  . cases h13 : col r1 p.2
    . exact Exists.intro r1 (Exists.intro p.1 (Exists.intro c1 (Exists.intro p.2
        (And.intro hr1 (And.intro hpRC.1 (And.intro hc1 (And.intro hpRC.2
          (And.intro (fun h => hr h.symm) (And.intro (fun h => hc3_ne1 h.symm)
            (by unfold blockRedCount; rw [h11, h13, (hother p.1 hpRC.1 hr).1, hpF]; rfl))))))))))
    . exact Exists.intro r1 (Exists.intro p.1 (Exists.intro c2 (Exists.intro p.2
        (And.intro hr1 (And.intro hpRC.1 (And.intro hc2 (And.intro hpRC.2
          (And.intro (fun h => hr h.symm) (And.intro (fun h => hc3_ne2 h.symm)
            (by unfold blockRedCount; rw [h12, h13, (hother p.1 hpRC.1 hr).2, hpF]; rfl))))))))))

/-- Exact `2R-2B` `2 x 2` Submatrix Lemma: on any subgrid `R x C` with `|R| >= 2`, `|C| >= 2`,
at least `2` `true` (Red) cells, and at least `2` `false` (Blue) cells, there exists a `2 x 2`
submatrix in `R x C` with exactly `2` Red and `2` Blue entries. -/
theorem exists_2r2b_2x2 {n : Nat} (col : Fin n -> Fin n -> Bool) (R C : Finset (Fin n))
    (hR : 2 <= R.card) (hC : 2 <= C.card)
    (hRed : 2 <= ((R.product C).filter (fun p => col p.1 p.2 = true)).card)
    (hBlue : 2 <= ((R.product C).filter (fun p => col p.1 p.2 = false)).card) :
    exists r0 r1 c0 c1, Membership.mem R r0 /\ Membership.mem R r1 /\
      Membership.mem C c0 /\ Membership.mem C c1 /\ Is2R2B col r0 r1 c0 c1 := by
  by_cases hmono : forall r, Membership.mem R r -> forall c1 c2,
      Membership.mem C c1 -> Membership.mem C c2 -> col r c1 = col r c2
  . cases Finset.card_pos.mp (by omega : 0 < ((R.product C).filter (fun p => col p.1 p.2 = true)).card) with
    | intro pR hpR =>
    cases Finset.card_pos.mp (by omega : 0 < ((R.product C).filter (fun p => col p.1 p.2 = false)).card) with
    | intro pB hpB =>
    have hpR1 := Finset.mem_product.mp (Finset.mem_filter.mp hpR).1
    have hpR2 := (Finset.mem_filter.mp hpR).2
    have hpB1 := Finset.mem_product.mp (Finset.mem_filter.mp hpB).1
    have hpB2 := (Finset.mem_filter.mp hpB).2
    cases Finset.card_pos.mp (by omega : 0 < C.card) with | intro c1 hc1 =>
    have hc2pos : 0 < (C.erase c1).card := by rw [Finset.card_erase_of_mem hc1]; omega
    cases Finset.card_pos.mp hc2pos with | intro c2 hc2 =>
    have hc2m := Finset.mem_erase.mp hc2
    have hrne : Ne pR.1 pB.1 := by
      intro heq
      have h1 := hmono pR.1 hpR1.1 pR.2 pB.2 hpR1.2 hpB1.2
      rw [hpR2] at h1; rw [heq, hpB2] at h1; exact Bool.noConfusion h1
    refine Exists.intro pR.1 (Exists.intro pB.1 (Exists.intro c1 (Exists.intro c2
      (And.intro hpR1.1 (And.intro hpB1.1 (And.intro hc1 (And.intro hc2m.2
        (And.intro hrne (And.intro (fun h => hc2m.1 h.symm) ?_)))))))))
    unfold blockRedCount
    rw [hmono pR.1 hpR1.1 c1 pR.2 hc1 hpR1.2, hmono pR.1 hpR1.1 c2 pR.2 hc2m.2 hpR1.2,
      hmono pB.1 hpB1.1 c1 pB.2 hc1 hpB1.2, hmono pB.1 hpB1.1 c2 pB.2 hc2m.2 hpB1.2, hpR2, hpB2]
    rfl
  . have hnon : exists r1 c1 c2, Membership.mem R r1 /\ Membership.mem C c1 /\ Membership.mem C c2 /\
        col r1 c1 = true /\ col r1 c2 = false := by
      cases Classical.not_forall.mp hmono with | intro r1 hr1 =>
      cases Classical.not_imp.mp hr1 with | intro hr1m h1 =>
      cases Classical.not_forall.mp h1 with | intro ca h2 =>
      cases Classical.not_forall.mp h2 with | intro cb h3 =>
      cases Classical.not_imp.mp h3 with | intro hcam h4 =>
      cases Classical.not_imp.mp h4 with | intro hcbm hne =>
      cases ha : col r1 ca <;> cases hb : col r1 cb
      . exact False.elim (hne (by rw [ha, hb]))
      . exact Exists.intro r1 (Exists.intro cb (Exists.intro ca
          (And.intro hr1m (And.intro hcbm (And.intro hcam (And.intro hb ha))))))
      . exact Exists.intro r1 (Exists.intro ca (Exists.intro cb
          (And.intro hr1m (And.intro hcam (And.intro hcbm (And.intro ha hb))))))
      . exact False.elim (hne (by rw [ha, hb]))
    cases hnon with | intro r1 h1 => cases h1 with | intro c1 h2 => cases h2 with | intro c2 h3 =>
    have hc12 : Ne c1 c2 := fun h => by have a := h3.2.2.2.1; rw [h, h3.2.2.2.2] at a; exact Bool.noConfusion a
    by_cases hmix : exists r2, Membership.mem R r2 /\ Ne r2 r1 /\ Ne (col r2 c1) (col r2 c2)
    . cases hmix with | intro r2 hr2 =>
      refine Exists.intro r1 (Exists.intro r2 (Exists.intro c1 (Exists.intro c2
        (And.intro h3.1 (And.intro hr2.1 (And.intro h3.2.1 (And.intro h3.2.2.1
          (And.intro (fun h => hr2.2.1 h.symm) (And.intro hc12 ?_)))))))))
      unfold blockRedCount; rw [h3.2.2.2.1, h3.2.2.2.2]
      cases ha : col r2 c1 <;> cases hb : col r2 c2
      . exact False.elim (hr2.2.2 (by rw [ha, hb]))
      . rfl
      . rfl
      . exact False.elim (hr2.2.2 (by rw [ha, hb]))
    . have hall_eq : forall r2, Membership.mem R r2 -> Ne r2 r1 -> col r2 c1 = col r2 c2 := fun r2 hm hne =>
        Classical.byContradiction (fun h => hmix (Exists.intro r2 (And.intro hm (And.intro hne h))))
      by_cases hboth : (exists r2, Membership.mem R r2 /\ Ne r2 r1 /\ col r2 c1 = true) /\
          (exists r3, Membership.mem R r3 /\ Ne r3 r1 /\ col r3 c1 = false)
      . cases hboth.1 with | intro r2 hr2 => cases hboth.2 with | intro r3 hr3 =>
        have hr23 : Ne r2 r3 := fun h => by
          have a := hr2.2.2; rw [h, hr3.2.2] at a; exact Bool.noConfusion a
        refine Exists.intro r2 (Exists.intro r3 (Exists.intro c1 (Exists.intro c2
          (And.intro hr2.1 (And.intro hr3.1 (And.intro h3.2.1 (And.intro h3.2.2.1
            (And.intro hr23 (And.intro hc12 ?_)))))))))
        unfold blockRedCount
        rw [<- hall_eq r2 hr2.1 hr2.2.1, <- hall_eq r3 hr3.1 hr3.2.1, hr2.2.2, hr3.2.2]; rfl
      . by_cases hallT : forall r2, Membership.mem R r2 -> Ne r2 r1 -> col r2 c1 = true
        . exact exists_2r2b_mono_other_true col R C hR hBlue r1 c1 c2 h3.1 h3.2.1 h3.2.2.1 hc12
            h3.2.2.2.1 h3.2.2.2.2
            (fun r hm hne => And.intro (hallT r hm hne) (by rw [<- hall_eq r hm hne, hallT r hm hne]))
        . have hallF : forall r2, Membership.mem R r2 -> Ne r2 r1 -> col r2 c1 = false := by
            have hexF : exists r3, Membership.mem R r3 /\ Ne r3 r1 /\ col r3 c1 = false := by
              cases Classical.not_forall.mp hallT with | intro r3 hr3 =>
              cases Classical.not_imp.mp hr3 with | intro hm h1 =>
              cases Classical.not_imp.mp h1 with | intro hne hnt =>
              cases hc : col r3 c1
              . exact Exists.intro r3 (And.intro hm (And.intro hne hc))
              . exact False.elim (hnt hc)
            intro r2 hm hne
            cases hc : col r2 c1
            . rfl
            . exact False.elim (hboth (And.intro (Exists.intro r2 (And.intro hm (And.intro hne hc))) hexF))
          have hBlue' : 2 <= ((R.product C).filter (fun p => (!(col p.1 p.2)) = false)).card := by
            have heq : (R.product C).filter (fun p => (!(col p.1 p.2)) = false) =
                (R.product C).filter (fun p => col p.1 p.2 = true) := by
              ext p; simp only [Finset.mem_filter]; cases col p.1 p.2 <;> simp
            rw [heq]; exact hRed
          cases exists_2r2b_mono_other_true (fun r c => !(col r c)) R C hR hBlue' r1 c2 c1 h3.1
              h3.2.2.1 h3.2.1 (fun h => hc12 h.symm) (by simp [h3.2.2.2.2]) (by simp [h3.2.2.2.1])
              (fun r hm hne => And.intro (by rw [<- hall_eq r hm hne, hallF r hm hne]; rfl)
                (by rw [hallF r hm hne]; rfl)) with
          | intro r0 ha => cases ha with | intro r1' hb =>
              cases hb with | intro c0 hc => cases hc with | intro c1' hd =>
            exact Exists.intro r0 (Exists.intro r1' (Exists.intro c0 (Exists.intro c1'
              (And.intro hd.1 (And.intro hd.2.1 (And.intro hd.2.2.1 (And.intro hd.2.2.2.1 (is2R2B_not hd.2.2.2.2))))))))

/-- Sharpness witness for `exists_2r2b_2x2`: if at most `1` cell is Red, no `2R-2B` `2 x 2` block
exists. -/
theorem not_exists_2r2b_of_single_red {n : Nat} (col : Fin n -> Fin n -> Bool)
    (h1 : ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = true)).card <= 1) :
    Not (exists r0 r1 c0 c1, Is2R2B col r0 r1 c0 c1) := by
  intro hex
  cases hex with | intro r0 h1' => cases h1' with | intro r1 h2' => cases h2' with | intro c0 h3' =>
  cases h3' with | intro c1 hblk =>
  let S : Finset (Prod (Fin n) (Fin n)) := {Prod.mk r0 c0, Prod.mk r0 c1, Prod.mk r1 c0, Prod.mk r1 c1}
  have hsub : S.filter (fun p => col p.1 p.2 = true) <=
      (Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = true) :=
    fun p hp => Finset.mem_filter.mpr (And.intro (Finset.mem_univ p) (Finset.mem_filter.mp hp).2)
  have hcard : (S.filter (fun p => col p.1 p.2 = true)).card = blockRedCount col r0 r1 c0 c1 := by
    have h01 : Ne (Prod.mk r0 c0) (Prod.mk r0 c1) := fun h => hblk.2.1 (congrArg Prod.snd h)
    have h02 : Ne (Prod.mk r0 c0) (Prod.mk r1 c0) := fun h => hblk.1 (congrArg Prod.fst h)
    have h03 : Ne (Prod.mk r0 c0) (Prod.mk r1 c1) := fun h => hblk.1 (congrArg Prod.fst h)
    have h12 : Ne (Prod.mk r0 c1) (Prod.mk r1 c0) := fun h => hblk.1 (congrArg Prod.fst h)
    have h13 : Ne (Prod.mk r0 c1) (Prod.mk r1 c1) := fun h => hblk.1 (congrArg Prod.fst h)
    have h23 : Ne (Prod.mk r1 c0) (Prod.mk r1 c1) := fun h => hblk.2.1 (congrArg Prod.snd h)
    rw [Finset.card_filter]
    dsimp only [S]
    rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
    unfold blockRedCount
    cases col r0 c0 <;> cases col r0 c1 <;> cases col r1 c0 <;> cases col r1 c1 <;> decide
  have hle := Finset.card_le_card hsub
  rw [hcard, hblk.2.2] at hle
  omega

/-- Family of `k` row- and column-disjoint `2R-2B` `2 x 2` blocks inside an `n x n` grid. -/
structure Block2R2B (n : Nat) (col : Fin n -> Fin n -> Bool) (k : Nat) : Type where
  row0 : Fin k -> Fin n
  row1 : Fin k -> Fin n
  col0 : Fin k -> Fin n
  col1 : Fin k -> Fin n
  row0_inj : Function.Injective row0
  row1_inj : Function.Injective row1
  row_disj : forall i j : Fin k, Ne (row0 i) (row1 j)
  col0_inj : Function.Injective col0
  col1_inj : Function.Injective col1
  col_disj : forall i j : Fin k, Ne (col0 i) (col1 j)
  is_2r2b : forall i : Fin k, Is2R2B col (row0 i) (row1 i) (col0 i) (col1 i)

/-- Greedy extraction of `k` row- and column-disjoint `2R-2B` blocks whenever `2 * k <= n` and
both color classes contain at least `4 * (k - 1) * n + 2` entries. -/
theorem greedy_2r2b_of_counts {n : Nat} (col : Fin n -> Fin n -> Bool) (k : Nat)
    (hk : k = 0 \/ (2 * k <= n /\
      4 * (k - 1) * n + 2 <=
        ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = true)).card /\
      4 * (k - 1) * n + 2 <=
        ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = false)).card)) :
    Nonempty (Block2R2B n col k) := by
  induction k with
  | zero =>
      exact Nonempty.intro
        { row0 := Fin.elim0, row1 := Fin.elim0, col0 := Fin.elim0, col1 := Fin.elim0,
          row0_inj := fun a => Fin.elim0 a, row1_inj := fun a => Fin.elim0 a,
          row_disj := fun a => Fin.elim0 a, col0_inj := fun a => Fin.elim0 a,
          col1_inj := fun a => Fin.elim0 a, col_disj := fun a => Fin.elim0 a,
          is_2r2b := fun a => Fin.elim0 a }
  | succ k ih =>
      have hk' : 2 * (k + 1) <= n /\
          4 * k * n + 2 <=
            ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = true)).card /\
          4 * k * n + 2 <=
            ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = false)).card := by
        cases hk with
        | inl h0 => exact False.elim (Nat.succ_ne_zero k h0)
        | inr h => simpa using h
      have hih_arg : k = 0 \/ (2 * k <= n /\
          4 * (k - 1) * n + 2 <=
            ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = true)).card /\
          4 * (k - 1) * n + 2 <=
            ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = false)).card) := by
        by_cases hz : k = 0
        . exact Or.inl hz
        . right
          have hle : 4 * (k - 1) * n <= 4 * k * n :=
            Nat.mul_le_mul_right n (Nat.mul_le_mul_left 4 (Nat.sub_le k 1))
          exact And.intro (by omega) (And.intro (by omega) (by omega))
      cases ih hih_arg with | intro B =>
      let usedR : Finset (Fin n) := Union.union (Finset.univ.image B.row0) (Finset.univ.image B.row1)
      let usedC : Finset (Fin n) := Union.union (Finset.univ.image B.col0) (Finset.univ.image B.col1)
      let remR : Finset (Fin n) := Finset.univ.filter (fun r => Not (Membership.mem usedR r))
      let remC : Finset (Fin n) := Finset.univ.filter (fun c => Not (Membership.mem usedC c))
      have husedR : usedR.card <= 2 * k := by
        calc usedR.card <= (Finset.univ.image B.row0).card + (Finset.univ.image B.row1).card := Finset.card_union_le _ _
          _ <= (Finset.univ : Finset (Fin k)).card + (Finset.univ : Finset (Fin k)).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * k := by simp [Fintype.card_fin]; omega
      have husedC : usedC.card <= 2 * k := by
        calc usedC.card <= (Finset.univ.image B.col0).card + (Finset.univ.image B.col1).card := Finset.card_union_le _ _
          _ <= (Finset.univ : Finset (Fin k)).card + (Finset.univ : Finset (Fin k)).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * k := by simp [Fintype.card_fin]; omega
      have hremR : 2 <= remR.card := by
        have htot : remR.card + usedR.card = n := by
          have hd : Disjoint remR usedR := Finset.disjoint_left.mpr (fun r hr => (Finset.mem_filter.mp hr).2)
          have hu : Union.union remR usedR = Finset.univ := by
            ext r; simp only [remR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [<- Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        omega
      have hremC : 2 <= remC.card := by
        have htot : remC.card + usedC.card = n := by
          have hd : Disjoint remC usedC := Finset.disjoint_left.mpr (fun c hc => (Finset.mem_filter.mp hc).2)
          have hu : Union.union remC usedC = Finset.univ := by
            ext c; simp only [remC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
          rw [<- Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
        omega
      have hrem_color : forall b : Bool,
          ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = b)).card <=
            ((remR.product remC).filter (fun p => col p.1 p.2 = b)).card + 4 * k * n := by
        intro b
        let dead : Finset (Prod (Fin n) (Fin n)) :=
          Union.union (usedR.product Finset.univ) (Finset.univ.product usedC)
        have hsub : (Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = b) <=
            Union.union ((remR.product remC).filter (fun p => col p.1 p.2 = b)) dead := by
          intro p hp
          have hpb := (Finset.mem_filter.mp hp).2
          by_cases h1 : Membership.mem usedR p.1
          . exact Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_product.mpr (And.intro h1 (Finset.mem_univ _))))
          . by_cases h2 : Membership.mem usedC p.2
            . exact Finset.mem_union_right _
                (Finset.mem_union_right _ (Finset.mem_product.mpr (And.intro (Finset.mem_univ _) h2)))
            . exact Finset.mem_union_left _ (Finset.mem_filter.mpr (And.intro (Finset.mem_product.mpr
                (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) h1))
                  (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) h2)))) hpb))
        have hdead : dead.card <= 4 * k * n := by
          calc dead.card <= (usedR.product (Finset.univ : Finset (Fin n))).card +
                ((Finset.univ : Finset (Fin n)).product usedC).card := Finset.card_union_le _ _
            _ = usedR.card * n + n * usedC.card := by simp [Finset.card_product, Fintype.card_fin]
            _ <= (2 * k) * n + n * (2 * k) :=
                Nat.add_le_add (Nat.mul_le_mul_right n husedR) (Nat.mul_le_mul_left n husedC)
            _ = 4 * k * n := by ring
        calc ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = b)).card
            <= (Union.union ((remR.product remC).filter (fun p => col p.1 p.2 = b)) dead).card :=
              Finset.card_le_card hsub
          _ <= ((remR.product remC).filter (fun p => col p.1 p.2 = b)).card + dead.card := Finset.card_union_le _ _
          _ <= ((remR.product remC).filter (fun p => col p.1 p.2 = b)).card + 4 * k * n := Nat.add_le_add_left hdead _
      have hRed_rem : 2 <= ((remR.product remC).filter (fun p => col p.1 p.2 = true)).card := by
        have := hrem_color true; omega
      have hBlue_rem : 2 <= ((remR.product remC).filter (fun p => col p.1 p.2 = false)).card := by
        have := hrem_color false; omega
      cases exists_2r2b_2x2 col remR remC hremR hremC hRed_rem hBlue_rem with
      | intro r0 h1 => cases h1 with | intro r1 h2 => cases h2 with | intro c0 h3 => cases h3 with | intro c1 h4 =>
      have hr0_out : forall i : Fin k, Ne (B.row0 i) r0 /\ Ne (B.row1 i) r0 := fun i =>
        have hnot := (Finset.mem_filter.mp h4.1).2
        And.intro
          (fun h => hnot (Finset.mem_union_left _
            (Finset.mem_image.mpr (Exists.intro i (And.intro (Finset.mem_univ _) h)))))
          (fun h => hnot (Finset.mem_union_right _
            (Finset.mem_image.mpr (Exists.intro i (And.intro (Finset.mem_univ _) h)))))
      have hr1_out : forall i : Fin k, Ne (B.row0 i) r1 /\ Ne (B.row1 i) r1 := fun i =>
        have hnot := (Finset.mem_filter.mp h4.2.1).2
        And.intro
          (fun h => hnot (Finset.mem_union_left _
            (Finset.mem_image.mpr (Exists.intro i (And.intro (Finset.mem_univ _) h)))))
          (fun h => hnot (Finset.mem_union_right _
            (Finset.mem_image.mpr (Exists.intro i (And.intro (Finset.mem_univ _) h)))))
      have hc0_out : forall i : Fin k, Ne (B.col0 i) c0 /\ Ne (B.col1 i) c0 := fun i =>
        have hnot := (Finset.mem_filter.mp h4.2.2.1).2
        And.intro
          (fun h => hnot (Finset.mem_union_left _
            (Finset.mem_image.mpr (Exists.intro i (And.intro (Finset.mem_univ _) h)))))
          (fun h => hnot (Finset.mem_union_right _
            (Finset.mem_image.mpr (Exists.intro i (And.intro (Finset.mem_univ _) h)))))
      have hc1_out : forall i : Fin k, Ne (B.col0 i) c1 /\ Ne (B.col1 i) c1 := fun i =>
        have hnot := (Finset.mem_filter.mp h4.2.2.2.1).2
        And.intro
          (fun h => hnot (Finset.mem_union_left _
            (Finset.mem_image.mpr (Exists.intro i (And.intro (Finset.mem_univ _) h)))))
          (fun h => hnot (Finset.mem_union_right _
            (Finset.mem_image.mpr (Exists.intro i (And.intro (Finset.mem_univ _) h)))))
      exact Nonempty.intro
        { row0 := Fin.snoc B.row0 r0, row1 := Fin.snoc B.row1 r1,
          col0 := Fin.snoc B.col0 c0, col1 := Fin.snoc B.col1 c1,
          row0_inj := fun a b h => Fin.lastCases
            (Fin.lastCases (fun _ => rfl) (fun j h' => False.elim ((hr0_out j).1
              (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using h'.symm))) b)
            (fun i => Fin.lastCases (fun h' => False.elim ((hr0_out i).1
              (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using h')))
              (fun j h' => congrArg Fin.castSucc (B.row0_inj (by simpa [Fin.snoc_castSucc] using h'))) b) a h,
          row1_inj := fun a b h => Fin.lastCases
            (Fin.lastCases (fun _ => rfl) (fun j h' => False.elim ((hr1_out j).2
              (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using h'.symm))) b)
            (fun i => Fin.lastCases (fun h' => False.elim ((hr1_out i).2
              (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using h')))
              (fun j h' => congrArg Fin.castSucc (B.row1_inj (by simpa [Fin.snoc_castSucc] using h'))) b) a h,
          row_disj := fun a b h => Fin.lastCases
            (Fin.lastCases (fun h' => h4.2.2.2.2.1 (by simpa [Fin.snoc_last] using h'))
              (fun j h' => (hr0_out j).2 (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using h'.symm)) b)
            (fun i => Fin.lastCases (fun h' => (hr1_out i).1 (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using h'))
              (fun j h' => B.row_disj i j (by simpa [Fin.snoc_castSucc] using h')) b) a h,
          col0_inj := fun a b h => Fin.lastCases
            (Fin.lastCases (fun _ => rfl) (fun j h' => False.elim ((hc0_out j).1
              (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using h'.symm))) b)
            (fun i => Fin.lastCases (fun h' => False.elim ((hc0_out i).1
              (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using h')))
              (fun j h' => congrArg Fin.castSucc (B.col0_inj (by simpa [Fin.snoc_castSucc] using h'))) b) a h,
          col1_inj := fun a b h => Fin.lastCases
            (Fin.lastCases (fun _ => rfl) (fun j h' => False.elim ((hc1_out j).2
              (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using h'.symm))) b)
            (fun i => Fin.lastCases (fun h' => False.elim ((hc1_out i).2
              (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using h')))
              (fun j h' => congrArg Fin.castSucc (B.col1_inj (by simpa [Fin.snoc_castSucc] using h'))) b) a h,
          col_disj := fun a b h => Fin.lastCases
            (Fin.lastCases (fun h' => h4.2.2.2.2.2.1 (by simpa [Fin.snoc_last] using h'))
              (fun j h' => (hc0_out j).2 (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using h'.symm)) b)
            (fun i => Fin.lastCases (fun h' => (hc1_out i).1 (by simpa [Fin.snoc_last, Fin.snoc_castSucc] using h'))
              (fun j h' => B.col_disj i j (by simpa [Fin.snoc_castSucc] using h')) b) a h,
          is_2r2b := fun a => Fin.lastCases (by simpa [Fin.snoc_last] using h4.2.2.2.2)
            (fun i => by simpa [Fin.snoc_castSucc] using B.is_2r2b i) a }

/-- Greedy extraction for any variable ordering `pi` on `Fin (n * n)` split at the midpoint cut
`(n * n) / 2`: yields `k = n / 8` disjoint `2R-2B` blocks for all `n`, and `max 1 (n / 8)` for
`n >= 2`. -/
theorem greedy_2r2b_disjoint (n : Nat) (pi : Equiv.Perm (Fin (n * n))) (k : Nat)
    (hk : k = n / 8 \/ (2 <= n /\ k = max 1 (n / 8))) :
    let col : Fin n -> Fin n -> Bool := fun r c => decide ((pi (matVar n r c)).val < (n * n) / 2)
    Nonempty (Block2R2B n col k) := by
  intro col
  have hRed : ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = true)).card =
      (n * n) / 2 := by
    trans (Finset.univ : Finset (Fin ((n * n) / 2))).card
    . symm
      refine Finset.card_bij (fun a _ => (matVarEquiv n).symm (pi.symm (Fin.mk a.val (by omega)))) ?_ ?_ ?_
      . intro a _
        refine Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) ?_)
        have hmv : matVar n ((matVarEquiv n).symm (pi.symm (Fin.mk a.val (by omega)))).1
            ((matVarEquiv n).symm (pi.symm (Fin.mk a.val (by omega)))).2 =
            pi.symm (Fin.mk a.val (by omega)) := (matVarEquiv n).apply_symm_apply _
        simp only [col, hmv, Equiv.apply_symm_apply, decide_eq_true_eq]
        exact a.isLt
      . intro a1 _ a2 _ h
        have h1 := (matVarEquiv n).symm.injective h
        have h2 := pi.symm.injective h1
        have hv : a1.val = a2.val := congrArg (Fin.val : Fin (n * n) -> Nat) h2
        exact Fin.ext hv
      . intro p hp
        have hlt : (pi (matVar n p.1 p.2)).val < (n * n) / 2 := by
          simpa [col] using (Finset.mem_filter.mp hp).2
        refine Exists.intro (Fin.mk (pi (matVar n p.1 p.2)).val hlt) (Exists.intro (Finset.mem_univ _) ?_)
        have hpi : Fin.mk (pi (matVar n p.1 p.2)).val (by omega) = pi (matVar n p.1 p.2) := Fin.ext rfl
        rw [hpi, Equiv.symm_apply_apply]
        exact (matVarEquiv n).symm_apply_apply p
    . simp [Fintype.card_fin]
  have hBlue : (n * n) / 2 <=
      ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = false)).card := by
    have hsum : ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = true)).card +
        ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = false)).card = n * n := by
      rw [<- Finset.card_union_of_disjoint]
      . have hu : Union.union ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = true))
            ((Finset.univ : Finset (Prod (Fin n) (Fin n))).filter (fun p => col p.1 p.2 = false)) = Finset.univ := by
          ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; cases col p.1 p.2 <;> simp
        rw [hu, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      . exact Finset.disjoint_left.mpr (fun p h1 h2 => by
          have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
          rw [a] at b; exact Bool.noConfusion b)
    omega
  apply greedy_2r2b_of_counts col k
  have hcheck : k = 0 \/ (2 * k <= n /\ 4 * (k - 1) * n + 2 <= (n * n) / 2) := by
    cases hk with
    | inl hdiv =>
        by_cases hn8 : n < 8
        . left; rw [hdiv]; omega
        . right
          have hk8 : 8 * k <= n := by rw [hdiv]; omega
          have hkm : 8 * (k - 1) + 8 <= n := by rw [hdiv]; omega
          have hmul : 8 * (k - 1) * n + 8 * n <= n * n := by
            have := Nat.mul_le_mul_right n hkm
            have hdist : (8 * (k - 1) + 8) * n = 8 * (k - 1) * n + 8 * n := by ring
            omega
          have h2 : 8 * (k - 1) * n = 2 * (4 * (k - 1) * n) := by ring
          have h8n : 64 <= 8 * n := by omega
          exact And.intro (by omega) (by omega)
    | inr hmax =>
        right
        by_cases hn8 : n < 8
        . have hk1 : k = 1 := by rw [hmax.2]; omega
          rw [hk1]
          have hsq : 4 <= n * n := Nat.mul_le_mul hmax.1 hmax.1
          exact And.intro (by omega) (by omega)
        . have hkeq : k = n / 8 := by rw [hmax.2]; omega
          have hkm : 8 * (k - 1) + 8 <= n := by rw [hkeq]; omega
          have hmul : 8 * (k - 1) * n + 8 * n <= n * n := by
            have := Nat.mul_le_mul_right n hkm
            have hdist : (8 * (k - 1) + 8) * n = 8 * (k - 1) * n + 8 * n := by ring
            omega
          have h2 : 8 * (k - 1) * n = 2 * (4 * (k - 1) * n) := by ring
          have h8n : 64 <= 8 * n := by omega
          exact And.intro (by omega) (by omega)
  cases hcheck with
  | inl h0 => exact Or.inl h0
  | inr h => exact Or.inr (And.intro h.1 (And.intro (by omega) (by omega)))

/-- Base permutation `sigma0` sending `B.row0 i -> B.col0 i`, `B.row1 i -> B.col1 i`, and matching
residual rows to residual columns bijectively. -/
noncomputable def blockBasePerm {n k : Nat} {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k) :
    Equiv.Perm (Fin n) :=
  let usedR : Finset (Fin n) := Union.union (Finset.univ.image B.row0) (Finset.univ.image B.row1)
  let usedC : Finset (Fin n) := Union.union (Finset.univ.image B.col0) (Finset.univ.image B.col1)
  let remR : Finset (Fin n) := Finset.univ.filter (fun r => Not (Membership.mem usedR r))
  let remC : Finset (Fin n) := Finset.univ.filter (fun c => Not (Membership.mem usedC c))
  have hcardR : usedR.card = 2 * k := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun r h0 h1 => by
      cases Finset.mem_image.mp h0 with | intro i hi =>
      cases Finset.mem_image.mp h1 with | intro j hj =>
      exact B.row_disj i j (hi.2.trans hj.2.symm))),
      Finset.card_image_of_injective _ B.row0_inj, Finset.card_image_of_injective _ B.row1_inj]
    simp [Fintype.card_fin]; omega
  have hcardC : usedC.card = 2 * k := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun c h0 h1 => by
      cases Finset.mem_image.mp h0 with | intro i hi =>
      cases Finset.mem_image.mp h1 with | intro j hj =>
      exact B.col_disj i j (hi.2.trans hj.2.symm))),
      Finset.card_image_of_injective _ B.col0_inj, Finset.card_image_of_injective _ B.col1_inj]
    simp [Fintype.card_fin]; omega
  have hrem_eq : remR.card = remC.card := by
    have h1 : remR.card + usedR.card = n := by
      have hd : Disjoint remR usedR := Finset.disjoint_left.mpr (fun r hr => (Finset.mem_filter.mp hr).2)
      have hu : Union.union remR usedR = Finset.univ := by
        ext r; simp only [remR, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [<- Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
    have h2 : remC.card + usedC.card = n := by
      have hd : Disjoint remC usedC := Finset.disjoint_left.mpr (fun c hc => (Finset.mem_filter.mp hc).2)
      have hu : Union.union remC usedC = Finset.univ := by
        ext c; simp only [remC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [<- Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
    omega
  let remEq : Equiv { r : Fin n // Membership.mem remR r } { c : Fin n // Membership.mem remC c } :=
    Fintype.equivOfCardEq (by simp [hrem_eq])
  let fwd : Fin n -> Fin n := fun r =>
    if h0 : exists i, B.row0 i = r then B.col0 (Classical.choose h0)
    else if h1 : exists i, B.row1 i = r then B.col1 (Classical.choose h1)
    else (remEq (Subtype.mk r (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (fun hm =>
      (Finset.mem_union.mp hm).elim
        (fun hm0 => h0 (by cases Finset.mem_image.mp hm0 with | intro i hi => exact Exists.intro i hi.2))
        (fun hm1 => h1 (by cases Finset.mem_image.mp hm1 with | intro i hi => exact Exists.intro i hi.2))))))).val
  have hinj : Function.Injective fwd := by
    intro r1 r2 h
    by_cases h10 : exists i, B.row0 i = r1
    . have hf1 : fwd r1 = B.col0 (Classical.choose h10) := by simp [fwd, h10]
      by_cases h20 : exists i, B.row0 i = r2
      . have hf2 : fwd r2 = B.col0 (Classical.choose h20) := by simp [fwd, h20]
        rw [hf1, hf2] at h
        rw [<- Classical.choose_spec h10, <- Classical.choose_spec h20, B.col0_inj h]
      . by_cases h21 : exists i, B.row1 i = r2
        . have hf2 : fwd r2 = B.col1 (Classical.choose h21) := by simp [fwd, h20, h21]
          rw [hf1, hf2] at h; exact False.elim (B.col_disj _ _ h)
        . have hmem : Membership.mem remC (fwd r2) := by
            simp only [fwd, h20, h21, dite_false]; exact (remEq _).property
          rw [<- h, hf1] at hmem
          exact False.elim ((Finset.mem_filter.mp hmem).2 (Finset.mem_union_left _
            (Finset.mem_image.mpr (Exists.intro _ (And.intro (Finset.mem_univ _) rfl)))))
    . by_cases h11 : exists i, B.row1 i = r1
      . have hf1 : fwd r1 = B.col1 (Classical.choose h11) := by simp [fwd, h10, h11]
        by_cases h20 : exists i, B.row0 i = r2
        . have hf2 : fwd r2 = B.col0 (Classical.choose h20) := by simp [fwd, h20]
          rw [hf1, hf2] at h; exact False.elim (B.col_disj _ _ h.symm)
        . by_cases h21 : exists i, B.row1 i = r2
          . have hf2 : fwd r2 = B.col1 (Classical.choose h21) := by simp [fwd, h20, h21]
            rw [hf1, hf2] at h
            rw [<- Classical.choose_spec h11, <- Classical.choose_spec h21, B.col1_inj h]
          . have hmem : Membership.mem remC (fwd r2) := by
              simp only [fwd, h20, h21, dite_false]; exact (remEq _).property
            rw [<- h, hf1] at hmem
            exact False.elim ((Finset.mem_filter.mp hmem).2 (Finset.mem_union_right _
              (Finset.mem_image.mpr (Exists.intro _ (And.intro (Finset.mem_univ _) rfl)))))
      . have hmem1 : Membership.mem remC (fwd r1) := by
          simp only [fwd, h10, h11, dite_false]; exact (remEq _).property
        by_cases h20 : exists i, B.row0 i = r2
        . have hf2 : fwd r2 = B.col0 (Classical.choose h20) := by simp [fwd, h20]
          rw [h, hf2] at hmem1
          exact False.elim ((Finset.mem_filter.mp hmem1).2 (Finset.mem_union_left _
            (Finset.mem_image.mpr (Exists.intro _ (And.intro (Finset.mem_univ _) rfl)))))
        . by_cases h21 : exists i, B.row1 i = r2
          . have hf2 : fwd r2 = B.col1 (Classical.choose h21) := by simp [fwd, h20, h21]
            rw [h, hf2] at hmem1
            exact False.elim ((Finset.mem_filter.mp hmem1).2 (Finset.mem_union_right _
              (Finset.mem_image.mpr (Exists.intro _ (And.intro (Finset.mem_univ _) rfl)))))
          . simp only [fwd, h10, h11, h20, h21, dite_false] at h
            exact congrArg Subtype.val (remEq.injective (Subtype.ext h))
  Equiv.ofBijective fwd ((Finite.injective_iff_bijective).mp hinj)

/-- Evaluation of `blockBasePerm B` on `B.row0 i` and `B.row1 i`. -/
theorem blockBasePerm_row {n k : Nat} {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k)
    (i : Fin k) : blockBasePerm B (B.row0 i) = B.col0 i /\ blockBasePerm B (B.row1 i) = B.col1 i := by
  constructor
  . change (if h0 : exists j, B.row0 j = B.row0 i then B.col0 (Classical.choose h0) else _) = B.col0 i
    have hex : exists j, B.row0 j = B.row0 i := Exists.intro i rfl
    simp only [hex, dite_true]
    exact congrArg B.col0 (B.row0_inj (Classical.choose_spec hex))
  . change (if h0 : exists j, B.row0 j = B.row1 i then B.col0 (Classical.choose h0)
      else if h1 : exists j, B.row1 j = B.row1 i then B.col1 (Classical.choose h1) else _) = B.col1 i
    have hno : Not (exists j, B.row0 j = B.row1 i) := fun h => by
      cases h with | intro j hj => exact B.row_disj j i hj
    have hex : exists j, B.row1 j = B.row1 i := Exists.intro i rfl
    simp only [hno, hex, dite_false, dite_true]
    exact congrArg B.col1 (B.row1_inj (Classical.choose_spec hex))

/-- Prefix product of disjoint row-pair transpositions swapping `B.row0 i` and `B.row1 i` when
`b i = true`. -/
def blockFlipPrefix {n k : Nat} {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k)
    (b : Fin k -> Bool) : (m : Nat) -> m <= k -> Equiv.Perm (Fin n)
  | 0, _ => 1
  | m + 1, hm =>
      (if b (Fin.mk m (by omega)) then
        Equiv.swap (B.row0 (Fin.mk m (by omega))) (B.row1 (Fin.mk m (by omega)))
      else 1) * blockFlipPrefix B b m (by omega)

/-- Sign of `blockFlipPrefix B b m hm` is `prod_{i < m} (if b i then -1 else 1)`. -/
theorem sign_blockFlipPrefix {n k : Nat} {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k)
    (b : Fin k -> Bool) :
    forall (m : Nat) (hm : m <= k),
      Equiv.Perm.sign (blockFlipPrefix B b m hm) =
        Finset.prod (Finset.univ : Finset (Fin m)) (fun i =>
          if b (Fin.mk i.val (by omega)) then (-1 : Units Int) else 1) := by
  intro m
  induction m with
  | zero => intro _; simp [blockFlipPrefix]
  | succ m ih =>
      intro hm
      rw [blockFlipPrefix, map_mul, ih (by omega), Fin.prod_univ_castSucc]
      rw [mul_comm]
      congr 1
      simp only [Fin.val_last]
      by_cases hb : b (Fin.mk m (by omega)) = true
      . simp only [hb, ite_true]
        exact Equiv.Perm.sign_swap (B.row_disj _ _)
      . simp only [hb, Bool.false_eq_true, ite_false, map_one]

/-- Action of `blockFlipPrefix B b m hm` on every row `r : Fin n`. -/
theorem blockFlipPrefix_apply {n k : Nat} {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k)
    (b : Fin k -> Bool) :
    forall (m : Nat) (hm : m <= k),
      (forall i : Fin k, i.val < m ->
        blockFlipPrefix B b m hm (B.row0 i) = (if b i then B.row1 i else B.row0 i) /\
        blockFlipPrefix B b m hm (B.row1 i) = (if b i then B.row0 i else B.row1 i)) /\
      (forall r : Fin n, (forall i : Fin k, i.val < m -> Ne r (B.row0 i) /\ Ne r (B.row1 i)) ->
        blockFlipPrefix B b m hm r = r) := by
  intro m
  induction m with
  | zero =>
      intro _
      exact And.intro (fun _ h => False.elim (Nat.not_lt_zero _ h)) (fun _ _ => rfl)
  | succ m ih =>
      intro hm
      have hprev := ih (by omega)
      let idx : Fin k := Fin.mk m (by omega)
      have hidx : (Fin.mk m (by omega) : Fin k) = idx := rfl
      constructor
      . intro i hi
        by_cases him : i.val < m
        . have hne : Ne i idx := fun h => by have := congrArg Fin.val h; simp only [idx] at this; omega
          have h1 := (hprev.1 i him).1
          have h2 := (hprev.1 i him).2
          simp only [blockFlipPrefix, Equiv.Perm.mul_apply, h1, h2, hidx]
          cases hb_idx : b idx
          . simp
          . have n00 : Ne (B.row0 i) (B.row0 idx) := fun h => hne (B.row0_inj h)
            have n01 : Ne (B.row0 i) (B.row1 idx) := B.row_disj i idx
            have n10 : Ne (B.row1 i) (B.row0 idx) := fun h => B.row_disj idx i h.symm
            have n11 : Ne (B.row1 i) (B.row1 idx) := fun h => hne (B.row1_inj h)
            cases b i <;> simp [Equiv.swap_apply_of_ne_of_ne, n00, n01, n10, n11]
        . have hieq : i = idx := Fin.ext (by simp only [idx]; omega)
          subst hieq
          have hfix0 : blockFlipPrefix B b m (by omega) (B.row0 idx) = B.row0 idx :=
            hprev.2 (B.row0 idx) (fun j hj => And.intro (fun h => by
              have := congrArg Fin.val (B.row0_inj h); simp only [idx] at this; omega)
              (B.row_disj idx j))
          have hfix1 : blockFlipPrefix B b m (by omega) (B.row1 idx) = B.row1 idx :=
            hprev.2 (B.row1 idx) (fun j hj => And.intro (fun h => B.row_disj j idx h.symm)
              (fun h => by have := congrArg Fin.val (B.row1_inj h); simp only [idx] at this; omega))
          simp only [blockFlipPrefix, Equiv.Perm.mul_apply, hfix0, hfix1, hidx]
          cases b idx <;> simp
      . intro r hr
        have hfix : blockFlipPrefix B b m (by omega) r = r :=
          hprev.2 r (fun i hi => hr i (Nat.lt_succ_of_lt hi))
        simp only [blockFlipPrefix, Equiv.Perm.mul_apply, hfix, hidx]
        have hne := hr idx (Nat.lt_succ_self m)
        cases b idx
        . simp
        . simp [Equiv.swap_apply_of_ne_of_ne, hne.1, hne.2]

/-- Cell-level single-variable-per-side `2R-2B` block specialization at matrix entry `(r, c)`. -/
noncomputable def block2R2BAssignCell (F : Type*) [CommRing F] {n k : Nat}
    {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k) (r c : Fin n) :
    MvPolynomial (Fin (2 * k)) F :=
  if h0 : exists i : Fin k, B.row0 i = r then
    let i := Classical.choose h0
    let yi : MvPolynomial (Fin (2 * k)) F := MvPolynomial.X (Fin.mk i.val (by omega))
    let zi : MvPolynomial (Fin (2 * k)) F := MvPolynomial.X (Fin.mk (k + i.val) (by omega))
    if c = B.col0 i then
      if col (B.row0 i) (B.col0 i) then yi else zi
    else if c = B.col1 i then
      if col (B.row0 i) (B.col0 i) = col (B.row1 i) (B.col1 i) then
        if col (B.row0 i) (B.col0 i) then zi else yi
      else 1
    else 0
  else if h1 : exists i : Fin k, B.row1 i = r then
    let i := Classical.choose h1
    let yi : MvPolynomial (Fin (2 * k)) F := MvPolynomial.X (Fin.mk i.val (by omega))
    let zi : MvPolynomial (Fin (2 * k)) F := MvPolynomial.X (Fin.mk (k + i.val) (by omega))
    if c = B.col0 i then 1
    else if c = B.col1 i then
      if col (B.row0 i) (B.col0 i) = col (B.row1 i) (B.col1 i) then 1
      else if col (B.row0 i) (B.col0 i) then zi else yi
    else 0
  else if c = blockBasePerm B r then 1 else 0

/-- Single-variable-per-side `2R-2B` block specialization `Fin (n * n) -> MvPolynomial (Fin (2 * k)) F`
respecting the cut coloring `col` and `middleSplitEquiv k`. -/
noncomputable def block2R2BAssign (F : Type*) [CommRing F] {n k : Nat}
    {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k) :
    Fin (n * n) -> MvPolynomial (Fin (2 * k)) F := fun v =>
  block2R2BAssignCell F B ((matVarEquiv n).symm v).1 ((matVarEquiv n).symm v).2

/-- Evaluation of `block2R2BAssign` on a flattened matrix variable `matVar n r c`. -/
theorem block2R2BAssign_matVar (F : Type*) [CommRing F] {n k : Nat}
    {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k) (r c : Fin n) :
    block2R2BAssign F B (matVar n r c) = block2R2BAssignCell F B r c := by
  unfold block2R2BAssign
  have hrc : (matVarEquiv n).symm (matVar n r c) = Prod.mk r c :=
    (matVarEquiv n).symm_apply_apply (Prod.mk r c)
  rw [hrc]

/-- Cell-level side-respecting property of `block2R2BAssignCell` with respect to `middleSplitEquiv k`. -/
theorem block2R2BAssignCell_side (F : Type*) [CommRing F] {n k : Nat}
    {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k) (r c : Fin n) :
    (col r c = true ->
      DependsOnlyOn (fun w => (middleSplitEquiv k w).isLeft = true) (block2R2BAssignCell F B r c)) /\
    (col r c = false ->
      DependsOnlyOn (fun w => (middleSplitEquiv k w).isRight = true) (block2R2BAssignCell F B r c)) := by
  have hY : forall i : Fin k, DependsOnlyOn (fun w => (middleSplitEquiv k w).isLeft = true)
      (MvPolynomial.X (Fin.mk i.val (by omega)) : MvPolynomial (Fin (2 * k)) F) :=
    fun i => dependsOnlyOn_X (by simp [middleSplitEquiv, i.isLt])
  have hZ : forall i : Fin k, DependsOnlyOn (fun w => (middleSplitEquiv k w).isRight = true)
      (MvPolynomial.X (Fin.mk (k + i.val) (by omega)) : MvPolynomial (Fin (2 * k)) F) :=
    fun i => dependsOnlyOn_X (by
      have hnot : Not (k + i.val < k) := by omega
      simp [middleSplitEquiv, hnot])
  by_cases h0 : exists i : Fin k, B.row0 i = r
  . cases h0 with | intro i hi =>
    subst hi
    have hex0 : exists j : Fin k, B.row0 j = B.row0 i := Exists.intro i rfl
    have hch0 : Classical.choose hex0 = i := B.row0_inj (Classical.choose_spec hex0)
    unfold block2R2BAssignCell
    simp only [hex0, dite_true, hch0]
    by_cases hc0 : c = B.col0 i
    . subst hc0
      simp only [ite_true]
      cases hcol : col (B.row0 i) (B.col0 i)
      . exact And.intro (fun h => False.elim (Bool.noConfusion h)) (fun _ => by simpa [hcol] using hZ i)
      . exact And.intro (fun _ => by simpa [hcol] using hY i) (fun h => False.elim (Bool.noConfusion h))
    . by_cases hc1 : c = B.col1 i
      . subst hc1
        simp only [hc0, ite_false, ite_true]
        by_cases hdiag : col (B.row0 i) (B.col0 i) = col (B.row1 i) (B.col1 i)
        . simp only [hdiag, ite_true]
          have hblk := (B.is_2r2b i).2.2
          unfold blockRedCount at hblk
          have hopp : col (B.row0 i) (B.col1 i) = !(col (B.row1 i) (B.col1 i)) := by
            revert hdiag hblk
            cases col (B.row0 i) (B.col0 i) <;> cases col (B.row0 i) (B.col1 i) <;>
              cases col (B.row1 i) (B.col0 i) <;> cases col (B.row1 i) (B.col1 i) <;> decide
          rw [hopp]
          cases hcol : col (B.row1 i) (B.col1 i)
          . exact And.intro (fun _ => by simpa [hcol] using hY i) (fun h => False.elim (Bool.noConfusion h))
          . exact And.intro (fun h => False.elim (Bool.noConfusion h)) (fun _ => by simpa [hcol] using hZ i)
        . simp only [hdiag, ite_false]
          exact And.intro (fun _ => dependsOnlyOn_one _) (fun _ => dependsOnlyOn_one _)
      . simp only [hc0, hc1, ite_false]
        exact And.intro (fun _ => dependsOnlyOn_zero _) (fun _ => dependsOnlyOn_zero _)
  . by_cases h1 : exists i : Fin k, B.row1 i = r
    . cases h1 with | intro i hi =>
      subst hi
      have hno0 : Not (exists j : Fin k, B.row0 j = B.row1 i) := fun h => by
        cases h with | intro j hj => exact B.row_disj j i hj
      have hex1 : exists j : Fin k, B.row1 j = B.row1 i := Exists.intro i rfl
      have hch1 : Classical.choose hex1 = i := B.row1_inj (Classical.choose_spec hex1)
      unfold block2R2BAssignCell
      simp only [hno0, hex1, dite_false, dite_true, hch1]
      by_cases hc0 : c = B.col0 i
      . subst hc0
        simp only [ite_true]
        exact And.intro (fun _ => dependsOnlyOn_one _) (fun _ => dependsOnlyOn_one _)
      . by_cases hc1 : c = B.col1 i
        . subst hc1
          simp only [hc0, ite_false, ite_true]
          by_cases hdiag : col (B.row0 i) (B.col0 i) = col (B.row1 i) (B.col1 i)
          . simp only [hdiag, ite_true]
            exact And.intro (fun _ => dependsOnlyOn_one _) (fun _ => dependsOnlyOn_one _)
          . simp only [hdiag, ite_false]
            cases h00 : col (B.row0 i) (B.col0 i) <;> cases h11 : col (B.row1 i) (B.col1 i)
            . exact False.elim (hdiag (by rw [h00, h11]))
            . exact And.intro (fun _ => by simpa [h00] using hY i) (fun h => False.elim (Bool.noConfusion h))
            . exact And.intro (fun h => False.elim (Bool.noConfusion h)) (fun _ => by simpa [h00] using hZ i)
            . exact False.elim (hdiag (by rw [h00, h11]))
        . simp only [hc0, hc1, ite_false]
          exact And.intro (fun _ => dependsOnlyOn_zero _) (fun _ => dependsOnlyOn_zero _)
    . unfold block2R2BAssignCell
      simp only [h0, h1, dite_false]
      by_cases hcb : c = blockBasePerm B r
      . simp only [hcb, ite_true]; exact And.intro (fun _ => dependsOnlyOn_one _) (fun _ => dependsOnlyOn_one _)
      . simp only [hcb, ite_false]; exact And.intro (fun _ => dependsOnlyOn_zero _) (fun _ => dependsOnlyOn_zero _)

/-- `block2R2BAssign` respects left/right variable sides of `middleSplitEquiv k` for every variable
`v : Fin (n * n)`. -/
theorem block2R2BAssign_side (F : Type*) [CommRing F] {n k : Nat}
    {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k) (v : Fin (n * n)) :
    let rc := (matVarEquiv n).symm v
    (col rc.1 rc.2 = true ->
      DependsOnlyOn (fun w => (middleSplitEquiv k w).isLeft = true) (block2R2BAssign F B v)) /\
    (col rc.1 rc.2 = false ->
      DependsOnlyOn (fun w => (middleSplitEquiv k w).isRight = true) (block2R2BAssign F B v)) :=
  block2R2BAssignCell_side F B ((matVarEquiv n).symm v).1 ((matVarEquiv n).symm v).2

/-- Elementary `2 x 2` factor matrix for block `i` with sign parameter `eps` (`1` for permanent,
`-1` for determinant). -/
def blockMat2 (F : Type*) [CommRing F] {n k : Nat} {col : Fin n -> Fin n -> Bool}
    (B : Block2R2B n col k) (eps : F) (i : Fin k) (a b : Bool) : F :=
  if col (B.row0 i) (B.col0 i) = col (B.row1 i) (B.col1 i) then
    if col (B.row0 i) (B.col0 i) then
      if a = true /\ b = false then 1 else if a = false /\ b = true then eps else 0
    else
      if a = true /\ b = false then eps else if a = false /\ b = true then 1 else 0
  else
    if a = false /\ b = false then eps else if a = true /\ b = true then 1 else 0

/-- Explicit two-sided inverse of `blockMat2 F B eps i` whenever `eps * eps = 1`. -/
def blockInvMat2 (F : Type*) [CommRing F] {n k : Nat} {col : Fin n -> Fin n -> Bool}
    (B : Block2R2B n col k) (eps : F) (i : Fin k) (a b : Bool) : F :=
  if col (B.row0 i) (B.col0 i) = col (B.row1 i) (B.col1 i) then
    if col (B.row0 i) (B.col0 i) then
      if a = true /\ b = false then eps else if a = false /\ b = true then 1 else 0
    else
      if a = true /\ b = false then 1 else if a = false /\ b = true then eps else 0
  else
    if a = false /\ b = false then eps else if a = true /\ b = true then 1 else 0

/-- Two-sided inverse identities for `blockMat2` and `blockInvMat2` over every commutative ring `F`
whenever `eps * eps = 1`. -/
theorem blockMat2_inv_identities {F : Type*} [CommRing F] {n k : Nat}
    {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k) {eps : F} (heps : eps * eps = 1)
    (i : Fin k) (a c : Bool) :
    (blockMat2 F B eps i a false * blockInvMat2 F B eps i false c +
      blockMat2 F B eps i a true * blockInvMat2 F B eps i true c = if a = c then 1 else 0) /\
    (blockInvMat2 F B eps i a false * blockMat2 F B eps i false c +
      blockInvMat2 F B eps i a true * blockMat2 F B eps i true c = if a = c then 1 else 0) := by
  unfold blockMat2 blockInvMat2
  by_cases hdiag : col (B.row0 i) (B.col0 i) = col (B.row1 i) (B.col1 i)
  . simp only [hdiag, ite_true]
    cases col (B.row1 i) (B.col1 i) <;> cases a <;> cases c <;> simp [heps]
  . simp only [hdiag, ite_false]
    cases a <;> cases c <;> simp [heps]

/-- Exact specialization of `signedPermPoly` under `block2R2BAssign`: when `sgn` acts multiplicatively
on block transpositions with `eps` (`eps = 1` for `permPoly`, `eps = -1` for `detPoly`), the
specialized polynomial equals `C c0 * prod_i blockPoly_i`. -/
theorem aeval_signedPermPoly_block2R2B {F : Type*} [CommRing F] {n k : Nat}
    {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k)
    (sgn : Equiv.Perm (Fin n) -> F) (c0 eps : F)
    (hsgn : forall b : Fin k -> Bool,
      sgn (blockBasePerm B * blockFlipPrefix B b k (Nat.le_refl k)) =
        c0 * Finset.prod (Finset.univ : Finset (Fin k)) (fun i => if b i then eps else 1)) :
    let phi := MvPolynomial.aeval (R := F) (block2R2BAssign F B)
    phi (signedPermPoly F n sgn) =
      MvPolynomial.C c0 * Finset.prod (Finset.univ : Finset (Fin k)) (fun i =>
        block2R2BAssign F B (matVar n (B.row0 i) (B.col0 i)) *
          block2R2BAssign F B (matVar n (B.row1 i) (B.col1 i)) +
        MvPolynomial.C eps * (block2R2BAssign F B (matVar n (B.row0 i) (B.col1 i)) *
          block2R2BAssign F B (matVar n (B.row1 i) (B.col0 i)))) := by
  intro phi
  let sigB : (Fin k -> Bool) -> Equiv.Perm (Fin n) :=
    fun b => blockBasePerm B * blockFlipPrefix B b k (Nat.le_refl k)
  have hsigB_app : forall (b : Fin k -> Bool),
      (forall i : Fin k,
        sigB b (B.row0 i) = (if b i then B.col1 i else B.col0 i) /\
        sigB b (B.row1 i) = (if b i then B.col0 i else B.col1 i)) /\
      (forall r : Fin n, (forall i : Fin k, Ne r (B.row0 i) /\ Ne r (B.row1 i)) ->
        sigB b r = blockBasePerm B r) := by
    intro b
    have hfl := blockFlipPrefix_apply B b k (Nat.le_refl k)
    constructor
    . intro i
      have hbp := blockBasePerm_row B i
      have h1 := (hfl.1 i i.isLt).1
      have h2 := (hfl.1 i i.isLt).2
      simp only [sigB, Equiv.Perm.mul_apply, h1, h2]
      cases b i <;> simp [hbp.1, hbp.2]
    . intro r hr
      simp only [sigB, Equiv.Perm.mul_apply, hfl.2 r (fun i _ => hr i)]
  have hsigB_inj : Function.Injective sigB := by
    intro b1 b2 h
    funext i
    have hi := congrArg (fun p : Equiv.Perm (Fin n) => p (B.row0 i)) h
    rw [(hsigB_app b1).1 i |>.1, (hsigB_app b2).1 i |>.1] at hi
    cases hb1 : b1 i <;> cases hb2 : b2 i
    . rfl
    . rw [hb1, hb2] at hi; exact False.elim (B.col_disj i i hi)
    . rw [hb1, hb2] at hi; exact False.elim (B.col_disj i i hi.symm)
    . rfl
  have hprod_sigB : forall b : Fin k -> Bool,
      Finset.prod (Finset.univ : Finset (Fin n)) (fun r => block2R2BAssign F B (matVar n r (sigB b r))) =
        Finset.prod (Finset.univ : Finset (Fin k)) (fun i =>
          if b i then block2R2BAssign F B (matVar n (B.row0 i) (B.col1 i)) *
              block2R2BAssign F B (matVar n (B.row1 i) (B.col0 i))
          else block2R2BAssign F B (matVar n (B.row0 i) (B.col0 i)) *
              block2R2BAssign F B (matVar n (B.row1 i) (B.col1 i))) := by
    intro b
    let s0 : Finset (Fin n) := Finset.univ.image B.row0
    let s1 : Finset (Fin n) := Finset.univ.image B.row1
    let usedR : Finset (Fin n) := Union.union s0 s1
    have hd01 : Disjoint s0 s1 := Finset.disjoint_left.mpr (fun r h0 h1 => by
      cases Finset.mem_image.mp h0 with | intro i hi =>
      cases Finset.mem_image.mp h1 with | intro j hj => exact B.row_disj i j (hi.2.trans hj.2.symm))
    have hrem1 : forall r : Fin n, Not (Membership.mem usedR r) ->
        block2R2BAssign F B (matVar n r (sigB b r)) = 1 := by
      intro r hr
      have hno0 : Not (exists i, B.row0 i = r) := fun h => by
        cases h with | intro i hi =>
        exact hr (Finset.mem_union_left _ (Finset.mem_image.mpr (Exists.intro i (And.intro (Finset.mem_univ _) hi))))
      have hno1 : Not (exists i, B.row1 i = r) := fun h => by
        cases h with | intro i hi =>
        exact hr (Finset.mem_union_right _ (Finset.mem_image.mpr (Exists.intro i (And.intro (Finset.mem_univ _) hi))))
      have hsr : sigB b r = blockBasePerm B r := (hsigB_app b).2 r (fun i =>
        And.intro (fun h => hno0 (Exists.intro i h.symm)) (fun h => hno1 (Exists.intro i h.symm)))
      rw [block2R2BAssign_matVar]
      unfold block2R2BAssignCell
      simp only [hno0, hno1, hsr, dite_false, ite_true]
    have hsplit : Finset.prod (Finset.univ : Finset (Fin n)) (fun r => block2R2BAssign F B (matVar n r (sigB b r))) =
        Finset.prod usedR (fun r => block2R2BAssign F B (matVar n r (sigB b r))) := by
      rw [<- Finset.prod_subset (Finset.subset_univ usedR) (fun r _ hnot => hrem1 r hnot)]
    rw [hsplit, Finset.prod_union hd01, Finset.prod_image (fun _ _ _ _ h => B.row0_inj h),
      Finset.prod_image (fun _ _ _ _ h => B.row1_inj h), <- Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [(hsigB_app b).1 i |>.1, (hsigB_app b).1 i |>.2]
    cases b i <;> simp
  have hzero_other : forall sigma : Equiv.Perm (Fin n),
      Not (exists b, sigB b = sigma) ->
      Finset.prod (Finset.univ : Finset (Fin n)) (fun r => block2R2BAssign F B (matVar n r (sigma r))) = 0 := by
    intro sigma hnot
    by_cases hzero : exists r : Fin n, block2R2BAssign F B (matVar n r (sigma r)) = 0
    . cases hzero with | intro r hr => exact Finset.prod_eq_zero (Finset.mem_univ r) hr
    . exfalso
      have hnz : forall r : Fin n, Ne (block2R2BAssign F B (matVar n r (sigma r))) 0 := fun r h =>
        hzero (Exists.intro r h)
      have hrow0 : forall i : Fin k, sigma (B.row0 i) = B.col0 i \/ sigma (B.row0 i) = B.col1 i := by
        intro i
        have h := hnz (B.row0 i)
        rw [block2R2BAssign_matVar] at h
        unfold block2R2BAssignCell at h
        have hex : exists j, B.row0 j = B.row0 i := Exists.intro i rfl
        have hch : Classical.choose hex = i := B.row0_inj (Classical.choose_spec hex)
        simp only [hex, dite_true, hch] at h
        by_cases h1 : sigma (B.row0 i) = B.col0 i
        . exact Or.inl h1
        . by_cases h2 : sigma (B.row0 i) = B.col1 i
          . exact Or.inr h2
          . simp only [h1, h2, ite_false] at h; exact False.elim (h rfl)
      have hrow1 : forall i : Fin k, sigma (B.row1 i) = B.col0 i \/ sigma (B.row1 i) = B.col1 i := by
        intro i
        have h := hnz (B.row1 i)
        rw [block2R2BAssign_matVar] at h
        unfold block2R2BAssignCell at h
        have hno0 : Not (exists j, B.row0 j = B.row1 i) := fun hx => by
          cases hx with | intro j hj => exact B.row_disj j i hj
        have hex : exists j, B.row1 j = B.row1 i := Exists.intro i rfl
        have hch : Classical.choose hex = i := B.row1_inj (Classical.choose_spec hex)
        simp only [hno0, hex, dite_false, dite_true, hch] at h
        by_cases h1 : sigma (B.row1 i) = B.col0 i
        . exact Or.inl h1
        . by_cases h2 : sigma (B.row1 i) = B.col1 i
          . exact Or.inr h2
          . simp only [h1, h2, ite_false] at h; exact False.elim (h rfl)
      let b : Fin k -> Bool := fun i => decide (sigma (B.row0 i) = B.col1 i)
      apply hnot
      refine Exists.intro b (Equiv.ext (fun r => ?_))
      by_cases h0 : exists i, B.row0 i = r
      . cases h0 with | intro i hi =>
        rw [<- hi, (hsigB_app b).1 i |>.1]
        cases hrow0 i with
        | inl h =>
            have hne : Not (sigma (B.row0 i) = B.col1 i) := fun h' => B.col_disj i i (h.symm.trans h')
            simp only [b, hne, decide_false, Bool.false_eq_true, ite_false]
            exact h.symm
        | inr h => simp [b, h]
      . by_cases h1 : exists i, B.row1 i = r
        . cases h1 with | intro i hi =>
          rw [<- hi, (hsigB_app b).1 i |>.2]
          have hne01 : Ne (sigma (B.row0 i)) (sigma (B.row1 i)) :=
            fun h => B.row_disj i i (sigma.injective h)
          cases hrow0 i with
          | inl ha =>
              have hne : Not (sigma (B.row0 i) = B.col1 i) := fun h' => B.col_disj i i (ha.symm.trans h')
              cases hrow1 i with
              | inl hb => exact False.elim (hne01 (ha.trans hb.symm))
              | inr hb =>
                  simp only [b, hne, decide_false, Bool.false_eq_true, ite_false]
                  exact hb.symm
          | inr ha =>
              cases hrow1 i with
              | inl hb => simp [b, ha, hb]
              | inr hb => exact False.elim (hne01 (ha.trans hb.symm))
        . rw [(hsigB_app b).2 r (fun i => And.intro (fun h => h0 (Exists.intro i h.symm))
            (fun h => h1 (Exists.intro i h.symm)))]
          have h := hnz r
          rw [block2R2BAssign_matVar] at h
          unfold block2R2BAssignCell at h
          simp only [h0, h1, dite_false] at h
          by_cases heq : sigma r = blockBasePerm B r
          . exact heq.symm
          . simp only [heq, ite_false] at h; exact False.elim (h rfl)
  unfold signedPermPoly
  rw [map_sum]
  have hterm : forall sigma : Equiv.Perm (Fin n),
      phi (MvPolynomial.C (sgn sigma) *
        Finset.prod (Finset.univ : Finset (Fin n)) (fun r => MvPolynomial.X (matVar n r (sigma r)))) =
      MvPolynomial.C (sgn sigma) *
        Finset.prod (Finset.univ : Finset (Fin n)) (fun r => block2R2BAssign F B (matVar n r (sigma r))) := by
    intro sigma
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_prod]
    congr 1; apply Finset.prod_congr rfl; intro r _; simp [phi]
  rw [Finset.sum_congr rfl (fun sigma _ => hterm sigma)]
  have hsub : Finset.sum (Finset.univ : Finset (Equiv.Perm (Fin n))) (fun sigma =>
        MvPolynomial.C (sgn sigma) *
          Finset.prod Finset.univ (fun r => block2R2BAssign F B (matVar n r (sigma r)))) =
      Finset.sum (Finset.univ.image sigB) (fun sigma =>
        MvPolynomial.C (sgn sigma) *
          Finset.prod Finset.univ (fun r => block2R2BAssign F B (matVar n r (sigma r)))) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) (fun sigma _ hnot => ?_)
    have hno : Not (exists b, sigB b = sigma) := fun hex => by
      cases hex with | intro b hb =>
      exact hnot (Finset.mem_image.mpr (Exists.intro b (And.intro (Finset.mem_univ _) hb)))
    rw [hzero_other sigma hno, mul_zero]
  rw [hsub, Finset.sum_image (fun _ _ _ _ h => hsigB_inj h)]
  have hre : Finset.sum (Finset.univ : Finset (Fin k -> Bool)) (fun b =>
        MvPolynomial.C (sgn (sigB b)) *
          Finset.prod Finset.univ (fun r => block2R2BAssign F B (matVar n r (sigB b r)))) =
      MvPolynomial.C c0 * Finset.sum (Finset.univ : Finset (Fin k -> Bool)) (fun b =>
        Finset.prod Finset.univ (fun i : Fin k =>
          (if b i then MvPolynomial.C eps *
            (block2R2BAssign F B (matVar n (B.row0 i) (B.col1 i)) *
              block2R2BAssign F B (matVar n (B.row1 i) (B.col0 i)))
          else block2R2BAssign F B (matVar n (B.row0 i) (B.col0 i)) *
              block2R2BAssign F B (matVar n (B.row1 i) (B.col1 i))))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [hsgn b, map_mul, map_prod, hprod_sigB b, mul_assoc, <- Finset.prod_mul_distrib]
    congr 1; apply Finset.prod_congr rfl; intro i _; cases b i <;> simp
  rw [hre, sum_pi_bool_prod k (fun i a =>
    if a then MvPolynomial.C eps *
      (block2R2BAssign F B (matVar n (B.row0 i) (B.col1 i)) *
        block2R2BAssign F B (matVar n (B.row1 i) (B.col0 i)))
    else block2R2BAssign F B (matVar n (B.row0 i) (B.col0 i)) *
      block2R2BAssign F B (matVar n (B.row1 i) (B.col1 i)))]
  simp only [Bool.false_eq_true, ite_false, ite_true]

/-- Exact entry formula and two-sided invertibility of `partialDerivMat (middleSplitEquiv k)` on
the `2R-2B`-specialized product polynomial over EVERY commutative ring `F` whenever `c0` is a unit
and `eps * eps = 1`. -/
theorem partialDerivMat_block2R2B_isUnit {F : Type*} [CommRing F] {n k : Nat}
    {col : Fin n -> Fin n -> Bool} (B : Block2R2B n col k)
    {c0 eps : F} (hc0 : IsUnit c0) (heps : eps * eps = 1) :
    IsUnit (partialDerivMat (middleSplitEquiv k)
      (MvPolynomial.C c0 * Finset.prod (Finset.univ : Finset (Fin k)) (fun i =>
        block2R2BAssign F B (matVar n (B.row0 i) (B.col0 i)) *
          block2R2BAssign F B (matVar n (B.row1 i) (B.col1 i)) +
        MvPolynomial.C eps * (block2R2BAssign F B (matVar n (B.row0 i) (B.col1 i)) *
          block2R2BAssign F B (matVar n (B.row1 i) (B.col0 i)))))) := by
  let term : Fin k -> Bool -> Bool -> MvPolynomial (Fin (2 * k)) F := fun i a b =>
    MvPolynomial.C (blockMat2 F B eps i a b) *
      (if a then MvPolynomial.X (Fin.mk i.val (by omega)) else 1) *
      (if b then MvPolynomial.X (Fin.mk (k + i.val) (by omega)) else 1)
  have hfac_eq : forall i : Fin k,
      block2R2BAssign F B (matVar n (B.row0 i) (B.col0 i)) *
        block2R2BAssign F B (matVar n (B.row1 i) (B.col1 i)) +
      MvPolynomial.C eps * (block2R2BAssign F B (matVar n (B.row0 i) (B.col1 i)) *
        block2R2BAssign F B (matVar n (B.row1 i) (B.col0 i))) =
      (term i false false + term i false true) + (term i true false + term i true true) := by
    intro i
    have hr0_ex : exists j, B.row0 j = B.row0 i := Exists.intro i rfl
    have hr0_ch : Classical.choose hr0_ex = i := B.row0_inj (Classical.choose_spec hr0_ex)
    have hr1_no0 : Not (exists j, B.row0 j = B.row1 i) := fun h => by
      cases h with | intro j hj => exact B.row_disj j i hj
    have hr1_ex : exists j, B.row1 j = B.row1 i := Exists.intro i rfl
    have hr1_ch : Classical.choose hr1_ex = i := B.row1_inj (Classical.choose_spec hr1_ex)
    have hcne : Ne (B.col1 i) (B.col0 i) := fun h => B.col_disj i i h.symm
    have h00 : block2R2BAssign F B (matVar n (B.row0 i) (B.col0 i)) =
        if col (B.row0 i) (B.col0 i) then MvPolynomial.X (Fin.mk i.val (by omega))
        else MvPolynomial.X (Fin.mk (k + i.val) (by omega)) := by
      rw [block2R2BAssign_matVar]; unfold block2R2BAssignCell
      simp only [hr0_ex, dite_true, hr0_ch, ite_true]
    have h01 : block2R2BAssign F B (matVar n (B.row0 i) (B.col1 i)) =
        if col (B.row0 i) (B.col0 i) = col (B.row1 i) (B.col1 i) then
          if col (B.row0 i) (B.col0 i) then MvPolynomial.X (Fin.mk (k + i.val) (by omega))
          else MvPolynomial.X (Fin.mk i.val (by omega))
        else 1 := by
      rw [block2R2BAssign_matVar]; unfold block2R2BAssignCell
      simp only [hr0_ex, dite_true, hr0_ch, hcne, ite_false, ite_true]
    have h10 : block2R2BAssign F B (matVar n (B.row1 i) (B.col0 i)) = 1 := by
      rw [block2R2BAssign_matVar]; unfold block2R2BAssignCell
      simp only [hr1_no0, hr1_ex, dite_false, dite_true, hr1_ch, ite_true]
    have h11 : block2R2BAssign F B (matVar n (B.row1 i) (B.col1 i)) =
        if col (B.row0 i) (B.col0 i) = col (B.row1 i) (B.col1 i) then 1
        else if col (B.row0 i) (B.col0 i) then MvPolynomial.X (Fin.mk (k + i.val) (by omega))
        else MvPolynomial.X (Fin.mk i.val (by omega)) := by
      rw [block2R2BAssign_matVar]; unfold block2R2BAssignCell
      simp only [hr1_no0, hr1_ex, dite_false, dite_true, hr1_ch, hcne, ite_false, ite_true]
    rw [h00, h01, h10, h11]
    by_cases hdiag : col (B.row0 i) (B.col0 i) = col (B.row1 i) (B.col1 i)
    . simp only [term, blockMat2, hdiag, ite_true]
      cases col (B.row1 i) (B.col1 i) <;>
        (simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
          ite_false, ite_true, map_zero, map_one]; ring)
    . simp only [term, blockMat2, hdiag, ite_false]
      cases col (B.row0 i) (B.col0 i) <;>
        (simp only [Bool.false_eq_true, Bool.true_eq_false, and_self, and_false, false_and,
          ite_false, ite_true, map_zero, map_one]; ring)
  have hsingle : forall (i : Fin k) (a b : Bool),
      term i a b = MvPolynomial.monomial
        ((if a then Finsupp.single (Fin.mk i.val (by omega)) 1 else 0) +
         (if b then Finsupp.single (Fin.mk (k + i.val) (by omega)) 1 else 0))
        (blockMat2 F B eps i a b) := by
    intro i a b
    cases a <;> cases b <;>
      simp [term, MvPolynomial.C_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hprod_mon : forall (e0 f0 : Fin k -> Bool),
      Finset.prod (Finset.univ : Finset (Fin k)) (fun i => term i (e0 i) (f0 i)) =
        MvPolynomial.monomial (boolExp (middleSplitEquiv k) e0 f0)
          (Finset.prod Finset.univ (fun i => blockMat2 F B eps i (e0 i) (f0 i))) := by
    intro e0 f0
    have hgen : forall s : Finset (Fin k),
        Finset.prod s (fun i => term i (e0 i) (f0 i)) =
          MvPolynomial.monomial
            (Finset.sum s (fun i =>
              (if e0 i then Finsupp.single (Fin.mk i.val (by omega)) 1 else 0) +
              (if f0 i then Finsupp.single (Fin.mk (k + i.val) (by omega)) 1 else 0)))
            (Finset.prod s (fun i => blockMat2 F B eps i (e0 i) (f0 i))) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
          rw [Finset.prod_insert ha, ih, hsingle a (e0 a) (f0 a),
            MvPolynomial.monomial_mul_monomial, Finset.sum_insert ha, Finset.prod_insert ha]
    rw [hgen Finset.univ]
    refine congrArg (fun d => MvPolynomial.monomial d _) ?_
    ext v; rw [Finsupp.finsetSum_apply, boolExp_apply]
    by_cases hv : v.val < k
    . let iv : Fin k := Fin.mk v.val hv
      simp only [middleSplitEquiv, Equiv.coe_fn_mk, hv, dite_true]
      rw [Finset.sum_eq_single iv]
      . have h1 : Fin.mk iv.val (by omega) = v := Fin.ext rfl
        have h2 : Ne (Fin.mk (k + iv.val) (by omega)) v := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        cases e0 iv <;> cases f0 iv <;> simp [h1, h2, iv]
      . intro i _ hne
        have h1 : Ne (Fin.mk i.val (by omega)) v := fun h =>
          hne (Fin.ext (congrArg (Fin.val : Fin (2 * k) -> Nat) h))
        have h2 : Ne (Fin.mk (k + i.val) (by omega)) v := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        cases e0 i <;> cases f0 i <;> simp [h1, h2]
      . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    . let jv : Fin k := Fin.mk (v.val - k) (by omega)
      simp only [middleSplitEquiv, Equiv.coe_fn_mk, hv, dite_false]
      rw [Finset.sum_eq_single jv]
      . have h1 : Ne (Fin.mk jv.val (by omega)) v := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have h2 : Fin.mk (k + jv.val) (by omega) = v := Fin.ext (by simp only [jv]; omega)
        cases e0 jv <;> cases f0 jv <;> simp [h1, h2, jv]
      . intro i _ hne
        have h1 : Ne (Fin.mk i.val (by omega)) v := fun h => by
          have := congrArg Fin.val h; dsimp only at this; omega
        have h2 : Ne (Fin.mk (k + i.val) (by omega)) v := fun h =>
          hne (Fin.ext (by have := congrArg Fin.val h; simp only [jv] at *; omega))
        cases e0 i <;> cases f0 i <;> simp [h1, h2]
      . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hmat_entry : forall e f : Fin k -> Bool,
      partialDerivMat (middleSplitEquiv k)
        (MvPolynomial.C c0 * Finset.prod (Finset.univ : Finset (Fin k)) (fun i =>
          block2R2BAssign F B (matVar n (B.row0 i) (B.col0 i)) *
            block2R2BAssign F B (matVar n (B.row1 i) (B.col1 i)) +
          MvPolynomial.C eps * (block2R2BAssign F B (matVar n (B.row0 i) (B.col1 i)) *
            block2R2BAssign F B (matVar n (B.row1 i) (B.col0 i))))) e f =
      c0 * Finset.prod (Finset.univ : Finset (Fin k)) (fun i => blockMat2 F B eps i (e i) (f i)) := by
    intro e f
    have hexpand : Finset.prod (Finset.univ : Finset (Fin k)) (fun i =>
          block2R2BAssign F B (matVar n (B.row0 i) (B.col0 i)) *
            block2R2BAssign F B (matVar n (B.row1 i) (B.col1 i)) +
          MvPolynomial.C eps * (block2R2BAssign F B (matVar n (B.row0 i) (B.col1 i)) *
            block2R2BAssign F B (matVar n (B.row1 i) (B.col0 i)))) =
        Finset.sum (Finset.univ : Finset (Fin k -> Bool)) (fun e0 =>
          Finset.sum (Finset.univ : Finset (Fin k -> Bool)) (fun f0 =>
            MvPolynomial.monomial (boolExp (middleSplitEquiv k) e0 f0)
              (Finset.prod Finset.univ (fun i => blockMat2 F B eps i (e0 i) (f0 i))))) := by
      rw [Finset.prod_congr rfl (fun i _ => hfac_eq i),
        <- sum_pi_bool_prod k (fun i a => term i a false + term i a true)]
      apply Finset.sum_congr rfl
      intro e0 _
      rw [<- sum_pi_bool_prod k (fun i b => term i (e0 i) b)]
      exact Finset.sum_congr rfl (fun f0 _ => hprod_mon e0 f0)
    unfold partialDerivMat
    rw [hexpand, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    congr 1
    rw [Finset.sum_eq_single e]
    . rw [MvPolynomial.coeff_sum, Finset.sum_eq_single f]
      . simp
      . intro f0 _ hfne; rw [MvPolynomial.coeff_monomial]
        have hne : Ne (boolExp (middleSplitEquiv k) e f0) (boolExp (middleSplitEquiv k) e f) :=
          fun h => hfne (boolExp_injective (middleSplitEquiv k) h).2
        simp [hne]
      . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    . intro e0 _ hene; rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero (fun f0 _ => ?_)
      rw [MvPolynomial.coeff_monomial]
      have hne : Ne (boolExp (middleSplitEquiv k) e0 f0) (boolExp (middleSplitEquiv k) e f) :=
        fun h => hene (boolExp_injective (middleSplitEquiv k) h).1
      simp [hne]
    . intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  cases hc0 with | intro u0 hu0 =>
  let M := partialDerivMat (middleSplitEquiv k)
    (MvPolynomial.C c0 * Finset.prod (Finset.univ : Finset (Fin k)) (fun i =>
      block2R2BAssign F B (matVar n (B.row0 i) (B.col0 i)) *
        block2R2BAssign F B (matVar n (B.row1 i) (B.col1 i)) +
      MvPolynomial.C eps * (block2R2BAssign F B (matVar n (B.row0 i) (B.col1 i)) *
        block2R2BAssign F B (matVar n (B.row1 i) (B.col0 i)))))
  let Nmat : Matrix (Fin k -> Bool) (Fin k -> Bool) F := fun e f =>
    (u0.inv : F) * Finset.prod (Finset.univ : Finset (Fin k)) (fun i => blockInvMat2 F B eps i (e i) (f i))
  have hMN : M * Nmat = 1 := by
    ext e f; rw [Matrix.mul_apply, Matrix.one_apply]
    trans Finset.sum (Finset.univ : Finset (Fin k -> Bool)) (fun g =>
        Finset.prod Finset.univ (fun i => blockMat2 F B eps i (e i) (g i) * blockInvMat2 F B eps i (g i) (f i)))
    . apply Finset.sum_congr rfl; intro g _
      dsimp only [M, Nmat]
      rw [hmat_entry, <- hu0, mul_assoc, mul_left_comm (Finset.prod _ _) (u0.inv : F),
        <- mul_assoc (u0 : F), u0.val_inv, one_mul, <- Finset.prod_mul_distrib]
    . rw [sum_pi_bool_prod k (fun i b => blockMat2 F B eps i (e i) b * blockInvMat2 F B eps i b (f i))]
      trans Finset.prod (Finset.univ : Finset (Fin k)) (fun i => if e i = f i then (1 : F) else 0)
      . exact Finset.prod_congr rfl (fun i _ => (blockMat2_inv_identities B heps i (e i) (f i)).1)
      . by_cases hef : e = f
        . subst hef; simp
        . simp only [hef, ite_false]
          have hex : exists i : Fin k, Ne (e i) (f i) :=
            Classical.not_forall.mp (fun hall => hef (funext hall))
          cases hex with | intro i hi => exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hNM : Nmat * M = 1 := by
    ext e f; rw [Matrix.mul_apply, Matrix.one_apply]
    trans Finset.sum (Finset.univ : Finset (Fin k -> Bool)) (fun g =>
        Finset.prod Finset.univ (fun i => blockInvMat2 F B eps i (e i) (g i) * blockMat2 F B eps i (g i) (f i)))
    . apply Finset.sum_congr rfl; intro g _
      dsimp only [M, Nmat]
      rw [hmat_entry, <- hu0, mul_assoc, mul_left_comm (Finset.prod _ _) (u0 : F),
        <- mul_assoc (u0.inv : F), u0.inv_val, one_mul, <- Finset.prod_mul_distrib]
    . rw [sum_pi_bool_prod k (fun i b => blockInvMat2 F B eps i (e i) b * blockMat2 F B eps i b (f i))]
      trans Finset.prod (Finset.univ : Finset (Fin k)) (fun i => if e i = f i then (1 : F) else 0)
      . exact Finset.prod_congr rfl (fun i _ => (blockMat2_inv_identities B heps i (e i) (f i)).2)
      . by_cases hef : e = f
        . subst hef; simp
        . simp only [hef, ite_false]
          have hex : exists i : Fin k, Ne (e i) (f i) :=
            Classical.not_forall.mp (fun hall => hef (funext hall))
          cases hex with | intro i hi => exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  exact isUnit_iff_exists.mpr (Exists.intro Nmat (And.intro hMN hNM))

/-- Bound on prefix-edge count in terms of `A.maxRead` and the midpoint cut `(n * n) / 2`. -/
theorem filter_isPEdge_length_le_cut_mul_maxRead {F : Type*} {n : Nat}
    (A : OrderedABP F (n * n)) (pi : Equiv.Perm (Fin (n * n))) :
    let isP : Fin (n * n) -> Bool := fun v => decide ((pi v).val < (n * n) / 2)
    (A.edges.filter (isPEdge isP)).length <= ((n * n) / 2) * A.maxRead := by
  intro isP
  have hlen : forall l : List (ABPEdge F (n * n) A.numVerts),
      (l.filter (isPEdge isP)).length =
        Finset.sum ((Finset.univ : Finset (Fin (n * n))).filter (fun v => isP v = true))
          (fun v => (l.filter (fun e => e.label.isVar v)).length) := by
    intro l
    induction l with
    | nil => simp
    | cons e tl ih =>
        simp only [List.filter_cons]
        cases hl : e.label with
        | const c =>
            simp only [isPEdge, hl, Bool.false_eq_true, ite_false, ih]
            refine Finset.sum_congr rfl (fun v _ => by simp [ABPLabel.isVar])
        | var v0 =>
            simp only [isPEdge, hl]
            cases hp0 : isP v0
            . simp only [Bool.false_eq_true, ite_false, ih]
              refine Finset.sum_congr rfl (fun v hv => ?_)
              have hne : Ne v0 v := fun h => by
                have h1 := (Finset.mem_filter.mp hv).2
                rw [<- h, hp0] at h1; exact Bool.noConfusion h1
              simp [ABPLabel.isVar, hne]
            . simp only [ite_true, List.length_cons, ih]
              have hv0_mem : Membership.mem ((Finset.univ : Finset (Fin (n * n))).filter (fun v => isP v = true)) v0 :=
                Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hp0)
              rw [<- Finset.add_sum_erase _ _ hv0_mem, <- Finset.add_sum_erase _ _ hv0_mem]
              have hself : ABPLabel.isVar v0 (ABPLabel.var (F := F) v0) = true := by simp [ABPLabel.isVar]
              have hterm_eq : forall v,
                  Membership.mem (((Finset.univ : Finset (Fin (n * n))).filter (fun v => isP v = true)).erase v0) v ->
                  (if ABPLabel.isVar v (ABPLabel.var (F := F) v0) = true then
                    e :: List.filter (fun e => e.label.isVar v) tl
                  else List.filter (fun e => e.label.isVar v) tl).length =
                  (List.filter (fun e => e.label.isVar v) tl).length := by
                intro v hv
                have hne : Ne v0 v := fun h => (Finset.mem_erase.mp hv).1 h.symm
                simp [ABPLabel.isVar, hne]
              rw [Finset.sum_congr rfl hterm_eq]
              simp only [hself, ite_true, List.length_cons]
              omega
  have hcard : ((Finset.univ : Finset (Fin (n * n))).filter (fun v => isP v = true)).card = (n * n) / 2 := by
    trans (Finset.univ : Finset (Fin ((n * n) / 2))).card
    . symm
      refine Finset.card_bij (fun a _ => pi.symm (Fin.mk a.val (by omega)))
        (fun a _ => Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) (by simp [isP, a.isLt])))
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (n * n) -> Nat) (pi.symm.injective h)))
        (fun v hv => by
          have hlt : (pi v).val < (n * n) / 2 := by simpa [isP] using (Finset.mem_filter.mp hv).2
          exact Exists.intro (Fin.mk (pi v).val hlt) (Exists.intro (Finset.mem_univ _) (by
            have hpi : Fin.mk (pi v).val (by omega) = pi v := Fin.ext rfl
            rw [hpi, Equiv.symm_apply_apply])))
    . simp [Fintype.card_fin]
  rw [hlen A.edges]
  calc Finset.sum ((Finset.univ : Finset (Fin (n * n))).filter (fun v => isP v = true)) (fun v => A.readCount v)
      <= Finset.sum ((Finset.univ : Finset (Fin (n * n))).filter (fun v => isP v = true)) (fun _ => A.maxRead) :=
        Finset.sum_le_sum (fun v _ => A.readCount_le_maxRead v)
    _ = ((n * n) / 2) * A.maxRead := by simp [hcard]

/-- Unified exponential size and read lower bound for `signedPermPoly` (`permPoly` and `detPoly`)
over EVERY field `F` including characteristic `2`. -/
theorem theorem4_signedPerm_oabp_lb {F : Type*} [Field F] (n k : Nat)
    (hk : k = n / 8 \/ (2 <= n /\ k = max 1 (n / 8)))
    (sgn : Equiv.Perm (Fin n) -> F) (eps : F) (heps : eps * eps = 1)
    (hsgn_unit : forall sigma, IsUnit (sgn sigma))
    (hsgn_flip : forall (col : Fin n -> Fin n -> Bool) (B : Block2R2B n col k) (b : Fin k -> Bool),
      sgn (blockBasePerm B * blockFlipPrefix B b k (Nat.le_refl k)) =
        sgn (blockBasePerm B) * Finset.prod (Finset.univ : Finset (Fin k)) (fun i => if b i then eps else 1))
    (pi : Equiv.Perm (Fin (n * n))) (A : OrderedABP F (n * n))
    (hord : A.IsPiOrdered pi) (heval : A.evalPoly = signedPermPoly F n sgn) :
    2 ^ k <= A.size /\
    2 ^ k <= ((n * n) / 2) * A.maxRead + 1 /\
    2 ^ k - 1 <= n * n * A.maxRead := by
  let col : Fin n -> Fin n -> Bool := fun r c => decide ((pi (matVar n r c)).val < (n * n) / 2)
  cases greedy_2r2b_disjoint n pi k hk with | intro B =>
  have hcut := cut_decomp_rank_le_after_eval A pi hord ((n * n) / 2) (middleSplitEquiv k)
    (block2R2BAssign F B)
    (fun v hlt => by
      have hcol : col ((matVarEquiv n).symm v).1 ((matVarEquiv n).symm v).2 = true := by
        have hmv : matVar n ((matVarEquiv n).symm v).1 ((matVarEquiv n).symm v).2 = v :=
          (matVarEquiv n).apply_symm_apply v
        simp only [col, hmv, decide_eq_true_eq]; exact hlt
      exact (block2R2BAssign_side F B v).1 hcol)
    (fun v hge => by
      have hcol : col ((matVarEquiv n).symm v).1 ((matVarEquiv n).symm v).2 = false := by
        have hmv : matVar n ((matVarEquiv n).symm v).1 ((matVarEquiv n).symm v).2 = v :=
          (matVarEquiv n).apply_symm_apply v
        simp only [col, hmv, decide_eq_false_iff_not]; omega
      exact (block2R2BAssign_side F B v).2 hcol)
  dsimp only at hcut
  rw [heval, aeval_signedPermPoly_block2R2B B sgn (sgn (blockBasePerm B)) eps (hsgn_flip col B)] at hcut
  have hu := partialDerivMat_block2R2B_isUnit B (hsgn_unit (blockBasePerm B)) heps
  have hrank := Matrix.rank_of_isUnit _ hu
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hrank
  rw [hrank] at hcut
  have hread_le := filter_isPEdge_length_le_cut_mul_maxRead A pi
  have hhalf_le : ((n * n) / 2) * A.maxRead <= n * n * A.maxRead :=
    Nat.mul_le_mul_right A.maxRead (Nat.div_le_self (n * n) 2)
  exact And.intro hcut.2 (And.intro (by omega) (by omega))

/-- Theorem 4 for `permPoly F n` (Jansen-Qiao-Sarma 2010, self-contained over every field `F`
including characteristic `2`): any `pi`-ordered ABP computing `perm_n` has size `>= 2 ^ (n / 8)`
and read satisfying `((n * n) / 2) * maxRead + 1 >= 2 ^ (n / 8)` (and `2 ^ max 1 (n / 8)` for `n >= 2`). -/
theorem theorem4_perm_oabp_lb (F : Type*) [Field F] (n : Nat)
    (pi : Equiv.Perm (Fin (n * n))) (A : OrderedABP F (n * n))
    (hord : A.IsPiOrdered pi) (heval : A.evalPoly = permPoly F n) :
    2 ^ (n / 8) <= A.size /\
    2 ^ (n / 8) <= ((n * n) / 2) * A.maxRead + 1 /\
    2 ^ (n / 8) - 1 <= n * n * A.maxRead :=
  theorem4_signedPerm_oabp_lb n (n / 8) (Or.inl rfl) (fun _ => 1) 1 (one_mul 1)
    (fun _ => isUnit_one) (fun _ _ _ => by simp) pi A hord heval

/-- Theorem 4 for `detPoly F n` (Jansen-Qiao-Sarma 2010, self-contained over every field `F`
including characteristic `2`): any `pi`-ordered ABP computing `det_n` has size `>= 2 ^ (n / 8)`
and read satisfying `((n * n) / 2) * maxRead + 1 >= 2 ^ (n / 8)`. -/
theorem theorem4_det_oabp_lb (F : Type*) [Field F] (n : Nat)
    (pi : Equiv.Perm (Fin (n * n))) (A : OrderedABP F (n * n))
    (hord : A.IsPiOrdered pi) (heval : A.evalPoly = detPoly F n) :
    2 ^ (n / 8) <= A.size /\
    2 ^ (n / 8) <= ((n * n) / 2) * A.maxRead + 1 /\
    2 ^ (n / 8) - 1 <= n * n * A.maxRead :=
  theorem4_signedPerm_oabp_lb n (n / 8) (Or.inl rfl)
    (fun sigma => ((Equiv.Perm.sign sigma : Int) : F)) (-1 : F) (by ring)
    (fun sigma => by
      rcases Int.units_eq_one_or (Equiv.Perm.sign sigma) with h | h
      . rw [h]; simp
      . rw [h]; simp)
    (fun _ B b => by
      rw [Equiv.Perm.sign_mul, sign_blockFlipPrefix B b (n / 8) (Nat.le_refl (n / 8))]
      simp only [Units.val_mul, Int.cast_mul]
      congr 1
      have hprod : forall s : Finset (Fin (n / 8)),
          ((Finset.prod s (fun i => if b i then (-1 : Units Int) else 1) : Units Int) : Int) =
            Finset.prod s (fun i => if b i then (-1 : Int) else 1) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih]; cases b a <;> simp
      have hcast : (((Finset.prod (Finset.univ : Finset (Fin (n / 8)))
          (fun i => if b i then (-1 : Units Int) else 1) : Units Int) : Int) : F) =
          Finset.prod Finset.univ (fun i => if b i then (-1 : F) else 1) := by
        rw [hprod, Int.cast_prod]
        exact Finset.prod_congr rfl (fun i _ => by cases b i <;> simp)
      exact hcast)
    pi A hord heval

/-- Unified Theorem 4 packaging both `permPoly F n` and `detPoly F n` (plus the nontrivial
`2 <= n` bound `2 ^ max 1 (n / 8)`) over EVERY field `F` including characteristic `2`. -/
theorem theorem4_perm_and_det_oabp_lb (F : Type*) [Field F] (n : Nat) :
    (forall (pi : Equiv.Perm (Fin (n * n))) (A : OrderedABP F (n * n)),
      A.IsPiOrdered pi -> A.evalPoly = permPoly F n ->
      2 ^ (n / 8) <= A.size /\ 2 ^ (n / 8) <= ((n * n) / 2) * A.maxRead + 1 /\
      2 ^ (n / 8) - 1 <= n * n * A.maxRead) /\
    (forall (pi : Equiv.Perm (Fin (n * n))) (A : OrderedABP F (n * n)),
      A.IsPiOrdered pi -> A.evalPoly = detPoly F n ->
      2 ^ (n / 8) <= A.size /\ 2 ^ (n / 8) <= ((n * n) / 2) * A.maxRead + 1 /\
      2 ^ (n / 8) - 1 <= n * n * A.maxRead) /\
    (2 <= n -> forall (pi : Equiv.Perm (Fin (n * n))) (A : OrderedABP F (n * n)),
      A.IsPiOrdered pi -> (A.evalPoly = permPoly F n \/ A.evalPoly = detPoly F n) ->
      2 ^ max 1 (n / 8) <= A.size /\ 2 ^ max 1 (n / 8) <= ((n * n) / 2) * A.maxRead + 1) := by
  refine And.intro (fun pi A hord hev => theorem4_perm_oabp_lb F n pi A hord hev)
    (And.intro (fun pi A hord hev => theorem4_det_oabp_lb F n pi A hord hev) ?_)
  intro hn2 pi A hord hev
  cases hev with
  | inl hp =>
      have h := theorem4_signedPerm_oabp_lb n (max 1 (n / 8)) (Or.inr (And.intro hn2 rfl))
        (fun _ => 1) 1 (one_mul 1) (fun _ => isUnit_one) (fun _ _ _ => by simp) pi A hord hp
      exact And.intro h.1 h.2.1
  | inr hd =>
      have h := theorem4_signedPerm_oabp_lb n (max 1 (n / 8)) (Or.inr (And.intro hn2 rfl))
        (fun sigma => ((Equiv.Perm.sign sigma : Int) : F)) (-1 : F) (by ring)
        (fun sigma => by rcases Int.units_eq_one_or (Equiv.Perm.sign sigma) with h | h <;> simp [h])
        (fun _ B b => by
          rw [Equiv.Perm.sign_mul, sign_blockFlipPrefix B b (max 1 (n / 8)) (Nat.le_refl _)]
          simp only [Units.val_mul, Int.cast_mul]; congr 1
          have hprod : forall s : Finset (Fin (max 1 (n / 8))),
              ((Finset.prod s (fun i => if b i then (-1 : Units Int) else 1) : Units Int) : Int) =
                Finset.prod s (fun i => if b i then (-1 : Int) else 1) := by
            intro s; classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert a t ha ih =>
                rw [Finset.prod_insert ha, Finset.prod_insert ha, Units.val_mul, ih]
                cases b a <;> simp
          rw [hprod, Int.cast_prod]
          exact Finset.prod_congr rfl (fun i _ => by cases b i <;> simp))
        pi A hord hd
      exact And.intro h.1 h.2.1

end PermDetLowerBounds

end PNP.JansenQS10OddIntervalAndPermDetLB
