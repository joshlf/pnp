/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Roots
import PNP.ChistikovV19WidthLowerBoundTheorem
import PNP.ChistikovV19OCASCCCore

/-!
# Width-Parameterized and Quasi-Polynomial Lower Bounds for Parikh-Equivalent NFAs

This module (`M3b`) completes the one-counter automaton to nondeterministic finite automaton
(`1-OCA -> NFA`) Parikh-image state lower bound of Dmitry Chistikov and Mikhail Vyalyi,
*"Re-pairing brackets"* (*35th ACM/IEEE LICS 2020*, pp. 312-326,
`doi:10.1145/3373718.3394752`; full 54-page version `arXiv:1904.08402v1`), building on
`PNP.ChistikovV19WidthLowerBoundTheorem` (`M2b`) and `PNP.ChistikovV19OCASCCCore` (`M3a`):

1. **Bertrand-Free `GaloisField 2 r` Low-Overlap Polynomial Family (`Section 1`):**
   - Replaces Bertrand's postulate and odd-cardinality prime-field subsets (`m = p - 1`) with an
     explicit family over `GaloisField 2 r` (`q = 2 ^ r`), choosing an evaluation domain `D` of
     exact even cardinality `sigma.length - 2 <= 2 ^ r` via `Finset.exists_subset_card_eq`.
   - Embeds `GaloisField 2 r x GaloisField 2 r` injectively into `{1, ..., n / 2 - 2}` whenever
     `(2 ^ r) ^ 2 <= n / 2 - 2`, producing `(2 ^ r) ^ d` subsets `F_P` of `Fin (n / 2)` of exact
     cardinality `sigma.length` containing `0` and `n / 2 - 1` with pairwise intersection at most
     `d + 1` (using `Polynomial.card_roots'`).
2. **`Theorem 5` and `Corollary 2` (`Section 2`):**
   - **`thm5_oca_nfa_width_lower_bound`:** for any even `n`, `1 <= r`, `(2 ^ r) ^ 2 <= n / 2 - 2`,
     nonempty Dyck word `sigma` with `sigma.length <= 2 ^ r + 2`, and degree bound
     `d + 1 < wordWidth sigma`, every `RS59NFA` `A` with `NFAHasUniversalParikhImage n A` has
     at least `(2 ^ r) ^ d` states (plus explicit specialization `d = (2 * wordWidth sigma - 1) / 3 - 2`).
   - **`cor2_oca_nfa_quasipoly_lower_bound`:** instantiates `Theorem 5` with
     `thm4_wordYHard_asymptotic_witness`, proving that for every even `n >= 2 ^ (2 ^ 22)` every
     Parikh-equivalent `RS59NFA` for `U_n` has at least `(2 ^ r) ^ (ell / 5 - 2)` states where
     `n <= 16 * (2 ^ r) ^ 2` and `ell = Nat.sqrt (Nat.log 2 n / (4 * Nat.log 2 (Nat.log 2 n)))`,
     yielding `cor2_oca_nfa_no_poly_translation` against the `(n + 2)`-state `universalOCA n`.
-/

set_option autoImplicit false

namespace PNP.ChistikovV19OCAParikhNFATheorem

open PNP.ChistikovV19RepairingCore
open PNP.ChistikovV19WidthLowerBoundTheorem
open PNP.ChistikovV19OCASCCCore
open PNP.Parikh66CFGSemilinearCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Bertrand-Free `GaloisField 2 r` Low-Overlap Polynomial Family -/

private theorem half_ge_of_sq_le {n r : Nat} (hq2 : (2 ^ r) ^ 2 <= n / 2 - 2) :
    (2 ^ r) ^ 2 + 2 <= n / 2 /\ 3 <= n / 2 := by
  have hq2_pos : 1 <= (2 ^ r) ^ 2 := Nat.one_le_pow 2 (2 ^ r) (Nat.pow_pos (by decide))
  have h1 : 1 <= n / 2 - 2 := le_trans hq2_pos hq2
  have h2 : 2 <= n / 2 := Nat.le_of_not_lt (fun hlt => by
    have hz := Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
    linarith)
  have hsub : n / 2 - 2 + 2 = n / 2 := Nat.sub_add_cancel h2
  exact And.intro (by linarith) (by linarith)

/-- `Nat.card` of the finite field `GaloisField 2 r` equals `2 ^ r` for every `r >= 1`. -/
theorem gf2_nat_card {r : Nat} (hr : 1 <= r) :
    Nat.card (GaloisField 2 r) = 2 ^ r :=
  GaloisField.card 2 r (Nat.ne_of_gt hr)

/-- Polynomial over `GaloisField 2 r` of degree strictly below `d` determined by coefficient
vector `c : Fin d -> GaloisField 2 r`. -/
noncomputable def gfPolyOfCoeffs {r d : Nat} (c : Fin d -> GaloisField 2 r) :
    Polynomial (GaloisField 2 r) :=
  (Finset.univ : Finset (Fin d)).sum (fun i => Polynomial.C (c i) * Polynomial.X ^ i.val)

/-- Extracting the `i`-th coefficient of `gfPolyOfCoeffs c` recovers `c i`. -/
theorem gfPolyOfCoeffs_coeff {r d : Nat} (c : Fin d -> GaloisField 2 r) (i : Fin d) :
    (gfPolyOfCoeffs c).coeff i.val = c i := by
  unfold gfPolyOfCoeffs
  rw [Polynomial.finsetSum_coeff]
  have hcongr : (Finset.univ : Finset (Fin d)).sum
      (fun j => (Polynomial.C (c j) * Polynomial.X ^ j.val).coeff i.val) =
      (Finset.univ : Finset (Fin d)).sum (fun j => if j = i then c i else 0) := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hji : j = i
    . subst hji; simp
    . have hval : Not (i.val = j.val) := fun hv => hji (Fin.ext hv.symm)
      simp only [hji, hval, ite_false]
  rw [hcongr, Finset.sum_ite_eq']
  simp

/-- The map `c |-> gfPolyOfCoeffs c` is injective. -/
theorem gfPolyOfCoeffs_injective {r d : Nat} :
    Function.Injective (@gfPolyOfCoeffs r d) := by
  intro c1 c2 h
  funext i
  have hc := congrArg (fun p => Polynomial.coeff p i.val) h
  rw [gfPolyOfCoeffs_coeff, gfPolyOfCoeffs_coeff] at hc
  exact hc

/-- For `1 <= d`, every `gfPolyOfCoeffs c` has `natDegree <= d - 1`. -/
theorem gfPolyOfCoeffs_natDegree_le {r d : Nat} (_hd : 1 <= d)
    (c : Fin d -> GaloisField 2 r) : (gfPolyOfCoeffs c).natDegree <= d - 1 := by
  unfold gfPolyOfCoeffs
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (fun i _ => ?_)
  exact le_trans (Polynomial.natDegree_C_mul_X_pow_le (c i) i.val) (Nat.le_sub_one_of_lt i.isLt)

/-- Two distinct coefficient tuples `c1 != c2` (`1 <= d`) yield polynomials whose difference
is nonzero and has at most `d - 1` roots in `GaloisField 2 r`. -/
theorem gfPolyOfCoeffs_sub_roots_le {r d : Nat} (hd : 1 <= d)
    {c1 c2 : Fin d -> GaloisField 2 r} (hne : Not (c1 = c2)) :
    letI := Classical.decEq (GaloisField 2 r)
    ((gfPolyOfCoeffs c1 - gfPolyOfCoeffs c2).roots.toFinset).card <= d - 1 := by
  classical
  have h1 := Multiset.toFinset_card_le (gfPolyOfCoeffs c1 - gfPolyOfCoeffs c2).roots
  have h2 := Polynomial.card_roots' (gfPolyOfCoeffs c1 - gfPolyOfCoeffs c2)
  have h3 := Polynomial.natDegree_sub_le (gfPolyOfCoeffs c1) (gfPolyOfCoeffs c2)
  have h4 := gfPolyOfCoeffs_natDegree_le hd c1
  have h5 := gfPolyOfCoeffs_natDegree_le hd c2
  have _hne' : Not (gfPolyOfCoeffs c1 - gfPolyOfCoeffs c2 = 0) := fun hz =>
    hne (gfPolyOfCoeffs_injective (sub_eq_zero.mp hz))
  exact le_trans h1 (le_trans h2 (le_trans h3 (max_le h4 h5)))

/-- Embedding of `GaloisField 2 r x GaloisField 2 r` into `{1, ..., n / 2 - 2} <= Fin (n / 2)`
via a chosen enumeration `e : Equiv (GaloisField 2 r) (Fin (2 ^ r))`. -/
def gfEmbed {n r : Nat} (hq2 : (2 ^ r) ^ 2 <= n / 2 - 2)
    (e : Equiv (GaloisField 2 r) (Fin (2 ^ r))) (x y : GaloisField 2 r) : Fin (n / 2) :=
  Fin.mk (1 + (e x).val * (2 ^ r) + (e y).val) (by
    have hhalf := (half_ge_of_sq_le hq2).1
    have hq_pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    have hx_le : (e x).val + 1 <= 2 ^ r := (e x).isLt
    have hy_lt : (e y).val < 2 ^ r := (e y).isLt
    have hmul : (e x).val * 2 ^ r + 2 ^ r <= 2 ^ r * 2 ^ r := by
      have := Nat.mul_le_mul_right (2 ^ r) hx_le
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    have hsq : 2 ^ r * 2 ^ r = (2 ^ r) ^ 2 := (Nat.pow_two (2 ^ r)).symm
    linarith)

/-- The embedding `gfEmbed` is injective on pairs `(x, y)`. -/
theorem gfEmbed_injective {n r : Nat} (hq2 : (2 ^ r) ^ 2 <= n / 2 - 2)
    (e : Equiv (GaloisField 2 r) (Fin (2 ^ r))) {x1 y1 x2 y2 : GaloisField 2 r}
    (heq : gfEmbed hq2 e x1 y1 = gfEmbed hq2 e x2 y2) : x1 = x2 /\ y1 = y2 := by
  have hval := congrArg Fin.val heq
  change 1 + (e x1).val * 2 ^ r + (e y1).val = 1 + (e x2).val * 2 ^ r + (e y2).val at hval
  have hsum : (e x1).val * 2 ^ r + (e y1).val = (e x2).val * 2 ^ r + (e y2).val := by linarith
  have hq_pos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hdiv1 : ((e x1).val * 2 ^ r + (e y1).val) / 2 ^ r = (e x1).val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt (e y1).isLt, Nat.zero_add]
  have hdiv2 : ((e x2).val * 2 ^ r + (e y2).val) / 2 ^ r = (e x2).val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ hq_pos, Nat.div_eq_of_lt (e y2).isLt, Nat.zero_add]
  have hmod1 : ((e x1).val * 2 ^ r + (e y1).val) % 2 ^ r = (e y1).val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (e y1).isLt]
  have hmod2 : ((e x2).val * 2 ^ r + (e y2).val) % 2 ^ r = (e y2).val := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (e y2).isLt]
  have hex : e x1 = e x2 := Fin.ext (by rw [<- hdiv1, <- hdiv2, hsum])
  have hey : e y1 = e y2 := Fin.ext (by rw [<- hmod1, <- hmod2, hsum])
  exact And.intro (e.injective hex) (e.injective hey)

/-- Every embedded value `gfEmbed ... x y` lies strictly between `0` and `n / 2 - 1`. -/
theorem gfEmbed_bounds {n r : Nat} (hq2 : (2 ^ r) ^ 2 <= n / 2 - 2)
    (e : Equiv (GaloisField 2 r) (Fin (2 ^ r))) (x y : GaloisField 2 r) :
    1 <= (gfEmbed hq2 e x y).val /\ (gfEmbed hq2 e x y).val < n / 2 - 1 := by
  have hhalf := half_ge_of_sq_le hq2
  have hsub1 : n / 2 - 1 + 1 = n / 2 := Nat.sub_add_cancel (by linarith)
  have hx_le : (e x).val + 1 <= 2 ^ r := (e x).isLt
  have hy_lt : (e y).val < 2 ^ r := (e y).isLt
  have hmul : (e x).val * 2 ^ r + 2 ^ r <= 2 ^ r * 2 ^ r := by
    have := Nat.mul_le_mul_right (2 ^ r) hx_le
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  have hsq : 2 ^ r * 2 ^ r = (2 ^ r) ^ 2 := (Nat.pow_two (2 ^ r)).symm
  change 1 <= 1 + (e x).val * 2 ^ r + (e y).val /\ 1 + (e x).val * 2 ^ r + (e y).val < n / 2 - 1
  exact And.intro (by rw [Nat.add_assoc]; exact Nat.le_add_right 1 _) (by linarith)

/-- Subset `F_P <= Fin (n / 2)` built from the graph of polynomial `gfPolyOfCoeffs c` restricted
to `D <= GaloisField 2 r`, augmented with the endpoints `0` and `n / 2 - 1`. -/
noncomputable def gfFamilySet {n r d : Nat} (hq2 : (2 ^ r) ^ 2 <= n / 2 - 2)
    (e : Equiv (GaloisField 2 r) (Fin (2 ^ r))) (D : Finset (GaloisField 2 r))
    (c : Fin d -> GaloisField 2 r) : Finset (Fin (n / 2)) :=
  have hn_pos : 0 < n / 2 := by linarith [(half_ge_of_sq_le hq2).2]
  let z0 : Fin (n / 2) := Fin.mk 0 hn_pos
  let zL : Fin (n / 2) := Fin.mk (n / 2 - 1) (Nat.sub_lt hn_pos (by decide : 0 < 1))
  insert z0 (insert zL (D.image (fun x => gfEmbed hq2 e x ((gfPolyOfCoeffs c).eval x))))

/-- Every `gfFamilySet` contains `0` and `n / 2 - 1`, and has exact cardinality `D.card + 2`. -/
theorem gfFamilySet_props {n r d : Nat} (hq2 : (2 ^ r) ^ 2 <= n / 2 - 2)
    (e : Equiv (GaloisField 2 r) (Fin (2 ^ r))) (D : Finset (GaloisField 2 r))
    (c : Fin d -> GaloisField 2 r) :
    have hn_pos : 0 < n / 2 := by linarith [(half_ge_of_sq_le hq2).2]
    (gfFamilySet hq2 e D c).card = D.card + 2 /\
    Membership.mem (gfFamilySet hq2 e D c) (Fin.mk 0 hn_pos) /\
    Membership.mem (gfFamilySet hq2 e D c)
      (Fin.mk (n / 2 - 1) (Nat.sub_lt hn_pos (by decide : 0 < 1))) := by
  have hn_ge3 : 3 <= n / 2 := (half_ge_of_sq_le hq2).2
  have hn_pos : 0 < n / 2 := by linarith
  have hsub1 : n / 2 - 1 + 1 = n / 2 := Nat.sub_add_cancel hn_pos
  let z0 : Fin (n / 2) := Fin.mk 0 hn_pos
  let zL : Fin (n / 2) := Fin.mk (n / 2 - 1) (Nat.sub_lt hn_pos (by decide : 0 < 1))
  let img := D.image (fun x => gfEmbed hq2 e x ((gfPolyOfCoeffs c).eval x))
  have hz0_ne_zL : Not (z0 = zL) := fun h => by
    have hv := congrArg Fin.val h
    dsimp only [z0, zL] at hv
    linarith
  have hz0_not_img : Not (Membership.mem img z0) := fun hm => by
    cases Finset.mem_image.mp hm with | intro x hx =>
    have hb := (gfEmbed_bounds hq2 e x ((gfPolyOfCoeffs c).eval x)).1
    have hv := congrArg Fin.val hx.2
    dsimp only [z0] at hv
    linarith
  have hzL_not_img : Not (Membership.mem img zL) := fun hm => by
    cases Finset.mem_image.mp hm with | intro x hx =>
    have hb := (gfEmbed_bounds hq2 e x ((gfPolyOfCoeffs c).eval x)).2
    have hv := congrArg Fin.val hx.2
    dsimp only [zL] at hv
    linarith
  have hz0_not_ins : Not (Membership.mem (insert zL img) z0) := fun hm => by
    rcases Finset.mem_insert.mp hm with h | h
    . exact hz0_ne_zL h
    . exact hz0_not_img h
  have hinj : Function.Injective (fun x => gfEmbed hq2 e x ((gfPolyOfCoeffs c).eval x)) :=
    fun x1 x2 heq => (gfEmbed_injective hq2 e heq).1
  have himg_card : img.card = D.card := Finset.card_image_of_injective D hinj
  have hcard : (gfFamilySet hq2 e D c).card = D.card + 2 := by
    change (insert z0 (insert zL img)).card = D.card + 2
    rw [Finset.card_insert_of_notMem hz0_not_ins, Finset.card_insert_of_notMem hzL_not_img, himg_card]
  refine And.intro hcard (And.intro (Finset.mem_insert_self _ _) ?_)
  exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

/-- For `1 <= d` and `c1 != c2`, any two distinct subsets `gfFamilySet ... c1` and
`gfFamilySet ... c2` intersect in at most `d + 1` elements (`2` endpoints plus `<= d - 1` roots
of `gfPolyOfCoeffs c1 - gfPolyOfCoeffs c2`). -/
theorem gfFamilySet_inter_card_le {n r d : Nat} (hd : 1 <= d)
    (hq2 : (2 ^ r) ^ 2 <= n / 2 - 2) (e : Equiv (GaloisField 2 r) (Fin (2 ^ r)))
    (D : Finset (GaloisField 2 r)) {c1 c2 : Fin d -> GaloisField 2 r} (hne : Not (c1 = c2)) :
    (Inter.inter (gfFamilySet hq2 e D c1) (gfFamilySet hq2 e D c2)).card <= d + 1 := by
  classical
  have hn_pos : 0 < n / 2 := by linarith [(half_ge_of_sq_le hq2).2]
  let z0 : Fin (n / 2) := Fin.mk 0 hn_pos
  let zL : Fin (n / 2) := Fin.mk (n / 2 - 1) (Nat.sub_lt hn_pos (by decide : 0 < 1))
  let P1 := gfPolyOfCoeffs c1
  let P2 := gfPolyOfCoeffs c2
  let R := (P1 - P2).roots.toFinset
  have hpne : Not (P1 - P2 = 0) := fun hz =>
    hne (gfPolyOfCoeffs_injective (sub_eq_zero.mp hz))
  let Rimg := R.image (fun x => gfEmbed hq2 e x (P1.eval x))
  have hsub : Inter.inter (gfFamilySet hq2 e D c1) (gfFamilySet hq2 e D c2) <=
      insert z0 (insert zL Rimg) := by
    intro u hu
    have hu1 := (Finset.mem_inter.mp hu).1
    have hu2 := (Finset.mem_inter.mp hu).2
    rcases Finset.mem_insert.mp hu1 with rfl | hu1'
    . exact Finset.mem_insert_self _ _
    . rcases Finset.mem_insert.mp hu1' with rfl | him1
      . exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      . rcases Finset.mem_insert.mp hu2 with hz0 | hu2'
        . rw [hz0]
          exact Finset.mem_insert_self _ _
        . rcases Finset.mem_insert.mp hu2' with hzL | him2
          . rw [hzL]
            exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          . refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
            cases Finset.mem_image.mp him1 with | intro x1 hx1 =>
            cases Finset.mem_image.mp him2 with | intro x2 hx2 =>
            have heq := gfEmbed_injective hq2 e (hx1.2.trans hx2.2.symm)
            have hroot : (P1 - P2).IsRoot x1 := by
              change (P1 - P2).eval x1 = 0
              rw [Polynomial.eval_sub]
              have hev : P1.eval x1 = P2.eval x1 := by
                have h2 := heq.2; rw [<- heq.1] at h2; exact h2
              rw [hev, sub_self]
            have hx1R : Membership.mem R x1 :=
              Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr hroot)
            exact Finset.mem_image.mpr (Exists.intro x1 (And.intro hx1R hx1.2))
  have hRimg_card : Rimg.card <= R.card := Finset.card_image_le
  have hR_card : R.card <= d - 1 := gfPolyOfCoeffs_sub_roots_le hd hne
  have hins1 : (insert zL Rimg).card <= Rimg.card + 1 := Finset.card_insert_le _ _
  have hins0 : (insert z0 (insert zL Rimg)).card <= (insert zL Rimg).card + 1 := Finset.card_insert_le _ _
  have hle := Finset.card_le_card hsub
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  linarith

/-- Pure-`Nat` Nisan-Wigderson low-overlap family existence theorem over `GaloisField 2 r`:
for even `n`, `r >= 1`, `(2 ^ r) ^ 2 <= n / 2 - 2`, and `2 <= m <= 2 ^ r + 2`, there exists a
family of `(2 ^ r) ^ d` subsets of `Fin (n / 2)` each of exact cardinality `m` containing `0` and
`n / 2 - 1` whose pairwise intersections have cardinality at most `d + 1`. -/
theorem exists_lowOverlap_family {n r d m : Nat}
    (hr : 1 <= r) (hq2 : (2 ^ r) ^ 2 <= n / 2 - 2)
    (hm2 : 2 <= m) (hm_le : m <= 2 ^ r + 2) :
    have hn_pos : 0 < n / 2 := by linarith [(half_ge_of_sq_le hq2).2]
    Exists (fun fam : (Fin d -> Fin (2 ^ r)) -> Finset (Fin (n / 2)) =>
      (forall c : Fin d -> Fin (2 ^ r),
        (fam c).card = m /\
        Membership.mem (fam c) (Fin.mk 0 hn_pos) /\
        Membership.mem (fam c) (Fin.mk (n / 2 - 1) (Nat.sub_lt hn_pos (by decide : 0 < 1)))) /\
      (forall c1 c2 : Fin d -> Fin (2 ^ r), Not (c1 = c2) ->
        (Inter.inter (fam c1) (fam c2)).card <= d + 1)) := by
  let _instFin : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have hcard_gf : Fintype.card (GaloisField 2 r) = 2 ^ r := by
    rw [<- Nat.card_eq_fintype_card]
    exact gf2_nat_card hr
  let e : Equiv (GaloisField 2 r) (Fin (2 ^ r)) :=
    (Fintype.equivFin (GaloisField 2 r)).trans (Equiv.cast (congrArg Fin hcard_gf))
  have hm_sub : m - 2 <= (Finset.univ : Finset (GaloisField 2 r)).card := by
    rw [Finset.card_univ, hcard_gf]
    have hsubm : m - 2 + 2 = m := Nat.sub_add_cancel hm2
    linarith
  cases Finset.exists_subset_card_eq hm_sub with | intro D hD =>
  let fam : (Fin d -> Fin (2 ^ r)) -> Finset (Fin (n / 2)) :=
    fun c => gfFamilySet hq2 e D (fun i => e.symm (c i))
  refine Exists.intro fam (And.intro (fun c => ?_) (fun c1 c2 hne => ?_))
  . have hp := gfFamilySet_props hq2 e D (fun i => e.symm (c i))
    have hm_eq : m - 2 + 2 = m := Nat.sub_add_cancel hm2
    have hcard : (fam c).card = m := by
      change (gfFamilySet hq2 e D (fun i => e.symm (c i))).card = m
      rw [hp.1, hD.2, hm_eq]
    exact And.intro hcard (And.intro hp.2.1 hp.2.2)
  . cases Nat.eq_or_lt_of_le (Nat.zero_le d) with
    | inl hd0 =>
      subst hd0
      exact False.elim (hne (funext (fun i => Fin.elim0 i)))
    | inr hd_pos =>
      have hne' : Not ((fun i : Fin d => e.symm (c1 i)) = (fun i : Fin d => e.symm (c2 i))) := by
        intro heq
        apply hne
        funext i
        exact e.symm.injective (congrFun heq i)
      exact gfFamilySet_inter_card_le hd_pos hq2 e D hne'

/-! ## Section 2: `Theorem 5` and `Corollary 2` (`1-OCA -> NFA` State Lower Bounds) -/

private theorem scc_injection_lower_bound {Q : Type} [Fintype Q] [DecidableEq Q]
    {n r d bMin : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hn_even : 2 * (n / 2) = n) (hn2 : 2 <= n) (hr : 1 <= r)
    (hq2 : (2 ^ r) ^ 2 <= n / 2 - 2) {sigma : List Bool}
    (hdyck : IsDyck sigma) (hne : Not (sigma = [])) (hsig_le : sigma.length <= 2 ^ r + 2)
    (hd_lt : d + 1 < bMin)
    (hex_scc : forall (F : Finset (Fin (n / 2))) (hFcard : F.card = sigma.length),
      Membership.mem F (Fin.mk 0 (by linarith)) ->
      Membership.mem F (Fin.mk (n / 2 - 1) (Nat.sub_lt (by linarith) (by decide : 0 < 1))) ->
      Exists (fun v : SCC A =>
        sccB A v <= cfSet hn_even F sigma hFcard /\ bMin <= (sccB A v).card)) :
    (2 ^ r) ^ d <= Fintype.card Q := by
  classical
  have hends := isDyck_endpoints hdyck hne
  cases exists_lowOverlap_family (n := n) (d := d) hr hq2 hends.1 hsig_le with | intro fam hfam =>
  let g : (Fin d -> Fin (2 ^ r)) -> SCC A := fun c =>
    Classical.choose (hex_scc (fam c) (hfam.1 c).1 (hfam.1 c).2.1 (hfam.1 c).2.2)
  have hg_inj : Function.Injective g := by
    intro c1 c2 heq
    apply Classical.byContradiction
    intro hne_c
    let v : SCC A := g c1
    have hv1 := Classical.choose_spec (hex_scc (fam c1) (hfam.1 c1).1 (hfam.1 c1).2.1 (hfam.1 c1).2.2)
    have hv2 := Classical.choose_spec (hex_scc (fam c2) (hfam.1 c2).1 (hfam.1 c2).2.1 (hfam.1 c2).2.2)
    change sccB A v <= cfSet hn_even (fam c1) sigma (hfam.1 c1).1 /\ bMin <= (sccB A v).card at hv1
    have hv2' : sccB A v <= cfSet hn_even (fam c2) sigma (hfam.1 c2).1 := by
      change sccB A (g c1) <= _
      rw [heq]
      exact hv2.1
    have hsub_cf : sccB A v <=
        Inter.inter (cfSet hn_even (fam c1) sigma (hfam.1 c1).1)
          (cfSet hn_even (fam c2) sigma (hfam.1 c2).1) :=
      Finset.subset_inter hv1.1 hv2'
    have hcard_b := Finset.card_le_card hsub_cf
    have hcf_inter := cfSet_inter_card_le hn_even (hfam.1 c1).1 (hfam.1 c2).1
    have hfam_inter := hfam.2 c1 c2 hne_c
    linarith
  have hcard_dom : Fintype.card (Fin d -> Fin (2 ^ r)) = (2 ^ r) ^ d := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h1 : Fintype.card (Fin d -> Fin (2 ^ r)) <= Fintype.card (SCC A) :=
    Fintype.card_le_of_injective g hg_inj
  rw [hcard_dom] at h1
  exact le_trans h1 (card_scc_le_card_states A)

/-- `Theorem 5` (`OCA2NFA` of Chistikov & Vyalyi 2020): for any even `n`, `r >= 1` (`q = 2 ^ r`),
`(2 ^ r) ^ 2 <= n / 2 - 2`, nonempty Dyck word `sigma` with `sigma.length <= 2 ^ r + 2`, and
parameter `d` with `d + 1 < wordWidth sigma`, every `RS59NFA` `A` whose language has Parikh image
`U_n` satisfies `(2 ^ r) ^ d <= Fintype.card Q`. -/
theorem thm5_oca_nfa_width_lower_bound {Q : Type} [Fintype Q] [DecidableEq Q]
    {n r d : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) (hn_even : 2 * (n / 2) = n) (hr : 1 <= r)
    (hq2 : (2 ^ r) ^ 2 <= n / 2 - 2) {sigma : List Bool}
    (hdyck : IsDyck sigma) (hne : Not (sigma = [])) (hsig_le : sigma.length <= 2 ^ r + 2)
    (hd_lt : d + 1 < wordWidth sigma) :
    (2 ^ r) ^ d <= Fintype.card Q := by
  have hn2 : 2 <= n := by linarith [(half_ge_of_sq_le hq2).2]
  refine scc_injection_lower_bound (A := A) hn_even hn2 hr hq2 hdyck hne hsig_le hd_lt ?_
  intro F hFcard hF0 hFlast
  cases claim43_exists_large_scc hA hn_even hn2 hdyck hne hFcard hF0 hFlast with | intro v hv =>
  exact Exists.intro v (And.intro hv.1 hv.2.1)

/-- Explicit `(2 / 3)`-repaired specialization of `Theorem 5` using the `[E1, E2]` degree cap
`d = (2 * wordWidth sigma - 1) / 3 - 2` and `2 * wordWidth sigma <= 3 * (sccB A v).card`. -/
theorem thm5_oca_nfa_e1_repaired_bound {Q : Type} [Fintype Q] [DecidableEq Q]
    {n r : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hA : NFAHasUniversalParikhImage n A) (hn_even : 2 * (n / 2) = n) (hr : 1 <= r)
    (hq2 : (2 ^ r) ^ 2 <= n / 2 - 2) {sigma : List Bool}
    (hdyck : IsDyck sigma) (hne : Not (sigma = [])) (hsig_le : sigma.length <= 2 ^ r + 2) :
    (2 ^ r) ^ ((2 * wordWidth sigma - 1) / 3 - 2) <= Fintype.card Q := by
  have hn2 : 2 <= n := by linarith [(half_ge_of_sq_le hq2).2]
  let d := (2 * wordWidth sigma - 1) / 3 - 2
  by_cases hw5 : wordWidth sigma < 5
  . have hd0 : d = 0 := by
      dsimp only [d]
      have h1 : 2 * wordWidth sigma - 1 < 9 := by
        cases hw0 : wordWidth sigma with
        | zero => simp
        | succ w' =>
          have hsub : 2 * (w' + 1) - 1 + 1 = 2 * (w' + 1) := Nat.sub_add_cancel (by linarith)
          linarith
      have h2 : (2 * wordWidth sigma - 1) / 3 <= 2 :=
        Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
      exact Nat.sub_eq_zero_of_le h2
    change (2 ^ r) ^ d <= Fintype.card Q
    rw [hd0, Nat.pow_zero]
    have hhalf_ge3 : 3 <= n / 2 := (half_ge_of_sq_le hq2).2
    have hhalf_pos : 0 < n / 2 := by linarith
    let F0 : Finset (Fin (n / 2)) :=
      insert (Fin.mk 0 hhalf_pos)
        ({Fin.mk (n / 2 - 1) (Nat.sub_lt hhalf_pos (by decide : 0 < 1))} : Finset (Fin (n / 2)))
    have hz_ne : Not (Fin.mk 0 hhalf_pos = Fin.mk (n / 2 - 1) (Nat.sub_lt hhalf_pos (by decide : 0 < 1))) := by
      intro h; have := congrArg Fin.val h; dsimp only at this
      have hsub : n / 2 - 1 + 1 = n / 2 := Nat.sub_add_cancel (by linarith)
      linarith
    have hF0_card : F0.card = ([true, false] : List Bool).length := by
      dsimp only [F0]
      rw [Finset.card_insert_of_notMem (by simp [hz_ne]), Finset.card_singleton]
      rfl
    have hdyck0 : IsDyck [true, false] := isDyck_wrap isDyck_nil
    cases claim43_exists_large_scc hA hn_even hn2 hdyck0 (by decide) hF0_card
        (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) with
    | intro v _ =>
      have hpos_scc : 1 <= Fintype.card (SCC A) := Fintype.card_pos_iff.mpr (Nonempty.intro v)
      exact le_trans hpos_scc (card_scc_le_card_states A)
  . have hw5_ge : 5 <= wordWidth sigma := not_lt.mp hw5
    have hsub_w : 2 * wordWidth sigma - 1 + 1 = 2 * wordWidth sigma := Nat.sub_add_cancel (by linarith)
    let bMin := (2 * wordWidth sigma + 2) / 3
    have hb_ge3 : 3 <= (2 * wordWidth sigma - 1) / 3 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by linarith)
    have hd_sub : d + 2 = (2 * wordWidth sigma - 1) / 3 := Nat.sub_add_cancel (by linarith)
    have h3d : 3 * (d + 1) < 2 * wordWidth sigma := by
      have hdiv := Nat.mul_div_le (2 * wordWidth sigma - 1) 3
      linarith
    have hb_mul : 3 * bMin <= 2 * wordWidth sigma + 2 := Nat.mul_div_le (2 * wordWidth sigma + 2) 3
    have hb_ge : 2 * wordWidth sigma <= 3 * bMin := by
      have hmod : 2 * wordWidth sigma + 2 < 3 * (bMin + 1) :=
        Nat.lt_mul_div_succ (2 * wordWidth sigma + 2) (by decide : 0 < 3)
      linarith
    have hd_lt : d + 1 < bMin := by
      apply Classical.byContradiction; intro hge
      have hle : bMin <= d + 1 := not_lt.mp hge
      have : 3 * bMin <= 3 * (d + 1) := Nat.mul_le_mul_left 3 hle
      linarith
    refine scc_injection_lower_bound (A := A) hn_even hn2 hr hq2 hdyck hne hsig_le hd_lt ?_
    intro F hFcard hF0 hFlast
    cases claim43_exists_large_scc hA hn_even hn2 hdyck hne hFcard hF0 hFlast with | intro v hv =>
    refine Exists.intro v (And.intro hv.1 ?_)
    have h3b : 3 * bMin < 3 * (sccB A v).card + 3 := by linarith [hv.2.2]
    exact Nat.lt_succ_iff.mp (by nlinarith)

/-- Parameterized `Corollary 2` witness form: for any `ell >= 128`, `r >= 1` with
`3 * (ell ^ ell) ^ ell <= 2 ^ r`, and even `n` with `(2 ^ r) ^ 2 <= n / 2 - 2`,
the `(n + 2)`-state `universalOCA n` recognizes a language with Parikh image `U_n`, while
every Parikh-equivalent `RS59NFA` `A` has at least `(2 ^ r) ^ (ell / 5 - 2)` states. -/
theorem cor2_oca_nfa_param_witness {Q : Type} [Fintype Q] [DecidableEq Q]
    {ell r n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hell : 128 <= ell) (hr : 1 <= r) (hq_ell : 3 * (ell ^ ell) ^ ell <= 2 ^ r)
    (hn_even : 2 * (n / 2) = n) (hq2 : (2 ^ r) ^ 2 <= n / 2 - 2)
    (hA : NFAHasUniversalParikhImage n A) :
    Exists (fun hn2 : 2 <= n =>
      Fintype.card (Fin (n + 2)) = n + 2 /\
      (forall v, InUniversalOCASet n v <->
        Exists (fun w => (universalOCA n hn2).accepts w /\ parikhVec w = v)) /\
      (2 ^ r) ^ (ell / 5 - 2) <= Fintype.card Q) := by
  have hn2 : 2 <= n := by linarith [(half_ge_of_sq_le hq2).2]
  have hw := thm4_wordYHard_asymptotic_witness hell
  have hne : Not (wordYHard ell = []) := fun h0 => by
    have hlen := hw.2.2.2.1
    rw [h0, List.length_nil] at hlen
    have hpow : 1 <= 2 ^ (Nat.log 2 (ell ^ ell) * ell) := Nat.one_le_pow _ _ (by decide)
    linarith
  have hsig_le : (wordYHard ell).length <= 2 ^ r + 2 := le_trans hw.2.2.2.2 (by linarith)
  have hell5 : 25 <= ell / 5 := (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr (by linarith)
  have hsub5 : ell / 5 - 2 + 2 = ell / 5 := Nat.sub_add_cancel (by linarith)
  have hd_lt : (ell / 5 - 2) + 1 < wordWidth (wordYHard ell) := by linarith [hw.2.2.1]
  have hlb := thm5_oca_nfa_width_lower_bound hA hn_even hr hq2 hw.1 hne hsig_le hd_lt
  exact Exists.intro hn2 (And.intro (universalOCA_state_card n hn2)
    (And.intro (universalOCA_parikh_image n hn2) hlb))

private theorem pow65536_mul_le_two_pow {t : Nat} (ht : 22 <= t) : 65536 * t <= 2 ^ t := by
  induction t with
  | zero => exact absurd ht (by decide)
  | succ t' ih =>
    by_cases h22 : t' < 22
    . have ht' : t' = 21 := by linarith
      subst ht'
      decide
    . have hih := ih (not_lt.mp h22)
      have h2t : 65536 <= 2 ^ t' := by
        have h1 : (65536 : Nat) <= 2 ^ 22 := by decide
        have h2 : 2 ^ 22 <= 2 ^ t' := Nat.pow_le_pow_right (by decide) (not_lt.mp h22)
        linarith
      rw [Nat.pow_succ, Nat.mul_comm]
      linarith

private theorem oca_nfa_param_from_ell_bound {Q : Type} [Fintype Q] [DecidableEq Q]
    {n ell : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hn_even : 2 * (n / 2) = n) (hn_big : 2 ^ (2 ^ 22) <= n)
    (hA : NFAHasUniversalParikhImage n A)
    (hell_ge : 128 <= ell)
    (hell_sq : 4 * Nat.log 2 (Nat.log 2 n) * (ell * ell) <= Nat.log 2 n) :
    let r := Nat.log 2 (n / 2 - 2) / 2
    1 <= r /\ n <= 16 * (2 ^ r) ^ 2 /\ (2 ^ r) ^ (ell / 5 - 2) <= Fintype.card Q := by
  let b := Nat.log 2 n
  let L := Nat.log 2 b
  let r := Nat.log 2 (n / 2 - 2) / 2
  have hb_ge : 2 ^ 22 <= b := by
    have h1 : 2 ^ 22 = Nat.log 2 (2 ^ (2 ^ 22)) := (Nat.log_pow (by decide : 1 < 2) (2 ^ 22)).symm
    rw [h1]
    exact Nat.log_mono_right hn_big
  have hL_ge : 22 <= L := by
    have h1 : 22 = Nat.log 2 (2 ^ 22) := (Nat.log_pow (by decide : 1 < 2) 22).symm
    rw [h1]
    exact Nat.log_mono_right hb_ge
  have hb_lt : b < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) b
  have hn_pos : Not (n = 0) := by
    have hlt : 2 ^ 22 < 2 ^ (2 ^ 22) := Nat.lt_two_pow_self
    intro hz
    rw [hz] at hn_big
    exact absurd (lt_of_lt_of_le hlt hn_big) (Nat.not_lt_zero _)
  have h2b_le_n : 2 ^ b <= n := Nat.pow_log_le_self 2 hn_pos
  have h100_le_b : 100 <= b := le_trans (by decide : 100 <= 2 ^ 22) hb_ge
  have hbm2_ge : 2 <= b - 2 := by
    have := Nat.sub_add_cancel (by linarith : 2 <= b)
    linarith
  have hbm3_sub : b - 3 + 3 = b := Nat.sub_add_cancel (by linarith : 3 <= b)
  have hbm2_sub : b - 2 + 2 = b := Nat.sub_add_cancel (by linarith : 2 <= b)
  have h2bm1_le_half : 2 ^ (b - 1) <= n / 2 := by
    have hsub1 : b - 1 + 1 = b := Nat.sub_add_cancel (by linarith : 1 <= b)
    have hpow1 : 2 * 2 ^ (b - 1) = 2 ^ b := by
      conv_rhs => rw [<- hsub1, Nat.pow_succ, Nat.mul_comm]
    linarith
  have h2_le_2bm2 : 2 <= 2 ^ (b - 2) := by
    have h1 : 2 ^ 1 <= 2 ^ (b - 2) := Nat.pow_le_pow_right (by decide) (by linarith)
    simpa using h1
  have h2bm2_mul : 2 * 2 ^ (b - 2) = 2 ^ (b - 1) := by
    have hsub2 : b - 2 + 1 = b - 1 := by
      have := Nat.sub_add_cancel (by linarith : 2 <= b)
      have := Nat.sub_add_cancel (by linarith : 1 <= b)
      linarith
    conv_rhs => rw [<- hsub2, Nat.pow_succ, Nat.mul_comm]
  have hn_half_ge4 : 4 <= n / 2 := by linarith
  have hn_half_sub2 : n / 2 - 2 + 2 = n / 2 := Nat.sub_add_cancel (by linarith)
  have h2bm2_le_half : 2 ^ (b - 2) <= n / 2 - 2 := by linarith
  have hlog_half_ge : b - 2 <= Nat.log 2 (n / 2 - 2) := by
    have h1 : b - 2 = Nat.log 2 (2 ^ (b - 2)) := (Nat.log_pow (by decide : 1 < 2) (b - 2)).symm
    rw [h1]
    exact Nat.log_mono_right h2bm2_le_half
  have h2r_ge : b - 3 <= 2 * r := by
    have hdiv := Nat.div_add_mod (Nat.log 2 (n / 2 - 2)) 2
    have hrem : Nat.log 2 (n / 2 - 2) % 2 <= 1 :=
      Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide : 0 < 2))
    dsimp only [r]
    linarith
  have hr_ge1 : 1 <= r := by linarith
  have hq2_le : (2 ^ r) ^ 2 <= n / 2 - 2 := by
    rw [Nat.pow_two, <- Nat.pow_add, show r + r = 2 * r by ring]
    have hmul : 2 * r <= Nat.log 2 (n / 2 - 2) := Nat.mul_div_le _ 2
    have h1 := Nat.pow_le_pow_right (by decide : 1 <= 2) hmul
    have h2 := Nat.pow_log_le_self 2 (by linarith : Not (n / 2 - 2 = 0))
    exact le_trans h1 h2
  have hn_le_16 : n <= 16 * (2 ^ r) ^ 2 := by
    have hdiv := Nat.div_add_mod (Nat.log 2 (n / 2 - 2)) 2
    have hrem : Nat.log 2 (n / 2 - 2) % 2 < 2 := Nat.mod_lt _ (by decide : 0 < 2)
    have hlt_log : Nat.log 2 (n / 2 - 2) + 1 <= 2 * r + 2 := by dsimp only [r]; linarith
    have hlt_half : n / 2 - 2 < 2 ^ (2 * r + 2) :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _)
        (Nat.pow_le_pow_right (by decide) hlt_log)
    have hpow22 : 2 ^ (2 * r + 2) = 4 * (2 ^ r) ^ 2 := by
      rw [Nat.pow_add, show 2 * r = r * 2 by ring, Nat.pow_mul, Nat.pow_two,
        show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
    rw [hpow22] at hlt_half
    have hq_pos : 1 <= (2 ^ r) ^ 2 := Nat.one_le_pow 2 (2 ^ r) (Nat.pow_pos (by decide))
    linarith
  have hell_sq_le_b : ell * ell <= b := by
    have h4L : 1 <= 4 * L := by linarith
    have h1 := Nat.mul_le_mul_right (ell * ell) h4L
    rw [Nat.one_mul] at h1
    exact le_trans h1 hell_sq
  have hell_le_b : ell <= b := le_trans (by nlinarith : ell <= ell * ell) hell_sq_le_b
  have hell_le_2L1 : ell <= 2 ^ (L + 1) := le_of_lt (lt_of_le_of_lt hell_le_b hb_lt)
  have hpow_ell : 3 * (ell ^ ell) ^ ell <= 2 ^ (2 + (L + 1) * (ell * ell)) := by
    have h1 : (ell ^ ell) ^ ell = ell ^ (ell * ell) := (Nat.pow_mul ell ell ell).symm
    have h2 : ell ^ (ell * ell) <= (2 ^ (L + 1)) ^ (ell * ell) := Nat.pow_le_pow_left hell_le_2L1 _
    rw [<- Nat.pow_mul] at h2
    have h3 : 3 * 2 ^ ((L + 1) * (ell * ell)) <= 2 ^ 2 * 2 ^ ((L + 1) * (ell * ell)) :=
      Nat.mul_le_mul_right _ (by decide)
    rw [<- Nat.pow_add] at h3
    rw [h1]
    exact le_trans (Nat.mul_le_mul_left 3 h2) h3
  have hexp_le_r : 2 + (L + 1) * (ell * ell) <= r := by
    have hL1 : 4 * (L + 1) <= 5 * L := by linarith
    have hmul := Nat.mul_le_mul_right (ell * ell) hL1
    have hassoc1 : 4 * (L + 1) * (ell * ell) = 4 * ((L + 1) * (ell * ell)) := by ring
    have hassoc2 : 5 * L * (ell * ell) = 5 * (L * (ell * ell)) := by ring
    rw [hassoc1, hassoc2] at hmul
    have h16 : 16 * ((L + 1) * (ell * ell)) <= 5 * b := by
      have := Nat.mul_le_mul_left 4 hmul
      have h4b : 4 * (L * (ell * ell)) <= b := by
        change 4 * L * (ell * ell) <= b at hell_sq; linarith
      linarith
    have h32 : 16 * (2 + (L + 1) * (ell * ell)) <= 16 * r := by linarith
    exact Nat.le_of_mul_le_mul_left h32 (by decide)
  have hq_ell : 3 * (ell ^ ell) ^ ell <= 2 ^ r :=
    le_trans hpow_ell (Nat.pow_le_pow_right (by decide) hexp_le_r)
  have hres := cor2_oca_nfa_param_witness hell_ge hr_ge1 hq_ell hn_even hq2_le hA
  cases hres with | intro _ hres =>
  exact And.intro hr_ge1 (And.intro hn_le_16 hres.2.2)

/-- `Corollary 2` (`cor:parikh-lb` of Chistikov & Vyalyi 2020) in explicit pure-`Nat`
quasi-polynomial form: for every even `n >= 2 ^ (2 ^ 22)` (`r := Nat.log 2 (n / 2 - 2) / 2`,
`ell := Nat.sqrt (Nat.log 2 n / (4 * Nat.log 2 (Nat.log 2 n)))`), `(universalOCA n hn2)` has
`n + 2` states and Parikh image `U_n`, while every Parikh-equivalent `RS59NFA` `A` satisfies
`128 <= ell`, `n <= 16 * (2 ^ r) ^ 2`, and `(2 ^ r) ^ (ell / 5 - 2) <= Fintype.card Q`. -/
theorem cor2_oca_nfa_quasipoly_lower_bound {Q : Type} [Fintype Q] [DecidableEq Q]
    {n : Nat} {A : RS59NFA Q (Fin (ocaAlphaCard n))}
    (hn_even : 2 * (n / 2) = n) (hn_big : 2 ^ (2 ^ 22) <= n)
    (hA : NFAHasUniversalParikhImage n A) :
    let r := Nat.log 2 (n / 2 - 2) / 2
    let ell := Nat.sqrt (Nat.log 2 n / (4 * Nat.log 2 (Nat.log 2 n)))
    Exists (fun hn2 : 2 <= n =>
      128 <= ell /\
      n <= 16 * (2 ^ r) ^ 2 /\
      Fintype.card (Fin (n + 2)) = n + 2 /\
      (forall v, InUniversalOCASet n v <->
        Exists (fun w => (universalOCA n hn2).accepts w /\ parikhVec w = v)) /\
      (2 ^ r) ^ (ell / 5 - 2) <= Fintype.card Q) := by
  let b := Nat.log 2 n
  let L := Nat.log 2 b
  let ell := Nat.sqrt (b / (4 * L))
  have hb_ge : 2 ^ 22 <= b := by
    have h1 : 2 ^ 22 = Nat.log 2 (2 ^ (2 ^ 22)) := (Nat.log_pow (by decide : 1 < 2) (2 ^ 22)).symm
    rw [h1]
    exact Nat.log_mono_right hn_big
  have hL_ge : 22 <= L := by
    have h1 : 22 = Nat.log 2 (2 ^ 22) := (Nat.log_pow (by decide : 1 < 2) 22).symm
    rw [h1]
    exact Nat.log_mono_right hb_ge
  have h2L_le_b : 2 ^ L <= b := Nat.pow_log_le_self 2 (by
    have h1 : 1 <= 2 ^ 22 := by decide
    linarith)
  have h65536 : (4 * L) * (128 * 128) <= b := by
    have h1 := pow65536_mul_le_two_pow hL_ge
    have hring : (4 * L) * (128 * 128) = 65536 * L := by ring
    rw [hring]
    exact le_trans h1 h2L_le_b
  have hdiv128 : 128 * 128 <= b / (4 * L) :=
    (Nat.le_div_iff_mul_le (by linarith : 0 < 4 * L)).mpr (by rw [Nat.mul_comm]; exact h65536)
  have hell_ge : 128 <= ell := Nat.le_sqrt.mpr hdiv128
  have hell_sq : 4 * L * (ell * ell) <= b := by
    have hsq := Nat.sqrt_le (b / (4 * L))
    have hmul := Nat.mul_le_mul_left (4 * L) hsq
    have hdiv := Nat.mul_div_le b (4 * L)
    exact le_trans hmul hdiv
  have hmain := oca_nfa_param_from_ell_bound hn_even hn_big hA hell_ge hell_sq
  have hn2 : 2 <= n := by
    have h1 : 2 <= 2 ^ 22 := by decide
    have h2 : 2 ^ 22 < 2 ^ (2 ^ 22) := Nat.lt_two_pow_self
    exact le_trans h1 (le_trans (le_of_lt h2) hn_big)
  exact Exists.intro hn2 (And.intro hell_ge (And.intro hmain.2.1
    (And.intro (universalOCA_state_card n hn2)
      (And.intro (universalOCA_parikh_image n hn2) hmain.2.2))))

private theorem deg_pow_threshold {C t : Nat} (ht : 4 * C + 30 <= t) :
    2 ^ (2 * C + 24) * t <= 2 ^ t := by
  have hbase : forall u : Nat, 2 * C + 6 <= u -> 2 * C + 24 + u <= 2 ^ u := by
    intro u
    induction u with
    | zero => intro h0; linarith
    | succ u' ih =>
      intro hu
      by_cases hlt : u' < 2 * C + 6
      . have hu' : u' = 2 * C + 5 := by linarith
        subst hu'
        have hstep_base : forall k : Nat, 4 * k + 30 <= 2 ^ (2 * k + 6) := by
          intro k
          induction k with
          | zero => decide
          | succ k' ihk =>
            have hpow : 2 ^ (2 * (k' + 1) + 6) = 4 * 2 ^ (2 * k' + 6) := by
              rw [show 2 * (k' + 1) + 6 = (2 * k' + 6) + 2 by ring, Nat.pow_add,
                show (2 ^ 2 : Nat) = 4 by decide, Nat.mul_comm]
            rw [hpow]
            linarith
        have h1 := hstep_base C
        rw [show 2 * C + 5 + 1 = 2 * C + 6 by ring]
        linarith
      . have hih := ih (not_lt.mp hlt)
        rw [Nat.pow_succ, Nat.mul_comm]
        linarith
  have hsub : t - (2 * C + 24) + (2 * C + 24) = t := Nat.sub_add_cancel (by linarith)
  have hu : 2 * C + 6 <= t - (2 * C + 24) := by linarith
  have h1 := hbase (t - (2 * C + 24)) hu
  have hpow : 2 ^ t = 2 ^ (2 * C + 24) * 2 ^ (t - (2 * C + 24)) := by
    conv_lhs => rw [<- hsub, Nat.add_comm, Nat.pow_add]
  rw [hpow]
  exact Nat.mul_le_mul_left (2 ^ (2 * C + 24)) (by linarith)

private theorem succ_le_two_pow (m : Nat) : m + 1 <= 2 ^ m := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 1 <= 2 ^ k := Nat.one_le_pow k 2 (by decide)
    linarith

/-- Superpolynomial separation corollary (`no polynomial translation from 1-OCA to Parikh-equivalent
NFA`): for every degree `C : Nat`, for all sufficiently large even `n` (`n >= 2 ^ (2 ^ (4 * C + 30))`),
`(universalOCA n)` has `n + 2` states and Parikh image `U_n`, whereas every `RS59NFA` `A` with
`NFAHasUniversalParikhImage n A` satisfies `(n + 2) ^ C < Fintype.card Q`. -/
theorem cor2_oca_nfa_no_poly_translation (C : Nat) :
    Exists (fun N0 : Nat =>
      forall (Q : Type) [Fintype Q] [DecidableEq Q] (n : Nat) (A : RS59NFA Q (Fin (ocaAlphaCard n))),
        2 * (n / 2) = n -> N0 <= n -> NFAHasUniversalParikhImage n A ->
        Exists (fun hn2 : 2 <= n =>
          Fintype.card (Fin (n + 2)) = n + 2 /\
          (forall v, InUniversalOCASet n v <->
            Exists (fun w => (universalOCA n hn2).accepts w /\ parikhVec w = v)) /\
          (n + 2) ^ C < Fintype.card Q)) := by
  refine Exists.intro (2 ^ (2 ^ (4 * C + 30))) (fun Q _ _ n A hn_even hn_big hA => ?_)
  have hn_22 : 2 ^ (2 ^ 22) <= n := by
    have h1 : 22 <= 4 * C + 30 := by linarith
    have h2 : 2 ^ 22 <= 2 ^ (4 * C + 30) := Nat.pow_le_pow_right (by decide) h1
    have h3 : 2 ^ (2 ^ 22) <= 2 ^ (2 ^ (4 * C + 30)) := Nat.pow_le_pow_right (by decide) h2
    exact le_trans h3 hn_big
  have hcor := cor2_oca_nfa_quasipoly_lower_bound hn_even hn_22 hA
  cases hcor with | intro hn2 hcor =>
  cases hcor with | intro hell_ge hcor =>
  cases hcor with | intro hn_16 hcor =>
  cases hcor with | intro hst hcor =>
  cases hcor with | intro hpar hlb =>
  let r := Nat.log 2 (n / 2 - 2) / 2
  let ell := Nat.sqrt (Nat.log 2 n / (4 * Nat.log 2 (Nat.log 2 n)))
  let b := Nat.log 2 n
  let L := Nat.log 2 b
  have hb_ge : 2 ^ (4 * C + 30) <= b := by
    have h1 : 2 ^ (4 * C + 30) = Nat.log 2 (2 ^ (2 ^ (4 * C + 30))) :=
      (Nat.log_pow (by decide : 1 < 2) (2 ^ (4 * C + 30))).symm
    rw [h1]
    exact Nat.log_mono_right hn_big
  have hL_ge : 4 * C + 30 <= L := by
    have h1 : 4 * C + 30 = Nat.log 2 (2 ^ (4 * C + 30)) :=
      (Nat.log_pow (by decide : 1 < 2) (4 * C + 30)).symm
    rw [h1]
    exact Nat.log_mono_right hb_ge
  have h2L_le_b : 2 ^ L <= b := Nat.pow_log_le_self 2 (by
    have h1 : 1 <= 2 ^ (4 * C + 30) := Nat.one_le_pow _ _ (by decide)
    linarith)
  have hC1_le_pow : C + 1 <= 2 ^ C := succ_le_two_pow C
  have h15_bound : (15 * C + 15) * (15 * C + 15) <= 2 ^ (2 * C + 8) := by
    have h1 : 15 * C + 15 <= 16 * 2 ^ C := by linarith
    have h2 : (15 * C + 15) * (15 * C + 15) <= (16 * 2 ^ C) * (16 * 2 ^ C) :=
      Nat.mul_le_mul h1 h1
    have h3 : (16 * 2 ^ C) * (16 * 2 ^ C) = 2 ^ (2 * C + 8) := by
      have h16 : (16 : Nat) = 2 ^ 4 := by decide
      rw [h16]
      calc (2 ^ 4 * 2 ^ C) * (2 ^ 4 * 2 ^ C)
          = (2 ^ 4 * 2 ^ 4) * (2 ^ C * 2 ^ C) := by ring
        _ = 2 ^ (4 + 4) * 2 ^ (C + C) := by rw [<- Nat.pow_add, <- Nat.pow_add]
        _ = 2 ^ (4 + 4 + (C + C)) := by rw [<- Nat.pow_add]
        _ = 2 ^ (2 * C + 8) := by congr 1; ring
    exact le_trans h2 (le_of_eq h3)
  have hmul_b : (4 * L) * ((15 * C + 15) * (15 * C + 15)) <= b := by
    have h1 : (4 * L) * ((15 * C + 15) * (15 * C + 15)) <= 4 * L * 2 ^ (2 * C + 8) :=
      Nat.mul_le_mul_left (4 * L) h15_bound
    have h2 : 4 * L * 2 ^ (2 * C + 8) <= 2 ^ (2 * C + 24) * L := by
      have h24 : 2 ^ (2 * C + 24) = 2 ^ 14 * (4 * 2 ^ (2 * C + 8)) := by
        rw [show 2 * C + 24 = 14 + 2 + (2 * C + 8) by ring, Nat.pow_add, Nat.pow_add,
          show (2 ^ 2 : Nat) = 4 by decide]
        ring
      have h14 : (1 : Nat) <= 2 ^ 14 := by decide
      nlinarith
    exact le_trans h1 (le_trans h2 (le_trans (deg_pow_threshold hL_ge) h2L_le_b))
  have hdiv_ge : (15 * C + 15) * (15 * C + 15) <= b / (4 * L) :=
    (Nat.le_div_iff_mul_le (by linarith : 0 < 4 * L)).mpr (by rw [Nat.mul_comm]; exact hmul_b)
  have hell_15C : 15 * C + 15 <= ell := Nat.le_sqrt.mpr hdiv_ge
  have h3C_lt : 3 * C < ell / 5 - 2 := by
    have h1 : 3 * C + 3 <= ell / 5 := (Nat.le_div_iff_mul_le (by decide : 0 < 5)).mpr (by linarith)
    have hsub : ell / 5 - 2 + 2 = ell / 5 := Nat.sub_add_cancel (by linarith)
    linarith
  have hn_20 : 2 ^ 20 <= n := by
    have h20 : (2 ^ 20 : Nat) <= 2 ^ (4 * C + 30) :=
      Nat.pow_le_pow_right (by decide) (by linarith)
    have hself : 2 ^ (4 * C + 30) < 2 ^ (2 ^ (4 * C + 30)) := Nat.lt_two_pow_self
    exact le_trans h20 (le_trans (le_of_lt hself) hn_big)
  have h2r_ge32 : 32 <= 2 ^ r := by
    have h1 : 2 ^ 14 <= 16 * (2 ^ r) ^ 2 := by
      have : 2 ^ 14 <= 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by decide)
      exact le_trans this (le_trans hn_20 hn_16)
    refine Classical.byContradiction (fun hlt => ?_)
    have hle : 2 ^ r <= 31 := Nat.le_of_lt_succ (not_le.mp hlt)
    have hsq : (2 ^ r) ^ 2 <= 31 ^ 2 := Nat.pow_le_pow_left hle 2
    have h214 : 16 * 31 ^ 2 < 2 ^ 14 := by decide
    have : 2 ^ 14 <= 16 * 31 ^ 2 := le_trans h1 (Nat.mul_le_mul_left 16 hsq)
    linarith
  have hn2_le_pow3 : n + 2 <= (2 ^ r) ^ 3 := by
    have h1 : n + 2 <= 2 * n := by linarith
    have h2 : 2 * n <= 32 * (2 ^ r) ^ 2 := by linarith
    have h3 : 32 * (2 ^ r) ^ 2 <= 2 ^ r * (2 ^ r) ^ 2 := Nat.mul_le_mul_right _ h2r_ge32
    have h4 : 2 ^ r * (2 ^ r) ^ 2 = (2 ^ r) ^ 3 := by ring
    linarith
  have hpowC_le : (n + 2) ^ C <= (2 ^ r) ^ (3 * C) := by
    have h1 := Nat.pow_le_pow_left hn2_le_pow3 C
    rw [<- Nat.pow_mul] at h1
    exact h1
  have hpow_strict : (2 ^ r) ^ (3 * C) < (2 ^ r) ^ (ell / 5 - 2) :=
    Nat.pow_lt_pow_right (by linarith) h3C_lt
  exact Exists.intro hn2 (And.intro hst (And.intro hpar (lt_of_le_of_lt hpowC_le (le_trans hpow_strict hlb))))

end PNP.ChistikovV19OCAParikhNFATheorem
