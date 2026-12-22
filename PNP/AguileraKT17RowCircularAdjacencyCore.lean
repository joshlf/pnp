/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AguileraKT17JointSatSufficiencyCore

/-!
# Row-Circular Vertex Adjacency Characterization and Concrete Witnesses

This module completes Section 5 of Nestor E. Aguilera, Ricardo D. Katz, and Paola B. Tolomei,
*"Vertex adjacencies in the Set-Covering polyhedron"* (*Discrete Applied Mathematics* 218:40-56,
2017; `doi:10.1016/j.dam.2016.10.024`, `arXiv:1406.6015v3`), anchored strictly on
`PNP.AguileraKT17JointSatSufficiencyCore`.

## Main Results

1. **Cyclic Reflection and Structural Lemmas 5.10-5.12 (`Section 1`):**
   - Defines the order-reversing involution `revFin` and column-reversed matrix `revMat`,
     proves Lemma 5.10, Lemma 5.11, Lemma 5.12 (contraction row cardinality bound `<= 3`),
     the sharpened contraction invariant for rows meeting `T \triangle T'`, and boundary
     forcing lemmas for row-circular matrices.
2. **Row-Circular Adjacency Characterization (`Section 2`):**
   - Proves Lemma 5.13, disjointness of almost-connected pairs in row-circular matrices,
     Theorem 5.14 (exact adjacency characterization in `Q*(A)`), and Corollary 5.16
     (`|T.card - T'.card| <= 1`).
3. **Concrete Witnesses (`Section 3`):**
   - Certifies all six adjacency types of Example 5.15 (`C_15^6`, Table 1), including an
     explicit size-one contracted row in Type 5, and Example 5.17 (`PG(2,3)`), proving
     adjacency of all three pairs (`K_{3,3}`, `K_{3,1}`, and non-partite-connected
     `2 x K_{2,1}`) via strictly positive supporting weights.
-/

set_option autoImplicit false

open scoped Matrix Pointwise BigOperators

namespace PNP.AguileraKT17RowCircularAdjacencyCore

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.AguileraKT17SetCoverPolyhedronCore
open PNP.AguileraKT17JointSatSufficiencyCore

private theorem ite_eq_left {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_eq_right {P : Prop} [Decidable P] {alpha : Sort*} {a b : alpha} (h : Not P) :
    (if P then a else b) = b := by simp [h]

private theorem finset_card_ge_two_of_ne {alpha : Type*} [DecidableEq alpha]
    {S : Finset alpha} {a b : alpha} (ha : Membership.mem S a) (hb : Membership.mem S b)
    (hne : Ne a b) : 2 <= S.card := by
  have hsub : LE.le ({a, b} : Finset alpha) S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl; exact ha; exact hb
  have hpair : ({a, b} : Finset alpha).card = 2 := Finset.card_pair hne
  have hle := Finset.card_le_card hsub; omega

private theorem finset_card_ge_three_of_ne {alpha : Type*} [DecidableEq alpha]
    {S : Finset alpha} {a b c : alpha} (ha : Membership.mem S a) (hb : Membership.mem S b)
    (hc : Membership.mem S c) (hab : Ne a b) (hac : Ne a c) (hbc : Ne b c) : 3 <= S.card := by
  have hsub : LE.le ({a, b, c} : Finset alpha) S := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl; exact ha; exact hb; exact hc
  have hnot1 : Not (Membership.mem ({b, c} : Finset alpha) a) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact And.intro hab hac
  have hcard : ({a, b, c} : Finset alpha).card = 3 := by
    rw [Finset.card_insert_of_notMem hnot1, Finset.card_pair hbc]
  have hle := Finset.card_le_card hsub; omega

/-! ## Section 1: Cyclic Reflection and Row-Circular Lemmas 5.10-5.12 -/

section CircularArcsAndLemmas

/-- Order-reversing cyclic involution `x -> n - 1 - x` on `Fin n`. -/
def revFin {n : Nat} (x : Fin n) : Fin n :=
  Fin.mk (n - 1 - x.val) (by omega)

/-- `revFin` is an involution. -/
theorem revFin_revFin {n : Nat} (x : Fin n) : revFin (revFin x) = x := by
  have hx := x.isLt; exact Fin.ext (by unfold revFin; dsimp only; omega)

/-- `revFin` is injective. -/
theorem revFin_injective (n : Nat) : Function.Injective (@revFin n) := fun x y h => by
  have := congrArg revFin h; rwa [revFin_revFin, revFin_revFin] at this

/-- `revFin` reverses clockwise cyclic distance: `cycDist (revFin b) (revFin a) = cycDist a b`. -/
theorem cycDist_revFin {n : Nat} (a b : Fin n) : cycDist (revFin b) (revFin a) = cycDist a b := by
  have ha := a.isLt; have hb := b.isLt
  unfold cycDist revFin; dsimp only
  by_cases h : a.val <= b.val
  . rw [ite_eq_left h, ite_eq_left (by omega)]; omega
  . rw [ite_eq_right h, ite_eq_right (by omega)]; omega

/-- `revFin` maps `[a, b]_n` onto `[revFin b, revFin a]_n`. -/
theorem inArc_revFin_iff {n : Nat} (a b x : Fin n) :
    inArc (revFin b) (revFin a) (revFin x) <-> inArc a b x := by
  unfold inArc
  rw [cycDist_revFin, cycDist_revFin]
  by_cases hab : a = b
  . subst hab; rw [cycDist_self, Nat.le_zero, Nat.le_zero, cycDist_eq_zero_iff, cycDist_eq_zero_iff, eq_comm]
  . have hs1 := cycDist_shift a x b
    have hs2 := cycDist_shift a b a
    rw [cycDist_self] at hs2
    have hlt_x := cycDist_lt a x; have hlt_b := cycDist_lt a b
    have hpos_b : 0 < cycDist a b := Nat.pos_of_ne_zero fun h => hab ((cycDist_eq_zero_iff a b).mp h).symm
    by_cases hle : cycDist a x <= cycDist a b
    . rw [ite_eq_left hle] at hs1; constructor <;> intro _ <;> omega
    . rw [ite_eq_right hle] at hs1; constructor <;> intro h <;> omega

/-- `revFin` maps `IsNextIn S a b` to `IsNextIn (S.image revFin) (revFin b) (revFin a)`. -/
theorem isNextIn_image_revFin {n : Nat} {S : Finset (Fin n)} {a b : Fin n}
    (h : IsNextIn S a b) : IsNextIn (S.image revFin) (revFin b) (revFin a) := by
  refine And.intro (Finset.mem_image_of_mem _ h.2.1) (And.intro (Finset.mem_image_of_mem _ h.1)
    (And.intro (fun heq => h.2.2.1 (revFin_injective n heq).symm) fun y hy hyArc => ?_))
  cases Finset.mem_image.mp hy with | intro x hx =>
  rw [<- hx.2] at hyArc; rw [<- hx.2]
  rcases h.2.2.2 x hx.1 ((inArc_revFin_iff a b x).mp hyArc) with rfl | rfl
  . exact Or.inr rfl
  . exact Or.inl rfl

/-- Column-reversed binary matrix `A^{rev}(t, j) = A(t, revFin j)`. -/
def revMat {m n : Nat} (A : BinMat m n) : BinMat m n := fun t j => A t (revFin j)

/-- Row support of `revMat A` is the `revFin`-image of `rowSupp A t`. -/
theorem rowSupp_revMat {m n : Nat} (A : BinMat m n) (t : Fin m) :
    rowSupp (revMat A) t = (rowSupp A t).image revFin := by
  ext j; simp only [mem_rowSupp_iff, revMat, Finset.mem_image]
  constructor
  . intro h; exact Exists.intro (revFin j) (And.intro h (revFin_revFin j))
  . intro h; cases h with | intro x hx => rw [<- hx.2, revFin_revFin]; exact hx.1

/-- `revMat` preserves Assumptions 2.3, row circularity, minimal transversals, and `JointSatDir`. -/
theorem revMat_preserves {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') :
    Assumptions23 (revMat A) /\ IsRowCircular (revMat A) /\
    IsMinimalTransversal (revMat A) (T.image revFin) /\
    IsMinimalTransversal (revMat A) (T'.image revFin) /\
    (forall p q : Fin n, JointSatDir (revMat A) (T.image revFin) (T'.image revFin) (revFin p) (revFin q) <->
      JointSatDir A T T' p q) := by
  have himg_inter : forall X Y : Finset (Fin n),
      Inter.inter (X.image revFin) (Y.image revFin) = (Inter.inter X Y).image revFin := fun X Y =>
    (Finset.image_inter X Y (revFin_injective n)).symm
  have htr : forall S : Finset (Fin n), IsTransversal (revMat A) (S.image revFin) <-> IsTransversal A S := by
    intro S; constructor <;> intro hS t
    . cases hS t with | intro y hy =>
      rw [rowSupp_revMat, himg_inter] at hy
      cases Finset.mem_image.mp hy with | intro x hx => exact Exists.intro x hx.1
    . cases hS t with | intro x hx =>
      rw [rowSupp_revMat, himg_inter]; exact Exists.intro (revFin x) (Finset.mem_image_of_mem _ hx)
  have hmin : forall S : Finset (Fin n), IsMinimalTransversal A S -> IsMinimalTransversal (revMat A) (S.image revFin) :=
    by
    intro S hS
    refine And.intro ((htr S).mpr hS.1) fun K hsub hK => ?_
    have hKeq : (K.image revFin).image revFin = K := by
      ext y; simp only [Finset.mem_image]; constructor
      . intro h; cases h with | intro a ha => cases ha.1 with | intro b hb =>
        rw [<- ha.2, <- hb.2, revFin_revFin]; exact hb.1
      . intro hy; exact Exists.intro (revFin y) (And.intro (Exists.intro y (And.intro hy rfl)) (revFin_revFin y))
    have hsubS : LE.le (K.image revFin) S := fun x hx => by
      cases Finset.mem_image.mp hx with | intro y hy =>
      cases Finset.mem_image.mp (hsub hy.1) with | intro z hz =>
      have : z = x := by rw [<- hy.2, <- hz.2, revFin_revFin]
      rw [<- this]; exact hz.1
    have heq := hS.2 (K.image revFin) hsubS ((htr _).mp (by rw [hKeq]; exact hK))
    rw [<- hKeq, heq]
  have hA' : Assumptions23 (revMat A) :=
    { rows_pos := hA.rows_pos
      no_dom_rows := fun s t hsub => hA.no_dom_rows s t fun x hx => by
        rw [rowSupp_revMat, rowSupp_revMat] at hsub
        cases Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ hx)) with | intro y hy =>
        rw [<- revFin_injective n hy.2]; exact hy.1
      row_card_bounds := fun t => by
        rw [rowSupp_revMat, Finset.card_image_of_injective _ (revFin_injective n)]; exact hA.row_card_bounds t
      col_nonconst := fun j => hA.col_nonconst (revFin j) }
  have hcirc' : IsRowCircular (revMat A) := fun t => by
    rw [rowSupp_revMat]
    rcases hcirc t with hemp | harc
    . rw [hemp]; exact Or.inl (Finset.image_empty revFin)
    . cases harc with | intro a ha => cases ha with | intro b hab =>
      refine Or.inr (Exists.intro (revFin b) (Exists.intro (revFin a) ?_))
      rw [hab]; ext y; simp only [Finset.mem_image, mem_circArc_iff]
      constructor
      . intro h; cases h with | intro x hx => rw [<- hx.2]; exact (inArc_revFin_iff a b x).mpr hx.1
      . intro h; exact Exists.intro (revFin y) (And.intro ((inArc_revFin_iff a b (revFin y)).mp
          (by rw [revFin_revFin]; exact h)) (revFin_revFin y))
  refine And.intro hA' (And.intro hcirc' (And.intro (hmin T hT) (And.intro (hmin T' hT') fun p q => ?_)))
  have hsdiff : forall X Y : Finset (Fin n), (X.image revFin) \ (Y.image revFin) = (X \ Y).image revFin := fun X Y =>
    (Finset.image_sdiff X Y (revFin_injective n)).symm
  unfold JointSatDir
  have hmem_iff : forall (S : Finset (Fin n)) (x : Fin n),
      Membership.mem (S.image revFin) (revFin x) <-> Membership.mem S x := fun S x =>
    Iff.intro (fun h => by cases Finset.mem_image.mp h with | intro y hy => rw [<- revFin_injective n hy.2]; exact hy.1)
      (fun h => Finset.mem_image_of_mem _ h)
  have hsing_iff : forall (S : Finset (Fin n)) (x : Fin n),
      S.image revFin = {revFin x} <-> S = {x} := fun S x =>
    Iff.intro (fun h => by
      ext y; rw [<- hmem_iff S y, h, Finset.mem_singleton, Finset.mem_singleton]
      exact (revFin_injective n).eq_iff)
      (fun h => by rw [h, Finset.image_singleton])
  simp only [hsdiff, rowSupp_revMat, himg_inter, hmem_iff, hsing_iff]

private theorem proper_arc_trapped_between {n : Nat} {a b l m u : Fin n}
    (hl : Not (inArc a b l)) (hu : Not (inArc a b u)) (hm : inArc a b m)
    (hmu : cycDist l m < cycDist l u) :
    forall x : Fin n, inArc a b x -> 0 < cycDist l x /\ cycDist l x < cycDist l u := by
  have hlin := inArc_iff_cycDist_between hl
  have hm_b := (hlin.2 m).mp hm
  have ha_pos : 0 < cycDist l a := Nat.pos_of_ne_zero fun h =>
    hl (by have := ((cycDist_eq_zero_iff l a).mp h).symm; subst this; exact inArc_self_left _ _)
  have hb_lt : cycDist l b < cycDist l u := by
    by_contra hge
    exact hu ((hlin.2 u).mpr (And.intro (by omega) (Nat.le_of_not_lt hge)))
  intro x hx; have hx_b := (hlin.2 x).mp hx; omega

/-- Lemma 5.10 (forward half): nested consecutive elements `IsNextIn T' q1 q2` strictly inside
`[p1, p2]_n` force `p1 <-> q1` whenever `p1 <-> q0` (`IsNextIn T' q0 q1`). -/
theorem lemma510_left {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    {p1 p2 q1 q2 q0 : Fin n} (hnextT : IsNextIn T p1 p2) (hnextT' : IsNextIn T' q1 q2)
    (h01 : 0 < cycDist p1 q1) (h12 : cycDist p1 q1 < cycDist p1 q2)
    (h2p : cycDist p1 q2 < cycDist p1 p2) (h01n : IsNextIn T' q0 q1) (hadj0 : JointSatDir A T T' p1 q0) :
    JointSatDir A T T' p1 q1 := by
  let U := Union.union T T'
  have hq1_notT : Not (Membership.mem T q1) := fun h => by
    rcases hnextT.2.2.2 q1 h (by unfold inArc; omega) with h1 | h2
    . rw [h1, cycDist_self] at h01; omega
    . rw [h2] at h12; omega
  have hq0_pos : 0 < cycDist p1 q0 :=
    Nat.pos_of_ne_zero fun h => (jointSatAdj_ne (Or.inl hadj0)).symm ((cycDist_eq_zero_iff p1 q0).mp h)
  have hq0_gt1 : cycDist p1 q1 < cycDist p1 q0 := by
    by_contra hle
    have hlt : cycDist p1 q0 < cycDist p1 q1 :=
      lt_of_le_of_ne (Nat.le_of_not_lt hle) fun h => h01n.2.2.1 (cycDist_inj h)
    cases minimalTransversal_unique_hit hT' hnextT'.1 with | intro t ht =>
    cases rowSupp_isProperArc hA hcirc t with | intro a ha => cases ha with | intro b hb =>
      cases hb with | intro _ hr =>
    have hq0_not : Not (inArc a b q0) := fun hm =>
      h01n.2.2.1
        (Finset.mem_singleton.mp
          (by rw [<- ht]; exact Finset.mem_inter.mpr (And.intro (by rw [hr.1]; exact mem_circArc_iff.mpr hm) h01n.1)))
    have hq2_not : Not (inArc a b q2) := fun hm =>
      hnextT'.2.2.1
        (Finset.mem_singleton.mp
          (by rw [<- ht]
              exact Finset.mem_inter.mpr (And.intro (by rw [hr.1]; exact mem_circArc_iff.mpr hm) hnextT'.2.1))).symm
    have hq1_in : inArc a b q1 := mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp (by rw [ht]; simp)).1)
    have hd1 : cycDist q0 q1 = cycDist p1 q1 - cycDist p1 q0 := by
      rw [cycDist_shift p1 q0 q1, ite_eq_left (le_of_lt hlt)]
    have hd2 : cycDist q0 q2 = cycDist p1 q2 - cycDist p1 q0 := by rw [cycDist_shift p1 q0 q2, ite_eq_left (by omega)]
    have htrap := proper_arc_trapped_between hq0_not hq2_not hq1_in (by omega)
    cases hT.1 t with | intro x hx =>
    have hx_b := htrap x (mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp hx).1))
    have hs := cycDist_shift p1 q0 x
    have hx_in : inArc p1 p2 x := by
      unfold inArc; by_cases hle' : cycDist p1 q0 <= cycDist p1 x
      . rw [ite_eq_left hle'] at hs; omega
      . rw [ite_eq_right hle'] at hs; have := cycDist_lt p1 p2; omega
    rcases hnextT.2.2.2 x (Finset.mem_inter.mp hx).2 hx_in with h1 | h2
    . rw [h1] at hs hx_b; rw [cycDist_self, ite_eq_right (by omega)] at hs; have := cycDist_lt p1 q2; omega
    . rw [h2] at hs hx_b; rw [ite_eq_left (by omega)] at hs; omega
  have hq0_ne_q2 : Ne q0 q2 := by
    intro heq; subst heq
    rcases remark54_edge_isNextIn_union hA hcirc hT hT' hne (Or.inl hadj0) with hF | hB
    . rcases hF.1.2.2.2 q1 (Finset.mem_union_right T hnextT'.1) (by unfold inArc; omega) with h | h
      . rw [h, cycDist_self] at h01; omega
      . exact hnextT'.2.2.1 h
    . have hp2_in : inArc q0 p1 p2 := by
        unfold inArc; have hs1 := cycDist_shift p1 q0 p2; have hs2 := cycDist_shift p1 q0 p1
        rw [cycDist_self, ite_eq_right (by omega)] at hs2; rw [ite_eq_left (by omega)] at hs1
        have := cycDist_lt p1 p2; omega
      rcases hB.1.2.2.2 p2 (Finset.mem_union_left T' hnextT.2.1) hp2_in with h | h
      . rw [h] at h2p; omega
      . exact hnextT.2.2.1 h.symm
  have hnext_q0p1 : IsNextIn U q0 p1 := by
    rcases remark54_edge_isNextIn_union hA hcirc hT hT' hne (Or.inl hadj0) with hF | hB
    . exfalso; rcases hF.1.2.2.2 q1 (Finset.mem_union_right T hnextT'.1) (by unfold inArc; omega) with h | h
      . rw [h, cycDist_self] at h01; omega
      . exact h01n.2.2.1 h.symm
    . exact hB.1
  have hq0_gt2 : cycDist p1 q2 < cycDist p1 q0 := by
    by_contra hle
    have hlt : cycDist p1 q0 < cycDist p1 q2 := lt_of_le_of_ne (Nat.le_of_not_lt hle) fun h => hq0_ne_q2 (cycDist_inj h)
    have hq0_in_12 : inArc q1 q2 q0 := by
      unfold inArc; have hs1 := cycDist_shift p1 q1 q0; have hs2 := cycDist_shift p1 q1 q2
      rw [ite_eq_left (le_of_lt hq0_gt1)] at hs1; rw [ite_eq_left (le_of_lt h12)] at hs2; omega
    rcases hnextT'.2.2.2 q0 h01n.1 hq0_in_12 with h | h; exact h01n.2.2.1 h; exact hq0_ne_q2 h
  cases minimalTransversal_unique_hit hT' hnextT'.1 with | intro t ht =>
  cases rowSupp_isProperArc hA hcirc t with | intro a ha => cases ha with | intro b hb => cases hb with | intro _ hr =>
  have hq0_not : Not (inArc a b q0) := fun hm =>
    h01n.2.2.1
      (Finset.mem_singleton.mp
        (by rw [<- ht]; exact Finset.mem_inter.mpr (And.intro (by rw [hr.1]; exact mem_circArc_iff.mpr hm) h01n.1)))
  have hq2_not : Not (inArc a b q2) := fun hm =>
    hnextT'.2.2.1
      (Finset.mem_singleton.mp
        (by rw [<- ht]
            exact Finset.mem_inter.mpr (And.intro (by rw [hr.1]; exact mem_circArc_iff.mpr hm) hnextT'.2.1))).symm
  have hq1_in : inArc a b q1 := mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp (by rw [ht]; simp)).1)
  have hd_p1 : cycDist q0 p1 = n - cycDist p1 q0 := by
    have hs := cycDist_shift p1 q0 p1; rw [cycDist_self, ite_eq_right (by omega)] at hs; omega
  have hd_q1 : cycDist q0 q1 = cycDist p1 q1 + n - cycDist p1 q0 := by
    rw [cycDist_shift p1 q0 q1, ite_eq_right (by omega)]
  have hd_q2 : cycDist q0 q2 = cycDist p1 q2 + n - cycDist p1 q0 := by
    rw [cycDist_shift p1 q0 q2, ite_eq_right (by omega)]
  have hlt_q0 := cycDist_lt p1 q0
  have htrap := proper_arc_trapped_between hq0_not hq2_not hq1_in (by omega)
  have htT : Inter.inter (rowSupp A t) T = {p1} := by
    have hsub_p1 : LE.le (Inter.inter (rowSupp A t) T) {p1} := by
      intro x hx; rw [Finset.mem_singleton]
      have hx_b := htrap x (mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp hx).1))
      by_cases hle_p1 : cycDist q0 x <= cycDist q0 p1
      . rcases hnext_q0p1.2.2.2 x (Finset.mem_union_left T' (Finset.mem_inter.mp hx).2) hle_p1 with h | h
        . rw [h, cycDist_self] at hx_b; omega
        . exact h
      . exfalso
        have hs := cycDist_shift p1 q0 x
        have hx_in : inArc p1 p2 x := by
          unfold inArc; by_cases hle : cycDist p1 q0 <= cycDist p1 x
          . rw [ite_eq_left hle] at hs; have := cycDist_lt p1 x; omega
          . rw [ite_eq_right hle] at hs; omega
        rcases hnextT.2.2.2 x (Finset.mem_inter.mp hx).2 hx_in with h | h
        . rw [h] at hle_p1; exact hle_p1 (le_refl _)
        . rw [h] at hs hx_b hle_p1; by_cases hle : cycDist p1 q0 <= cycDist p1 p2
          . rw [ite_eq_left hle] at hs; have := cycDist_lt p1 p2; omega
          . rw [ite_eq_right hle] at hs; omega
    cases hT.1 t with | intro x hx =>
    have hxp1 : x = p1 := Finset.mem_singleton.mp (hsub_p1 hx)
    subst hxp1; exact Finset.Subset.antisymm hsub_p1 (Finset.singleton_subset_iff.mpr hx)
  exact And.intro hadj0.1 (And.intro (Finset.mem_sdiff.mpr (And.intro hnextT'.1 hq1_notT))
    (Exists.intro t (And.intro htT ht)))

/-- Lemma 5.10 (full two-sided statement via `revFin` symmetry). -/
theorem lemma510_nested_arc_edges {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    {p1 p2 q1 q2 : Fin n} (hnextT : IsNextIn T p1 p2) (hnextT' : IsNextIn T' q1 q2)
    (h01 : 0 < cycDist p1 q1) (h12 : cycDist p1 q1 < cycDist p1 q2)
    (h2p : cycDist p1 q2 < cycDist p1 p2) :
    (forall q0 : Fin n, IsNextIn T' q0 q1 -> JointSatDir A T T' p1 q0 -> JointSatDir A T T' p1 q1) /\
    (forall q3 : Fin n, IsNextIn T' q2 q3 -> JointSatDir A T T' p2 q3 -> JointSatDir A T T' p2 q2) := by
  refine And.intro (fun q0 h01n hadj0 => lemma510_left hA hcirc hT hT' hne hnextT hnextT' h01 h12 h2p h01n hadj0)
    fun q3 h23n hadj3 => ?_
  have hrev := revMat_preserves hA hcirc hT hT'
  have hne' : Ne (T.image revFin) (T'.image revFin) := fun heq => hne (by
    ext x; have h := Finset.ext_iff.mp heq (revFin x)
    simp only [Finset.mem_image] at h
    constructor
    . intro hx
      cases h.mp (Exists.intro x (And.intro hx rfl)) with | intro y hy => rw [<- revFin_injective n hy.2]; exact hy.1
    . intro hx
      cases h.mpr (Exists.intro x (And.intro hx rfl)) with | intro y hy => rw [<- revFin_injective n hy.2]; exact hy.1)
  have hd_q2 : cycDist (revFin p2) (revFin q2) = cycDist p1 p2 - cycDist p1 q2 := by
    rw [cycDist_revFin, cycDist_shift p1 q2 p2, ite_eq_left (le_of_lt h2p)]
  have hd_q1 : cycDist (revFin p2) (revFin q1) = cycDist p1 p2 - cycDist p1 q1 := by
    rw [cycDist_revFin, cycDist_shift p1 q1 p2, ite_eq_left (by omega)]
  have hd_p1 : cycDist (revFin p2) (revFin p1) = cycDist p1 p2 := cycDist_revFin p1 p2
  exact (hrev.2.2.2.2 p2 q2).mp (lemma510_left hrev.1 hrev.2.1 hrev.2.2.1 hrev.2.2.2.1 hne'
    (isNextIn_image_revFin hnextT) (isNextIn_image_revFin hnextT')
    (by omega) (by omega) (by omega) (isNextIn_image_revFin h23n) ((hrev.2.2.2.2 p2 q3).mpr hadj3))

private theorem simple_walk_bipartite_card {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    {u v : Fin n} {L : List (Fin n)} (hW : JointSatWalk A T T' u v L) (hnd : L.Nodup) :
    let S := L.toFinset
    (Membership.mem (T \ T') u -> Membership.mem (T \ T') v -> (Inter.inter S (T \ T')).card =
      (Inter.inter S (T' \ T)).card + 1) /\
    (Membership.mem (T \ T') u -> Membership.mem (T' \ T) v -> (Inter.inter S (T \ T')).card =
      (Inter.inter S (T' \ T)).card) /\
    (Membership.mem (T' \ T) u -> Membership.mem (T \ T') v -> (Inter.inter S (T \ T')).card =
      (Inter.inter S (T' \ T)).card) /\
    (Membership.mem (T' \ T) u -> Membership.mem (T' \ T) v -> (Inter.inter S (T' \ T)).card =
      (Inter.inter S (T \ T')).card + 1) := by
  induction hW with
  | @single w hw =>
    have hdisj_s : forall {A1 A2 : Finset (Fin n)}, Membership.mem (A1 \ A2) w ->
        (Inter.inter ([w].toFinset) (A1 \ A2)).card = 1 /\ (Inter.inter ([w].toFinset) (A2 \ A1)).card = 0 := by
      intro A1 A2 hw1
      have h1 : Inter.inter ([w].toFinset) (A1 \ A2) = {w} := by
        ext x; simp; intro h; subst h; exact Finset.mem_sdiff.mp hw1
      have h2 : Inter.inter ([w].toFinset) (A2 \ A1) = EmptyCollection.emptyCollection := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx; simp at hx
        exact (Finset.mem_sdiff.mp hw1).2 (by rw [<- hx.1]; exact hx.2.1)
      rw [h1, h2]; simp
    refine And.intro (fun h1 _ => by have := hdisj_s h1; omega)
      (And.intro (fun h1 h2 => absurd (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).2)
      (And.intro (fun h2 h1 => absurd (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).2)
        (fun h2 _ => by have := hdisj_s h2; omega)))
  | @step a b c rest hab hrest ih =>
    have hnc := List.nodup_cons.mp hnd; have hih := ih hnc.2
    have ha_notS : Not (Membership.mem rest.toFinset a) := by simpa using hnc.1
    have hstep_c : forall {A1 A2 : Finset (Fin n)}, Membership.mem (A1 \ A2) a ->
        (Inter.inter (a :: rest).toFinset (A1 \ A2)).card = (Inter.inter rest.toFinset (A1 \ A2)).card + 1 /\
        (Inter.inter (a :: rest).toFinset (A2 \ A1)).card = (Inter.inter rest.toFinset (A2 \ A1)).card := by
      intro A1 A2 ha1
      have h1 : Inter.inter (a :: rest).toFinset (A1 \ A2) = insert a (Inter.inter rest.toFinset (A1 \ A2)) := by
        ext x; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]; constructor
        . intro hx; rcases hx.1 with rfl | hx1; exact Or.inl rfl; exact Or.inr (And.intro hx1 hx.2)
        . intro hx; rcases hx with rfl | hx; exact And.intro (Or.inl rfl) ha1; exact And.intro (Or.inr hx.1) hx.2
      have h2 : Inter.inter (a :: rest).toFinset (A2 \ A1) = Inter.inter rest.toFinset (A2 \ A1) := by
        ext x; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]; constructor
        . intro hx
          rcases hx.1 with rfl | hx1
          exact absurd (Finset.mem_sdiff.mp hx.2).1 (Finset.mem_sdiff.mp ha1).2; exact And.intro hx1 hx.2
        . intro hx; exact And.intro (Or.inr hx.1) hx.2
      rw [h1, h2, Finset.card_insert_of_notMem (fun hm => ha_notS (Finset.mem_inter.mp hm).1)]; exact And.intro rfl rfl
    have hbR : Membership.mem (T \ T') a -> Membership.mem (T' \ T) b := fun ha1 => by
      rcases hab with hd | hd; exact hd.2.1; exact absurd (Finset.mem_sdiff.mp ha1).1 (Finset.mem_sdiff.mp hd.2.1).2
    have hbL : Membership.mem (T' \ T) a -> Membership.mem (T \ T') b := fun ha2 => by
      rcases hab with hd | hd; exact absurd (Finset.mem_sdiff.mp hd.1).1 (Finset.mem_sdiff.mp ha2).2; exact hd.1
    refine And.intro (fun ha1 hc1 => by have := hstep_c ha1; have := hih.2.2.1 (hbR ha1) hc1; omega)
      (And.intro (fun ha1 hc2 => by have := hstep_c ha1; have := hih.2.2.2 (hbR ha1) hc2; omega)
      (And.intro (fun ha2 hc1 => by have := hstep_c ha2; have := hih.1 (hbL ha2) hc1; omega)
        (fun ha2 hc2 => by have := hstep_c ha2; have := hih.2.1 (hbL ha2) hc2; omega)))

/-- Lemma 5.11: if `T` is contained in a single component of `G_A(T, T')`, then `G_A(T, T')` is
either connected or almost-connected, and in the latter case `T.card = T'.card`. -/
theorem lemma511_support_in_component {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    (hcomp : forall p1 p2 : Fin n, Membership.mem T p1 -> Membership.mem T p2 ->
      JointSatReach A T T' p1 p2) :
    IsConnectedG A T T' \/ (IsAlmostConnected A T T' /\ T.card = T'.card) := by
  let U := Union.union T T'
  have hT_ge2 : 2 <= T.card := (remark24_transversal_bounds hA).1 T hT |>.1
  cases Finset.card_pos.mp (by omega : 0 < T.card) with | intro p0 hp0 =>
  have hT_sub_diff : LE.le T (T \ T') := fun p hp => by
    cases hcomp p p hp hp with | intro L hL =>
    rcases Finset.mem_union.mp (jointSatWalk_mem_symmDiff hL p (jointSatWalk_endpoints_mem hL).1) with h1 | h2
    . exact h1
    . exact absurd hp (Finset.mem_sdiff.mp h2).2
  have hsymm_eq_U : symmDiffFin T T' = U := by
    ext x; simp only [U, mem_symmDiffFin_iff, Finset.mem_union]; constructor
    . intro h; rcases h with h1 | h2; exact Or.inl h1.1; exact Or.inr h2.1
    . intro h; rcases h with h1 | h2
      . exact Or.inl (And.intro h1 (Finset.mem_sdiff.mp (hT_sub_diff h1)).2)
      . exact Or.inr (And.intro h2 fun hxT => (Finset.mem_sdiff.mp (hT_sub_diff hxT)).2 h2)
  classical
  let F : Finset (Fin n) := U.filter fun x => JointSatReach A T T' p0 x
  have hT_sub_F : LE.le T F := fun p hp =>
    Finset.mem_filter.mpr (And.intro (Finset.mem_union_left T' hp) (hcomp p0 p hp0 hp))
  by_cases hFU : F = U
  . refine Or.inl
      (And.intro (Exists.intro p0 (by rw [hsymm_eq_U]; exact Finset.mem_union_left T' hp0)) fun u v hu hv => ?_)
    rw [hsymm_eq_U, <- hFU] at hu hv
    exact jointSatReach_trans (jointSatReach_symm (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
  . refine Or.inr ?_
    have hcomp_ne : (U \ F).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp; rw [Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hFU (Finset.Subset.antisymm (Finset.filter_subset _ U) hemp)
    cases hcomp_ne with | intro z hz =>
    have hzU : Membership.mem U z := (Finset.mem_sdiff.mp hz).1
    have hzNotF : Not (Membership.mem F z) := (Finset.mem_sdiff.mp hz).2
    have hzNotT : Not (Membership.mem T z) := fun h => hzNotF (hT_sub_F h)
    have hzT' : Membership.mem T' z := by rcases Finset.mem_union.mp hzU with h | h; exact absurd h hzNotT; exact h
    cases Finset.exists_min_image T (cycDist z) (Exists.intro p0 hp0) with | intro pFirst hpFirst =>
    cases Finset.exists_max_image T (cycDist z) (Exists.intro p0 hp0) with | intro pLast hpLast =>
    have hne_FL : Ne pFirst pLast := fun heq => by
      subst heq
      have hsub1 : LE.le T {pFirst} := fun x hx => by
        rw [Finset.mem_singleton]; exact cycDist_inj (le_antisymm (hpLast.2 x hx) (hpFirst.2 x hx))
      have := Finset.card_le_card hsub1; simp at this; omega
    have hFL_lt : cycDist z pFirst < cycDist z pLast :=
      lt_of_le_of_ne (hpFirst.2 pLast hpLast.1) fun h => hne_FL (cycDist_inj h)
    have hpF_pos : 0 < cycDist z pFirst := Nat.pos_of_ne_zero fun h =>
      hzNotT (by rw [<- (cycDist_eq_zero_iff z pFirst).mp h]; exact hpFirst.1)
    have hnext_LF : IsNextIn T pLast pFirst := by
      refine And.intro hpLast.1 (And.intro hpFirst.1 (And.intro hne_FL.symm fun x hxT hxArc => ?_))
      have h1 := hpFirst.2 x hxT; have h2 := hpLast.2 x hxT; have hltL := cycDist_lt z pLast
      have hs1 := cycDist_shift z pLast x; have hs2 := cycDist_shift z pLast pFirst
      rw [ite_eq_right (by omega)] at hs2; unfold inArc at hxArc
      by_cases hle : cycDist z pLast <= cycDist z x
      . exact Or.inl (cycDist_inj (le_antisymm h2 hle))
      . rw [ite_eq_right hle] at hs1; rw [hs1, hs2] at hxArc; exact Or.inr (cycDist_inj (le_antisymm (by omega) h1))
    cases exists_simple_jointSatWalk (hcomp pFirst pLast hpFirst.1 hpLast.1) with | intro Lfl hLfl =>
    have hLfl_sub_F : forall x, Membership.mem Lfl x -> Membership.mem F x := fun x hx => by
      cases jointSatWalk_drop_nodup hLfl.1 hLfl.2 hx with | intro Lx hLx =>
      exact Finset.mem_filter.mpr (And.intro (by rw [<- hsymm_eq_U]; exact jointSatWalk_mem_symmDiff hLfl.1 x hx)
        (jointSatReach_trans (hcomp p0 pLast hp0 hpLast.1) (jointSatReach_symm (Exists.intro Lx hLx.1))))
    have hLfl_fwd : IsForwardChain U pFirst pLast Lfl := by
      rcases simple_walk_monotone_chain hA hcirc hT hT' hne hLfl.1 hLfl.2 with hF | hB
      . exact hF
      . exfalso
        have hz_in : inArc pLast pFirst z := by
          unfold inArc; have hs1 := cycDist_shift z pLast z; have hs2 := cycDist_shift z pLast pFirst
          have hltL := cycDist_lt z pLast
          rw [cycDist_self, ite_eq_right (by omega)] at hs1; rw [ite_eq_right (by omega)] at hs2; omega
        exact hzNotF
          (hLfl_sub_F z
            (List.mem_reverse.mp ((forwardChain_covers_arc hB (List.nodup_reverse.mpr hLfl.2)).2 z hzU hz_in)))
    let S : Finset (Fin n) := T'.filter fun q => cycDist pLast q < cycDist pLast pFirst
    have hz_in_S : Membership.mem S z := by
      refine Finset.mem_filter.mpr (And.intro hzT' ?_)
      have hs1 := cycDist_shift z pLast z; have hs2 := cycDist_shift z pLast pFirst; have hltL := cycDist_lt z pLast
      rw [cycDist_self, ite_eq_right (by omega)] at hs1; rw [ite_eq_right (by omega)] at hs2; omega
    have hS_eq_z : S = {z} := by
      by_contra hne_z
      have hS_ge2 : 2 <= S.card := by
        have hpos : 1 <= S.card := Finset.card_pos.mpr (Exists.intro z hz_in_S)
        by_contra hlt; cases Finset.card_eq_one.mp (by omega : S.card = 1) with | intro w hw =>
        have hzw : z = w := Finset.mem_singleton.mp (by rw [<- hw]; exact hz_in_S)
        subst hzw; exact hne_z hw
      cases Finset.exists_min_image S (cycDist pLast) (Exists.intro z hz_in_S) with | intro q1 hq1 =>
      cases Finset.exists_max_image S (cycDist pLast) (Exists.intro z hz_in_S) with | intro q2 hq2 =>
      have hq1_T' : Membership.mem T' q1 := (Finset.mem_filter.mp hq1.1).1
      have hq2_T' : Membership.mem T' q2 := (Finset.mem_filter.mp hq2.1).1
      have hq1_ne_q2 : Ne q1 q2 := fun heq => by
        subst heq; have hsub1 : LE.le S {q1} := fun x hx => by
          rw [Finset.mem_singleton]; exact cycDist_inj (le_antisymm (hq2.2 x hx) (hq1.2 x hx))
        have := Finset.card_le_card hsub1; simp at this; omega
      have hq1_lt_q2 : cycDist pLast q1 < cycDist pLast q2 :=
        lt_of_le_of_ne (hq1.2 q2 hq2.1) fun h => hq1_ne_q2 (cycDist_inj h)
      have hq1_pos : 0 < cycDist pLast q1 := Nat.pos_of_ne_zero fun h =>
        (Finset.mem_sdiff.mp (hT_sub_diff hpLast.1)).2 (by rw [<- (cycDist_eq_zero_iff pLast q1).mp h]; exact hq1_T')
      have hq2_lt_F : cycDist pLast q2 < cycDist pLast pFirst := (Finset.mem_filter.mp hq2.1).2
      have hT'_ge2 : 2 <= T'.card := (remark24_transversal_bounds hA).1 T' hT' |>.1
      cases exists_isNextIn_right hT'_ge2 hq1_T' with | intro q1' hq1' =>
      have hq1'_le_q2 : cycDist pLast q1' <= cycDist pLast q2 := by
        have hmin := isNextIn_min_cycDist hq1' hq2_T' hq1_ne_q2.symm
        have hs1 := cycDist_shift pLast q1 q1'; have hs2 := cycDist_shift pLast q1 q2
        rw [ite_eq_left (le_of_lt hq1_lt_q2)] at hs2
        by_cases hle : cycDist pLast q1 <= cycDist pLast q1'
        . rw [ite_eq_left hle] at hs1; omega
        . rw [ite_eq_right hle] at hs1; have := cycDist_lt pLast q2; omega
      have hq1_lt_q1' : cycDist pLast q1 < cycDist pLast q1' := by
        by_contra hge
        have hlt : cycDist pLast q1' < cycDist pLast q1 :=
          lt_of_le_of_ne (Nat.le_of_not_lt hge) fun h => hq1'.2.2.1 (cycDist_inj h).symm
        have := hq1.2 q1' (Finset.mem_filter.mpr (And.intro hq1'.2.1 (by omega))); omega
      have hq1'_eq_q2 : q1' = q2 := by
        by_contra hne'
        have hlt2 : cycDist pLast q1' < cycDist pLast q2 := lt_of_le_of_ne hq1'_le_q2 fun h => hne' (cycDist_inj h)
        cases minimalTransversal_unique_hit hT' hq1'.2.1 with | intro t ht =>
        cases rowSupp_isProperArc hA hcirc t with | intro a ha => cases ha with | intro b hb =>
          cases hb with | intro _ hr =>
        have hq1_not : Not (inArc a b q1) := fun hm =>
          hq1'.2.2.1
            (Finset.mem_singleton.mp
              (by rw [<- ht]
                  exact Finset.mem_inter.mpr (And.intro (by rw [hr.1]; exact mem_circArc_iff.mpr hm) hq1_T')))
        have hq2_not : Not (inArc a b q2) := fun hm =>
          hne' (Finset.mem_singleton.mp
            (by rw [<- ht]
                exact Finset.mem_inter.mpr (And.intro (by rw [hr.1]; exact mem_circArc_iff.mpr hm) hq2_T'))).symm
        have hq1'_in : inArc a b q1' :=
          mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp (by rw [ht]; simp)).1)
        have hd1 : cycDist q1 q1' = cycDist pLast q1' - cycDist pLast q1 := by
          rw [cycDist_shift pLast q1 q1', ite_eq_left (le_of_lt hq1_lt_q1')]
        have hd2 : cycDist q1 q2 = cycDist pLast q2 - cycDist pLast q1 := by
          rw [cycDist_shift pLast q1 q2, ite_eq_left (le_of_lt hq1_lt_q2)]
        have htrap := proper_arc_trapped_between hq1_not hq2_not hq1'_in (by omega)
        cases hT.1 t with | intro x hx =>
        have hx_b := htrap x (mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp hx).1))
        have hs := cycDist_shift pLast q1 x
        have hx_in : inArc pLast pFirst x := by
          unfold inArc; by_cases hle : cycDist pLast q1 <= cycDist pLast x
          . rw [ite_eq_left hle] at hs; omega
          . rw [ite_eq_right hle] at hs; have := cycDist_lt pLast pFirst; omega
        rcases hnext_LF.2.2.2 x (Finset.mem_inter.mp hx).2 hx_in with h1 | h2
        . rw [h1] at hs hx_b; rw [cycDist_self, ite_eq_right (by omega)] at hs; have := cycDist_lt pLast q2; omega
        . rw [h2] at hs hx_b; rw [ite_eq_left (by omega)] at hs; omega
      subst q1'
      have h510 := lemma510_nested_arc_edges hA hcirc hT hT' hne hnext_LF hq1' hq1_pos hq1_lt_q2 hq2_lt_F
      have hhead_ex : exists q3 : Fin n, JointSatDir A T T' pFirst q3 /\ IsNextIn U pFirst q3 /\ Membership.mem Lfl q3
        := by
        have hW_fl := hLfl.1; have hF_fl := hLfl_fwd
        cases hW_fl with
        | single _ => exact absurd rfl hne_FL
        | @step _ q3 _ rest hFq3 hWrest =>
          have hdir3 : JointSatDir A T T' pFirst q3 := by
            rcases hFq3 with hd | hd; exact hd; exact absurd hpFirst.1 (Finset.mem_sdiff.mp hd.2.1).2
          have hnext_Fq3 : IsNextIn U pFirst q3 := by
            cases hF_fl with
            | single _ => exact absurd rfl hne_FL
            | step hnext_x hrest_f =>
              cases hWrest with
              | single _ => cases hrest_f with | single _ => exact hnext_x | step _ _ => contradiction
              | step _ _ => cases hrest_f with | single _ => contradiction | step _ _ => exact hnext_x
          exact Exists.intro q3
            (And.intro hdir3 (And.intro hnext_Fq3 (List.mem_cons_of_mem _ (jointSatWalk_endpoints_mem hWrest).1)))
      have hq2_in_F : Membership.mem F q2 := by
        cases hhead_ex with | intro q3 hq3 =>
        have hdir3 := hq3.1; have hnext_Fq3 := hq3.2.1; have hq3_L := hq3.2.2
        have hq3_T' : Membership.mem T' q3 := (Finset.mem_sdiff.mp hdir3.2.1).1
        by_cases h23 : q2 = q3
        . rw [h23]; exact hLfl_sub_F q3 hq3_L
        . have hnext_q2q3 : IsNextIn T' q2 q3 := by
            refine And.intro hq2_T' (And.intro hq3_T' (And.intro h23 fun x hxT' hxArc => ?_))
            have hq3_ge_F : cycDist pLast pFirst < cycDist pLast q3 := by
              have hne_q3_F : Ne q3 pFirst := (jointSatAdj_ne (Or.inl hdir3)).symm
              by_contra hle
              have hq3_S : Membership.mem S q3 :=
                Finset.mem_filter.mpr
                  (And.intro hq3_T' (lt_of_le_of_ne (Nat.le_of_not_lt hle) fun h => hne_q3_F (cycDist_inj h)))
              have hle2 := hq2.2 q3 hq3_S
              have hq3_not_L : Not (inArc pFirst pLast q3) := by
                unfold inArc; have hs1 := cycDist_shift pLast pFirst q3; have hs2 := cycDist_shift pLast pFirst pLast
                have hq3_pos : 0 < cycDist pLast q3 := Nat.pos_of_ne_zero fun h =>
                  (Finset.mem_sdiff.mp (hT_sub_diff hpLast.1)).2
                    (by rw [<- (cycDist_eq_zero_iff pLast q3).mp h]; exact hq3_T')
                have := cycDist_lt pLast pFirst
                rw [cycDist_self, ite_eq_right (by omega)] at hs2; rw [ite_eq_right (by omega)] at hs1; omega
              exact hq3_not_L ((forwardChain_covers_arc hLfl_fwd hLfl.2).1 q3 hq3_L)
            have hd_F : cycDist q2 pFirst = cycDist pLast pFirst - cycDist pLast q2 := by
              rw [cycDist_shift pLast q2 pFirst, ite_eq_left (le_of_lt hq2_lt_F)]
            have hd_q3 : cycDist q2 q3 = cycDist pLast q3 - cycDist pLast q2 := by
              rw [cycDist_shift pLast q2 q3, ite_eq_left (by omega)]
            by_cases hleF : cycDist q2 x <= cycDist q2 pFirst
            . have hs := cycDist_shift pLast q2 x
              have hx_in_S : Membership.mem S x := by
                refine Finset.mem_filter.mpr (And.intro hxT' ?_)
                by_cases hge : cycDist pLast q2 <= cycDist pLast x
                . rw [ite_eq_left hge] at hs
                  have hne_F : Ne x pFirst := fun h =>
                    (Finset.mem_sdiff.mp (hT_sub_diff hpFirst.1)).2 (by rw [<- h]; exact hxT')
                  have : cycDist pLast x <= cycDist pLast pFirst := by omega
                  exact lt_of_le_of_ne this fun h => hne_F (cycDist_inj h)
                . rw [ite_eq_right hge] at hs; have := cycDist_lt pLast pFirst; omega
              have hx_le := hq2.2 x hx_in_S
              by_cases hge : cycDist pLast q2 <= cycDist pLast x
              . exact Or.inl (cycDist_inj (le_antisymm hx_le hge))
              . rw [ite_eq_right hge] at hs; have := cycDist_lt pLast pFirst; omega
            . have hx_in_Fq3 : inArc pFirst q3 x := by
                unfold inArc; unfold inArc at hxArc
                have hs1 := cycDist_shift q2 pFirst x; have hs2 := cycDist_shift q2 pFirst q3
                rw [ite_eq_left (by omega)] at hs1; rw [ite_eq_left (by omega)] at hs2; omega
              rcases hnext_Fq3.2.2.2 x (Finset.mem_union_right T hxT') hx_in_Fq3 with h | h
              . exact absurd hxT' (by rw [h]; exact (Finset.mem_sdiff.mp (hT_sub_diff hpFirst.1)).2)
              . exact Or.inr h
          exact Finset.mem_filter.mpr (And.intro (Finset.mem_union_right T hq2_T')
            (jointSatReach_trans (hcomp p0 pFirst hp0 hpFirst.1)
              (jointSatReach_of_adj (Or.inl (h510.2 q3 hnext_q2q3 hdir3)))))
      have hq1_in_F : Membership.mem F q1 := by
        cases jointSatWalk_reverse hLfl.1 with | intro Lrev hLrev =>
        cases exists_simple_jointSatWalk (Exists.intro Lrev hLrev.1) with | intro Lr hLr =>
        have hLr_sub_F : forall x, Membership.mem Lr x -> Membership.mem F x := fun x hx => by
          cases jointSatWalk_drop_nodup hLr.1 hLr.2 hx with | intro Lx hLx =>
          exact Finset.mem_filter.mpr (And.intro (by rw [<- hsymm_eq_U]; exact jointSatWalk_mem_symmDiff hLr.1 x hx)
            (jointSatReach_trans (hcomp p0 pFirst hp0 hpFirst.1) (jointSatReach_symm (Exists.intro Lx hLx.1))))
        have hLr_bwd : IsForwardChain U pFirst pLast Lr.reverse := by
          rcases simple_walk_monotone_chain hA hcirc hT hT' hne hLr.1 hLr.2 with hF | hB
          . exfalso
            have hz_in : inArc pLast pFirst z := by
              unfold inArc; have hs1 := cycDist_shift z pLast z; have hs2 := cycDist_shift z pLast pFirst
              have hltL := cycDist_lt z pLast
              rw [cycDist_self, ite_eq_right (by omega)] at hs1; rw [ite_eq_right (by omega)] at hs2; omega
            exact hzNotF (hLr_sub_F z ((forwardChain_covers_arc hF hLr.2).2 z hzU hz_in))
          . exact hB
        have hq0_ex : exists q0 : Fin n, JointSatDir A T T' pLast q0 /\ Membership.mem Lr q0 := by
          have hW_r := hLr.1
          cases hW_r with
          | single _ => exact absurd rfl hne_FL.symm
          | @step _ q0 _ rest hLq0 hWrest =>
            have hdir0 : JointSatDir A T T' pLast q0 := by
              rcases hLq0 with hd | hd; exact hd; exact absurd hpLast.1 (Finset.mem_sdiff.mp hd.2.1).2
            exact Exists.intro q0 (And.intro hdir0 (List.mem_cons_of_mem _ (jointSatWalk_endpoints_mem hWrest).1))
        cases hq0_ex with | intro q0 hq0 =>
        have hdir0 := hq0.1; have hq0_Lr := hq0.2
        have hq0_T' : Membership.mem T' q0 := (Finset.mem_sdiff.mp hdir0.2.1).1
        by_cases h01' : q0 = q1
        . rw [h01'] at hq0_Lr; exact hLr_sub_F q1 hq0_Lr
        . have hnext_q0L : IsNextIn U q0 pLast := by
            rcases remark54_edge_isNextIn_union hA hcirc hT hT' hne (Or.inl hdir0) with hF | hB
            . exfalso
              have hq0_S : Membership.mem S q0 := Finset.mem_filter.mpr (And.intro hq0_T' (by
                have hlt := isNextIn_min_cycDist hF.1 hzU (fun h => hzNotT (by rw [h]; exact hpLast.1))
                have := (Finset.mem_filter.mp hz_in_S).2; omega))
              have hq0_not_L : Not (inArc pFirst pLast q0) := by
                unfold inArc; have hs1 := cycDist_shift pLast pFirst q0; have hs2 := cycDist_shift pLast pFirst pLast
                have hq0_pos : 0 < cycDist pLast q0 := Nat.pos_of_ne_zero fun h =>
                  (Finset.mem_sdiff.mp (hT_sub_diff hpLast.1)).2
                    (by rw [<- (cycDist_eq_zero_iff pLast q0).mp h]; exact hq0_T')
                have hltF := cycDist_lt pLast pFirst; have hlt0 := cycDist_lt pLast q0
                have hq0_ltF := (Finset.mem_filter.mp hq0_S).2
                rw [cycDist_self, ite_eq_right (by omega)] at hs2; rw [ite_eq_right (by omega)] at hs1; omega
              exact hq0_not_L
                ((forwardChain_covers_arc hLr_bwd (List.nodup_reverse.mpr hLr.2)).1 q0 (List.mem_reverse.mpr hq0_Lr))
            . exact hB.1
          have hnext_q0q1 : IsNextIn T' q0 q1 := by
            refine And.intro hq0_T' (And.intro hq1_T' (And.intro h01' fun x hxT' hxArc => ?_))
            have hq0_ge_F : cycDist pLast pFirst < cycDist pLast q0 := by
              have hq0_in_FL : inArc pFirst pLast q0 :=
                (forwardChain_covers_arc hLr_bwd (List.nodup_reverse.mpr hLr.2)).1 q0 (List.mem_reverse.mpr hq0_Lr)
              have hne_F : Ne q0 pFirst := fun h =>
                (Finset.mem_sdiff.mp (hT_sub_diff hpFirst.1)).2 (by rw [<- h]; exact hq0_T')
              have hne_L : Ne q0 pLast := (jointSatAdj_ne (Or.inl hdir0)).symm
              have hnot_LF : Not (inArc pLast pFirst q0) := fun hm => by
                rcases (inArc_both_iff pFirst pLast q0).mp (And.intro hq0_in_FL hm) with h | h
                exact hne_F h; exact hne_L h
              unfold inArc at hnot_LF; omega
            have hd_L : cycDist q0 pLast = n - cycDist pLast q0 := by
              have hs := cycDist_shift pLast q0 pLast; rw [cycDist_self, ite_eq_right (by omega)] at hs; omega
            have hd_q1 : cycDist q0 q1 = cycDist pLast q1 + n - cycDist pLast q0 := by
              rw [cycDist_shift pLast q0 q1, ite_eq_right (by omega)]
            have hlt_q0 := cycDist_lt pLast q0
            by_cases hleL : cycDist q0 x <= cycDist q0 pLast
            . rcases hnext_q0L.2.2.2 x (Finset.mem_union_right T hxT') hleL with h | h
              . exact Or.inl h
              . exact absurd hxT' (by rw [h]; exact (Finset.mem_sdiff.mp (hT_sub_diff hpLast.1)).2)
            . have hs := cycDist_shift pLast q0 x; unfold inArc at hxArc
              have hx_lt1 : cycDist pLast x <= cycDist pLast q1 := by
                by_cases hge : cycDist pLast q0 <= cycDist pLast x
                . rw [ite_eq_left hge] at hs; have := cycDist_lt pLast x; omega
                . rw [ite_eq_right hge] at hs; omega
              have hx_S : Membership.mem S x := Finset.mem_filter.mpr (And.intro hxT' (by omega))
              exact Or.inr (cycDist_inj (le_antisymm hx_lt1 (hq1.2 x hx_S)))
          exact Finset.mem_filter.mpr (And.intro (Finset.mem_union_right T hq1_T')
            (jointSatReach_trans (hcomp p0 pLast hp0 hpLast.1)
              (jointSatReach_of_adj (Or.inl (h510.1 q0 hnext_q0q1 hdir0)))))
      have hz_in_12 : z = q1 \/ z = q2 := by
        have hz_arc : inArc q1 q2 z := by
          unfold inArc; rw [cycDist_shift pLast q1 z, cycDist_shift pLast q1 q2,
            ite_eq_left (hq1.2 z hz_in_S), ite_eq_left (le_of_lt hq1_lt_q2)]
          have := hq2.2 z hz_in_S; omega
        exact hq1'.2.2.2 z hzT' hz_arc
      rcases hz_in_12 with rfl | rfl
      . exact hzNotF hq1_in_F
      . exact hzNotF hq2_in_F
    -- Now S = {z}, so Lfl.toFinset = U.erase z = F!
    have hLfl_eq_erase : Lfl.toFinset = U.erase z := by
      ext x; simp only [List.mem_toFinset, Finset.mem_erase]
      constructor
      . intro hx
        have hxF := hLfl_sub_F x hx
        exact And.intro (fun h => hzNotF (by rw [<- h]; exact hxF)) (Finset.mem_filter.mp hxF).1
      . intro hx
        have hx_in_FL : inArc pFirst pLast x := by
          rcases Finset.mem_union.mp hx.2 with hxT | hxT'
          . have h1 := hpFirst.2 x hxT; have h2 := hpLast.2 x hxT
            unfold inArc
            rw [cycDist_shift z pFirst x, cycDist_shift z pFirst pLast, ite_eq_left h1, ite_eq_left (le_of_lt hFL_lt)]
            omega
          . have hx_notS : Not (Membership.mem S x) := fun hm =>
              hx.1 (Finset.mem_singleton.mp (by rw [<- hS_eq_z]; exact hm))
            have hge : cycDist pLast pFirst <= cycDist pLast x := by
              by_contra hlt; exact hx_notS (Finset.mem_filter.mpr (And.intro hxT' (Nat.lt_of_not_le hlt)))
            rcases inArc_dichotomy hne_FL x with h1 | h2
            . exact h1
            . exfalso
              have hxF : x = pFirst := cycDist_inj (le_antisymm h2 hge)
              exact (Finset.mem_sdiff.mp (hT_sub_diff hpFirst.1)).2 (by rw [<- hxF]; exact hxT')
        exact (forwardChain_covers_arc hLfl_fwd hLfl.2).2 x hx.2 hx_in_FL
    have hF_eq_erase : F = U.erase z := Finset.Subset.antisymm
      (fun x hx =>
        Finset.mem_erase.mpr (And.intro (fun h => hzNotF (by rw [<- h]; exact hx)) (Finset.mem_filter.mp hx).1))
      (fun x hx => hLfl_sub_F x (List.mem_toFinset.mp (by rw [hLfl_eq_erase]; exact hx)))
    have hiso : IsIsolatedNode A T T' z := by
      refine And.intro (by rw [hsymm_eq_U]; exact hzU) fun v hzv => ?_
      have hvU : Membership.mem U v := by rw [<- hsymm_eq_U]; exact jointSatAdj_mem_right hzv
      have hvF : Membership.mem F v := by
        rw [hF_eq_erase]; exact Finset.mem_erase.mpr (And.intro (jointSatAdj_ne hzv).symm hvU)
      exact hzNotF
        (Finset.mem_filter.mpr
          (And.intro hzU
            (jointSatReach_trans (Finset.mem_filter.mp hvF).2 (jointSatReach_of_adj (jointSatAdj_symm hzv)))))
    have halmost : IsAlmostConnected A T T' := by
      refine Exists.intro z
        (And.intro hiso
          (And.intro (Exists.intro p0 (by rw [hsymm_eq_U, <- hF_eq_erase]; exact hT_sub_F hp0)) fun u v hu hv => ?_))
      rw [hsymm_eq_U, <- hF_eq_erase] at hu hv
      exact jointSatReach_trans (jointSatReach_symm (Finset.mem_filter.mp hu).2) (Finset.mem_filter.mp hv).2
    have hcard_eq : T.card = T'.card := by
      have hbip := (simple_walk_bipartite_card hLfl.1 hLfl.2).1 (hT_sub_diff hpFirst.1) (hT_sub_diff hpLast.1)
      have hL_eq : Inter.inter Lfl.toFinset (T \ T') = T := by
        rw [hLfl_eq_erase]; ext x; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff, U, Finset.mem_union]
        constructor
        . intro h; exact h.2.1
        . intro h; exact And.intro (And.intro (fun heq => hzNotT (by rw [<- heq]; exact h)) (Or.inl h))
            (And.intro h (Finset.mem_sdiff.mp (hT_sub_diff h)).2)
      have hR_eq : Inter.inter Lfl.toFinset (T' \ T) = T'.erase z := by
        rw [hLfl_eq_erase]; ext x; simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_sdiff, U, Finset.mem_union]
        constructor
        . intro h; exact And.intro h.1.1 h.2.1
        . intro h; exact And.intro (And.intro h.1 (Or.inr h.2))
            (And.intro h.2 fun hxT => (Finset.mem_sdiff.mp (hT_sub_diff hxT)).2 h.2)
      rw [hL_eq, hR_eq, Finset.card_erase_of_mem hzT'] at hbip
      have hT'_pos : 1 <= T'.card := Finset.card_pos.mpr (Exists.intro z hzT')
      omega
    exact And.intro halmost hcard_eq

/-- Lemma 5.12: every minimal projected row of a row-circular matrix onto `U = T union T'` has
cardinality at most `3`. -/
theorem lemma512_minProjRow_card_le_three {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') {t : Fin m}
    (hmin : IsMinProjRow A (Union.union T T') t) :
    (Inter.inter (rowSupp A t) (Union.union T T')).card <= 3 := by
  let U := Union.union T T'
  change (Inter.inter (rowSupp A t) U).card <= 3
  have h55T := lemma55_row_inter_card_le_two hA hcirc hT t
  have h55T' := lemma55_row_inter_card_le_two hA hcirc hT' t
  have hle4 : (Inter.inter (rowSupp A t) U).card <= 4 := by
    rw [Finset.inter_union_distrib_left]
    exact le_trans (Finset.card_union_le _ _) (by omega)
  by_contra hgt3
  have hcard4 : (Inter.inter (rowSupp A t) U).card = 4 := by omega
  have hcardT2 : (Inter.inter (rowSupp A t) T).card = 2 := by
    have h4 := hcard4; rw [Finset.inter_union_distrib_left] at h4
    have := Finset.card_union_le (Inter.inter (rowSupp A t) T) (Inter.inter (rowSupp A t) T'); omega
  have hcardT'2 : (Inter.inter (rowSupp A t) T').card = 2 := by
    have h4 := hcard4; rw [Finset.inter_union_distrib_left] at h4
    have := Finset.card_union_le (Inter.inter (rowSupp A t) T) (Inter.inter (rowSupp A t) T'); omega
  have hdisj_t : Disjoint (Inter.inter (rowSupp A t) T) (Inter.inter (rowSupp A t) T') := by
    rw [Finset.disjoint_iff_inter_eq_empty, <- Finset.card_eq_zero]
    have hcu := Finset.card_union_add_card_inter (Inter.inter (rowSupp A t) T) (Inter.inter (rowSupp A t) T')
    rw [<- Finset.inter_union_distrib_left] at hcu
    change (Inter.inter (rowSupp A t) U).card + _ = _ at hcu; omega
  cases rowSupp_isProperArc hA hcirc t with | intro a0 ha0 => cases ha0 with | intro b0 hb0 =>
    cases hb0 with | intro r0 hr0 =>
  let CtU := Inter.inter (rowSupp A t) U
  have hCtU_card : CtU.card = 4 := hcard4
  have hCtU_ne : CtU.Nonempty := Finset.card_pos.mp (by omega)
  cases Finset.exists_min_image CtU (cycDist r0) hCtU_ne with | intro h hh =>
  have hrem1 : (CtU.erase h).Nonempty := by rw [<- Finset.card_pos, Finset.card_erase_of_mem hh.1]; omega
  cases Finset.exists_min_image (CtU.erase h) (cycDist r0) hrem1 with | intro i hi =>
  have hrem2 : ((CtU.erase h).erase i).Nonempty := by
    rw [<- Finset.card_pos, Finset.card_erase_of_mem hi.1, Finset.card_erase_of_mem hh.1]; omega
  cases Finset.exists_min_image ((CtU.erase h).erase i) (cycDist r0) hrem2 with | intro j hj =>
  have hrem3 : (((CtU.erase h).erase i).erase j).Nonempty := by
    rw [<- Finset.card_pos, Finset.card_erase_of_mem hj.1, Finset.card_erase_of_mem hi.1, Finset.card_erase_of_mem hh.1]
    omega
  cases Finset.exists_min_image (((CtU.erase h).erase i).erase j) (cycDist r0) hrem3 with | intro k hk =>
  have hi_h : Ne i h := (Finset.mem_erase.mp hi.1).1
  have hi_U : Membership.mem CtU i := (Finset.mem_erase.mp hi.1).2
  have hj_i : Ne j i := (Finset.mem_erase.mp hj.1).1
  have hj_h : Ne j h := (Finset.mem_erase.mp (Finset.mem_erase.mp hj.1).2).1
  have hj_U : Membership.mem CtU j := (Finset.mem_erase.mp (Finset.mem_erase.mp hj.1).2).2
  have hk_j : Ne k j := (Finset.mem_erase.mp hk.1).1
  have hk_i : Ne k i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk.1).2).1
  have hk_h : Ne k h := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk.1).2).2).1
  have hk_U : Membership.mem CtU k := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hk.1).2).2).2
  have hd_hi : cycDist r0 h < cycDist r0 i := lt_of_le_of_ne (hh.2 i hi_U) fun he => hi_h (cycDist_inj he).symm
  have hd_ij : cycDist r0 i < cycDist r0 j :=
    lt_of_le_of_ne (hi.2 j (Finset.mem_erase.mpr (And.intro hj_h hj_U))) fun he =>
    hj_i (cycDist_inj he).symm
  have hd_jk : cycDist r0 j < cycDist r0 k :=
    lt_of_le_of_ne
      (hj.2 k (Finset.mem_erase.mpr (And.intro hk_i (Finset.mem_erase.mpr (And.intro hk_h hk_U))))) fun he =>
    hk_j (cycDist_inj he).symm
  have hCtU_eq : CtU = {h, i, j, k} := by
    have hsub : LE.le ({h, i, j, k} : Finset (Fin n)) CtU := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl; exact hh.1; exact hi_U; exact hj_U; exact hk_U
    have hc4 : ({h, i, j, k} : Finset (Fin n)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hi_h.symm, hj_h.symm, hk_h.symm]),
          Finset.card_insert_of_notMem (by simp [hj_i.symm, hk_i.symm]), Finset.card_pair hk_j.symm]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc4, hCtU_card])).symm
  have hcore : forall (A1 A2 : Finset (Fin n)),
      IsMinimalTransversal A A1 -> IsMinimalTransversal A A2 ->
      Union.union A1 A2 = U ->
      (Inter.inter (rowSupp A t) A1).card = 2 ->
      Disjoint (Inter.inter (rowSupp A t) A1) (Inter.inter (rowSupp A t) A2) ->
      Membership.mem A1 i -> False := by
    intro A1 A2 hA1 hA2 hU12 hcA1 hdisj12 hiA1
    cases minimalTransversal_unique_hit hA1 hiA1 with | intro s hs =>
    have hs_not_sub : Not (LE.le (Inter.inter (rowSupp A s) U) CtU) := fun hsub => by
      have heq : Inter.inter (rowSupp A s) U = CtU := hmin s hsub
      have h1 : Inter.inter (rowSupp A s) A1 = Inter.inter (rowSupp A t) A1 := by
        ext x; simp only [Finset.mem_inter]; constructor
        . intro hx
          have hmem : Membership.mem CtU x := by
            rw [<- heq]
            exact Finset.mem_inter.mpr (And.intro hx.1 (by rw [<- hU12]; exact Finset.mem_union_left A2 hx.2))
          exact And.intro (Finset.mem_inter.mp hmem).1 hx.2
        . intro hx
          have hmem : Membership.mem (Inter.inter (rowSupp A s) U) x := by
            rw [heq]
            exact Finset.mem_inter.mpr (And.intro hx.1 (by rw [<- hU12]; exact Finset.mem_union_left A2 hx.2))
          exact And.intro (Finset.mem_inter.mp hmem).1 hx.2
      rw [hs] at h1; have := congrArg Finset.card h1; simp [hcA1] at this
    have hl_ex : exists l : Fin n, Membership.mem (Inter.inter (rowSupp A s) U) l /\ Not (Membership.mem CtU l) := by
      by_contra hall; apply hs_not_sub; intro x hx; by_contra hnot; exact hall (Exists.intro x (And.intro hx hnot))
    cases hl_ex with | intro l hl =>
    have hl_notCt : Not (Membership.mem (rowSupp A t) l) := fun hc =>
      hl.2 (Finset.mem_inter.mpr (And.intro hc (Finset.mem_inter.mp hl.1).2))
    have hl_A2 : Membership.mem A2 l := by
      have hlU : Membership.mem (Union.union A1 A2) l := by rw [hU12]; exact (Finset.mem_inter.mp hl.1).2
      rcases Finset.mem_union.mp hlU with hl1 | hl2
      . exfalso
        have hli : l = i :=
          Finset.mem_singleton.mp
            (by rw [<- hs]; exact Finset.mem_inter.mpr (And.intro (Finset.mem_inter.mp hl.1).1 hl1))
        subst hli; exact hl.2 hi_U
      . exact hl2
    have hl_not_arc : Not (inArc a0 b0 l) := by rwa [<- mem_circArc_iff, <- hr0.1]
    have hlin_t := inArc_iff_cycDist_between hl_not_arc
    have hord_l : forall x y : Fin n, Membership.mem (rowSupp A t) x -> Membership.mem (rowSupp A t) y ->
        cycDist r0 x < cycDist r0 y -> cycDist l x < cycDist l y := by
      intro x y hxC hyC hxy
      have hlin0 := inArc_iff_cycDist_between hr0.2
      have hxb := (hlin0.2 x).mp (mem_circArc_iff.mp (by rwa [<- hr0.1]))
      have hyb := (hlin0.2 y).mp (mem_circArc_iff.mp (by rwa [<- hr0.1]))
      have hlb : cycDist r0 l < cycDist r0 a0 \/ cycDist r0 b0 < cycDist r0 l := by
        by_contra hnot; exact hl_not_arc ((hlin0.2 l).mpr (by omega))
      have hs1 := cycDist_shift r0 l x; have hs2 := cycDist_shift r0 l y
      have hlt_l := cycDist_lt r0 l
      rcases hlb with hlt | hgt
      . rw [ite_eq_left (by omega)] at hs1; rw [ite_eq_left (by omega)] at hs2; omega
      . rw [ite_eq_right (by omega)] at hs1; rw [ite_eq_right (by omega)] at hs2; omega
    have hl_h : 0 < cycDist l h := Nat.pos_of_ne_zero fun he =>
      hl_notCt (by rw [<- (cycDist_eq_zero_iff l h).mp he]; exact (Finset.mem_inter.mp hh.1).1)
    have hl_hi : cycDist l h < cycDist l i := hord_l h i (Finset.mem_inter.mp hh.1).1 (Finset.mem_inter.mp hi_U).1 hd_hi
    have hl_ij : cycDist l i < cycDist l j := hord_l i j (Finset.mem_inter.mp hi_U).1 (Finset.mem_inter.mp hj_U).1 hd_ij
    have hl_jk : cycDist l j < cycDist l k := hord_l j k (Finset.mem_inter.mp hj_U).1 (Finset.mem_inter.mp hk_U).1 hd_jk
    cases rowSupp_isProperArc hA hcirc s with | intro as has => cases has with | intro bs hbs =>
      cases hbs with | intro rs hrs =>
    have hl_Cs : inArc as bs l := mem_circArc_iff.mp (by rw [<- hrs.1]; exact (Finset.mem_inter.mp hl.1).1)
    have hi_Cs : inArc as bs i :=
      mem_circArc_iff.mp (by rw [<- hrs.1]; exact (Finset.mem_inter.mp (by rw [hs]; simp)).1)
    have hCs_li : LE.le (circArc l i) (rowSupp A s) := by
      rcases circArc_subset_or_subset hrs.2 hl_Cs hi_Cs with h1 | h2
      . rw [hrs.1]; exact h1
      . exfalso
        have hj_in : Membership.mem (rowSupp A s) j := by
          rw [hrs.1]
          exact h2
            (mem_circArc_iff.mpr
              (by unfold inArc
                  rw [cycDist_shift l i j, cycDist_shift l i l, cycDist_self, ite_eq_left (le_of_lt hl_ij), ite_eq_right
                    (by omega)]
                  have := cycDist_lt l j; omega))
        have hk_in : Membership.mem (rowSupp A s) k := by
          rw [hrs.1]
          exact h2
            (mem_circArc_iff.mpr
              (by unfold inArc
                  rw [cycDist_shift l i k, cycDist_shift l i l, cycDist_self, ite_eq_left (by omega), ite_eq_right
                    (by omega)]
                  have := cycDist_lt l k; omega))
        have hj_A2 : Membership.mem A2 j := by
          have hj12 : Membership.mem (Union.union A1 A2) j := by rw [hU12]; exact (Finset.mem_inter.mp hj_U).2
          rcases Finset.mem_union.mp hj12 with h1 | h2'
          exact absurd (Finset.mem_singleton.mp (by rw [<- hs]; exact Finset.mem_inter.mpr (And.intro hj_in h1))) hj_i
          exact h2'
        have hk_A2 : Membership.mem A2 k := by
          have hk12 : Membership.mem (Union.union A1 A2) k := by rw [hU12]; exact (Finset.mem_inter.mp hk_U).2
          rcases Finset.mem_union.mp hk12 with h1 | h2'
          exact absurd (Finset.mem_singleton.mp (by rw [<- hs]; exact Finset.mem_inter.mpr (And.intro hk_in h1))) hk_i
          exact h2'
        have h3 := finset_card_ge_three_of_ne
          (Finset.mem_inter.mpr (And.intro (Finset.mem_inter.mp hl.1).1 hl_A2))
          (Finset.mem_inter.mpr (And.intro hj_in hj_A2)) (Finset.mem_inter.mpr (And.intro hk_in hk_A2))
          (fun he => hl.2 (by rw [he]; exact hj_U)) (fun he => hl.2 (by rw [he]; exact hk_U)) hk_j.symm
        have := (lemma55_row_inter_card_le_two hA hcirc hA2 s).2.1; omega
    have hh_Cs : Membership.mem (rowSupp A s) h := hCs_li (mem_circArc_iff.mpr (le_of_lt hl_hi))
    have hh_A2 : Membership.mem A2 h := by
      have hh12 : Membership.mem (Union.union A1 A2) h := by rw [hU12]; exact (Finset.mem_inter.mp hh.1).2
      rcases Finset.mem_union.mp hh12 with h1 | h2
      . exact absurd
          (Finset.mem_singleton.mp (by rw [<- hs]; exact Finset.mem_inter.mpr (And.intro hh_Cs h1))) hi_h.symm
      . exact h2
    have hCs_A2 : Inter.inter (rowSupp A s) A2 = {l, h} := by
      have hne_lh : Ne l h := fun he => hl.2 (by rw [he]; exact hh.1)
      have hsub : LE.le ({l, h} : Finset (Fin n)) (Inter.inter (rowSupp A s) A2) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        . exact Finset.mem_inter.mpr (And.intro (Finset.mem_inter.mp hl.1).1 hl_A2)
        . exact Finset.mem_inter.mpr (And.intro hh_Cs hh_A2)
      exact
        (Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hne_lh]; exact (lemma55_row_inter_card_le_two hA hcirc hA2 s).2.1)).symm
    cases minimalTransversal_unique_hit hA2 hh_A2 with | intro r hr =>
    cases rowSupp_isProperArc hA hcirc r with | intro ar har => cases har with | intro br hbr =>
      cases hbr with | intro _ hrr =>
    have hl_notCr : Not (inArc ar br l) := fun hm =>
      (show Ne l h from fun he => hl.2 (by rw [he]; exact hh.1))
        (Finset.mem_singleton.mp
          (by rw [<- hr]; exact Finset.mem_inter.mpr (And.intro (by rw [hrr.1]; exact mem_circArc_iff.mpr hm) hl_A2)))
    have hh_Cr : inArc ar br h :=
      mem_circArc_iff.mp (by rw [<- hrr.1]; exact (Finset.mem_inter.mp (by rw [hr]; simp)).1)
    have hk_notCr : Not (inArc ar br k) := fun hm => by
      have hlin_r := inArc_iff_cycDist_between hl_notCr
      have hhb := (hlin_r.2 h).mp hh_Cr; have hkb := (hlin_r.2 k).mp hm
      have hi_Cr : Membership.mem (rowSupp A r) i := by rw [hrr.1, mem_circArc_iff]; exact (hlin_r.2 i).mpr (by omega)
      have hj_Cr : Membership.mem (rowSupp A r) j := by rw [hrr.1, mem_circArc_iff]; exact (hlin_r.2 j).mpr (by omega)
      have hk_Cr : Membership.mem (rowSupp A r) k := by rw [hrr.1, mem_circArc_iff]; exact hm
      have hj_A1 : Membership.mem A1 j := by
        have hj12 : Membership.mem (Union.union A1 A2) j := by rw [hU12]; exact (Finset.mem_inter.mp hj_U).2
        rcases Finset.mem_union.mp hj12 with h1 | h2; exact h1
        exact absurd (Finset.mem_singleton.mp (by rw [<- hr]; exact Finset.mem_inter.mpr (And.intro hj_Cr h2))) hj_h
      have hk_A1 : Membership.mem A1 k := by
        have hk12 : Membership.mem (Union.union A1 A2) k := by rw [hU12]; exact (Finset.mem_inter.mp hk_U).2
        rcases Finset.mem_union.mp hk12 with h1 | h2; exact h1
        exact absurd (Finset.mem_singleton.mp (by rw [<- hr]; exact Finset.mem_inter.mpr (And.intro hk_Cr h2))) hk_h
      have h3 := finset_card_ge_three_of_ne
        (Finset.mem_inter.mpr (And.intro hi_Cr hiA1)) (Finset.mem_inter.mpr (And.intro hj_Cr hj_A1))
        (Finset.mem_inter.mpr (And.intro hk_Cr hk_A1)) hj_i.symm hk_i.symm hk_j.symm
      have := (lemma55_row_inter_card_le_two hA hcirc hA1 r).2.1; omega
    have htrap := proper_arc_trapped_between hl_notCr hk_notCr hh_Cr (by omega)
    have hr_sub : LE.le (Inter.inter (rowSupp A r) U) CtU := by
      intro x hx
      have hx_b := htrap x (mem_circArc_iff.mp (by rw [<- hrr.1]; exact (Finset.mem_inter.mp hx).1))
      by_cases hxi : cycDist l x <= cycDist l i
      . have hxCs : Membership.mem (rowSupp A s) x := hCs_li (mem_circArc_iff.mpr hxi)
        rw [<- hU12] at hx; rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).2 with hx1 | hx2
        . have hxeqi : x = i := Finset.mem_singleton.mp (by rw [<- hs]; exact Finset.mem_inter.mpr (And.intro hxCs hx1))
          rw [hxeqi]; exact hi_U
        . have hmem : Membership.mem ({l, h} : Finset (Fin n)) x := by
            rw [<- hCs_A2]; exact Finset.mem_inter.mpr (And.intro hxCs hx2)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | rfl
          . rw [cycDist_self] at hx_b; omega
          . exact hh.1
      . have hxCt : Membership.mem (rowSupp A t) x := by
          have hsub_hk :=
            circArc_subset_of_proper hl_not_arc
              (mem_circArc_iff.mp (by rw [<- hr0.1]; exact (Finset.mem_inter.mp hh.1).1))
            (mem_circArc_iff.mp (by rw [<- hr0.1]; exact (Finset.mem_inter.mp hk_U).1)) (by omega)
          rw [hr0.1]
          exact hsub_hk
            (mem_circArc_iff.mpr
              (by unfold inArc
                  rw [cycDist_shift l h x, cycDist_shift l h k, ite_eq_left (by omega), ite_eq_left (by omega)]; omega))
        exact Finset.mem_inter.mpr (And.intro hxCt (Finset.mem_inter.mp hx).2)
    have hr_eq := hmin r hr_sub
    have hk_in_r : Membership.mem (Inter.inter (rowSupp A r) U) k := by rw [hr_eq]; exact hk_U
    exact hk_notCr (mem_circArc_iff.mp (by rw [<- hrr.1]; exact (Finset.mem_inter.mp hk_in_r).1))
  rcases Finset.mem_union.mp (Finset.mem_inter.mp hi_U).2 with hiT | hiT'
  . exact hcore T T' hT hT' rfl hcardT2 hdisj_t hiT
  . exact hcore T' T hT' hT (Finset.union_comm T' T) hcardT'2 hdisj_t.symm hiT'

/-- Sharpened contraction invariant: every minimal projected row of a row-circular matrix onto
`U = T union T'` that intersects `symmDiffFin T T'` has cardinality `2` or `3` (whereas rows
meeting only `T cap T'` may collapse to cardinality `1`). -/
theorem repaired_contraction_minProjRow_card_bounds {m n : Nat} {A : BinMat m n}
    (hA : Assumptions23 A) (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') {t : Fin m}
    (hmin : IsMinProjRow A (Union.union T T') t)
    (hmeet : (Inter.inter (rowSupp A t) (symmDiffFin T T')).Nonempty) :
    2 <= (Inter.inter (rowSupp A t) (Union.union T T')).card /\
    (Inter.inter (rowSupp A t) (Union.union T T')).card <= 3 := by
  refine And.intro ?_ (lemma512_minProjRow_card_le_three hA hcirc hT hT' hmin)
  cases hmeet with | intro p hp =>
  have hpC : Membership.mem (rowSupp A t) p := (Finset.mem_inter.mp hp).1
  rcases Finset.mem_union.mp (Finset.mem_inter.mp hp).2 with hpL | hpR
  . cases hT'.1 t with | intro q hq =>
    have hne : Ne p q := fun h => (Finset.mem_sdiff.mp hpL).2 (by rw [h]; exact (Finset.mem_inter.mp hq).2)
    exact finset_card_ge_two_of_ne
      (Finset.mem_inter.mpr (And.intro hpC (Finset.mem_union_left T' (Finset.mem_sdiff.mp hpL).1)))
      (Finset.mem_inter.mpr
        (And.intro (Finset.mem_inter.mp hq).1 (Finset.mem_union_right T (Finset.mem_inter.mp hq).2))) hne
  . cases hT.1 t with | intro q hq =>
    have hne : Ne p q := fun h => (Finset.mem_sdiff.mp hpR).2 (by rw [h]; exact (Finset.mem_inter.mp hq).2)
    exact finset_card_ge_two_of_ne
      (Finset.mem_inter.mpr (And.intro hpC (Finset.mem_union_right T (Finset.mem_sdiff.mp hpR).1)))
      (Finset.mem_inter.mpr
        (And.intro (Finset.mem_inter.mp hq).1 (Finset.mem_union_left T' (Finset.mem_inter.mp hq).2))) hne

/-- Shared contraction-edge engine (used in both Lemma 5.13 and Theorem 5.14): if `IsNextIn U q p`
with `p in T \ T'`, `q in T' \ T`, and some row `s0` hits `T` only at `p` while missing `q`, then
the immediate clockwise successor `u1` of `p` in `U` satisfies `JointSatDir A T T' p u1`. -/
theorem row_missing_prev_forces_next_edge {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T')
    {p q : Fin n} (hp : Membership.mem (T \ T') p) (hq : Membership.mem (T' \ T) q)
    (hqp : IsNextIn (Union.union T T') q p) {s0 : Fin m}
    (hsT : Inter.inter (rowSupp A s0) T = {p}) (hqNot : Not (Membership.mem (rowSupp A s0) q)) :
    exists u1 : Fin n, IsNextIn (Union.union T T') p u1 /\ JointSatDir A T T' p u1 := by
  let U := Union.union T T'
  cases exists_minProjRow_subset A U s0 with | intro t ht =>
  have htT : Inter.inter (rowSupp A t) T = {p} := by
    have hsub : LE.le (Inter.inter (rowSupp A t) T) {p} := fun x hx => by
      rw [<- hsT]
      have hxU : Membership.mem (Inter.inter (rowSupp A s0) U) x :=
        ht.1 (Finset.mem_inter.mpr
          (And.intro (Finset.mem_inter.mp hx).1 (Finset.mem_union_left T' (Finset.mem_inter.mp hx).2)))
      exact Finset.mem_inter.mpr (And.intro (Finset.mem_inter.mp hxU).1 (Finset.mem_inter.mp hx).2)
    cases hT.1 t with | intro x hx =>
    have hxp : x = p := Finset.mem_singleton.mp (hsub hx)
    subst hxp; exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hx)
  have hqNot_t : Not (Membership.mem (rowSupp A t) q) := fun hm =>
    hqNot
      (Finset.mem_inter.mp
        (ht.1 (Finset.mem_inter.mpr (And.intro hm (Finset.mem_union_right T (Finset.mem_sdiff.mp hq).1))))).1
  have hpC_t : Membership.mem (rowSupp A t) p := (Finset.mem_inter.mp (by rw [htT]; simp)).1
  have hbounds := repaired_contraction_minProjRow_card_bounds hA hcirc hT hT' ht.2
    (Exists.intro p (Finset.mem_inter.mpr (And.intro hpC_t (Finset.mem_union_left _ hp))))
  have hU_ge2 : 2 <= U.card := le_trans hbounds.1 (Finset.card_le_card Finset.inter_subset_right)
  cases exists_isNextIn_right hU_ge2 (Finset.mem_union_left T' (Finset.mem_sdiff.mp hp).1) with | intro u1 hu1 =>
  cases rowSupp_isProperArc hA hcirc t with | intro a ha => cases ha with | intro b hb => cases hb with | intro _ hrt =>
  have hqNot_ab : Not (inArc a b q) := by rwa [<- mem_circArc_iff, <- hrt.1]
  have hlin := inArc_iff_cycDist_between hqNot_ab
  have hp_ab : inArc a b p := mem_circArc_iff.mp (by rw [<- hrt.1]; exact hpC_t)
  have hpb := (hlin.2 p).mp hp_ab
  have hmin_p : forall x : Fin n, Membership.mem (Inter.inter (rowSupp A t) U) x -> cycDist q p <= cycDist q x := by
    intro x hx
    exact isNextIn_min_cycDist hqp (Finset.mem_inter.mp hx).2 fun heq =>
      hqNot_t (by rw [<- heq]; exact (Finset.mem_inter.mp hx).1)
  have hu1_ne_q : Ne u1 q := by
    intro heq
    have hrem : ((Inter.inter (rowSupp A t) U).erase p).Nonempty := by
      rw [<- Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_inter.mpr (And.intro hpC_t hqp.2.1))]; omega
    cases hrem with | intro y hy =>
    have hyp : Ne y p := (Finset.mem_erase.mp hy).1
    have hyU : Membership.mem U y := (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).2
    have hyq : Ne y q := fun h => hqNot_t (by rw [<- h]; exact (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).1)
    have h1 := isNextIn_min_cycDist hqp hyU hyq
    have hu1q : IsNextIn U p q := by rw [<- heq]; exact hu1
    have h2 := isNextIn_max_cycDist hu1q hyU
    exact hyp (cycDist_inj (le_antisymm h2 h1))
  have hu1_in_Ct : Membership.mem (rowSupp A t) u1 := by
    have hrem : ((Inter.inter (rowSupp A t) U).erase p).Nonempty := by
      rw [<- Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_inter.mpr (And.intro hpC_t hqp.2.1))]; omega
    cases hrem with | intro y hy =>
    have hyp : Ne y p := (Finset.mem_erase.mp hy).1
    have hyCt : Membership.mem (rowSupp A t) y := (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).1
    have hyU : Membership.mem U y := (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).2
    have hyb := (hlin.2 y).mp (mem_circArc_iff.mp (by rw [<- hrt.1]; exact hyCt))
    have hpy : cycDist q p < cycDist q y := lt_of_le_of_ne (hmin_p y (Finset.mem_erase.mp hy).2) fun h =>
      hyp (cycDist_inj h).symm
    have hpu1 : cycDist q p < cycDist q u1 := lt_of_le_of_ne (isNextIn_min_cycDist hqp hu1.2.1 hu1_ne_q) fun h =>
      hu1.2.2.1 (cycDist_inj h)
    have hu1_le_y : cycDist q u1 <= cycDist q y := by
      have hmin := isNextIn_min_cycDist hu1 hyU hyp
      have hs1 := cycDist_shift q p u1; have hs2 := cycDist_shift q p y
      rw [ite_eq_left (le_of_lt hpu1)] at hs1; rw [ite_eq_left (le_of_lt hpy)] at hs2; omega
    rw [hrt.1, mem_circArc_iff]; exact (hlin.2 u1).mpr (And.intro (by omega) (by omega))
  have hu1_T' : Membership.mem (T' \ T) u1 := by
    have hu1_notT : Not (Membership.mem T u1) := fun h =>
      hu1.2.2.1 (Finset.mem_singleton.mp (by rw [<- htT]; exact Finset.mem_inter.mpr (And.intro hu1_in_Ct h))).symm
    rcases Finset.mem_union.mp hu1.2.1 with h1 | h2
    . exact absurd h1 hu1_notT
    . exact Finset.mem_sdiff.mpr (And.intro h2 hu1_notT)
  refine Exists.intro u1 (And.intro hu1 ?_)
  by_cases hcard2 : (Inter.inter (rowSupp A t) U).card = 2
  . have hCtU_eq : Inter.inter (rowSupp A t) U = {p, u1} := by
      have hsub : LE.le ({p, u1} : Finset (Fin n)) (Inter.inter (rowSupp A t) U) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        . exact Finset.mem_inter.mpr (And.intro hpC_t hqp.2.1)
        . exact Finset.mem_inter.mpr (And.intro hu1_in_Ct hu1.2.1)
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hu1.2.2.1, hcard2])).symm
    exact jointSatDir_iff_inter_union.mpr (And.intro hp (And.intro hu1_T' (Exists.intro t hCtU_eq)))
  . have hcard3 : (Inter.inter (rowSupp A t) U).card = 3 := by
      have hge2 : 2 <= (Inter.inter (rowSupp A t) U).card := hbounds.1
      have hle3 : (Inter.inter (rowSupp A t) U).card <= 3 := hbounds.2
      omega
    have hrem3 : (((Inter.inter (rowSupp A t) U).erase p).erase u1).Nonempty := by
      rw [<- Finset.card_pos]
      have hu1_in : Membership.mem ((Inter.inter (rowSupp A t) U).erase p) u1 :=
        Finset.mem_erase.mpr (And.intro hu1.2.2.1.symm (Finset.mem_inter.mpr (And.intro hu1_in_Ct hu1.2.1)))
      have hp_in_CtU : Membership.mem (Inter.inter (rowSupp A t) U) p := Finset.mem_inter.mpr (And.intro hpC_t hqp.2.1)
      rw [Finset.card_erase_of_mem hu1_in, Finset.card_erase_of_mem hp_in_CtU]; omega
    cases hrem3 with | intro u2 hu2 =>
    have hu2_u1 : Ne u2 u1 := (Finset.mem_erase.mp hu2).1
    have hu2_p : Ne u2 p := (Finset.mem_erase.mp (Finset.mem_erase.mp hu2).2).1
    have hu2_in : Membership.mem (Inter.inter (rowSupp A t) U) u2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu2).2).2
    have hu2_T' : Membership.mem T' u2 := by
      have hnotT : Not (Membership.mem T u2) := fun h =>
        hu2_p
          (Finset.mem_singleton.mp
            (by rw [<- htT]; exact Finset.mem_inter.mpr (And.intro (Finset.mem_inter.mp hu2_in).1 h)))
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hu2_in).2 with h1 | h2; exact absurd h1 hnotT; exact h2
    have hu2_ne_q : Ne u2 q := fun h => hqNot_t (by rw [<- h]; exact (Finset.mem_inter.mp hu2_in).1)
    have hpu1 : cycDist q p < cycDist q u1 := lt_of_le_of_ne (isNextIn_min_cycDist hqp hu1.2.1 hu1_ne_q) fun h =>
      hu1.2.2.1 (cycDist_inj h)
    have hu1u2 : cycDist q u1 < cycDist q u2 := by
      have hpu2 : cycDist q p < cycDist q u2 := lt_of_le_of_ne (hmin_p u2 hu2_in) fun h => hu2_p (cycDist_inj h).symm
      have hmin := isNextIn_min_cycDist hu1 (Finset.mem_inter.mp hu2_in).2 hu2_p
      have hs1 := cycDist_shift q p u1; have hs2 := cycDist_shift q p u2
      rw [ite_eq_left (le_of_lt hpu1)] at hs1; rw [ite_eq_left (le_of_lt hpu2)] at hs2
      exact lt_of_le_of_ne (by omega) fun h => hu2_u1 (cycDist_inj h).symm
    have hCtU_eq : Inter.inter (rowSupp A t) U = {p, u1, u2} := by
      have hsub : LE.le ({p, u1, u2} : Finset (Fin n)) (Inter.inter (rowSupp A t) U) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        . exact Finset.mem_inter.mpr (And.intro hpC_t hqp.2.1)
        . exact Finset.mem_inter.mpr (And.intro hu1_in_Ct hu1.2.1)
        . exact hu2_in
      have hc3 : ({p, u1, u2} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hu1.2.2.1, hu2_p.symm]), Finset.card_pair hu2_u1.symm]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc3, hcard3])).symm
    cases minimalTransversal_unique_hit hT' (Finset.mem_sdiff.mp hu1_T').1 with | intro r hr =>
    cases rowSupp_isProperArc hA hcirc r with | intro ar har => cases har with | intro br hbr =>
      cases hbr with | intro _ hrr =>
    have hq_not_r : Not (inArc ar br q) := fun hm =>
      hu1_ne_q.symm
        (Finset.mem_singleton.mp
          (by rw [<- hr]
              exact Finset.mem_inter.mpr
                (And.intro (by rw [hrr.1]; exact mem_circArc_iff.mpr hm) (Finset.mem_sdiff.mp hq).1)))
    have hu2_not_r : Not (inArc ar br u2) := fun hm =>
      hu2_u1
        (Finset.mem_singleton.mp
          (by rw [<- hr]; exact Finset.mem_inter.mpr (And.intro (by rw [hrr.1]; exact mem_circArc_iff.mpr hm) hu2_T')))
    have hu1_in_r : inArc ar br u1 :=
      mem_circArc_iff.mp (by rw [<- hrr.1]; exact (Finset.mem_inter.mp (by rw [hr]; simp)).1)
    have htrap := proper_arc_trapped_between hq_not_r hu2_not_r hu1_in_r hu1u2
    have hrT : Inter.inter (rowSupp A r) T = {p} := by
      have hsub : LE.le (Inter.inter (rowSupp A r) T) {p} := by
        intro x hx; rw [Finset.mem_singleton]
        have hx_b := htrap x (mem_circArc_iff.mp (by rw [<- hrr.1]; exact (Finset.mem_inter.mp hx).1))
        have hxU : Membership.mem U x := Finset.mem_union_left T' (Finset.mem_inter.mp hx).2
        have hpx : cycDist q p <= cycDist q x := isNextIn_min_cycDist hqp hxU fun h =>
          by rw [h, cycDist_self] at hx_b; omega
        have hx_in_Ct : Membership.mem (rowSupp A t) x := by
          have hu2_b := (hlin.2 u2).mp (mem_circArc_iff.mp (by rw [<- hrt.1]; exact (Finset.mem_inter.mp hu2_in).1))
          rw [hrt.1, mem_circArc_iff]; exact (hlin.2 x).mpr (And.intro (by omega) (by omega))
        have hmem : Membership.mem ({p, u1, u2} : Finset (Fin n)) x := by
          rw [<- hCtU_eq]; exact Finset.mem_inter.mpr (And.intro hx_in_Ct hxU)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        . rfl
        . exact absurd (Finset.mem_inter.mp hx).2 (Finset.mem_sdiff.mp hu1_T').2
        . omega
      cases hT.1 r with | intro x hx =>
      have hxp : x = p := Finset.mem_singleton.mp (hsub hx)
      subst hxp; exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hx)
    exact And.intro hp (And.intro hu1_T' (Exists.intro r (And.intro hrT hr)))

/-- Symmetric contraction-edge engine via `revFin`: if `IsNextIn U p q` with `p in T \ T'`,
`q in T' \ T`, and some row `s0` hits `T` only at `p` while missing `q`, then the cyclic
predecessor `u1` of `p` in `U` satisfies `JointSatDir A T T' p u1`. -/
theorem row_missing_next_forces_prev_edge {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T')
    {p q : Fin n} (hp : Membership.mem (T \ T') p) (hq : Membership.mem (T' \ T) q)
    (hpq : IsNextIn (Union.union T T') p q) {s0 : Fin m}
    (hsT : Inter.inter (rowSupp A s0) T = {p}) (hqNot : Not (Membership.mem (rowSupp A s0) q)) :
    exists u1 : Fin n, IsNextIn (Union.union T T') u1 p /\ JointSatDir A T T' p u1 := by
  have hrev := revMat_preserves hA hcirc hT hT'
  have hUeq : (Union.union T T').image revFin = Union.union (T.image revFin) (T'.image revFin) := Finset.image_union _ _
  have hp' : Membership.mem ((T.image revFin) \ (T'.image revFin)) (revFin p) := by
    rw [<- Finset.image_sdiff T T' (revFin_injective n)]; exact Finset.mem_image_of_mem _ hp
  have hq' : Membership.mem ((T'.image revFin) \ (T.image revFin)) (revFin q) := by
    rw [<- Finset.image_sdiff T' T (revFin_injective n)]; exact Finset.mem_image_of_mem _ hq
  have hnext' : IsNextIn (Union.union (T.image revFin) (T'.image revFin)) (revFin q) (revFin p) := by
    rw [<- hUeq]; exact isNextIn_image_revFin hpq
  have hsT' : Inter.inter (rowSupp (revMat A) s0) (T.image revFin) = {revFin p} := by
    rw [rowSupp_revMat, <- Finset.image_inter _ _ (revFin_injective n), hsT, Finset.image_singleton]
  have hqNot' : Not (Membership.mem (rowSupp (revMat A) s0) (revFin q)) := fun hm => by
    rw [rowSupp_revMat] at hm; cases Finset.mem_image.mp hm with | intro x hx =>
    exact hqNot (by rw [<- revFin_injective n hx.2]; exact hx.1)
  cases row_missing_prev_forces_next_edge hrev.1 hrev.2.1 hrev.2.2.1 hrev.2.2.2.1 hp' hq' hnext' hsT' hqNot' with
  | intro w hw =>
  refine Exists.intro (revFin w) (And.intro ?_ ((hrev.2.2.2.2 p (revFin w)).mp (by rw [revFin_revFin]; exact hw.2)))
  have h1 := isNextIn_image_revFin hw.1; rw [revFin_revFin] at h1
  have himg_eq : (Union.union (T.image revFin) (T'.image revFin)).image revFin = Union.union T T' := by
    ext x; simp only [Finset.mem_image, Finset.mem_union]; constructor
    . intro h; cases h with | intro y hy =>
      rcases hy.1 with h1 | h2
      . cases h1 with | intro z hz => rw [<- hy.2, <- hz.2, revFin_revFin]; exact Or.inl hz.1
      . cases h2 with | intro z hz => rw [<- hy.2, <- hz.2, revFin_revFin]; exact Or.inr hz.1
    . intro h; rcases h with h1 | h2
      . exact Exists.intro (revFin x) (And.intro (Or.inl (Exists.intro x (And.intro h1 rfl))) (revFin_revFin x))
      . exact Exists.intro (revFin x) (And.intro (Or.inr (Exists.intro x (And.intro h2 rfl))) (revFin_revFin x))
  rw [himg_eq] at h1; exact h1

end CircularArcsAndLemmas

/-! ## Section 4: Row-Circular Adjacency Characterization (Lemma 5.13, Theorem 5.14, Corollary 5.16) -/

section RowCircularCharacterization

/-- Helper: characteristic-vector swap identity `charVec T - charVec D + charVec D' = charVec ((T \ D) union D')`. -/
private theorem charVec_swap_eq {n : Nat} {T D D' : Finset (Fin n)} (hDT : LE.le D T)
    (hdisj : Disjoint T D') :
    charVec T - charVec D + charVec D' = charVec (Union.union (T \ D) D') := by
  ext j; simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hjD : Membership.mem D j
  . have hjT : Membership.mem T j := hDT hjD
    have hjD' : Not (Membership.mem D' j) := Finset.disjoint_left.mp hdisj hjT
    have hjNot : Not (Membership.mem (Union.union (T \ D) D') j) := fun hm => by
      rcases Finset.mem_union.mp hm with h1 | h2; exact (Finset.mem_sdiff.mp h1).2 hjD; exact hjD' h2
    rw [charVec_of_mem hjT, charVec_of_mem hjD, charVec_of_notMem hjD', charVec_of_notMem hjNot]; ring
  . by_cases hjT : Membership.mem T j
    . have hjD' : Not (Membership.mem D' j) := Finset.disjoint_left.mp hdisj hjT
      have hjIn : Membership.mem (Union.union (T \ D) D') j :=
        Finset.mem_union_left D' (Finset.mem_sdiff.mpr (And.intro hjT hjD))
      rw [charVec_of_mem hjT, charVec_of_notMem hjD, charVec_of_notMem hjD', charVec_of_mem hjIn]; ring
    . by_cases hjD' : Membership.mem D' j
      . have hjIn : Membership.mem (Union.union (T \ D) D') j := Finset.mem_union_right _ hjD'
        rw [charVec_of_notMem hjT, charVec_of_notMem hjD, charVec_of_mem hjD', charVec_of_mem hjIn]; ring
      . have hjNot : Not (Membership.mem (Union.union (T \ D) D') j) := fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2; exact hjT (Finset.mem_sdiff.mp h1).1; exact hjD' h2
        rw [charVec_of_notMem hjT, charVec_of_notMem hjD, charVec_of_notMem hjD', charVec_of_notMem hjNot]; ring

/-- Lemma 5.13: if `G_A(T, T')` has no edges, then `charVec T` and `charVec T'` are non-adjacent
in `Q*(A)`. -/
theorem lemma513_no_edges_nonadjacent {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    (hno : forall p q : Fin n, Not (JointSatAdj A T T' p q)) :
    Not (IsAdjacent (QStarPoly A) (charVec T) (charVec T')) := by
  let U := Union.union T T'
  cases (remark33_symmDiff_card_ge_two hT hT' hne).1 with | intro p hp =>
  have hiso_p : IsIsolatedNode A T T' p := And.intro (Finset.mem_union_left _ hp) (hno p)
  cases minimalTransversal_unique_hit hT (Finset.mem_sdiff.mp hp).1 with | intro t0 ht0 =>
  have h56 := lemma56_isolated_row_inter hA hcirc hT' hp hiso_p ht0
  have hT_ge2 : 2 <= T.card := (remark24_transversal_bounds hA).1 T hT |>.1
  have hU_ge2 : 2 <= U.card := le_trans hT_ge2 (Finset.card_le_card Finset.subset_union_left)
  cases exists_isNextIn_left hU_ge2 (Finset.mem_union_left T' (Finset.mem_sdiff.mp hp).1) with | intro pPrev hpPrev =>
  cases exists_isNextIn_right hU_ge2 (Finset.mem_union_left T' (Finset.mem_sdiff.mp hp).1) with | intro pNext hpNext =>
  have hq_ex : exists q : Fin n, Membership.mem (T' \ T) q /\ (IsNextIn U q p \/ IsNextIn U p q) := by
    cases rowSupp_isProperArc hA hcirc t0 with | intro a ha => cases ha with | intro b hb =>
      cases hb with | intro r hr =>
    cases Finset.card_pos.mp (by omega : 0 < (Inter.inter (rowSupp A t0) (T' \ T)).card) with | intro y hy =>
    have hyp : Ne y p := fun he =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).2 (by rw [he]; exact (Finset.mem_sdiff.mp hp).1)
    have hhit := proper_arc_hits_neighbor hr.2
      (mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp (by rw [ht0]; simp)).1))
      (Finset.mem_union_right T (Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2).1)
      (mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp hy).1)) hyp hpPrev hpNext
    rcases hhit with hP | hN
    . have hP_C : Membership.mem (rowSupp A t0) pPrev := by rw [hr.1]; exact mem_circArc_iff.mpr hP
      have hP_notT : Not (Membership.mem T pPrev) := fun hm =>
        hpPrev.2.2.1 (Finset.mem_singleton.mp (by rw [<- ht0]; exact Finset.mem_inter.mpr (And.intro hP_C hm)))
      have hP_T' : Membership.mem T' pPrev := by
        rcases Finset.mem_union.mp hpPrev.1 with h1 | h2; exact absurd h1 hP_notT; exact h2
      exact Exists.intro pPrev (And.intro (Finset.mem_sdiff.mpr (And.intro hP_T' hP_notT)) (Or.inl hpPrev))
    . have hN_C : Membership.mem (rowSupp A t0) pNext := by rw [hr.1]; exact mem_circArc_iff.mpr hN
      have hN_notT : Not (Membership.mem T pNext) := fun hm =>
        hpNext.2.2.1 (Finset.mem_singleton.mp (by rw [<- ht0]; exact Finset.mem_inter.mpr (And.intro hN_C hm))).symm
      have hN_T' : Membership.mem T' pNext := by
        rcases Finset.mem_union.mp hpNext.2.1 with h1 | h2; exact absurd h1 hN_notT; exact h2
      exact Exists.intro pNext (And.intro (Finset.mem_sdiff.mpr (And.intro hN_T' hN_notT)) (Or.inr hpNext))
  cases hq_ex with | intro q hq =>
  have htr_swap : forall (A1 A2 : Finset (Fin n)) (a b : Fin n),
      IsMinimalTransversal A A1 -> IsMinimalTransversal A A2 ->
      Membership.mem (A1 \ A2) a -> Membership.mem (A2 \ A1) b ->
      (IsNextIn (Union.union A1 A2) b a \/ IsNextIn (Union.union A1 A2) a b) ->
      (forall x y : Fin n, Not (JointSatAdj A A1 A2 x y)) ->
      IsTransversal A (Union.union (A1 \ {a}) {b}) := by
    intro A1 A2 a b hA1 hA2 ha hb hdir hno12 s0
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsA1 : Inter.inter (rowSupp A s0) A1 = {a} := by
      have hsub : LE.le (Inter.inter (rowSupp A s0) A1) {a} := fun x hx => by
        rw [Finset.mem_singleton]; by_contra hxa
        have : Membership.mem (Inter.inter (rowSupp A s0) (Union.union (A1 \ {a}) {b})) x :=
          Finset.mem_inter.mpr
            (And.intro (Finset.mem_inter.mp hx).1
              (Finset.mem_union_left _
                (Finset.mem_sdiff.mpr (And.intro (Finset.mem_inter.mp hx).2 (by simpa using hxa)))))
        rw [hemp] at this; exact Finset.notMem_empty x this
      cases hA1.1 s0 with | intro x hx =>
      have hxa : x = a := Finset.mem_singleton.mp (hsub hx)
      subst hxa; exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hx)
    have hbNot : Not (Membership.mem (rowSupp A s0) b) := fun hm => by
      have : Membership.mem (Inter.inter (rowSupp A s0) (Union.union (A1 \ {a}) {b})) b :=
        Finset.mem_inter.mpr (And.intro hm (Finset.mem_union_right _ (Finset.mem_singleton_self b)))
      rw [hemp] at this; exact Finset.notMem_empty b this
    rcases hdir with hL | hR
    . cases row_missing_prev_forces_next_edge hA hcirc hA1 hA2 ha hb hL hsA1 hbNot with | intro u1 hu1 =>
      exact hno12 a u1 (Or.inl hu1.2)
    . cases row_missing_next_forces_prev_edge hA hcirc hA1 hA2 ha hb hR hsA1 hbNot with | intro u1 hu1 =>
      exact hno12 a u1 (Or.inl hu1.2)
  have hX_tr : IsTransversal A (Union.union (T \ {p}) {q}) := htr_swap T T' p q hT hT' hp hq.1 hq.2 hno
  have hX'_tr : IsTransversal A (Union.union (T' \ {q}) {p}) := by
    have hdir' : IsNextIn (Union.union T' T) p q \/ IsNextIn (Union.union T' T) q p := by
      rw [Finset.union_comm]; exact hq.2.symm
    exact htr_swap T' T q p hT' hT hq.1 hp hdir' fun x y h => hno x y (jointSatAdj_swap h)
  have hX_eq : charVec T - charVec {p} + charVec {q} = charVec (Union.union (T \ {p}) {q}) :=
    charVec_swap_eq (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hp).1)
      (Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hq.1).2)
  have hX'_eq : charVec T' - charVec {q} + charVec {p} = charVec (Union.union (T' \ {q}) {p}) :=
    charVec_swap_eq (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hq.1).1)
      (Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hp).2)
  have hX_ne_T' : Ne (charVec T - charVec {p} + charVec {q}) (charVec T') := by
    rw [hX_eq]; intro heq
    have hset := charVec_injective heq
    have hcard_int : (Inter.inter (Union.union (T \ {p}) {q}) (T' \ T)).card <= 1 := by
      have hsub : LE.le (Inter.inter (Union.union (T \ {p}) {q}) (T' \ T)) {q} := fun x hx => by
        rw [Finset.mem_singleton]; rcases Finset.mem_union.mp (Finset.mem_inter.mp hx).1 with h1 | h2
        . exact absurd (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2).2
        . exact Finset.mem_singleton.mp h2
      exact le_trans (Finset.card_le_card hsub) (by simp)
    rw [hset] at hcard_int
    have hge2 : 2 <= (Inter.inter T' (T' \ T)).card := by
      have h1 : Inter.inter T' (T' \ T) = T' \ T := Finset.inter_eq_right.mpr Finset.sdiff_subset
      rw [h1]; exact le_trans (by rw [<- h56.1]) (Finset.card_le_card Finset.inter_subset_right)
    omega
  exact prop26_nonadjacent A (fun h => hne (charVec_injective h))
    ((isVertex_QStarPoly_iff A _).mpr (Exists.intro T (And.intro hT rfl)))
    ((isVertex_QStarPoly_iff A _).mpr (Exists.intro T' (And.intro hT' rfl)))
    (charVec_nonneg _)
      (fun j => (charVec_le_iff_subset.mpr (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hp).1)) j)
    (charVec_nonneg _)
      (fun h0 => by have := congrFun h0 q; rw [charVec_of_mem (Finset.mem_singleton_self q)] at this; norm_num at this)
    (by rw [dotProduct_charVec_charVec, Finset.inter_singleton_of_notMem (Finset.mem_sdiff.mp hq.1).2]; simp)
    (by rw [hX_eq]; exact charVec_mem_QStarPoly_of_isTransversal hX_tr)
    (by rw [hX'_eq]; exact charVec_mem_QStarPoly_of_isTransversal hX'_tr)
    (by rw [hX_eq]; exact isBinary_charVec _) hX_ne_T'

/-- In a row-circular matrix satisfying Assumptions 2.3, almost-connectedness of `G_A(T, T')`
automatically forces `T cap T' = empty` (handles `T.card = 2` directly). -/
theorem almostConnected_implies_disjoint_of_rowCircular {m n : Nat} {A : BinMat m n}
    (hA : Assumptions23 A) (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    (halmost : IsAlmostConnected A T T') : Inter.inter T T' = EmptyCollection.emptyCollection := by
  have hcore : forall (A1 A2 : Finset (Fin n)),
      IsMinimalTransversal A A1 -> IsMinimalTransversal A A2 -> Ne A1 A2 ->
      forall z : Fin n, Membership.mem (A2 \ A1) z -> IsIsolatedNode A A1 A2 z ->
      (forall u v : Fin n, Membership.mem ((symmDiffFin A1 A2).erase z) u ->
        Membership.mem ((symmDiffFin A1 A2).erase z) v -> JointSatReach A A1 A2 u v) ->
      Inter.inter A1 A2 = EmptyCollection.emptyCollection := by
    intro A1 A2 hA1 hA2 hne12 z hz hiso hcomp
    cases minimalTransversal_unique_hit hA2 (Finset.mem_sdiff.mp hz).1 with | intro t ht =>
    have hiso' : IsIsolatedNode A A2 A1 z :=
      And.intro (by rw [symmDiffFin_comm]; exact hiso.1) fun v hv => hiso.2 v (jointSatAdj_swap hv)
    have h56 := lemma56_isolated_row_inter hA hcirc hA1 hz hiso' ht
    have hcard2 : (Inter.inter (rowSupp A t) A1).card = 2 := by rw [h56.2]; exact h56.1
    cases (lemma55_row_inter_card_le_two hA hcirc hA1 t).2.2 hcard2 with | intro p1 hp1 =>
    cases hp1 with | intro p2 hp2 =>
    have hp1_diff : Membership.mem (A1 \ A2) p1 := by
      have hm : Membership.mem (Inter.inter (rowSupp A t) (A1 \ A2)) p1 := by rw [<- h56.2, hp2.1]; simp
      exact (Finset.mem_inter.mp hm).2
    have hp2_diff : Membership.mem (A1 \ A2) p2 := by
      have hm : Membership.mem (Inter.inter (rowSupp A t) (A1 \ A2)) p2 := by rw [<- h56.2, hp2.1]; simp
      exact (Finset.mem_inter.mp hm).2
    by_cases hA1_2 : A1.card = 2
    . have hA1_eq : A1 = {p1, p2} := by
        have hsub : LE.le ({p1, p2} : Finset (Fin n)) A1 := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl; exact hp2.2.1.1; exact hp2.2.1.2.1
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hp2.2.1.2.2.1, hA1_2])).symm
      rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
      have hx1 : Membership.mem ({p1, p2} : Finset (Fin n)) x := by rw [<- hA1_eq]; exact (Finset.mem_inter.mp hx).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl
      . exact (Finset.mem_sdiff.mp hp1_diff).2 (Finset.mem_inter.mp hx).2
      . exact (Finset.mem_sdiff.mp hp2_diff).2 (Finset.mem_inter.mp hx).2
    . have hA1_gt2 : 2 < A1.card := by have := (remark24_transversal_bounds hA).1 A1 hA1 |>.1; omega
      have hreach : JointSatReach A A1 A2 p1 p2 := hcomp p1 p2
        (Finset.mem_erase.mpr
          (And.intro (fun h => (Finset.mem_sdiff.mp hz).2 (by rw [<- h]; exact hp2.2.1.1))
            (Finset.mem_union_left _ hp1_diff)))
        (Finset.mem_erase.mpr
          (And.intro (fun h => (Finset.mem_sdiff.mp hz).2 (by rw [<- h]; exact hp2.2.1.2.1))
            (Finset.mem_union_left _ hp2_diff)))
      have hno_com : forall q : Fin n, Not (JointSatAdj A A1 A2 p1 q /\ JointSatAdj A A1 A2 p2 q) := by
        intro q hq
        have hd1 : JointSatDir A A1 A2 p1 q := by
          rcases hq.1 with hd | hd; exact hd; exact absurd hp2.2.1.1 (Finset.mem_sdiff.mp hd.2.1).2
        have hd2 : JointSatDir A A1 A2 p2 q := by
          rcases hq.2 with hd | hd; exact hd; exact absurd hp2.2.1.2.1 (Finset.mem_sdiff.mp hd.2.1).2
        have hq_arc := (lemma57_b hA hcirc hA1 hA2 hne12 hA1_gt2 hd1 hd2 hp2.2.1).1
        have hq_Ct : Membership.mem (rowSupp A t) q := hp2.2.2 (mem_circArc_iff.mpr hq_arc)
        have hqz : q = z :=
          Finset.mem_singleton.mp
            (by rw [<- ht]; exact Finset.mem_inter.mpr (And.intro hq_Ct (Finset.mem_sdiff.mp hd1.2.1).1))
        subst hqz; exact hiso.2 p1 (jointSatAdj_symm hq.1)
      exact (lemma59_same_component_no_common_neighbor hA hcirc hA1 hA2 hne12 hp2.2.1 hreach hno_com).2
  cases halmost with | intro z hz =>
  rcases Finset.mem_union.mp hz.1.1 with hzL | hzR
  . rw [Finset.inter_comm]
    have halm' := isAlmostConnected_swap (Exists.intro z hz)
    refine hcore T' T hT' hT hne.symm z hzL
      (And.intro (by rw [symmDiffFin_comm]; exact hz.1.1) fun v hv => hz.1.2 v (jointSatAdj_swap hv))
      fun u v hu hv => ?_
    rw [symmDiffFin_comm] at hu hv; exact jointSatReach_swap (hz.2.2 u v hu hv)
  . exact hcore T T' hT hT' hne z hzR hz.1 hz.2.2

/-- Theorem 5.14: in a row-circular matrix satisfying Assumptions 2.3, distinct vertices `charVec T`
and `charVec T'` are adjacent in `Q*(A)` if and only if `G_A(T, T')` is connected or
almost-connected with disjoint supports. -/
theorem thm514_rowCircular_adjacency_iff {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T') :
    IsAdjacent (QStarPoly A) (charVec T) (charVec T') <->
      IsConnectedG A T T' \/
        (IsAlmostConnected A T T' /\ Inter.inter T T' = EmptyCollection.emptyCollection) := by
  constructor
  . intro hadj
    by_contra hneither
    have hnotConn : Not (IsConnectedG A T T') := fun h => hneither (Or.inl h)
    have hnotAlm : Not (IsAlmostConnected A T T') := fun h =>
      hneither (Or.inr (And.intro h (almostConnected_implies_disjoint_of_rowCircular hA hcirc hT hT' hne h)))
    by_cases hno_edges : forall p q : Fin n, Not (JointSatAdj A T T' p q)
    . exact lemma513_no_edges_nonadjacent hA hcirc hT hT' hne hno_edges hadj
    . have hedge_ex : exists p0 q0 : Fin n, JointSatDir A T T' p0 q0 := by
        by_contra hnone; apply hno_edges; intro p q h
        rcases h with h1 | h2
        . exact hnone (Exists.intro p (Exists.intro q h1))
        . exact hnone (Exists.intro q (Exists.intro p h2))
      cases hedge_ex with | intro p0 hp0 => cases hp0 with | intro q0 hdir0 =>
      classical
      let F : Finset (Fin n) := (symmDiffFin T T').filter fun x => JointSatReach A T T' p0 x
      let D : Finset (Fin n) := Inter.inter F T
      let D' : Finset (Fin n) := Inter.inter F T'
      have hswap_tr : forall (A1 A2 : Finset (Fin n)) (a0 b0 : Fin n),
          IsMinimalTransversal A A1 -> IsMinimalTransversal A A2 -> Ne A1 A2 ->
          Not (IsConnectedG A A1 A2) -> Not (IsAlmostConnected A A1 A2) ->
          JointSatDir A A1 A2 a0 b0 ->
          let F1 := (symmDiffFin A1 A2).filter fun x => JointSatReach A A1 A2 a0 x
          IsTransversal A (Union.union (A1 \ Inter.inter F1 A1) (Inter.inter F1 A2)) := by
        intro A1 A2 a0 b0 hA1 hA2 hne12 hnc12 hna12 hd0 F1 s0
        let U1 := Union.union A1 A2
        let D1 := Inter.inter F1 A1
        let D2 := Inter.inter F1 A2
        have hF1_closed : forall x y : Fin n, Membership.mem F1 x -> JointSatAdj A A1 A2 x y -> Membership.mem F1 y :=
          by
          intro x y hx hxy
          exact Finset.mem_filter.mpr
            (And.intro (jointSatAdj_mem_right hxy)
              (jointSatReach_trans (Finset.mem_filter.mp hx).2 (jointSatReach_of_adj hxy)))
        by_cases hhit_rem : (Inter.inter (rowSupp A s0) (A1 \ D1)).Nonempty
        . cases hhit_rem with | intro x hx =>
          exact Exists.intro x
            (Finset.mem_inter.mpr
              (And.intro (Finset.mem_inter.mp hx).1 (Finset.mem_union_left _ (Finset.mem_inter.mp hx).2)))
        . rw [Finset.not_nonempty_iff_eq_empty] at hhit_rem
          cases hA1.1 s0 with | intro p hp_in =>
          have hpC : Membership.mem (rowSupp A s0) p := (Finset.mem_inter.mp hp_in).1
          have hpA1 : Membership.mem A1 p := (Finset.mem_inter.mp hp_in).2
          have hpD1 : Membership.mem D1 p := by
            by_contra hnot
            have : Membership.mem (Inter.inter (rowSupp A s0) (A1 \ D1)) p :=
              Finset.mem_inter.mpr (And.intro hpC (Finset.mem_sdiff.mpr (And.intro hpA1 hnot)))
            rw [hhit_rem] at this; exact Finset.notMem_empty p this
          have hpF1 : Membership.mem F1 p := (Finset.mem_inter.mp hpD1).1
          have hp_diff : Membership.mem (A1 \ A2) p := by
            rcases Finset.mem_union.mp (Finset.mem_filter.mp hpF1).1 with h1 | h2
            exact h1; exact absurd hpA1 (Finset.mem_sdiff.mp h2).2
          have hq_ex : exists q : Fin n, JointSatDir A A1 A2 p q := by
            cases (Finset.mem_filter.mp hpF1).2 with | intro L hL =>
            cases jointSatWalk_reverse hL with | intro Lr hLr =>
            cases hLr.1 with
            | single _ => exact Exists.intro b0 hd0
            | @step _ q _ _ hpq _ =>
              rcases hpq with hd | hd; exact Exists.intro q hd; exact absurd hpA1 (Finset.mem_sdiff.mp hd.2.1).2
          cases hq_ex with | intro q hqdir =>
          have hqD2 : Membership.mem D2 q :=
            Finset.mem_inter.mpr (And.intro (hF1_closed p q hpF1 (Or.inl hqdir)) (Finset.mem_sdiff.mp hqdir.2.1).1)
          by_cases hq_in : Membership.mem (rowSupp A s0) q
          . exact Exists.intro q (Finset.mem_inter.mpr (And.intro hq_in (Finset.mem_union_right _ hqD2)))
          . by_cases hdeg2 : exists q2 : Fin n, Ne q2 q /\ JointSatDir A A1 A2 p q2
            . cases hdeg2 with | intro q2 hq2 =>
              have hq2D2 : Membership.mem D2 q2 :=
                Finset.mem_inter.mpr (And.intro (hF1_closed p q2 hpF1 (Or.inl hq2.2)) (Finset.mem_sdiff.mp hq2.2.2.1).1)
              have hA1_ge2 : 2 <= A1.card := (remark24_transversal_bounds hA).1 A1 hA1 |>.1
              have hU1_ge2 : 2 <= U1.card := le_trans hA1_ge2 (Finset.card_le_card Finset.subset_union_left)
              cases exists_isNextIn_left hU1_ge2 (Finset.mem_union_left A2 hpA1) with | intro pP hpP =>
              cases exists_isNextIn_right hU1_ge2 (Finset.mem_union_left A2 hpA1) with | intro pN hpN =>
              cases rowSupp_isProperArc hA hcirc s0 with | intro a ha => cases ha with | intro b hb =>
                cases hb with | intro r hr =>
              cases hA2.1 s0 with | intro y hy =>
              have hyp : Ne y p := fun he =>
                (Finset.mem_sdiff.mp hp_diff).2 (by rw [<- he]; exact (Finset.mem_inter.mp hy).2)
              have hhit := proper_arc_hits_neighbor hr.2 (mem_circArc_iff.mp (by rw [<- hr.1]; exact hpC))
                (Finset.mem_union_right A1 (Finset.mem_inter.mp hy).2)
                  (mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp hy).1)) hyp hpP hpN
              have hpair : (q = pP /\ q2 = pN) \/ (q = pN /\ q2 = pP) := by
                rcases remark54_edge_isNextIn_union hA hcirc hA1 hA2 hne12 (Or.inl hqdir) with h1 | h1 <;>
                rcases remark54_edge_isNextIn_union hA hcirc hA1 hA2 hne12 (Or.inl hq2.2) with h2 | h2
                . exact absurd ((isNextIn_unique_right h2.1 h1.1)) hq2.1
                . exact Or.inr (And.intro (isNextIn_unique_right h1.1 hpN) (isNextIn_unique_left h2.1 hpP))
                . exact Or.inl (And.intro (isNextIn_unique_left h1.1 hpP) (isNextIn_unique_right h2.1 hpN))
                . exact absurd ((isNextIn_unique_left h2.1 h1.1)) hq2.1
              rcases hpair with hpr | hpr
              . cases hpr with | intro hqP hq2N =>
                subst hqP; subst hq2N
                rcases hhit with hP | hN
                . exact absurd (by rw [hr.1]; exact mem_circArc_iff.mpr hP) hq_in
                . exact Exists.intro q2
                    (Finset.mem_inter.mpr
                      (And.intro (by rw [hr.1]; exact mem_circArc_iff.mpr hN) (Finset.mem_union_right _ hq2D2)))
              . cases hpr with | intro hqN hq2P =>
                subst hqN; subst hq2P
                rcases hhit with hP | hN
                . exact Exists.intro q2
                    (Finset.mem_inter.mpr
                      (And.intro (by rw [hr.1]; exact mem_circArc_iff.mpr hP) (Finset.mem_union_right _ hq2D2)))
                . exact absurd (by rw [hr.1]; exact mem_circArc_iff.mpr hN) hq_in
            . -- Leaf case: q is the UNIQUE neighbor of p!
              exfalso
              have huniq : forall w : Fin n, JointSatDir A A1 A2 p w -> w = q := fun w hw => by
                by_contra hne_w; exact hdeg2 (Exists.intro w (And.intro hne_w hw))
              have hA1_ge2 : 2 <= A1.card := (remark24_transversal_bounds hA).1 A1 hA1 |>.1
              have hU1_ge3 : 3 <= U1.card := by
                cases (remark33_symmDiff_card_ge_two hA1 hA2 hne12).2.1 with | intro w hw =>
                have hsub : LE.le (insert w A1) U1 := fun x hx => by
                  simp only [Finset.mem_insert] at hx; rcases hx with rfl | hx
                  exact Finset.mem_union_right A1 (Finset.mem_sdiff.mp hw).1; exact Finset.mem_union_left A2 hx
                have hle :=
                  Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hw).2] at hle; omega
              have hF1_not_A1 : Not (LE.le A1 F1) := fun hsub => by
                have hcompA1 : forall x y : Fin n, Membership.mem A1 x -> Membership.mem A1 y ->
                  JointSatReach A A1 A2 x y :=
                  fun x y hx hy =>
                    jointSatReach_trans (jointSatReach_symm (Finset.mem_filter.mp (hsub hx)).2)
                      (Finset.mem_filter.mp (hsub hy)).2
                rcases lemma511_support_in_component hA hcirc hA1 hA2 hne12 hcompA1 with hc | ha
                . exact hnc12 hc
                . exact hna12 ha.1
              rcases remark54_edge_isNextIn_union hA hcirc hA1 hA2 hne12 (Or.inl hqdir) with hF | hB
              . -- IsNextIn U1 p q: use pPrev in A1
                cases exists_isNextIn_left hA1_ge2 hpA1 with | intro pP hpP =>
                have hno_com : forall w : Fin n, Not (JointSatAdj A A1 A2 pP w /\ JointSatAdj A A1 A2 p w) := by
                  intro w hw
                  have hdw : JointSatDir A A1 A2 p w := by
                    rcases hw.2 with hd | hd; exact hd; exact absurd hpA1 (Finset.mem_sdiff.mp hd.2.1).2
                  have hdwP : JointSatDir A A1 A2 pP w := by
                    rcases hw.1 with hd | hd; exact hd; exact absurd hpP.1 (Finset.mem_sdiff.mp hd.2.1).2
                  have hwq : w = q := huniq w hdw; subst w
                  by_cases h2 : A1.card = 2
                  . apply hF1_not_A1; intro x hx
                    have hsub : LE.le ({pP, p} : Finset (Fin n)) A1 := fun y hy => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                      rcases hy with rfl | rfl; exact hpP.1; exact hpA1
                    have heq : A1 = {pP, p} :=
                      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpP.2.2.1, h2])).symm
                    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with hxp | hxp
                    . rw [hxp]; exact hF1_closed q pP (hF1_closed p q hpF1 (Or.inl hqdir)) (jointSatAdj_symm hw.1)
                    . rw [hxp]; exact hpF1
                  . have h57 := lemma57_b hA hcirc hA1 hA2 hne12 (by omega) hdwP hdw hpP
                    exact hF.2 h57.2.2.2
                have hpP_notF1 : Not (Membership.mem F1 pP) := fun hm => by
                  have hreach : JointSatReach A A1 A2 pP p :=
                    jointSatReach_trans (jointSatReach_symm (Finset.mem_filter.mp hm).2) (Finset.mem_filter.mp hpF1).2
                  have h59 := (lemma59_same_component_no_common_neighbor hA hcirc hA1 hA2 hne12 hpP hreach hno_com).1
                  exact hF1_not_A1 fun x hx =>
                    Finset.mem_filter.mpr
                      (And.intro
                        (by
                          cases h59 x hx with | intro L hL =>
                          exact jointSatWalk_mem_symmDiff hL x (jointSatWalk_endpoints_mem hL).2)
                        (jointSatReach_trans (Finset.mem_filter.mp hm).2 (h59 x hx)))
                have hpP_notCs : Not (Membership.mem (rowSupp A s0) pP) := fun hm => by
                  have : Membership.mem (Inter.inter (rowSupp A s0) (A1 \ D1)) pP :=
                    Finset.mem_inter.mpr
                      (And.intro hm
                        (Finset.mem_sdiff.mpr (And.intro hpP.1 fun h => hpP_notF1 (Finset.mem_inter.mp h).1)))
                  rw [hhit_rem] at this; exact Finset.notMem_empty pP this
                have hsA1 : Inter.inter (rowSupp A s0) A1 = {p} := by
                  have hsub : LE.le (Inter.inter (rowSupp A s0) A1) {p} := fun x hx => by
                    rw [Finset.mem_singleton]; by_contra hxp
                    cases rowSupp_isProperArc hA hcirc s0 with | intro a ha => cases ha with | intro b hb =>
                      cases hb with | intro _ hr =>
                    have hqNot_ab : Not (inArc a b q) := by rwa [<- mem_circArc_iff, <- hr.1]
                    have hlin := inArc_iff_cycDist_between hqNot_ab
                    have hpb := (hlin.2 p).mp (mem_circArc_iff.mp (by rw [<- hr.1]; exact hpC))
                    have hxb := (hlin.2 x).mp (mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp hx).1))
                    have hx_le_pP : cycDist q x <= cycDist q pP := by
                      have h1 := isNextIn_max_cycDist hpP (Finset.mem_inter.mp hx).2
                      have h2 := isNextIn_max_cycDist hF.1 (Finset.mem_union_left A2 (Finset.mem_inter.mp hx).2)
                      have h3 := isNextIn_max_cycDist hF.1 (Finset.mem_union_left A2 hpP.1)
                      have hxp_lt : cycDist q x < cycDist q p := lt_of_le_of_ne h2 fun h => hxp (cycDist_inj h)
                      have hpP_lt : cycDist q pP < cycDist q p := lt_of_le_of_ne h3 fun h => hpP.2.2.1 (cycDist_inj h)
                      have hs1 := cycDist_shift q p x; have hs2 := cycDist_shift q p pP
                      have hlt_p := cycDist_lt q p; have hlt_x := cycDist_lt q x; have hlt_P := cycDist_lt q pP
                      rw [ite_eq_right (by omega)] at hs1; rw [ite_eq_right (by omega)] at hs2; omega
                    have hpP_le_p : cycDist q pP <= cycDist q p :=
                      isNextIn_max_cycDist hF.1 (Finset.mem_union_left A2 hpP.1)
                    exact hpP_notCs
                      (by rw [hr.1, mem_circArc_iff]; exact (hlin.2 pP).mpr (And.intro (by omega) (by omega)))
                  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hp_in)
                cases row_missing_next_forces_prev_edge hA hcirc hA1 hA2 hp_diff hqdir.2.1 hF.1 hsA1 hq_in
                  with | intro u1 hu1 =>
                have hu1q := huniq u1 hu1.2; subst u1; exact hF.2 hu1.1
              . cases exists_isNextIn_right hA1_ge2 hpA1 with | intro pN hpN =>
                have hno_com : forall w : Fin n, Not (JointSatAdj A A1 A2 p w /\ JointSatAdj A A1 A2 pN w) := by
                  intro w hw
                  have hdw : JointSatDir A A1 A2 p w := by
                    rcases hw.1 with hd | hd; exact hd; exact absurd hpA1 (Finset.mem_sdiff.mp hd.2.1).2
                  have hdwN : JointSatDir A A1 A2 pN w := by
                    rcases hw.2 with hd | hd; exact hd; exact absurd hpN.2.1 (Finset.mem_sdiff.mp hd.2.1).2
                  have hwq : w = q := huniq w hdw; subst w
                  by_cases h2 : A1.card = 2
                  . apply hF1_not_A1; intro x hx
                    have hsub : LE.le ({p, pN} : Finset (Fin n)) A1 := fun y hy => by
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                      rcases hy with rfl | rfl; exact hpA1; exact hpN.2.1
                    have heq : A1 = {p, pN} :=
                      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hpN.2.2.1, h2])).symm
                    rw [heq, Finset.mem_insert, Finset.mem_singleton] at hx
                    rcases hx with hxp | hxp
                    . rw [hxp]; exact hpF1
                    . rw [hxp]; exact hF1_closed q pN (hF1_closed p q hpF1 (Or.inl hqdir)) (jointSatAdj_symm hw.2)
                  . have h57 := lemma57_b hA hcirc hA1 hA2 hne12 (by omega) hdw hdwN hpN
                    exact hB.2 h57.2.2.1
                have hpN_notF1 : Not (Membership.mem F1 pN) := fun hm => by
                  have hreach : JointSatReach A A1 A2 p pN :=
                    jointSatReach_trans (jointSatReach_symm (Finset.mem_filter.mp hpF1).2) (Finset.mem_filter.mp hm).2
                  have h59 := (lemma59_same_component_no_common_neighbor hA hcirc hA1 hA2 hne12 hpN hreach hno_com).1
                  exact hF1_not_A1 fun x hx =>
                    Finset.mem_filter.mpr
                      (And.intro
                        (by
                          cases h59 x hx with | intro L hL =>
                          exact jointSatWalk_mem_symmDiff hL x (jointSatWalk_endpoints_mem hL).2)
                        (jointSatReach_trans (Finset.mem_filter.mp hpF1).2 (h59 x hx)))
                have hpN_notCs : Not (Membership.mem (rowSupp A s0) pN) := fun hm => by
                  have : Membership.mem (Inter.inter (rowSupp A s0) (A1 \ D1)) pN :=
                    Finset.mem_inter.mpr
                      (And.intro hm
                        (Finset.mem_sdiff.mpr (And.intro hpN.2.1 fun h => hpN_notF1 (Finset.mem_inter.mp h).1)))
                  rw [hhit_rem] at this; exact Finset.notMem_empty pN this
                have hsA1 : Inter.inter (rowSupp A s0) A1 = {p} := by
                  have hsub : LE.le (Inter.inter (rowSupp A s0) A1) {p} := fun x hx => by
                    rw [Finset.mem_singleton]; by_contra hxp
                    cases rowSupp_isProperArc hA hcirc s0 with | intro a ha => cases ha with | intro b hb =>
                      cases hb with | intro _ hr =>
                    have hqNot_ab : Not (inArc a b q) := by rwa [<- mem_circArc_iff, <- hr.1]
                    have hlin := inArc_iff_cycDist_between hqNot_ab
                    have hpb := (hlin.2 p).mp (mem_circArc_iff.mp (by rw [<- hr.1]; exact hpC))
                    have hxb := (hlin.2 x).mp (mem_circArc_iff.mp (by rw [<- hr.1]; exact (Finset.mem_inter.mp hx).1))
                    have hx_ne_q : Ne x q := fun h =>
                      (Finset.mem_sdiff.mp hqdir.2.1).2 (by rw [<- h]; exact (Finset.mem_inter.mp hx).2)
                    have hpN_ne_q : Ne pN q := fun h => (Finset.mem_sdiff.mp hqdir.2.1).2 (by rw [<- h]; exact hpN.2.1)
                    have h1 := isNextIn_min_cycDist hpN (Finset.mem_inter.mp hx).2 hxp
                    have h2 := isNextIn_min_cycDist hB.1 (Finset.mem_union_left A2 (Finset.mem_inter.mp hx).2) hx_ne_q
                    have h3 := isNextIn_min_cycDist hB.1 (Finset.mem_union_left A2 hpN.2.1) hpN_ne_q
                    have hs1 := cycDist_shift q p pN; have hs2 := cycDist_shift q p x
                    rw [ite_eq_left h3] at hs1; rw [ite_eq_left h2] at hs2
                    exact hpN_notCs
                      (by rw [hr.1, mem_circArc_iff]; exact (hlin.2 pN).mpr (And.intro (by omega) (by omega)))
                  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hp_in)
                cases row_missing_prev_forces_next_edge hA hcirc hA1 hA2 hp_diff hqdir.2.1 hB.1 hsA1 hq_in
                  with | intro u1 hu1 =>
                have hu1q := huniq u1 hu1.2; subst hu1q; exact hB.2 hu1.1
      have hX_tr : IsTransversal A (Union.union (T \ D) D') := hswap_tr T T' p0 q0 hT hT' hne hnotConn hnotAlm hdir0
      have hX'_tr : IsTransversal A (Union.union (T' \ D') D) := by
        have hdir0' : JointSatDir A T' T q0 p0 := by
          cases hdir0.2.2 with | intro t ht =>
            exact And.intro hdir0.2.1 (And.intro hdir0.1 (Exists.intro t (And.intro ht.2 ht.1)))
        have hF_eq : ((symmDiffFin T' T).filter fun x => JointSatReach A T' T q0 x) = F := by
          ext x; simp only [F, Finset.mem_filter, symmDiffFin_comm T' T]; refine and_congr_right fun _ => ?_
          constructor
          . intro h; exact jointSatReach_trans (jointSatReach_of_adj (Or.inl hdir0)) (jointSatReach_swap h)
          . intro h; exact jointSatReach_swap (jointSatReach_trans (jointSatReach_of_adj (Or.inr hdir0)) h)
        have h := hswap_tr T' T q0 p0 hT' hT hne.symm (fun hc => hnotConn (isConnectedG_swap hc))
          (fun ha => hnotAlm (isAlmostConnected_swap ha)) hdir0'
        rwa [hF_eq] at h
      have hdisj_TD' : Disjoint T D' := by
        rw [Finset.disjoint_left]; intro x hxT hxD'
        rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hxD').1).1 with h1 | h2
        . exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp hxD').2
        . exact (Finset.mem_sdiff.mp h2).2 hxT
      have hdisj_T'D : Disjoint T' D := by
        rw [Finset.disjoint_left]; intro x hxT' hxD
        rcases Finset.mem_union.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hxD).1).1 with h1 | h2
        . exact (Finset.mem_sdiff.mp h1).2 hxT'
        . exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp hxD).2
      have hX_eq := charVec_swap_eq (show LE.le D T from Finset.inter_subset_right) hdisj_TD'
      have hX'_eq := charVec_swap_eq (show LE.le D' T' from Finset.inter_subset_right) hdisj_T'D
      have hq0_D' : Membership.mem D' q0 := Finset.mem_inter.mpr
        (And.intro
          (Finset.mem_filter.mpr (And.intro (Finset.mem_union_right _ hdir0.2.1) (jointSatReach_of_adj (Or.inl hdir0))))
          (Finset.mem_sdiff.mp hdir0.2.1).1)
      have hX_ne_T' : Ne (charVec T - charVec D + charVec D') (charVec T') := by
        rw [hX_eq]; intro heq; have hset := charVec_injective heq
        apply hnotConn; refine And.intro (Exists.intro p0 (Finset.mem_union_left _ hdir0.1)) fun u v hu hv => ?_
        have hmemF : forall x : Fin n, Membership.mem (symmDiffFin T T') x -> Membership.mem F x := fun x hx => by
          rcases Finset.mem_union.mp hx with hL | hR
          . by_contra hxNotF
            have hxInX : Membership.mem (Union.union (T \ D) D') x :=
              Finset.mem_union_left _
                (Finset.mem_sdiff.mpr
                  (And.intro (Finset.mem_sdiff.mp hL).1 fun hm => hxNotF (Finset.mem_inter.mp hm).1))
            rw [hset] at hxInX; exact (Finset.mem_sdiff.mp hL).2 hxInX
          . by_contra hxNotF
            have hxInX : Membership.mem (Union.union (T \ D) D') x := by rw [hset]; exact (Finset.mem_sdiff.mp hR).1
            rcases Finset.mem_union.mp hxInX with h1 | h2
            . exact (Finset.mem_sdiff.mp hR).2 (Finset.mem_sdiff.mp h1).1
            . exact hxNotF (Finset.mem_inter.mp h2).1
        exact jointSatReach_trans (jointSatReach_symm (Finset.mem_filter.mp (hmemF u hu)).2)
          (Finset.mem_filter.mp (hmemF v hv)).2
      exact (prop26_nonadjacent A (fun h => hne (charVec_injective h))
        ((isVertex_QStarPoly_iff A _).mpr (Exists.intro T (And.intro hT rfl)))
        ((isVertex_QStarPoly_iff A _).mpr (Exists.intro T' (And.intro hT' rfl)))
        (charVec_nonneg _) (fun j => (charVec_le_iff_subset.mpr Finset.inter_subset_right) j)
        (charVec_nonneg _) (fun h0 => by have := congrFun h0 q0; rw [charVec_of_mem hq0_D'] at this; norm_num at this)
        (by rw [dotProduct_charVec_charVec, Finset.disjoint_iff_inter_eq_empty.mp hdisj_TD']; simp)
        (by rw [hX_eq]; exact charVec_mem_QStarPoly_of_isTransversal hX_tr)
        (by rw [hX'_eq]; exact charVec_mem_QStarPoly_of_isTransversal hX'_tr)
        (by rw [hX_eq]; exact isBinary_charVec _) hX_ne_T') hadj
  . intro hcond
    rcases hcond with hc | ha
    . exact thm43_sufficient hT hT' hne (isConnectedG_implies_isPartiteConnected hc)
    . exact thm43_sufficient hT hT' hne (isAlmostConnected_implies_isPartiteConnected ha.1)

/-- Corollary 5.16: in a row-circular matrix satisfying Assumptions 2.3, adjacent vertices of
`Q*(A)` have support cardinalities differing by at most `1`. -/
theorem cor516_card_diff_le_one {m n : Nat} {A : BinMat m n} (hA : Assumptions23 A)
    (hcirc : IsRowCircular A) {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    (hadj : IsAdjacent (QStarPoly A) (charVec T) (charVec T')) :
    T.card <= T'.card + 1 /\ T'.card <= T.card + 1 := by
  rcases (thm514_rowCircular_adjacency_iff hA hcirc hT hT' hne).mp hadj with hconn | halm
  . classical
    have hham : exists u v : Fin n, exists L : List (Fin n),
        JointSatWalk A T T' u v L /\ L.Nodup /\ L.toFinset = symmDiffFin T T' := by
      have hmax_ex : exists k : Nat, (exists u v L, JointSatWalk A T T' u v L /\ L.Nodup /\ L.length = k) /\
          forall k', (exists u v L, JointSatWalk A T T' u v L /\ L.Nodup /\ L.length = k') -> k' <= k := by
        let K : Finset Nat := (Finset.range (n + 1)).filter fun k =>
          exists u v L, JointSatWalk A T T' u v L /\ L.Nodup /\ L.length = k
        have hKne : K.Nonempty := by
          cases hconn.1 with | intro u hu =>
          have hlt1 : 1 < n + 1 := by have := u.isLt; omega
          exact Exists.intro 1 (Finset.mem_filter.mpr (And.intro (Finset.mem_range.mpr hlt1)
            (Exists.intro u
              (Exists.intro u
                (Exists.intro [u] (And.intro (JointSatWalk.single hu) (And.intro (List.nodup_singleton u) rfl)))))))
        refine Exists.intro (K.max' hKne) (And.intro (Finset.mem_filter.mp (Finset.max'_mem K hKne)).2 fun k' hk' => ?_)
        apply Finset.le_max'
        refine Finset.mem_filter.mpr (And.intro (Finset.mem_range.mpr ?_) hk')
        cases hk' with | intro u hu => cases hu with | intro v hv => cases hv with | intro L hL =>
        have hle := hL.2.1.length_le_card; rw [Fintype.card_fin] at hle; omega
      cases hmax_ex with | intro k hk =>
      cases hk.1 with | intro u hu => cases hu with | intro v hv => cases hv with | intro L hL =>
      refine Exists.intro u (Exists.intro v (Exists.intro L (And.intro hL.1 (And.intro hL.2.1 ?_))))
      have hsub : LE.le L.toFinset (symmDiffFin T T') := fun x hx =>
        jointSatWalk_mem_symmDiff hL.1 x (List.mem_toFinset.mp hx)
      by_contra hne_set
      have hmiss : (symmDiffFin T T' \ L.toFinset).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp; rw [Finset.sdiff_eq_empty_iff_subset] at hemp
        exact hne_set (Finset.Subset.antisymm hsub hemp)
      cases hmiss with | intro z hz =>
      cases hconn.2 u z (jointSatWalk_mem_symmDiff hL.1 u (jointSatWalk_endpoints_mem hL.1).1)
        (Finset.mem_sdiff.mp hz).1 with
      | intro W hW =>
      have hbridge : forall {a b : Fin n} {M : List (Fin n)}, JointSatWalk A T T' a b M ->
          Membership.mem L a -> Not (Membership.mem L b) ->
          exists y x : Fin n, Membership.mem L y /\ Not (Membership.mem L x) /\ JointSatAdj A T T' y x := by
        intro a b M hM; induction hM with
        | single _ => intro ha hnb; exact absurd ha hnb
        | @step a1 a2 b0 rest h12 _ ih =>
          intro ha1 hnb0
          by_cases ha2 : Membership.mem L a2
          . exact ih ha2 hnb0
          . exact Exists.intro a1 (Exists.intro a2 (And.intro ha1 (And.intro ha2 h12)))
      cases hbridge hW (jointSatWalk_endpoints_mem hL.1).1 (by simpa using (Finset.mem_sdiff.mp hz).2) with
      | intro y hy => cases hy with | intro x hx =>
      by_cases hyu : y = u
      . subst hyu
        have hlen_gt := hk.2 (x :: L).length (Exists.intro x (Exists.intro v (Exists.intro (x :: L)
          (And.intro (JointSatWalk.step (jointSatAdj_symm hx.2.2) hL.1)
            (And.intro (List.nodup_cons.mpr (And.intro hx.2.1 hL.2.1)) rfl)))))
        simp [hL.2.2] at hlen_gt
      . by_cases hyv : y = v
        . subst hyv
          have hadd_end : forall {a b c : Fin n} {M : List (Fin n)}, JointSatWalk A T T' a b M -> M.Nodup ->
              Not (Membership.mem M c) -> JointSatAdj A T T' b c ->
              exists M' : List (Fin n), JointSatWalk A T T' a c M' /\ M'.Nodup /\ M'.length = M.length + 1 /\
                forall z, Membership.mem M' z -> Membership.mem M z \/ z = c := by
            intro a b c M hM; induction hM with
            | @single a0 ha0 =>
              intro _ hnc hbc
              refine Exists.intro [a0, c]
                (And.intro (JointSatWalk.step hbc (JointSatWalk.single (jointSatAdj_mem_right hbc)))
                (And.intro
                  (List.nodup_cons.mpr
                    (And.intro (fun hm => hnc (by simp at hm; subst hm; exact List.mem_cons_self))
                      (List.nodup_singleton c)))
                  (And.intro rfl fun z hz => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
                    rcases hz with rfl | rfl
                    . exact Or.inl List.mem_cons_self
                    . exact Or.inr rfl)))
            | @step a1 a2 b0 rest hab _ ih =>
              intro hMnd hnc hbc
              have hnc_a1 : Ne a1 c := fun h => hnc (by subst h; exact List.mem_cons_self)
              cases ih (List.nodup_cons.mp hMnd).2
                (fun hm => hnc (List.mem_cons_of_mem _ hm)) hbc with | intro M' hM' =>
              refine Exists.intro (a1 :: M')
                (And.intro (JointSatWalk.step hab hM'.1) (And.intro (List.nodup_cons.mpr (And.intro ?_ hM'.2.1))
                (And.intro (by simp [hM'.2.2.1]) fun z hz => ?_)))
              . intro hmem; rcases hM'.2.2.2 a1 hmem with h1 | h2
                . exact (List.nodup_cons.mp hMnd).1 h1
                . exact hnc_a1 h2
              . simp only [List.mem_cons] at hz
                rcases hz with rfl | hz
                . exact Or.inl List.mem_cons_self
                . rcases hM'.2.2.2 z hz with h1 | h2; exact Or.inl (List.mem_cons_of_mem _ h1); exact Or.inr h2
          cases hadd_end hL.1 hL.2.1 hx.2.1 hx.2.2 with | intro M hM =>
          have hlen_gt :=
            hk.2 M.length (Exists.intro u (Exists.intro x (Exists.intro M (And.intro hM.1 (And.intro hM.2.1 rfl)))))
          omega
        . have hint_deg : forall {a b : Fin n} {M : List (Fin n)}, JointSatWalk A T T' a b M -> M.Nodup ->
              Membership.mem M y -> Ne y a -> Ne y b ->
              exists w1 w2 : Fin n, Ne w1 w2 /\ Membership.mem M w1 /\ Membership.mem M w2 /\
                JointSatAdj A T T' y w1 /\ JointSatAdj A T T' y w2 := by
            intro a b M hM; induction hM with
            | single _ => intro _ hmy hya _; simp at hmy; exact absurd hmy hya
            | @step a1 a2 b0 rest h12 hrest ih =>
              intro hMnd hmy hya1 hyb0
              simp only [List.mem_cons] at hmy
              rcases hmy with rfl | hmy
              . exact absurd rfl hya1
              . by_cases hya2 : y = a2
                . subst hya2
                  cases hrest with
                  | single _ => exact absurd rfl hyb0
                  | @step _ a3 _ rest3 h23 hrest3 =>
                    have hne13 : Ne a1 a3 := fun heq => by
                      subst heq
                      exact (List.nodup_cons.mp hMnd).1
                        (List.mem_cons_of_mem _ (jointSatWalk_endpoints_mem hrest3).1)
                    exact Exists.intro a1 (Exists.intro a3 (And.intro hne13 (And.intro List.mem_cons_self
                      (And.intro (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (jointSatWalk_endpoints_mem hrest3).1))
                        (And.intro (jointSatAdj_symm h12) h23)))))
                . cases ih (List.nodup_cons.mp hMnd).2 hmy hya2 hyb0 with | intro w1 hw1 =>
                    cases hw1 with | intro w2 hw2 =>
                  exact Exists.intro w1 (Exists.intro w2 (And.intro hw2.1 (And.intro (List.mem_cons_of_mem _ hw2.2.1)
                    (And.intro (List.mem_cons_of_mem _ hw2.2.2.1) hw2.2.2.2))))
          cases hint_deg hL.1 hL.2.1 hx.1 hyu hyv with | intro w1 hw1 => cases hw1 with | intro w2 hw2 =>
          have h3 := finset_card_ge_three_of_ne
            (Finset.mem_filter.mpr (And.intro (Finset.mem_univ w1) hw2.2.2.2.1))
            (Finset.mem_filter.mpr (And.intro (Finset.mem_univ w2) hw2.2.2.2.2))
            (Finset.mem_filter.mpr (And.intro (Finset.mem_univ x) hx.2.2))
            hw2.1 (fun h => hx.2.1 (by rw [<- h]; exact hw2.2.1)) (fun h => hx.2.1 (by rw [<- h]; exact hw2.2.2.1))
          have hdeg2 := lemma57_c_deg_le_two hA hcirc hT hT' hne y
          have h3' : 3 <= (Finset.univ.filter fun w => JointSatAdj A T T' y w).card := h3
          omega
    cases hham with | intro u hu => cases hu with | intro v hv => cases hv with | intro L hL =>
    have hbip := simple_walk_bipartite_card hL.1 hL.2.1
    have hL1 : Inter.inter L.toFinset (T \ T') = T \ T' := by
      rw [hL.2.2]; exact Finset.inter_eq_right.mpr Finset.subset_union_left
    have hL2 : Inter.inter L.toFinset (T' \ T) = T' \ T := by
      rw [hL.2.2]; exact Finset.inter_eq_right.mpr Finset.subset_union_right
    have hT_split : T.card = (T \ T').card + (Inter.inter T T').card := (Finset.card_sdiff_add_card_inter T T').symm
    have hT'_split : T'.card = (T' \ T).card + (Inter.inter T' T).card := (Finset.card_sdiff_add_card_inter T' T).symm
    rw [Finset.inter_comm T' T] at hT'_split
    have huS := jointSatWalk_mem_symmDiff hL.1 u (jointSatWalk_endpoints_mem hL.1).1
    have hvS := jointSatWalk_mem_symmDiff hL.1 v (jointSatWalk_endpoints_mem hL.1).2
    rcases Finset.mem_union.mp huS with hu1 | hu2 <;> rcases Finset.mem_union.mp hvS with hv1 | hv2
    . have := hbip.1 hu1 hv1; rw [hL1, hL2] at this; omega
    . have := hbip.2.1 hu1 hv2; rw [hL1, hL2] at this; omega
    . have := hbip.2.2.1 hu2 hv1; rw [hL1, hL2] at this; omega
    . have := hbip.2.2.2 hu2 hv2; rw [hL1, hL2] at this; omega
  . have hpart := isAlmostConnected_implies_isPartiteConnected halm.1
    have hT_eq : T \ T' = T := Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr halm.2)
    have hT'_eq : T' \ T = T' :=
      Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr (by rw [Finset.inter_comm, halm.2]))
    rcases hpart with hL | hR
    . rw [hT_eq] at hL
      rcases lemma511_support_in_component hA hcirc hT hT' hne hL with hc | ha
      . exact absurd hc (isAlmostConnected_not_isConnectedG halm.1)
      . omega
    . rw [hT'_eq] at hR
      rcases lemma511_support_in_component hA hcirc hT' hT hne.symm
        (fun u v hu hv => jointSatReach_swap (hR u v hu hv)) with hc | ha
      . exact absurd (isConnectedG_swap hc) (isAlmostConnected_not_isConnectedG halm.1)
      . omega

end RowCircularCharacterization

/-! ## Section 5: Concrete Witnesses - Example 5.15 (`C_15^6` Table 1) and Example 5.17 (`PG(2,3)`) -/

section ConcreteWitnesses

/-- Decidability of `IsTransversal` for concrete binary matrices. -/
instance instDecidableIsTransversal {m n : Nat} (A : BinMat m n) (T : Finset (Fin n)) :
    Decidable (IsTransversal A T) := by
  unfold IsTransversal; infer_instance

/-- Fast decidable characterization of minimal transversality via single-element erasures. -/
theorem isMinimalTransversal_iff_erase {m n : Nat} {A : BinMat m n} {T : Finset (Fin n)} :
    IsMinimalTransversal A T <->
      IsTransversal A T /\ forall p : Fin n, Membership.mem T p -> Not (IsTransversal A (T.erase p)) := by
  constructor
  . intro hT
    refine And.intro hT.1 fun p hp htr => ?_
    have heq := hT.2 (T.erase p) (Finset.erase_subset p T) htr
    exact (Finset.notMem_erase p T) (by rw [heq]; exact hp)
  . intro h; refine And.intro h.1 fun S hsub hS => ?_
    by_contra hne
    have hdiff : (T \ S).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp; rw [Finset.sdiff_eq_empty_iff_subset] at hemp
      exact hne (Finset.Subset.antisymm hsub hemp)
    cases hdiff with | intro p hp =>
    have hSe : LE.le S (T.erase p) := fun x hx =>
      Finset.mem_erase.mpr (And.intro (fun heq => (Finset.mem_sdiff.mp hp).2 (by rw [<- heq]; exact hx)) (hsub hx))
    exact h.2 p (Finset.mem_sdiff.mp hp).1 fun t => by
      cases hS t with | intro x hx =>
        exact Exists.intro x
          (Finset.mem_inter.mpr (And.intro (Finset.mem_inter.mp hx).1 (hSe (Finset.mem_inter.mp hx).2)))

/-- Every consecutive-ones circulant matrix `circulantConsec n k` with `1 <= k <= n` is row circular. -/
theorem circulantConsec_isRowCircular {n k : Nat} (hk1 : 1 <= k) (hkn : k <= n) :
    IsRowCircular (circulantConsec n k) := by
  intro t
  have hn : 0 < n := by omega
  let b : Fin n := Fin.mk ((t.val + k - 1) % n) (Nat.mod_lt _ hn)
  refine Or.inr (Exists.intro t (Exists.intro b ?_))
  ext j; simp only [mem_rowSupp_iff, circulantConsec, mem_circArc_iff, inArc, decide_eq_true_eq]
  have ht := t.isLt; have hj := j.isLt
  have hdist_eq : (j.val + n - t.val) % n = cycDist t j := by
    unfold cycDist; by_cases h : t.val <= j.val
    . rw [ite_eq_left h]
      have : j.val + n - t.val = (j.val - t.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    . rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
  have hb_dist : cycDist t b = k - 1 := by
    have hb_val : b.val = (t.val + k - 1) % n := rfl
    unfold cycDist; rw [hb_val]
    by_cases hwrap : t.val + k - 1 < n
    . rw [Nat.mod_eq_of_lt hwrap, ite_eq_left (by omega)]; omega
    . have hmod : (t.val + k - 1) % n = t.val + k - 1 - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod, ite_eq_right (by omega)]; omega
  rw [hdist_eq, hb_dist]; omega

/-- Strict positive weight criterion for vertex adjacency in `Q*(A)` via Proposition 2.5. -/
theorem isAdjacent_QStarPoly_of_strictWeight {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    (hT : IsMinimalTransversal A T) (hT' : IsMinimalTransversal A T') (hne : Ne T T')
    (w : Fin n -> Nat) (hw_pos : forall j : Fin n, 0 < w j) (b : Nat)
    (hT_eq : Finset.sum T w = b) (hT'_eq : Finset.sum T' w = b)
    (hstrict : forall S : Finset (Fin n), IsMinimalTransversal A S -> Ne S T -> Ne S T' -> b < Finset.sum S w) :
    IsAdjacent (QStarPoly A) (charVec T) (charVec T') := by
  cases exists_isUpMonotonePoly_QStarPoly A with | intro V hV =>
  have hvT : IsVertex (QStarPoly A) (charVec T) := (isVertex_QStarPoly_iff A _).mpr (Exists.intro T (And.intro hT rfl))
  have hvT' : IsVertex (QStarPoly A) (charVec T') :=
    (isVertex_QStarPoly_iff A _).mpr (Exists.intro T' (And.intro hT' rfl))
  have hne_v : Ne (charVec T) (charVec T') := fun h => hne (charVec_injective h)
  rw [(prop25_and_addendum_prop22_equiv hV hne_v hvT hvT').1]
  let wQ : Fin n -> Rat := fun j => (w j : Rat)
  have hwQ_pos : forall j : Fin n, 0 < wQ j := fun j => Nat.cast_pos.mpr (hw_pos j)
  have hdot_char : forall S : Finset (Fin n), dotProduct wQ (charVec S) = ((Finset.sum S w : Nat) : Rat) := fun S => by
    rw [dotProduct_comm, dotProduct_charVec_left]; push_cast; rfl
  have hV_ge : forall u : Fin n -> Rat, Membership.mem V u -> (b : Rat) <= dotProduct wQ u := fun u hu => by
    cases (isVertex_QStarPoly_iff A u).mp ((hV.vert_iff u).mpr hu) with | intro S hS =>
    rw [hS.2, hdot_char]
    by_cases h1 : S = T
    . rw [h1, hT_eq]
    . by_cases h2 : S = T'
      . rw [h2, hT'_eq]
      . exact_mod_cast le_of_lt (hstrict S hS.1 h1 h2)
  have hR_ge : forall x : Fin n -> Rat, Membership.mem (QStarPoly A) x -> (b : Rat) <= dotProduct wQ x := by
    intro x hx; rw [hV.eq_conv_add] at hx
    cases Set.mem_add.mp hx with | intro y hy => cases hy with | intro hyC hy2 =>
    cases hy2 with | intro r hr => cases hr with | intro hrN hyr =>
    cases (mem_convexHull_finset_iff V y).mp hyC with | intro lam hlam =>
    have hrx : 0 <= dotProduct wQ r := Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hwQ_pos j)) (hrN j)
    have hyx : (b : Rat) <= dotProduct wQ y := by
      rw [hlam.2.2, dotProduct_comm]
      have hdot : dotProduct (Finset.sum V fun u => HSMul.hSMul (lam u) u) wQ =
          Finset.sum V fun u => lam u * dotProduct wQ u := by
        unfold dotProduct; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [hdot]
      calc (b : Rat) = Finset.sum V lam * (b : Rat) := by rw [hlam.2.1, one_mul]
        _ = Finset.sum V fun u => lam u * (b : Rat) := Finset.sum_mul V lam (b : Rat)
        _ <= Finset.sum V fun u => lam u * dotProduct wQ u := Finset.sum_le_sum fun u hu =>
            mul_le_mul_of_nonneg_left (hV_ge u hu) (hlam.1 u hu)
    rw [<- hyr, dotProduct_add]; linarith
  refine Exists.intro wQ (Exists.intro (b : Rat) (And.intro hwQ_pos (And.intro hR_ge fun x hx => ?_)))
  constructor
  . intro hxeq
    rw [hV.eq_conv_add] at hx
    cases Set.mem_add.mp hx with | intro y hy => cases hy with | intro hyC hy2 =>
    cases hy2 with | intro r hr => cases hr with | intro hrN hyr =>
    cases (mem_convexHull_finset_iff V y).mp hyC with | intro lam hlam =>
    have hdot_y : dotProduct wQ y = Finset.sum V fun u => lam u * dotProduct wQ u := by
      rw [hlam.2.2, dotProduct_comm]; unfold dotProduct
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    have hrx : 0 <= dotProduct wQ r := Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hwQ_pos j)) (hrN j)
    have hy_ge : (b : Rat) <= dotProduct wQ y := by
      rw [hdot_y]
      calc (b : Rat) = Finset.sum V fun u => lam u * (b : Rat) := by rw [<- Finset.sum_mul, hlam.2.1, one_mul]
        _ <= Finset.sum V fun u => lam u * dotProduct wQ u := Finset.sum_le_sum fun u hu =>
          mul_le_mul_of_nonneg_left (hV_ge u hu) (hlam.1 u hu)
    rw [<- hyr, dotProduct_add] at hxeq
    have hr0 : r = 0 := by
      ext j; by_contra hj0
      have hrj_pos : 0 < r j := lt_of_le_of_ne (hrN j) (Ne.symm hj0)
      have hterm :=
        Finset.single_le_sum (f := fun i => wQ i * r i) (fun i _ => mul_nonneg (le_of_lt (hwQ_pos i)) (hrN i))
          (Finset.mem_univ j)
      have hpos : 0 < wQ j * r j := mul_pos (hwQ_pos j) hrj_pos
      have : dotProduct wQ r = 0 := by linarith
      unfold dotProduct at this; linarith
    have hlam0 : forall u : Fin n -> Rat, Membership.mem V u -> Ne u (charVec T) -> Ne u (charVec T') -> lam u = 0 := by
      intro u hu h1 h2; by_contra hne0
      have hpos : 0 < lam u := lt_of_le_of_ne (hlam.1 u hu) (Ne.symm hne0)
      cases (isVertex_QStarPoly_iff A u).mp ((hV.vert_iff u).mpr hu) with | intro S hS =>
      have hgt : (b : Rat) < dotProduct wQ u := by
        rw [hS.2, hdot_char]
        exact_mod_cast hstrict S hS.1 (fun he => h1 (by rw [hS.2, he])) (fun he => h2 (by rw [hS.2, he]))
      have hsum_diff : Finset.sum V (fun v => lam v * (dotProduct wQ v - (b : Rat))) = 0 := by
        have h1' : Finset.sum V (fun v => lam v * (dotProduct wQ v - (b : Rat))) =
            dotProduct wQ y - (b : Rat) := by
          rw [hdot_y]; calc Finset.sum V (fun v => lam v * (dotProduct wQ v - (b : Rat)))
            _ = Finset.sum V (fun v => lam v * dotProduct wQ v) - Finset.sum V (fun v => lam v * (b : Rat)) := by
                rw [<- Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
            _ = _ := by rw [<- Finset.sum_mul, hlam.2.1, one_mul]
        linarith
      have hsingle := Finset.single_le_sum (f := fun v => lam v * (dotProduct wQ v - (b : Rat)))
        (fun v hv => mul_nonneg (hlam.1 v hv) (by linarith [hV_ge v hv])) hu
      have : 0 < lam u * (dotProduct wQ u - (b : Rat)) := mul_pos hpos (by linarith)
      linarith
    have hTv : Membership.mem V (charVec T) := (hV.vert_iff _).mp hvT
    have hT'v : Membership.mem V (charVec T') := (hV.vert_iff _).mp hvT'
    have hsum_pair : lam (charVec T) + lam (charVec T') = 1 := by
      have h1 : Finset.sum V lam = Finset.sum ({charVec T, charVec T'} : Finset (Fin n -> Rat)) lam :=
        (Finset.sum_subset (by intro u hu; simp at hu; rcases hu with rfl | rfl; exact hTv; exact hT'v)
          fun u hu hnot => hlam0 u hu (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h]))).symm
      rw [h1, Finset.sum_pair hne_v] at hlam; exact hlam.2.1
    have hy_pair : y = HSMul.hSMul (lam (charVec T)) (charVec T) + HSMul.hSMul (lam (charVec T')) (charVec T') := by
      rw [hlam.2.2]
      have h1 : Finset.sum V (fun u => HSMul.hSMul (lam u) u) =
          Finset.sum ({charVec T, charVec T'} : Finset (Fin n -> Rat)) (fun u => HSMul.hSMul (lam u) u) :=
        (Finset.sum_subset (by intro u hu; simp at hu; rcases hu with rfl | rfl; exact hTv; exact hT'v)
          fun u hu hnot =>
            by rw [hlam0 u hu (fun h => hnot (by simp [h])) (fun h => hnot (by simp [h])), zero_smul]).symm
      rw [h1, Finset.sum_pair hne_v]
    rw [mem_segment_iff]
    refine Exists.intro (lam (charVec T)) (And.intro (hlam.1 _ hTv) (And.intro (by linarith [hlam.1 _ hT'v]) ?_))
    rw [<- hyr, hr0, add_zero, hy_pair]; congr 1; congr 1; linarith
  . intro hseg; cases mem_segment_iff.mp hseg with | intro t ht =>
    rw [ht.2.2, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hdot_char T, hdot_char T', hT_eq, hT'_eq]; ring

/-- Recursively tests predicate `P` on every subset `S` with `acc <= S <= acc union L`. -/
def allSubsetsOk {n : Nat} (P : Finset (Fin n) -> Bool) : List (Fin n) -> Finset (Fin n) -> Bool
  | [], acc => P acc
  | a :: rest, acc => allSubsetsOk P rest acc && allSubsetsOk P rest (insert a acc)

/-- Soundness of `allSubsetsOk`: returning `true` guarantees `P S = true` for every subset between `acc` and `acc union
  L`. -/
theorem allSubsetsOk_sound {n : Nat} (P : Finset (Fin n) -> Bool) :
    forall (L : List (Fin n)) (acc : Finset (Fin n)),
      allSubsetsOk P L acc = true ->
      forall S : Finset (Fin n), LE.le acc S ->
        (forall x : Fin n, Membership.mem S x -> Membership.mem acc x \/ Membership.mem L x) ->
        P S = true := by
  intro L
  induction L with
  | nil =>
    intro acc hok S hacc hcov
    have heq : S = acc := Finset.Subset.antisymm (fun x hx => by
      rcases hcov x hx with h | h; exact h; cases h) hacc
    rw [heq]; exact hok
  | cons a rest ih =>
    intro acc hok S hacc hcov
    simp only [allSubsetsOk, Bool.and_eq_true] at hok
    by_cases ha : Membership.mem S a
    . exact ih (insert a acc) hok.2 S (Finset.insert_subset_iff.mpr (And.intro ha hacc)) fun x hx => by
        rcases hcov x hx with h | h
        . exact Or.inl (Finset.mem_insert_of_mem h)
        . rcases List.mem_cons.mp h with rfl | hr
          . exact Or.inl (Finset.mem_insert_self _ acc)
          . exact Or.inr hr
    . exact ih acc hok.1 S hacc fun x hx => by
        rcases hcov x hx with h | h
        . exact Or.inl h
        . rcases List.mem_cons.mp h with rfl | hr
          . exact absurd hx ha
          . exact Or.inr hr

/-- List-recursive subset reduction for `isAdjacent_QStarPoly_of_strictWeight` when coordinates
outside `T union T'` have weight strictly exceeding `b`. -/
theorem strictWeight_from_union_list {m n : Nat} {A : BinMat m n} {T T' : Finset (Fin n)}
    (w : Fin n -> Nat) (b : Nat) (Ulist : List (Fin n))
    (hcov : forall j : Fin n, Membership.mem (Union.union T T') j -> Membership.mem Ulist j)
    (hout : forall j : Fin n, Not (Membership.mem (Union.union T T') j) -> b < w j)
    (hok : allSubsetsOk (fun S =>
      decide (b < Finset.sum S w) || decide (S = T) || decide (S = T') || !(decide (IsTransversal A S)))
      Ulist EmptyCollection.emptyCollection = true) :
    forall S : Finset (Fin n), IsMinimalTransversal A S -> Ne S T -> Ne S T' -> b < Finset.sum S w := by
  intro S hS h1 h2
  by_cases hSU : LE.le S (Union.union T T')
  . have hres := allSubsetsOk_sound _ Ulist EmptyCollection.emptyCollection hok S
      (Finset.empty_subset S) (fun x hx => Or.inr (hcov x (hSU hx)))
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hres
    rcases hres with ((hgt | heq1) | heq2) | hnot
    . exact hgt
    . exact absurd heq1 h1
    . exact absurd heq2 h2
    . exact absurd hS.1 hnot
  . have hex : exists j : Fin n, Membership.mem S j /\ Not (Membership.mem (Union.union T T') j) := by
      by_contra hall; apply hSU; intro j hj; by_contra hnot; exact hall (Exists.intro j (And.intro hj hnot))
    cases hex with | intro j hj =>
    exact lt_of_lt_of_le (hout j hj.2) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj.1)

/-- Consecutive-ones circulant matrix `C_15^6` from Example 5.15 (Table 1). -/
def c15_6Mat : BinMat 15 15 := circulantConsec 15 6

/-- Table 1 vertex pairs (0-indexed) for `C_15^6` (Example 5.15). -/
def c15_T1 : Finset (Fin 15) := {0, 6, 12}
/-- Table 1 Type 1 partner `{5, 7, 13, 14}` (disjoint even path). -/
def c15_T1' : Finset (Fin 15) := {5, 7, 13, 14}
/-- Table 1 common base transversal `{5, 11, 14}` for Types 2-6. -/
def c15_T2 : Finset (Fin 15) := {5, 11, 14}
/-- Table 1 Type 2 partner `{4, 10, 13}` (disjoint odd path). -/
def c15_T2' : Finset (Fin 15) := {4, 10, 13}
/-- Table 1 Type 3 partner `{4, 7, 13}` (disjoint 6-cycle). -/
def c15_T3' : Finset (Fin 15) := {4, 7, 13}
/-- Table 1 Type 4 partner `{2, 8, 13}` (disjoint almost-connected with isolated node `13`). -/
def c15_T4' : Finset (Fin 15) := {2, 8, 13}
/-- Table 1 Type 5 partner `{5, 7, 13, 14}` (overlapping even path; yields size-1 contracted rows). -/
def c15_T5' : Finset (Fin 15) := {5, 7, 13, 14}
/-- Table 1 Type 6 partner `{5, 10, 14}` (overlapping odd path). -/
def c15_T6' : Finset (Fin 15) := {5, 10, 14}

/-- `C_15^6` satisfies Assumptions 2.3 and is row circular. -/
theorem c15_6_assumptions23_and_rowCircular :
    Assumptions23 c15_6Mat /\ IsRowCircular c15_6Mat := by
  refine And.intro (Assumptions23.mk (by omega) ?_ ?_ ?_) (circulantConsec_isRowCircular (by omega) (by omega))
  . intro s t hsub; revert s t hsub; decide
  . intro t; revert t; decide
  . intro j; revert j; decide

/-- Example 5.15 (Table 1): all six adjacency types in `Q*(C_15^6)` are minimal transversals,
adjacent in `Q*(C_15^6)`, realize their respective connectivity and overlap classes, and Type 5
exhibits size-one minimal projected rows `{5}` and `{14}` in the contraction minor. -/
theorem example515_table1_six_types :
    IsAdjacent (QStarPoly c15_6Mat) (charVec c15_T1) (charVec c15_T1') /\
    IsAdjacent (QStarPoly c15_6Mat) (charVec c15_T2) (charVec c15_T2') /\
    IsAdjacent (QStarPoly c15_6Mat) (charVec c15_T2) (charVec c15_T3') /\
    IsAdjacent (QStarPoly c15_6Mat) (charVec c15_T2) (charVec c15_T4') /\
    IsAdjacent (QStarPoly c15_6Mat) (charVec c15_T2) (charVec c15_T5') /\
    IsAdjacent (QStarPoly c15_6Mat) (charVec c15_T2) (charVec c15_T6') /\
    IsAlmostConnected c15_6Mat c15_T2 c15_T4' /\
    (Inter.inter c15_T2 c15_T5' = {5, 14}) /\
    IsMinProjRow c15_6Mat (Union.union c15_T2 c15_T5') 0 /\
    (Inter.inter (rowSupp c15_6Mat 0) (Union.union c15_T2 c15_T5')).card = 1 := by
  have hm1 : IsMinimalTransversal c15_6Mat c15_T1 := isMinimalTransversal_iff_erase.mpr (by decide)
  have hm1' : IsMinimalTransversal c15_6Mat c15_T1' := isMinimalTransversal_iff_erase.mpr (by decide)
  have hm2 : IsMinimalTransversal c15_6Mat c15_T2 := isMinimalTransversal_iff_erase.mpr (by decide)
  have hm2' : IsMinimalTransversal c15_6Mat c15_T2' := isMinimalTransversal_iff_erase.mpr (by decide)
  have hm3' : IsMinimalTransversal c15_6Mat c15_T3' := isMinimalTransversal_iff_erase.mpr (by decide)
  have hm4' : IsMinimalTransversal c15_6Mat c15_T4' := isMinimalTransversal_iff_erase.mpr (by decide)
  have hm5' : IsMinimalTransversal c15_6Mat c15_T5' := isMinimalTransversal_iff_erase.mpr (by decide)
  have hm6' : IsMinimalTransversal c15_6Mat c15_T6' := isMinimalTransversal_iff_erase.mpr (by decide)
  have hwalk2 : forall {T T' : Finset (Fin 15)} {a c : Fin 15} (b : Fin 15),
      JointSatAdj c15_6Mat T T' a b -> JointSatAdj c15_6Mat T T' b c -> JointSatReach c15_6Mat T T' a c :=
    fun _ h1 h2 => jointSatReach_trans (jointSatReach_of_adj h1) (jointSatReach_of_adj h2)
  have hp1 : IsPartiteConnected c15_6Mat c15_T1 c15_T1' := by
    refine Or.inl fun u v hu hv => ?_
    have h06 : JointSatReach c15_6Mat c15_T1 c15_T1' 0 6 := hwalk2 5 (by decide) (by decide)
    have h612 : JointSatReach c15_6Mat c15_T1 c15_T1' 6 12 := hwalk2 7 (by decide) (by decide)
    have h012 : JointSatReach c15_6Mat c15_T1 c15_T1' 0 12 := jointSatReach_trans h06 h612
    have hL : c15_T1 \ c15_T1' = {0, 6, 12} := by decide
    rw [hL] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    . exact jointSatReach_refl (by decide)
    . exact h06
    . exact h012
    . exact jointSatReach_symm h06
    . exact jointSatReach_refl (by decide)
    . exact h612
    . exact jointSatReach_symm h012
    . exact jointSatReach_symm h612
    . exact jointSatReach_refl (by decide)
  have hp2 : IsPartiteConnected c15_6Mat c15_T2 c15_T2' := by
    refine Or.inl fun u v hu hv => ?_
    have h511 : JointSatReach c15_6Mat c15_T2 c15_T2' 5 11 := hwalk2 10 (by decide) (by decide)
    have h514 : JointSatReach c15_6Mat c15_T2 c15_T2' 5 14 := hwalk2 4 (by decide) (by decide)
    have h1114 : JointSatReach c15_6Mat c15_T2 c15_T2' 11 14 := jointSatReach_trans (jointSatReach_symm h511) h514
    have hL : c15_T2 \ c15_T2' = {5, 11, 14} := by decide
    rw [hL] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    . exact jointSatReach_refl (by decide)
    . exact h511
    . exact h514
    . exact jointSatReach_symm h511
    . exact jointSatReach_refl (by decide)
    . exact h1114
    . exact jointSatReach_symm h514
    . exact jointSatReach_symm h1114
    . exact jointSatReach_refl (by decide)
  have hp3 : IsPartiteConnected c15_6Mat c15_T2 c15_T3' := by
    refine Or.inl fun u v hu hv => ?_
    have h511 : JointSatReach c15_6Mat c15_T2 c15_T3' 5 11 := hwalk2 7 (by decide) (by decide)
    have h514 : JointSatReach c15_6Mat c15_T2 c15_T3' 5 14 := hwalk2 4 (by decide) (by decide)
    have h1114 : JointSatReach c15_6Mat c15_T2 c15_T3' 11 14 := jointSatReach_trans (jointSatReach_symm h511) h514
    have hL : c15_T2 \ c15_T3' = {5, 11, 14} := by decide
    rw [hL] at hu hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    . exact jointSatReach_refl (by decide)
    . exact h511
    . exact h514
    . exact jointSatReach_symm h511
    . exact jointSatReach_refl (by decide)
    . exact h1114
    . exact jointSatReach_symm h514
    . exact jointSatReach_symm h1114
    . exact jointSatReach_refl (by decide)
  have halm4 : IsAlmostConnected c15_6Mat c15_T2 c15_T4' := by
    refine Exists.intro 13 (And.intro (And.intro (by decide) fun v => by revert v; decide)
      (And.intro (Exists.intro 5 (by decide)) fun u v hu hv => ?_))
    have hS : (symmDiffFin c15_T2 c15_T4').erase 13 = {14, 2, 5, 8, 11} := by decide
    have h5_2 : JointSatReach c15_6Mat c15_T2 c15_T4' 5 2 := jointSatReach_of_adj (by decide)
    have h5_8 : JointSatReach c15_6Mat c15_T2 c15_T4' 5 8 := jointSatReach_of_adj (by decide)
    have h5_14 : JointSatReach c15_6Mat c15_T2 c15_T4' 5 14 := hwalk2 2 (by decide) (by decide)
    have h5_11 : JointSatReach c15_6Mat c15_T2 c15_T4' 5 11 := hwalk2 8 (by decide) (by decide)
    have h5_all : forall x : Fin 15, Membership.mem ((symmDiffFin c15_T2 c15_T4').erase 13) x ->
        JointSatReach c15_6Mat c15_T2 c15_T4' 5 x := fun x hx => by
      rw [hS] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      . exact h5_14
      . exact h5_2
      . exact jointSatReach_refl (by decide)
      . exact h5_8
      . exact h5_11
    exact jointSatReach_trans (jointSatReach_symm (h5_all u hu)) (h5_all v hv)
  have hp5 : IsPartiteConnected c15_6Mat c15_T2 c15_T5' := by
    refine Or.inl fun u v hu hv => ?_
    have hL : c15_T2 \ c15_T5' = {11} := by decide
    rw [hL, Finset.mem_singleton] at hu hv; subst hu; subst hv; exact jointSatReach_refl (by decide)
  have hp6 : IsPartiteConnected c15_6Mat c15_T2 c15_T6' := by
    refine Or.inl fun u v hu hv => ?_
    have hL : c15_T2 \ c15_T6' = {11} := by decide
    rw [hL, Finset.mem_singleton] at hu hv; subst hu; subst hv; exact jointSatReach_refl (by decide)
  exact And.intro (thm43_sufficient hm1 hm1' (by decide) hp1)
    (And.intro (thm43_sufficient hm2 hm2' (by decide) hp2)
    (And.intro (thm43_sufficient hm2 hm3' (by decide) hp3)
    (And.intro (thm43_sufficient hm2 hm4' (by decide) (isAlmostConnected_implies_isPartiteConnected halm4))
    (And.intro (thm43_sufficient hm2 hm5' (by decide) hp5)
    (And.intro (thm43_sufficient hm2 hm6' (by decide) hp6)
    (And.intro halm4 (And.intro (by decide) (And.intro (by decide) (by decide)))))))))

/-- Line-point incidence matrix of `PG(2,3)` (circulant with row `0 = {0, 1, 3, 9}`, Example 5.17). -/
def pg23Mat : BinMat 13 13 :=
  fun t j =>
    let d := (j.val + 13 - t.val) % 13
    d == 0 || d == 1 || d == 3 || d == 9

/-- Base minimal transversal `v = {5, 9, 10, 12}` of `PG(2,3)` (Example 5.17, 0-indexed). -/
def pg23_v : Finset (Fin 13) := {5, 9, 10, 12}
/-- First adjacent partner `{4, 8, 9, 11}` (`K_{3,3}` joint saturation graph). -/
def pg23_vp1 : Finset (Fin 13) := {4, 8, 9, 11}
/-- Second adjacent partner `{3, 4, 8, 9, 10, 12}` (`K_{3,1}`, cardinality gap `2`). -/
def pg23_vp2 : Finset (Fin 13) := {3, 4, 8, 9, 10, 12}
/-- Third adjacent partner `{4, 6, 7, 9, 11, 12}` (`2 x K_{2,1}`, non-partite-connected). -/
def pg23_vp3 : Finset (Fin 13) := {4, 6, 7, 9, 11, 12}

/-- `PG(2,3)` satisfies Assumptions 2.3 and is NOT row circular. -/
theorem pg23_assumptions23_and_not_rowCircular :
    Assumptions23 pg23Mat /\ Not (IsRowCircular pg23Mat) := by
  refine And.intro (Assumptions23.mk (by omega) ?_ ?_ ?_) (by decide)
  . intro s t hsub; revert s t hsub; decide
  . intro t; revert t; decide
  . intro j; revert j; decide

/-- Example 5.17 (`PG(2,3)`): all three pairs `(pg23_v, pg23_vp{1,2,3})` are adjacent in
`Q*(PG(2,3))`, refuting degree `<= 2` (`K_{3,3}`), cardinality difference `<= 1` (`K_{3,1}`),
and partite-connected necessity (`2 x K_{2,1}`) for non-row-circular circulant matrices. -/
theorem example517_pg23_witnesses :
    IsAdjacent (QStarPoly pg23Mat) (charVec pg23_v) (charVec pg23_vp1) /\
    IsAdjacent (QStarPoly pg23Mat) (charVec pg23_v) (charVec pg23_vp2) /\
    IsAdjacent (QStarPoly pg23Mat) (charVec pg23_v) (charVec pg23_vp3) /\
    3 <= (Finset.univ.filter fun y => JointSatAdj pg23Mat pg23_v pg23_vp1 5 y).card /\
    pg23_vp2.card = pg23_v.card + 2 /\
    Not (IsPartiteConnected pg23Mat pg23_v pg23_vp3) := by
  have hmv : IsMinimalTransversal pg23Mat pg23_v := isMinimalTransversal_iff_erase.mpr (by decide)
  have hm1 : IsMinimalTransversal pg23Mat pg23_vp1 := isMinimalTransversal_iff_erase.mpr (by decide)
  have hm2 : IsMinimalTransversal pg23Mat pg23_vp2 := isMinimalTransversal_iff_erase.mpr (by decide)
  have hm3 : IsMinimalTransversal pg23Mat pg23_vp3 := isMinimalTransversal_iff_erase.mpr (by decide)
  let w1 : Fin 13 -> Nat := ![11, 11, 11, 11, 3, 3, 11, 11, 3, 1, 3, 3, 3]
  let w2 : Fin 13 -> Nat := ![11, 11, 11, 1, 1, 3, 11, 11, 1, 1, 1, 11, 1]
  let w3 : Fin 13 -> Nat := ![11, 11, 11, 11, 2, 4, 2, 2, 11, 1, 4, 2, 1]
  have hadj1 : IsAdjacent (QStarPoly pg23Mat) (charVec pg23_v) (charVec pg23_vp1) :=
    isAdjacent_QStarPoly_of_strictWeight hmv hm1 (by decide) w1 (by decide) 10 (by decide) (by decide)
      (strictWeight_from_union_list w1 10 [4, 5, 8, 9, 10, 11, 12] (by decide) (by decide) (by decide))
  have hadj2 : IsAdjacent (QStarPoly pg23Mat) (charVec pg23_v) (charVec pg23_vp2) :=
    isAdjacent_QStarPoly_of_strictWeight hmv hm2 (by decide) w2 (by decide) 6 (by decide) (by decide)
      (strictWeight_from_union_list w2 6 [3, 4, 5, 8, 9, 10, 12] (by decide) (by decide) (by decide))
  have hadj3 : IsAdjacent (QStarPoly pg23Mat) (charVec pg23_v) (charVec pg23_vp3) :=
    isAdjacent_QStarPoly_of_strictWeight hmv hm3 (by decide) w3 (by decide) 10 (by decide) (by decide)
      (strictWeight_from_union_list w3 10 [4, 5, 6, 7, 9, 10, 11, 12] (by decide) (by decide) (by decide))
  have hnot_pc3 : Not (IsPartiteConnected pg23Mat pg23_v pg23_vp3) := by
    -- Component containing 5 is {5, 6, 11}, missing 10 in v \ vp3 and missing 4, 7 in vp3 \ v!
    let C1 : Finset (Fin 13) := {5, 6, 11}
    have hclosed : forall a b : Fin 13, Membership.mem C1 a -> JointSatAdj pg23Mat pg23_v pg23_vp3 a b ->
      Membership.mem C1 b := by
      decide
    have hreach_closed : forall {a b : Fin 13} {L : List (Fin 13)},
        JointSatWalk pg23Mat pg23_v pg23_vp3 a b L -> Membership.mem C1 a -> Membership.mem C1 b := by
      intro a b L hW; induction hW with
      | single _ => exact id
      | step hab _ ih => intro ha; exact ih (hclosed _ _ ha hab)
    intro hpc
    rcases hpc with hL | hR
    . cases hL 5 10 (by decide) (by decide) with | intro L hL' =>
      have : Membership.mem C1 10 := hreach_closed hL' (by decide)
      exact absurd this (by decide)
    . cases hR 6 4 (by decide) (by decide) with | intro L hL' =>
      have : Membership.mem C1 4 := hreach_closed hL' (by decide)
      exact absurd this (by decide)
  exact And.intro hadj1 (And.intro hadj2 (And.intro hadj3
    (And.intro (by decide) (And.intro (by decide) hnot_pc3))))

end ConcreteWitnesses

end PNP.AguileraKT17RowCircularAdjacencyCore
