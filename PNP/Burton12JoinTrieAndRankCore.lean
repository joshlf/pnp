/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Burton12JoinMapAlgorithmCore

/-!
# Join-Map Binary Trie, Exact Rational Gaussian Rank, and Adjacency Complexity for Burton (2012)

This module completes the algorithmic and boundary-control formalization of Section 3 of
Benjamin A. Burton, *"Complementary Vertices and Adjacency Testing in Polytopes"*
(*COCOON 2012*, LNCS 7434, pp. 507-518, `doi:10.1007/978-3-642-32241-9_43`; expanded
preprint `arXiv:1202.4045v2`, 2012) on top of `PNP.Burton12JoinMapAlgorithmCore`:

1. **Standard-Form Boundary Controls (`Section 1`):**
   - `burton12_e4_nonsimple_cor3_7_guard`: standard-form lifting of the non-simple triangular
     bipyramid (`StdPolytope 6 9`, empty implicit zero set), demonstrating that `joinMap = 1`
     on `{t, b}` without simplicity does NOT imply adjacency (blocking the converse of
     Corollary 3.7), while Corollary 3.8 detects non-simplicity at vertex degree `4 != 3`.
   - `burton12_p2_3_implicit_zero_set`: standard-form lifting of the unit `3`-cube (`StdPolytope 5 9`)
     with implicit-equality zero coordinates `Z(P) = {6, 7} != empty` and a strictly positive
     redundant slack coordinate, showing naive `Z(u) cap Z(v) = empty` finds `0` pairs whereas
     `Z(u) cap Z(v) = Z(P)` recovers all `4` complementary pairs cleanly.
2. **Join-Map Binary Trie (`Section 2`, Lemma 3.9):**
   - Computable binary prefix tree `JoinTrie` of height `n` storing only positive join-map leaves
     and populated internal nodes, with exact equivalence `trieLookup = joinMap`, node bound
     `<= (n + 1) * (V * (V - 1) / 2)`, build step bound `O(n V^2)`, and `<= n + 1` query time.
3. **Exact Rational Gaussian Elimination and Precomputation (`Section 3`, Theorem 3.1):**
   - Computable exact `Rat` column-elimination rank procedure `gaussElimCols` over the
     `(V - 1) x n` vertex-difference matrix (`O(n V)` space, `<= 4 * n^2 * V` arithmetic steps),
     proved equal to `affDim P.sys.poly`.
   - `precompAdjacency`, `queryAdjacency`, and `thm3_1_precomp_and_query` packaging Stages (i)-(iii)
     with exact `O(n^2 V + n V^2)` precomputation time, `O(n V^2)` space, and `O(n)` query time.
-/

set_option autoImplicit false

namespace PNP.Burton12

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore

/-! ## Section 1: Standard-Form Boundary Controls (`[Burton12-E4]` and `[Burton12-P2-3]`) -/

section StdFormControls

private theorem sum_fin9 (f : Fin 9 -> Rat) :
    Finset.univ.sum f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + f 8))))))) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8
  ring

private theorem forall_fin9 (P : Fin 9 -> Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) : forall i, P i := by
  intro i
  cases i with | mk k hk =>
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | 6 => exact h6
  | 7 => exact h7
  | 8 => exact h8
  | _ + 9 => omega

private def proj3 (y : Fin 9 -> Rat) : Fin 3 -> Rat :=
  fun j => y (Fin.mk j.1 (by omega))

private def proj3LM : RatLM (Fin 9 -> Rat) (Fin 3 -> Rat) where
  toFun := proj3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem proj3LM_apply (y : Fin 9 -> Rat) : proj3LM y = proj3 y := rfl

private theorem polyAffEquiv_fwd_inv {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {y : Fin n -> Rat} (hy : Membership.mem Q y) :
    e.fwd (e.inv y) = y :=
  e.right_inv y hy

private theorem polyAffEquiv_inv_fwd {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {x : Fin m -> Rat} (hx : Membership.mem P x) :
    e.inv (e.fwd x) = x :=
  e.left_inv x hx

private def e4Shift : Fin 3 -> Rat := vec3 1 1 2

/-- Standard-form equality system (`6` equations in `9` nonnegative variables) for the shifted
triangular bipyramid (`x + (1, 1, 2)` with `6` slack coordinates). -/
def e4StdSys : StdSys 6 9 where
  A := Matrix.of (fun k j =>
    if hj : j.1 < 3 then bipyramidSys.B k (Fin.mk j.1 hj)
    else if j.1 = k.1 + 3 then (1 : Rat) else 0)
  b := fun k => bipyramidSys.d k + dotProduct (bipyramidSys.B k) e4Shift

private theorem e4_mulVec_eval (y : Fin 9 -> Rat) (k : Fin 6) :
    (e4StdSys.A.mulVec y) k =
      (bipyramidSys.B.mulVec (proj3 y)) k + y (Fin.mk (k.1 + 3) (by omega)) := by
  change dotProduct (e4StdSys.A k) y =
    dotProduct (bipyramidSys.B k) (proj3 y) + y (Fin.mk (k.1 + 3) (by omega))
  simp only [dotProduct, sum_fin9, Fin.sum_univ_three, e4StdSys, Matrix.of_apply, proj3]
  revert k
  refine forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp; try ring)

/-- Exact feasibility characterization for `e4StdSys.poly`. -/
theorem e4_mem_iff (y : Fin 9 -> Rat) :
    Membership.mem e4StdSys.poly y <->
      (forall j : Fin 9, 0 <= y j) /\
      (forall k : Fin 6,
        y (Fin.mk (k.1 + 3) (by omega)) =
          bipyramidSys.d k - (bipyramidSys.B.mulVec (proj3 y - e4Shift)) k) := by
  rw [StdSys.mem_poly_iff]
  constructor
  . intro h
    refine And.intro h.2 (fun k => ?_)
    have hk := congrFun h.1 k
    rw [e4_mulVec_eval] at hk
    have hbk : e4StdSys.b k = bipyramidSys.d k + dotProduct (bipyramidSys.B k) e4Shift := rfl
    rw [hbk] at hk
    have hsub : (bipyramidSys.B.mulVec (proj3 y - e4Shift)) k =
        (bipyramidSys.B.mulVec (proj3 y)) k - dotProduct (bipyramidSys.B k) e4Shift := by
      change dotProduct (bipyramidSys.B k) (proj3 y - e4Shift) =
        dotProduct (bipyramidSys.B k) (proj3 y) - dotProduct (bipyramidSys.B k) e4Shift
      exact dotProduct_sub _ _ _
    linarith
  . intro h
    refine And.intro (funext fun k => ?_) h.1
    rw [e4_mulVec_eval]
    have hk := h.2 k
    have hsub : (bipyramidSys.B.mulVec (proj3 y - e4Shift)) k =
        (bipyramidSys.B.mulVec (proj3 y)) k - dotProduct (bipyramidSys.B k) e4Shift := by
      change dotProduct (bipyramidSys.B k) (proj3 y - e4Shift) =
        dotProduct (bipyramidSys.B k) (proj3 y) - dotProduct (bipyramidSys.B k) e4Shift
      exact dotProduct_sub _ _ _
    change (bipyramidSys.B.mulVec (proj3 y)) k + y (Fin.mk (k.1 + 3) (by omega)) =
      bipyramidSys.d k + dotProduct (bipyramidSys.B k) e4Shift
    linarith

private def e4Lift (x : Fin 3 -> Rat) : Fin 9 -> Rat := fun j =>
  if h : j.1 < 3 then x (Fin.mk j.1 h) + e4Shift (Fin.mk j.1 h)
  else bipyramidSys.d (Fin.mk (j.1 - 3) (by omega)) -
    (bipyramidSys.B.mulVec x) (Fin.mk (j.1 - 3) (by omega))

private theorem e4Lift_lower_pos {x : Fin 3 -> Rat} (hx : Membership.mem bipyramidSys.poly x) :
    1 <= e4Lift x 0 /\ 1 <= e4Lift x 1 /\ 1 <= e4Lift x 2 := by
  have hm := (bipyramid_mem_iff x).mp hx
  have hx0 : 0 <= x 0 := by linarith
  have hx1 : 0 <= x 1 := by linarith
  have hx2 : -1 <= x 2 := by linarith
  refine And.intro ?_ (And.intro ?_ ?_)
  . change 1 <= x 0 + 1; linarith
  . change 1 <= x 1 + 1; linarith
  . change 1 <= x 2 + 2; linarith

private def e4L : RatLM (Fin 3 -> Rat) (Fin 9 -> Rat) where
  toFun x j :=
    if h : j.1 < 3 then x (Fin.mk j.1 h)
    else -(bipyramidSys.B.mulVec x) (Fin.mk (j.1 - 3) (by omega))
  map_add' a b := by
    ext j; by_cases hj : j.1 < 3
    . simp [hj]
    . simp only [hj, dite_false, Pi.add_apply, Matrix.mulVec_add]; ring
  map_smul' c a := by
    ext j; by_cases hj : j.1 < 3
    . simp [hj]
    . simp only [hj, dite_false, RingHom.id_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec_smul]; ring

private def e4T0 : Fin 9 -> Rat := fun j =>
  if h : j.1 < 3 then e4Shift (Fin.mk j.1 h)
  else bipyramidSys.d (Fin.mk (j.1 - 3) (by omega))

private theorem e4L_add_t0 (x : Fin 3 -> Rat) : e4L x + e4T0 = e4Lift x := by
  ext j; by_cases hj : j.1 < 3
  . simp [e4L, e4T0, e4Lift, hj]
  . simp [e4L, e4T0, e4Lift, hj]; ring

private theorem proj3_e4Lift (x : Fin 3 -> Rat) : proj3 (e4Lift x) = x + e4Shift := by
  ext j; simp [proj3, e4Lift, j.isLt]

/-- Explicit affine equivalence between `bipyramidSys.poly` and `e4StdSys.poly`. -/
def e4Equiv : PolyAffEquiv bipyramidSys.poly e4StdSys.poly where
  L := e4L
  t0 := e4T0
  R := proj3LM
  s0 := -e4Shift
  fwd_mem := fun x hx => by
    rw [e4L_add_t0, e4_mem_iff]
    have hlow := e4Lift_lower_pos hx
    refine And.intro (forall_fin9 _ (by linarith) (by linarith) (by linarith) ?_ ?_ ?_ ?_ ?_ ?_) ?_
    . change 0 <= bipyramidSys.d 0 - (bipyramidSys.B.mulVec x) 0; linarith [hx.2 0]
    . change 0 <= bipyramidSys.d 1 - (bipyramidSys.B.mulVec x) 1; linarith [hx.2 1]
    . change 0 <= bipyramidSys.d 2 - (bipyramidSys.B.mulVec x) 2; linarith [hx.2 2]
    . change 0 <= bipyramidSys.d 3 - (bipyramidSys.B.mulVec x) 3; linarith [hx.2 3]
    . change 0 <= bipyramidSys.d 4 - (bipyramidSys.B.mulVec x) 4; linarith [hx.2 4]
    . change 0 <= bipyramidSys.d 5 - (bipyramidSys.B.mulVec x) 5; linarith [hx.2 5]
    . intro k
      rw [proj3_e4Lift]
      have hsub : x + e4Shift - e4Shift = x := by module
      rw [hsub]
      have hnot : Not ((k.1 + 3) < 3) := by omega
      simp [e4Lift, hnot]
  inv_mem := fun y hy => by
    have hm := (e4_mem_iff y).mp hy
    rw [proj3LM_apply, <- sub_eq_add_neg]
    refine And.intro (Subsingleton.elim _ _) (fun k => ?_)
    have h0 := hm.1 (Fin.mk (k.1 + 3) (by omega))
    rw [hm.2 k] at h0
    linarith
  left_inv := fun x _ => by
    rw [e4L_add_t0, proj3LM_apply, proj3_e4Lift]
    module
  right_inv := fun y hy => by
    have hm := (e4_mem_iff y).mp hy
    rw [proj3LM_apply, <- sub_eq_add_neg, e4L_add_t0]
    ext j
    by_cases hj : j.1 < 3
    . have hyj : proj3 y (Fin.mk j.1 hj) = y j := congrArg y (Fin.ext rfl)
      simp only [e4Lift, hj, dite_true, Pi.sub_apply]
      rw [hyj]; ring
    . have hj3 : j.1 - 3 < 6 := by omega
      let k : Fin 6 := Fin.mk (j.1 - 3) hj3
      have hjk : Fin.mk (k.1 + 3) (by omega) = j := Fin.ext (by dsimp [k]; omega)
      have hk := hm.2 k
      rw [hjk] at hk
      simp only [e4Lift, hj, dite_false]
      exact hk.symm

private theorem e4Equiv_fwd_eq (x : Fin 3 -> Rat) : e4Equiv.fwd x = e4Lift x :=
  e4L_add_t0 x

private theorem e4Equiv_inv_eq (y : Fin 9 -> Rat) : e4Equiv.inv y = proj3 y - e4Shift :=
  (sub_eq_add_neg (proj3 y) e4Shift).symm

/-- Nonempty bounded `StdPolytope 6 9` packaging the shifted triangular bipyramid. -/
def e4StdPolytope : StdPolytope 6 9 where
  sys := e4StdSys
  nonempty := Exists.intro (e4Equiv.fwd (vec3 1 1 0)) (e4Equiv.fwd_mem _ (by
    rw [bipyramid_mem_iff]; norm_num [vec3]))
  bounded := by
    have hb := bipyramid_props.2.2.2.1
    cases hb with | intro M hM =>
    refine Exists.intro (max (M + 2) (3 * M + 3)) (fun y hy => ?_)
    have hx := e4Equiv.inv_mem y hy
    have hxM : forall j : Fin 3, |e4Equiv.inv y j| <= M := hM _ hx
    have hinv : e4Equiv.inv y = proj3 y - e4Shift := e4Equiv_inv_eq y
    have h0 : |y 0 - 1| <= M := by simpa [hinv, e4Shift, vec3, proj3] using hxM 0
    have h1 : |y 1 - 1| <= M := by simpa [hinv, e4Shift, vec3, proj3] using hxM 1
    have h2 : |y 2 - 2| <= M := by simpa [hinv, e4Shift, vec3, proj3] using hxM 2
    have hy0 : |y 0| <= M + 2 := by
      have ha := abs_le.mp h0
      exact abs_le.mpr (And.intro (by linarith) (by linarith))
    have hy1 : |y 1| <= M + 2 := by
      have ha := abs_le.mp h1
      exact abs_le.mpr (And.intro (by linarith) (by linarith))
    have hy2 : |y 2| <= M + 2 := by
      have ha := abs_le.mp h2
      exact abs_le.mpr (And.intro (by linarith) (by linarith))
    have hm := (e4_mem_iff y).mp hy
    have hx0a := (abs_le.mp (hxM 0)).1; have hx0b := (abs_le.mp (hxM 0)).2
    have hx1a := (abs_le.mp (hxM 1)).1; have hx1b := (abs_le.mp (hxM 1)).2
    have hx2a := (abs_le.mp (hxM 2)).1; have hx2b := (abs_le.mp (hxM 2)).2
    have hbr : (bipyramidSys.B.mulVec (e4Equiv.inv y)) 0 = e4Equiv.inv y 2 - e4Equiv.inv y 1 /\
        (bipyramidSys.B.mulVec (e4Equiv.inv y)) 1 = e4Equiv.inv y 2 - e4Equiv.inv y 0 /\
        (bipyramidSys.B.mulVec (e4Equiv.inv y)) 2 = e4Equiv.inv y 0 + e4Equiv.inv y 1 + e4Equiv.inv y 2 /\
        (bipyramidSys.B.mulVec (e4Equiv.inv y)) 3 = -e4Equiv.inv y 2 - e4Equiv.inv y 1 /\
        (bipyramidSys.B.mulVec (e4Equiv.inv y)) 4 = -e4Equiv.inv y 2 - e4Equiv.inv y 0 /\
        (bipyramidSys.B.mulVec (e4Equiv.inv y)) 5 = e4Equiv.inv y 0 + e4Equiv.inv y 1 - e4Equiv.inv y 2 := by
      simp [bipyramidSys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3]
      refine And.intro (by ring) (And.intro (by ring) (And.intro (by ring)
        (And.intro (by ring) (by ring))))
    have hB : forall k : Fin 6, |y (Fin.mk (k.1 + 3) (by omega))| <= 3 * M + 3 := by
      refine forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_
      . have hk := hm.2 0; rw [<- hinv, hbr.1] at hk
        have hd0 : bipyramidSys.d 0 = 0 := rfl
        rw [hd0] at hk
        exact abs_le.mpr (And.intro (by linarith) (by linarith))
      . have hk := hm.2 1; rw [<- hinv, hbr.2.1] at hk
        have hd1 : bipyramidSys.d 1 = 0 := rfl
        rw [hd1] at hk
        exact abs_le.mpr (And.intro (by linarith) (by linarith))
      . have hk := hm.2 2; rw [<- hinv, hbr.2.2.1] at hk
        have hd2 : bipyramidSys.d 2 = 3 := rfl
        rw [hd2] at hk
        exact abs_le.mpr (And.intro (by linarith) (by linarith))
      . have hk := hm.2 3; rw [<- hinv, hbr.2.2.2.1] at hk
        have hd3 : bipyramidSys.d 3 = 0 := rfl
        rw [hd3] at hk
        exact abs_le.mpr (And.intro (by linarith) (by linarith))
      . have hk := hm.2 4; rw [<- hinv, hbr.2.2.2.2.1] at hk
        have hd4 : bipyramidSys.d 4 = 0 := rfl
        rw [hd4] at hk
        exact abs_le.mpr (And.intro (by linarith) (by linarith))
      . have hk := hm.2 5; rw [<- hinv, hbr.2.2.2.2.2] at hk
        have hd5 : bipyramidSys.d 5 = 3 := rfl
        rw [hd5] at hk
        exact abs_le.mpr (And.intro (by linarith) (by linarith))
    refine forall_fin9 _
      (le_trans hy0 (le_max_left _ _))
      (le_trans hy1 (le_max_left _ _))
      (le_trans hy2 (le_max_left _ _))
      (le_trans (hB 0) (le_max_right _ _))
      (le_trans (hB 1) (le_max_right _ _))
      (le_trans (hB 2) (le_max_right _ _))
      (le_trans (hB 3) (le_max_right _ _))
      (le_trans (hB 4) (le_max_right _ _))
      (le_trans (hB 5) (le_max_right _ _))

private theorem e4_xstar_pos :
    let xstar := e4Equiv.fwd (vec3 1 1 0)
    Membership.mem e4StdSys.poly xstar /\ forall j : Fin 9, 0 < xstar j := by
  have hxP : Membership.mem bipyramidSys.poly (vec3 1 1 0) := by
    rw [bipyramid_mem_iff]; norm_num [vec3]
  refine And.intro (e4Equiv.fwd_mem _ hxP) ?_
  rw [e4Equiv_fwd_eq]
  refine forall_fin9 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    norm_num [e4Lift, e4Shift, vec3, bipyramidSys, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private def e4Vert (i : Fin 5) : Fin 9 -> Rat := e4Equiv.fwd (bipyramidVerts i)

private def shift3 (k : Fin 6) : Fin 9 := Fin.mk (k.1 + 3) (by omega)

private theorem shift3_inj : Function.Injective shift3 := fun a b h =>
  Fin.ext (by have hv := congrArg Fin.val h; dsimp [shift3] at hv; omega)

private theorem e4_zeroSet_vert (i : Fin 5) :
    zeroSet ({e4Vert i} : Set (Fin 9 -> Rat)) =
      (bipyramidTable i).map (Function.Embedding.mk shift3 shift3_inj) := by
  classical
  have hbp := bipyramid_props
  have hvi : IsVertex bipyramidSys.poly (bipyramidVerts i) :=
    (hbp.2.2.2.2.2.2.1 _).mpr (Exists.intro i rfl)
  have hlow := e4Lift_lower_pos hvi.1
  have hfwd_eq : e4Vert i = e4Lift (bipyramidVerts i) := e4Equiv_fwd_eq (bipyramidVerts i)
  have htab : forall k : Fin 6, Membership.mem (bipyramidTable i) k <->
      (bipyramidSys.B.mulVec (bipyramidVerts i)) k = bipyramidSys.d k := fun k => by
    rw [<- hbp.2.2.2.2.2.2.2.1 i, mem_tightRows_iff]
  have hslack : forall k : Fin 6,
      e4Vert i (shift3 k) = bipyramidSys.d k - (bipyramidSys.B.mulVec (bipyramidVerts i)) k := by
    intro k
    rw [hfwd_eq]
    have hnot : Not ((shift3 k).1 < 3) := by dsimp [shift3]; omega
    simp only [e4Lift, hnot, dite_false]
    rfl
  ext j
  rw [mem_zeroSet_iff, Finset.mem_map]
  simp only [Set.mem_singleton_iff, forall_eq, Function.Embedding.coeFn_mk]
  revert j
  refine forall_fin9 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  . rw [hfwd_eq]
    refine Iff.intro (fun h0 => False.elim (by linarith [hlow.1])) (fun hex => ?_)
    cases hex with | intro k hk => exact False.elim (by have := congrArg Fin.val hk.2; dsimp [shift3] at this; omega)
  . rw [hfwd_eq]
    refine Iff.intro (fun h0 => False.elim (by linarith [hlow.2.1])) (fun hex => ?_)
    cases hex with | intro k hk => exact False.elim (by have := congrArg Fin.val hk.2; dsimp [shift3] at this; omega)
  . rw [hfwd_eq]
    refine Iff.intro (fun h0 => False.elim (by linarith [hlow.2.2])) (fun hex => ?_)
    cases hex with | intro k hk => exact False.elim (by have := congrArg Fin.val hk.2; dsimp [shift3] at this; omega)
  . change e4Vert i (shift3 0) = 0 <-> Exists fun k => Membership.mem (bipyramidTable i) k /\ shift3 k = shift3 0
    rw [hslack 0]
    exact Iff.intro (fun h0 => Exists.intro 0 (And.intro ((htab 0).mpr (by linarith)) rfl))
      (fun hex => by cases hex with | intro k hk =>
        rw [shift3_inj hk.2] at hk; linarith [(htab 0).mp hk.1])
  . change e4Vert i (shift3 1) = 0 <-> Exists fun k => Membership.mem (bipyramidTable i) k /\ shift3 k = shift3 1
    rw [hslack 1]
    exact Iff.intro (fun h0 => Exists.intro 1 (And.intro ((htab 1).mpr (by linarith)) rfl))
      (fun hex => by cases hex with | intro k hk =>
        rw [shift3_inj hk.2] at hk; linarith [(htab 1).mp hk.1])
  . change e4Vert i (shift3 2) = 0 <-> Exists fun k => Membership.mem (bipyramidTable i) k /\ shift3 k = shift3 2
    rw [hslack 2]
    exact Iff.intro (fun h0 => Exists.intro 2 (And.intro ((htab 2).mpr (by linarith)) rfl))
      (fun hex => by cases hex with | intro k hk =>
        rw [shift3_inj hk.2] at hk; linarith [(htab 2).mp hk.1])
  . change e4Vert i (shift3 3) = 0 <-> Exists fun k => Membership.mem (bipyramidTable i) k /\ shift3 k = shift3 3
    rw [hslack 3]
    exact Iff.intro (fun h0 => Exists.intro 3 (And.intro ((htab 3).mpr (by linarith)) rfl))
      (fun hex => by cases hex with | intro k hk =>
        rw [shift3_inj hk.2] at hk; linarith [(htab 3).mp hk.1])
  . change e4Vert i (shift3 4) = 0 <-> Exists fun k => Membership.mem (bipyramidTable i) k /\ shift3 k = shift3 4
    rw [hslack 4]
    exact Iff.intro (fun h0 => Exists.intro 4 (And.intro ((htab 4).mpr (by linarith)) rfl))
      (fun hex => by cases hex with | intro k hk =>
        rw [shift3_inj hk.2] at hk; linarith [(htab 4).mp hk.1])
  . change e4Vert i (shift3 5) = 0 <-> Exists fun k => Membership.mem (bipyramidTable i) k /\ shift3 k = shift3 5
    rw [hslack 5]
    exact Iff.intro (fun h0 => Exists.intro 5 (And.intro ((htab 5).mpr (by linarith)) rfl))
      (fun hex => by cases hex with | intro k hk =>
        rw [shift3_inj hk.2] at hk; linarith [(htab 5).mp hk.1])

private theorem bipyramid_pair_unique_dec :
    (forall i j : Fin 5, Disjoint (bipyramidTable i) (bipyramidTable j) <->
      (i = 3 /\ j = 4) \/ (i = 4 /\ j = 3)) /\
    (forall (i : Fin 5), i != 0 ->
      forall a b : Fin 5, a != b ->
        Inter.inter (bipyramidTable a) (bipyramidTable b) =
          Inter.inter (bipyramidTable 0) (bipyramidTable i) ->
        (a = 0 /\ b = i) \/ (a = i /\ b = 0)) := by
  decide

/-- Boundary `[Burton12-E4]`: standard-form lifting `e4StdPolytope : StdPolytope 6 9` of the
non-simple triangular bipyramid has empty implicit zero set `Z(P) = empty`, satisfies
`joinMap P (Z(t) cap Z(b)) = 1` on the non-adjacent complementary apexes `t, b` (refuting the
converse of Corollary 3.7 without simplicity), and fails the Corollary 3.8 vertex-degree check
at `v0` (`count = 4 != 3 = affDim P`). -/
theorem burton12_e4_nonsimple_cor3_7_guard :
    Exists fun P : StdPolytope 6 9 =>
      affDim P.sys.poly = 3 /\ Not (IsSimple P.sys.poly) /\
      zeroSet P.sys.poly = EmptyCollection.emptyCollection /\
      (Exists fun t : Fin 9 -> Rat => Exists fun b : Fin 9 -> Rat =>
        IsVertex P.sys.poly t /\ IsVertex P.sys.poly b /\ Not (t = b) /\
        Inter.inter (zeroSet {t}) (zeroSet {b}) = EmptyCollection.emptyCollection /\
        joinMap P (Inter.inter (zeroSet {t}) (zeroSet {b})) = 1 /\
        Not (IsAdjacent P.sys.poly t b)) /\
      (Exists fun v0 : Fin 9 -> Rat =>
        IsVertex P.sys.poly v0 /\
        let verts := (finite_vertices P.sys.toLinSys).choose
        letI : DecidablePred (fun w => Not (w = v0) /\
          joinMap P (Inter.inter (zeroSet {v0}) (zeroSet {w})) = 1) := Classical.decPred _
        (verts.filter (fun w => Not (w = v0) /\
          joinMap P (Inter.inter (zeroSet {v0}) (zeroSet {w})) = 1)).card = 4 /\
        Not ((verts.filter (fun w => Not (w = v0) /\
          joinMap P (Inter.inter (zeroSet {v0}) (zeroSet {w})) = 1)).card = affDim P.sys.poly)) := by
  classical
  have hbp := bipyramid_props
  have hdim : affDim e4StdPolytope.sys.poly = 3 := by
    change affDim e4StdSys.poly = 3
    rw [e4Equiv.isSimple_iff.2, hbp.2.1]
  have hnsimp : Not (IsSimple e4StdPolytope.sys.poly) := by
    change Not (IsSimple e4StdSys.poly)
    rw [e4Equiv.isSimple_iff.1]
    exact hbp.2.2.2.2.1
  have hzP : zeroSet e4StdPolytope.sys.poly = EmptyCollection.emptyCollection := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have h0 := (mem_zeroSet_iff.mp hj) _ e4_xstar_pos.1
    exact ne_of_gt (e4_xstar_pos.2 j) h0
  have hv_iff : forall v : Fin 9 -> Rat,
      IsVertex e4StdPolytope.sys.poly v <-> Exists fun i : Fin 5 => v = e4Vert i := by
    intro v
    constructor
    . intro hv
      have hvinv : IsVertex bipyramidSys.poly (e4Equiv.inv v) :=
        (e4Equiv.symm.isVertex_iff hv.1).mpr hv
      cases (hbp.2.2.2.2.2.2.1 _).mp hvinv with | intro i hi =>
      refine Exists.intro i ?_
      have h1 := congrArg e4Equiv.fwd hi
      rw [polyAffEquiv_fwd_inv e4Equiv hv.1] at h1
      exact h1
    . intro hex
      cases hex with | intro i hi =>
      have hvi : IsVertex bipyramidSys.poly (bipyramidVerts i) :=
        (hbp.2.2.2.2.2.2.1 _).mpr (Exists.intro i rfl)
      rw [hi]
      exact (e4Equiv.isVertex_iff hvi.1).mpr hvi
  have hinj : Function.Injective e4Vert := fun i j heq => by
    have hvi : IsVertex bipyramidSys.poly (bipyramidVerts i) :=
      (hbp.2.2.2.2.2.2.1 _).mpr (Exists.intro i rfl)
    have hvj : IsVertex bipyramidSys.poly (bipyramidVerts j) :=
      (hbp.2.2.2.2.2.2.1 _).mpr (Exists.intro j rfl)
    have h1 := congrArg e4Equiv.inv heq
    dsimp only [e4Vert] at h1
    rw [polyAffEquiv_inv_fwd e4Equiv hvi.1, polyAffEquiv_inv_fwd e4Equiv hvj.1] at h1
    exact hbp.2.2.2.2.2.1 h1
  have hv3 : IsVertex e4StdPolytope.sys.poly (e4Vert 3) := (hv_iff _).mpr (Exists.intro 3 rfl)
  have hv4 : IsVertex e4StdPolytope.sys.poly (e4Vert 4) := (hv_iff _).mpr (Exists.intro 4 rfl)
  have hne34 : Not (e4Vert 3 = e4Vert 4) := fun heq => by
    have h34 : (3 : Fin 5) = 4 := hinj heq; omega
  have hinter34 : Inter.inter (zeroSet {e4Vert 3}) (zeroSet {e4Vert 4}) =
      EmptyCollection.emptyCollection := by
    rw [e4_zeroSet_vert 3, e4_zeroSet_vert 4, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    have h1 := Finset.mem_inter.mp hj
    cases Finset.mem_map.mp h1.1 with | intro k1 hk1 =>
    cases Finset.mem_map.mp h1.2 with | intro k2 hk2 =>
    have hkeq : k1 = k2 := shift3_inj (hk1.2.trans hk2.2.symm)
    rw [hkeq] at hk1
    have hd := (bipyramid_pair_unique_dec.1 3 4).mpr (Or.inl (And.intro rfl rfl))
    exact Finset.disjoint_left.mp hd hk1.1 hk2.1
  have hj34 : joinMap e4StdPolytope (Inter.inter (zeroSet {e4Vert 3}) (zeroSet {e4Vert 4})) = 1 := by
    rw [hinter34, joinMap_eq_one_iff_unique_pair]
    refine Exists.intro (e4Vert 3) (Exists.intro (e4Vert 4)
      (And.intro hne34 (And.intro hv3 (And.intro hv4 (And.intro hinter34 (fun x y hxy hx hy hS => ?_))))))
    cases (hv_iff x).mp hx with | intro ix hix =>
    cases (hv_iff y).mp hy with | intro iy hiy =>
    have hdisj : Disjoint (bipyramidTable ix) (bipyramidTable iy) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have hm : Membership.mem (Inter.inter (zeroSet {x}) (zeroSet {y})) (shift3 k) := by
        rw [hix, hiy, e4_zeroSet_vert ix, e4_zeroSet_vert iy]
        exact Finset.mem_inter.mpr (And.intro
          (Finset.mem_map.mpr (Exists.intro k (And.intro hk1 rfl)))
          (Finset.mem_map.mpr (Exists.intro k (And.intro hk2 rfl))))
      rw [hS] at hm
      exact Finset.notMem_empty _ hm
    rcases (bipyramid_pair_unique_dec.1 ix iy).mp hdisj with hA | hB
    . exact Or.inl (And.intro (by rw [hix, hA.1]) (by rw [hiy, hA.2]))
    . exact Or.inr (And.intro (by rw [hix, hB.1]) (by rw [hiy, hB.2]))
  have hnadj34 : Not (IsAdjacent e4StdPolytope.sys.poly (e4Vert 3) (e4Vert 4)) := by
    have hv3b : IsVertex bipyramidSys.poly (bipyramidVerts 3) :=
      (hbp.2.2.2.2.2.2.1 _).mpr (Exists.intro 3 rfl)
    have hv4b : IsVertex bipyramidSys.poly (bipyramidVerts 4) :=
      (hbp.2.2.2.2.2.2.1 _).mpr (Exists.intro 4 rfl)
    change Not (IsAdjacent e4StdSys.poly (e4Equiv.fwd (bipyramidVerts 3))
      (e4Equiv.fwd (bipyramidVerts 4)))
    rw [e4Equiv.isAdjacent_iff hv3b.1 hv4b.1 bipyramidSys.poly_convex]
    exact hbp.2.2.2.2.2.2.2.2.2.1
  have hv0 : IsVertex e4StdPolytope.sys.poly (e4Vert 0) := (hv_iff _).mpr (Exists.intro 0 rfl)
  have hj0 : forall i : Fin 5, Not (i = 0) ->
      joinMap e4StdPolytope (Inter.inter (zeroSet {e4Vert 0}) (zeroSet {e4Vert i})) = 1 := by
    intro i hi0
    have hvi : IsVertex e4StdPolytope.sys.poly (e4Vert i) := (hv_iff _).mpr (Exists.intro i rfl)
    have hne0i : Not (e4Vert 0 = e4Vert i) := fun heq => hi0 (hinj heq).symm
    rw [joinMap_eq_one_iff_unique_pair]
    refine Exists.intro (e4Vert 0) (Exists.intro (e4Vert i)
      (And.intro hne0i (And.intro hv0 (And.intro hvi (And.intro rfl (fun x y hxy hx hy hS => ?_))))))
    cases (hv_iff x).mp hx with | intro ix hix =>
    cases (hv_iff y).mp hy with | intro iy hiy =>
    have hixy : Not (ix = iy) := fun heq => hxy (by rw [hix, hiy, heq])
    have hinter_eq : Inter.inter (bipyramidTable ix) (bipyramidTable iy) =
        Inter.inter (bipyramidTable 0) (bipyramidTable i) := by
      have hm1 : ((Inter.inter (bipyramidTable ix) (bipyramidTable iy)).map
          (Function.Embedding.mk shift3 shift3_inj)) =
          ((Inter.inter (bipyramidTable 0) (bipyramidTable i)).map
          (Function.Embedding.mk shift3 shift3_inj)) := by
        rw [Finset.map_inter, Finset.map_inter, <- e4_zeroSet_vert ix, <- e4_zeroSet_vert iy,
          <- e4_zeroSet_vert 0, <- e4_zeroSet_vert i, <- hix, <- hiy]
        exact hS
      ext k
      have hk_iff : forall s : Finset (Fin 6),
          Membership.mem (s.map (Function.Embedding.mk shift3 shift3_inj)) (shift3 k) <->
            Membership.mem s k := fun s => by
        rw [Finset.mem_map]
        exact Iff.intro (fun hex => by cases hex with | intro k' hk' =>
          rw [<- shift3_inj hk'.2]; exact hk'.1)
          (fun hk => Exists.intro k (And.intro hk rfl))
      have hm2 := congrArg (fun t => Membership.mem t (shift3 k)) hm1
      rw [hk_iff, hk_iff] at hm2
      exact iff_of_eq hm2
    have hbi := bipyramid_pair_unique_dec.2 i (bne_iff_ne.mpr hi0) ix iy (bne_iff_ne.mpr hixy) hinter_eq
    rcases hbi with hA | hB
    . exact Or.inl (And.intro (by rw [hix, hA.1]) (by rw [hiy, hA.2]))
    . exact Or.inr (And.intro (by rw [hix, hB.1]) (by rw [hiy, hB.2]))
  have hverts := (finite_vertices e4StdPolytope.sys.toLinSys).choose_spec
  let s0 := (finite_vertices e4StdPolytope.sys.toLinSys).choose.filter
    (fun w => Not (w = e4Vert 0) /\
      joinMap e4StdPolytope (Inter.inter (zeroSet {e4Vert 0}) (zeroSet {w})) = 1)
  have hs0_eq : s0 = ((Finset.univ.erase (0 : Fin 5)).image e4Vert) := by
    ext w
    simp only [s0, Finset.mem_filter, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    . intro hw
      cases (hv_iff w).mp ((hverts w).mp hw.1) with | intro i hi =>
      refine Exists.intro i (And.intro (fun hi0 => hw.2.1 (by rw [hi, hi0])) hi.symm)
    . intro hex
      cases hex with | intro i hi =>
      have hne : Not (w = e4Vert 0) := fun heq => hi.1 (hinj (hi.2.trans heq))
      exact And.intro ((hverts w).mpr ((hv_iff w).mpr (Exists.intro i hi.2.symm)))
        (And.intro hne (by rw [<- hi.2]; exact hj0 i hi.1))
  have hs0_card : s0.card = 4 := by
    rw [hs0_eq, Finset.card_image_of_injective _ hinj,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  refine Exists.intro e4StdPolytope (And.intro hdim (And.intro hnsimp (And.intro hzP
    (And.intro (Exists.intro (e4Vert 3) (Exists.intro (e4Vert 4)
      (And.intro hv3 (And.intro hv4 (And.intro hne34 (And.intro hinter34
        (And.intro hj34 hnadj34)))))))
      (Exists.intro (e4Vert 0) (And.intro hv0 ?_))))))
  dsimp only
  refine And.intro (by convert hs0_card) ?_
  rw [hdim]
  intro heq
  have h43 : (4 : Nat) = 3 := by
    rw [<- heq]
    convert hs0_card.symm
  exact absurd h43 (by decide)

/-- Standard-form equality system (`5` equations in `9` nonnegative variables) lifting the
`3`-cube `[0, 1]^3` with `2` implicit-equality zero coordinates (`y_6 + y_7 = 0`) and a
strictly positive redundant slack (`y_8 = y_0 + 1`). -/
def p23StdSys : StdSys 5 9 where
  A := Matrix.of (fun r j =>
    match r.1, j.1 with
    | 0, 0 => 1 | 0, 3 => 1 | 0, _ => 0
    | 1, 1 => 1 | 1, 4 => 1 | 1, _ => 0
    | 2, 2 => 1 | 2, 5 => 1 | 2, _ => 0
    | 3, 6 => 1 | 3, 7 => 1 | 3, _ => 0
    | _, 0 => -1 | _, 8 => 1 | _, _ => 0)
  b := fun r => match r.1 with | 3 => 0 | _ => 1

private theorem p23_mulVec_eval (y : Fin 9 -> Rat) :
    (p23StdSys.A.mulVec y) 0 = y 0 + y 3 /\
    (p23StdSys.A.mulVec y) 1 = y 1 + y 4 /\
    (p23StdSys.A.mulVec y) 2 = y 2 + y 5 /\
    (p23StdSys.A.mulVec y) 3 = y 6 + y 7 /\
    (p23StdSys.A.mulVec y) 4 = y 8 - y 0 := by
  simp [p23StdSys, Matrix.mulVec, dotProduct, sum_fin9]
  ring

/-- Exact feasibility characterization for `p23StdSys.poly`. -/
theorem p23_mem_iff (y : Fin 9 -> Rat) :
    Membership.mem p23StdSys.poly y <->
      Membership.mem cubeSys.poly (proj3 y) /\
      y 3 = 1 - y 0 /\ y 4 = 1 - y 1 /\ y 5 = 1 - y 2 /\
      y 6 = 0 /\ y 7 = 0 /\ y 8 = y 0 + 1 := by
  rw [StdSys.mem_poly_iff]
  have hr := p23_mulVec_eval y
  constructor
  . intro h
    have h0 := congrFun h.1 0; rw [hr.1] at h0
    have h1 := congrFun h.1 1; rw [hr.2.1] at h1
    have h2 := congrFun h.1 2; rw [hr.2.2.1] at h2
    have h3 := congrFun h.1 3; rw [hr.2.2.2.1] at h3
    have h4 := congrFun h.1 4; rw [hr.2.2.2.2] at h4
    have hy0 := h.2 0; have hy1 := h.2 1; have hy2 := h.2 2
    have hy3 := h.2 3; have hy4 := h.2 4; have hy5 := h.2 5
    have hy6 := h.2 6; have hy7 := h.2 7
    have hb0 : p23StdSys.b 0 = 1 := rfl
    have hb1 : p23StdSys.b 1 = 1 := rfl
    have hb2 : p23StdSys.b 2 = 1 := rfl
    have hb3 : p23StdSys.b 3 = 0 := rfl
    have hb4 : p23StdSys.b 4 = 1 := rfl
    rw [hb0] at h0; rw [hb1] at h1; rw [hb2] at h2; rw [hb3] at h3; rw [hb4] at h4
    have hc : Membership.mem cubeSys.poly (proj3 y) := (cube_mem_iff (proj3 y)).mpr (by
      change 0 <= y 0 /\ y 0 <= 1 /\ 0 <= y 1 /\ y 1 <= 1 /\ 0 <= y 2 /\ y 2 <= 1
      exact And.intro hy0 (And.intro (by linarith)
        (And.intro hy1 (And.intro (by linarith) (And.intro hy2 (by linarith))))))
    exact And.intro hc (And.intro (by linarith) (And.intro (by linarith)
      (And.intro (by linarith) (And.intro (by linarith) (And.intro (by linarith) (by linarith))))))
  . intro h
    have hc := (cube_mem_iff (proj3 y)).mp h.1
    change 0 <= y 0 /\ y 0 <= 1 /\ 0 <= y 1 /\ y 1 <= 1 /\ 0 <= y 2 /\ y 2 <= 1 at hc
    refine And.intro (funext (forall_fin5 _ ?_ ?_ ?_ ?_ ?_))
      (forall_fin9 _ hc.1 hc.2.2.1 hc.2.2.2.2.1
        (by linarith [h.2.1, hc.2.1]) (by linarith [h.2.2.1, hc.2.2.2.1])
        (by linarith [h.2.2.2.1, hc.2.2.2.2.2]) (by linarith [h.2.2.2.2.1])
        (by linarith [h.2.2.2.2.2.1]) (by linarith [h.2.2.2.2.2.2, hc.1]))
    . rw [hr.1]; change y 0 + y 3 = 1; linarith [h.2.1]
    . rw [hr.2.1]; change y 1 + y 4 = 1; linarith [h.2.2.1]
    . rw [hr.2.2.1]; change y 2 + y 5 = 1; linarith [h.2.2.2.1]
    . rw [hr.2.2.2.1]; change y 6 + y 7 = 0; linarith [h.2.2.2.2.1, h.2.2.2.2.2.1]
    . rw [hr.2.2.2.2]; change y 8 - y 0 = 1; linarith [h.2.2.2.2.2.2]

private def p23Lin (x : Fin 3 -> Rat) : Fin 9 -> Rat := fun j =>
  match j.1 with
  | 0 => x 0 | 1 => x 1 | 2 => x 2
  | 3 => -x 0 | 4 => -x 1 | 5 => -x 2
  | 6 => 0 | 7 => 0 | _ => x 0

private def p23L : RatLM (Fin 3 -> Rat) (Fin 9 -> Rat) where
  toFun := p23Lin
  map_add' a b := by
    ext j; revert j
    refine forall_fin9 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [p23Lin]; try ring)
  map_smul' c a := by
    ext j; revert j
    refine forall_fin9 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [p23Lin]; try ring)

private def p23Off : Fin 9 -> Rat := fun j =>
  match j.1 with | 3 => 1 | 4 => 1 | 5 => 1 | 8 => 1 | _ => 0

private theorem proj3_p23_add (x : Fin 3 -> Rat) : proj3 (p23Lin x + p23Off) = x := by
  ext j; revert j
  refine forall_fin3 _ ?_ ?_ ?_ <;> simp [proj3, p23Lin, p23Off]

/-- Explicit affine equivalence between `cubeSys.poly` and `p23StdSys.poly`. -/
def p23Equiv : PolyAffEquiv cubeSys.poly p23StdSys.poly where
  L := p23L
  t0 := p23Off
  R := proj3LM
  s0 := 0
  fwd_mem := fun x hx => by
    change Membership.mem p23StdSys.poly (p23Lin x + p23Off)
    rw [p23_mem_iff, proj3_p23_add]
    refine And.intro hx (And.intro ?_ (And.intro ?_ (And.intro ?_
      (And.intro ?_ (And.intro ?_ ?_))))) <;>
      simp [p23Lin, p23Off] <;> ring
  inv_mem := fun y hy => by
    change Membership.mem cubeSys.poly (proj3 y + 0)
    rw [add_zero]
    exact ((p23_mem_iff y).mp hy).1
  left_inv := fun x _ => by
    change proj3 (p23Lin x + p23Off) + 0 = x
    rw [add_zero, proj3_p23_add]
  right_inv := fun y hy => by
    have hm := (p23_mem_iff y).mp hy
    change p23Lin (proj3 y + 0) + p23Off = y
    rw [add_zero]
    ext j; revert j
    refine forall_fin9 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    . change y 0 + 0 = y 0; ring
    . change y 1 + 0 = y 1; ring
    . change y 2 + 0 = y 2; ring
    . change -y 0 + 1 = y 3; linarith [hm.2.1]
    . change -y 1 + 1 = y 4; linarith [hm.2.2.1]
    . change -y 2 + 1 = y 5; linarith [hm.2.2.2.1]
    . change (0 : Rat) + 0 = y 6; linarith [hm.2.2.2.2.1]
    . change (0 : Rat) + 0 = y 7; linarith [hm.2.2.2.2.2.1]
    . change y 0 + 1 = y 8; linarith [hm.2.2.2.2.2.2]

private theorem p23Equiv_fwd_eq (x : Fin 3 -> Rat) : p23Equiv.fwd x = p23Lin x + p23Off := rfl

private theorem p23Equiv_inv_eq (y : Fin 9 -> Rat) : p23Equiv.inv y = proj3 y :=
  add_zero (proj3 y)

/-- Nonempty bounded `StdPolytope 5 9` packaging the `[Burton12-P2-3]` lifted `3`-cube. -/
def p23StdPolytope : StdPolytope 5 9 where
  sys := p23StdSys
  nonempty := Exists.intro (p23Equiv.fwd (vec3 (1 / 2) (1 / 2) (1 / 2)))
    (p23Equiv.fwd_mem _ (by rw [cube_mem_iff]; norm_num [vec3]))
  bounded := Exists.intro 2 (fun y hy => by
    have hm := (p23_mem_iff y).mp hy
    have hc := (cube_mem_iff (proj3 y)).mp hm.1
    change 0 <= y 0 /\ y 0 <= 1 /\ 0 <= y 1 /\ y 1 <= 1 /\ 0 <= y 2 /\ y 2 <= 1 at hc
    exact forall_fin9 _
      (abs_le.mpr (And.intro (by linarith) (by linarith)))
      (abs_le.mpr (And.intro (by linarith) (by linarith)))
      (abs_le.mpr (And.intro (by linarith) (by linarith)))
      (abs_le.mpr (And.intro (by linarith [hm.2.1]) (by linarith [hm.2.1])))
      (abs_le.mpr (And.intro (by linarith [hm.2.2.1]) (by linarith [hm.2.2.1])))
      (abs_le.mpr (And.intro (by linarith [hm.2.2.2.1]) (by linarith [hm.2.2.2.1])))
      (abs_le.mpr (And.intro (by linarith [hm.2.2.2.2.1]) (by linarith [hm.2.2.2.2.1])))
      (abs_le.mpr (And.intro (by linarith [hm.2.2.2.2.2.1]) (by linarith [hm.2.2.2.2.2.1])))
      (abs_le.mpr (And.intro (by linarith [hm.2.2.2.2.2.2]) (by linarith [hm.2.2.2.2.2.2]))))

private def p23Vert (i : Fin 8) : Fin 9 -> Rat := p23Equiv.fwd (cubeVerts i)

private def p23Coord (k : Fin 6) : Fin 9 :=
  match k.1 with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 4 | 4 => 2 | _ => 5

private theorem p23Coord_inj : Function.Injective p23Coord := by decide

private theorem p23_zeroSet_vert (i : Fin 8) :
    zeroSet ({p23Vert i} : Set (Fin 9 -> Rat)) =
      insert 6 (insert 7 ((cubeTable i).map (Function.Embedding.mk p23Coord p23Coord_inj))) := by
  classical
  have hcp := cube_props
  have hvi : IsVertex cubeSys.poly (cubeVerts i) :=
    (hcp.2.2.2.2.2.2.1 _).mpr (Exists.intro i rfl)
  have hmem := (p23_mem_iff (p23Vert i)).mp (p23Equiv.fwd_mem _ hvi.1)
  have hp : proj3 (p23Vert i) = cubeVerts i := by
    rw [<- p23Equiv_inv_eq]
    exact polyAffEquiv_inv_fwd p23Equiv hvi.1
  have htab : forall k : Fin 6, Membership.mem (cubeTable i) k <->
      (cubeSys.B.mulVec (cubeVerts i)) k = cubeSys.d k := fun k => by
    rw [<- hcp.2.2.2.2.2.2.2.1 i, mem_tightRows_iff]
  ext j
  rw [mem_zeroSet_iff, Finset.mem_insert, Finset.mem_insert, Finset.mem_map]
  simp only [Set.mem_singleton_iff, forall_eq, Function.Embedding.coeFn_mk]
  revert j
  refine forall_fin9 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  . have h0 := htab 0
    have hr : (cubeSys.B.mulVec (cubeVerts i)) 0 = -(cubeVerts i 0) := by
      simp [cubeSys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3]
    have hd : cubeSys.d 0 = 0 := rfl
    have hv0 : p23Vert i 0 = cubeVerts i 0 := congrFun hp 0
    constructor
    . intro hz
      refine Or.inr (Or.inr (Exists.intro 0 (And.intro (h0.mpr ?_) rfl)))
      rw [hr, hd]; linarith
    . rintro (h | h | hex)
      . exact False.elim (by omega)
      . exact False.elim (by omega)
      . cases hex with | intro k hk =>
        have hk0 : k = 0 := p23Coord_inj hk.2
        rw [hk0] at hk
        have hkm := h0.mp hk.1
        rw [hr, hd] at hkm
        linarith
  . have h2 := htab 2
    have hr : (cubeSys.B.mulVec (cubeVerts i)) 2 = -(cubeVerts i 1) := by
      simp [cubeSys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3]
    have hd : cubeSys.d 2 = 0 := rfl
    have hv1 : p23Vert i 1 = cubeVerts i 1 := congrFun hp 1
    constructor
    . intro hz
      refine Or.inr (Or.inr (Exists.intro 2 (And.intro (h2.mpr ?_) rfl)))
      rw [hr, hd]; linarith
    . rintro (h | h | hex)
      . exact False.elim (by omega)
      . exact False.elim (by omega)
      . cases hex with | intro k hk =>
        have hk2 : k = 2 := p23Coord_inj hk.2
        rw [hk2] at hk
        have hkm := h2.mp hk.1
        rw [hr, hd] at hkm
        linarith
  . have h4 := htab 4
    have hr : (cubeSys.B.mulVec (cubeVerts i)) 4 = -(cubeVerts i 2) := by
      simp [cubeSys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3]
    have hd : cubeSys.d 4 = 0 := rfl
    have hv2 : p23Vert i 2 = cubeVerts i 2 := congrFun hp 2
    constructor
    . intro hz
      refine Or.inr (Or.inr (Exists.intro 4 (And.intro (h4.mpr ?_) rfl)))
      rw [hr, hd]; linarith
    . rintro (h | h | hex)
      . exact False.elim (by omega)
      . exact False.elim (by omega)
      . cases hex with | intro k hk =>
        have hk4 : k = 4 := p23Coord_inj hk.2
        rw [hk4] at hk
        have hkm := h4.mp hk.1
        rw [hr, hd] at hkm
        linarith
  . have h1 := htab 1
    have hr : (cubeSys.B.mulVec (cubeVerts i)) 1 = cubeVerts i 0 := by
      simp [cubeSys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3]
    have hd : cubeSys.d 1 = 1 := rfl
    have hv0 : p23Vert i 0 = cubeVerts i 0 := congrFun hp 0
    constructor
    . intro hz
      refine Or.inr (Or.inr (Exists.intro 1 (And.intro (h1.mpr ?_) rfl)))
      rw [hr, hd]; linarith [hmem.2.1]
    . rintro (h | h | hex)
      . exact False.elim (by omega)
      . exact False.elim (by omega)
      . cases hex with | intro k hk =>
        have hk1 : k = 1 := p23Coord_inj hk.2
        rw [hk1] at hk
        have hkm := h1.mp hk.1
        rw [hr, hd] at hkm
        linarith [hmem.2.1]
  . have h3 := htab 3
    have hr : (cubeSys.B.mulVec (cubeVerts i)) 3 = cubeVerts i 1 := by
      simp [cubeSys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3]
    have hd : cubeSys.d 3 = 1 := rfl
    have hv1 : p23Vert i 1 = cubeVerts i 1 := congrFun hp 1
    constructor
    . intro hz
      refine Or.inr (Or.inr (Exists.intro 3 (And.intro (h3.mpr ?_) rfl)))
      rw [hr, hd]; linarith [hmem.2.2.1]
    . rintro (h | h | hex)
      . exact False.elim (by omega)
      . exact False.elim (by omega)
      . cases hex with | intro k hk =>
        have hk3 : k = 3 := p23Coord_inj hk.2
        rw [hk3] at hk
        have hkm := h3.mp hk.1
        rw [hr, hd] at hkm
        linarith [hmem.2.2.1]
  . have h5 := htab 5
    have hr : (cubeSys.B.mulVec (cubeVerts i)) 5 = cubeVerts i 2 := by
      simp [cubeSys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3]
    have hd : cubeSys.d 5 = 1 := rfl
    have hv2 : p23Vert i 2 = cubeVerts i 2 := congrFun hp 2
    constructor
    . intro hz
      refine Or.inr (Or.inr (Exists.intro 5 (And.intro (h5.mpr ?_) rfl)))
      rw [hr, hd]; linarith [hmem.2.2.2.1]
    . rintro (h | h | hex)
      . exact False.elim (by omega)
      . exact False.elim (by omega)
      . cases hex with | intro k hk =>
        have hk5 : k = 5 := p23Coord_inj hk.2
        rw [hk5] at hk
        have hkm := h5.mp hk.1
        rw [hr, hd] at hkm
        linarith [hmem.2.2.2.1]
  . simp [hmem.2.2.2.2.1]
  . simp [hmem.2.2.2.2.2.1]
  . have hc := (cube_mem_iff (proj3 (p23Vert i))).mp hmem.1
    change 0 <= p23Vert i 0 /\ _ at hc
    constructor
    . intro h8; exfalso; linarith [hmem.2.2.2.2.2.2, hc.1]
    . rintro (h | h | hex)
      . exact False.elim (by omega)
      . exact False.elim (by omega)
      . cases hex with | intro k hk =>
        exfalso; revert k hk
        exact forall_fin6 _ (fun h => by simp [p23Coord] at h) (fun h => by simp [p23Coord] at h)
          (fun h => by simp [p23Coord] at h) (fun h => by simp [p23Coord] at h)
          (fun h => by simp [p23Coord] at h) (fun h => by simp [p23Coord] at h)

/-- Witness `[Burton12-P2-3]`: standard-form lifting `p23StdPolytope : StdPolytope 5 9` of the
simple `3`-cube with implicit-equality zero set `Z(P) = {6, 7} != empty`, showing that
`Z(u) cap Z(v) = Z(P)` recovers all `4` complementary vertex pairs via `zeroSet_join_eq_poly_iff`
whereas naive `Z(u) cap Z(v) = empty` finds `0` pairs, and Corollaries 3.7 and 3.8 hold. -/
theorem burton12_p2_3_implicit_zero_set :
    Exists fun P : StdPolytope 5 9 =>
      affDim P.sys.poly = 3 /\ IsSimple P.sys.poly /\
      zeroSet P.sys.poly = ({6, 7} : Finset (Fin 9)) /\
      Not (zeroSet P.sys.poly = EmptyCollection.emptyCollection) /\
      (forall pairs : Finset (Finset (Fin 9 -> Rat)),
        (forall s : Finset (Fin 9 -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 9 -> Rat)) /\
            IsVertex P.sys.poly u /\ IsVertex P.sys.poly v /\
            Inter.inter (zeroSet {u}) (zeroSet {v}) = zeroSet P.sys.poly) ->
        pairs.card = 4) /\
      (forall naivePairs : Finset (Finset (Fin 9 -> Rat)),
        (forall s : Finset (Fin 9 -> Rat), Membership.mem naivePairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 9 -> Rat)) /\
            IsVertex P.sys.poly u /\ IsVertex P.sys.poly v /\
            Inter.inter (zeroSet {u}) (zeroSet {v}) = EmptyCollection.emptyCollection) ->
        naivePairs.card = 0) /\
      (forall u v : Fin 9 -> Rat, IsVertex P.sys.poly u -> IsVertex P.sys.poly v ->
        (IsAdjacent P.sys.poly u v <->
          Not (u = v) /\ joinMap P (Inter.inter (zeroSet {u}) (zeroSet {v})) = 1)) := by
  classical
  have hcp := cube_props
  have hdim : affDim p23StdPolytope.sys.poly = 3 := by
    change affDim p23StdSys.poly = 3
    rw [p23Equiv.isSimple_iff.2, hcp.2.1]
  have hsimp : IsSimple p23StdPolytope.sys.poly := by
    change IsSimple p23StdSys.poly
    rw [p23Equiv.isSimple_iff.1]
    exact hcp.2.2.2.2.1
  have hzP : zeroSet p23StdPolytope.sys.poly = ({6, 7} : Finset (Fin 9)) := by
    let ystar := p23Equiv.fwd (vec3 (1 / 2) (1 / 2) (1 / 2))
    have hys_in : Membership.mem p23StdPolytope.sys.poly ystar :=
      p23Equiv.fwd_mem _ (by rw [cube_mem_iff]; norm_num [vec3])
    have hys_pos : 0 < ystar 0 /\ 0 < ystar 1 /\ 0 < ystar 2 /\ 0 < ystar 3 /\
        0 < ystar 4 /\ 0 < ystar 5 /\ 0 < ystar 8 := by
      dsimp only [ystar]
      rw [p23Equiv_fwd_eq]
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
        (And.intro ?_ (And.intro ?_ ?_))))) <;>
        norm_num [p23Lin, p23Off, vec3]
    ext j
    rw [mem_zeroSet_iff, Finset.mem_insert, Finset.mem_singleton]
    revert j
    refine forall_fin9 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    . constructor
      . intro h; exfalso; linarith [h ystar hys_in, hys_pos.1]
      . rintro (h | h) <;> exact False.elim (by omega)
    . constructor
      . intro h; exfalso; linarith [h ystar hys_in, hys_pos.2.1]
      . rintro (h | h) <;> exact False.elim (by omega)
    . constructor
      . intro h; exfalso; linarith [h ystar hys_in, hys_pos.2.2.1]
      . rintro (h | h) <;> exact False.elim (by omega)
    . constructor
      . intro h; exfalso; linarith [h ystar hys_in, hys_pos.2.2.2.1]
      . rintro (h | h) <;> exact False.elim (by omega)
    . constructor
      . intro h; exfalso; linarith [h ystar hys_in, hys_pos.2.2.2.2.1]
      . rintro (h | h) <;> exact False.elim (by omega)
    . constructor
      . intro h; exfalso; linarith [h ystar hys_in, hys_pos.2.2.2.2.2.1]
      . rintro (h | h) <;> exact False.elim (by omega)
    . constructor
      . intro _; exact Or.inl rfl
      . intro _ y hy; exact ((p23_mem_iff y).mp hy).2.2.2.2.1
    . constructor
      . intro _; exact Or.inr rfl
      . intro _ y hy; exact ((p23_mem_iff y).mp hy).2.2.2.2.2.1
    . constructor
      . intro h; exfalso; linarith [h ystar hys_in, hys_pos.2.2.2.2.2.2]
      . rintro (h | h) <;> exact False.elim (by omega)
  have hzP_ne : Not (zeroSet p23StdPolytope.sys.poly = EmptyCollection.emptyCollection) := by
    rw [hzP]; intro heq
    have hm : Membership.mem (EmptyCollection.emptyCollection : Finset (Fin 9)) 6 := by
      rw [<- heq]; exact Finset.mem_insert_self _ _
    exact Finset.notMem_empty _ hm
  have hv_iff : forall v : Fin 9 -> Rat,
      IsVertex p23StdPolytope.sys.poly v <-> Exists fun i : Fin 8 => v = p23Vert i := by
    intro v; constructor
    . intro hv
      have hvinv : IsVertex cubeSys.poly (p23Equiv.inv v) :=
        (p23Equiv.symm.isVertex_iff hv.1).mpr hv
      cases (hcp.2.2.2.2.2.2.1 _).mp hvinv with | intro i hi =>
      refine Exists.intro i ?_
      have h1 := congrArg p23Equiv.fwd hi
      rw [polyAffEquiv_fwd_inv p23Equiv hv.1] at h1
      exact h1
    . intro hex; cases hex with | intro i hi =>
      have hvi : IsVertex cubeSys.poly (cubeVerts i) :=
        (hcp.2.2.2.2.2.2.1 _).mpr (Exists.intro i rfl)
      rw [hi]; exact (p23Equiv.isVertex_iff hvi.1).mpr hvi
  refine Exists.intro p23StdPolytope (And.intro hdim (And.intro hsimp (And.intro hzP
    (And.intro hzP_ne (And.intro ?_ (And.intro ?_ ?_))))))
  . intro pairs hpairs
    let cPairs := ((finite_vertices cubeSys).choose.powersetCard 2).filter
      (fun s : Finset (Fin 3 -> Rat) =>
        Exists fun u => Exists fun v =>
          Not (u = v) /\ s = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary cubeSys.poly u v)
    have hc_spec : forall s : Finset (Fin 3 -> Rat), Membership.mem cPairs s <->
        s.card = 2 /\ Exists fun u => Exists fun v =>
          Not (u = v) /\ s = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary cubeSys.poly u v := by
      intro s
      simp only [cPairs, Finset.mem_filter, Finset.mem_powersetCard]
      have hvc := (finite_vertices cubeSys).choose_spec
      constructor
      . intro h; exact And.intro h.1.2 h.2
      . intro h
        refine And.intro (And.intro (fun w hw => ?_) h.1) h.2
        cases h.2 with | intro u hu => cases hu with | intro v hv =>
        rw [hv.2.1] at hw
        rcases Finset.mem_insert.mp hw with rfl | hws
        . exact (hvc _).mpr hv.2.2.1
        . rw [Finset.mem_singleton.mp hws]; exact (hvc _).mpr hv.2.2.2.1
    have hc4 : cPairs.card = 4 := (hcp.2.2.2.2.2.2.2.2 cPairs hc_spec).1
    have hbij : pairs.card = cPairs.card := by
      refine Finset.card_bij (fun s _ => s.image p23Equiv.inv) (fun s hs => ?_)
        (fun s1 hs1 s2 hs2 heq => ?_) (fun t ht => ?_)
      . have hs' := (hpairs s).mp hs
        cases hs'.2 with | intro u hu => cases hu with | intro v hv =>
        have hjoin : faceJoin p23StdPolytope.sys.poly {u} {v} = p23StdPolytope.sys.poly :=
          (zeroSet_join_eq_poly_iff p23StdPolytope hv.2.2.1 hv.2.2.2.1).mpr hv.2.2.2.2
        have hcompP : Complementary p23StdPolytope.sys.poly u v :=
          (lem3_2_complementary_iff_faceJoin_eq_poly p23StdPolytope.sys.isRationalPolyhedron
            p23StdPolytope.bounded hv.2.2.1 hv.2.2.2.1 hv.1).mpr hjoin
        have hcompC : Complementary cubeSys.poly (p23Equiv.inv u) (p23Equiv.inv v) :=
          (p23Equiv.symm.complementary_iff hv.2.2.1.1 hv.2.2.2.1.1).mpr hcompP
        have hne_inv : Not (p23Equiv.inv u = p23Equiv.inv v) := fun heq =>
          hv.1 (by have h := congrArg p23Equiv.fwd heq
                   rwa [polyAffEquiv_fwd_inv p23Equiv hv.2.2.1.1,
                     polyAffEquiv_fwd_inv p23Equiv hv.2.2.2.1.1] at h)
        have him : s.image p23Equiv.inv = ({p23Equiv.inv u, p23Equiv.inv v} : Finset (Fin 3 -> Rat)) := by
          rw [hv.2.1, Finset.image_insert, Finset.image_singleton]
        exact (hc_spec _).mpr (And.intro (by rw [him]; exact Finset.card_pair hne_inv)
          (Exists.intro _ (Exists.intro _ (And.intro hne_inv (And.intro him hcompC)))))
      . have hs1' := (hpairs s1).mp hs1
        have hs2' := (hpairs s2).mp hs2
        have hin1 : forall z, Membership.mem s1 z -> Membership.mem p23StdSys.poly z := fun z hz => by
          cases hs1'.2 with | intro u hu => cases hu with | intro v hv =>
          rw [hv.2.1] at hz
          rcases Finset.mem_insert.mp hz with rfl | hzs
          . exact hv.2.2.1.1
          . rw [Finset.mem_singleton.mp hzs]; exact hv.2.2.2.1.1
        have hin2 : forall z, Membership.mem s2 z -> Membership.mem p23StdSys.poly z := fun z hz => by
          cases hs2'.2 with | intro u hu => cases hu with | intro v hv =>
          rw [hv.2.1] at hz
          rcases Finset.mem_insert.mp hz with rfl | hzs
          . exact hv.2.2.1.1
          . rw [Finset.mem_singleton.mp hzs]; exact hv.2.2.2.1.1
        have him := congrArg (Finset.image p23Equiv.fwd) heq
        rw [Finset.image_image, Finset.image_image] at him
        have hs1_eq : s1.image (Function.comp p23Equiv.fwd p23Equiv.inv) = s1 := by
          ext z; simp only [Finset.mem_image, Function.comp_apply]
          exact Iff.intro (fun hex => by
              cases hex with | intro w hw =>
              rw [<- hw.2, polyAffEquiv_fwd_inv p23Equiv (hin1 w hw.1)]; exact hw.1)
            (fun hz => Exists.intro z (And.intro hz (polyAffEquiv_fwd_inv p23Equiv (hin1 z hz))))
        have hs2_eq : s2.image (Function.comp p23Equiv.fwd p23Equiv.inv) = s2 := by
          ext z; simp only [Finset.mem_image, Function.comp_apply]
          exact Iff.intro (fun hex => by
              cases hex with | intro w hw =>
              rw [<- hw.2, polyAffEquiv_fwd_inv p23Equiv (hin2 w hw.1)]; exact hw.1)
            (fun hz => Exists.intro z (And.intro hz (polyAffEquiv_fwd_inv p23Equiv (hin2 z hz))))
        rwa [hs1_eq, hs2_eq] at him
      . have ht' := (hc_spec t).mp ht
        cases ht'.2 with | intro u hu => cases hu with | intro v hv =>
        have hcompP : Complementary p23StdPolytope.sys.poly (p23Equiv.fwd u) (p23Equiv.fwd v) :=
          (p23Equiv.complementary_iff hv.2.2.1.1 hv.2.2.2.1.1).mpr hv.2.2
        have hne_f : Not (p23Equiv.fwd u = p23Equiv.fwd v) := fun heq =>
          hv.1 (p23Equiv.fwd_injOn hv.2.2.1.1 hv.2.2.2.1.1 heq)
        have hjoin : faceJoin p23StdPolytope.sys.poly {p23Equiv.fwd u} {p23Equiv.fwd v} =
            p23StdPolytope.sys.poly :=
          (lem3_2_complementary_iff_faceJoin_eq_poly p23StdPolytope.sys.isRationalPolyhedron
            p23StdPolytope.bounded hcompP.1 hcompP.2.1 hne_f).mp hcompP
        have hz_eq := (zeroSet_join_eq_poly_iff p23StdPolytope hcompP.1 hcompP.2.1).mp hjoin
        let s : Finset (Fin 9 -> Rat) := {p23Equiv.fwd u, p23Equiv.fwd v}
        have hs_mem : Membership.mem pairs s := (hpairs s).mpr (And.intro (Finset.card_pair hne_f)
          (Exists.intro _ (Exists.intro _ (And.intro hne_f (And.intro rfl
            (And.intro hcompP.1 (And.intro hcompP.2.1 hz_eq)))))))
        refine Exists.intro s (Exists.intro hs_mem ?_)
        rw [Finset.image_insert, Finset.image_singleton,
          polyAffEquiv_inv_fwd p23Equiv hv.2.2.1.1,
          polyAffEquiv_inv_fwd p23Equiv hv.2.2.2.1.1, <- hv.2.1]
    exact hbij.trans hc4
  . intro naivePairs hnp
    have hemp : naivePairs = EmptyCollection.emptyCollection := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro s hs
      cases ((hnp s).mp hs).2 with | intro u hu => cases hu with | intro v hv =>
      cases (hv_iff u).mp hv.2.2.1 with | intro iu hiu =>
      cases (hv_iff v).mp hv.2.2.2.1 with | intro iv hiv =>
      have hm6 : Membership.mem (Inter.inter (zeroSet {u}) (zeroSet {v})) 6 := by
        rw [hiu, hiv, p23_zeroSet_vert iu, p23_zeroSet_vert iv]
        exact Finset.mem_inter.mpr (And.intro (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _))
      rw [hv.2.2.2.2] at hm6
      exact Finset.notMem_empty 6 hm6
    rw [hemp, Finset.card_empty]
  . intro u v hu hv
    have hc := cor3_7_adj_joinMap p23StdPolytope hu hv
    exact Iff.intro hc.1 (fun h => hc.2 hsimp h.1 h.2)

end StdFormControls

/-! ## Section 2: Binary Prefix Trie for the Join Map (Lemma 3.9) -/

section JoinTrieAndLemma39

/-- Binary prefix trie of depth `n` storing positive join-map counts `J_P(S) >= 1`, omitting
empty subtrees and zero-count leaves. -/
inductive JoinTrie : Type where
  | empty : JoinTrie
  | leaf : Nat -> JoinTrie
  | node : JoinTrie -> JoinTrie -> JoinTrie
  deriving DecidableEq, Repr

/-- Number of allocated nodes in a `JoinTrie` (`0` for `empty`). -/
def JoinTrie.nodes : JoinTrie -> Nat
  | .empty => 0
  | .leaf _ => 1
  | .node l r => 1 + l.nodes + r.nodes

/-- Look up the stored multiplicity for a `Bool` coordinate mask key in a `JoinTrie`. -/
def JoinTrie.lookup : JoinTrie -> List Bool -> Nat
  | .empty, _ => 0
  | .leaf c, [] => c
  | .leaf _, _ :: _ => 0
  | .node _ _, [] => 0
  | .node l _, false :: ks => l.lookup ks
  | .node _ r, true :: ks => r.lookup ks

/-- Unit-step counter for `JoinTrie.lookup`. -/
def JoinTrie.lookupSteps : JoinTrie -> List Bool -> Nat
  | .empty, _ => 1
  | .leaf _, _ => 1
  | .node _ _, [] => 1
  | .node l _, false :: ks => 1 + l.lookupSteps ks
  | .node _ r, true :: ks => 1 + r.lookupSteps ks

/-- `JoinTrie.lookupSteps t k <= k.length + 1` unconditionally (`O(n)` query time). -/
theorem JoinTrie.lookupSteps_le (t : JoinTrie) (k : List Bool) :
    t.lookupSteps k <= k.length + 1 := by
  induction t generalizing k with
  | empty => simp [JoinTrie.lookupSteps]
  | leaf c => simp [JoinTrie.lookupSteps]
  | node l r ihl ihr =>
    cases k with
    | nil => simp [JoinTrie.lookupSteps]
    | cons b ks =>
      cases b with
      | false =>
        simp only [JoinTrie.lookupSteps, List.length_cons]
        have h := ihl ks
        omega
      | true =>
        simp only [JoinTrie.lookupSteps, List.length_cons]
        have h := ihr ks
        omega

/-- Insert or increment the count for key `k` in a `JoinTrie`. -/
def JoinTrie.inc : JoinTrie -> List Bool -> JoinTrie
  | .empty, [] => .leaf 1
  | .leaf c, [] => .leaf (c + 1)
  | .node l r, [] => .node l r
  | .empty, false :: ks => .node (JoinTrie.inc .empty ks) .empty
  | .empty, true :: ks => .node .empty (JoinTrie.inc .empty ks)
  | .node l r, false :: ks => .node (l.inc ks) r
  | .node l r, true :: ks => .node l (r.inc ks)
  | .leaf c, _ :: _ => .leaf c

/-- Unit-step counter for `JoinTrie.inc`. -/
def JoinTrie.incSteps : JoinTrie -> List Bool -> Nat
  | .empty, [] => 1
  | .leaf _, [] => 1
  | .node _ _, [] => 1
  | .empty, _ :: ks => 1 + JoinTrie.incSteps .empty ks
  | .node l _, false :: ks => 1 + l.incSteps ks
  | .node _ r, true :: ks => 1 + r.incSteps ks
  | .leaf _, _ :: _ => 1

/-- `JoinTrie.incSteps t k <= k.length + 1` unconditionally (`O(n)` insertion time). -/
theorem JoinTrie.incSteps_le (t : JoinTrie) (k : List Bool) :
    t.incSteps k <= k.length + 1 := by
  induction k generalizing t with
  | nil =>
    cases t <;> simp [JoinTrie.incSteps]
  | cons b ks ih =>
    cases t with
    | empty =>
      simp only [JoinTrie.incSteps, List.length_cons]
      have h := ih .empty
      omega
    | leaf c =>
      simp [JoinTrie.incSteps]
    | node l r =>
      cases b with
      | false =>
        simp only [JoinTrie.incSteps, List.length_cons]
        have h := ih l
        omega
      | true =>
        simp only [JoinTrie.incSteps, List.length_cons]
        have h := ih r
        omega

/-- Depth invariant `WellFormedTrie n t`: every leaf sits at exact depth `n`. -/
def WellFormedTrie : Nat -> JoinTrie -> Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | n + 1, .node l r => WellFormedTrie n l /\ WellFormedTrie n r
  | _, _ => False

/-- `JoinTrie.empty` is well-formed at every depth `n`. -/
theorem WellFormedTrie.empty (n : Nat) : WellFormedTrie n .empty := by
  cases n <;> trivial

/-- Incrementing by a key of length `n` preserves `WellFormedTrie n`. -/
theorem JoinTrie.wellFormed_inc {n : Nat} {t : JoinTrie} {k : List Bool}
    (ht : WellFormedTrie n t) (hk : k.length = n) : WellFormedTrie n (t.inc k) := by
  induction k generalizing n t with
  | nil =>
    cases n with
    | zero =>
      cases t with
      | empty => simp [JoinTrie.inc, WellFormedTrie]
      | leaf c => simp [JoinTrie.inc, WellFormedTrie]
      | node l r => exact False.elim ht
    | succ m => exact absurd hk (by simp)
  | cons b ks ih =>
    cases n with
    | zero => exact absurd hk (by simp)
    | succ m =>
      have hks : ks.length = m := by simp only [List.length_cons] at hk; omega
      cases t with
      | empty =>
        cases b <;>
          simp only [JoinTrie.inc, WellFormedTrie] <;>
          [exact And.intro (ih (WellFormedTrie.empty m) hks) trivial;
           exact And.intro trivial (ih (WellFormedTrie.empty m) hks)]
      | leaf c => exact False.elim ht
      | node l r =>
        cases b <;>
          simp only [JoinTrie.inc, WellFormedTrie] <;>
          [exact And.intro (ih ht.1 hks) ht.2;
           exact And.intro ht.1 (ih ht.2 hks)]

/-- Inserting a key of length `n` allocates at most `n + 1` new trie nodes. -/
theorem JoinTrie.nodes_inc_le {n : Nat} {t : JoinTrie} {k : List Bool}
    (ht : WellFormedTrie n t) (hk : k.length = n) :
    (t.inc k).nodes <= t.nodes + (n + 1) := by
  induction k generalizing n t with
  | nil =>
    cases n with
    | zero =>
      cases t with
      | empty => simp [JoinTrie.inc, JoinTrie.nodes]
      | leaf c => simp [JoinTrie.inc, JoinTrie.nodes]
      | node l r => exact False.elim ht
    | succ m => exact absurd hk (by simp)
  | cons b ks ih =>
    cases n with
    | zero => exact absurd hk (by simp)
    | succ m =>
      have hks : ks.length = m := by simp only [List.length_cons] at hk; omega
      cases t with
      | empty =>
        have h1 := ih (WellFormedTrie.empty m) hks
        cases b <;> simp only [JoinTrie.inc, JoinTrie.nodes] at * <;> omega
      | leaf c => exact False.elim ht
      | node l r =>
        cases b with
        | false =>
          have h1 := ih ht.1 hks
          simp only [JoinTrie.inc, JoinTrie.nodes]; omega
        | true =>
          have h1 := ih ht.2 hks
          simp only [JoinTrie.inc, JoinTrie.nodes]; omega

/-- Looking up key `k` after `t.inc k` increments its count by `1`. -/
theorem JoinTrie.lookup_inc_self {n : Nat} {t : JoinTrie} {k : List Bool}
    (ht : WellFormedTrie n t) (hk : k.length = n) :
    (t.inc k).lookup k = t.lookup k + 1 := by
  induction k generalizing n t with
  | nil =>
    cases n with
    | zero =>
      cases t with
      | empty => simp [JoinTrie.inc, JoinTrie.lookup]
      | leaf c => simp [JoinTrie.inc, JoinTrie.lookup]
      | node l r => exact False.elim ht
    | succ m => exact absurd hk (by simp)
  | cons b ks ih =>
    cases n with
    | zero => exact absurd hk (by simp)
    | succ m =>
      have hks : ks.length = m := by simp only [List.length_cons] at hk; omega
      cases t with
      | empty =>
        cases b <;> simp only [JoinTrie.inc, JoinTrie.lookup] <;>
          exact ih (WellFormedTrie.empty m) hks
      | leaf c => exact False.elim ht
      | node l r =>
        cases b with
        | false =>
          simp only [JoinTrie.inc, JoinTrie.lookup]; exact ih ht.1 hks
        | true =>
          simp only [JoinTrie.inc, JoinTrie.lookup]; exact ih ht.2 hks

/-- Looking up `k2 != k1` after `t.inc k1` leaves `t.lookup k2` unchanged. -/
theorem JoinTrie.lookup_inc_ne {n : Nat} {t : JoinTrie} {k1 k2 : List Bool}
    (ht : WellFormedTrie n t) (hk1 : k1.length = n) (hk2 : k2.length = n)
    (hne : Not (k1 = k2)) :
    (t.inc k1).lookup k2 = t.lookup k2 := by
  induction k1 generalizing n t k2 with
  | nil =>
    cases k2 with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => exact absurd hk2 (by simp [<- hk1])
  | cons b1 ks1 ih =>
    cases k2 with
    | nil => exact absurd hk2 (by simp [<- hk1])
    | cons b2 ks2 =>
      cases n with
      | zero => exact absurd hk1 (by simp)
      | succ m =>
        have hks1 : ks1.length = m := by simp only [List.length_cons] at hk1; omega
        have hks2 : ks2.length = m := by simp only [List.length_cons] at hk2; omega
        cases t with
        | empty =>
          cases b1 <;> cases b2 <;> simp only [JoinTrie.inc, JoinTrie.lookup]
          . exact ih (WellFormedTrie.empty m) hks1 hks2 (fun h => hne (by rw [h]))
          . exact ih (WellFormedTrie.empty m) hks1 hks2 (fun h => hne (by rw [h]))
        | leaf c => exact False.elim ht
        | node l r =>
          cases b1 <;> cases b2 <;> simp only [JoinTrie.inc, JoinTrie.lookup]
          . exact ih ht.1 hks1 hks2 (fun h => hne (by rw [h]))
          . exact ih ht.2 hks1 hks2 (fun h => hne (by rw [h]))

private theorem JoinTrie.lookup_inc_ite {n : Nat} {t : JoinTrie} {k1 k2 : List Bool}
    (ht : WellFormedTrie n t) (hk1 : k1.length = n) (hk2 : k2.length = n) :
    (t.inc k1).lookup k2 = t.lookup k2 + (if k1 = k2 then 1 else 0) := by
  by_cases h : k1 = k2
  . simp only [h, ite_true]; exact JoinTrie.lookup_inc_self ht hk2
  . simp only [h, ite_false, add_zero]; exact JoinTrie.lookup_inc_ne ht hk1 hk2 h

/-- Boolean coordinate-mask encoding of a subset `S : Finset (Fin n)`. -/
def finsetMask (n : Nat) (S : Finset (Fin n)) : List Bool :=
  (List.finRange n).map (fun i => decide (Membership.mem S i))

/-- Length of `finsetMask n S` equals `n`. -/
theorem finsetMask_length (n : Nat) (S : Finset (Fin n)) :
    (finsetMask n S).length = n := by
  simp [finsetMask]

/-- `finsetMask n` is injective on `Finset (Fin n)`. -/
theorem finsetMask_inj (n : Nat) : Function.Injective (finsetMask n) := by
  intro S1 S2 heq
  ext i
  have hget := congrArg (fun xs : List Bool => xs[i.1]?) heq
  simp [finsetMask, i.isLt] at hget
  exact hget

/-- Computable zero-set intersection bitmask for two vectors `u, v : Fin n -> Rat` (`O(n)` ops). -/
def zeroPairMask {n : Nat} (u v : Fin n -> Rat) : List Bool :=
  (List.finRange n).map (fun i => decide (u i = 0 /\ v i = 0))

/-- Length of `zeroPairMask u v` equals `n`. -/
theorem zeroPairMask_length {n : Nat} (u v : Fin n -> Rat) :
    (zeroPairMask u v).length = n := by
  simp [zeroPairMask]

/-- `zeroPairMask u v` agrees exactly with `finsetMask n (zeroSet {u} cap zeroSet {v})`. -/
theorem zeroPairMask_eq_finsetMask {n : Nat} (u v : Fin n -> Rat) :
    zeroPairMask u v = finsetMask n (Inter.inter (zeroSet {u}) (zeroSet {v})) := by
  dsimp only [zeroPairMask, finsetMask]
  refine List.map_congr_left (fun i _ => ?_)
  simp only [Finset.mem_inter, mem_zeroSet_iff, Set.mem_singleton_iff, forall_eq]

/-- Enumerate all `V * (V - 1) / 2` unordered pairs `(x_i, x_j)` (`i < j`) from a vertex list. -/
def orderedPairs {alpha : Type} : List alpha -> List (Prod alpha alpha)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ orderedPairs xs

/-- Exact length formula `(orderedPairs xs).length = xs.length * (xs.length - 1) / 2`. -/
theorem orderedPairs_length {alpha : Type} (xs : List alpha) :
    (orderedPairs xs).length = xs.length * (xs.length - 1) / 2 := by
  induction xs with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    simp only [orderedPairs, List.length_append, List.length_map, List.length_cons,
      Nat.add_sub_cancel, ih]
    cases h : xs.length with
    | zero => simp
    | succ m =>
      have hmul : (m + 1 + 1) * (m + 1) = 2 * (m + 1) + (m + 1) * m := by ring
      have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub]
      rw [hmul, Nat.mul_add_div (by omega)]

private theorem mem_orderedPairs_mem {alpha : Type} {xs : List alpha} {a b : alpha}
    (hab : Membership.mem (orderedPairs xs) (a, b)) :
    Membership.mem xs a /\ Membership.mem xs b := by
  induction xs with
  | nil => simp [orderedPairs] at hab
  | cons x xs ih =>
    simp only [orderedPairs, List.mem_append, List.mem_map] at hab
    rcases hab with h1 | h2
    . cases h1 with | intro y hy =>
      have heq := hy.2
      injection heq with ha hb
      rw [<- ha, <- hb]
      exact And.intro (List.mem_cons_self) (List.mem_cons_of_mem _ hy.1)
    . have hm := ih h2
      exact And.intro (List.mem_cons_of_mem _ hm.1) (List.mem_cons_of_mem _ hm.2)

private theorem mem_orderedPairs_ne {alpha : Type} {xs : List alpha} (hnod : xs.Nodup)
    {a b : alpha} (hab : Membership.mem (orderedPairs xs) (a, b)) : Not (a = b) := by
  induction xs with
  | nil => simp [orderedPairs] at hab
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnod
    simp only [orderedPairs, List.mem_append, List.mem_map] at hab
    rcases hab with h1 | h2
    . cases h1 with | intro y hy =>
      have heq := hy.2
      injection heq with ha hb
      rw [<- ha, <- hb]
      intro hxy; exact hnod.1 (by rw [hxy]; exact hy.1)
    . exact ih hnod.2 h2

private theorem exists_orderedPairs_of_mem {alpha : Type} {xs : List alpha} {u v : alpha}
    (hu : Membership.mem xs u) (hv : Membership.mem xs v) (hne : Not (u = v)) :
    Membership.mem (orderedPairs xs) (u, v) \/ Membership.mem (orderedPairs xs) (v, u) := by
  induction xs with
  | nil => simp at hu
  | cons x xs ih =>
    simp only [orderedPairs, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hu with rfl | hu'
    . rcases List.mem_cons.mp hv with hvu | hv'
      . exact False.elim (hne hvu.symm)
      . exact Or.inl (Or.inl (Exists.intro v (And.intro hv' rfl)))
    . rcases List.mem_cons.mp hv with rfl | hv'
      . exact Or.inr (Or.inl (Exists.intro u (And.intro hu' rfl)))
      . rcases ih hu' hv' with h1 | h2
        . exact Or.inl (Or.inr h1)
        . exact Or.inr (Or.inr h2)

private theorem orderedPairs_nodup {alpha : Type} {xs : List alpha} (hnod : xs.Nodup) :
    (orderedPairs xs).Nodup := by
  induction xs with
  | nil => simp [orderedPairs]
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnod
    simp only [orderedPairs, List.nodup_append]
    refine And.intro ?_ (And.intro (ih hnod.2) ?_)
    . exact List.Nodup.map (fun a b h => by injection h) hnod.2
    . intro p hp1 q hp2 hpq
      simp only [List.mem_map] at hp1
      cases hp1 with | intro y hy =>
      rw [<- hy.2] at hpq
      have hm := mem_orderedPairs_mem (by rw [<- hpq] at hp2; exact hp2)
      exact hnod.1 hm.1

private theorem orderedPairs_finset_inj {alpha : Type} [DecidableEq alpha] {xs : List alpha}
    (hnod : xs.Nodup) {p1 p2 : Prod alpha alpha}
    (hp1 : Membership.mem (orderedPairs xs) p1) (hp2 : Membership.mem (orderedPairs xs) p2)
    (heq : ({p1.1, p1.2} : Finset alpha) = {p2.1, p2.2}) : p1 = p2 := by
  induction xs with
  | nil => simp [orderedPairs] at hp1
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnod
    simp only [orderedPairs, List.mem_append, List.mem_map] at hp1 hp2
    rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2
    . cases h1 with | intro y1 hy1 => cases h2 with | intro y2 hy2 =>
      rw [<- hy1.2, <- hy2.2] at heq
      have hm : Membership.mem ({x, y2} : Finset alpha) y1 := by
        rw [<- heq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
      rcases Finset.mem_insert.mp hm with h1x | hy12
      . exact False.elim (hnod.1 (by rw [<- h1x]; exact hy1.1))
      . rw [<- hy1.2, <- hy2.2, Finset.mem_singleton.mp hy12]
    . cases h1 with | intro y1 hy1 =>
      have hm2 := mem_orderedPairs_mem h2
      have hxin : Membership.mem ({p2.1, p2.2} : Finset alpha) x := by
        rw [<- heq, <- hy1.2]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hxin with hx1 | hx2
      . exact False.elim (hnod.1 (by rw [hx1]; exact hm2.1))
      . exact False.elim (hnod.1 (by rw [Finset.mem_singleton.mp hx2]; exact hm2.2))
    . cases h2 with | intro y2 hy2 =>
      have hm1 := mem_orderedPairs_mem h1
      have hxin : Membership.mem ({p1.1, p1.2} : Finset alpha) x := by
        rw [heq, <- hy2.2]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hxin with hx1 | hx2
      . exact False.elim (hnod.1 (by rw [hx1]; exact hm1.1))
      . exact False.elim (hnod.1 (by rw [Finset.mem_singleton.mp hx2]; exact hm1.2))
    . exact ih hnod.2 h1 h2

/-- Build the `JoinTrie` from a vertex list `vertsList`, returning `(trie, buildSteps)`. -/
def trieBuild {n : Nat} (vertsList : List (Fin n -> Rat)) : Prod JoinTrie Nat :=
  (orderedPairs vertsList).foldl
    (fun acc p =>
      (acc.1.inc (zeroPairMask p.1 p.2), acc.2 + n + acc.1.incSteps (zeroPairMask p.1 p.2)))
    (.empty, 0)

private theorem trieBuild_fold_invariants {n : Nat} (ps : List (Prod (Fin n -> Rat) (Fin n -> Rat)))
    (t0 : JoinTrie) (s0 : Nat) (ht0 : WellFormedTrie n t0) :
    let res := ps.foldl
      (fun acc p =>
        (acc.1.inc (zeroPairMask p.1 p.2), acc.2 + n + acc.1.incSteps (zeroPairMask p.1 p.2)))
      (t0, s0)
    WellFormedTrie n res.1 /\
    res.1.nodes <= t0.nodes + ps.length * (n + 1) /\
    res.2 <= s0 + ps.length * (2 * n + 1) /\
    (forall q : List Bool, q.length = n ->
      res.1.lookup q = t0.lookup q +
        (ps.filter (fun p => decide (zeroPairMask p.1 p.2 = q))).length) := by
  induction ps generalizing t0 s0 with
  | nil =>
    simp [ht0]
  | cons p ps ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hk : (zeroPairMask p.1 p.2).length = n := zeroPairMask_length p.1 p.2
    have ht1 : WellFormedTrie n (t0.inc (zeroPairMask p.1 p.2)) := JoinTrie.wellFormed_inc ht0 hk
    have hnodes1 : (t0.inc (zeroPairMask p.1 p.2)).nodes <= t0.nodes + (n + 1) :=
      JoinTrie.nodes_inc_le ht0 hk
    have hsteps1 : t0.incSteps (zeroPairMask p.1 p.2) <= n + 1 := by
      have h := JoinTrie.incSteps_le t0 (zeroPairMask p.1 p.2); rwa [hk] at h
    have hrec := ih (t0.inc (zeroPairMask p.1 p.2)) (s0 + n + t0.incSteps (zeroPairMask p.1 p.2)) ht1
    refine And.intro hrec.1 (And.intro ?_ (And.intro ?_ (fun q hq => ?_)))
    . have hmul1 : (ps.length + 1) * (n + 1) = ps.length * (n + 1) + (n + 1) := Nat.succ_mul _ _
      rw [hmul1]
      exact Nat.le_trans hrec.2.1 (by omega)
    . have hmul2 : (ps.length + 1) * (2 * n + 1) = ps.length * (2 * n + 1) + (2 * n + 1) :=
        Nat.succ_mul _ _
      rw [hmul2]
      exact Nat.le_trans hrec.2.2.1 (by omega)
    . have hlu := hrec.2.2.2 q hq
      have hinc := JoinTrie.lookup_inc_ite ht0 hk hq
      rw [hlu, hinc]
      by_cases hkq : zeroPairMask p.1 p.2 = q
      . simp only [List.filter_cons, hkq, decide_true, ite_true, List.length_cons]
        omega
      . simp only [List.filter_cons, hkq, decide_false, Bool.false_eq_true, ite_false]
        omega

/-- Lemma 3.9: `trieBuild vertsList` produces a depth-`n` `JoinTrie` agreeing everywhere with
`joinMap P`, using at most `(V * (V - 1) / 2) * (n + 1)` nodes (`O(n V^2)` space),
`(V * (V - 1) / 2) * (2 * n + 1)` construction steps (`O(n V^2)` time), and at most `n + 1`
lookup steps (`O(n)` query time). -/
theorem lem3_9_joinTrie {p n : Nat} (P : StdPolytope p n) (vertsList : List (Fin n -> Rat))
    (hnod : vertsList.Nodup)
    (hverts : forall v : Fin n -> Rat, Membership.mem vertsList v <-> IsVertex P.sys.poly v) :
    let res := trieBuild vertsList
    let V := vertsList.length
    WellFormedTrie n res.1 /\
    res.1.nodes <= (V * (V - 1) / 2) * (n + 1) /\
    res.2 <= (V * (V - 1) / 2) * (2 * n + 1) /\
    (forall q : List Bool, res.1.lookupSteps q <= q.length + 1) /\
    (forall S : Finset (Fin n),
      res.1.lookup (finsetMask n S) = joinMap P S /\
      res.1.lookupSteps (finsetMask n S) <= n + 1) := by
  classical
  have hinv := trieBuild_fold_invariants (orderedPairs vertsList) .empty 0 (WellFormedTrie.empty n)
  dsimp only [trieBuild]
  have hlen : (orderedPairs vertsList).length = vertsList.length * (vertsList.length - 1) / 2 :=
    orderedPairs_length vertsList
  have hnodes0 : JoinTrie.empty.nodes = 0 := rfl
  refine And.intro hinv.1 (And.intro ?_ (And.intro ?_ (And.intro (fun q => (trieBuild vertsList).1.lookupSteps_le q)
    (fun S => And.intro ?_ ?_))))
  . rw [<- hlen]; exact Nat.le_trans hinv.2.1 (by simp [hnodes0])
  . rw [<- hlen]; exact Nat.le_trans hinv.2.2.1 (by simp)
  . have hlu := hinv.2.2.2 (finsetMask n S) (finsetMask_length n S)
    have hl0 : JoinTrie.empty.lookup (finsetMask n S) = 0 := rfl
    rw [hl0, zero_add] at hlu
    rw [hlu]
    let ps := (orderedPairs vertsList).filter (fun pr => decide (zeroPairMask pr.1 pr.2 = finsetMask n S))
    have hps_nod : ps.Nodup := List.Nodup.filter _ (orderedPairs_nodup hnod)
    have hmap_nod : (ps.map (fun pr => ({pr.1, pr.2} : Finset (Fin n -> Rat)))).Nodup := by
      refine List.Nodup.map_on (fun p1 hp1 p2 hp2 heq => ?_) hps_nod
      exact orderedPairs_finset_inj hnod (List.mem_filter.mp hp1).1 (List.mem_filter.mp hp2).1 heq
    have htoFinset : (ps.map (fun pr => ({pr.1, pr.2} : Finset (Fin n -> Rat)))).toFinset =
        joinPairs P S := by
      ext s
      rw [List.mem_toFinset, List.mem_map, mem_joinPairs_iff]
      constructor
      . intro hex
        cases hex with | intro pr hpr =>
        have hpf := List.mem_filter.mp hpr.1
        have hne_pr : Not (pr.1 = pr.2) := mem_orderedPairs_ne hnod hpf.1
        have hmem_pr := mem_orderedPairs_mem hpf.1
        have hmask_eq : zeroPairMask pr.1 pr.2 = finsetMask n S := decide_eq_true_eq.mp hpf.2
        rw [zeroPairMask_eq_finsetMask] at hmask_eq
        exact Exists.intro pr.1 (Exists.intro pr.2 (And.intro hne_pr
          (And.intro ((hverts pr.1).mp hmem_pr.1) (And.intro ((hverts pr.2).mp hmem_pr.2)
            (And.intro hpr.2.symm (finsetMask_inj n hmask_eq))))))
      . intro hex
        cases hex with | intro u hu => cases hu with | intro v hv =>
        have hu_l : Membership.mem vertsList u := (hverts u).mpr hv.2.1
        have hv_l : Membership.mem vertsList v := (hverts v).mpr hv.2.2.1
        have hmask_eq : zeroPairMask u v = finsetMask n S := by
          rw [zeroPairMask_eq_finsetMask, hv.2.2.2.2]
        rcases exists_orderedPairs_of_mem hu_l hv_l hv.1 with h1 | h2
        . refine Exists.intro (u, v) (And.intro (List.mem_filter.mpr (And.intro h1 (by simp [hmask_eq]))) ?_)
          exact hv.2.2.2.1.symm
        . have hmask_sym : zeroPairMask v u = finsetMask n S := by
            rw [zeroPairMask_eq_finsetMask, Finset.inter_comm, hv.2.2.2.2]
          refine Exists.intro (v, u) (And.intro (List.mem_filter.mpr (And.intro h2 (by simp [hmask_sym]))) ?_)
          rw [hv.2.2.2.1, Finset.pair_comm]
    change ps.length = (joinPairs P S).card
    rw [<- htoFinset, List.toFinset_card_of_nodup hmap_nod, List.length_map]
  . have hs := (trieBuild vertsList).1.lookupSteps_le (finsetMask n S)
    rwa [finsetMask_length] at hs

end JoinTrieAndLemma39

/-! ## Section 3: Exact Rational Gaussian Rank (`[Burton12-P2-2]`) and Theorem 3.1 -/

section GaussRankAndTheorem31

/-- Scan `rows` for a first row with `r j != 0`, returning `(steps, some (pivot, rest))` or
`(steps, none)` in at most `rows.length` coordinate checks. -/
def splitPivotWithSteps {n : Nat} (j : Fin n) :
    List (Fin n -> Rat) -> Prod Nat (Option (Prod (Fin n -> Rat) (List (Fin n -> Rat))))
  | [] => (0, none)
  | r :: rs =>
    if r j = 0 then
      let sub := splitPivotWithSteps j rs
      match sub.2 with
      | none => (sub.1 + 1, none)
      | some pr => (sub.1 + 1, some (pr.1, r :: pr.2))
    else
      (1, some (r, rs))

private theorem splitPivotWithSteps_steps_le {n : Nat} (j : Fin n) (rows : List (Fin n -> Rat)) :
    (splitPivotWithSteps j rows).1 <= rows.length := by
  induction rows with
  | nil => simp [splitPivotWithSteps]
  | cons r rs ih =>
    by_cases h : r j = 0
    . simp only [splitPivotWithSteps, h, ite_true]
      cases h2 : (splitPivotWithSteps j rs).2 with
      | none => simp only [List.length_cons]; omega
      | some pr => simp only [List.length_cons]; omega
    . simp [splitPivotWithSteps, h]

private theorem splitPivotWithSteps_none {n : Nat} {j : Fin n} {rows : List (Fin n -> Rat)}
    (hnone : (splitPivotWithSteps j rows).2 = none) :
    forall r : Fin n -> Rat, Membership.mem rows r -> r j = 0 := by
  induction rows with
  | nil => intro r hr; simp at hr
  | cons r rs ih =>
    intro x hx
    by_cases h : r j = 0
    . simp only [splitPivotWithSteps, h, ite_true] at hnone
      cases h2 : (splitPivotWithSteps j rs).2 with
      | none =>
        rcases List.mem_cons.mp hx with rfl | hxs
        . exact h
        . exact ih h2 x hxs
      | some pr => simp [h2] at hnone
    . simp [splitPivotWithSteps, h] at hnone

private theorem splitPivotWithSteps_some {n : Nat} {j : Fin n} {rows : List (Fin n -> Rat)}
    {p : Fin n -> Rat} {rest : List (Fin n -> Rat)}
    (hsome : (splitPivotWithSteps j rows).2 = some (p, rest)) :
    Not (p j = 0) /\ rest.length + 1 = rows.length /\
      (forall r : Fin n -> Rat, Membership.mem rows r <-> r = p \/ Membership.mem rest r) := by
  induction rows generalizing p rest with
  | nil => simp [splitPivotWithSteps] at hsome
  | cons r rs ih =>
    by_cases h : r j = 0
    . simp only [splitPivotWithSteps, h, ite_true] at hsome
      cases h2 : (splitPivotWithSteps j rs).2 with
      | none => simp [h2] at hsome
      | some pr =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hsome
        have hp_eq := hsome.1
        have hrest_eq := hsome.2
        have hrec := ih h2
        rw [<- hp_eq, <- hrest_eq]
        refine And.intro hrec.1 (And.intro ?_ (fun x => ?_))
        . simp only [List.length_cons]; have := hrec.2.1; omega
        . rw [List.mem_cons, List.mem_cons, hrec.2.2 x]
          constructor
          . intro hx
            rcases hx with rfl | (rfl | hxr)
            . exact Or.inr (Or.inl rfl)
            . exact Or.inl rfl
            . exact Or.inr (Or.inr hxr)
          . intro hx
            rcases hx with rfl | (rfl | hxr)
            . exact Or.inr (Or.inl rfl)
            . exact Or.inl rfl
            . exact Or.inr (Or.inr hxr)
    . simp only [splitPivotWithSteps, h, ite_false, Option.some.injEq, Prod.mk.injEq] at hsome
      have hp_eq := hsome.1
      have hrest_eq := hsome.2
      rw [<- hp_eq, <- hrest_eq]
      refine And.intro h (And.intro rfl (fun x => List.mem_cons))

/-- Eliminate coordinate `j` in row `r` using pivot row `p` (`2 * n + 1` arithmetic ops). -/
def elimRow {n : Nat} (j : Fin n) (p r : Fin n -> Rat) : Fin n -> Rat :=
  fun k => r k - (r j / p j) * p k

private theorem elimRow_pivot_zero {n : Nat} {j : Fin n} {p r : Fin n -> Rat}
    (hp : Not (p j = 0)) : elimRow j p r j = 0 := by
  dsimp only [elimRow]
  field_simp [hp]
  ring

private theorem elimRow_keep_zero {n : Nat} {j k : Fin n} {p r : Fin n -> Rat}
    (hp0 : p k = 0) (hr0 : r k = 0) : elimRow j p r k = 0 := by
  dsimp only [elimRow]
  rw [hp0, hr0, mul_zero, sub_zero]

private theorem span_coord_eq_zero {n : Nat} (S : Set (Fin n -> Rat)) (k : Fin n)
    (hz : forall v : Fin n -> Rat, Membership.mem S v -> v k = 0) :
    forall w : Fin n -> Rat, Membership.mem (Submodule.span Rat S) w -> w k = 0 := by
  let phi : LinearMap (RingHom.id Rat) (Fin n -> Rat) Rat :=
    { toFun := fun v => v k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsub : Submodule.span Rat S <= LinearMap.ker phi :=
    Submodule.span_le.mpr (fun v hv => hz v hv)
  intro w hw
  exact hsub hw

private theorem span_p_cons_eq_sup {n : Nat} (j : Fin n) (p : Fin n -> Rat)
    (rest : List (Fin n -> Rat)) :
    Submodule.span Rat {v : Fin n -> Rat | Membership.mem (p :: rest) v} =
      Max.max (Submodule.span Rat {v : Fin n -> Rat | Membership.mem (rest.map (elimRow j p)) v})
        (Submodule.span Rat {p}) := by
  apply le_antisymm
  . refine Submodule.span_le.mpr ?_
    intro v hv
    rcases List.mem_cons.mp hv with hpv | hvr
    . rw [hpv]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    . have heq : v = elimRow j p v + HSMul.hSMul (v j / p j) p := by
        funext k; dsimp only [elimRow, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [heq]
      refine Submodule.add_mem _ ?_ ?_
      . refine Submodule.mem_sup_left (Submodule.subset_span ?_)
        exact List.mem_map.mpr (Exists.intro v (And.intro hvr rfl))
      . exact Submodule.mem_sup_right
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
  . refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    . intro w hw
      cases List.mem_map.mp hw with | intro r hrm =>
      rw [<- hrm.2]
      have heq : elimRow j p r = r - HSMul.hSMul (r j / p j) p := by
        funext k; rfl
      rw [heq]
      exact Submodule.sub_mem _
        (Submodule.subset_span (List.mem_cons_of_mem _ hrm.1))
        (Submodule.smul_mem _ _ (Submodule.subset_span List.mem_cons_self))
    . intro w hw
      rw [Set.mem_singleton_iff.mp hw]
      exact Submodule.subset_span List.mem_cons_self

private theorem span_elim_inf_eq_bot {n : Nat} {j : Fin n} {p : Fin n -> Rat}
    (hp : Not (p j = 0)) (rest : List (Fin n -> Rat)) :
    Min.min (Submodule.span Rat {v : Fin n -> Rat | Membership.mem (rest.map (elimRow j p)) v})
      (Submodule.span Rat {p}) = Bot.bot := by
  rw [eq_bot_iff]
  intro w hw
  have hw0 : w j = 0 := by
    refine span_coord_eq_zero _ j (fun v hv => ?_) w hw.1
    cases List.mem_map.mp hv with | intro r hrm =>
    rw [<- hrm.2]
    exact elimRow_pivot_zero hp
  cases Submodule.mem_span_singleton.mp hw.2 with | intro c hcp =>
  have hcw : c * p j = 0 := by
    have := congrArg (fun f : Fin n -> Rat => f j) hcp
    simpa [hw0] using this
  rcases mul_eq_zero.mp hcw with hc0 | hp0
  . rw [<- hcp, hc0, zero_smul]; rfl
  . exact False.elim (hp hp0)

/-- Exact `Rat` column-by-column Gaussian elimination returning `(rank, arithmeticSteps)`. -/
def gaussElimCols {n : Nat} : List (Fin n) -> List (Fin n -> Rat) -> Prod Nat Nat
  | [], _ => (0, 0)
  | j :: js, rows =>
    let splitRes := splitPivotWithSteps j rows
    match splitRes.2 with
    | none =>
      let recRes := gaussElimCols js rows
      (recRes.1, splitRes.1 + recRes.2)
    | some (p, rest) =>
      let rest' := rest.map (elimRow j p)
      let recRes := gaussElimCols js rest'
      (recRes.1 + 1, splitRes.1 + rest.length * (2 * n + 1) + recRes.2)

/-- Correctness and exact arithmetic step bound for `gaussElimCols`: when `cols` contains all
potentially nonzero coordinates of `rows`, `rank = Module.finrank Rat (span rows)` and
`steps <= cols.length * rows.length * (2 * n + 2)`. -/
theorem gaussElimCols_spec {n : Nat} (cols : List (Fin n)) (hnod : cols.Nodup)
    (rows : List (Fin n -> Rat))
    (hzero : forall r : Fin n -> Rat, Membership.mem rows r ->
      forall k : Fin n, Not (Membership.mem cols k) -> r k = 0) :
    let res := gaussElimCols cols rows
    res.1 = Module.finrank Rat (Submodule.span Rat {v : Fin n -> Rat | Membership.mem rows v}) /\
    res.2 <= cols.length * rows.length * (2 * n + 2) := by
  induction cols generalizing rows with
  | nil =>
    simp only [gaussElimCols, List.length_nil, zero_mul, Nat.le_refl, and_true]
    have hbot : Submodule.span Rat {v : Fin n -> Rat | Membership.mem rows v} = Bot.bot := by
      rw [eq_bot_iff, Submodule.span_le]
      intro v hv
      change v = 0
      funext k
      exact hzero v hv k (by simp)
    rw [hbot, finrank_bot]
  | cons j js ih =>
    have hnod_parts := List.nodup_cons.mp hnod
    simp only [gaussElimCols, List.length_cons]
    have hsplit_le : (splitPivotWithSteps j rows).1 <= rows.length :=
      splitPivotWithSteps_steps_le j rows
    cases hopt : (splitPivotWithSteps j rows).2 with
    | none =>
      have hcol_zero : forall r : Fin n -> Rat, Membership.mem rows r -> r j = 0 :=
        splitPivotWithSteps_none hopt
      have hzero_js : forall r : Fin n -> Rat, Membership.mem rows r ->
          forall k : Fin n, Not (Membership.mem js k) -> r k = 0 := by
        intro r hr k hk
        by_cases hkj : k = j
        . rw [hkj]; exact hcol_zero r hr
        . exact hzero r hr k (fun hm => by rcases List.mem_cons.mp hm with h1 | h2 <;> contradiction)
      have hrec := ih hnod_parts.2 rows hzero_js
      refine And.intro hrec.1 ?_
      have hstep_le : (splitPivotWithSteps j rows).1 <= rows.length * (2 * n + 2) :=
        Nat.le_trans hsplit_le (Nat.le_mul_of_pos_right _ (by omega))
      calc (splitPivotWithSteps j rows).1 + (gaussElimCols js rows).2
          <= rows.length * (2 * n + 2) + js.length * rows.length * (2 * n + 2) :=
            Nat.add_le_add hstep_le hrec.2
        _ = (js.length + 1) * rows.length * (2 * n + 2) := by ring
    | some pr =>
      cases pr with | mk p rest =>
      have hs := splitPivotWithSteps_some hopt
      have hp_ne0 : Not (p = 0) := fun hp0 => hs.1 (by rw [hp0]; rfl)
      have hrest_le : rest.length <= rows.length := by omega
      have hzero_js : forall r' : Fin n -> Rat, Membership.mem (rest.map (elimRow j p)) r' ->
          forall k : Fin n, Not (Membership.mem js k) -> r' k = 0 := by
        intro r' hr' k hk
        cases List.mem_map.mp hr' with | intro r hrm =>
        rw [<- hrm.2]
        by_cases hkj : k = j
        . rw [hkj]; exact elimRow_pivot_zero hs.1
        . have hnk : Not (Membership.mem (j :: js) k) := by
            intro hm; rcases List.mem_cons.mp hm with h1 | h2 <;> contradiction
          have hp_in : Membership.mem rows p := (hs.2.2 p).mpr (Or.inl rfl)
          have hr_in : Membership.mem rows r := (hs.2.2 r).mpr (Or.inr hrm.1)
          exact elimRow_keep_zero (hzero p hp_in k hnk) (hzero r hr_in k hnk)
      have hrec := ih hnod_parts.2 (rest.map (elimRow j p)) hzero_js
      have hrec_len : (rest.map (elimRow j p)).length = rest.length := List.length_map _
      refine And.intro ?_ ?_
      . have hset : {v : Fin n -> Rat | Membership.mem rows v} =
            {v : Fin n -> Rat | Membership.mem (p :: rest) v} := by
          ext v; simp [hs.2.2 v]
        rw [hset, span_p_cons_eq_sup j p rest]
        have hinf := span_elim_inf_eq_bot hs.1 rest
        have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span Rat {v : Fin n -> Rat | Membership.mem (rest.map (elimRow j p)) v})
          (Submodule.span Rat {p})
        rw [hinf, finrank_bot, add_zero, finrank_span_singleton hp_ne0] at hdim_sup
        rw [<- hrec.1] at hdim_sup
        exact hdim_sup.symm
      . have hrec_le : (gaussElimCols js (rest.map (elimRow j p))).2 <=
            js.length * rows.length * (2 * n + 2) := by
          refine Nat.le_trans hrec.2 ?_
          rw [hrec_len]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrest_le)
        have hcol_le : (splitPivotWithSteps j rows).1 + rest.length * (2 * n + 1) <=
            rows.length * (2 * n + 2) := by
          calc (splitPivotWithSteps j rows).1 + rest.length * (2 * n + 1)
              <= rows.length + rows.length * (2 * n + 1) :=
                Nat.add_le_add hsplit_le (Nat.mul_le_mul_right _ hrest_le)
            _ = rows.length * (2 * n + 2) := by ring
        calc (splitPivotWithSteps j rows).1 + rest.length * (2 * n + 1) +
              (gaussElimCols js (rest.map (elimRow j p))).2
            <= rows.length * (2 * n + 2) + js.length * rows.length * (2 * n + 2) :=
              Nat.add_le_add hcol_le hrec_le
          _ = (js.length + 1) * rows.length * (2 * n + 2) := by ring

/-- Difference rows `(v_i - v_0)` built from a vertex list (`(V - 1) x n` matrix). -/
def diffRows {n : Nat} : List (Fin n -> Rat) -> List (Fin n -> Rat)
  | [] => []
  | v0 :: vt => vt.map (fun v => v - v0)

/-- Matrix entry count `(vertsList.length - 1) * n` is at most `n * V` (`O(n V)` space). -/
theorem diffRows_entries_le {n : Nat} (vertsList : List (Fin n -> Rat)) :
    (diffRows vertsList).length * n <= n * vertsList.length := by
  cases vertsList with
  | nil => simp [diffRows]
  | cons v0 vt =>
    simp only [diffRows, List.length_map, List.length_cons]
    calc vt.length * n <= (vt.length + 1) * n := Nat.mul_le_mul_right _ (by omega)
      _ = n * (vt.length + 1) := Nat.mul_comm _ _

/-- Compute `(rank, steps)` of a vertex list via exact `Rat` Gaussian elimination on `diffRows`. -/
def gaussRank {n : Nat} (vertsList : List (Fin n -> Rat)) : Prod Nat Nat :=
  gaussElimCols (List.finRange n) (diffRows vertsList)

private theorem span_diffRows_eq_affDir {p n : Nat} (P : StdPolytope p n)
    (v0 : Fin n -> Rat) (vt : List (Fin n -> Rat))
    (hverts : forall v : Fin n -> Rat, Membership.mem (v0 :: vt) v <-> IsVertex P.sys.poly v) :
    Submodule.span Rat {w : Fin n -> Rat | Membership.mem (vt.map (fun v => v - v0)) w} =
      affDir P.sys.poly := by
  let W := Submodule.span Rat {w : Fin n -> Rat | Membership.mem (vt.map (fun v => v - v0)) w}
  have hv0P : Membership.mem P.sys.poly v0 :=
    ((hverts v0).mp List.mem_cons_self).1
  apply le_antisymm
  . refine Submodule.span_le.mpr ?_
    intro w hw
    cases List.mem_map.mp hw with | intro v hvm =>
    rw [<- hvm.2]
    have hvP : Membership.mem P.sys.poly v :=
      ((hverts v).mp (List.mem_cons_of_mem _ hvm.1)).1
    exact Submodule.subset_span (Exists.intro v (And.intro hvP (Exists.intro v0 (And.intro hv0P rfl))))
  . let T : Set (Fin n -> Rat) := {x : Fin n -> Rat | Membership.mem W (x - v0)}
    have hconvT : Convex Rat T := by
      intro x hx y hy a b ha hb hab
      change Membership.mem W ((HSMul.hSMul a x + HSMul.hSMul b y) - v0)
      have heq : (HSMul.hSMul a x + HSMul.hSMul b y) - v0 =
          HSMul.hSMul a (x - v0) + HSMul.hSMul b (y - v0) := by
        funext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc a * x k + b * y k - v0 k
            = a * x k + b * y k - (a + b) * v0 k := by rw [hab, one_mul]
          _ = a * (x k - v0 k) + b * (y k - v0 k) := by ring
      rw [heq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)
    have hverts_sub : Set.Subset {v : Fin n -> Rat | IsVertex P.sys.poly v} T := by
      intro v hv
      rcases List.mem_cons.mp ((hverts v).mpr hv) with hv0 | hvt
      . change Membership.mem W (v - v0)
        rw [hv0, sub_self]; exact Submodule.zero_mem _
      . exact Submodule.subset_span (List.mem_map.mpr (Exists.intro v (And.intro hvt rfl)))
    have hpoly_sub : Set.Subset P.sys.poly T := by
      have hconv := bounded_polyhedron_eq_conv_vertices P.sys.toLinSys P.nonempty P.bounded
      change P.sys.poly = convexHull Rat {v | IsVertex P.sys.poly v} at hconv
      rw [hconv]
      exact convexHull_min hverts_sub hconvT
    refine Submodule.span_le.mpr ?_
    intro z hz
    cases hz with | intro x hx => cases hx.2 with | intro y hy =>
    rw [hy.2]
    have hxW : Membership.mem W (x - v0) := hpoly_sub hx.1
    have hyW : Membership.mem W (y - v0) := hpoly_sub hy.1
    have heq : x - y = (x - v0) - (y - v0) := by funext k; simp
    rw [heq]
    exact Submodule.sub_mem _ hxW hyW

private theorem vertsList_nonempty {p n : Nat} (P : StdPolytope p n)
    (vertsList : List (Fin n -> Rat))
    (hverts : forall v : Fin n -> Rat, Membership.mem vertsList v <-> IsVertex P.sys.poly v) :
    Not (vertsList = []) := by
  intro hemp
  have hnoV : {v : Fin n -> Rat | IsVertex P.sys.poly v} = EmptyCollection.emptyCollection := by
    ext v; simp [<- hverts v, hemp]
  have hconv := bounded_polyhedron_eq_conv_vertices P.sys.toLinSys P.nonempty P.bounded
  change P.sys.poly = convexHull Rat {v | IsVertex P.sys.poly v} at hconv
  rw [hnoV, convexHull_empty] at hconv
  cases P.nonempty with | intro x hx =>
  rw [hconv] at hx
  exact hx

/-- `[Burton12-P2-2]` Stage (ii) correctness: `gaussRank vertsList` returns exact `affDim P.sys.poly`
using `(V - 1) * n <= n * V` matrix entries and at most `4 * n^2 * V` arithmetic operations. -/
theorem gaussRank_eq_affDim {p n : Nat} (P : StdPolytope p n) (vertsList : List (Fin n -> Rat))
    (hverts : forall v : Fin n -> Rat, Membership.mem vertsList v <-> IsVertex P.sys.poly v) :
    let res := gaussRank vertsList
    res.1 = affDim P.sys.poly /\
    (diffRows vertsList).length * n <= n * vertsList.length /\
    res.2 <= 4 * n ^ 2 * vertsList.length := by
  have hne := vertsList_nonempty P vertsList hverts
  cases hvl : vertsList with
  | nil => exact False.elim (hne hvl)
  | cons v0 vt =>
    rw [hvl] at hverts
    have hspec := gaussElimCols_spec (List.finRange n) (List.nodup_finRange n)
      (vt.map (fun v => v - v0))
      (fun r _ k hk => False.elim (hk (List.mem_finRange k)))
    dsimp only [gaussRank, diffRows]
    refine And.intro ?_ (And.intro ?_ ?_)
    . rw [hspec.1, span_diffRows_eq_affDir P v0 vt hverts]
      rfl
    . exact diffRows_entries_le (v0 :: vt)
    . have hle1 : (List.finRange n).length * (vt.map (fun v => v - v0)).length * (2 * n + 2) <=
          n * (vt.length + 1) * (2 * n + 2) := by
        simp only [List.length_finRange, List.length_map]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      refine Nat.le_trans hspec.2 (Nat.le_trans hle1 ?_)
      cases n with
      | zero => simp
      | succ m =>
        have h24 : 2 * (m + 1) + 2 <= 4 * (m + 1) := by omega
        calc (m + 1) * (vt.length + 1) * (2 * (m + 1) + 2)
            <= (m + 1) * (vt.length + 1) * (4 * (m + 1)) := Nat.mul_le_mul_left _ h24
          _ = 4 * (m + 1) ^ 2 * (vt.length + 1) := by ring

/-- Explicit `O(n)` vector equality test on `Fin n -> Rat`. -/
def vecEqb {n : Nat} (u v : Fin n -> Rat) : Bool :=
  (List.finRange n).all (fun i => decide (u i = v i))

/-- `vecEqb u v = true` holds if and only if `u = v`. -/
theorem vecEqb_eq_true_iff {n : Nat} (u v : Fin n -> Rat) : vecEqb u v = true <-> u = v := by
  simp only [vecEqb, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, forall_true_left]
  exact Iff.intro (fun h => funext h) (fun h i => congrFun h i)

/-- Scan `ws` counting distinct vertices `w != u` whose join-map count equals `1` (`O(n * ws.length)`). -/
def countNeighbors {n : Nat} (t : JoinTrie) (u : Fin n -> Rat) :
    List (Fin n -> Rat) -> Prod Nat Nat
  | [] => (0, 0)
  | w :: ws =>
    let recRes := countNeighbors t u ws
    if vecEqb u w then
      (recRes.1, n + recRes.2)
    else
      let mask := zeroPairMask u w
      let c := t.lookup mask
      let step := n + n + t.lookupSteps mask + 1
      if c == 1 then (recRes.1 + 1, step + recRes.2)
      else (recRes.1, step + recRes.2)

private theorem countNeighbors_steps_le {n : Nat} {t : JoinTrie}
    (hlook : forall q : List Bool, t.lookupSteps q <= q.length + 1)
    (u : Fin n -> Rat) (ws : List (Fin n -> Rat)) :
    (countNeighbors t u ws).2 <= ws.length * (3 * n + 2) := by
  induction ws with
  | nil => simp [countNeighbors]
  | cons w ws ih =>
    simp only [countNeighbors, List.length_cons]
    have hm_len : (t.lookupSteps (zeroPairMask u w)) <= n + 1 := by
      have h := hlook (zeroPairMask u w)
      rwa [zeroPairMask_length] at h
    have hmul : (ws.length + 1) * (3 * n + 2) = ws.length * (3 * n + 2) + (3 * n + 2) :=
      Nat.succ_mul _ _
    rw [hmul]
    by_cases heq : vecEqb u w = true
    . simp only [heq, ite_true]; omega
    . simp only [heq, Bool.false_eq_true, ite_false]
      by_cases hc : (t.lookup (zeroPairMask u w) == 1) = true
      . simp only [hc, ite_true]; omega
      . simp only [hc, Bool.false_eq_true, ite_false]; omega

private theorem countNeighbors_spec {p n : Nat} (P : StdPolytope p n) (t : JoinTrie)
    (hagree : forall S : Finset (Fin n), t.lookup (finsetMask n S) = joinMap P S)
    (u : Fin n -> Rat) (ws : List (Fin n -> Rat)) (hnod : ws.Nodup) :
    (countNeighbors t u ws).1 =
      (ws.filter (fun w => decide (Not (w = u) /\
        joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1))).length := by
  induction ws with
  | nil => simp [countNeighbors]
  | cons w ws ih =>
    have hnp := List.nodup_cons.mp hnod
    have ih' := ih hnp.2
    simp only [countNeighbors, List.filter_cons]
    by_cases heq : vecEqb u w = true
    . have huw : u = w := (vecEqb_eq_true_iff u w).mp heq
      simp only [heq, ite_true]
      rw [ih']
      simp [huw]
    . have hne : Not (w = u) := fun hwu => heq ((vecEqb_eq_true_iff u w).mpr hwu.symm)
      have hj : t.lookup (zeroPairMask u w) = joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) := by
        rw [zeroPairMask_eq_finsetMask, hagree]
      by_cases h1 : joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1
      . have hbeq : (t.lookup (zeroPairMask u w) == 1) = true := by rw [hj, h1]; rfl
        simp only [heq, Bool.false_eq_true, ite_false, hbeq, ite_true]
        have hpred : (Not (w = u) /\ joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1) :=
          And.intro hne h1
        simp [hpred, ih']
      . have hbf : (t.lookup (zeroPairMask u w) == 1) = false :=
          beq_false_of_ne (by rw [hj]; exact h1)
        simp only [heq, Bool.false_eq_true, ite_false, hbf, Bool.false_eq_true, ite_false]
        have hpred : Not (Not (w = u) /\ joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1) :=
          fun h => h1 h.2
        simp [hpred, ih']

/-- Stage (iii) degree check across a vertex list against target dimension `d`. -/
def checkSimpleAux {n : Nat} (t : JoinTrie) (d : Nat) (allVerts : List (Fin n -> Rat)) :
    List (Fin n -> Rat) -> Prod Bool Nat
  | [] => (true, 0)
  | u :: us =>
    let degRes := countNeighbors t u allVerts
    let recRes := checkSimpleAux t d allVerts us
    (decide (degRes.1 = d) && recRes.1, degRes.2 + 1 + recRes.2)

private theorem checkSimpleAux_steps_le {n : Nat} {t : JoinTrie}
    (hlook : forall q : List Bool, t.lookupSteps q <= q.length + 1)
    (d : Nat) (allVerts us : List (Fin n -> Rat)) :
    (checkSimpleAux t d allVerts us).2 <= us.length * (allVerts.length * (3 * n + 2) + 1) := by
  induction us with
  | nil => simp [checkSimpleAux]
  | cons u us ih =>
    simp only [checkSimpleAux, List.length_cons]
    have hcnt := countNeighbors_steps_le hlook u allVerts
    have hmul : (us.length + 1) * (allVerts.length * (3 * n + 2) + 1) =
        (allVerts.length * (3 * n + 2) + 1) + us.length * (allVerts.length * (3 * n + 2) + 1) := by
      ring
    rw [hmul]
    omega

private theorem checkSimpleAux_eq_true_iff {n : Nat} (t : JoinTrie) (d : Nat)
    (allVerts us : List (Fin n -> Rat)) :
    (checkSimpleAux t d allVerts us).1 = true <->
      forall u : Fin n -> Rat, Membership.mem us u -> (countNeighbors t u allVerts).1 = d := by
  induction us with
  | nil => simp [checkSimpleAux]
  | cons u us ih =>
    simp only [checkSimpleAux, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    rw [ih]
    constructor
    . intro h x hx
      rcases hx with rfl | hxs
      . exact h.1
      . exact h.2 x hxs
    . intro h
      exact And.intro (h u (Or.inl rfl)) (fun x hxs => h x (Or.inr hxs))

/-- Complete precomputed state for Burton (2012) Theorem 3.1 adjacency testing. -/
structure AdjacencyPrecomp (n : Nat) where
  -- Precomputed join-map prefix trie (`O(n V^2)` nodes).
  trie : JoinTrie
  -- Exact polytope affine dimension `affDim P.sys.poly`.
  dim : Nat
  -- Simplicity flag (`true` iff `IsSimple P.sys.poly`).
  simple : Bool
  -- Node count of `trie` (`O(n V^2)` space).
  trieNodes : Nat
  -- Matrix entry count of the Stage (ii) difference matrix (`O(n V)` space).
  matrixEntries : Nat
  -- Total Stage (i)-(iii) arithmetic/trie precomputation steps (`O(n^2 V + n V^2)`).
  precompSteps : Nat

/-- Run Stages (i)-(iii) of Burton (2012) Theorem 3.1 on a vertex list `vertsList`. -/
def precompAdjacency {n : Nat} (vertsList : List (Fin n -> Rat)) : AdjacencyPrecomp n :=
  let trieRes := trieBuild vertsList
  let rankRes := gaussRank vertsList
  let simpRes := checkSimpleAux trieRes.1 rankRes.1 vertsList vertsList
  { trie := trieRes.1
    dim := rankRes.1
    simple := simpRes.1
    trieNodes := trieRes.1.nodes
    matrixEntries := (diffRows vertsList).length * n
    precompSteps := trieRes.2 + rankRes.2 + simpRes.2 }

/-- Answer vertex adjacency in `O(n)` steps (`<= 3 * n + 3` ops): returns `some b` on exact
classification (`simple = true`) or non-adjacency filtering (`joinMap != 1`), and `none`
when `simple = false` and `joinMap = 1` (indeterminate). -/
def queryAdjacency {n : Nat} (pre : AdjacencyPrecomp n) (u v : Fin n -> Rat) :
    Prod (Option Bool) Nat :=
  if vecEqb u v then
    (some false, n)
  else
    let mask := zeroPairMask u v
    let c := pre.trie.lookup mask
    let steps := n + n + pre.trie.lookupSteps mask + 1
    if c == 1 then
      if pre.simple then (some true, steps + 1)
      else (none, steps + 1)
    else
      (some false, steps + 1)

/-- Theorem 3.1 (Burton 2012): given a standard-form polytope `P` and a duplicate-free list
`vertsList` of all `V` vertices of `P`:
- Precomputation takes `<= 4 * n^2 * V + 6 * (n + 1) * V^2` arithmetic steps (`O(n^2 V + n V^2)` time)
  and `(V * (V - 1) / 2) * (n + 1)` trie nodes plus `(V - 1) * n <= n * V` matrix entries (`O(n V^2)` space).
- `pre.dim = affDim P.sys.poly` and `pre.simple = true <-> IsSimple P.sys.poly`.
- Every query `queryAdjacency pre u v` runs in `<= 3 * n + 3` steps (`O(n)` time).
- If `IsSimple P.sys.poly`, the query always returns `some b` with `b = true <-> IsAdjacent P.sys.poly u v`.
- For general (possibly non-simple) `P`, `some true -> IsAdjacent`, `some false -> Not (IsAdjacent)`,
  and `none -> Not (IsSimple P.sys.poly)`. -/
theorem thm3_1_precomp_and_query {p n : Nat} (P : StdPolytope p n) (vertsList : List (Fin n -> Rat))
    (hnod : vertsList.Nodup)
    (hverts : forall v : Fin n -> Rat, Membership.mem vertsList v <-> IsVertex P.sys.poly v) :
    let pre := precompAdjacency vertsList
    let V := vertsList.length
    pre.dim = affDim P.sys.poly /\
    (pre.simple = true <-> IsSimple P.sys.poly) /\
    pre.trieNodes <= (V * (V - 1) / 2) * (n + 1) /\
    pre.matrixEntries <= n * V /\
    pre.precompSteps <= 4 * n ^ 2 * V + 6 * (n + 1) * V ^ 2 /\
    (forall u v : Fin n -> Rat,
      IsVertex P.sys.poly u -> IsVertex P.sys.poly v ->
      let q := queryAdjacency pre u v
      q.2 <= 3 * n + 3 /\
      (IsSimple P.sys.poly ->
        (q.1 = some true <-> IsAdjacent P.sys.poly u v) /\
        (q.1 = some false <-> Not (IsAdjacent P.sys.poly u v))) /\
      (q.1 = some true -> IsAdjacent P.sys.poly u v) /\
      (q.1 = some false -> Not (IsAdjacent P.sys.poly u v)) /\
      (q.1 = none -> Not (IsSimple P.sys.poly))) := by
  classical
  have hlem39 := lem3_9_joinTrie P vertsList hnod hverts
  have hrank := gaussRank_eq_affDim P vertsList hverts
  have hagree : forall S : Finset (Fin n),
      (trieBuild vertsList).1.lookup (finsetMask n S) = joinMap P S :=
    fun S => (hlem39.2.2.2.2 S).1
  have hlook : forall q : List Bool, (trieBuild vertsList).1.lookupSteps q <= q.length + 1 :=
    hlem39.2.2.2.1
  have hsimple : (checkSimpleAux (trieBuild vertsList).1 (gaussRank vertsList).1
      vertsList vertsList).1 = true <-> IsSimple P.sys.poly := by
    rw [checkSimpleAux_eq_true_iff, cor3_8_join_simple P]
    have hvertsP := (finite_vertices P.sys.toLinSys).choose_spec
    constructor
    . intro hall u hu
      have hcnt := countNeighbors_spec P (trieBuild vertsList).1 hagree u vertsList hnod
      have hu_mem : Membership.mem vertsList u := (hverts u).mpr hu
      have hfnod : (vertsList.filter (fun w => decide (Not (w = u) /\
          joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1))).Nodup :=
        List.Nodup.filter _ hnod
      have htoF : (vertsList.filter (fun w => decide (Not (w = u) /\
          joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1))).toFinset =
          @Finset.filter (Fin n -> Rat) (fun w =>
            Not (w = u) /\ joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1)
            (Classical.decPred _) (finite_vertices P.sys.toLinSys).choose := by
        ext w
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq,
          hverts w, hvertsP w, StdSys.poly]
      have hcard_eq : (countNeighbors (trieBuild vertsList).1 u vertsList).1 =
          (@Finset.filter (Fin n -> Rat) (fun w =>
            Not (w = u) /\ joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1)
            (Classical.decPred _) (finite_vertices P.sys.toLinSys).choose).card := by
        rw [hcnt, <- List.toFinset_card_of_nodup hfnod, htoF]
      dsimp only
      rw [<- hcard_eq, <- hrank.1]
      exact hall u hu_mem
    . intro hall u hu_mem
      have hu : IsVertex P.sys.poly u := (hverts u).mp hu_mem
      have hcnt := countNeighbors_spec P (trieBuild vertsList).1 hagree u vertsList hnod
      have hfnod : (vertsList.filter (fun w => decide (Not (w = u) /\
          joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1))).Nodup :=
        List.Nodup.filter _ hnod
      have htoF : (vertsList.filter (fun w => decide (Not (w = u) /\
          joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1))).toFinset =
          @Finset.filter (Fin n -> Rat) (fun w =>
            Not (w = u) /\ joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1)
            (Classical.decPred _) (finite_vertices P.sys.toLinSys).choose := by
        ext w
        simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, decide_eq_true_eq,
          hverts w, hvertsP w, StdSys.poly]
      have hcard_eq := hall u hu
      dsimp only at hcard_eq
      rw [hcnt, <- List.toFinset_card_of_nodup hfnod, htoF, hrank.1]
      exact hcard_eq
  have hsteps3 := checkSimpleAux_steps_le hlook (gaussRank vertsList).1 vertsList vertsList
  have hsteps1 : (trieBuild vertsList).2 <= vertsList.length ^ 2 * (2 * n + 1) := by
    refine Nat.le_trans hlem39.2.2.1 ?_
    have hdiv : vertsList.length * (vertsList.length - 1) / 2 <= vertsList.length ^ 2 := by
      refine Nat.le_trans (Nat.div_le_self _ 2) ?_
      have hsub : vertsList.length - 1 <= vertsList.length := by omega
      calc vertsList.length * (vertsList.length - 1)
          <= vertsList.length * vertsList.length := Nat.mul_le_mul_left _ hsub
        _ = vertsList.length ^ 2 := by ring
    exact Nat.mul_le_mul_right _ hdiv
  have hsteps3' : (checkSimpleAux (trieBuild vertsList).1 (gaussRank vertsList).1
      vertsList vertsList).2 <= vertsList.length ^ 2 * (3 * n + 3) := by
    refine Nat.le_trans hsteps3 ?_
    cases hvl : vertsList.length with
    | zero => simp
    | succ m =>
      have h1 : (m + 1) * (3 * n + 2) + 1 <= (m + 1) * (3 * n + 3) := by
        calc (m + 1) * (3 * n + 2) + 1
            <= (m + 1) * (3 * n + 2) + (m + 1) := by omega
          _ = (m + 1) * (3 * n + 3) := by ring
      calc (m + 1) * ((m + 1) * (3 * n + 2) + 1)
          <= (m + 1) * ((m + 1) * (3 * n + 3)) := Nat.mul_le_mul_left _ h1
        _ = (m + 1) ^ 2 * (3 * n + 3) := by ring
  have htotal_steps : (precompAdjacency vertsList).precompSteps <=
      4 * n ^ 2 * vertsList.length + 6 * (n + 1) * vertsList.length ^ 2 := by
    dsimp only [precompAdjacency]
    have hsum13 : vertsList.length ^ 2 * (2 * n + 1) + vertsList.length ^ 2 * (3 * n + 3) <=
        6 * (n + 1) * vertsList.length ^ 2 := by
      have hcoef : (2 * n + 1) + (3 * n + 3) <= 6 * (n + 1) := by omega
      calc vertsList.length ^ 2 * (2 * n + 1) + vertsList.length ^ 2 * (3 * n + 3)
          = ((2 * n + 1) + (3 * n + 3)) * vertsList.length ^ 2 := by ring
        _ <= 6 * (n + 1) * vertsList.length ^ 2 := Nat.mul_le_mul_right _ hcoef
    calc (trieBuild vertsList).2 + (gaussRank vertsList).2 +
          (checkSimpleAux (trieBuild vertsList).1 (gaussRank vertsList).1 vertsList vertsList).2
        <= vertsList.length ^ 2 * (2 * n + 1) + 4 * n ^ 2 * vertsList.length +
            vertsList.length ^ 2 * (3 * n + 3) :=
          Nat.add_le_add (Nat.add_le_add hsteps1 hrank.2.2) hsteps3'
      _ = 4 * n ^ 2 * vertsList.length +
            (vertsList.length ^ 2 * (2 * n + 1) + vertsList.length ^ 2 * (3 * n + 3)) := by ring
      _ <= 4 * n ^ 2 * vertsList.length + 6 * (n + 1) * vertsList.length ^ 2 :=
          Nat.add_le_add_left hsum13 _
  dsimp only [precompAdjacency]
  refine And.intro hrank.1 (And.intro hsimple (And.intro hlem39.2.1
    (And.intro hrank.2.1 (And.intro htotal_steps ?_))))
  intro u v hu hv
  have hcor := cor3_7_adj_joinMap P hu hv
  have hj : (trieBuild vertsList).1.lookup (zeroPairMask u v) =
      joinMap P (Inter.inter (zeroSet {u}) (zeroSet {v})) := by
    rw [zeroPairMask_eq_finsetMask, hagree]
  have hlu_step : (trieBuild vertsList).1.lookupSteps (zeroPairMask u v) <= n + 1 := by
    have h := hlook (zeroPairMask u v)
    rwa [zeroPairMask_length] at h
  dsimp only [queryAdjacency, precompAdjacency]
  by_cases heq : vecEqb u v = true
  . have huv : u = v := (vecEqb_eq_true_iff u v).mp heq
    have hnotadj : Not (IsAdjacent P.sys.poly u v) := fun hadj => hadj.1 huv
    simp only [heq, ite_true, Option.some.injEq, reduceCtorEq]
    refine And.intro (by omega) (And.intro ?_ (And.intro (fun h => by contradiction)
      (And.intro (fun _ => hnotadj) (fun h => by contradiction))))
    intro _
    exact And.intro (Iff.intro (fun h => by contradiction) (fun hadj => absurd hadj hnotadj))
      (Iff.intro (fun _ => hnotadj) (fun _ => trivial))
  . have hne : Not (u = v) := fun huv => heq ((vecEqb_eq_true_iff u v).mpr huv)
    by_cases hc : ((trieBuild vertsList).1.lookup (zeroPairMask u v) == 1) = true
    . have hj1 : joinMap P (Inter.inter (zeroSet {u}) (zeroSet {v})) = 1 := by
        have h' : (trieBuild vertsList).1.lookup (zeroPairMask u v) = 1 := beq_iff_eq.mp hc
        rwa [hj] at h'
      by_cases hs : (checkSimpleAux (trieBuild vertsList).1 (gaussRank vertsList).1
          vertsList vertsList).1 = true
      . have hsimpP : IsSimple P.sys.poly := hsimple.mp hs
        have hadj : IsAdjacent P.sys.poly u v := hcor.2 hsimpP hne hj1
        simp only [heq, Bool.false_eq_true, ite_false, hc, ite_true, hs,
          Option.some.injEq, Bool.true_eq_false, reduceCtorEq]
        refine And.intro (by omega) (And.intro ?_ (And.intro (fun _ => hadj)
          (And.intro (fun h => by contradiction) (fun h => by contradiction))))
        intro _
        exact And.intro (Iff.intro (fun _ => hadj) (fun _ => trivial))
          (Iff.intro (fun h => by contradiction) (fun h => absurd hadj h))
      . have hnsimp : Not (IsSimple P.sys.poly) := fun hsimp => hs (hsimple.mpr hsimp)
        simp only [heq, Bool.false_eq_true, ite_false, hc, ite_true, hs, reduceCtorEq]
        refine And.intro (by omega) (And.intro ?_ (And.intro (fun h => by contradiction)
          (And.intro (fun h => by contradiction) (fun _ => hnsimp))))
        intro hsimp
        exact False.elim (hnsimp hsimp)
    . have hjn1 : Not (joinMap P (Inter.inter (zeroSet {u}) (zeroSet {v})) = 1) := by
        intro hj1
        have h' : ((trieBuild vertsList).1.lookup (zeroPairMask u v) == 1) = true := by
          rw [hj, hj1]; rfl
        exact hc h'
      have hnotadj : Not (IsAdjacent P.sys.poly u v) := fun hadj => hjn1 (hcor.1 hadj).2
      simp only [heq, Bool.false_eq_true, ite_false, hc, Bool.false_eq_true, ite_false,
        Option.some.injEq, reduceCtorEq]
      refine And.intro (by omega) (And.intro ?_ (And.intro (fun h => by contradiction)
        (And.intro (fun _ => hnotadj) (fun h => by contradiction))))
      intro _
      exact And.intro (Iff.intro (fun h => by contradiction) (fun hadj => absurd hadj hnotadj))
        (Iff.intro (fun _ => hnotadj) (fun _ => trivial))

end GaussRankAndTheorem31

end PNP.Burton12

