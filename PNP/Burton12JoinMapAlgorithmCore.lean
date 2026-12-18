/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Burton12PolytopeWitnessesCore

/-!
# Structural Section 3, Vertex-Degree Lower Bounds, and Join Map for Burton (2012)

This module develops the rational (`Rat`) polytope join theory and vertex-figure degree bounds
from Section 3 of Benjamin A. Burton, *"Complementary Vertices and Adjacency Testing in
Polytopes"* (*COCOON 2012*, LNCS 7434, pp. 507-518, `doi:10.1007/978-3-642-32241-9_43`; expanded
preprint `arXiv:1202.4045v2`, 2012) on top of `PNP.Burton12PolytopeWitnessesCore`:

1. **Affine Isomorphism Invariance, Simple Faces, Lemma 3.2, and Theorem 3.3 (`Section 1`):**
   - `PolyAffEquiv` preserving faces, affine dimension, facets, vertices, adjacency,
     simplicity, complementarity, and face joins across rational polytopes.
   - `simple_face_isSimple`: every nonempty face of a simple bounded rational polytope is
     itself a simple polytope.
   - `lem3_2_complementary_iff_faceJoin_eq_poly` (Lemma 3.2), `IsEdge`,
     `isEdge_iff_exists_isAdjacent`, and `thm3_3_edge_iff_unique_join` (Theorem 3.3).
2. **Vertex-Degree Bounds, Join Map, and Corollaries 3.7-3.8 (`Section 2`):**
   - `Polytope.card_tightRows_eq_affDim_of_card_adj_le`: vertex-figure characterization showing
     that any vertex of degree at most `d = affDim P` lies in exactly `d` facets.
   - `Polytope.simple_of_affDim_le_one` and `Polytope.card_adj_eq_affDim_of_simple_vertex`:
     automatic simplicity in dimension `<= 1` and exact vertex-degree `= d` at simple vertices.
   - `joinPairs`, `joinMap` (Definition 3.6), `cor3_7_adj_joinMap` (Corollary 3.7), and
     `cor3_8_join_simple` (Corollary 3.8).
-/

set_option autoImplicit false

namespace PNP.Burton12

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore

/-! ## Section 1: Affine Equivalence, Simple Faces, Lemma 3.2, and Theorem 3.3 -/

section StructuralSection3

/-- Affine equivalence between two sets `P <= Rat^m` and `Q <= Rat^n` given by `x |-> L x + t0`
and `y |-> R y + s0`, mutually inverse on `P` and `Q`. -/
structure PolyAffEquiv {m n : Nat} (P : Set (Fin m -> Rat)) (Q : Set (Fin n -> Rat)) where
  -- Linear part of the forward affine map.
  L : RatLM (Fin m -> Rat) (Fin n -> Rat)
  -- Translation vector of the forward affine map.
  t0 : Fin n -> Rat
  -- Linear part of the inverse affine map.
  R : RatLM (Fin n -> Rat) (Fin m -> Rat)
  -- Translation vector of the inverse affine map.
  s0 : Fin m -> Rat
  -- Forward image maps `P` into `Q`.
  fwd_mem : forall x : Fin m -> Rat, Membership.mem P x -> Membership.mem Q (L x + t0)
  -- Inverse image maps `Q` into `P`.
  inv_mem : forall y : Fin n -> Rat, Membership.mem Q y -> Membership.mem P (R y + s0)
  -- Left inverse property on `P`.
  left_inv : forall x : Fin m -> Rat, Membership.mem P x -> R (L x + t0) + s0 = x
  -- Right inverse property on `Q`.
  right_inv : forall y : Fin n -> Rat, Membership.mem Q y -> L (R y + s0) + t0 = y

/-- Forward evaluation of a `PolyAffEquiv`. -/
def PolyAffEquiv.fwd {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) (x : Fin m -> Rat) : Fin n -> Rat :=
  e.L x + e.t0

/-- Inverse evaluation of a `PolyAffEquiv`. -/
def PolyAffEquiv.inv {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) (y : Fin n -> Rat) : Fin m -> Rat :=
  e.R y + e.s0

/-- Symmetry of `PolyAffEquiv`. -/
def PolyAffEquiv.symm {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) : PolyAffEquiv Q P where
  L := e.R
  t0 := e.s0
  R := e.L
  s0 := e.t0
  fwd_mem := e.inv_mem
  inv_mem := e.fwd_mem
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Forward map is injective on `P`. -/
theorem PolyAffEquiv.fwd_injOn {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) : Set.InjOn e.fwd P := fun x1 hx1 x2 hx2 h => by
  have h1 := congrArg e.inv h
  rw [show e.inv (e.fwd x1) = x1 from e.left_inv x1 hx1,
    show e.inv (e.fwd x2) = x2 from e.left_inv x2 hx2] at h1
  exact h1

/-- Membership in `e.fwd '' F` for `F <= P`. -/
theorem PolyAffEquiv.mem_image_iff {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {F : Set (Fin m -> Rat)} (hFP : Set.Subset F P) (y : Fin n -> Rat) :
    Membership.mem (e.fwd '' F) y <-> Membership.mem Q y /\ Membership.mem F (e.inv y) := by
  constructor
  . intro hy
    cases hy with | intro x hx =>
    rw [<- hx.2]
    refine And.intro (e.fwd_mem x (hFP hx.1)) ?_
    rw [show e.inv (e.fwd x) = x from e.left_inv x (hFP hx.1)]
    exact hx.1
  . intro hy
    exact Exists.intro (e.inv y) (And.intro hy.2 (e.right_inv y hy.1))

/-- Forward image of `P` equals `Q`. -/
theorem PolyAffEquiv.image_eq {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) : e.fwd '' P = Q := by
  ext y
  rw [e.mem_image_iff Set.Subset.rfl]
  constructor
  . intro h; exact h.1
  . intro hy; exact And.intro hy (e.inv_mem y hy)

/-- `PolyAffEquiv` preserves `affDim` on any subset `F <= P`. -/
theorem PolyAffEquiv.affDim_image {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {F : Set (Fin m -> Rat)} (hFP : Set.Subset F P) :
    affDim (e.fwd '' F) = affDim F := by
  refine affDim_image_affine_eq_of_inj F e.L e.t0 (fun v hv hv0 => ?_)
  have hsub : affDir F <= Submodule.span Rat {w | Exists fun x => Membership.mem P x /\
      Exists fun y => Membership.mem P y /\ w = x - y} :=
    Submodule.span_mono (fun w hw => by
      cases hw with | intro x hx => cases hx.2 with | intro y hy =>
      exact Exists.intro x (And.intro (hFP hx.1) (Exists.intro y (And.intro (hFP hy.1) hy.2))))
  have hvP := hsub hv
  have hR : forall w, Membership.mem (affDir P) w -> e.R (e.L w) = w := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem _ h =>
      cases h with | intro x hx => cases hx.2 with | intro y hy =>
      rw [hy.2, map_sub, map_sub]
      have hl1 : e.R (e.L x + e.t0) + e.s0 = x := e.left_inv x hx.1
      have hl2 : e.R (e.L y + e.t0) + e.s0 = y := e.left_inv y hy.1
      rw [map_add] at hl1 hl2
      have h1 : e.R (e.L x) - e.R (e.L y) =
          (e.R (e.L x) + e.R e.t0 + e.s0) - (e.R (e.L y) + e.R e.t0 + e.s0) := by module
      rw [h1, hl1, hl2]
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, map_add, ha, hb]
    | smul c _ _ ha => rw [map_smul, map_smul, ha]
  have h1 := hR v hvP
  rw [hv0, map_zero] at h1
  exact h1.symm

/-- Adjoint vector pullback along a linear map `L : Rat^m -> Rat^n`. -/
def linMapTranspose {m n : Nat} (L : RatLM (Fin m -> Rat) (Fin n -> Rat))
    (c : Fin n -> Rat) : Fin m -> Rat :=
  fun i => dotProduct c (L (Pi.single i 1))

/-- Adjoint dot-product identity `dotProduct (linMapTranspose L c) x = dotProduct c (L x)`. -/
theorem linMapTranspose_dot {m n : Nat} (L : RatLM (Fin m -> Rat) (Fin n -> Rat))
    (c : Fin n -> Rat) (x : Fin m -> Rat) :
    dotProduct (linMapTranspose L c) x = dotProduct c (L x) := by
  have hx : x = Finset.univ.sum (fun i : Fin m => HSMul.hSMul (x i) (Pi.single i (1 : Rat))) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij.symm]) (fun h => absurd (Finset.mem_univ j) h)]
    simp
  conv_rhs => rw [hx]
  rw [map_sum, dotProduct_sum]
  simp only [dotProduct, linMapTranspose]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => by ring)

private theorem PolyAffEquiv.symm_image_image {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {F : Set (Fin m -> Rat)} (hFP : Set.Subset F P) :
    e.symm.fwd '' (e.fwd '' F) = F := by
  ext x
  constructor
  . intro hx
    cases hx with | intro y hy => cases hy.1 with | intro z hz =>
    have hzx : e.inv (e.fwd z) = x := by
      have hz2 := hz.2
      rw [hz2]
      exact hy.2
    rw [show e.inv (e.fwd z) = z from e.left_inv z (hFP hz.1)] at hzx
    rw [<- hzx]; exact hz.1
  . intro hx
    exact Exists.intro (e.fwd x) (And.intro (Exists.intro x (And.intro hx rfl))
      (e.left_inv x (hFP hx)))

/-- `PolyAffEquiv` maps faces of `P` to faces of `Q`. -/
theorem PolyAffEquiv.isFace_image {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {F : Set (Fin m -> Rat)} (hF : IsFace P F) :
    IsFace Q (e.fwd '' F) := by
  refine And.intro (fun y hy => (e.mem_image_iff hF.1 y).mp hy |>.1) ?_
  rcases hF.2 with rfl | hex
  . exact Or.inl (Set.image_empty _)
  . cases hex with | intro c hc => cases hc with | intro delta hcd =>
    let c' := linMapTranspose e.R c
    let delta' := delta - dotProduct c e.s0
    refine Or.inr (Exists.intro c' (Exists.intro delta' (And.intro ?_ ?_)))
    . intro y hyQ
      have hc' : dotProduct c' y = dotProduct c (e.inv y) - dotProduct c e.s0 := by
        dsimp only [c', PolyAffEquiv.inv]
        rw [linMapTranspose_dot, dotProduct_add]; ring
      rw [hc']
      linarith [hcd.1 (e.inv y) (e.inv_mem y hyQ)]
    . ext y
      rw [e.mem_image_iff hF.1 y]
      simp only [Set.mem_ofPred_eq]
      have hc' : dotProduct c' y = dotProduct c (e.inv y) - dotProduct c e.s0 := by
        dsimp only [c', PolyAffEquiv.inv]
        rw [linMapTranspose_dot, dotProduct_add]; ring
      constructor
      . intro hy
        have him := hy.2
        rw [hcd.2] at him
        refine And.intro hy.1 ?_
        rw [hc', him.2]
      . intro hy
        refine And.intro hy.1 ?_
        rw [hcd.2]
        refine And.intro (e.inv_mem y hy.1) ?_
        rw [hc'] at hy
        dsimp only [delta'] at hy
        linarith

/-- `PolyAffEquiv` preserves `IsFace` in both directions when `F <= P`. -/
theorem PolyAffEquiv.isFace_image_iff {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {F : Set (Fin m -> Rat)} (hFP : Set.Subset F P) :
    IsFace Q (e.fwd '' F) <-> IsFace P F := by
  constructor
  . intro hQ
    have hback := e.symm.isFace_image hQ
    rwa [e.symm_image_image hFP] at hback
  . exact e.isFace_image

private theorem PolyAffEquiv.image_symm_image {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {G : Set (Fin n -> Rat)} (hGQ : Set.Subset G Q) :
    e.fwd '' (e.symm.fwd '' G) = G :=
  e.symm.symm_image_image hGQ

/-- `PolyAffEquiv` preserves `IsFacet`. -/
theorem PolyAffEquiv.isFacet_image_iff {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {F : Set (Fin m -> Rat)} (hFP : Set.Subset F P) :
    IsFacet Q (e.fwd '' F) <-> IsFacet P F := by
  have him_ne : (e.fwd '' F).Nonempty <-> F.Nonempty := Set.image_nonempty
  have him_ss : (e.fwd '' F < Q) <-> (F < P) := by
    rw [Set.ssubset_iff_subset_ne, Set.ssubset_iff_subset_ne]
    constructor
    . intro h
      refine And.intro hFP (fun heq => h.2 ?_)
      rw [heq]; exact e.image_eq
    . intro h
      refine And.intro (fun y hy => (e.mem_image_iff hFP y).mp hy |>.1) (fun heq => h.2 ?_)
      ext x
      constructor
      . intro hx; exact hFP hx
      . intro hxP
        have hm : Membership.mem (e.fwd '' F) (e.fwd x) := by rw [heq]; exact e.fwd_mem x hxP
        have hmx := ((e.mem_image_iff hFP (e.fwd x)).mp hm).2
        rwa [show e.inv (e.fwd x) = x from e.left_inv x hxP] at hmx
  have hdim_F := e.affDim_image hFP
  have hdim_P := e.affDim_image (Set.Subset.rfl : Set.Subset P P)
  rw [e.image_eq] at hdim_P
  constructor
  . intro h
    have hdim := h.2.2.2
    rw [hdim_F, hdim_P] at hdim
    exact And.intro (him_ne.mp h.1) (And.intro (him_ss.mp h.2.1)
      (And.intro ((e.isFace_image_iff hFP).mp h.2.2.1) hdim))
  . intro h
    have hdim := h.2.2.2
    rw [<- hdim_F, <- hdim_P] at hdim
    exact And.intro (him_ne.mpr h.1) (And.intro (him_ss.mpr h.2.1)
      (And.intro ((e.isFace_image_iff hFP).mpr h.2.2.1) hdim))

/-- `PolyAffEquiv` preserves `IsVertex` on `x in P`. -/
theorem PolyAffEquiv.isVertex_iff {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {x : Fin m -> Rat} (hx : Membership.mem P x) :
    IsVertex Q (e.fwd x) <-> IsVertex P x := by
  have him : e.fwd '' ({x} : Set (Fin m -> Rat)) = {e.fwd x} := Set.image_singleton
  have hf := e.isFace_image_iff (Set.singleton_subset_iff.mpr hx)
  rw [him] at hf
  constructor
  . intro h; exact And.intro hx (hf.mp h.2)
  . intro h; exact And.intro (e.fwd_mem x hx) (hf.mpr h.2)

/-- `PolyAffEquiv` preserves `IsAdjacent` on `u, v in P`. -/
theorem PolyAffEquiv.isAdjacent_iff {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {u v : Fin m -> Rat} (hu : Membership.mem P u) (hv : Membership.mem P v)
    (hPconv : Convex Rat P) :
    IsAdjacent Q (e.fwd u) (e.fwd v) <-> IsAdjacent P u v := by
  have him : e.fwd '' convexHull Rat ({u, v} : Set (Fin m -> Rat)) =
      convexHull Rat ({e.fwd u, e.fwd v} : Set (Fin n -> Rat)) := by
    have haff : forall (a b : Rat) (x y : Fin m -> Rat), a + b = 1 ->
        e.fwd (HSMul.hSMul a x + HSMul.hSMul b y) =
          HSMul.hSMul a (e.fwd x) + HSMul.hSMul b (e.fwd y) := fun a b x y hab => by
      dsimp only [PolyAffEquiv.fwd]
      rw [map_add, map_smul, map_smul]
      calc HSMul.hSMul a (e.L x) + HSMul.hSMul b (e.L y) + e.t0 =
            HSMul.hSMul a (e.L x) + HSMul.hSMul b (e.L y) + HSMul.hSMul (a + b) e.t0 := by
              rw [hab, one_smul]
        _ = HSMul.hSMul a (e.L x + e.t0) + HSMul.hSMul b (e.L y + e.t0) := by module
    apply Set.Subset.antisymm
    . rw [Set.image_subset_iff]
      refine convexHull_min (fun z hz => subset_convexHull Rat _ ?_) (fun x hx y hy a b ha hb hab => ?_)
      . rcases hz with rfl | rfl; simp; simp
      . change Membership.mem (convexHull Rat ({e.fwd u, e.fwd v} : Set (Fin n -> Rat)))
          (e.fwd (HSMul.hSMul a x + HSMul.hSMul b y))
        rw [haff a b x y hab]
        exact (convex_convexHull Rat _) hx hy ha hb hab
    . refine convexHull_min (fun z hz => ?_) (fun x hx y hy a b ha hb hab => ?_)
      . rcases hz with rfl | rfl
        . exact Exists.intro u (And.intro (subset_convexHull Rat _ (by simp)) rfl)
        . exact Exists.intro v (And.intro (subset_convexHull Rat _ (by simp)) rfl)
      . cases hx with | intro x1 hx1 => cases hy with | intro y1 hy1 =>
        refine Exists.intro (HSMul.hSMul a x1 + HSMul.hSMul b y1)
          (And.intro ((convex_convexHull Rat _) hx1.1 hy1.1 ha hb hab) ?_)
        rw [haff a b x1 y1 hab, hx1.2, hy1.2]
  have hsub : Set.Subset (convexHull Rat ({u, v} : Set (Fin m -> Rat))) P :=
    convexHull_min (fun z hz => by rcases hz with rfl | rfl; exact hu; exact hv) hPconv
  have hf := e.isFace_image_iff hsub
  rw [him] at hf
  have hne : (Not (e.fwd u = e.fwd v)) <-> (Not (u = v)) :=
    Iff.intro (fun h heq => h (congrArg e.fwd heq)) (fun h heq => h (e.fwd_injOn hu hv heq))
  change (Not (e.fwd u = e.fwd v) /\ IsVertex Q (e.fwd u) /\ IsVertex Q (e.fwd v) /\
      IsFace Q (convexHull Rat ({e.fwd u, e.fwd v} : Set (Fin n -> Rat)))) <->
    (Not (u = v) /\ IsVertex P u /\ IsVertex P v /\
      IsFace P (convexHull Rat ({u, v} : Set (Fin m -> Rat))))
  rw [hne, e.isVertex_iff hu, e.isVertex_iff hv, hf]

/-- `PolyAffEquiv` preserves `IsSimple` and `affDim`. -/
theorem PolyAffEquiv.isSimple_iff {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) :
    (IsSimple Q <-> IsSimple P) /\ affDim Q = affDim P := by
  classical
  have hdim_eq : affDim Q = affDim P := by
    have h := e.affDim_image (Set.Subset.rfl : Set.Subset P P)
    rwa [e.image_eq] at h
  refine And.intro (Iff.intro ?_ ?_) hdim_eq
  . intro hQ v hv
    have hvQ : IsVertex Q (e.fwd v) := (e.isVertex_iff hv.1).mpr hv
    cases hQ (e.fwd v) hvQ with | intro fs hfs =>
    let pull (G : Set (Fin n -> Rat)) : Set (Fin m -> Rat) := e.symm.fwd '' (Inter.inter G Q)
    let fs' := fs.image pull
    have hinj : Set.InjOn pull (fs : Set (Set (Fin n -> Rat))) := fun G1 hG1 G2 hG2 heq => by
      have h1 := ((hfs.2 G1).mp hG1).1.2.1.subset
      have h2 := ((hfs.2 G2).mp hG2).1.2.1.subset
      have hpull : e.symm.fwd '' G1 = e.symm.fwd '' G2 := by
        simpa only [pull, Set.inter_eq_left.mpr h1, Set.inter_eq_left.mpr h2] using heq
      have hfwd := congrArg (fun S => e.fwd '' S) hpull
      rwa [e.image_symm_image h1, e.image_symm_image h2] at hfwd
    refine Exists.intro fs' (And.intro ?_ (fun F => ?_))
    . rw [Finset.card_image_of_injOn hinj, hfs.1, hdim_eq]
    . constructor
      . intro hF
        cases Finset.mem_image.mp hF with | intro G hG =>
        have hGF := (hfs.2 G).mp hG.1
        have hFeq : F = e.symm.fwd '' G := by
          rw [<- hG.2]; dsimp only [pull]; rw [Set.inter_eq_left.mpr hGF.1.2.1.subset]
        rw [hFeq]
        refine And.intro ((e.symm.isFacet_image_iff hGF.1.2.1.subset).mpr hGF.1) ?_
        exact Exists.intro (e.fwd v) (And.intro hGF.2 (e.left_inv v hv.1))
      . intro hF
        have hGF : IsFacet Q (e.fwd '' F) := (e.isFacet_image_iff hF.1.2.1.subset).mpr hF.1
        have hGv : Membership.mem (e.fwd '' F) (e.fwd v) := Exists.intro v (And.intro hF.2 rfl)
        have hmem : Membership.mem fs (e.fwd '' F) := (hfs.2 _).mpr (And.intro hGF hGv)
        refine Finset.mem_image.mpr (Exists.intro (e.fwd '' F) (And.intro hmem ?_))
        dsimp only [pull]
        rw [Set.inter_eq_left.mpr hGF.2.1.subset, e.symm_image_image hF.1.2.1.subset]
  . intro hP y hy
    have hyP : IsVertex P (e.inv y) := (e.symm.isVertex_iff hy.1).mpr hy
    cases hP (e.inv y) hyP with | intro fs hfs =>
    let push (F : Set (Fin m -> Rat)) : Set (Fin n -> Rat) := e.fwd '' (Inter.inter F P)
    let fs' := fs.image push
    have hinj : Set.InjOn push (fs : Set (Set (Fin m -> Rat))) := fun F1 hF1 F2 hF2 heq => by
      have h1 := ((hfs.2 F1).mp hF1).1.2.1.subset
      have h2 := ((hfs.2 F2).mp hF2).1.2.1.subset
      have hpush : e.fwd '' F1 = e.fwd '' F2 := by
        simpa only [push, Set.inter_eq_left.mpr h1, Set.inter_eq_left.mpr h2] using heq
      have hback := congrArg (fun S => e.symm.fwd '' S) hpush
      rwa [e.symm_image_image h1, e.symm_image_image h2] at hback
    refine Exists.intro fs' (And.intro ?_ (fun G => ?_))
    . rw [Finset.card_image_of_injOn hinj, hfs.1, hdim_eq]
    . constructor
      . intro hG
        cases Finset.mem_image.mp hG with | intro F hF =>
        have hFP := (hfs.2 F).mp hF.1
        have hGeq : G = e.fwd '' F := by
          rw [<- hF.2]; dsimp only [push]; rw [Set.inter_eq_left.mpr hFP.1.2.1.subset]
        rw [hGeq]
        refine And.intro ((e.isFacet_image_iff hFP.1.2.1.subset).mpr hFP.1) ?_
        exact Exists.intro (e.inv y) (And.intro hFP.2 (e.right_inv y hy.1))
      . intro hG
        have hFG : IsFacet P (e.symm.fwd '' G) := (e.symm.isFacet_image_iff hG.1.2.1.subset).mpr hG.1
        have hFy : Membership.mem (e.symm.fwd '' G) (e.inv y) := Exists.intro y (And.intro hG.2 rfl)
        have hmem : Membership.mem fs (e.symm.fwd '' G) := (hfs.2 _).mpr (And.intro hFG hFy)
        refine Finset.mem_image.mpr (Exists.intro (e.symm.fwd '' G) (And.intro hmem ?_))
        dsimp only [push]
        rw [Set.inter_eq_left.mpr hFG.2.1.subset, e.image_symm_image hG.1.2.1.subset]

/-- `PolyAffEquiv` preserves `Complementary`. -/
theorem PolyAffEquiv.complementary_iff {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {u v : Fin m -> Rat} (hu : Membership.mem P u) (hv : Membership.mem P v) :
    Complementary Q (e.fwd u) (e.fwd v) <-> Complementary P u v := by
  rw [Complementary, Complementary, e.isVertex_iff hu, e.isVertex_iff hv]
  refine and_congr_right (fun _ => and_congr_right (fun _ => not_congr ?_))
  constructor
  . intro hex
    cases hex with | intro G hG =>
    refine Exists.intro (e.symm.fwd '' G)
      (And.intro ((e.symm.isFacet_image_iff hG.1.2.1.subset).mpr hG.1) ?_)
    exact And.intro (Exists.intro (e.fwd u) (And.intro hG.2.1 (e.left_inv u hu)))
      (Exists.intro (e.fwd v) (And.intro hG.2.2 (e.left_inv v hv)))
  . intro hex
    cases hex with | intro F hF =>
    refine Exists.intro (e.fwd '' F)
      (And.intro ((e.isFacet_image_iff hF.1.2.1.subset).mpr hF.1) ?_)
    exact And.intro (Exists.intro u (And.intro hF.2.1 rfl))
      (Exists.intro v (And.intro hF.2.2 rfl))

/-- `PolyAffEquiv` commutes with `faceJoin` for subsets `A, B <= P`. -/
theorem PolyAffEquiv.faceJoin_image {m n : Nat} {P : Set (Fin m -> Rat)} {Q : Set (Fin n -> Rat)}
    (e : PolyAffEquiv P Q) {A B : Set (Fin m -> Rat)} (hAP : Set.Subset A P) (hBP : Set.Subset B P) :
    faceJoin Q (e.fwd '' A) (e.fwd '' B) = e.fwd '' (faceJoin P A B) := by
  ext y
  rw [e.mem_image_iff (fun _ hx => hx.1) y]
  simp only [faceJoin, Set.mem_ofPred_eq]
  constructor
  . intro h
    refine And.intro h.1 (And.intro (e.inv_mem y h.1) (fun H hH hAH hBH => ?_))
    have hHQ : IsFace Q (e.fwd '' H) := (e.isFace_image_iff hH.1).mpr hH
    have hAQ : Set.Subset (e.fwd '' A) (e.fwd '' H) := Set.image_mono hAH
    have hBQ : Set.Subset (e.fwd '' B) (e.fwd '' H) := Set.image_mono hBH
    have hyH := h.2 (e.fwd '' H) hHQ hAQ hBQ
    exact ((e.mem_image_iff hH.1 y).mp hyH).2
  . intro h
    refine And.intro h.1 (fun G hG hAG hBG => ?_)
    have hGP : IsFace P (e.symm.fwd '' G) := (e.symm.isFace_image_iff hG.1).mpr hG
    have hAP' : Set.Subset A (e.symm.fwd '' G) := fun a ha =>
      Exists.intro (e.fwd a) (And.intro (hAG (Exists.intro a (And.intro ha rfl))) (e.left_inv a (hAP ha)))
    have hBP' : Set.Subset B (e.symm.fwd '' G) := fun b hb =>
      Exists.intro (e.fwd b) (And.intro (hBG (Exists.intro b (And.intro hb rfl))) (e.left_inv b (hBP hb)))
    have hyG := h.2.2 (e.symm.fwd '' G) hGP hAP' hBP'
    cases hyG with | intro z hz =>
    have hze : z = y := by
      have hz2 := congrArg e.fwd hz.2
      dsimp only [PolyAffEquiv.fwd, PolyAffEquiv.symm, PolyAffEquiv.inv] at hz2
      rwa [e.right_inv z (hG.1 hz.1), e.right_inv y h.1] at hz2
    rw [<- hze]; exact hz.1

/-- For a simple vertex `v` of `P : Polytope n` and any subset `K <= tightRows P.sys v`, the
kernel subspace `P.kerRows K` has `finrank = (tightRows P.sys v \ K).card`. -/
theorem Polytope.finrank_kerRows_eq_sdiff_card {n : Nat} (P : Polytope n) {v : Fin n -> Rat}
    (hv : IsVertex P.sys.poly v) (hdeg : (tightRows P.sys v).card = affDim P.sys.poly)
    {K : Finset (Fin P.q)} (hK : K <= tightRows P.sys v) :
    Module.finrank Rat (P.kerRows K) = (tightRows P.sys v \ K).card := by
  classical
  let iso := P.simpleVertexIso hv hdeg
  let S : Type := { j : tightRows P.sys v // Not (Membership.mem K j.1) }
  let L : RatLM (P.kerRows K) (S -> Rat) :=
    { toFun := fun w j => (iso w.1) j.1
      map_add' := fun a b => by ext j; exact congrFun (iso.map_add a.1 b.1) j.1
      map_smul' := fun c a => by ext j; exact congrFun (iso.map_smul c a.1) j.1 }
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply Subtype.ext
    change w.1 = 0
    apply iso.injective
    rw [map_zero]
    ext j
    by_cases hj : Membership.mem K j.1
    . exact w.2 j.1 hj
    . exact congrFun hw (Subtype.mk j hj)
  have hLsurj : Function.Surjective L := fun f => by
    let target : tightRows P.sys v -> Rat := fun j =>
      if h : Membership.mem K j.1 then 0 else f (Subtype.mk j h)
    let u := iso.symm target
    have huK : Membership.mem (P.kerRows K) u := fun i hi => by
      have hm : Membership.mem (tightRows P.sys v) i := hK hi
      have h1 : (iso u) (Subtype.mk i hm) = target (Subtype.mk i hm) :=
        congrFun (LinearEquiv.apply_symm_apply iso target) (Subtype.mk i hm)
      change dotProduct (P.sys.B i) u.1 = target (Subtype.mk i hm) at h1
      dsimp only [target] at h1
      simp only [hi, dite_true] at h1
      exact h1
    refine Exists.intro (Subtype.mk u huK) ?_
    ext j
    dsimp only [L]
    change (iso u) j.1 = f j
    have h1 : (iso u) j.1 = target j.1 :=
      congrFun (LinearEquiv.apply_symm_apply iso target) j.1
    rw [h1]
    dsimp only [target]
    simp only [j.2, dite_false]
    rfl
  let eKS : RatLE (P.kerRows K) (S -> Rat) := LinearEquiv.ofBijective L (And.intro hLinj hLsurj)
  have hcardS : Fintype.card S = (tightRows P.sys v \ K).card := by
    rw [<- Finset.card_univ]
    refine Finset.card_bij (fun j _ => j.1.1)
      (fun j _ => Finset.mem_sdiff.mpr (And.intro j.1.2 j.2))
      (fun j1 _ j2 _ heq => Subtype.ext (Subtype.ext heq))
      (fun k hk => by
        have hk' := Finset.mem_sdiff.mp hk
        exact Exists.intro (Subtype.mk (Subtype.mk k hk'.1) hk'.2)
          (Exists.intro (Finset.mem_univ _) rfl))
  calc Module.finrank Rat (P.kerRows K) = Module.finrank Rat (S -> Rat) := eKS.finrank_eq
    _ = Fintype.card S := Module.finrank_pi Rat
    _ = (tightRows P.sys v \ K).card := hcardS

/-- Every nonempty face `F` of a simple bounded rational `Polytope n` is simple (`IsSimple F`). -/
theorem Polytope.simple_face_isSimple {n : Nat} (P : Polytope n) (hsimp : IsSimple P.sys.poly)
    {F : Set (Fin n -> Rat)} (hF : IsFace P.sys.poly F) (hFne : F.Nonempty) : IsSimple F := by
  classical
  let J := faceTightRows P.sys F
  have hrelF := P.faceRelInt hF hFne
  have hFeq := face_eq_inter_faceTightRows P.sys hF hFne
  intro v hvF
  have hvP : IsVertex P.sys.poly v := ((isVertex_face_iff P.sys hF v).mp hvF).1
  have hvInF : Membership.mem F v := ((isVertex_face_iff P.sys hF v).mp hvF).2
  have hdeg : (tightRows P.sys v).card = affDim P.sys.poly := (P.isSimple_iff.mp hsimp) v hvP
  have hJ_sub : J <= tightRows P.sys v := fun j hj =>
    mem_tightRows_iff.mpr ((mem_faceTightRows_iff.mp hj) v hvInF)
  have hdimF : affDim F = (tightRows P.sys v \ J).card := by
    rw [hrelF.2.2, P.finrank_kerRows_eq_sdiff_card hvP hdeg hJ_sub]
  let iso := P.simpleVertexIso hvP hdeg
  let Gi (i : Fin P.q) : Set (Fin n -> Rat) :=
    { x | Membership.mem F x /\ (P.sys.B.mulVec x) i = P.sys.d i }
  have hray : forall i : Fin P.q, Membership.mem (tightRows P.sys v \ J) i ->
      Exists fun y : Fin n -> Rat =>
        Membership.mem F y /\ (P.sys.B.mulVec y) i < P.sys.d i /\
        (forall k : Fin P.q, Membership.mem (tightRows P.sys v) k -> Not (k = i) ->
          (P.sys.B.mulVec y) k = P.sys.d k) := by
    intro i hi
    have hi_tv : Membership.mem (tightRows P.sys v) i := (Finset.mem_sdiff.mp hi).1
    let target : tightRows P.sys v -> Rat := fun m => if m.1 = i then -1 else 0
    let eSub := iso.symm target
    have he_app : forall m : tightRows P.sys v, dotProduct (P.sys.B m.1) eSub.1 = target m := fun m =>
      congrFun (LinearEquiv.apply_symm_apply iso target) m
    have hcone : forall k : Fin P.q, (P.sys.B.mulVec v) k = P.sys.d k ->
        (P.sys.B.mulVec eSub.1) k <= 0 := fun k hk => by
      have hm := mem_tightRows_iff.mpr hk
      have h1 : (P.sys.B.mulVec eSub.1) k = target (Subtype.mk k hm) := he_app (Subtype.mk k hm)
      rw [h1]
      dsimp only [target]
      by_cases hki : k = i
      . simp only [hki, ite_true]; norm_num
      . simp only [hki, ite_false]; exact le_rfl
    cases P.exists_pos_step_mem hvP.1 eSub.2 hcone with | intro eps heps =>
    let y := v + HSMul.hSMul eps eSub.1
    have hy_other : forall k : Fin P.q, Membership.mem (tightRows P.sys v) k -> Not (k = i) ->
        (P.sys.B.mulVec y) k = P.sys.d k := fun k hk hki => by
      have h1 : (P.sys.B.mulVec eSub.1) k = 0 := by
        have ha := he_app (Subtype.mk k hk)
        change (P.sys.B.mulVec eSub.1) k = target (Subtype.mk k hk) at ha
        dsimp only [target] at ha
        simpa only [hki, ite_false] using ha
      dsimp only [y]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mem_tightRows_iff.mp hk, h1, mul_zero, add_zero]
    have hyF : Membership.mem F y := by
      rw [hFeq]
      refine And.intro heps.2 (fun j hj => hy_other j (hJ_sub hj) (fun hji =>
        (Finset.mem_sdiff.mp hi).2 (by rw [<- hji]; exact hj)))
    have hy_lt : (P.sys.B.mulVec y) i < P.sys.d i := by
      have h1 : (P.sys.B.mulVec eSub.1) i = -1 := by
        have ha := he_app (Subtype.mk i hi_tv)
        change (P.sys.B.mulVec eSub.1) i = target (Subtype.mk i hi_tv) at ha
        dsimp only [target] at ha
        simpa only [ite_true] using ha
      dsimp only [y]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mem_tightRows_iff.mp hi_tv, h1]
      linarith [heps.1]
    exact Exists.intro y (And.intro hyF (And.intro hy_lt hy_other))
  have hGi_facet : forall i : Fin P.q, Membership.mem (tightRows P.sys v \ J) i ->
      IsFacet F (Gi i) := by
    intro i hi
    have hi_tv : Membership.mem (tightRows P.sys v) i := (Finset.mem_sdiff.mp hi).1
    have hi_notJ : Not (Membership.mem J i) := (Finset.mem_sdiff.mp hi).2
    have hvGi : Membership.mem (Gi i) v := And.intro hvInF (mem_tightRows_iff.mp hi_tv)
    have hGi_faceF : IsFace F (Gi i) := by
      refine And.intro (fun _ hx => hx.1)
        (Or.inr (Exists.intro (P.sys.B i) (Exists.intro (P.sys.d i)
          (And.intro (fun x hx => (hF.1 hx).2 i) rfl))))
    have hGi_faceP : IsFace P.sys.poly (Gi i) := isFace_trans P.sys hF hGi_faceF
    have hGi_ss : Gi i < F := by
      rw [Set.ssubset_iff_subset_ne]
      refine And.intro (fun _ hx => hx.1) (fun heq => hi_notJ ?_)
      rw [mem_faceTightRows_iff]
      intro x hxF
      have hxGi : Membership.mem (Gi i) x := by rw [heq]; exact hxF
      exact hxGi.2
    have hJGi : faceTightRows P.sys (Gi i) = insert i J := by
      apply Finset.Subset.antisymm
      . intro k hk
        have hk_tv : Membership.mem (tightRows P.sys v) k :=
          mem_tightRows_iff.mpr ((mem_faceTightRows_iff.mp hk) v hvGi)
        by_cases hki : k = i
        . rw [hki]; exact Finset.mem_insert_self i J
        . apply Finset.mem_insert_of_mem
          by_contra hk_notJ
          cases hray k (Finset.mem_sdiff.mpr (And.intro hk_tv hk_notJ)) with | intro yk hyk =>
          have hyk_Gi : Membership.mem (Gi i) yk :=
            And.intro hyk.1 (hyk.2.2 i hi_tv (Ne.symm hki))
          exact ne_of_lt hyk.2.1 ((mem_faceTightRows_iff.mp hk) yk hyk_Gi)
      . intro k hk
        rw [mem_faceTightRows_iff]
        intro x hxGi
        rcases Finset.mem_insert.mp hk with rfl | hkJ
        . exact hxGi.2
        . exact (mem_faceTightRows_iff.mp hkJ) x hxGi.1
    have hrelGi := P.faceRelInt hGi_faceP (Exists.intro v hvGi)
    have hins_sub : insert i J <= tightRows P.sys v :=
      Finset.insert_subset_iff.mpr (And.intro hi_tv hJ_sub)
    have hdimGi : affDim (Gi i) = (tightRows P.sys v \ insert i J).card := by
      rw [hrelGi.2.2, hJGi, P.finrank_kerRows_eq_sdiff_card hvP hdeg hins_sub]
    have hcard_sd : (tightRows P.sys v \ insert i J).card + 1 = (tightRows P.sys v \ J).card := by
      have heq_sd : tightRows P.sys v \ insert i J = (tightRows P.sys v \ J).erase i := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      rw [heq_sd]
      exact Finset.card_erase_add_one hi
    refine And.intro (Exists.intro v hvGi) (And.intro hGi_ss (And.intro hGi_faceF ?_))
    rw [hdimGi, hdimF]
    exact hcard_sd
  have hinj_Gi : Set.InjOn Gi ((tightRows P.sys v \ J : Finset (Fin P.q)) : Set (Fin P.q)) := by
    intro i1 hi1 i2 hi2 heq
    by_contra hne
    cases hray i1 (Finset.mem_coe.mp hi1) with | intro y1 hy1 =>
    have hy1_2 : Membership.mem (Gi i2) y1 :=
      And.intro hy1.1 (hy1.2.2 i2 (Finset.mem_sdiff.mp (Finset.mem_coe.mp hi2)).1 (Ne.symm hne))
    rw [<- heq] at hy1_2
    exact ne_of_lt hy1.2.1 hy1_2.2
  refine Exists.intro ((tightRows P.sys v \ J).image Gi) (And.intro ?_ (fun G => ?_))
  . rw [Finset.card_image_of_injOn hinj_Gi, hdimF]
  . constructor
    . intro hG
      cases Finset.mem_image.mp hG with | intro i hi =>
      rw [<- hi.2]
      exact And.intro (hGi_facet i hi.1) (And.intro hvInF (mem_tightRows_iff.mp (Finset.mem_sdiff.mp hi.1).1))
    . intro hG
      have hG_faceP : IsFace P.sys.poly G := isFace_trans P.sys hF hG.1.2.2.1
      have hvG := hG.2
      have hJG_sub : faceTightRows P.sys G <= tightRows P.sys v := fun k hk =>
        mem_tightRows_iff.mpr ((mem_faceTightRows_iff.mp hk) v hvG)
      have hJ_le_JG : J <= faceTightRows P.sys G := fun k hk =>
        mem_faceTightRows_iff.mpr (fun x hxG => (mem_faceTightRows_iff.mp hk) x (hG.1.2.1.subset hxG))
      have hne_JG : Not (faceTightRows P.sys G = J) := fun heq => by
        have hGe := face_eq_inter_faceTightRows P.sys hG_faceP (Exists.intro v hvG)
        rw [heq] at hGe
        exact hG.1.2.1.ne (hGe.trans hFeq.symm)
      have hdiff : (faceTightRows P.sys G \ J).Nonempty :=
        Finset.nonempty_of_ne_empty (fun hemp =>
          hne_JG (Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hemp) hJ_le_JG))
      cases hdiff with | intro i hi =>
      have hi_sdiff := Finset.mem_sdiff.mp hi
      have hi_tv : Membership.mem (tightRows P.sys v \ J) i :=
        Finset.mem_sdiff.mpr (And.intro (hJG_sub hi_sdiff.1) hi_sdiff.2)
      have hsub_Gi : Set.Subset G (Gi i) := fun x hxG =>
        And.intro (hG.1.2.1.subset hxG) ((mem_faceTightRows_iff.mp hi_sdiff.1) x hxG)
      have hGeq : G = Gi i := facet_subset_eq hG.1 (hGi_facet i hi_tv) hsub_Gi
      exact Finset.mem_image.mpr (Exists.intro i (And.intro hi_tv hGeq.symm))

/-- Simple-face heredity for any bounded rational polyhedron `P`. -/
theorem simple_face_isSimple {n : Nat} {P F : Set (Fin n -> Rat)}
    (hrat : IsRationalPolyhedron P) (hbnd : IsBounded P) (hsimp : IsSimple P)
    (hF : IsFace P F) (hFne : F.Nonempty) : IsSimple F := by
  cases Polytope.ofRational hrat (Exists.intro hFne.some (hF.1 hFne.some_mem)) hbnd with | mk Q hQ =>
  have hFQ : IsFace Q.sys.poly F := by rwa [hQ]
  have hsimpQ : IsSimple Q.sys.poly := by rwa [hQ]
  exact Q.simple_face_isSimple hsimpQ hFQ hFne

/-- Lemma 3.2: Distinct vertices `u != v` of a bounded rational polyhedron `P` are complementary
if and only if `faceJoin P {u} {v} = P`. -/
theorem lem3_2_complementary_iff_faceJoin_eq_poly {n : Nat} {P : Set (Fin n -> Rat)}
    (hrat : IsRationalPolyhedron P) (hbnd : IsBounded P)
    {u v : Fin n -> Rat} (hu : IsVertex P u) (hv : IsVertex P v) (_hne : Not (u = v)) :
    Complementary P u v <-> faceJoin P {u} {v} = P := by
  cases Polytope.ofRational hrat (Exists.intro u hu.1) hbnd with | mk Q hQ =>
  rw [<- hQ] at hu hv; rw [<- hQ]
  constructor
  . intro hc
    by_contra hne_join
    have hj_face := faceJoin_isFace Q.sys
      (Set.singleton_subset_iff.mpr hu.1) (Set.singleton_subset_iff.mpr hv.1)
    have hj_ne : (faceJoin Q.sys.poly {u} {v}).Nonempty :=
      Exists.intro u (subset_faceJoin_left (Set.singleton_subset_iff.mpr hu.1) rfl)
    cases exists_facet_superset Q hj_face hj_ne hne_join with | intro i hi =>
    exact hc.2.2 (Exists.intro (Q.facet i) (And.intro (Q.facet_isFacet i)
      (And.intro (hi (subset_faceJoin_left (Set.singleton_subset_iff.mpr hu.1) rfl))
        (hi (subset_faceJoin_right (Set.singleton_subset_iff.mpr hv.1) rfl)))))
  . intro hj
    refine And.intro hu (And.intro hv (fun hex => ?_))
    cases hex with | intro F hF =>
    have hsub := faceJoin_minimal hF.1.2.2.1
      (Set.singleton_subset_iff.mpr hF.2.1) (Set.singleton_subset_iff.mpr hF.2.2)
    rw [hj] at hsub
    exact hF.1.2.1.ne (Set.Subset.antisymm hF.1.2.1.subset hsub)

/-- A face `F` of `P` is an edge when it is a `1`-dimensional nonempty face. -/
def IsEdge {n : Nat} (P F : Set (Fin n -> Rat)) : Prop :=
  IsFace P F /\ F.Nonempty /\ affDim F = 1

/-- Every edge of a bounded rational polyhedron `P` is the convex hull of a unique pair of
adjacent vertices `{u, v}`, and conversely `convexHull Rat {u, v}` is an edge whenever
`IsAdjacent P u v`. -/
theorem isEdge_iff_exists_isAdjacent {n : Nat} {P F : Set (Fin n -> Rat)}
    (hrat : IsRationalPolyhedron P) (hbnd : IsBounded P) :
    IsEdge P F <->
      Exists fun u : Fin n -> Rat => Exists fun v : Fin n -> Rat =>
        IsAdjacent P u v /\ F = convexHull Rat ({u, v} : Set (Fin n -> Rat)) := by
  constructor
  . intro hE
    have hF := hE.1
    have hFne := hE.2.1
    have hdimF := hE.2.2
    cases Polytope.ofRational hrat (Exists.intro hFne.some (hF.1 hFne.some_mem)) hbnd with | mk Q hQ =>
    rw [<- hQ] at hF; rw [<- hQ]
    cases facePolytope Q hF hFne with | mk QF hQF =>
    have hne_dir : Not (affDir F = Bot.bot) := fun hbot => by
      have h0 : affDim F = 0 := by unfold affDim; rw [hbot, finrank_bot]
      omega
    have hex_e : Exists fun e : Fin n -> Rat => Membership.mem (affDir F) e /\ Not (e = 0) := by
      by_contra hno
      apply hne_dir
      rw [eq_bot_iff]
      intro e he
      by_contra he0
      exact hno (Exists.intro e (And.intro he he0))
    cases hex_e with | intro e he =>
    have hee : 0 < dotProduct e e := dotProduct_self_pos he.2
    have hspan_e : Submodule.span Rat ({e} : Set (Fin n -> Rat)) = affDir F := by
      apply Submodule.eq_of_le_of_finrank_eq
      . exact Submodule.span_le.mpr (fun z hz => by rw [Set.mem_singleton_iff.mp hz]; exact he.1)
      . rw [finrank_span_singleton he.2]; exact hdimF.symm
    cases finite_vertices QF.sys with | intro verts hverts =>
    have hverts_ne : verts.Nonempty := by
      cases QF.exists_vertex_in_face (isFace_self QF.sys.poly) QF.nonempty with | intro v0 hv0 =>
      exact Exists.intro v0 ((hverts v0).mpr hv0.1)
    cases Finset.exists_min_image verts (fun w => dotProduct e w) hverts_ne with | intro u0 hu0 =>
    cases Finset.exists_max_image verts (fun w => dotProduct e w) hverts_ne with | intro v0 hv0 =>
    have hF_conv := bounded_polyhedron_eq_conv_vertices QF.sys QF.nonempty QF.bounded
    rw [hQF] at hF_conv
    have hverts_set : {v | IsVertex F v} = (verts : Set (Fin n -> Rat)) := by
      ext w; simp only [Set.mem_ofPred_eq, Finset.mem_coe, <- hQF]; exact (hverts w).symm
    rw [hverts_set] at hF_conv
    have hu0F : Membership.mem F u0 := by rw [hF_conv]; exact subset_convexHull Rat _ hu0.1
    have hv0F : Membership.mem F v0 := by rw [hF_conv]; exact subset_convexHull Rat _ hv0.1
    have hu0_vert : IsVertex Q.sys.poly u0 := by
      have h1 : IsVertex QF.sys.poly u0 := (hverts u0).mp hu0.1
      rw [hQF] at h1
      exact ((isVertex_face_iff Q.sys hF u0).mp h1).1
    have hv0_vert : IsVertex Q.sys.poly v0 := by
      have h1 : IsVertex QF.sys.poly v0 := (hverts v0).mp hv0.1
      rw [hQF] at h1
      exact ((isVertex_face_iff Q.sys hF v0).mp h1).1
    have hline : forall x, Membership.mem F x ->
        Exists fun s : Rat => x = u0 + HSMul.hSMul s e := fun x hxF => by
      have hxdiff : Membership.mem (affDir F) (x - u0) :=
        Submodule.subset_span (Exists.intro x (And.intro hxF (Exists.intro u0 (And.intro hu0F rfl))))
      rw [<- hspan_e] at hxdiff
      cases Submodule.mem_span_singleton.mp hxdiff with | intro s hs =>
      exact Exists.intro s (by rw [hs]; module)
    have hbound : forall x, Membership.mem F x ->
        dotProduct e u0 <= dotProduct e x /\ dotProduct e x <= dotProduct e v0 := by
      let H : Set (Fin n -> Rat) :=
        { x | dotProduct e u0 <= dotProduct e x /\ dotProduct e x <= dotProduct e v0 }
      have hH_conv : Convex Rat H := fun x1 hx1 x2 hx2 a b ha hb hab => by
        change dotProduct e u0 <= dotProduct e (HSMul.hSMul a x1 + HSMul.hSMul b x2) /\
          dotProduct e (HSMul.hSMul a x1 + HSMul.hSMul b x2) <= dotProduct e v0
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hdu : (a + b) * dotProduct e u0 = dotProduct e u0 := by rw [hab, one_mul]
        have hdv : (a + b) * dotProduct e v0 = dotProduct e v0 := by rw [hab, one_mul]
        refine And.intro ?_ ?_
        . nlinarith [mul_le_mul_of_nonneg_left hx1.1 ha, mul_le_mul_of_nonneg_left hx2.1 hb]
        . nlinarith [mul_le_mul_of_nonneg_left hx1.2 ha, mul_le_mul_of_nonneg_left hx2.2 hb]
      have hsubH : Set.Subset (verts : Set (Fin n -> Rat)) H := fun w hw =>
        And.intro (hu0.2 w (Finset.mem_coe.mp hw)) (hv0.2 w (Finset.mem_coe.mp hw))
      intro x hxF
      rw [hF_conv] at hxF
      exact convexHull_min hsubH hH_conv hxF
    have huv_ne : Not (u0 = v0) := by
      intro heq
      have hF_sing : F = {u0} := by
        ext x; constructor
        . intro hxF
          cases hline x hxF with | intro s hs =>
          have hb := hbound x hxF
          rw [<- heq] at hb
          have hdot : dotProduct e x = dotProduct e u0 := le_antisymm hb.2 hb.1
          rw [hs, dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
          have hs0 : s = 0 := (mul_eq_zero.mp (by linarith)).resolve_right (ne_of_gt hee)
          rw [hs, hs0, zero_smul, add_zero]; rfl
        . intro hx; rw [Set.mem_singleton_iff.mp hx]; exact hu0F
      have hdim0 : affDim F = 0 := by
        rw [hF_sing]
        have hbot : affDir ({u0} : Set (Fin n -> Rat)) = Bot.bot := by
          rw [eq_bot_iff]; unfold affDir; rw [Submodule.span_le]
          intro z hz; cases hz with | intro a ha => cases ha.2 with | intro b hb =>
          rw [Set.mem_singleton_iff.mp ha.1, Set.mem_singleton_iff.mp hb.1, sub_self] at hb
          rw [hb.2]; exact Submodule.zero_mem _
        unfold affDim; rw [hbot, finrank_bot]
      omega
    cases hline v0 hv0F with | intro tv0 htv0 =>
    have htv0_pos : 0 < tv0 := by
      have hb := hbound v0 hv0F
      rw [htv0, dotProduct_add, dotProduct_smul, smul_eq_mul] at hb
      have hnn : 0 <= tv0 := by nlinarith
      refine lt_of_le_of_ne hnn (fun h0 => huv_ne ?_)
      rw [htv0, <- h0, zero_smul, add_zero]
    have hF_eq_pair : F = convexHull Rat ({u0, v0} : Set (Fin n -> Rat)) := by
      ext x
      constructor
      . intro hxF
        cases hline x hxF with | intro sx hsx =>
        have hb := hbound x hxF
        rw [hsx, dotProduct_add, dotProduct_smul, smul_eq_mul] at hb
        have hbv := hb.2
        rw [htv0, dotProduct_add, dotProduct_smul, smul_eq_mul] at hbv
        have hs_nn : 0 <= sx := by nlinarith
        have hs_le : sx <= tv0 := by nlinarith
        let b : Rat := sx / tv0
        let a : Rat := 1 - b
        have hb_nn : 0 <= b := div_nonneg hs_nn (le_of_lt htv0_pos)
        have ha_nn : 0 <= a := sub_nonneg.mpr ((div_le_one htv0_pos).mpr hs_le)
        have hab : a + b = 1 := by ring
        have hcomb : x = HSMul.hSMul a u0 + HSMul.hSMul b v0 := by
          rw [hsx, htv0]
          have hbt : b * tv0 = sx := by dsimp only [b]; field_simp [ne_of_gt htv0_pos]
          calc u0 + HSMul.hSMul sx e =
                HSMul.hSMul (a + b) u0 + HSMul.hSMul (b * tv0) e := by rw [hab, one_smul, hbt]
            _ = HSMul.hSMul a u0 + HSMul.hSMul b (u0 + HSMul.hSMul tv0 e) := by module
        rw [hcomb]
        exact (convex_convexHull Rat _) (subset_convexHull Rat _ (by simp))
          (subset_convexHull Rat _ (by simp)) ha_nn hb_nn hab
      . intro hxC
        have hF_conv2 : Convex Rat F := by rw [hF_conv]; exact convex_convexHull Rat _
        exact convexHull_min (fun z hz => by rcases hz with rfl | rfl; exact hu0F; exact hv0F) hF_conv2 hxC
    have hadj : IsAdjacent Q.sys.poly u0 v0 :=
      And.intro huv_ne (And.intro hu0_vert (And.intro hv0_vert (by rw [<- hF_eq_pair]; exact hF)))
    exact Exists.intro u0 (Exists.intro v0 (And.intro hadj hF_eq_pair))
  . intro hex
    cases hex with | intro u hu => cases hu with | intro v hv =>
    have hF_eq := hv.2
    have hF_face := hv.1.2.2.2
    have hF_ne : F.Nonempty := Exists.intro u (by rw [hF_eq]; exact subset_convexHull Rat _ (by simp))
    have hle := affDim_convexHull_pair_le_one u v
    rw [<- hF_eq] at hle
    have hpos : 1 <= affDim F := by
      have hbot : Not (affDir F = Bot.bot) := fun hb => hv.1.1 (by
        have hm : Membership.mem (affDir F) (v - u) := Submodule.subset_span
          (Exists.intro v (And.intro (by rw [hF_eq]; exact subset_convexHull Rat _ (by simp))
            (Exists.intro u (And.intro (by rw [hF_eq]; exact subset_convexHull Rat _ (by simp)) rfl))))
        rw [hb, Submodule.mem_bot] at hm
        exact (sub_eq_zero.mp hm).symm)
      exact Nat.pos_of_ne_zero (fun h0 => hbot ((Submodule.finrank_eq_zero).mp h0))
    exact And.intro (by rw [hF_eq]; exact hF_face) (And.intro hF_ne (by omega))

/-- Theorem 3.3: For a simple bounded rational polyhedron `P` and a face `F` of `P`, `IsEdge P F`
iff there exists a unique unordered pair of distinct vertices `{u, v}` with `faceJoin P {u} {v} = F`.
For any bounded rational polyhedron `P` (not necessarily simple), the forward direction holds. -/
theorem thm3_3_edge_iff_unique_join {n : Nat} {P F : Set (Fin n -> Rat)}
    (hrat : IsRationalPolyhedron P) (hbnd : IsBounded P) (hF : IsFace P F) :
    (IsEdge P F ->
      Exists fun u : Fin n -> Rat => Exists fun v : Fin n -> Rat =>
        Not (u = v) /\ IsVertex P u /\ IsVertex P v /\ faceJoin P {u} {v} = F /\
        (forall x y : Fin n -> Rat, Not (x = y) -> IsVertex P x -> IsVertex P y ->
          faceJoin P {x} {y} = F -> (x = u /\ y = v) \/ (x = v /\ y = u))) /\
    (IsSimple P ->
      (Exists fun u : Fin n -> Rat => Exists fun v : Fin n -> Rat =>
        Not (u = v) /\ IsVertex P u /\ IsVertex P v /\ faceJoin P {u} {v} = F /\
        (forall x y : Fin n -> Rat, Not (x = y) -> IsVertex P x -> IsVertex P y ->
          faceJoin P {x} {y} = F -> (x = u /\ y = v) \/ (x = v /\ y = u))) ->
      IsEdge P F) := by
  constructor
  . intro hE
    cases (isEdge_iff_exists_isAdjacent hrat hbnd).mp hE with | intro u hu =>
    cases hu with | intro v hv =>
    have hF_eq := hv.2
    have hadj := hv.1
    have huF : Membership.mem F u := by rw [hF_eq]; exact subset_convexHull Rat _ (by simp)
    have hvF : Membership.mem F v := by rw [hF_eq]; exact subset_convexHull Rat _ (by simp)
    have hjoin_eq : faceJoin P {u} {v} = F := by
      apply Set.Subset.antisymm
      . exact faceJoin_minimal hF (Set.singleton_subset_iff.mpr huF) (Set.singleton_subset_iff.mpr hvF)
      . rw [hF_eq]
        have hj_conv : Convex Rat (faceJoin P {u} {v}) := by
          cases Polytope.ofRational hrat (Exists.intro u hadj.2.1.1) hbnd with | mk Q hQ =>
          have hj_face := faceJoin_isFace Q.sys
            (Set.singleton_subset_iff.mpr (by rw [hQ]; exact hadj.2.1.1))
            (Set.singleton_subset_iff.mpr (by rw [hQ]; exact hadj.2.2.1.1))
          rw [hQ] at hj_face
          rcases hj_face.2 with hemp | hex
          . rw [hemp]; exact convex_empty
          . cases hex with | intro c hc => cases hc with | intro delta hcd =>
            rw [hcd.2]
            intro x1 hx1 x2 hx2 a b ha hb hab
            refine And.intro (by
              have hx1' : Membership.mem Q.sys.poly x1 := by rw [hQ]; exact hx1.1
              have hx2' : Membership.mem Q.sys.poly x2 := by rw [hQ]; exact hx2.1
              have hc' := Q.sys.poly_convex hx1' hx2' ha hb hab
              rwa [hQ] at hc') ?_
            rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx1.2, hx2.2]
            calc a * delta + b * delta = (a + b) * delta := by ring
              _ = delta := by rw [hab, one_mul]
        exact convexHull_min (fun z hz => by
          rcases hz with rfl | rfl
          . exact subset_faceJoin_left (Set.singleton_subset_iff.mpr hadj.2.1.1) rfl
          . exact subset_faceJoin_right (Set.singleton_subset_iff.mpr hadj.2.2.1.1) rfl) hj_conv
    refine Exists.intro u (Exists.intro v (And.intro hadj.1 (And.intro hadj.2.1
      (And.intro hadj.2.2.1 (And.intro hjoin_eq (fun x y hxy hx hy hjxy => ?_))))))
    have hxF : Membership.mem F x := by
      rw [<- hjxy]; exact subset_faceJoin_left (Set.singleton_subset_iff.mpr hx.1) rfl
    have hyF : Membership.mem F y := by
      rw [<- hjxy]; exact subset_faceJoin_right (Set.singleton_subset_iff.mpr hy.1) rfl
    have hverts_sub : forall w : Fin n -> Rat, IsVertex P w -> Membership.mem F w ->
        w = u \/ w = v := fun w hw hwF => by
      cases Polytope.ofRational hrat (Exists.intro u hadj.2.1.1) hbnd with | mk Q hQ =>
      have hwF_v : IsVertex F w := (isVertex_face_iff Q.sys (by rwa [hQ]) w).mpr
        (And.intro (by rwa [hQ]) hwF)
      have hsub_F : Set.Subset ({u, v} : Set (Fin n -> Rat)) F := fun z hz => by
        rcases hz with rfl | rfl; exact huF; exact hvF
      have hm := isVertex_mem_of_subset_convexHull (S := {u, v})
        (fun s hs => by
          rcases (by simpa using hs : s = u \/ s = v) with rfl | rfl; exact huF; exact hvF)
        (by rw [hF_eq]; simp only [Finset.coe_insert, Finset.coe_singleton]; exact Set.Subset.rfl)
        hwF_v
      simpa using hm
    rcases hverts_sub x hx hxF with rfl | rfl <;> rcases hverts_sub y hy hyF with rfl | rfl
    . exact False.elim (hxy rfl)
    . exact Or.inl (And.intro rfl rfl)
    . exact Or.inr (And.intro rfl rfl)
    . exact False.elim (hxy rfl)
  . intro hsimp hex
    cases hex with | intro u hu => cases hu with | intro v hv =>
    have huv := hv.1
    have hu_v := hv.2.1
    have hv_v := hv.2.2.1
    have hj_eq := hv.2.2.2.1
    have huniq := hv.2.2.2.2
    have huF : Membership.mem F u := by
      rw [<- hj_eq]; exact subset_faceJoin_left (Set.singleton_subset_iff.mpr hu_v.1) rfl
    have hvF : Membership.mem F v := by
      rw [<- hj_eq]; exact subset_faceJoin_right (Set.singleton_subset_iff.mpr hv_v.1) rfl
    have hFne : F.Nonempty := Exists.intro u huF
    have hdim_pos : 1 <= affDim F := by
      have hbot : Not (affDir F = Bot.bot) := fun hbot => huv (by
        have hm : Membership.mem (affDir F) (v - u) :=
          Submodule.subset_span (Exists.intro v (And.intro hvF (Exists.intro u (And.intro huF rfl))))
        rw [hbot, Submodule.mem_bot] at hm
        exact (sub_eq_zero.mp hm).symm)
      exact Nat.pos_of_ne_zero (fun h0 => hbot ((Submodule.finrank_eq_zero).mp h0))
    have hdim_le : affDim F <= 1 := by
      by_contra hgt
      have hdF : 1 < affDim F := by omega
      cases Polytope.ofRational hrat (Exists.intro u hu_v.1) hbnd with | mk Q hQ =>
      have hFQ : IsFace Q.sys.poly F := by rwa [hQ]
      have hFrat := face_isRationalPolyhedron Q.sys hFQ
      have hFbnd := isBounded_subset hF.1 hbnd
      have hFsimp := simple_face_isSimple hrat hbnd hsimp hF hFne
      have hcomp_uv : Complementary F u v := by
        have huF_v : IsVertex F u := (isVertex_face_iff Q.sys hFQ u).mpr (And.intro (by rwa [hQ]) huF)
        have hvF_v : IsVertex F v := (isVertex_face_iff Q.sys hFQ v).mpr (And.intro (by rwa [hQ]) hvF)
        refine And.intro huF_v (And.intro hvF_v (fun hex => ?_))
        cases hex with | intro G hG =>
        have hGP : IsFace P G := by
          rw [<- hQ]; exact isFace_trans Q.sys hFQ hG.1.2.2.1
        have hsub : Set.Subset F G := by
          rw [<- hj_eq]
          exact faceJoin_minimal hGP (Set.singleton_subset_iff.mpr hG.2.1)
            (Set.singleton_subset_iff.mpr hG.2.2)
        exact hG.1.2.1.ne (Set.Subset.antisymm hG.1.2.1.subset hsub)
      cases thm2_1_simple_complementary_disjoint hFrat hFbnd hdF hFsimp hcomp_uv with | intro u1 h1 =>
      cases h1 with | intro v1 h2 => cases h2 with | intro u2 h3 => cases h3 with | intro v2 h4 =>
      have hpick : Exists fun a : Fin n -> Rat => Exists fun b : Fin n -> Rat =>
          Complementary F a b /\ Not ((a = u /\ b = v) \/ (a = v /\ b = u)) := by
        by_cases h1eq : (u1 = u /\ v1 = v) \/ (u1 = v /\ v1 = u)
        . refine Exists.intro u2 (Exists.intro v2 (And.intro h4.2.1 (fun h2eq => ?_)))
          have hdisj := Finset.disjoint_left.mp h4.2.2
          rcases h1eq with h1a | h1b <;> rcases h2eq with h2a | h2b
          . exact hdisj (by rw [h1a.1]; exact Finset.mem_insert_self _ _)
              (by rw [h2a.1]; exact Finset.mem_insert_self _ _)
          . exact hdisj (by rw [h1a.1]; exact Finset.mem_insert_self _ _)
              (by rw [h2b.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
          . exact hdisj (by rw [h1b.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
              (by rw [h2a.1]; exact Finset.mem_insert_self _ _)
          . exact hdisj (by rw [h1b.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
              (by rw [h2b.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
        . exact Exists.intro u1 (Exists.intro v1 (And.intro h4.1 h1eq))
      cases hpick with | intro a ha_ex => cases ha_ex with | intro b hab_ex =>
      have hcomp_ab := hab_ex.1
      have hne_uv_ab := hab_ex.2
      have hne_ab : Not (a = b) := fun heq => by
        cases facePolytope Q hFQ hFne with | mk QF hQF =>
        have ha_QF : IsVertex QF.sys.poly a := by rw [hQF]; exact hcomp_ab.1
        have hcard_le := QF.affDim_le_card_tightRows ha_QF
        rw [hQF] at hcard_le
        have hpos_tr : (tightRows QF.sys a).Nonempty := Finset.card_pos.mp (by omega)
        cases hpos_tr with | intro k hk =>
        have hfac : IsFacet F (QF.facet k) := by rw [<- hQF]; exact QF.facet_isFacet k
        have hmem : Membership.mem (QF.facet k) a :=
          And.intro ha_QF.1 (mem_tightRows_iff.mp hk)
        exact hcomp_ab.2.2 (Exists.intro (QF.facet k)
          (And.intro hfac (And.intro hmem (by rw [<- heq]; exact hmem))))
      have hj_F : faceJoin F {a} {b} = F :=
        (lem3_2_complementary_iff_faceJoin_eq_poly hFrat hFbnd hcomp_ab.1 hcomp_ab.2.1 hne_ab).mp
          hcomp_ab
      have haP : IsVertex P a := by
        rw [<- hQ]; exact ((isVertex_face_iff Q.sys hFQ a).mp (by rwa [hQ] at * |> fun _ => hcomp_ab.1)).1
      have hbP : IsVertex P b := by
        rw [<- hQ]; exact ((isVertex_face_iff Q.sys hFQ b).mp hcomp_ab.2.1).1
      have hj_P : faceJoin P {a} {b} = F := by
        apply Set.Subset.antisymm
        . exact faceJoin_minimal hF (Set.singleton_subset_iff.mpr hcomp_ab.1.1)
            (Set.singleton_subset_iff.mpr hcomp_ab.2.1.1)
        . rw [<- hj_F]
          have hj_faceP : IsFace P (faceJoin P {a} {b}) := by
            rw [<- hQ]
            exact faceJoin_isFace Q.sys
              (Set.singleton_subset_iff.mpr (by rw [hQ]; exact haP.1))
              (Set.singleton_subset_iff.mpr (by rw [hQ]; exact hbP.1))
          have hj_subF : Set.Subset (faceJoin P {a} {b}) F :=
            faceJoin_minimal hF (Set.singleton_subset_iff.mpr hcomp_ab.1.1)
              (Set.singleton_subset_iff.mpr hcomp_ab.2.1.1)
          have hj_faceF : IsFace F (faceJoin P {a} {b}) :=
            isFace_of_subset hj_faceP hj_subF hF.1
          exact faceJoin_minimal hj_faceF
            (Set.singleton_subset_iff.mpr (subset_faceJoin_left (Set.singleton_subset_iff.mpr haP.1) rfl))
            (Set.singleton_subset_iff.mpr (subset_faceJoin_right (Set.singleton_subset_iff.mpr hbP.1) rfl))
      exact hne_uv_ab (huniq a b hne_ab haP hbP hj_P)
    exact And.intro hF (And.intro hFne (by omega))

end StructuralSection3

/-! ## Section 2: Vertex-Degree Lower Bound, Join Map, and Corollaries 3.7-3.8 -/

section JoinMapAndCorollaries

/-- Any normalized nonnegative combination over a finite set stays in a convex set `K`. -/
private theorem mem_convex_finset_sum {alpha : Type} {n : Nat} {K : Set (Fin n -> Rat)}
    (hK : Convex Rat K) (s : Finset alpha) (f : alpha -> Fin n -> Rat)
    (hf : forall a, Membership.mem s a -> Membership.mem K (f a))
    (w : alpha -> Rat) (hw : forall a, Membership.mem s a -> 0 <= w a)
    (hsum : s.sum w = 1) :
    Membership.mem K (s.sum (fun a => HSMul.hSMul (w a) (f a))) := by
  classical
  have aux : forall (t : Finset alpha),
      (forall a, Membership.mem t a -> Membership.mem K (f a)) ->
      (forall a, Membership.mem t a -> 0 <= w a) ->
      0 < t.sum w ->
      Membership.mem K (HSMul.hSMul (1 / t.sum w) (t.sum (fun a => HSMul.hSMul (w a) (f a)))) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ _ hpos
      rw [Finset.sum_empty] at hpos
      linarith
    | @insert a t ha ih =>
      intro hft hwt hpos
      have htsum : (insert a t).sum w = w a + t.sum w := Finset.sum_insert ha
      have hfsum : (insert a t).sum (fun b => HSMul.hSMul (w b) (f b)) =
          HSMul.hSMul (w a) (f a) + t.sum (fun b => HSMul.hSMul (w b) (f b)) := Finset.sum_insert ha
      have hwa : 0 <= w a := hwt a (Finset.mem_insert_self a t)
      have htsum_nn : 0 <= t.sum w :=
        Finset.sum_nonneg (fun b hb => hwt b (Finset.mem_insert_of_mem hb))
      have hfa : Membership.mem K (f a) := hft a (Finset.mem_insert_self a t)
      rcases lt_or_eq_of_le htsum_nn with ht_pos | ht_0
      . have hy_mem := ih (fun b hb => hft b (Finset.mem_insert_of_mem hb))
          (fun b hb => hwt b (Finset.mem_insert_of_mem hb)) ht_pos
        have hsum_pos : 0 < (insert a t).sum w := hpos
        let S := (insert a t).sum w
        let p := w a / S
        let q := t.sum w / S
        have hpq : p + q = 1 := by
          dsimp only [p, q, S]; rw [htsum]; field_simp [ne_of_gt hsum_pos]
        have hcomb : HSMul.hSMul (1 / S) ((insert a t).sum (fun b => HSMul.hSMul (w b) (f b))) =
            HSMul.hSMul p (f a) +
            HSMul.hSMul q (HSMul.hSMul (1 / t.sum w) (t.sum (fun b => HSMul.hSMul (w b) (f b)))) := by
          rw [hfsum, smul_add, smul_smul, smul_smul]
          congr 1
          . dsimp only [p]; congr 1; ring
          . dsimp only [q]
            have h1 : (t.sum w / S) * (1 / t.sum w) = 1 / S := by
              field_simp [ne_of_gt ht_pos, ne_of_gt hsum_pos]
            rw [h1]
        rw [hcomb]
        exact hK hfa hy_mem (div_nonneg hwa (le_of_lt hsum_pos))
          (div_nonneg (le_of_lt ht_pos) (le_of_lt hsum_pos)) hpq
      . have ht_all0 : forall b, Membership.mem t b -> w b = 0 := by
          intro b hb
          by_contra hne0
          have hb_pos : 0 < w b := lt_of_le_of_ne (hwt b (Finset.mem_insert_of_mem hb)) (Ne.symm hne0)
          have hlt := Finset.sum_lt_sum (fun c hc => hwt c (Finset.mem_insert_of_mem hc))
            (Exists.intro b (And.intro hb hb_pos))
          rw [Finset.sum_const_zero] at hlt
          linarith
        have hfz : t.sum (fun b => HSMul.hSMul (w b) (f b)) = 0 :=
          Finset.sum_eq_zero (fun b hb => by rw [ht_all0 b hb, zero_smul])
        have hwa_pos : 0 < w a := by linarith
        have hS : (insert a t).sum w = w a := by rw [htsum, <- ht_0, add_zero]
        rw [hfsum, hfz, add_zero, hS, smul_smul, one_div_mul_cancel (ne_of_gt hwa_pos), one_smul]
        exact hfa
  have h1 := aux s hf hw (by rw [hsum]; norm_num)
  rwa [hsum, div_one, one_smul] at h1

/-- Tangent-cone linear system at a vertex `u` of `P : Polytope n`. -/
noncomputable def Polytope.tangentSys {n : Nat} (P : Polytope n) (u : Fin n -> Rat) :
    LinSys P.p P.q n where
  A := P.sys.A
  b := 0
  B := Matrix.of (fun i => if Membership.mem (tightRows P.sys u) i then P.sys.B i else 0)
  d := 0

/-- Every extreme ray of the tangent cone at a vertex `u` shoots to an adjacent vertex `w`. -/
theorem Polytope.extremeRay_neighbor {n : Nat} (P : Polytope n) {u r : Fin n -> Rat}
    (hu : IsVertex P.sys.poly u) (hr : IsExtremeRay (P.tangentSys u).poly r) :
    Exists fun tStar : Rat => 0 < tStar /\ IsAdjacent P.sys.poly u (u + HSMul.hSMul tStar r) := by
  classical
  let Su := P.tangentSys u
  have h0_Su : Membership.mem Su.poly 0 := And.intro (Matrix.mulVec_zero _) (fun i => by
    change (Su.B.mulVec 0) i <= 0; rw [Matrix.mulVec_zero, Pi.zero_apply])
  have hr_rec : Membership.mem Su.recCone r := by
    rw [<- Su.recSet_eq_recCone (Exists.intro 0 h0_Su)]
    exact hr.2.1
  have hr_aff : Membership.mem (affDir P.sys.poly) r := by
    rw [<- P.minDesc.ker_eq_affDir]; exact hr_rec.1
  have hr_cone : forall i, Membership.mem (tightRows P.sys u) i -> (P.sys.B.mulVec r) i <= 0 :=
    fun i hi => by
      have h1 := hr_rec.2 i
      change dotProduct (Su.B i) r <= 0 at h1
      dsimp only [Su, Polytope.tangentSys] at h1
      rw [matrix_of_row_dot] at h1
      simp only [hi, ite_true] at h1
      exact h1
  let J := (tightRows P.sys u).filter (fun j => (P.sys.B.mulVec r) j = 0)
  have hJ_rank1 : forall z, Membership.mem P.sys.poly z ->
      (forall j, Membership.mem J j -> (P.sys.B.mulVec z) j = P.sys.d j) ->
      Exists fun s : Rat => 0 <= s /\ z = u + HSMul.hSMul s r := by
    intro z hzP hzJ
    let y := z - u
    have hy_rec : Membership.mem Su.recCone y := by
      refine And.intro (by
        dsimp only [y, Su, Polytope.tangentSys]
        rw [Matrix.mulVec_sub, hzP.1, hu.1.1, sub_self]) (fun i => ?_)
      change dotProduct (Su.B i) (z - u) <= 0
      dsimp only [Su, Polytope.tangentSys]; rw [matrix_of_row_dot]
      split
      next hi =>
        rw [dotProduct_sub]
        change (P.sys.B.mulVec z) i - (P.sys.B.mulVec u) i <= 0
        linarith [hzP.2 i, mem_tightRows_iff.mp hi]
      . simp
    let Sneg := (tightRows P.sys u).filter (fun i => (P.sys.B.mulVec r) i < 0)
    let eps : Rat := if hne : Sneg.Nonempty then
        let i0 := (Finset.exists_min_image Sneg
          (fun i => (-(P.sys.B.mulVec r) i) / (|(P.sys.B.mulVec y) i| + 1)) hne).choose
        (-(P.sys.B.mulVec r) i0) / (|(P.sys.B.mulVec y) i0| + 1)
      else 1
    have heps_pos : 0 < eps := by
      dsimp only [eps]
      by_cases hne : Sneg.Nonempty
      . simp only [hne, dite_true]
        let i0 := (Finset.exists_min_image Sneg
          (fun i => (-(P.sys.B.mulVec r) i) / (|(P.sys.B.mulVec y) i| + 1)) hne).choose
        have hi0 := (Finset.exists_min_image Sneg
          (fun i => (-(P.sys.B.mulVec r) i) / (|(P.sys.B.mulVec y) i| + 1)) hne).choose_spec.1
        exact div_pos (neg_pos.mpr (Finset.mem_filter.mp hi0).2) (by positivity)
      . simp only [hne, dite_false]; norm_num
    have heps_bound : forall i, Membership.mem Sneg i ->
        eps <= (-(P.sys.B.mulVec r) i) / (|(P.sys.B.mulVec y) i| + 1) := by
      intro i hi
      dsimp only [eps]
      have hne : Sneg.Nonempty := Exists.intro i hi
      simp only [hne, dite_true]
      exact (Finset.exists_min_image Sneg
        (fun j => (-(P.sys.B.mulVec r) j) / (|(P.sys.B.mulVec y) j| + 1)) hne).choose_spec.2 i hi
    let y1 := r - HSMul.hSMul eps y
    let y2 := HSMul.hSMul eps y
    have hy1_rec : Membership.mem (recSet Su.poly) y1 := by
      rw [Su.recSet_eq_recCone (Exists.intro 0 h0_Su)]
      refine And.intro (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hr_rec.1, hy_rec.1, smul_zero, sub_zero])
        (fun i => ?_)
      change dotProduct (Su.B i) (r - HSMul.hSMul eps y) <= 0
      dsimp only [Su, Polytope.tangentSys]; rw [matrix_of_row_dot]
      split
      next hi =>
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        change (P.sys.B.mulVec r) i - eps * (P.sys.B.mulVec y) i <= 0
        by_cases hneg : (P.sys.B.mulVec r) i < 0
        . have hb := heps_bound i (Finset.mem_filter.mpr (And.intro hi hneg))
          have hden : (0 : Rat) < |(P.sys.B.mulVec y) i| + 1 := by positivity
          have hmul := mul_le_mul_of_nonneg_right hb (le_of_lt hden)
          have hdiv : ((-(P.sys.B.mulVec r) i) / (|(P.sys.B.mulVec y) i| + 1)) *
              (|(P.sys.B.mulVec y) i| + 1) = -(P.sys.B.mulVec r) i := by
            field_simp [ne_of_gt hden]
          have hneg_le : -(eps * (P.sys.B.mulVec y) i) <= eps * |(P.sys.B.mulVec y) i| := by
            have := neg_le_abs ((P.sys.B.mulVec y) i)
            nlinarith [heps_pos]
          linarith
        . have he0 : (P.sys.B.mulVec r) i = 0 := le_antisymm (hr_cone i hi) (not_lt.mp hneg)
          have hy0 : (P.sys.B.mulVec y) i = 0 := by
            dsimp only [y]; rw [Matrix.mulVec_sub, Pi.sub_apply,
              hzJ i (Finset.mem_filter.mpr (And.intro hi he0)), mem_tightRows_iff.mp hi, sub_self]
          rw [he0, hy0, mul_zero, sub_zero]
      . simp
    have hy2_rec : Membership.mem (recSet Su.poly) y2 := by
      rw [Su.recSet_eq_recCone (Exists.intro 0 h0_Su)]
      refine And.intro (by rw [Matrix.mulVec_smul, hy_rec.1, smul_zero]) (fun i => ?_)
      change dotProduct (Su.B i) (HSMul.hSMul eps y) <= 0
      rw [dotProduct_smul, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt heps_pos) (hy_rec.2 i)
    cases hr.2.2 y1 hy1_rec y2 hy2_rec (by module) with | intro a1 ha1 =>
    cases ha1 with | intro a2 ha2 =>
    refine Exists.intro (a2 / eps) (And.intro (div_nonneg ha2.2.1 (le_of_lt heps_pos)) ?_)
    have hye : y = HSMul.hSMul (a2 / eps) r := by
      have h1 : HSMul.hSMul eps y = HSMul.hSMul a2 r := ha2.2.2.2
      calc y = HSMul.hSMul (1 / eps) (HSMul.hSMul eps y) := by
            rw [smul_smul, (by field_simp [ne_of_gt heps_pos] : (1 / eps) * eps = 1), one_smul]
        _ = HSMul.hSMul (1 / eps) (HSMul.hSMul a2 r) := by rw [h1]
        _ = HSMul.hSMul (a2 / eps) r := by rw [smul_smul]; congr 1; ring
    calc z = u + y := by dsimp only [y]; module
      _ = u + HSMul.hSMul (a2 / eps) r := by rw [hye]
  cases P.shoot_extreme_ray hu hr_aff hr.1 hr_cone J (Finset.filter_subset _ _)
      (fun j hj => (Finset.mem_filter.mp hj).2) hJ_rank1 with | intro tStar ht =>
  exact Exists.intro tStar (And.intro ht.1 ht.2.1)

/-- Vertex-figure characterization: at any vertex `u` of a `Polytope n` of dimension `d >= 2`,
if the vertex degree `|{w | IsAdjacent P u w}|` is at most `d`, then `u` lies in exactly `d`
facets (note that in dimension `>= 4`, a non-simple vertex can lie in more facets than neighbors,
e.g. the apex of a pyramid over an octahedron has `6` neighbors and `8` facets, so `<= d`
degree is the sharp hypothesis used by Corollary 3.8). -/
theorem Polytope.card_tightRows_eq_affDim_of_card_adj_le {n : Nat} (P : Polytope n)
    (hd : 2 <= affDim P.sys.poly) {u : Fin n -> Rat} (hu : IsVertex P.sys.poly u)
    (hadj :
      let verts := (finite_vertices P.sys).choose
      letI : DecidablePred (fun w => IsAdjacent P.sys.poly u w) := Classical.decPred _
      (verts.filter (fun w => IsAdjacent P.sys.poly u w)).card <= affDim P.sys.poly) :
    (tightRows P.sys u).card = affDim P.sys.poly := by
  classical
  let verts := (finite_vertices P.sys).choose
  have hverts : forall v, Membership.mem verts v <-> IsVertex P.sys.poly v :=
    (finite_vertices P.sys).choose_spec
  let adjU := verts.filter (fun w => IsAdjacent P.sys.poly u w)
  let Tu := tightRows P.sys u
  let c : Fin n -> Rat := Tu.sum (fun i => P.sys.B i)
  have hc_dot : forall x : Fin n -> Rat,
      dotProduct c x = Tu.sum (fun i => (P.sys.B.mulVec x) i) := fun x => by
    dsimp only [c]
    have aux : forall s : Finset (Fin P.q),
        dotProduct (s.sum (fun i => P.sys.B i)) x = s.sum (fun i => (P.sys.B.mulVec x) i) := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty (f := fun i => P.sys.B i), zero_dotProduct,
          Finset.sum_empty (f := fun i => (P.sys.B.mulVec x) i)]
      | @insert i s hi ih =>
        have h1 : (insert i s).sum (fun j => P.sys.B j) = P.sys.B i + s.sum (fun j => P.sys.B j) :=
          Finset.sum_insert hi
        have h2 : (insert i s).sum (fun j => (P.sys.B.mulVec x) j) =
            (P.sys.B.mulVec x) i + s.sum (fun j => (P.sys.B.mulVec x) j) := Finset.sum_insert hi
        rw [h1, h2, add_dotProduct, ih]; rfl
    exact aux Tu
  have hc_le : forall x, Membership.mem P.sys.poly x -> dotProduct c x <= dotProduct c u := fun x hxP => by
    rw [hc_dot x, hc_dot u]
    exact Finset.sum_le_sum (fun i hi => by rw [mem_tightRows_iff.mp hi]; exact hxP.2 i)
  have hc_lt : forall x, Membership.mem P.sys.poly x -> Not (x = u) ->
      dotProduct c x < dotProduct c u := fun x hxP hxne => by
    refine lt_of_le_of_ne (hc_le x hxP) (fun heq => hxne ?_)
    rw [hc_dot x, hc_dot u] at heq
    have hall : forall i : Fin P.q, (P.sys.B.mulVec u) i = P.sys.d i ->
        (P.sys.B.mulVec x) i = P.sys.d i := fun i hi => by
      by_contra hnei
      have hlt : Tu.sum (fun j => (P.sys.B.mulVec x) j) < Tu.sum (fun j => (P.sys.B.mulVec u) j) :=
        Finset.sum_lt_sum (fun j hj => by rw [mem_tightRows_iff.mp hj]; exact hxP.2 j)
          (Exists.intro i (And.intro (mem_tightRows_iff.mpr hi)
            (by rw [hi]; exact lt_of_le_of_ne (hxP.2 i) hnei)))
      exact ne_of_lt hlt heq
    exact isBasicSol_unique_of_eqSet ((isVertex_iff_feasible_basicSol P.sys u).mp hu).2 hxP.1 hall
  have hc_cone : forall r : Fin n -> Rat, Membership.mem (affDir P.sys.poly) r ->
      (forall i, Membership.mem Tu i -> (P.sys.B.mulVec r) i <= 0) -> Not (r = 0) ->
      dotProduct c r < 0 := fun r hr_aff hr_le hr0 => by
    rw [hc_dot r]
    by_contra hge
    have hsum0 : Tu.sum (fun i => (P.sys.B.mulVec r) i) = 0 :=
      le_antisymm (Finset.sum_nonpos (fun i hi => hr_le i hi)) (not_lt.mp hge)
    have hrA : P.sys.A.mulVec r = 0 := by
      change Membership.mem (LinearMap.ker P.sys.A.mulVecLin) r
      rw [P.minDesc.ker_eq_affDir]; exact hr_aff
    have hall0 : forall i : Fin P.q, (P.sys.B.mulVec u) i = P.sys.d i ->
        (P.sys.B.mulVec r) i = 0 := fun i hi => by
      by_contra hnei
      have hlt := Finset.sum_lt_sum (fun j hj => hr_le j hj)
        (Exists.intro i (And.intro (mem_tightRows_iff.mpr hi)
          (lt_of_le_of_ne (hr_le i (mem_tightRows_iff.mpr hi)) hnei)))
      rw [Finset.sum_const_zero] at hlt
      linarith
    exact hr0 (((isVertex_iff_feasible_basicSol P.sys u).mp hu).2.2 r hrA hall0)
  have hne_er : (verts.erase u).Nonempty := by
    by_contra hemp
    have hsub : Set.Subset P.sys.poly ({u} : Set (Fin n -> Rat)) := by
      have hconv := bounded_polyhedron_eq_conv_vertices P.sys P.nonempty P.bounded
      have hvs : {v | IsVertex P.sys.poly v} = (verts : Set (Fin n -> Rat)) := by
        ext v; simp only [Set.mem_ofPred_eq, Finset.mem_coe]; exact (hverts v).symm
      rw [hvs] at hconv
      rw [hconv]
      refine convexHull_min (fun v hv => ?_) (convex_singleton u)
      have hv_in : Membership.mem verts v := Finset.mem_coe.mp hv
      by_contra hvu
      exact hemp (Exists.intro v (Finset.mem_erase.mpr (And.intro hvu hv_in)))
    have hdim0 : affDim P.sys.poly = 0 := by
      have hle := affDim_mono hsub
      have hbot : affDir ({u} : Set (Fin n -> Rat)) = Bot.bot := by
        rw [eq_bot_iff]; unfold affDir; rw [Submodule.span_le]
        intro z hz; cases hz with | intro a ha => cases ha.2 with | intro b hb =>
        rw [Set.mem_singleton_iff.mp ha.1, Set.mem_singleton_iff.mp hb.1, sub_self] at hb
        rw [hb.2]; exact Submodule.zero_mem _
      have hs0 : affDim ({u} : Set (Fin n -> Rat)) = 0 := by unfold affDim; rw [hbot, finrank_bot]
      omega
    omega
  cases Finset.exists_max_image (verts.erase u) (fun w => dotProduct c w) hne_er with
    | intro wmax hwmax =>
  let m : Rat := dotProduct c wmax
  have hm_lt : m < dotProduct c u :=
    hc_lt wmax ((hverts wmax).mp (Finset.erase_subset u _ hwmax.1)).1 (Finset.mem_erase.mp hwmax.1).1
  let delta : Rat := (m + dotProduct c u) / 2
  have hm_delta : m < delta := by dsimp only [delta]; linarith
  have hdelta_cu : delta < dotProduct c u := by dsimp only [delta]; linarith
  let SQ := addEqSys P.sys c delta
  let Q_u := SQ.poly
  have hQu_eq : Q_u = { x | Membership.mem P.sys.poly x /\ dotProduct c x = delta } :=
    addEqSys_poly P.sys c delta
  have hQu_bnd : IsBounded Q_u := isBounded_subset (fun x hx => by rw [hQu_eq] at hx; exact hx.1) P.bounded
  let tw (w : Fin n -> Rat) : Rat := (dotProduct c u - delta) / (dotProduct c u - dotProduct c w)
  let q (w : Fin n -> Rat) : Fin n -> Rat :=
    HSMul.hSMul (1 - tw w) u + HSMul.hSMul (tw w) w
  have hq_mem : forall w, Membership.mem adjU w -> Membership.mem Q_u (q w) := fun w hw => by
    have hw_v : Membership.mem verts w := (Finset.mem_filter.mp hw).1
    have hw_adj := (Finset.mem_filter.mp hw).2
    have hw_er : Membership.mem (verts.erase u) w := Finset.mem_erase.mpr (And.intro (Ne.symm hw_adj.1) hw_v)
    have hcw_le : dotProduct c w <= m := hwmax.2 w hw_er
    have hden : 0 < dotProduct c u - dotProduct c w := by linarith
    have htw_pos : 0 < tw w := div_pos (by linarith) hden
    have htw_lt : tw w < 1 := (div_lt_one hden).mpr (by linarith)
    rw [hQu_eq]
    refine And.intro (P.sys.poly_convex hu.1 hw_adj.2.2.1.1 (sub_nonneg.mpr (le_of_lt htw_lt))
      (le_of_lt htw_pos) (by ring)) ?_
    dsimp only [q]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hmul : tw w * (dotProduct c u - dotProduct c w) = dotProduct c u - delta := by
      dsimp only [tw]; field_simp [ne_of_gt hden]
    linarith
  let Vq := adjU.image q
  have hQu_conv : Q_u = convexHull Rat (Vq : Set (Fin n -> Rat)) := by
    apply Set.Subset.antisymm
    . intro x hxQ
      have hxQ' := hxQ
      rw [hQu_eq] at hxQ'
      let Su := P.tangentSys u
      have h0_Su : Membership.mem Su.poly 0 := And.intro (Matrix.mulVec_zero _) (fun i => by
        change (Su.B.mulVec 0) i <= 0; rw [Matrix.mulVec_zero, Pi.zero_apply])
      have hpt_Su : IsPointed Su := fun y hyA hyB => by
        have hbas := ((isVertex_iff_feasible_basicSol P.sys u).mp hu).2
        exact hbas.2 y hyA (fun i hi => by
          have h1 := congrFun hyB i
          change (Su.B.mulVec y) i = 0 at h1
          dsimp only [Su, Polytope.tangentSys] at h1
          change dotProduct (Matrix.of _ i) y = 0 at h1
          rw [matrix_of_row_dot] at h1
          simp only [mem_tightRows_iff.mpr hi, ite_true] at h1
          exact h1)
      have hxu_rec : Membership.mem Su.recCone (x - u) := by
        refine And.intro (by
          dsimp only [Su, Polytope.tangentSys]; rw [Matrix.mulVec_sub, hxQ'.1.1, hu.1.1, sub_self])
          (fun i => ?_)
        change dotProduct (Su.B i) (x - u) <= 0
        dsimp only [Su, Polytope.tangentSys]; rw [matrix_of_row_dot]
        split
        next hi =>
          rw [dotProduct_sub]
          change (P.sys.B.mulVec x) i - (P.sys.B.mulVec u) i <= 0
          linarith [hxQ'.1.2 i, mem_tightRows_iff.mp hi]
        . simp
      have hhull := pointed_hcone_eq_hull_extremeRays Su hpt_Su (Exists.intro 0 h0_Su)
      have hxu_hull : Membership.mem (PointedCone.hull Rat {r | IsExtremeRay Su.poly r}) (x - u) := by
        change Membership.mem (PointedCone.hull Rat {r | IsExtremeRay Su.poly r} : Set (Fin n -> Rat)) (x - u)
        rw [<- hhull]; exact hxu_rec
      rw [PointedCone.mem_hull_set] at hxu_hull
      cases hxu_hull with | intro fc hfc =>
      cases hfc with | intro hsupp hsum_spec =>
      let wOf (r : Fin n -> Rat) : Fin n -> Rat :=
        if h : IsExtremeRay Su.poly r then u + HSMul.hSMul (P.extremeRay_neighbor hu h).choose r else u
      have hwOf_adj : forall r, IsExtremeRay Su.poly r ->
          Membership.mem adjU (wOf r) /\
          Exists fun tStar : Rat => 0 < tStar /\ wOf r = u + HSMul.hSMul tStar r := fun r hr => by
        have hspec := (P.extremeRay_neighbor hu hr).choose_spec
        have hw_eq : wOf r = u + HSMul.hSMul (P.extremeRay_neighbor hu hr).choose r := by
          dsimp only [wOf]; simp only [hr, dite_true]
        refine And.intro (Finset.mem_filter.mpr (And.intro ((hverts _).mpr ?_) ?_))
          (Exists.intro _ (And.intro hspec.1 hw_eq))
        . rw [hw_eq]; exact hspec.2.2.2.1
        . rw [hw_eq]; exact hspec.2
      have hcr_neg : forall r, IsExtremeRay Su.poly r -> dotProduct c r < 0 := fun r hr => by
        have hr_rec : Membership.mem Su.recCone r := by
          rw [<- Su.recSet_eq_recCone (Exists.intro 0 h0_Su)]; exact hr.2.1
        have hr_aff : Membership.mem (affDir P.sys.poly) r := by
          rw [<- P.minDesc.ker_eq_affDir]; exact hr_rec.1
        have hr_cone : forall i, Membership.mem Tu i -> (P.sys.B.mulVec r) i <= 0 := fun i hi => by
          have h1 := hr_rec.2 i; change dotProduct (Su.B i) r <= 0 at h1
          dsimp only [Su, Polytope.tangentSys] at h1; rw [matrix_of_row_dot] at h1
          simp only [show Membership.mem (tightRows P.sys u) i from hi, ite_true] at h1
          exact h1
        exact hc_cone r hr_aff hr_cone hr.1
      let alpha (r : Fin n -> Rat) : Rat := fc r * (-dotProduct c r) / (dotProduct c u - delta)
      have halpha_nn : forall r, Membership.mem fc.support r -> 0 <= alpha r := fun r hr => by
        have hcr := hcr_neg r (hsupp hr)
        exact div_nonneg (mul_nonneg (hsum_spec.1 r) (by linarith)) (by linarith)
      have hterm : forall r, Membership.mem fc.support r ->
          HSMul.hSMul (alpha r) (q (wOf r) - u) = HSMul.hSMul (fc r) r := fun r hr => by
        have hcr := hcr_neg r (hsupp hr)
        cases (hwOf_adj r (hsupp hr)).2 with | intro tStar ht =>
        have hcw : dotProduct c u - dotProduct c (wOf r) = tStar * (-dotProduct c r) := by
          rw [ht.2, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
        have hden : Not (dotProduct c u - dotProduct c (wOf r) = 0) := by
          rw [hcw]; exact mul_ne_zero (ne_of_gt ht.1) (by linarith)
        have hqw : q (wOf r) - u = HSMul.hSMul ((dotProduct c u - delta) / (-dotProduct c r)) r := by
          have h1 : q (wOf r) - u = HSMul.hSMul (tw (wOf r)) (wOf r - u) := by
            dsimp only [q]; module
          rw [h1, ht.2, add_sub_cancel_left, smul_smul]
          congr 1
          dsimp only [tw]
          rw [<- ht.2, hcw]
          field_simp [ne_of_gt ht.1, ne_of_lt hcr]
        rw [hqw, smul_smul]
        congr 1
        dsimp only [alpha]
        field_simp [ne_of_lt hcr, (by linarith : Not (dotProduct c u - delta = 0))]
      have hsum_alpha : fc.support.sum alpha = 1 := by
        have hdot_xu : dotProduct c (x - u) = delta - dotProduct c u := by
          rw [dotProduct_sub, hxQ'.2]
        have hsum_vec : x - u = fc.support.sum (fun r => HSMul.hSMul (alpha r) (q (wOf r) - u)) := by
          rw [<- hsum_spec.2, Finsupp.sum]
          exact Finset.sum_congr rfl (fun r hr => (hterm r hr).symm)
        have hdot_rhs : dotProduct c (fc.support.sum (fun r => HSMul.hSMul (alpha r) (q (wOf r) - u))) =
            (fc.support.sum alpha) * (delta - dotProduct c u) := by
          rw [dotProduct_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun r hr => ?_)
          have hq_r := hq_mem (wOf r) (hwOf_adj r (hsupp hr)).1
          rw [hQu_eq] at hq_r
          rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, hq_r.2]
        rw [hsum_vec, hdot_rhs] at hdot_xu
        have hne_d : Not (delta - dotProduct c u = 0) := by linarith
        have hmul0 : (fc.support.sum alpha - 1) * (delta - dotProduct c u) = 0 := by
          rw [sub_mul, one_mul, hdot_xu, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hne_d)
      have hx_comb : x = fc.support.sum (fun r => HSMul.hSMul (alpha r) (q (wOf r))) := by
        have h1 : x - u = fc.support.sum (fun r => HSMul.hSMul (alpha r) (q (wOf r) - u)) := by
          rw [<- hsum_spec.2, Finsupp.sum]
          exact Finset.sum_congr rfl (fun r hr => (hterm r hr).symm)
        have h2 : fc.support.sum (fun r => HSMul.hSMul (alpha r) (q (wOf r) - u)) =
            fc.support.sum (fun r => HSMul.hSMul (alpha r) (q (wOf r))) - u := by
          calc fc.support.sum (fun r => HSMul.hSMul (alpha r) (q (wOf r) - u)) =
                fc.support.sum (fun r => HSMul.hSMul (alpha r) (q (wOf r)) - HSMul.hSMul (alpha r) u) := by
                  refine Finset.sum_congr rfl (fun r _ => by rw [smul_sub])
            _ = fc.support.sum (fun r => HSMul.hSMul (alpha r) (q (wOf r))) -
                  fc.support.sum (fun r => HSMul.hSMul (alpha r) u) :=
                  Finset.sum_sub_distrib (f := fun r => HSMul.hSMul (alpha r) (q (wOf r)))
                    (g := fun r => HSMul.hSMul (alpha r) u)
            _ = fc.support.sum (fun r => HSMul.hSMul (alpha r) (q (wOf r))) -
                  HSMul.hSMul (fc.support.sum alpha) u := by rw [<- Finset.sum_smul]
            _ = fc.support.sum (fun r => HSMul.hSMul (alpha r) (q (wOf r))) - u := by
                  rw [hsum_alpha, one_smul]
        rw [h2] at h1
        calc x = u + (x - u) := by module
          _ = fc.support.sum (fun r => HSMul.hSMul (alpha r) (q (wOf r))) := by rw [h1]; module
      rw [hx_comb]
      exact mem_convex_finset_sum (convex_convexHull Rat (Vq : Set (Fin n -> Rat)))
        fc.support (fun r => q (wOf r))
        (fun r hr => subset_convexHull Rat _ (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem q (hwOf_adj r (hsupp hr)).1)))
        alpha halpha_nn hsum_alpha
    . refine convexHull_min (fun y hy => ?_) SQ.poly_convex
      cases Finset.mem_image.mp (Finset.mem_coe.mp hy) with | intro w hw =>
      rw [<- hw.2]; exact hq_mem w hw.1
  have hrelP := P.faceRelInt (isFace_self P.sys.poly) P.nonempty
  cases hrelP.1 with | intro xstar hxstar =>
  have hxstar_lt : forall k : Fin P.q, (P.sys.B.mulVec xstar) k < P.sys.d k := fun k =>
    hxstar.2 k (fun hk => by
      have hss := (P.facet_isFacet k).2.1
      apply hss.ne
      apply Set.Subset.antisymm hss.subset
      intro z hzP; exact And.intro hzP ((mem_faceTightRows_iff.mp hk) z hzP))
  have hz0_ex : Exists fun z0 : Fin n -> Rat =>
      Membership.mem P.sys.poly z0 /\ dotProduct c z0 < delta /\
      forall k : Fin P.q, (P.sys.B.mulVec z0) k < P.sys.d k := by
    by_cases hcs : dotProduct c xstar < delta
    . exact Exists.intro xstar (And.intro hxstar.1 (And.intro hcs hxstar_lt))
    . let eps := (delta - m) / (2 * (dotProduct c xstar - m))
      have hwmaxP : Membership.mem P.sys.poly wmax :=
        ((hverts wmax).mp (Finset.erase_subset u _ hwmax.1)).1
      have hden : 0 < dotProduct c xstar - m := by linarith [not_lt.mp hcs]
      have heps_pos : 0 < eps := div_pos (by linarith) (by linarith)
      have heps_lt : eps < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let z0 := HSMul.hSMul (1 - eps) wmax + HSMul.hSMul eps xstar
      refine Exists.intro z0 (And.intro (P.sys.poly_convex hwmaxP hxstar.1
        (sub_nonneg.mpr (le_of_lt heps_lt)) (le_of_lt heps_pos) (by ring)) (And.intro ?_ (fun k => ?_)))
      . dsimp only [z0]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have h1 : eps * (dotProduct c xstar - m) = (delta - m) / 2 := by
          dsimp only [eps]; field_simp [ne_of_gt hden]
        change (1 - eps) * m + eps * dotProduct c xstar < delta; linarith
      . dsimp only [z0]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        have h1 : (P.sys.B.mulVec wmax) k <= P.sys.d k := hwmaxP.2 k
        have h2 : (P.sys.B.mulVec xstar) k < P.sys.d k := hxstar_lt k
        nlinarith
  cases hz0_ex with | intro z0 hz0 =>
  let t0 := (dotProduct c u - delta) / (dotProduct c u - dotProduct c z0)
  have ht0_pos : 0 < t0 := div_pos (by linarith) (by linarith)
  have ht0_lt : t0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let x0 := HSMul.hSMul (1 - t0) u + HSMul.hSMul t0 z0
  have hx0_Q : Membership.mem Q_u x0 := by
    rw [hQu_eq]
    refine And.intro (P.sys.poly_convex hu.1 hz0.1 (sub_nonneg.mpr (le_of_lt ht0_lt))
      (le_of_lt ht0_pos) (by ring)) ?_
    dsimp only [x0]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hmul : t0 * (dotProduct c u - dotProduct c z0) = dotProduct c u - delta := by
      dsimp only [t0]; field_simp [ne_of_gt (by linarith : 0 < dotProduct c u - dotProduct c z0)]
    linarith
  have hx0_lt : forall k : Fin P.q, (P.sys.B.mulVec x0) k < P.sys.d k := fun k => by
    dsimp only [x0]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have h1 : (P.sys.B.mulVec u) k <= P.sys.d k := hu.1.2 k
    have h2 : (P.sys.B.mulVec z0) k < P.sys.d k := hz0.2.2 k
    nlinarith
  have hdim_Qu : affDim Q_u + 1 = affDim P.sys.poly := by
    let lQ : RatLM (affDir P.sys.poly) Rat :=
      { toFun := fun w => dotProduct c w.1
        map_add' := fun a b => dotProduct_add c a.1 b.1
        map_smul' := fun r a => by simp [dotProduct_smul] }
    have hdirQ : affDir Q_u = Submodule.map (affDir P.sys.poly).subtype (LinearMap.ker lQ) := by
      apply le_antisymm
      . unfold affDir; rw [Submodule.span_le]
        intro z hz; cases hz with | intro a ha => cases ha.2 with | intro b hb =>
        have haQ := ha.1; have hbQ := hb.1; rw [hQu_eq] at haQ hbQ
        have hzP : Membership.mem (affDir P.sys.poly) z := Submodule.subset_span
          (Exists.intro a (And.intro haQ.1 (Exists.intro b (And.intro hbQ.1 hb.2))))
        refine Exists.intro (Subtype.mk z hzP) (And.intro ?_ rfl)
        change dotProduct c z = 0; rw [hb.2, dotProduct_sub, haQ.2, hbQ.2, sub_self]
      . intro w hw; cases hw with | intro wsub hwsub =>
        rw [<- hwsub.2]
        have hx0Q' := hx0_Q; rw [hQu_eq] at hx0Q'
        cases P.exists_pos_step_mem hx0Q'.1 wsub.2 (fun j hj => absurd hj (ne_of_lt (hx0_lt j))) with
          | intro s0 hs0 =>
        have hstep : Membership.mem Q_u (x0 + HSMul.hSMul s0 wsub.1) := by
          rw [hQu_eq]; refine And.intro hs0.2 ?_
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hx0Q'.2]
          have hc0 : dotProduct c wsub.1 = 0 := hwsub.1
          rw [hc0, mul_zero, add_zero]
        have h1 : HSMul.hSMul s0 wsub.1 = (x0 + HSMul.hSMul s0 wsub.1) - x0 := by module
        have hdir : Membership.mem (affDir Q_u) (HSMul.hSMul s0 wsub.1) :=
          Submodule.subset_span (Exists.intro _ (And.intro hstep (Exists.intro x0 (And.intro hx0_Q h1))))
        have h2 : HSMul.hSMul (1 / s0) (HSMul.hSMul s0 wsub.1) = wsub.1 := by
          rw [smul_smul, (by field_simp [ne_of_gt hs0.1] : (1 / s0) * s0 = 1), one_smul]
        change Membership.mem (affDir Q_u) wsub.1; rw [<- h2]; exact Submodule.smul_mem _ _ hdir
    have hrn := LinearMap.finrank_range_add_finrank_ker lQ
    have hker_eq : Module.finrank Rat (LinearMap.ker lQ) = affDim Q_u := by
      unfold affDim; rw [hdirQ, Submodule.finrank_map_subtype_eq]
    have hrange_le : Module.finrank Rat (LinearMap.range lQ) <= 1 := by
      have h := Submodule.finrank_le (LinearMap.range lQ); rwa [Module.finrank_self] at h
    have hrange_pos : 0 < Module.finrank Rat (LinearMap.range lQ) := by
      have hbot : Not (LinearMap.range lQ = Bot.bot) := fun heq => by
        have hz_dir : Membership.mem (affDir P.sys.poly) (z0 - u) := Submodule.subset_span
          (Exists.intro z0 (And.intro hz0.1 (Exists.intro u (And.intro hu.1 rfl))))
        have hmem := LinearMap.mem_range_self lQ (Subtype.mk (z0 - u) hz_dir)
        rw [heq, Submodule.mem_bot] at hmem
        change dotProduct c (z0 - u) = 0 at hmem
        rw [dotProduct_sub] at hmem; linarith
      exact Nat.pos_of_ne_zero (fun h0 => hbot ((Submodule.finrank_eq_zero).mp h0))
    change Module.finrank Rat (LinearMap.range lQ) + Module.finrank Rat (LinearMap.ker lQ) =
      affDim P.sys.poly at hrn
    omega
  have hVq_ne : Vq.Nonempty := by
    by_contra hemp
    have hVe : Vq = EmptyCollection.emptyCollection := Finset.not_nonempty_iff_eq_empty.mp hemp
    have hx0' := hx0_Q
    rw [hQu_conv, hVe, Finset.coe_empty, convexHull_empty] at hx0'
    exact hx0'
  have hdim_le_Vq : affDim P.sys.poly <= Vq.card := by
    have h1 := affDim_convexHull_finset_le Vq hVq_ne
    rw [<- hQu_conv] at h1
    omega
  have hcard_eq : adjU.card =
      ((finite_vertices P.sys).choose.filter (fun w => IsAdjacent P.sys.poly u w)).card := by
    congr 1
  have hcard_le : adjU.card <= affDim P.sys.poly := by rw [hcard_eq]; exact hadj
  have hVq_eq : Vq.card = affDim P.sys.poly := by
    have h1 : Vq.card <= adjU.card := Finset.card_image_le
    omega
  have hTu_le : Tu.card <= Vq.card := by
    have hex_miss : forall i : Fin P.q, Membership.mem Tu i ->
        Exists fun v0 : Fin n -> Rat =>
          Membership.mem Vq v0 /\
          (forall v : Fin n -> Rat, Membership.mem (Vq.erase v0) v ->
            (P.sys.B.mulVec v) i = P.sys.d i) /\
          Exists fun pi : Fin n -> Rat =>
            Membership.mem Q_u pi /\ (P.sys.B.mulVec pi) i = P.sys.d i /\
            forall j : Fin P.q, Not (j = i) -> (P.sys.B.mulVec pi) j < P.sys.d j := by
      intro i hi
      have hFi_fac := P.facet_isFacet i
      have hrelFi := P.faceRelInt hFi_fac.2.2.1 hFi_fac.1
      cases hrelFi.1 with | intro yi hyi =>
      have hJFi : faceTightRows P.sys (P.facet i) = ({i} : Finset (Fin P.q)) := by
        apply Finset.Subset.antisymm
        . intro j hj
          have hsub_ij : Set.Subset (P.facet i) (P.facet j) := fun x hx =>
            And.intro hx.1 ((mem_faceTightRows_iff.mp hj) x hx)
          rw [Finset.mem_singleton, (P.facet_inj (facet_subset_eq hFi_fac (P.facet_isFacet j) hsub_ij)).symm]
        . intro j hj
          rw [Finset.mem_singleton.mp hj, mem_faceTightRows_iff]
          exact fun _ hx => hx.2
      have hyi_lt : forall j : Fin P.q, Not (j = i) -> (P.sys.B.mulVec yi) j < P.sys.d j := fun j hji =>
        hyi.2 j (by rw [hJFi, Finset.mem_singleton]; exact hji)
      have hwi_ex : Exists fun wi : Fin n -> Rat =>
          IsVertex P.sys.poly wi /\ Membership.mem (P.facet i) wi /\ Not (wi = u) := by
        by_contra hno
        have hconv_Fi := face_eq_convexHull_vertices P.sys P.bounded hFi_fac.2.2.1 hFi_fac.1
        have hsub_u : Set.Subset (P.facet i) ({u} : Set (Fin n -> Rat)) := by
          rw [hconv_Fi]
          refine convexHull_min (fun w hw => ?_) (convex_singleton u)
          by_contra hwu
          exact hno (Exists.intro w (And.intro hw.1 (And.intro hw.2 hwu)))
        have hdim0 : affDim (P.facet i) = 0 := by
          have h1 := affDim_mono hsub_u
          have hbot : affDir ({u} : Set (Fin n -> Rat)) = Bot.bot := by
            rw [eq_bot_iff]; unfold affDir; rw [Submodule.span_le]
            intro z hz; cases hz with | intro a ha => cases ha.2 with | intro b hb =>
            rw [Set.mem_singleton_iff.mp ha.1, Set.mem_singleton_iff.mp hb.1, sub_self] at hb
            rw [hb.2]; exact Submodule.zero_mem _
          have hs0 : affDim ({u} : Set (Fin n -> Rat)) = 0 := by unfold affDim; rw [hbot, finrank_bot]
          omega
        have hdi := hFi_fac.2.2.2
        omega
      cases hwi_ex with | intro wi hwi =>
      have hwi_er : Membership.mem (verts.erase u) wi :=
        Finset.mem_erase.mpr (And.intro hwi.2.2 ((hverts wi).mpr hwi.1))
      have hwi_m : dotProduct c wi <= m := hwmax.2 wi hwi_er
      have hzi_ex : Exists fun zi : Fin n -> Rat =>
          Membership.mem (P.facet i) zi /\ dotProduct c zi < delta /\
          forall j : Fin P.q, Not (j = i) -> (P.sys.B.mulVec zi) j < P.sys.d j := by
        by_cases hcy : dotProduct c yi < delta
        . exact Exists.intro yi (And.intro hyi.1 (And.intro hcy hyi_lt))
        . have hden : 0 < dotProduct c yi - m := by linarith [not_lt.mp hcy]
          let epsi := (delta - m) / (2 * (dotProduct c yi - m))
          have heps_pos : 0 < epsi := div_pos (by linarith) (by linarith)
          have heps_lt : epsi < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          let zi := HSMul.hSMul (1 - epsi) wi + HSMul.hSMul epsi yi
          refine Exists.intro zi (And.intro (And.intro
            (P.sys.poly_convex hwi.1.1 hyi.1.1 (sub_nonneg.mpr (le_of_lt heps_lt))
              (le_of_lt heps_pos) (by ring)) ?_) (And.intro ?_ (fun j hji => ?_)))
          . dsimp only [zi]
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
              Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hwi.2.1.2, hyi.1.2]
            ring
          . dsimp only [zi]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
            have h1 : epsi * (dotProduct c yi - m) = (delta - m) / 2 := by
              dsimp only [epsi]; field_simp [ne_of_gt hden]
            have hwi_le : (1 - epsi) * dotProduct c wi <= (1 - epsi) * m :=
              mul_le_mul_of_nonneg_left hwi_m (sub_nonneg.mpr (le_of_lt heps_lt))
            linarith
          . dsimp only [zi]
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
              Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
            have h1 : (P.sys.B.mulVec wi) j <= P.sys.d j := hwi.1.1.2 j
            have h2 : (P.sys.B.mulVec yi) j < P.sys.d j := hyi_lt j hji
            nlinarith
      cases hzi_ex with | intro zi hzi =>
      let ti := (dotProduct c u - delta) / (dotProduct c u - dotProduct c zi)
      have hti_pos : 0 < ti := div_pos (by linarith) (by linarith)
      have hti_lt : ti < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      let pi := HSMul.hSMul (1 - ti) u + HSMul.hSMul ti zi
      have hpi_Q : Membership.mem Q_u pi := by
        rw [hQu_eq]
        refine And.intro (P.sys.poly_convex hu.1 hzi.1.1 (sub_nonneg.mpr (le_of_lt hti_lt))
          (le_of_lt hti_pos) (by ring)) ?_
        dsimp only [pi]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hmul : ti * (dotProduct c u - dotProduct c zi) = dotProduct c u - delta := by
          dsimp only [ti]; field_simp [ne_of_gt (by linarith : 0 < dotProduct c u - dotProduct c zi)]
        linarith
      have hpi_i : (P.sys.B.mulVec pi) i = P.sys.d i := by
        dsimp only [pi]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mem_tightRows_iff.mp hi, hzi.1.2]
        ring
      have hpi_lt : forall j : Fin P.q, Not (j = i) -> (P.sys.B.mulVec pi) j < P.sys.d j := fun j hji => by
        dsimp only [pi]
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        have h1 : (P.sys.B.mulVec u) j <= P.sys.d j := hu.1.2 j
        have h2 : (P.sys.B.mulVec zi) j < P.sys.d j := hzi.2.2 j hji
        nlinarith
      let Fi : Set (Fin n -> Rat) := { x | Membership.mem Q_u x /\ (P.sys.B.mulVec x) i = P.sys.d i }
      have hFi_face : IsFace Q_u Fi := by
        refine And.intro (fun _ hx => hx.1)
          (Or.inr (Exists.intro (P.sys.B i) (Exists.intro (P.sys.d i)
            (And.intro (fun x hx => by rw [hQu_eq] at hx; exact hx.1.2 i) rfl))))
      have hdim_Fi : affDim Q_u <= affDim Fi + 1 := by
        have hFeq_b : Fi = { x | Membership.mem Q_u x /\ dotProduct (P.sys.B i) x = P.sys.d i } := rfl
        rw [hFeq_b]
        refine affDim_le_face_add_one (P.sys.B i) (P.sys.d i) (fun w hw hwi0 => ?_)
        have hwP : Membership.mem (affDir P.sys.poly) w :=
          affDir_mono (fun x hx => by rw [hQu_eq] at hx; exact hx.1) hw
        have hwc : dotProduct c w = 0 := by
          have aux_c : forall v : Fin n -> Rat, Membership.mem (affDir Q_u) v -> dotProduct c v = 0 := by
            intro v hv
            induction hv using Submodule.span_induction with
            | mem _ h =>
              cases h with | intro a ha => cases ha.2 with | intro b hb =>
              have ha' := ha.1; have hb' := hb.1; rw [hQu_eq] at ha' hb'
              rw [hb.2, dotProduct_sub, ha'.2, hb'.2, sub_self]
            | zero => simp
            | add _ _ _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
            | smul r _ _ ha => rw [dotProduct_smul, smul_eq_mul, ha, mul_zero]
          exact aux_c w hw
        have hpi_P := hpi_Q; rw [hQu_eq] at hpi_P
        cases P.exists_pos_step_mem hpi_P.1 hwP (fun j hj => by
          by_cases hji : j = i
          . rw [hji]; exact le_of_eq hwi0
          . exact absurd hj (ne_of_lt (hpi_lt j hji))) with | intro s0 hs0 =>
        have hstep_Fi : Membership.mem { x | Membership.mem Q_u x /\ dotProduct (P.sys.B i) x = P.sys.d i }
            (pi + HSMul.hSMul s0 w) := by
          refine And.intro ?_ ?_
          . rw [hQu_eq]; refine And.intro hs0.2 ?_
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hpi_P.2, hwc, mul_zero, add_zero]
          . change (P.sys.B.mulVec (pi + HSMul.hSMul s0 w)) i = P.sys.d i
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hpi_i]
            have h0 : (P.sys.B.mulVec w) i = 0 := hwi0
            rw [h0, mul_zero, add_zero]
        have h1 : HSMul.hSMul s0 w = (pi + HSMul.hSMul s0 w) - pi := by module
        have hdir : Membership.mem (affDir { x | Membership.mem Q_u x /\
            dotProduct (P.sys.B i) x = P.sys.d i }) (HSMul.hSMul s0 w) :=
          Submodule.subset_span (Exists.intro _ (And.intro hstep_Fi
            (Exists.intro pi (And.intro (And.intro hpi_Q hpi_i) h1))))
        have h2 : HSMul.hSMul (1 / s0) (HSMul.hSMul s0 w) = w := by
          rw [smul_smul, (by field_simp [ne_of_gt hs0.1] : (1 / s0) * s0 = 1), one_smul]
        rw [<- h2]; exact Submodule.smul_mem _ _ hdir
      let Si := Vq.filter (fun v => (P.sys.B.mulVec v) i = P.sys.d i)
      have hFi_conv := face_eq_convexHull_vertices SQ hQu_bnd hFi_face (Exists.intro pi (And.intro hpi_Q hpi_i))
      have hFi_sub_Si : Set.Subset Fi (convexHull Rat (Si : Set (Fin n -> Rat))) := by
        nth_rw 1 [hFi_conv]
        refine convexHull_min (fun v hv => subset_convexHull Rat _ (Finset.mem_coe.mpr ?_))
          (convex_convexHull Rat _)
        have hv_Vq : Membership.mem Vq v := isVertex_mem_of_subset_convexHull (P := Q_u)
          (fun s hs => by
            cases Finset.mem_image.mp (Finset.mem_coe.mp hs) with | intro w hw =>
            rw [<- hw.2]; exact hq_mem w hw.1)
          (by rw [hQu_conv]; exact Set.Subset.rfl) hv.1
        exact Finset.mem_filter.mpr (And.intro hv_Vq hv.2.2)
      have hSi_ne : Si.Nonempty := by
        by_contra hemp
        have hSe : Si = EmptyCollection.emptyCollection := Finset.not_nonempty_iff_eq_empty.mp hemp
        have hmem := hFi_sub_Si (And.intro hpi_Q hpi_i)
        rw [hSe, Finset.coe_empty, convexHull_empty] at hmem
        exact hmem
      have hSi_ge : affDim P.sys.poly - 1 <= Si.card := by
        have h1 := affDim_convexHull_finset_le Si hSi_ne
        have h2 : affDim Fi <= affDim (convexHull Rat (Si : Set (Fin n -> Rat))) :=
          affDim_mono hFi_sub_Si
        omega
      have hSi_lt : Si.card < Vq.card := by
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          (And.intro (Finset.filter_subset _ _) (fun heq => ?_)))
        have hx0_in : Membership.mem (convexHull Rat (Si : Set (Fin n -> Rat))) x0 := by
          rw [heq, <- hQu_conv]; exact hx0_Q
        have hSi_tight : Set.Subset (convexHull Rat (Si : Set (Fin n -> Rat)))
            { x | (P.sys.B.mulVec x) i = P.sys.d i } :=
          convexHull_min (fun v hv => (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2)
            (fun x1 hx1 x2 hx2 a b _ _ hab => by
              change (P.sys.B.mulVec (HSMul.hSMul a x1 + HSMul.hSMul b x2)) i = P.sys.d i
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
                Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx1, hx2]
              calc a * P.sys.d i + b * P.sys.d i = (a + b) * P.sys.d i := by ring
                _ = P.sys.d i := by rw [hab, one_mul])
        exact ne_of_lt (hx0_lt i) (hSi_tight hx0_in)
      have hdiff1 : (Vq \ Si).card = 1 := by
        have hs := Finset.card_sdiff_add_card_inter Vq Si
        have hinter : Inter.inter Vq Si = Si := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
        rw [hinter] at hs
        omega
      cases Finset.card_eq_one.mp hdiff1 with | intro v0 hv0 =>
      have hv0_Vq : Membership.mem Vq v0 := by
        have hm : Membership.mem ({v0} : Finset (Fin n -> Rat)) v0 := Finset.mem_singleton_self v0
        rw [<- hv0] at hm
        exact (Finset.mem_sdiff.mp hm).1
      have hsub_er : Vq.erase v0 <= Si := fun v hv => by
        have hne_v := (Finset.mem_erase.mp hv).1
        have hv_in := Finset.erase_subset v0 _ hv
        by_contra hnot
        have hm : Membership.mem (Vq \ Si) v := Finset.mem_sdiff.mpr (And.intro hv_in hnot)
        rw [hv0, Finset.mem_singleton] at hm
        exact hne_v hm
      exact Exists.intro v0 (And.intro hv0_Vq (And.intro
        (fun v hv => (Finset.mem_filter.mp (hsub_er hv)).2)
        (Exists.intro pi (And.intro hpi_Q (And.intro hpi_i hpi_lt)))))
    have hex_miss' : forall i : Fin P.q, Exists fun v0 : Fin n -> Rat =>
        Membership.mem Tu i ->
          Membership.mem Vq v0 /\
          (forall v : Fin n -> Rat, Membership.mem (Vq.erase v0) v ->
            (P.sys.B.mulVec v) i = P.sys.d i) /\
          Exists fun pi : Fin n -> Rat =>
            Membership.mem Q_u pi /\ (P.sys.B.mulVec pi) i = P.sys.d i /\
            forall j : Fin P.q, Not (j = i) -> (P.sys.B.mulVec pi) j < P.sys.d j := fun i => by
      by_cases hi : Membership.mem Tu i
      . cases hex_miss i hi with | intro v0 hv0 =>
        exact Exists.intro v0 (fun _ => hv0)
      . exact Exists.intro 0 (fun h => absurd h hi)
    choose vmiss hvmiss using hex_miss'
    have hinj_miss : Set.InjOn vmiss (Tu : Set (Fin P.q)) := by
      intro i1 hi1 i2 hi2 heq
      by_contra hne
      have hi1' := Finset.mem_coe.mp hi1
      have hi2' := Finset.mem_coe.mp hi2
      cases (hvmiss i1 hi1').2.2 with | intro p1 hp1 =>
      have hp1_in : Membership.mem Q_u p1 := hp1.1
      rw [hQu_conv] at hp1_in
      have hmax : dotProduct (P.sys.B i1) p1 = P.sys.d i1 := hp1.2.1
      have hsub_hull : Membership.mem (convexHull Rat ((Vq.erase (vmiss i1) : Finset _) :
          Set (Fin n -> Rat))) p1 := by
        by_contra hnot
        have hVne : (Vq.erase (vmiss i1)).Nonempty := by
          have hcard_er : (Vq.erase (vmiss i1)).card = affDim P.sys.poly - 1 := by
            rw [Finset.card_erase_of_mem (hvmiss i1 hi1').1, hVq_eq]
          exact Finset.card_pos.mp (by omega)
        have hv0_lt : (P.sys.B.mulVec (vmiss i1)) i1 < P.sys.d i1 := by
          have hv0_Q : Membership.mem Q_u (vmiss i1) := by
            rw [hQu_conv]
            exact subset_convexHull Rat _ (Finset.mem_coe.mpr (hvmiss i1 hi1').1)
          rw [hQu_eq] at hv0_Q
          refine lt_of_le_of_ne (hv0_Q.1.2 i1) (fun heq_i => ?_)
          have hall_V : forall v, Membership.mem Vq v -> (P.sys.B.mulVec v) i1 = P.sys.d i1 := by
            intro v hv
            by_cases hvv0 : v = vmiss i1
            . rwa [hvv0]
            . exact (hvmiss i1 hi1').2.1 v (Finset.mem_erase.mpr (And.intro hvv0 hv))
          have htight_Q : Set.Subset Q_u { x | (P.sys.B.mulVec x) i1 = P.sys.d i1 } := by
            rw [hQu_conv]
            refine convexHull_min (fun v hv => hall_V v (Finset.mem_coe.mp hv)) ?_
            intro x1 hx1 x2 hx2 a b _ _ hab
            change (P.sys.B.mulVec (HSMul.hSMul a x1 + HSMul.hSMul b x2)) i1 = P.sys.d i1
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
              Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx1, hx2]
            calc a * P.sys.d i1 + b * P.sys.d i1 = (a + b) * P.sys.d i1 := by ring
              _ = P.sys.d i1 := by rw [hab, one_mul]
          exact ne_of_lt (hx0_lt i1) (htight_Q hx0_Q)
        have hconv_Vq : Set.Subset Q_u
            { x | Exists fun a : Rat => 0 <= a /\ a <= 1 /\
              Exists fun y : Fin n -> Rat =>
                Membership.mem (convexHull Rat ((Vq.erase (vmiss i1) : Finset _) :
                  Set (Fin n -> Rat))) y /\
                x = HSMul.hSMul a (vmiss i1) + HSMul.hSMul (1 - a) y } := by
          rw [hQu_conv]
          let S_mix := { x | Exists fun a : Rat => 0 <= a /\ a <= 1 /\
            Exists fun y : Fin n -> Rat =>
              Membership.mem (convexHull Rat ((Vq.erase (vmiss i1) : Finset _) :
                Set (Fin n -> Rat))) y /\
              x = HSMul.hSMul a (vmiss i1) + HSMul.hSMul (1 - a) y }
          refine convexHull_min (fun v hv => ?_) (fun x1 hx1 x2 hx2 r1 r2 hr1 hr2 hr12 => ?_)
          . by_cases hvv0 : v = vmiss i1
            . cases hVne with | intro y0 hy0 =>
              exact Exists.intro 1 (And.intro zero_le_one (And.intro le_rfl
                (Exists.intro y0 (And.intro (subset_convexHull Rat _ (Finset.mem_coe.mpr hy0))
                  (by rw [hvv0]; module)))))
            . exact Exists.intro 0 (And.intro le_rfl (And.intro zero_le_one
                (Exists.intro v (And.intro (subset_convexHull Rat _ (Finset.mem_coe.mpr
                  (Finset.mem_erase.mpr (And.intro hvv0 (Finset.mem_coe.mp hv)))))
                  (by module)))))
          . cases hx1 with | intro a1 ha1 => cases ha1.2.2 with | intro y1 hy1 =>
            cases hx2 with | intro a2 ha2 => cases ha2.2.2 with | intro y2 hy2 =>
            let a' := r1 * a1 + r2 * a2
            have ha'_nn : 0 <= a' := add_nonneg (mul_nonneg hr1 ha1.1) (mul_nonneg hr2 ha2.1)
            have ha'_le : a' <= 1 := by
              have : r1 * a1 + r2 * a2 <= r1 * 1 + r2 * 1 :=
                add_le_add (mul_le_mul_of_nonneg_left ha1.2.1 hr1)
                  (mul_le_mul_of_nonneg_left ha2.2.1 hr2)
              linarith
            by_cases h1a : 1 - a' = 0
            . cases hVne with | intro y0 hy0 =>
              refine Exists.intro 1 (And.intro zero_le_one (And.intro le_rfl
                (Exists.intro y0 (And.intro (subset_convexHull Rat _ (Finset.mem_coe.mpr hy0)) ?_))))
              have hr1' : r1 * (1 - a1) = 0 := by
                have := mul_nonneg hr1 (sub_nonneg.mpr ha1.2.1)
                have := mul_nonneg hr2 (sub_nonneg.mpr ha2.2.1)
                linarith
              have hr2' : r2 * (1 - a2) = 0 := by
                have := mul_nonneg hr1 (sub_nonneg.mpr ha1.2.1)
                have := mul_nonneg hr2 (sub_nonneg.mpr ha2.2.1)
                linarith
              rw [hy1.2, hy2.2]
              simp only [smul_add, smul_smul, hr1', hr2', zero_smul, add_zero]
              have ha'1 : a' = 1 := by linarith
              have hr12_eq : r1 * a1 + r2 * a2 = 1 := ha'1
              rw [sub_self, zero_smul, add_zero, one_smul, <- add_smul, hr12_eq, one_smul]
            . have hden_pos : 0 < 1 - a' := lt_of_le_of_ne (sub_nonneg.mpr ha'_le) (Ne.symm h1a)
              let y' := HSMul.hSMul (r1 * (1 - a1) / (1 - a')) y1 +
                HSMul.hSMul (r2 * (1 - a2) / (1 - a')) y2
              refine Exists.intro a' (And.intro ha'_nn (And.intro ha'_le
                (Exists.intro y' (And.intro ((convex_convexHull Rat _) hy1.1 hy2.1
                  (div_nonneg (mul_nonneg hr1 (sub_nonneg.mpr ha1.2.1)) (le_of_lt hden_pos))
                  (div_nonneg (mul_nonneg hr2 (sub_nonneg.mpr ha2.2.1)) (le_of_lt hden_pos))
                  (by rw [<- add_div, div_eq_one_iff_eq (ne_of_gt hden_pos)]; dsimp only [a']; linarith)) ?_))))
              rw [hy1.2, hy2.2]
              dsimp only [y']
              ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have hc1 : (1 - a') * (r1 * (1 - a1) / (1 - a')) = r1 * (1 - a1) := by
                field_simp [ne_of_gt hden_pos]
              have hc2 : (1 - a') * (r2 * (1 - a2) / (1 - a')) = r2 * (1 - a2) := by
                field_simp [ne_of_gt hden_pos]
              calc r1 * (a1 * vmiss i1 j + (1 - a1) * y1 j) + r2 * (a2 * vmiss i1 j + (1 - a2) * y2 j)
                  = a' * vmiss i1 j + (r1 * (1 - a1) * y1 j + r2 * (1 - a2) * y2 j) := by
                      dsimp only [a']; ring
                _ = a' * vmiss i1 j + (1 - a') *
                      (r1 * (1 - a1) / (1 - a') * y1 j + r2 * (1 - a2) / (1 - a') * y2 j) := by
                      rw [mul_add, <- mul_assoc, <- mul_assoc, hc1, hc2]
        cases hconv_Vq hp1.1 with | intro a ha => cases ha.2.2 with | intro y hy =>
        by_cases ha0 : a = 0
        . apply hnot; rw [hy.2, ha0, zero_smul, zero_add, sub_zero, one_smul]; exact hy.1
        . have ha_pos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
          have hy_le : (P.sys.B.mulVec y) i1 <= P.sys.d i1 := by
            have hyQ : Membership.mem Q_u y := by
              rw [hQu_conv]
              exact convexHull_mono (fun _ hz => Finset.erase_subset _ _ (Finset.mem_coe.mp hz)) hy.1
            rw [hQu_eq] at hyQ; exact hyQ.1.2 i1
          have hp1_lt_i1 : (P.sys.B.mulVec p1) i1 < P.sys.d i1 := by
            rw [hy.2, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
              Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
            nlinarith
          exact ne_of_lt hp1_lt_i1 hmax
      have hp1_i2 : (P.sys.B.mulVec p1) i2 = P.sys.d i2 := by
        have hsub2 : Set.Subset (convexHull Rat ((Vq.erase (vmiss i1) : Finset _) :
            Set (Fin n -> Rat))) { x | (P.sys.B.mulVec x) i2 = P.sys.d i2 } :=
          convexHull_min (fun v hv => by
            have hv' : Membership.mem (Vq.erase (vmiss i2)) v := by rw [<- heq]; exact Finset.mem_coe.mp hv
            exact (hvmiss i2 hi2').2.1 v hv')
            (fun x1 hx1 x2 hx2 a b _ _ hab => by
              change (P.sys.B.mulVec (HSMul.hSMul a x1 + HSMul.hSMul b x2)) i2 = P.sys.d i2
              rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
                Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hx1, hx2]
              calc a * P.sys.d i2 + b * P.sys.d i2 = (a + b) * P.sys.d i2 := by ring
                _ = P.sys.d i2 := by rw [hab, one_mul])
        exact hsub2 hsub_hull
      exact ne_of_lt (hp1.2.2 i2 (Ne.symm hne)) hp1_i2
    exact Finset.card_le_card_of_injOn vmiss (fun i hi => (hvmiss i hi).1) hinj_miss
  have hTu_ge : affDim P.sys.poly <= Tu.card := P.affDim_le_card_tightRows hu
  change Tu.card = affDim P.sys.poly
  omega

/-- Every minimal-description bounded rational polytope `P` of affine dimension `affDim P <= 1`
is simple: vertices of a `0`-polytope lie in `0` facets, and every facet of a `1`-polytope
is a singleton `0`-face, so two distinct facets cannot share a vertex. -/
theorem Polytope.simple_of_affDim_le_one {n : Nat} (P : Polytope n)
    (hd : affDim P.sys.poly <= 1) : IsSimple P.sys.poly := by
  rw [P.isSimple_iff]
  intro v hv
  have hge := P.affDim_le_card_tightRows hv
  have hle : (tightRows P.sys v).card <= affDim P.sys.poly := by
    by_cases hd0 : affDim P.sys.poly = 0
    . suffices hemp : tightRows P.sys v = EmptyCollection.emptyCollection by
        rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i _
      have hfac := (P.facet_isFacet i).2.2.2
      omega
    . have hd1 : affDim P.sys.poly = 1 := by omega
      have hsub1 : (tightRows P.sys v).card <= 1 := by
        rw [Finset.card_le_one]
        intro i1 hi1 i2 hi2
        have hF1 := P.facet_isFacet i1
        have hF2 := P.facet_isFacet i2
        have hdim0_1 : affDim (P.facet i1) = 0 := by have := hF1.2.2.2; omega
        have hdim0_2 : affDim (P.facet i2) = 0 := by have := hF2.2.2.2; omega
        unfold affDim at hdim0_1 hdim0_2
        have hv1 : Membership.mem (P.facet i1) v := And.intro hv.1 (mem_tightRows_iff.mp hi1)
        have hv2 : Membership.mem (P.facet i2) v := And.intro hv.1 (mem_tightRows_iff.mp hi2)
        have hbot1 : affDir (P.facet i1) = Bot.bot := Submodule.finrank_eq_zero.mp hdim0_1
        have hbot2 : affDir (P.facet i2) = Bot.bot := Submodule.finrank_eq_zero.mp hdim0_2
        have hFeq : P.facet i1 = P.facet i2 := by
          ext x
          constructor <;> intro hx
          . have hdiff1 : Membership.mem (affDir (P.facet i1)) (x - v) :=
              Submodule.subset_span (Exists.intro x (And.intro hx (Exists.intro v (And.intro hv1 rfl))))
            rw [hbot1, Submodule.mem_bot] at hdiff1
            rw [sub_eq_zero.mp hdiff1]; exact hv2
          . have hdiff2 : Membership.mem (affDir (P.facet i2)) (x - v) :=
              Submodule.subset_span (Exists.intro x (And.intro hx (Exists.intro v (And.intro hv2 rfl))))
            rw [hbot2, Submodule.mem_bot] at hdiff2
            rw [sub_eq_zero.mp hdiff2]; exact hv1
        exact P.facet_inj hFeq
      omega
  omega

/-- At any vertex `u` of a `Polytope n` satisfying `(tightRows P.sys u).card = affDim P.sys.poly`,
the vertex degree `|{w | IsAdjacent P u w}|` equals `affDim P.sys.poly`. -/
theorem Polytope.card_adj_eq_affDim_of_simple_vertex {n : Nat} (P : Polytope n)
    {u : Fin n -> Rat} (hu : IsVertex P.sys.poly u)
    (hdeg : (tightRows P.sys u).card = affDim P.sys.poly) :
    let verts := (finite_vertices P.sys).choose
    letI : DecidablePred (fun w => IsAdjacent P.sys.poly u w) := Classical.decPred _
    (verts.filter (fun w => IsAdjacent P.sys.poly u w)).card = affDim P.sys.poly := by
  classical
  let verts := (finite_vertices P.sys).choose
  have hverts : forall v, Membership.mem verts v <-> IsVertex P.sys.poly v :=
    (finite_vertices P.sys).choose_spec
  let adjU := verts.filter (fun w => IsAdjacent P.sys.poly u w)
  have hcard_eq : adjU.card =
      ((finite_vertices P.sys).choose.filter (fun w => IsAdjacent P.sys.poly u w)).card := by
    congr 1
  dsimp only
  rw [<- hcard_eq, <- hdeg]
  have hex : forall i : Fin P.q, Exists fun w : Fin n -> Rat =>
      Membership.mem (tightRows P.sys u) i ->
        IsAdjacent P.sys.poly u w /\ Not (Membership.mem (P.facet i) w) /\
        (tightRows P.sys u).erase i <= tightRows P.sys w /\
        (forall w' : Fin n -> Rat, IsAdjacent P.sys.poly u w' ->
          Not (Membership.mem (P.facet i) w') -> w' = w) := fun i => by
    by_cases hi : Membership.mem (tightRows P.sys u) i
    . cases P.simple_vertex_swap_char hu hdeg hi with | intro w hw =>
      exact Exists.intro w (fun _ =>
        And.intro hw.1 (And.intro hw.2.1 (And.intro hw.2.2.1 hw.2.2.2.1)))
    . exact Exists.intro 0 (fun h => absurd h hi)
  choose swap hswap using hex
  refine (Finset.card_bij (fun i _ => swap i) (fun i hi => ?_)
    (fun i1 hi1 i2 hi2 heq => ?_) (fun w hw => ?_)).symm
  . have hs := hswap i hi
    exact Finset.mem_filter.mpr (And.intro ((hverts (swap i)).mpr hs.1.2.2.1) hs.1)
  . by_contra hne
    have hs1 := hswap i1 hi1
    have hs2 := hswap i2 hi2
    have hm1 : Membership.mem ((tightRows P.sys u).erase i2) i1 :=
      Finset.mem_erase.mpr (And.intro hne hi1)
    have hm2 : Membership.mem (tightRows P.sys (swap i2)) i1 := hs2.2.2.1 hm1
    rw [<- heq] at hm2
    exact hs1.2.1 (And.intro hs1.1.2.2.1.1 (mem_tightRows_iff.mp hm2))
  . have hwf := Finset.mem_filter.mp hw
    have hadj := hwf.2
    have hex_miss : Exists fun i : Fin P.q =>
        Membership.mem (tightRows P.sys u) i /\ Not (Membership.mem (P.facet i) w) := by
      by_contra hnone
      have hall : forall i : Fin P.q, (P.sys.B.mulVec u) i = P.sys.d i ->
          (P.sys.B.mulVec w) i = P.sys.d i := fun i hi => by
        by_contra hwi
        exact hnone (Exists.intro i (And.intro (mem_tightRows_iff.mpr hi)
          (fun hmem => hwi hmem.2)))
      exact hadj.1 (isBasicSol_unique_of_eqSet
        ((isVertex_iff_feasible_basicSol P.sys u).mp hu).2 hadj.2.2.1.1.1 hall).symm
    cases hex_miss with | intro i hi =>
    exact Exists.intro i (Exists.intro hi.1 ((hswap i hi.1).2.2.2 w hadj hi.2).symm)

/-- The finite set of unordered pairs `{u, v}` of distinct vertices of `P` whose join zero set
`zeroSet {u} cap zeroSet {v}` equals `S`. -/
noncomputable def joinPairs {p n : Nat} (P : StdPolytope p n) (S : Finset (Fin n)) :
    Finset (Finset (Fin n -> Rat)) :=
  let verts := (finite_vertices P.sys.toLinSys).choose
  letI : DecidablePred (fun pr : Finset (Fin n -> Rat) =>
      Exists fun u => Exists fun v =>
        Not (u = v) /\ pr = ({u, v} : Finset (Fin n -> Rat)) /\
        Inter.inter (zeroSet {u}) (zeroSet {v}) = S) := Classical.decPred _
  (verts.powersetCard 2).filter (fun pr =>
    Exists fun u => Exists fun v =>
      Not (u = v) /\ pr = ({u, v} : Finset (Fin n -> Rat)) /\
      Inter.inter (zeroSet {u}) (zeroSet {v}) = S)

/-- Exact membership predicate for `joinPairs P S`. -/
theorem mem_joinPairs_iff {p n : Nat} (P : StdPolytope p n) (S : Finset (Fin n))
    (pr : Finset (Fin n -> Rat)) :
    Membership.mem (joinPairs P S) pr <->
      Exists fun u => Exists fun v =>
        Not (u = v) /\ IsVertex P.sys.poly u /\ IsVertex P.sys.poly v /\
        pr = ({u, v} : Finset (Fin n -> Rat)) /\
        Inter.inter (zeroSet {u}) (zeroSet {v}) = S := by
  have hverts := (finite_vertices P.sys.toLinSys).choose_spec
  unfold joinPairs
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  . intro h
    cases h.2 with | intro u hu => cases hu with | intro v hv =>
    have hsub := h.1.1
    have hu_v : IsVertex P.sys.poly u :=
      (hverts u).mp (hsub (by rw [hv.2.1]; exact Finset.mem_insert_self _ _))
    have hv_v : IsVertex P.sys.poly v :=
      (hverts v).mp (hsub (by
        rw [hv.2.1]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))))
    exact Exists.intro u (Exists.intro v (And.intro hv.1 (And.intro hu_v (And.intro hv_v hv.2))))
  . intro h
    cases h with | intro u hu => cases hu with | intro v hv =>
    refine And.intro (And.intro ?_ ?_)
      (Exists.intro u (Exists.intro v (And.intro hv.1 hv.2.2.2)))
    . intro w hw
      rw [hv.2.2.2.1] at hw
      rcases Finset.mem_insert.mp hw with rfl | hw1
      . exact (hverts w).mpr hv.2.1
      . rw [Finset.mem_singleton.mp hw1]; exact (hverts v).mpr hv.2.2.1
    . rw [hv.2.2.2.1]; exact Finset.card_pair hv.1

/-- Definition 3.6 (Join map): `joinMap P S` counts unordered pairs `{u, v}` of distinct vertices
of `P` whose join `faceJoin P {u} {v}` has zero set `S` (equivalently
`zeroSet {u} cap zeroSet {v} = S`). -/
noncomputable def joinMap {p n : Nat} (P : StdPolytope p n) (S : Finset (Fin n)) : Nat :=
  (joinPairs P S).card

/-- Characterization of `joinMap P S = 1`: there exists a unique unordered pair `{u, v}` of
distinct vertices of `P` with `zeroSet {u} cap zeroSet {v} = S`. -/
theorem joinMap_eq_one_iff_unique_pair {p n : Nat} (P : StdPolytope p n) (S : Finset (Fin n)) :
    joinMap P S = 1 <->
      Exists fun u : Fin n -> Rat => Exists fun v : Fin n -> Rat =>
        Not (u = v) /\ IsVertex P.sys.poly u /\ IsVertex P.sys.poly v /\
        Inter.inter (zeroSet {u}) (zeroSet {v}) = S /\
        (forall x y : Fin n -> Rat, Not (x = y) -> IsVertex P.sys.poly x -> IsVertex P.sys.poly y ->
          Inter.inter (zeroSet {x}) (zeroSet {y}) = S ->
          (x = u /\ y = v) \/ (x = v /\ y = u)) := by
  unfold joinMap
  rw [Finset.card_eq_one]
  constructor
  . intro h
    cases h with | intro pr hpr =>
    have hm : Membership.mem (joinPairs P S) pr := by rw [hpr]; exact Finset.mem_singleton_self pr
    cases (mem_joinPairs_iff P S pr).mp hm with | intro u hu => cases hu with | intro v hv =>
    refine Exists.intro u (Exists.intro v (And.intro hv.1 (And.intro hv.2.1
      (And.intro hv.2.2.1 (And.intro hv.2.2.2.2 (fun x y hxy hx hy hS => ?_))))))
    have hxy_mem : Membership.mem (joinPairs P S) ({x, y} : Finset (Fin n -> Rat)) :=
      (mem_joinPairs_iff P S {x, y}).mpr (Exists.intro x (Exists.intro y
        (And.intro hxy (And.intro hx (And.intro hy (And.intro rfl hS))))))
    rw [hpr, Finset.mem_singleton, hv.2.2.2.1] at hxy_mem
    have hx_in : Membership.mem ({u, v} : Finset (Fin n -> Rat)) x := by
      rw [<- hxy_mem]; exact Finset.mem_insert_self _ _
    have hy_in : Membership.mem ({u, v} : Finset (Fin n -> Rat)) y := by
      rw [<- hxy_mem]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    rcases Finset.mem_insert.mp hx_in with rfl | hx1
    . rcases Finset.mem_insert.mp hy_in with hy_eq | hy1
      . exact False.elim (hxy hy_eq.symm)
      . exact Or.inl (And.intro rfl (Finset.mem_singleton.mp hy1))
    . have hxu : x = v := Finset.mem_singleton.mp hx1
      rcases Finset.mem_insert.mp hy_in with hy_eq | hy1
      . exact Or.inr (And.intro hxu hy_eq)
      . exact False.elim (hxy (hxu.trans (Finset.mem_singleton.mp hy1).symm))
  . intro h
    cases h with | intro u hu => cases hu with | intro v hv =>
    refine Exists.intro ({u, v} : Finset (Fin n -> Rat)) ?_
    ext pr
    rw [Finset.mem_singleton, mem_joinPairs_iff]
    constructor
    . intro hp
      cases hp with | intro x hx => cases hx with | intro y hy =>
      rcases hv.2.2.2.2 x y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.2 with h1 | h2
      . rw [hy.2.2.2.1, h1.1, h1.2]
      . rw [hy.2.2.2.1, h2.1, h2.2]
        ext z
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
    . intro heq
      exact Exists.intro u (Exists.intro v (And.intro hv.1 (And.intro hv.2.1
        (And.intro hv.2.2.1 (And.intro heq hv.2.2.2.1)))))

/-- Any face of a `LinSys.poly` is convex. -/
private theorem face_convex_of_linSys {p q n : Nat} (S : LinSys p q n) {F : Set (Fin n -> Rat)}
    (hF : IsFace S.poly F) : Convex Rat F := by
  rcases hF.2 with hemp | hex
  . rw [hemp]; exact convex_empty
  . cases hex with | intro c hc => cases hc with | intro d hcd =>
    rw [hcd.2]
    intro x1 hx1 x2 hx2 r1 r2 hr1 hr2 hr12
    refine And.intro (S.poly_convex hx1.1 hx2.1 hr1 hr2 hr12) ?_
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx1.2, hx2.2]
    calc r1 * d + r2 * d = (r1 + r2) * d := by ring
      _ = d := by rw [hr12, one_mul]

/-- If a face `F` of `S.poly` equals `convexHull Rat {u, v}`, then `F = faceJoin S.poly {u} {v}`. -/
private theorem faceJoin_pair_eq_convexHull {p n : Nat} (S : StdSys p n) {u v : Fin n -> Rat}
    {F : Set (Fin n -> Rat)} (hu : IsVertex S.poly u) (hv : IsVertex S.poly v)
    (hF : IsFace S.poly F) (hFeq : F = convexHull Rat ({u, v} : Set (Fin n -> Rat))) :
    faceJoin S.poly {u} {v} = F := by
  have huF : Membership.mem F u := by rw [hFeq]; exact subset_convexHull Rat _ (by simp)
  have hvF : Membership.mem F v := by rw [hFeq]; exact subset_convexHull Rat _ (by simp)
  apply Set.Subset.antisymm
  . exact faceJoin_minimal hF (Set.singleton_subset_iff.mpr huF) (Set.singleton_subset_iff.mpr hvF)
  . rw [hFeq]
    have hJ_face : IsFace S.poly (faceJoin S.poly {u} {v}) :=
      faceJoin_isFace S.toLinSys (Set.singleton_subset_iff.mpr hu.1)
        (Set.singleton_subset_iff.mpr hv.1)
    exact convexHull_min (fun z hz => by
      rcases (by simpa using hz : z = u \/ z = v) with rfl | rfl
      . exact subset_faceJoin_left (Set.singleton_subset_iff.mpr hu.1) rfl
      . exact subset_faceJoin_right (Set.singleton_subset_iff.mpr hv.1) rfl)
      (face_convex_of_linSys S.toLinSys hJ_face)

/-- Corollary 3.7: For vertices `u, v` of a standard-form simple polytope `P : StdPolytope p n`,
`IsAdjacent P.sys.poly u v` if and only if `u != v` and
`joinMap P (zeroSet {u} cap zeroSet {v}) = 1`.
For any standard-form polytope `P` (not necessarily simple), the forward direction holds. -/
theorem cor3_7_adj_joinMap {p n : Nat} (P : StdPolytope p n) {u v : Fin n -> Rat}
    (hu : IsVertex P.sys.poly u) (hv : IsVertex P.sys.poly v) :
    (IsAdjacent P.sys.poly u v ->
      Not (u = v) /\ joinMap P (Inter.inter (zeroSet {u}) (zeroSet {v})) = 1) /\
    (IsSimple P.sys.poly ->
      Not (u = v) -> joinMap P (Inter.inter (zeroSet {u}) (zeroSet {v})) = 1 ->
      IsAdjacent P.sys.poly u v) := by
  have hrat := P.sys.isRationalPolyhedron
  have hbnd := P.bounded
  have hz_eq : forall x y : Fin n -> Rat,
      IsVertex P.sys.poly x -> IsVertex P.sys.poly y ->
      (Inter.inter (zeroSet {x}) (zeroSet {y}) = Inter.inter (zeroSet {u}) (zeroSet {v}) <->
        faceJoin P.sys.poly {x} {y} = faceJoin P.sys.poly {u} {v}) := by
    intro x y hx hy
    have hF : IsFace P.sys.poly (faceJoin P.sys.poly {x} {y}) :=
      faceJoin_isFace P.sys.toLinSys (Set.singleton_subset_iff.mpr hx.1)
        (Set.singleton_subset_iff.mpr hy.1)
    have hG : IsFace P.sys.poly (faceJoin P.sys.poly {u} {v}) :=
      faceJoin_isFace P.sys.toLinSys (Set.singleton_subset_iff.mpr hu.1)
        (Set.singleton_subset_iff.mpr hv.1)
    have hFne : (faceJoin P.sys.poly {x} {y}).Nonempty :=
      Exists.intro x (subset_faceJoin_left (Set.singleton_subset_iff.mpr hx.1) rfl)
    have hGne : (faceJoin P.sys.poly {u} {v}).Nonempty :=
      Exists.intro u (subset_faceJoin_left (Set.singleton_subset_iff.mpr hu.1) rfl)
    have hzx := (lemma3_5_zeroSet P.sys hx.2 hy.2 (Exists.intro x rfl) (Exists.intro y rfl)).2.2
    have hzu := (lemma3_5_zeroSet P.sys hu.2 hv.2 (Exists.intro u rfl) (Exists.intro v rfl)).2.2
    have hiff := (lemma3_5_zeroSet P.sys hF hG hFne hGne).2.1
    rw [hzx, hzu] at hiff
    exact hiff.symm
  constructor
  . intro hadj
    refine And.intro hadj.1 ?_
    let F := convexHull Rat ({u, v} : Set (Fin n -> Rat))
    have hE : IsEdge P.sys.poly F :=
      (isEdge_iff_exists_isAdjacent hrat hbnd).mpr
        (Exists.intro u (Exists.intro v (And.intro hadj rfl)))
    cases (thm3_3_edge_iff_unique_join hrat hbnd hE.1).1 hE with | intro a ha =>
    cases ha with | intro b hb =>
    have hJuv : faceJoin P.sys.poly {u} {v} = F :=
      faceJoin_pair_eq_convexHull P.sys hu hv hE.1 rfl
    rw [joinMap_eq_one_iff_unique_pair]
    refine Exists.intro a (Exists.intro b (And.intro hb.1 (And.intro hb.2.1 (And.intro hb.2.2.1
      (And.intro ?_ (fun x y hxy hx hy hS => ?_))))))
    . exact (hz_eq a b hb.2.1 hb.2.2.1).mpr (hb.2.2.2.1.trans hJuv.symm)
    . exact hb.2.2.2.2 x y hxy hx hy (((hz_eq x y hx hy).mp hS).trans hJuv)
  . intro hsimp hne hj
    rw [joinMap_eq_one_iff_unique_pair] at hj
    cases hj with | intro a ha => cases ha with | intro b hb =>
    let F := faceJoin P.sys.poly {u} {v}
    have hF_face : IsFace P.sys.poly F :=
      faceJoin_isFace P.sys.toLinSys (Set.singleton_subset_iff.mpr hu.1)
        (Set.singleton_subset_iff.mpr hv.1)
    have hE : IsEdge P.sys.poly F := by
      refine (thm3_3_edge_iff_unique_join hrat hbnd hF_face).2 hsimp ?_
      refine Exists.intro u (Exists.intro v (And.intro hne (And.intro hu (And.intro hv
        (And.intro rfl (fun x y hxy hx hy hJxy => ?_))))))
      have hSxy : Inter.inter (zeroSet {x}) (zeroSet {y}) =
          Inter.inter (zeroSet {u}) (zeroSet {v}) := (hz_eq x y hx hy).mpr hJxy
      rcases hb.2.2.2.2 u v hne hu hv rfl with hab1 | hab2
      . rw [hab1.1, hab1.2]
        exact hb.2.2.2.2 x y hxy hx hy hSxy
      . rw [hab2.1, hab2.2]
        rcases hb.2.2.2.2 x y hxy hx hy hSxy with h1 | h2
        . exact Or.inr h1
        . exact Or.inl h2
    cases (isEdge_iff_exists_isAdjacent hrat hbnd).mp hE with | intro p1 hp1 =>
    cases hp1 with | intro q1 hq1 =>
    have hJpq : faceJoin P.sys.poly {p1} {q1} = F :=
      faceJoin_pair_eq_convexHull P.sys hq1.1.2.1 hq1.1.2.2.1 hF_face hq1.2
    have hSpq : Inter.inter (zeroSet {p1}) (zeroSet {q1}) =
        Inter.inter (zeroSet {u}) (zeroSet {v}) := (hz_eq p1 q1 hq1.1.2.1 hq1.1.2.2.1).mpr hJpq
    have hAB := hb.2.2.2.2 u v hne hu hv rfl
    have hPQ := hb.2.2.2.2 p1 q1 hq1.1.1 hq1.1.2.1 hq1.1.2.2.1 hSpq
    have hadj_sym : IsAdjacent P.sys.poly q1 p1 :=
      And.intro (Ne.symm hq1.1.1)
        (And.intro hq1.1.2.2.1 (And.intro hq1.1.2.1 (by rw [Set.pair_comm]; exact hq1.1.2.2.2)))
    rcases hAB with hab1 | hab2 <;> rcases hPQ with hpq1 | hpq2
    . rw [hab1.1, hab1.2, <- hpq1.1, <- hpq1.2]; exact hq1.1
    . rw [hab1.1, hab1.2, <- hpq2.1, <- hpq2.2]; exact hadj_sym
    . rw [hab2.1, hab2.2, <- hpq1.1, <- hpq1.2]; exact hadj_sym
    . rw [hab2.1, hab2.2, <- hpq2.1, <- hpq2.2]; exact hq1.1

/-- Corollary 3.8: A standard-form polytope `P : StdPolytope p n` of dimension `d = affDim P.sys.poly`
is simple if and only if for every vertex `u` of `P`, there are precisely `d` other vertices `w`
with `joinMap P (zeroSet {u} cap zeroSet {w}) = 1`. -/
theorem cor3_8_join_simple {p n : Nat} (P : StdPolytope p n) :
    IsSimple P.sys.poly <->
      forall u : Fin n -> Rat, IsVertex P.sys.poly u ->
        let verts := (finite_vertices P.sys.toLinSys).choose
        letI : DecidablePred (fun w => Not (w = u) /\
          joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1) := Classical.decPred _
        (verts.filter (fun w => Not (w = u) /\
          joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1)).card = affDim P.sys.poly := by
  cases P.toPolytope with | mk Q hQ =>
  have hvertsP := (finite_vertices P.sys.toLinSys).choose_spec
  have hvertsQ := (finite_vertices Q.sys).choose_spec
  constructor
  . intro hsimp u hu
    have huQ : IsVertex Q.sys.poly u := by rw [hQ]; exact hu
    have hsimpQ : IsSimple Q.sys.poly := by rw [hQ]; exact hsimp
    have hdeg := (Q.isSimple_iff.mp hsimpQ) u huQ
    have hadj_card := Q.card_adj_eq_affDim_of_simple_vertex huQ hdeg
    dsimp only at hadj_card
    dsimp only
    let _ : DecidablePred (fun w => Not (w = u) /\
      joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1) := Classical.decPred _
    let _ : DecidablePred (fun w => IsAdjacent Q.sys.poly u w) := Classical.decPred _
    let s1 := (finite_vertices P.sys.toLinSys).choose.filter
      (fun w => Not (w = u) /\ joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1)
    let s2 := (finite_vertices Q.sys).choose.filter (fun w => IsAdjacent Q.sys.poly u w)
    have hcard_bij : s1.card = s2.card := by
      refine Finset.card_bij (fun w _ => w) (fun w hw => ?_) (fun _ _ _ _ h => h) (fun w hw => ?_)
      . have hwf := Finset.mem_filter.mp hw
        have hwv := (hvertsP w).mp hwf.1
        have hadjw : IsAdjacent P.sys.poly u w :=
          (cor3_7_adj_joinMap P hu hwv).2 hsimp (Ne.symm hwf.2.1) hwf.2.2
        have hwQ : IsVertex Q.sys.poly w := by rw [hQ]; exact hwv
        exact Finset.mem_filter.mpr (And.intro ((hvertsQ w).mpr hwQ) (by rw [hQ]; exact hadjw))
      . have hwf := Finset.mem_filter.mp hw
        have hadjP : IsAdjacent P.sys.poly u w := by rw [<- hQ]; exact hwf.2
        have hwv : IsVertex P.sys.poly w := hadjP.2.2.1
        have hj := (cor3_7_adj_joinMap P hu hwv).1 hadjP
        exact Exists.intro w (Exists.intro (Finset.mem_filter.mpr
          (And.intro ((hvertsP w).mpr hwv) (And.intro (Ne.symm hj.1) hj.2))) rfl)
    change s1.card = affDim P.sys.poly
    rw [hcard_bij]
    dsimp only [s2]
    rw [hadj_card, hQ]
  . intro hcount
    by_cases hd1 : affDim P.sys.poly <= 1
    . rw [<- hQ]; exact Q.simple_of_affDim_le_one (by rw [hQ]; exact hd1)
    . have hd2 : 2 <= affDim Q.sys.poly := by rw [hQ]; omega
      rw [<- hQ, Q.isSimple_iff]
      intro u huQ
      have hu : IsVertex P.sys.poly u := by rw [<- hQ]; exact huQ
      let _ : DecidablePred (fun w => Not (w = u) /\
        joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1) := Classical.decPred _
      let _ : DecidablePred (fun w => IsAdjacent Q.sys.poly u w) := Classical.decPred _
      let s1 := (finite_vertices P.sys.toLinSys).choose.filter
        (fun w => Not (w = u) /\ joinMap P (Inter.inter (zeroSet {u}) (zeroSet {w})) = 1)
      let s2 := (finite_vertices Q.sys).choose.filter (fun w => IsAdjacent Q.sys.poly u w)
      have hs2_le_s1 : s2.card <= s1.card := by
        refine Finset.card_le_card_of_injOn (fun w => w) (fun w hw => ?_) (fun _ _ _ _ h => h)
        have hwf := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
        have hadjP : IsAdjacent P.sys.poly u w := by rw [<- hQ]; exact hwf.2
        have hwv : IsVertex P.sys.poly w := hadjP.2.2.1
        have hj := (cor3_7_adj_joinMap P hu hwv).1 hadjP
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
          (And.intro ((hvertsP w).mpr hwv) (And.intro (Ne.symm hj.1) hj.2)))
      have hc := hcount u hu
      dsimp only at hc
      have hcard1 : s1.card = affDim P.sys.poly := hc
      have hadj_le :
          let verts := (finite_vertices Q.sys).choose
          letI : DecidablePred (fun w => IsAdjacent Q.sys.poly u w) := Classical.decPred _
          (verts.filter (fun w => IsAdjacent Q.sys.poly u w)).card <= affDim Q.sys.poly := by
        dsimp only
        change s2.card <= affDim Q.sys.poly
        rw [hQ]; omega
      exact Q.card_tightRows_eq_affDim_of_card_adj_le hd2 huQ hadj_le

end JoinMapAndCorollaries

end PNP.Burton12
