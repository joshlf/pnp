/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Burton12ComplementaryGraphCore

/-!
# Concrete Rational Polytope Witnesses and Boundary Controls for Burton (2012)

This module constructs and verifies concrete rational (`Rat`) polytope witnesses for Section 2
and boundary controls of Benjamin A. Burton, *"Complementary Vertices and Adjacency Testing in
Polytopes"* (*COCOON 2012*, LNCS 7434, pp. 507-518, `doi:10.1007/978-3-642-32241-9_43`; expanded
preprint `arXiv:1202.4045v2`, 2012):

1. **Reusable Witness & Table Infrastructure (`Section 1`):**
   - Low-dimensional vector constructors (`vec2`, `vec3`), finite-index eliminators
     (`forall_fin2`..`forall_fin10`), convex-hull combination builders (`mem_convexHull_two`..`six`),
     and generic minimal-description vertex/facet-incidence table characterizations.
2. **Observation 2.5 Non-Simple & Non-Simplicial Witnesses (`Section 2`):**
   - `obs2_5_triangular_bipyramid`: `3`-dimensional non-simple polytope with `5` vertices, `6`
     facets, and unique complementary vertex pair `{(1,1,1), (1,1,-1)}`.
   - `obs2_5_triangular_prism`: `3`-dimensional non-simplicial polytope with `6` vertices, `5`
     facets, and unique disjoint facet pair `{z = 0, z = 1}`.
3. **Observation 2.8 & `[Burton12-E3]` Parity Witnesses (`Section 3`):**
   - `obs2_8_cube_even`: `[0, 1]^3` simple `3`-polytope with `6 = 2 * 3` facets and `4`
     pairwise-disjoint complementary vertex pairs.
   - `obs2_8_truncated_cube_odd`: `[0, 2]^3 cap {x + y + z >= 1}` simple `3`-polytope with
     `7` facets, `10` vertices, and `9` (odd, non-disjoint) complementary pairs.
   - `burton12_e3_pentagon_d2_guard`: `2`-dimensional simple pentagon with `5` facets, `5`
     complementary pairs, adjacent Type-B edges, and `k = 0` non-disjoint Type-A steps.
-/

set_option autoImplicit false

namespace PNP.Burton12

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore

/-! ## Section 1: Reusable Rational Witness & Incidence Table Helpers -/

section WitnessHelpers

/-- Construct a `Fin 2 -> Rat` vector from two coordinates. -/
def vec2 (a b : Rat) : Fin 2 -> Rat := fun i =>
  match i.1 with
  | 0 => a
  | _ => b

/-- Construct a `Fin 3 -> Rat` vector from three coordinates. -/
def vec3 (a b c : Rat) : Fin 3 -> Rat := fun i =>
  match i.1 with
  | 0 => a
  | 1 => b
  | _ => c

/-- Universal quantifier eliminator on `Fin 2`. -/
theorem forall_fin2 (P : Fin 2 -> Prop) (h0 : P 0) (h1 : P 1) : forall i, P i := by
  intro i
  cases i with | mk k hk =>
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => omega

/-- Universal quantifier eliminator on `Fin 3`. -/
theorem forall_fin3 (P : Fin 3 -> Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    forall i, P i := by
  intro i
  cases i with | mk k hk =>
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

/-- Universal quantifier eliminator on `Fin 4`. -/
theorem forall_fin4 (P : Fin 4 -> Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    forall i, P i := by
  intro i
  cases i with | mk k hk =>
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => omega

/-- Universal quantifier eliminator on `Fin 5`. -/
theorem forall_fin5 (P : Fin 5 -> Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : forall i, P i := by
  intro i
  cases i with | mk k hk =>
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | _ + 5 => omega

/-- Universal quantifier eliminator on `Fin 6`. -/
theorem forall_fin6 (P : Fin 6 -> Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    forall i, P i := by
  intro i
  cases i with | mk k hk =>
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | 5 => exact h5
  | _ + 6 => omega

/-- Universal quantifier eliminator on `Fin 7`. -/
theorem forall_fin7 (P : Fin 7 -> Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    forall i, P i := by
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
  | _ + 7 => omega

/-- Universal quantifier eliminator on `Fin 8`. -/
theorem forall_fin8 (P : Fin 8 -> Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : forall i, P i := by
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
  | _ + 8 => omega

/-- Universal quantifier eliminator on `Fin 10`. -/
theorem forall_fin10 (P : Fin 10 -> Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) : forall i, P i := by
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
  | 9 => exact h9
  | _ + 10 => omega

/-- Convex hull membership for a 2-point convex combination. -/
theorem mem_convexHull_two {n : Nat} {K : Set (Fin n -> Rat)} (hK : Convex Rat K)
    {x y : Fin n -> Rat} (hx : Membership.mem K x) (hy : Membership.mem K y)
    {a b : Rat} (ha : 0 <= a) (hb : 0 <= b) (hab : a + b = 1) :
    Membership.mem K (HSMul.hSMul a x + HSMul.hSMul b y) :=
  hK hx hy ha hb hab

/-- Convex hull membership for a 3-point convex combination. -/
theorem mem_convexHull_three {n : Nat} {K : Set (Fin n -> Rat)} (hK : Convex Rat K)
    {x y z : Fin n -> Rat}
    (hx : Membership.mem K x) (hy : Membership.mem K y) (hz : Membership.mem K z)
    {a b c : Rat} (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (habc : a + b + c = 1) :
    Membership.mem K (HSMul.hSMul a x + HSMul.hSMul b y + HSMul.hSMul c z) := by
  by_cases hs : a + b = 0
  . have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc1 : c = 1 := by linarith
    rw [ha0, hb0, hc1, zero_smul, zero_smul, one_smul, add_zero, zero_add]
    exact hz
  . have hs_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hs)
    have hxy : Membership.mem K (HSMul.hSMul (a / (a + b)) x + HSMul.hSMul (b / (a + b)) y) :=
      hK hx hy (div_nonneg ha (le_of_lt hs_pos)) (div_nonneg hb (le_of_lt hs_pos))
        (by field_simp [hs])
    have hxyz := hK hxy hz (le_of_lt hs_pos) hc habc
    have heq : HSMul.hSMul (a + b) (HSMul.hSMul (a / (a + b)) x + HSMul.hSMul (b / (a + b)) y) +
        HSMul.hSMul c z = HSMul.hSMul a x + HSMul.hSMul b y + HSMul.hSMul c z := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hs]
    rwa [heq] at hxyz

/-- Convex hull membership for a 4-point convex combination. -/
theorem mem_convexHull_four {n : Nat} {K : Set (Fin n -> Rat)} (hK : Convex Rat K)
    {w x y z : Fin n -> Rat}
    (hw : Membership.mem K w) (hx : Membership.mem K x)
    (hy : Membership.mem K y) (hz : Membership.mem K z)
    {a b c d : Rat} (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hd : 0 <= d)
    (habcd : a + b + c + d = 1) :
    Membership.mem K (HSMul.hSMul a w + HSMul.hSMul b x + HSMul.hSMul c y + HSMul.hSMul d z) := by
  by_cases hs : a + b + c = 0
  . have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have hd1 : d = 1 := by linarith
    rw [ha0, hb0, hc0, hd1, zero_smul, zero_smul, zero_smul, one_smul, add_zero, add_zero, zero_add]
    exact hz
  . have hs_pos : 0 < a + b + c := lt_of_le_of_ne (by linarith) (Ne.symm hs)
    have h3 := mem_convexHull_three hK hw hx hy
      (div_nonneg ha (le_of_lt hs_pos)) (div_nonneg hb (le_of_lt hs_pos))
      (div_nonneg hc (le_of_lt hs_pos)) (by field_simp [hs])
    have h4 := hK h3 hz (le_of_lt hs_pos) hd habcd
    have heq : HSMul.hSMul (a + b + c)
        (HSMul.hSMul (a / (a + b + c)) w + HSMul.hSMul (b / (a + b + c)) x +
          HSMul.hSMul (c / (a + b + c)) y) + HSMul.hSMul d z =
        HSMul.hSMul a w + HSMul.hSMul b x + HSMul.hSMul c y + HSMul.hSMul d z := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hs]
    rwa [heq] at h4

/-- Convex hull membership for a 6-point convex combination. -/
theorem mem_convexHull_six {n : Nat} {K : Set (Fin n -> Rat)} (hK : Convex Rat K)
    {v1 v2 v3 v4 v5 v6 : Fin n -> Rat}
    (h1 : Membership.mem K v1) (h2 : Membership.mem K v2) (h3 : Membership.mem K v3)
    (h4 : Membership.mem K v4) (h5 : Membership.mem K v5) (h6 : Membership.mem K v6)
    {a1 a2 a3 b1 b2 b3 : Rat}
    (ha1 : 0 <= a1) (ha2 : 0 <= a2) (ha3 : 0 <= a3)
    (hb1 : 0 <= b1) (hb2 : 0 <= b2) (hb3 : 0 <= b3)
    (hsum : a1 + a2 + a3 + b1 + b2 + b3 = 1) :
    Membership.mem K (HSMul.hSMul a1 v1 + HSMul.hSMul a2 v2 + HSMul.hSMul a3 v3 +
      (HSMul.hSMul b1 v4 + HSMul.hSMul b2 v5 + HSMul.hSMul b3 v6)) := by
  by_cases hsA : a1 + a2 + a3 = 0
  . have h10 : a1 = 0 := by linarith
    have h20 : a2 = 0 := by linarith
    have h30 : a3 = 0 := by linarith
    rw [h10, h20, h30, zero_smul, zero_smul, zero_smul, add_zero, add_zero, zero_add]
    exact mem_convexHull_three hK h4 h5 h6 hb1 hb2 hb3 (by linarith)
  . by_cases hsB : b1 + b2 + b3 = 0
    . have h40 : b1 = 0 := by linarith
      have h50 : b2 = 0 := by linarith
      have h60 : b3 = 0 := by linarith
      rw [h40, h50, h60, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero]
      exact mem_convexHull_three hK h1 h2 h3 ha1 ha2 ha3 (by linarith)
    . have hsA_pos : 0 < a1 + a2 + a3 := lt_of_le_of_ne (by linarith) (Ne.symm hsA)
      have hsB_pos : 0 < b1 + b2 + b3 := lt_of_le_of_ne (by linarith) (Ne.symm hsB)
      have hpA := mem_convexHull_three hK h1 h2 h3
        (div_nonneg ha1 (le_of_lt hsA_pos)) (div_nonneg ha2 (le_of_lt hsA_pos))
        (div_nonneg ha3 (le_of_lt hsA_pos)) (by field_simp [hsA])
      have hpB := mem_convexHull_three hK h4 h5 h6
        (div_nonneg hb1 (le_of_lt hsB_pos)) (div_nonneg hb2 (le_of_lt hsB_pos))
        (div_nonneg hb3 (le_of_lt hsB_pos)) (by field_simp [hsB])
      have hp := hK hpA hpB (le_of_lt hsA_pos) (le_of_lt hsB_pos) (by linarith)
      have heq : HSMul.hSMul (a1 + a2 + a3)
          (HSMul.hSMul (a1 / (a1 + a2 + a3)) v1 + HSMul.hSMul (a2 / (a1 + a2 + a3)) v2 +
            HSMul.hSMul (a3 / (a1 + a2 + a3)) v3) +
          HSMul.hSMul (b1 + b2 + b3)
          (HSMul.hSMul (b1 / (b1 + b2 + b3)) v4 + HSMul.hSMul (b2 / (b1 + b2 + b3)) v5 +
            HSMul.hSMul (b3 / (b1 + b2 + b3)) v6) =
          HSMul.hSMul a1 v1 + HSMul.hSMul a2 v2 + HSMul.hSMul a3 v3 +
          (HSMul.hSMul b1 v4 + HSMul.hSMul b2 v5 + HSMul.hSMul b3 v6) := by
        ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hsA, hsB]
      rwa [heq] at hp

/-- `IsSimple` characterization for any minimal-description rational system `S`. -/
theorem isSimple_iff_tightRows_of_minDesc {p q n : Nat} {P : Set (Fin n -> Rat)}
    {S : LinSys p q n} (hmin : IsMinimalDesc P S) :
    IsSimple P <-> forall v : Fin n -> Rat, IsVertex P v ->
      (tightRows S v).card = affDim P := by
  classical
  let facetOf (i : Fin q) : Set (Fin n -> Rat) :=
    {x | Membership.mem P x /\ (S.B.mulVec x) i = S.d i}
  have hinj : Function.Injective facetOf := fun i j hij => by
    by_contra hne; exact hmin.rows_distinct i j hne hij
  constructor
  . intro hsimp v hv
    cases hsimp v hv with | intro fs hfs =>
    have hbij : (tightRows S v).image facetOf = fs := by
      ext F; simp only [Finset.mem_image, mem_tightRows_iff]
      constructor
      . intro hi
        cases hi with | intro i hi1 =>
        rw [<- hi1.2]
        exact (hfs.2 (facetOf i)).mpr (And.intro (hmin.row_facet i) (And.intro hv.1 hi1.1))
      . intro hF
        have hF_fac := (hfs.2 F).mp hF
        cases every_facet_of_minimalDesc hmin hF_fac.1 with | intro i hi =>
        exact Exists.intro i (And.intro
          (by have hv_mem : Membership.mem F v := hF_fac.2; rw [hi.1] at hv_mem; exact hv_mem.2)
          hi.1.symm)
    rw [<- hfs.1, <- hbij, Finset.card_image_of_injective _ hinj]
  . intro hcard v hv
    refine Exists.intro ((tightRows S v).image facetOf) (And.intro ?_ (fun F => ?_))
    . rw [Finset.card_image_of_injective _ hinj]; exact hcard v hv
    . simp only [Finset.mem_image, mem_tightRows_iff]
      constructor
      . intro hi
        cases hi with | intro i hi1 =>
        rw [<- hi1.2]
        exact And.intro (hmin.row_facet i) (And.intro hv.1 hi1.1)
      . intro hF
        cases every_facet_of_minimalDesc hmin hF.1 with | intro i hi =>
        exact Exists.intro i (And.intro
          (by have hv_mem : Membership.mem F v := hF.2; rw [hi.1] at hv_mem; exact hv_mem.2)
          hi.1.symm)

/-- Certify `IsVertex P v` from a uniquely attained supporting linear objective. -/
theorem isVertex_of_linear_max {n : Nat} {P : Set (Fin n -> Rat)} {v : Fin n -> Rat}
    (hv : Membership.mem P v) (c : Fin n -> Rat) (delta : Rat)
    (hcv : dotProduct c v = delta)
    (hval : forall x, Membership.mem P x -> dotProduct c x <= delta)
    (huniq : forall x, Membership.mem P x -> dotProduct c x = delta -> x = v) :
    IsVertex P v := by
  refine And.intro hv (And.intro (Set.singleton_subset_iff.mpr hv)
    (Or.inr (Exists.intro c (Exists.intro delta (And.intro hval ?_)))))
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  . intro hx; rw [hx]; exact And.intro hv hcv
  . intro hx; exact huniq x hx.1 hx.2

/-- Every vertex of a set `P <= convexHull Rat S` (`S <= P`) belongs to `S`. -/
theorem isVertex_mem_of_subset_convexHull {n : Nat} {P : Set (Fin n -> Rat)}
    {S : Finset (Fin n -> Rat)} (hSP : forall s, Membership.mem S s -> Membership.mem P s)
    (hPS : Set.Subset P (convexHull Rat (S : Set (Fin n -> Rat))))
    {v : Fin n -> Rat} (hv : IsVertex P v) : Membership.mem S v := by
  classical
  by_contra hvS
  have hvQ : Membership.mem (convexHull Rat (S : Set (Fin n -> Rat))) v := hPS hv.1
  have hSne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.coe_empty, convexHull_empty] at hvQ
    exact hvQ
  rcases hv.2.2 with hEmpty | hsup
  . have hv_mem : Membership.mem ({v} : Set (Fin n -> Rat)) v := Set.mem_singleton v
    rw [hEmpty] at hv_mem
    exact hv_mem
  . cases hsup with | intro c hc => cases hc with | intro delta hcd =>
    have hcv : dotProduct c v = delta := by
      have hv_eq : Membership.mem {x | Membership.mem P x /\ dotProduct c x = delta} v := by
        rw [<- hcd.2]; exact Set.mem_singleton v
      exact hv_eq.2
    have hlt_S : forall s, Membership.mem S s -> dotProduct c s < delta := fun s hs =>
      lt_of_le_of_ne (hcd.1 s (hSP s hs)) (fun heq => by
        have hm : Membership.mem {x | Membership.mem P x /\ dotProduct c x = delta} s :=
          And.intro (hSP s hs) heq
        rw [<- hcd.2] at hm
        have hsv : s = v := Set.mem_singleton_iff.mp hm
        exact hvS (by rw [<- hsv]; exact hs))
    cases S.exists_max_image (fun s => dotProduct c s) hSne with | intro s0 hs0 =>
    let m := dotProduct c s0
    have hm_lt : m < delta := hlt_S s0 hs0.1
    let H : Set (Fin n -> Rat) := {x | dotProduct c x <= m}
    have hH_conv : Convex Rat H := fun x hx y hy a b ha hb hab => by
      change dotProduct c (HSMul.hSMul a x + HSMul.hSMul b y) <= m
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have h1 : a * dotProduct c x <= a * m := mul_le_mul_of_nonneg_left hx ha
      have h2 : b * dotProduct c y <= b * m := mul_le_mul_of_nonneg_left hy hb
      calc a * dotProduct c x + b * dotProduct c y <= a * m + b * m := add_le_add h1 h2
        _ = (a + b) * m := by ring
        _ = m := by rw [hab, one_mul]
    have hSH : Set.Subset (S : Set (Fin n -> Rat)) H := fun s hs => hs0.2 s (Finset.mem_coe.mp hs)
    have hcv_le : dotProduct c v <= m := convexHull_min hSH hH_conv hvQ
    linarith

/-- Any face of `S.poly` containing a strictly interior point `xstar` equals `S.poly`. -/
theorem face_eq_poly_of_strict_mem {q n : Nat} (S : LinSys 0 q n) {F : Set (Fin n -> Rat)}
    (hF : IsFace S.poly F) {xstar : Fin n -> Rat} (hxF : Membership.mem F xstar)
    (hx_lt : forall i : Fin q, (S.B.mulVec xstar) i < S.d i) : F = S.poly := by
  have hFeq := face_eq_inter_faceTightRows S hF (Exists.intro xstar hxF)
  have hemp : faceTightRows S F = EmptyCollection.emptyCollection := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    exact ne_of_lt (hx_lt i) ((mem_faceTightRows_iff.mp hi) xstar hxF)
  rw [hFeq, hemp]
  ext x; simp

/-- Non-adjacency certificate via a strictly interior point lying on the segment `[u, v]`. -/
theorem not_isAdjacent_of_strict_seg {q n : Nat} (S : LinSys 0 q n)
    (hdim : 1 < affDim S.poly) {u v xstar : Fin n -> Rat}
    (hx_seg : Membership.mem (convexHull Rat ({u, v} : Set (Fin n -> Rat))) xstar)
    (hx_lt : forall i : Fin q, (S.B.mulVec xstar) i < S.d i) : Not (IsAdjacent S.poly u v) := by
  intro hadj
  have hFeq := face_eq_poly_of_strict_mem S hadj.2.2.2 hx_seg hx_lt
  have hle : affDim S.poly <= 1 := by
    rw [<- hFeq]
    exact affDim_convexHull_pair_le_one u v
  omega

/-- Number of facets of any minimal-description system `S : LinSys p q n` equals `q`. -/
theorem facets_card_of_minDesc {p q n : Nat} {P : Set (Fin n -> Rat)} {S : LinSys p q n}
    (hmin : IsMinimalDesc P S) :
    Exists fun fs : Finset (Set (Fin n -> Rat)) =>
      (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = q := by
  classical
  let facetOf (i : Fin q) : Set (Fin n -> Rat) :=
    {x | Membership.mem P x /\ (S.B.mulVec x) i = S.d i}
  refine Exists.intro (Finset.univ.image facetOf) (And.intro (fun F => ?_) ?_)
  . simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    . intro hi; cases hi with | intro i hi => rw [<- hi]; exact hmin.row_facet i
    . intro hF; cases every_facet_of_minimalDesc hmin hF with | intro i hi =>
      exact Exists.intro i hi.1.symm
  . rw [Finset.card_image_of_injective _ (fun i j hij => by
        by_contra hne; exact hmin.rows_distinct i j hne hij),
      Finset.card_univ, Fintype.card_fin]

/-- Generic complementary-vertex table characterization for a minimal-description polytope with
enumerated vertices `verts : Fin m -> Fin n -> Rat` and tight-row table `table`. -/
theorem complementary_pairs_from_table {q n m : Nat} (S : LinSys 0 q n)
    (hmin : IsMinimalDesc S.poly S) (verts : Fin m -> Fin n -> Rat)
    (hinj : Function.Injective verts)
    (hv_iff : forall v : Fin n -> Rat, IsVertex S.poly v <-> Exists fun i : Fin m => v = verts i)
    (table : Fin m -> Finset (Fin q))
    (htable : forall i : Fin m, tightRows S (verts i) = table i) :
    (forall i j : Fin m,
      Complementary S.poly (verts i) (verts j) <-> Disjoint (table i) (table j)) /\
    (let idxPairs := (Finset.univ : Finset (Prod (Fin m) (Fin m))).filter
        (fun p => p.1 < p.2 /\ Disjoint (table p.1) (table p.2))
      let mkPair (p : Prod (Fin m) (Fin m)) : Finset (Fin n -> Rat) :=
        ({verts p.1, verts p.2} : Finset (Fin n -> Rat))
      forall pairs : Finset (Finset (Fin n -> Rat)),
        (forall s : Finset (Fin n -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin n -> Rat)) /\ Complementary S.poly u v) ->
        pairs = idxPairs.image mkPair /\ pairs.card = idxPairs.card /\
        ((forall s1 s2, Membership.mem pairs s1 -> Membership.mem pairs s2 ->
            Not (s1 = s2) -> Disjoint s1 s2) <->
          forall p1 p2, Membership.mem idxPairs p1 -> Membership.mem idxPairs p2 ->
            Not (p1 = p2) ->
            Not (p1.1 = p2.1 \/ p1.1 = p2.2 \/ p1.2 = p2.1 \/ p1.2 = p2.2))) := by
  classical
  let facetOf (k : Fin q) : Set (Fin n -> Rat) :=
    {x | Membership.mem S.poly x /\ (S.B.mulVec x) k = S.d k}
  have hcomp_iff : forall i j : Fin m,
      Complementary S.poly (verts i) (verts j) <-> Disjoint (table i) (table j) := by
    intro i j
    have hvi : IsVertex S.poly (verts i) := (hv_iff (verts i)).mpr (Exists.intro i rfl)
    have hvj : IsVertex S.poly (verts j) := (hv_iff (verts j)).mpr (Exists.intro j rfl)
    rw [Finset.disjoint_left]
    constructor
    . intro hc k hki hkj
      rw [<- htable i, mem_tightRows_iff] at hki
      rw [<- htable j, mem_tightRows_iff] at hkj
      exact hc.2.2 (Exists.intro (facetOf k) (And.intro (hmin.row_facet k)
        (And.intro (And.intro hvi.1 hki) (And.intro hvj.1 hkj))))
    . intro hdisj
      refine And.intro hvi (And.intro hvj (fun hex => ?_))
      cases hex with | intro F hF =>
      cases every_facet_of_minimalDesc hmin hF.1 with | intro k hk =>
      have hki : Membership.mem (table i) k := by
        rw [<- htable i, mem_tightRows_iff]
        have hm : Membership.mem {x | Membership.mem S.poly x /\ (S.B.mulVec x) k = S.d k}
            (verts i) := by rw [<- hk.1]; exact hF.2.1
        exact hm.2
      have hkj : Membership.mem (table j) k := by
        rw [<- htable j, mem_tightRows_iff]
        have hm : Membership.mem {x | Membership.mem S.poly x /\ (S.B.mulVec x) k = S.d k}
            (verts j) := by rw [<- hk.1]; exact hF.2.2
        exact hm.2
      exact hdisj hki hkj
  refine And.intro hcomp_iff ?_
  intro idxPairs mkPair pairs hpairs
  have hmk_inj : Set.InjOn mkPair (idxPairs : Set (Prod (Fin m) (Fin m))) := by
    intro p1 hp1 p2 hp2 heq
    have hp1' := (Finset.mem_filter.mp hp1).2.1
    have hp2' := (Finset.mem_filter.mp hp2).2.1
    have h1_in : Membership.mem (mkPair p2) (verts p1.1) := by
      rw [<- heq]; exact Finset.mem_insert_self _ _
    have h2_in : Membership.mem (mkPair p2) (verts p1.2) := by
      rw [<- heq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    rcases Finset.mem_insert.mp h1_in with h1a | h1b
    . have h11 : p1.1 = p2.1 := hinj h1a
      rcases Finset.mem_insert.mp h2_in with h2a | h2b
      . have h21 : p1.2 = p2.1 := hinj h2a
        exfalso; exact absurd (h11.trans h21.symm) (ne_of_lt hp1')
      . exact Prod.ext h11 (hinj (Finset.mem_singleton.mp h2b))
    . have h12 : p1.1 = p2.2 := hinj (Finset.mem_singleton.mp h1b)
      rcases Finset.mem_insert.mp h2_in with h2a | h2b
      . have h21 : p1.2 = p2.1 := hinj h2a
        exfalso; omega
      . have h22 : p1.2 = p2.2 := hinj (Finset.mem_singleton.mp h2b)
        exfalso; exact absurd (h12.trans h22.symm) (ne_of_lt hp1')
  have hpeq : pairs = idxPairs.image mkPair := by
    ext s
    rw [hpairs s, Finset.mem_image]
    constructor
    . intro hs
      cases hs.2 with | intro u hu => cases hu with | intro v hv =>
      cases (hv_iff u).mp hv.2.2.1 with | intro i hi =>
      cases (hv_iff v).mp hv.2.2.2.1 with | intro j hj =>
      have hij_ne : Not (i = j) := fun heq => hv.1 (hi.trans (by rw [heq]; exact hj.symm))
      have hcomp_ij : Complementary S.poly (verts i) (verts j) := by
        rw [<- hi, <- hj]; exact hv.2.2
      have hdisj_ij : Disjoint (table i) (table j) := (hcomp_iff i j).mp hcomp_ij
      rcases lt_or_gt_of_ne hij_ne with hlt | hgt
      . refine Exists.intro (i, j) (And.intro (Finset.mem_filter.mpr
            (And.intro (Finset.mem_univ _) (And.intro hlt hdisj_ij))) ?_)
        dsimp only [mkPair]; rw [<- hi, <- hj, hv.2.1]
      . refine Exists.intro (j, i) (And.intro (Finset.mem_filter.mpr
            (And.intro (Finset.mem_univ _) (And.intro hgt hdisj_ij.symm))) ?_)
        dsimp only [mkPair]; rw [<- hi, <- hj, hv.2.1, Finset.pair_comm]
    . intro hex
      cases hex with | intro p hp =>
      have hp' := (Finset.mem_filter.mp hp.1).2
      have hne_v : Not (verts p.1 = verts p.2) := fun heq => ne_of_lt hp'.1 (hinj heq)
      have hcomp_p : Complementary S.poly (verts p.1) (verts p.2) :=
        (hcomp_iff p.1 p.2).mpr hp'.2
      rw [<- hp.2]
      exact And.intro (Finset.card_pair hne_v)
        (Exists.intro (verts p.1) (Exists.intro (verts p.2) (And.intro hne_v (And.intro rfl hcomp_p))))
  have hcard : pairs.card = idxPairs.card := by
    rw [hpeq, Finset.card_image_of_injOn hmk_inj]
  have hdisj_iff :
      (forall s1 s2, Membership.mem pairs s1 -> Membership.mem pairs s2 ->
        Not (s1 = s2) -> Disjoint s1 s2) <->
      forall p1 p2, Membership.mem idxPairs p1 -> Membership.mem idxPairs p2 ->
        Not (p1 = p2) ->
        Not (p1.1 = p2.1 \/ p1.1 = p2.2 \/ p1.2 = p2.1 \/ p1.2 = p2.2) := by
    constructor
    . intro h p1 p2 hp1 hp2 hpne hor
      have hs1 : Membership.mem pairs (mkPair p1) := by
        rw [hpeq]; exact Finset.mem_image_of_mem mkPair hp1
      have hs2 : Membership.mem pairs (mkPair p2) := by
        rw [hpeq]; exact Finset.mem_image_of_mem mkPair hp2
      have hsne : Not (mkPair p1 = mkPair p2) := fun heq => hpne (hmk_inj hp1 hp2 heq)
      have hd := Finset.disjoint_left.mp (h _ _ hs1 hs2 hsne)
      rcases hor with h11 | h12 | h21 | h22
      . exact hd (Finset.mem_insert_self _ _) (by rw [h11]; exact Finset.mem_insert_self _ _)
      . exact hd (Finset.mem_insert_self _ _)
          (by rw [h12]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
      . exact hd (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
          (by rw [h21]; exact Finset.mem_insert_self _ _)
      . exact hd (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
          (by rw [h22]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
    . intro h s1 s2 hs1 hs2 hsne
      rw [hpeq] at hs1 hs2
      cases Finset.mem_image.mp hs1 with | intro p1 hp1 =>
      cases Finset.mem_image.mp hs2 with | intro p2 hp2 =>
      have hpne : Not (p1 = p2) := fun heq => hsne (by rw [<- hp1.2, <- hp2.2, heq])
      have hidx := h p1 p2 hp1.1 hp2.1 hpne
      rw [<- hp1.2, <- hp2.2, Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_insert.mp hx1 with rfl | hx1s
      . rcases Finset.mem_insert.mp hx2 with h11 | hx2s
        . exact hidx (Or.inl (hinj h11))
        . exact hidx (Or.inr (Or.inl (hinj (Finset.mem_singleton.mp hx2s))))
      . rw [Finset.mem_singleton.mp hx1s] at hx2
        rcases Finset.mem_insert.mp hx2 with h21 | hx2s
        . exact hidx (Or.inr (Or.inr (Or.inl (hinj h21))))
        . exact hidx (Or.inr (Or.inr (Or.inr (hinj (Finset.mem_singleton.mp hx2s)))))
  exact And.intro hpeq (And.intro hcard hdisj_iff)

/-- Generic disjoint-facets table characterization for a bounded minimal-description polytope. -/
theorem disjoint_facets_from_table {q n m : Nat} (S : LinSys 0 q n)
    (hmin : IsMinimalDesc S.poly S) (hbnd : IsBounded S.poly)
    (verts : Fin m -> Fin n -> Rat)
    (hv_iff : forall v : Fin n -> Rat, IsVertex S.poly v <-> Exists fun i : Fin m => v = verts i)
    (fTable : Fin q -> Finset (Fin m))
    (hfTable : forall (k : Fin q) (i : Fin m),
      Membership.mem (fTable k) i <-> (S.B.mulVec (verts i)) k = S.d k) :
    let facetOf (k : Fin q) : Set (Fin n -> Rat) :=
      {x | Membership.mem S.poly x /\ (S.B.mulVec x) k = S.d k}
    (forall k1 k2 : Fin q,
      DisjointFacets S.poly (facetOf k1) (facetOf k2) <-> Disjoint (fTable k1) (fTable k2)) /\
    (let idxPairs := (Finset.univ : Finset (Prod (Fin q) (Fin q))).filter
        (fun p => p.1 < p.2 /\ Disjoint (fTable p.1) (fTable p.2))
      let mkPair (p : Prod (Fin q) (Fin q)) : Finset (Set (Fin n -> Rat)) :=
        ({facetOf p.1, facetOf p.2} : Finset (Set (Fin n -> Rat)))
      forall facetPairs : Finset (Finset (Set (Fin n -> Rat))),
        (forall s : Finset (Set (Fin n -> Rat)), Membership.mem facetPairs s <->
          s.card = 2 /\ Exists fun F => Exists fun G =>
            Not (F = G) /\ s = ({F, G} : Finset (Set (Fin n -> Rat))) /\
            DisjointFacets S.poly F G) ->
        facetPairs = idxPairs.image mkPair /\ facetPairs.card = idxPairs.card) := by
  classical
  intro facetOf
  have hf_inj : Function.Injective facetOf := fun k1 k2 heq => by
    by_contra hne; exact hmin.rows_distinct k1 k2 hne heq
  have hdisj_iff : forall k1 k2 : Fin q,
      DisjointFacets S.poly (facetOf k1) (facetOf k2) <-> Disjoint (fTable k1) (fTable k2) := by
    intro k1 k2
    rw [Finset.disjoint_left]
    constructor
    . intro hdf i hi1 hi2
      have hvi := (hv_iff (verts i)).mpr (Exists.intro i rfl)
      exact Set.disjoint_left.mp hdf.2.2
        (And.intro hvi.1 ((hfTable k1 i).mp hi1))
        (And.intro hvi.1 ((hfTable k2 i).mp hi2))
    . intro hno
      refine And.intro (hmin.row_facet k1) (And.intro (hmin.row_facet k2) ?_)
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra hne
      have hne' : (Inter.inter (facetOf k1) (facetOf k2)).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hne
      have hs : {x | Membership.mem S.poly x /\
          forall k, Membership.mem ({k1, k2} : Finset (Fin q)) k ->
            (S.B.mulVec x) k = S.d k} = Inter.inter (facetOf k1) (facetOf k2) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, facetOf, Finset.mem_insert,
          Finset.mem_singleton]
        exact Iff.intro (fun hx => And.intro (And.intro hx.1 (hx.2 k1 (Or.inl rfl)))
            (And.intro hx.1 (hx.2 k2 (Or.inr rfl))))
          (fun hx => And.intro hx.1.1 (fun k hk => by rcases hk with rfl | rfl; exact hx.1.2; exact hx.2.2))
      have hface : IsFace S.poly (Inter.inter (facetOf k1) (facetOf k2)) := by
        have hf := isFace_finset_inter S ({k1, k2} : Finset (Fin q))
        rwa [hs] at hf
      have hconv := face_eq_convexHull_vertices S hbnd hface hne'
      have hVne : {v | IsVertex S.poly v /\ Membership.mem (Inter.inter (facetOf k1) (facetOf k2)) v}.Nonempty := by
        by_contra hnoV
        have hemp : {v | IsVertex S.poly v /\ Membership.mem (Inter.inter (facetOf k1) (facetOf k2)) v} =
            EmptyCollection.emptyCollection := Set.not_nonempty_iff_eq_empty.mp hnoV
        rw [hemp, convexHull_empty] at hconv
        rw [hconv] at hne'
        exact Set.not_nonempty_empty hne'
      cases hVne with | intro v hv =>
      cases (hv_iff v).mp hv.1 with | intro i hi =>
      rw [hi] at hv
      exact hno ((hfTable k1 i).mpr hv.2.1.2) ((hfTable k2 i).mpr hv.2.2.2)
  refine And.intro hdisj_iff ?_
  intro idxPairs mkPair facetPairs hfp
  have hmk_inj : Set.InjOn mkPair (idxPairs : Set (Prod (Fin q) (Fin q))) := by
    intro p1 hp1 p2 hp2 heq
    have hp1' := (Finset.mem_filter.mp hp1).2.1
    have hp2' := (Finset.mem_filter.mp hp2).2.1
    have h1_in : Membership.mem (mkPair p2) (facetOf p1.1) := by
      rw [<- heq]; exact Finset.mem_insert_self _ _
    have h2_in : Membership.mem (mkPair p2) (facetOf p1.2) := by
      rw [<- heq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _))
    rcases Finset.mem_insert.mp h1_in with h1a | h1b
    . have h11 : p1.1 = p2.1 := hf_inj h1a
      rcases Finset.mem_insert.mp h2_in with h2a | h2b
      . have h21 : p1.2 = p2.1 := hf_inj h2a
        exfalso; exact absurd (h11.trans h21.symm) (ne_of_lt hp1')
      . exact Prod.ext h11 (hf_inj (Finset.mem_singleton.mp h2b))
    . have h12 : p1.1 = p2.2 := hf_inj (Finset.mem_singleton.mp h1b)
      rcases Finset.mem_insert.mp h2_in with h2a | h2b
      . have h21 : p1.2 = p2.1 := hf_inj h2a
        exfalso; omega
      . have h22 : p1.2 = p2.2 := hf_inj (Finset.mem_singleton.mp h2b)
        exfalso; exact absurd (h12.trans h22.symm) (ne_of_lt hp1')
  have hpeq : facetPairs = idxPairs.image mkPair := by
    ext s
    rw [hfp s, Finset.mem_image]
    constructor
    . intro hs
      cases hs.2 with | intro F hF => cases hF with | intro G hG =>
      cases every_facet_of_minimalDesc hmin hG.2.2.1 with | intro k1 hk1 =>
      cases every_facet_of_minimalDesc hmin hG.2.2.2.1 with | intro k2 hk2 =>
      have hk_ne : Not (k1 = k2) := fun heq =>
        hG.1 (hk1.1.trans (by rw [heq, <- hk2.1]))
      have hF_eq : facetOf k1 = F := hk1.1.symm
      have hG_eq : facetOf k2 = G := hk2.1.symm
      have hdf_k : DisjointFacets S.poly (facetOf k1) (facetOf k2) := by
        rw [hF_eq, hG_eq]; exact hG.2.2
      have hdisj_k : Disjoint (fTable k1) (fTable k2) := (hdisj_iff k1 k2).mp hdf_k
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      . refine Exists.intro (k1, k2) (And.intro (Finset.mem_filter.mpr
            (And.intro (Finset.mem_univ _) (And.intro hlt hdisj_k))) ?_)
        dsimp only [mkPair]; rw [hF_eq, hG_eq, hG.2.1]
      . refine Exists.intro (k2, k1) (And.intro (Finset.mem_filter.mpr
            (And.intro (Finset.mem_univ _) (And.intro hgt hdisj_k.symm))) ?_)
        dsimp only [mkPair]; rw [hF_eq, hG_eq, hG.2.1, Finset.pair_comm]
    . intro hex
      cases hex with | intro p hp =>
      have hp' := (Finset.mem_filter.mp hp.1).2
      have hne_f : Not (facetOf p.1 = facetOf p.2) := fun heq => ne_of_lt hp'.1 (hf_inj heq)
      have hdf_p : DisjointFacets S.poly (facetOf p.1) (facetOf p.2) := (hdisj_iff p.1 p.2).mpr hp'.2
      rw [<- hp.2]
      exact And.intro (Finset.card_pair hne_f)
        (Exists.intro (facetOf p.1) (Exists.intro (facetOf p.2)
          (And.intro hne_f (And.intro rfl hdf_p))))
  exact And.intro hpeq (by rw [hpeq, Finset.card_image_of_injOn hmk_inj])

end WitnessHelpers

/-! ## Section 2: Observation 2.5 Non-Simple and Non-Simplicial Witnesses -/

section Observation25

/-- Minimal-description system for the `3`-dimensional triangular bipyramid. -/
def bipyramidSys : LinSys 0 6 3 where
  A := 0
  b := 0
  B := Matrix.of (fun i =>
    match i.1 with
    | 0 => vec3 0 (-1) 1
    | 1 => vec3 (-1) 0 1
    | 2 => vec3 1 1 1
    | 3 => vec3 0 (-1) (-1)
    | 4 => vec3 (-1) 0 (-1)
    | _ => vec3 1 1 (-1))
  d := fun i => match i.1 with | 2 => 3 | 5 => 3 | _ => 0

/-- The `5` vertices of `bipyramidSys`: `v0=(0,0,0), v1=(3,0,0), v2=(0,3,0), t=(1,1,1), b=(1,1,-1)`. -/
def bipyramidVerts (i : Fin 5) : Fin 3 -> Rat :=
  match i.1 with
  | 0 => vec3 0 0 0
  | 1 => vec3 3 0 0
  | 2 => vec3 0 3 0
  | 3 => vec3 1 1 1
  | _ => vec3 1 1 (-1)

/-- Tight facet-index table for the `5` vertices of `bipyramidSys`. -/
def bipyramidTable (i : Fin 5) : Finset (Fin 6) :=
  match i.1 with
  | 0 => {0, 1, 3, 4}
  | 1 => {0, 2, 3, 5}
  | 2 => {1, 2, 4, 5}
  | 3 => {0, 1, 2}
  | _ => {3, 4, 5}

private theorem bipyramid_row_eval (x : Fin 3 -> Rat) :
    (bipyramidSys.B.mulVec x) 0 = x 2 - x 1 /\
    (bipyramidSys.B.mulVec x) 1 = x 2 - x 0 /\
    (bipyramidSys.B.mulVec x) 2 = x 0 + x 1 + x 2 /\
    (bipyramidSys.B.mulVec x) 3 = -x 2 - x 1 /\
    (bipyramidSys.B.mulVec x) 4 = -x 2 - x 0 /\
    (bipyramidSys.B.mulVec x) 5 = x 0 + x 1 - x 2 := by
  simp [bipyramidSys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3]
  refine And.intro (by ring) (And.intro (by ring) (And.intro (by ring)
    (And.intro (by ring) (by ring))))

/-- Exact membership predicate for `bipyramidSys.poly`. -/
theorem bipyramid_mem_iff (x : Fin 3 -> Rat) :
    Membership.mem bipyramidSys.poly x <->
      x 2 - x 1 <= 0 /\ x 2 - x 0 <= 0 /\ x 0 + x 1 + x 2 <= 3 /\
      -x 2 - x 1 <= 0 /\ -x 2 - x 0 <= 0 /\ x 0 + x 1 - x 2 <= 3 := by
  have hr := bipyramid_row_eval x
  constructor
  . intro hx
    have h0 := hx.2 0; have h1 := hx.2 1; have h2 := hx.2 2
    have h3 := hx.2 3; have h4 := hx.2 4; have h5 := hx.2 5
    rw [hr.1] at h0; rw [hr.2.1] at h1; rw [hr.2.2.1] at h2
    rw [hr.2.2.2.1] at h3; rw [hr.2.2.2.2.1] at h4; rw [hr.2.2.2.2.2] at h5
    exact And.intro h0 (And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 h5))))
  . intro hm
    refine And.intro (Subsingleton.elim _ _) (forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_)
    . rw [hr.1]; exact hm.1
    . rw [hr.2.1]; exact hm.2.1
    . rw [hr.2.2.1]; exact hm.2.2.1
    . rw [hr.2.2.2.1]; exact hm.2.2.2.1
    . rw [hr.2.2.2.2.1]; exact hm.2.2.2.2.1
    . rw [hr.2.2.2.2.2]; exact hm.2.2.2.2.2

/-- Structural, vertex, non-simplicity, and unique-complementary-pair properties of `bipyramidSys`. -/
theorem bipyramid_props :
    IsMinimalDesc bipyramidSys.poly bipyramidSys /\
    affDim bipyramidSys.poly = 3 /\ bipyramidSys.poly.Nonempty /\ IsBounded bipyramidSys.poly /\
    Not (IsSimple bipyramidSys.poly) /\
    Function.Injective bipyramidVerts /\
    (forall v, IsVertex bipyramidSys.poly v <-> Exists fun i : Fin 5 => v = bipyramidVerts i) /\
    (forall i : Fin 5, tightRows bipyramidSys (bipyramidVerts i) = bipyramidTable i) /\
    (forall xstar : Fin 3 -> Rat, xstar = vec3 1 1 0 ->
      forall k : Fin 6, (bipyramidSys.B.mulVec xstar) k < bipyramidSys.d k) /\
    Not (IsAdjacent bipyramidSys.poly (bipyramidVerts 3) (bipyramidVerts 4)) /\
    (forall pairs : Finset (Finset (Fin 3 -> Rat)),
      (forall s : Finset (Fin 3 -> Rat), Membership.mem pairs s <->
        s.card = 2 /\ Exists fun u => Exists fun v =>
          Not (u = v) /\ s = ({u, v} : Finset (Fin 3 -> Rat)) /\
          Complementary bipyramidSys.poly u v) ->
      pairs = ({({bipyramidVerts 3, bipyramidVerts 4} : Finset (Fin 3 -> Rat))} :
        Finset (Finset (Fin 3 -> Rat))) /\
      pairs.card = 1 /\ Not (Even pairs.card)) := by
  classical
  let xstar := vec3 1 1 0
  let w : Fin 6 -> Fin 3 -> Rat := fun i =>
    match i.1 with
    | 0 => vec3 1 (1 / 2) (1 / 2)
    | 1 => vec3 (1 / 2) 1 (1 / 2)
    | 2 => vec3 1 (3 / 2) (1 / 2)
    | 3 => vec3 1 (1 / 2) (-1 / 2)
    | 4 => vec3 (1 / 2) 1 (-1 / 2)
    | _ => vec3 1 (3 / 2) (-1 / 2)
  have hxstar_lt : forall k : Fin 6, (bipyramidSys.B.mulVec xstar) k < bipyramidSys.d k :=
    forall_fin6 _
      (by norm_num [bipyramidSys, xstar, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [bipyramidSys, xstar, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [bipyramidSys, xstar, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [bipyramidSys, xstar, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [bipyramidSys, xstar, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [bipyramidSys, xstar, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have hw_eq : forall k : Fin 6, (bipyramidSys.B.mulVec (w k)) k = bipyramidSys.d k :=
    forall_fin6 _
      (by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have hw_lt : forall i j : Fin 6, Not (j = i) ->
      (bipyramidSys.B.mulVec (w i)) j < bipyramidSys.d j :=
    forall_fin6 _
      (forall_fin6 _ (fun h => False.elim (h rfl))
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      (forall_fin6 _
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun h => False.elim (h rfl))
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      (forall_fin6 _
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun h => False.elim (h rfl))
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      (forall_fin6 _
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun h => False.elim (h rfl))
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      (forall_fin6 _
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun h => False.elim (h rfl))
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      (forall_fin6 _
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [bipyramidSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun h => False.elim (h rfl)))
  have hmd := isMinimalDesc_zeroEq_of_strict_witnesses bipyramidSys xstar hxstar_lt w hw_eq hw_lt
  have hmin := hmd.1
  have hdim : affDim bipyramidSys.poly = 3 := hmd.2.1
  have hbnd : IsBounded bipyramidSys.poly := Exists.intro 3 (fun x hx => by
    have hm := (bipyramid_mem_iff x).mp hx
    exact forall_fin3 _
      (abs_le.mpr (And.intro (by linarith) (by linarith)))
      (abs_le.mpr (And.intro (by linarith) (by linarith)))
      (abs_le.mpr (And.intro (by linarith) (by linarith))))
  have hv_mem : forall i : Fin 5, Membership.mem bipyramidSys.poly (bipyramidVerts i) :=
    forall_fin5 _
      ((bipyramid_mem_iff _).mpr (by norm_num [bipyramidVerts, vec3]))
      ((bipyramid_mem_iff _).mpr (by norm_num [bipyramidVerts, vec3]))
      ((bipyramid_mem_iff _).mpr (by norm_num [bipyramidVerts, vec3]))
      ((bipyramid_mem_iff _).mpr (by norm_num [bipyramidVerts, vec3]))
      ((bipyramid_mem_iff _).mpr (by norm_num [bipyramidVerts, vec3]))
  have hv_is : forall i : Fin 5, IsVertex bipyramidSys.poly (bipyramidVerts i) := by
    refine forall_fin5 _ ?_ ?_ ?_ ?_ ?_
    . exact isVertex_of_linear_max (hv_mem 0) (vec3 (-1) (-1) 0) 0
        (by norm_num [bipyramidVerts, vec3, dotProduct, Fin.sum_univ_three])
        (fun x hx => by
          have hm := (bipyramid_mem_iff x).mp hx
          simp [vec3, dotProduct, Fin.sum_univ_three]; linarith)
        (fun x hx heq => by
          have hm := (bipyramid_mem_iff x).mp hx
          simp [vec3, dotProduct, Fin.sum_univ_three] at heq
          exact funext (forall_fin3 _ (by change x 0 = 0; linarith)
            (by change x 1 = 0; linarith) (by change x 2 = 0; linarith)))
    . exact isVertex_of_linear_max (hv_mem 1) (vec3 1 0 0) 3
        (by norm_num [bipyramidVerts, vec3, dotProduct, Fin.sum_univ_three])
        (fun x hx => by
          have hm := (bipyramid_mem_iff x).mp hx
          simp [vec3, dotProduct, Fin.sum_univ_three]; linarith)
        (fun x hx heq => by
          have hm := (bipyramid_mem_iff x).mp hx
          simp [vec3, dotProduct, Fin.sum_univ_three] at heq
          exact funext (forall_fin3 _ (by change x 0 = 3; linarith)
            (by change x 1 = 0; linarith) (by change x 2 = 0; linarith)))
    . exact isVertex_of_linear_max (hv_mem 2) (vec3 0 1 0) 3
        (by norm_num [bipyramidVerts, vec3, dotProduct, Fin.sum_univ_three])
        (fun x hx => by
          have hm := (bipyramid_mem_iff x).mp hx
          simp [vec3, dotProduct, Fin.sum_univ_three]; linarith)
        (fun x hx heq => by
          have hm := (bipyramid_mem_iff x).mp hx
          simp [vec3, dotProduct, Fin.sum_univ_three] at heq
          exact funext (forall_fin3 _ (by change x 0 = 0; linarith)
            (by change x 1 = 3; linarith) (by change x 2 = 0; linarith)))
    . exact isVertex_of_linear_max (hv_mem 3) (vec3 0 0 1) 1
        (by norm_num [bipyramidVerts, vec3, dotProduct, Fin.sum_univ_three])
        (fun x hx => by
          have hm := (bipyramid_mem_iff x).mp hx
          simp [vec3, dotProduct, Fin.sum_univ_three]; linarith)
        (fun x hx heq => by
          have hm := (bipyramid_mem_iff x).mp hx
          simp [vec3, dotProduct, Fin.sum_univ_three] at heq
          exact funext (forall_fin3 _ (by change x 0 = 1; linarith)
            (by change x 1 = 1; linarith) (by change x 2 = 1; linarith)))
    . exact isVertex_of_linear_max (hv_mem 4) (vec3 0 0 (-1)) 1
        (by norm_num [bipyramidVerts, vec3, dotProduct, Fin.sum_univ_three])
        (fun x hx => by
          have hm := (bipyramid_mem_iff x).mp hx
          simp [vec3, dotProduct, Fin.sum_univ_three]; linarith)
        (fun x hx heq => by
          have hm := (bipyramid_mem_iff x).mp hx
          simp [vec3, dotProduct, Fin.sum_univ_three] at heq
          exact funext (forall_fin3 _ (by change x 0 = 1; linarith)
            (by change x 1 = 1; linarith) (by change x 2 = -1; linarith)))
  let vSet : Finset (Fin 3 -> Rat) := Finset.univ.image bipyramidVerts
  have hsub_conv : Set.Subset bipyramidSys.poly
      (convexHull Rat (vSet : Set (Fin 3 -> Rat))) := by
    intro p hp
    have hm := (bipyramid_mem_iff p).mp hp
    have hK := convex_convexHull Rat (vSet : Set (Fin 3 -> Rat))
    have hin : forall i : Fin 5,
        Membership.mem (convexHull Rat (vSet : Set (Fin 3 -> Rat))) (bipyramidVerts i) :=
      fun i => subset_convexHull Rat _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rcases le_or_gt 0 (p 2) with hz | hz
    . let a0 : Rat := (3 - p 0 - p 1 - p 2) / 3
      let a1 : Rat := (p 0 - p 2) / 3
      let a2 : Rat := (p 1 - p 2) / 3
      let a3 : Rat := p 2
      have hcomb : p = HSMul.hSMul a0 (bipyramidVerts 0) + HSMul.hSMul a1 (bipyramidVerts 1) +
          HSMul.hSMul a2 (bipyramidVerts 2) + HSMul.hSMul a3 (bipyramidVerts 3) := by
        ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_
        . simp [a0, a1, a2, a3, bipyramidVerts, vec3]
        . simp [a0, a1, a2, a3, bipyramidVerts, vec3]
        . simp [a0, a1, a2, a3, bipyramidVerts, vec3]
      rw [hcomb]
      exact mem_convexHull_four hK (hin 0) (hin 1) (hin 2) (hin 3)
        (by dsimp [a0]; linarith) (by dsimp [a1]; linarith) (by dsimp [a2]; linarith) hz
        (by dsimp [a0, a1, a2, a3]; ring)
    . let a0 : Rat := (3 - p 0 - p 1 + p 2) / 3
      let a1 : Rat := (p 0 + p 2) / 3
      let a2 : Rat := (p 1 + p 2) / 3
      let a4 : Rat := -p 2
      have hcomb : p = HSMul.hSMul a0 (bipyramidVerts 0) + HSMul.hSMul a1 (bipyramidVerts 1) +
          HSMul.hSMul a2 (bipyramidVerts 2) + HSMul.hSMul a4 (bipyramidVerts 4) := by
        ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_
        . simp [a0, a1, a2, a4, bipyramidVerts, vec3]
        . simp [a0, a1, a2, a4, bipyramidVerts, vec3]
        . simp [a0, a1, a2, a4, bipyramidVerts, vec3]
      rw [hcomb]
      exact mem_convexHull_four hK (hin 0) (hin 1) (hin 2) (hin 4)
        (by dsimp [a0]; linarith) (by dsimp [a1]; linarith) (by dsimp [a2]; linarith)
        (by dsimp [a4]; linarith) (by dsimp [a0, a1, a2, a4]; ring)
  have hv_iff : forall v : Fin 3 -> Rat,
      IsVertex bipyramidSys.poly v <-> Exists fun i : Fin 5 => v = bipyramidVerts i := by
    intro v
    constructor
    . intro hv
      have hm := isVertex_mem_of_subset_convexHull (fun s hs => by
        cases Finset.mem_image.mp hs with | intro i hi => rw [<- hi.2]; exact hv_mem i)
        hsub_conv hv
      cases Finset.mem_image.mp hm with | intro i hi => exact Exists.intro i hi.2.symm
    . intro hex
      cases hex with | intro i hi => rw [hi]; exact hv_is i
  let vInt (i : Fin 5) (j : Fin 3) : Int :=
    match i.1 with
    | 0 => 0
    | 1 => if j.1 = 0 then 3 else 0
    | 2 => if j.1 = 1 then 3 else 0
    | 3 => 1
    | _ => if j.1 = 2 then -1 else 1
  have hv_int : forall (i : Fin 5) (j : Fin 3), bipyramidVerts i j = (vInt i j : Rat) := by
    refine forall_fin5 _ ?_ ?_ ?_ ?_ ?_ <;>
      refine forall_fin3 _ ?_ ?_ ?_ <;>
      norm_num [bipyramidVerts, vec3, vInt]
  have hinj : Function.Injective bipyramidVerts := by
    have hdec : forall i j : Fin 5,
        (vInt i 0 = vInt j 0 /\ vInt i 1 = vInt j 1 /\ vInt i 2 = vInt j 2) -> i = j := by decide
    intro i j heq
    apply hdec i j
    refine And.intro (Int.cast_inj.mp (by rw [<- hv_int i 0, <- hv_int j 0, heq] : (vInt i 0 : Rat) = _))
      (And.intro (Int.cast_inj.mp (by rw [<- hv_int i 1, <- hv_int j 1, heq] : (vInt i 1 : Rat) = _))
        (Int.cast_inj.mp (by rw [<- hv_int i 2, <- hv_int j 2, heq] : (vInt i 2 : Rat) = _)))
  let rowInt (x : Fin 3 -> Int) (k : Fin 6) : Int :=
    match k.1 with
    | 0 => x 2 - x 1
    | 1 => x 2 - x 0
    | 2 => x 0 + x 1 + x 2
    | 3 => -x 2 - x 1
    | 4 => -x 2 - x 0
    | _ => x 0 + x 1 - x 2
  let dInt (k : Fin 6) : Int := match k.1 with | 2 => 3 | 5 => 3 | _ => 0
  have hrow_int : forall (i : Fin 5) (k : Fin 6),
      (bipyramidSys.B.mulVec (bipyramidVerts i)) k = (rowInt (vInt i) k : Rat) := by
    intro i k
    have hr := bipyramid_row_eval (bipyramidVerts i)
    revert k
    refine forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_
    . rw [hr.1, hv_int i 2, hv_int i 1]; simp [rowInt]
    . rw [hr.2.1, hv_int i 2, hv_int i 0]; simp [rowInt]
    . rw [hr.2.2.1, hv_int i 0, hv_int i 1, hv_int i 2]; simp [rowInt]
    . rw [hr.2.2.2.1, hv_int i 2, hv_int i 1]; simp [rowInt]
    . rw [hr.2.2.2.2.1, hv_int i 2, hv_int i 0]; simp [rowInt]
    . rw [hr.2.2.2.2.2, hv_int i 0, hv_int i 1, hv_int i 2]; simp [rowInt]
  have hd_int : forall k : Fin 6, bipyramidSys.d k = (dInt k : Rat) :=
    forall_fin6 _ rfl rfl rfl rfl rfl rfl
  have htab_dec : forall (i : Fin 5) (k : Fin 6),
      rowInt (vInt i) k = dInt k <-> Membership.mem (bipyramidTable i) k := by decide
  have htable : forall i : Fin 5, tightRows bipyramidSys (bipyramidVerts i) = bipyramidTable i := by
    intro i; ext k; rw [mem_tightRows_iff, hrow_int i k, hd_int k, Int.cast_inj]
    exact htab_dec i k
  have hnon_simp : Not (IsSimple bipyramidSys.poly) := by
    intro hsimp
    have hc := ((isSimple_iff_tightRows_of_minDesc hmin).mp hsimp) (bipyramidVerts 0) (hv_is 0)
    rw [htable 0, hdim] at hc
    have hcard4 : (bipyramidTable 0).card = 4 := by decide
    omega
  have hxstar_all : forall xs : Fin 3 -> Rat, xs = vec3 1 1 0 ->
      forall k : Fin 6, (bipyramidSys.B.mulVec xs) k < bipyramidSys.d k := fun xs hxs k => by
    rw [hxs]; exact hxstar_lt k
  have htb_mid : xstar = HSMul.hSMul (1 / 2 : Rat) (bipyramidVerts 3) +
      HSMul.hSMul (1 / 2 : Rat) (bipyramidVerts 4) := by
    ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;> norm_num [xstar, bipyramidVerts, vec3]
  have htb_nadj : Not (IsAdjacent bipyramidSys.poly (bipyramidVerts 3) (bipyramidVerts 4)) :=
    not_isAdjacent_of_strict_seg bipyramidSys (by rw [hdim]; omega) (by
      rw [htb_mid]
      exact mem_convexHull_two (convex_convexHull Rat _)
        (subset_convexHull Rat _ (by simp)) (subset_convexHull Rat _ (by simp))
        (by norm_num) (by norm_num) (by norm_num)) hxstar_lt
  have htab_res := complementary_pairs_from_table bipyramidSys hmin bipyramidVerts hinj hv_iff
    bipyramidTable htable
  have hidx_eq : ((Finset.univ : Finset (Prod (Fin 5) (Fin 5))).filter
      (fun p => p.1 < p.2 /\ Disjoint (bipyramidTable p.1) (bipyramidTable p.2))) =
      ({(3, 4)} : Finset (Prod (Fin 5) (Fin 5))) := by decide
  refine And.intro hmin (And.intro hdim (And.intro hmd.2.2 (And.intro hbnd
    (And.intro hnon_simp (And.intro hinj (And.intro hv_iff (And.intro htable
      (And.intro hxstar_all (And.intro htb_nadj ?_)))))))))
  intro pairs hpairs
  have hres := htab_res.2 pairs hpairs
  have heq : pairs = ({({bipyramidVerts 3, bipyramidVerts 4} : Finset (Fin 3 -> Rat))} :
      Finset (Finset (Fin 3 -> Rat))) := by
    rw [hres.1, hidx_eq, Finset.image_singleton]
  refine And.intro heq (And.intro (by rw [heq, Finset.card_singleton]) (fun hev => ?_))
  rw [heq, Finset.card_singleton] at hev
  cases hev with | intro m hm => omega

/-- Observation 2.5 (non-simple triangular bipyramid): a `3`-dimensional (`affDim = 3 > 1`)
non-simple bounded rational polytope (`5` vertices, `6` facets) with precisely `1` unordered
complementary vertex pair `{(1,1,1), (1,1,-1)}`, refuting Theorems 2.1 and 2.6 without
simplicity. -/
theorem obs2_5_triangular_bipyramid :
    Exists fun P : Set (Fin 3 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ IsBounded P /\
      1 < affDim P /\ Not (IsSimple P) /\
      (Exists fun fs : Finset (Set (Fin 3 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 6) /\
      (Exists fun vs : Finset (Fin 3 -> Rat) =>
        (forall v, Membership.mem vs v <-> IsVertex P v) /\ vs.card = 5) /\
      (Exists fun t : Fin 3 -> Rat => Exists fun b : Fin 3 -> Rat =>
        Complementary P t b /\ Not (IsAdjacent P t b) /\
        (forall pairs : Finset (Finset (Fin 3 -> Rat)),
          (forall s : Finset (Fin 3 -> Rat), Membership.mem pairs s <->
            s.card = 2 /\ Exists fun u => Exists fun v =>
              Not (u = v) /\ s = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary P u v) ->
          pairs = ({({t, b} : Finset (Fin 3 -> Rat))} : Finset (Finset (Fin 3 -> Rat))) /\
          pairs.card = 1 /\ Not (Even pairs.card))) /\
      Not (Exists fun u1 : Fin 3 -> Rat => Exists fun v1 : Fin 3 -> Rat =>
        Exists fun u2 : Fin 3 -> Rat => Exists fun v2 : Fin 3 -> Rat =>
          Complementary P u1 v1 /\ Complementary P u2 v2 /\
          Disjoint ({u1, v1} : Finset (Fin 3 -> Rat)) {u2, v2}) := by
  classical
  have hp := bipyramid_props
  have hmin := hp.1
  have hdim := hp.2.1
  have hne := hp.2.2.1
  have hbnd := hp.2.2.2.1
  have hnsimp := hp.2.2.2.2.1
  have hinj := hp.2.2.2.2.2.1
  have hv_iff := hp.2.2.2.2.2.2.1
  have htable := hp.2.2.2.2.2.2.2.1
  have hnadj := hp.2.2.2.2.2.2.2.2.2.1
  have hpairs := hp.2.2.2.2.2.2.2.2.2.2
  have htab := complementary_pairs_from_table bipyramidSys hmin bipyramidVerts hinj hv_iff
    bipyramidTable htable
  have hcomp34 : Complementary bipyramidSys.poly (bipyramidVerts 3) (bipyramidVerts 4) :=
    (htab.1 3 4).mpr (by decide)
  have hfs := facets_card_of_minDesc hmin
  let vs : Finset (Fin 3 -> Rat) := Finset.univ.image bipyramidVerts
  have hvs_spec : forall v, Membership.mem vs v <-> IsVertex bipyramidSys.poly v := fun v => by
    simp only [vs, Finset.mem_image, Finset.mem_univ, true_and, hv_iff]
    exact Iff.intro (fun hex => Exists.elim hex (fun i hi => Exists.intro i hi.symm))
      (fun hex => Exists.elim hex (fun i hi => Exists.intro i hi.symm))
  have hvs_card : vs.card = 5 := by
    dsimp only [vs]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine Exists.intro bipyramidSys.poly (And.intro bipyramidSys.isRationalPolyhedron
    (And.intro hne (And.intro hbnd (And.intro (by rw [hdim]; omega) (And.intro hnsimp
      (And.intro hfs (And.intro (Exists.intro vs (And.intro hvs_spec hvs_card))
        (And.intro (Exists.intro (bipyramidVerts 3) (Exists.intro (bipyramidVerts 4)
          (And.intro hcomp34 (And.intro hnadj hpairs)))) ?_))))))))
  intro hex
  cases hex with | intro u1 h1 => cases h1 with | intro v1 h2 =>
  cases h2 with | intro u2 h3 => cases h3 with | intro v2 h4 =>
  cases (hv_iff u1).mp h4.1.1 with | intro i1 hi1 =>
  cases (hv_iff v1).mp h4.1.2.1 with | intro j1 hj1 =>
  cases (hv_iff u2).mp h4.2.1.1 with | intro i2 hi2 =>
  cases (hv_iff v2).mp h4.2.1.2.1 with | intro j2 hj2 =>
  have hd1 : Disjoint (bipyramidTable i1) (bipyramidTable j1) :=
    (htab.1 i1 j1).mp (by rw [<- hi1, <- hj1]; exact h4.1)
  have hd2 : Disjoint (bipyramidTable i2) (bipyramidTable j2) :=
    (htab.1 i2 j2).mp (by rw [<- hi2, <- hj2]; exact h4.2.1)
  have honly : forall a b : Fin 5, Disjoint (bipyramidTable a) (bipyramidTable b) ->
      (a = 3 /\ b = 4) \/ (a = 4 /\ b = 3) := by decide
  have hdisj := h4.2.2
  rw [hi1, hj1, hi2, hj2, Finset.disjoint_left] at hdisj
  rcases honly i1 j1 hd1 with hA | hA <;> rcases honly i2 j2 hd2 with hB | hB
  . exact hdisj (Finset.mem_insert_self _ _)
      (by rw [hA.1, hB.1]; exact Finset.mem_insert_self _ _)
  . exact hdisj (Finset.mem_insert_self _ _)
      (by rw [hA.1, hB.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
  . exact hdisj (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
      (by rw [hA.2, hB.1]; exact Finset.mem_insert_self _ _)
  . exact hdisj (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
      (by rw [hA.2, hB.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))


/-- Minimal-description system for the `3`-dimensional triangular prism `[0, 1] x Delta_2`. -/
def prismSys : LinSys 0 5 3 where
  A := 0
  b := 0
  B := Matrix.of (fun i =>
    match i.1 with
    | 0 => vec3 (-1) 0 0
    | 1 => vec3 0 (-1) 0
    | 2 => vec3 1 1 0
    | 3 => vec3 0 0 (-1)
    | _ => vec3 0 0 1)
  d := fun i => match i.1 with | 2 => 1 | 4 => 1 | _ => 0

/-- The `6` vertices of `prismSys`: `Delta_2 x {0, 1}`. -/
def prismVerts (i : Fin 6) : Fin 3 -> Rat :=
  match i.1 with
  | 0 => vec3 0 0 0
  | 1 => vec3 1 0 0
  | 2 => vec3 0 1 0
  | 3 => vec3 0 0 1
  | 4 => vec3 1 0 1
  | _ => vec3 0 1 1

/-- Facet-vertex incidence table for the `5` facets of `prismSys`. -/
def prismFTable (k : Fin 5) : Finset (Fin 6) :=
  match k.1 with
  | 0 => {0, 2, 3, 5}
  | 1 => {0, 1, 3, 4}
  | 2 => {1, 2, 4, 5}
  | 3 => {0, 1, 2}
  | _ => {3, 4, 5}

private theorem prism_row_eval (x : Fin 3 -> Rat) :
    (prismSys.B.mulVec x) 0 = -x 0 /\
    (prismSys.B.mulVec x) 1 = -x 1 /\
    (prismSys.B.mulVec x) 2 = x 0 + x 1 /\
    (prismSys.B.mulVec x) 3 = -x 2 /\
    (prismSys.B.mulVec x) 4 = x 2 := by
  simp [prismSys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3]

/-- Exact membership predicate for `prismSys.poly`. -/
theorem prism_mem_iff (x : Fin 3 -> Rat) :
    Membership.mem prismSys.poly x <->
      0 <= x 0 /\ 0 <= x 1 /\ x 0 + x 1 <= 1 /\ 0 <= x 2 /\ x 2 <= 1 := by
  have hr := prism_row_eval x
  constructor
  . intro hx
    have h0 := hx.2 0; have h1 := hx.2 1; have h2 := hx.2 2
    have h3 := hx.2 3; have h4 := hx.2 4
    rw [hr.1] at h0; rw [hr.2.1] at h1; rw [hr.2.2.1] at h2
    rw [hr.2.2.2.1] at h3; rw [hr.2.2.2.2] at h4
    change -x 0 <= 0 at h0; change -x 1 <= 0 at h1; change x 0 + x 1 <= 1 at h2
    change -x 2 <= 0 at h3; change x 2 <= 1 at h4
    exact And.intro (by linarith) (And.intro (by linarith) (And.intro h2
      (And.intro (by linarith) h4)))
  . intro hm
    refine And.intro (Subsingleton.elim _ _) (forall_fin5 _ ?_ ?_ ?_ ?_ ?_)
    . rw [hr.1]; change -x 0 <= 0; linarith [hm.1]
    . rw [hr.2.1]; change -x 1 <= 0; linarith [hm.2.1]
    . rw [hr.2.2.1]; exact hm.2.2.1
    . rw [hr.2.2.2.1]; change -x 2 <= 0; linarith [hm.2.2.2.1]
    . rw [hr.2.2.2.2]; exact hm.2.2.2.2

/-- Observation 2.5 (non-simplicial triangular prism): a `3`-dimensional (`affDim = 3 > 1`)
non-simplicial bounded rational polytope (`6` vertices, `5` facets) with precisely `1`
unordered pair of disjoint facets `{z = 0, z = 1}`, refuting Corollaries 2.4 and 2.7 without
simpliciality. -/
theorem obs2_5_triangular_prism :
    Exists fun P : Set (Fin 3 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ IsBounded P /\
      1 < affDim P /\ Not (IsSimplicial P) /\
      (Exists fun fs : Finset (Set (Fin 3 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 5) /\
      (Exists fun vs : Finset (Fin 3 -> Rat) =>
        (forall v, Membership.mem vs v <-> IsVertex P v) /\ vs.card = 6) /\
      (Exists fun F : Set (Fin 3 -> Rat) => Exists fun G : Set (Fin 3 -> Rat) =>
        DisjointFacets P F G /\
        (forall facetPairs : Finset (Finset (Set (Fin 3 -> Rat))),
          (forall s : Finset (Set (Fin 3 -> Rat)), Membership.mem facetPairs s <->
            s.card = 2 /\ Exists fun A => Exists fun B =>
              Not (A = B) /\ s = ({A, B} : Finset (Set (Fin 3 -> Rat))) /\
              DisjointFacets P A B) ->
          facetPairs = ({({F, G} : Finset (Set (Fin 3 -> Rat)))} :
            Finset (Finset (Set (Fin 3 -> Rat)))) /\
          facetPairs.card = 1 /\ Not (Even facetPairs.card))) /\
      Not (Exists fun F1 : Set (Fin 3 -> Rat) => Exists fun G1 : Set (Fin 3 -> Rat) =>
        Exists fun F2 : Set (Fin 3 -> Rat) => Exists fun G2 : Set (Fin 3 -> Rat) =>
          DisjointFacets P F1 G1 /\ DisjointFacets P F2 G2 /\
          Not (F1 = F2) /\ Not (F1 = G2) /\ Not (G1 = F2) /\ Not (G1 = G2)) := by
  classical
  let xstar := vec3 (1 / 4) (1 / 4) (1 / 2)
  let w : Fin 5 -> Fin 3 -> Rat := fun i =>
    match i.1 with
    | 0 => vec3 0 (1 / 2) (1 / 2)
    | 1 => vec3 (1 / 2) 0 (1 / 2)
    | 2 => vec3 (1 / 2) (1 / 2) (1 / 2)
    | 3 => vec3 (1 / 4) (1 / 4) 0
    | _ => vec3 (1 / 4) (1 / 4) 1
  have hmd := isMinimalDesc_zeroEq_of_strict_witnesses prismSys xstar
    (forall_fin5 _
      (by norm_num [prismSys, xstar, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [prismSys, xstar, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [prismSys, xstar, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [prismSys, xstar, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [prismSys, xstar, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
    w
    (forall_fin5 _
      (by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
      (by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
    (forall_fin5 _
      (forall_fin5 _ (fun h => False.elim (h rfl))
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      (forall_fin5 _
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun h => False.elim (h rfl))
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      (forall_fin5 _
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun h => False.elim (h rfl))
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      (forall_fin5 _
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun h => False.elim (h rfl))
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))
      (forall_fin5 _
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun _ => by norm_num [prismSys, w, vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
        (fun h => False.elim (h rfl))))
  have hmin := hmd.1
  have hdim : affDim prismSys.poly = 3 := hmd.2.1
  have hbnd : IsBounded prismSys.poly := Exists.intro 1 (fun x hx => by
    have hm := (prism_mem_iff x).mp hx
    exact forall_fin3 _
      (abs_le.mpr (And.intro (by linarith) (by linarith)))
      (abs_le.mpr (And.intro (by linarith) (by linarith)))
      (abs_le.mpr (And.intro (by linarith) (by linarith))))
  have hv_mem : forall i : Fin 6, Membership.mem prismSys.poly (prismVerts i) :=
    forall_fin6 _
      ((prism_mem_iff _).mpr (by norm_num [prismVerts, vec3]))
      ((prism_mem_iff _).mpr (by norm_num [prismVerts, vec3]))
      ((prism_mem_iff _).mpr (by norm_num [prismVerts, vec3]))
      ((prism_mem_iff _).mpr (by norm_num [prismVerts, vec3]))
      ((prism_mem_iff _).mpr (by norm_num [prismVerts, vec3]))
      ((prism_mem_iff _).mpr (by norm_num [prismVerts, vec3]))
  have hv_is : forall i : Fin 6, IsVertex prismSys.poly (prismVerts i) := by
    refine forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_
    . exact isVertex_of_linear_max (hv_mem 0) (vec3 (-1) (-1) (-1)) 0
        (by norm_num [prismVerts, vec3, dotProduct, Fin.sum_univ_three])
        (fun x hx => by have hm := (prism_mem_iff x).mp hx; simp [vec3, dotProduct, Fin.sum_univ_three]; linarith)
        (fun x hx heq => by
          have hm := (prism_mem_iff x).mp hx; simp [vec3, dotProduct, Fin.sum_univ_three] at heq
          exact funext (forall_fin3 _ (by change x 0 = 0; linarith)
            (by change x 1 = 0; linarith) (by change x 2 = 0; linarith)))
    . exact isVertex_of_linear_max (hv_mem 1) (vec3 1 0 (-1)) 1
        (by norm_num [prismVerts, vec3, dotProduct, Fin.sum_univ_three])
        (fun x hx => by have hm := (prism_mem_iff x).mp hx; simp [vec3, dotProduct, Fin.sum_univ_three]; linarith)
        (fun x hx heq => by
          have hm := (prism_mem_iff x).mp hx; simp [vec3, dotProduct, Fin.sum_univ_three] at heq
          exact funext (forall_fin3 _ (by change x 0 = 1; linarith)
            (by change x 1 = 0; linarith) (by change x 2 = 0; linarith)))
    . exact isVertex_of_linear_max (hv_mem 2) (vec3 0 1 (-1)) 1
        (by norm_num [prismVerts, vec3, dotProduct, Fin.sum_univ_three])
        (fun x hx => by have hm := (prism_mem_iff x).mp hx; simp [vec3, dotProduct, Fin.sum_univ_three]; linarith)
        (fun x hx heq => by
          have hm := (prism_mem_iff x).mp hx; simp [vec3, dotProduct, Fin.sum_univ_three] at heq
          exact funext (forall_fin3 _ (by change x 0 = 0; linarith)
            (by change x 1 = 1; linarith) (by change x 2 = 0; linarith)))
    . exact isVertex_of_linear_max (hv_mem 3) (vec3 (-1) (-1) 1) 1
        (by norm_num [prismVerts, vec3, dotProduct, Fin.sum_univ_three])
        (fun x hx => by have hm := (prism_mem_iff x).mp hx; simp [vec3, dotProduct, Fin.sum_univ_three]; linarith)
        (fun x hx heq => by
          have hm := (prism_mem_iff x).mp hx; simp [vec3, dotProduct, Fin.sum_univ_three] at heq
          exact funext (forall_fin3 _ (by change x 0 = 0; linarith)
            (by change x 1 = 0; linarith) (by change x 2 = 1; linarith)))
    . exact isVertex_of_linear_max (hv_mem 4) (vec3 1 0 1) 2
        (by norm_num [prismVerts, vec3, dotProduct, Fin.sum_univ_three])
        (fun x hx => by have hm := (prism_mem_iff x).mp hx; simp [vec3, dotProduct, Fin.sum_univ_three]; linarith)
        (fun x hx heq => by
          have hm := (prism_mem_iff x).mp hx; simp [vec3, dotProduct, Fin.sum_univ_three] at heq
          exact funext (forall_fin3 _ (by change x 0 = 1; linarith)
            (by change x 1 = 0; linarith) (by change x 2 = 1; linarith)))
    . exact isVertex_of_linear_max (hv_mem 5) (vec3 0 1 1) 2
        (by norm_num [prismVerts, vec3, dotProduct, Fin.sum_univ_three])
        (fun x hx => by have hm := (prism_mem_iff x).mp hx; simp [vec3, dotProduct, Fin.sum_univ_three]; linarith)
        (fun x hx heq => by
          have hm := (prism_mem_iff x).mp hx; simp [vec3, dotProduct, Fin.sum_univ_three] at heq
          exact funext (forall_fin3 _ (by change x 0 = 0; linarith)
            (by change x 1 = 1; linarith) (by change x 2 = 1; linarith)))
  let vSet : Finset (Fin 3 -> Rat) := Finset.univ.image prismVerts
  have hsub_conv : Set.Subset prismSys.poly (convexHull Rat (vSet : Set (Fin 3 -> Rat))) := by
    intro p hp
    have hm := (prism_mem_iff p).mp hp
    have hK := convex_convexHull Rat (vSet : Set (Fin 3 -> Rat))
    have hin : forall i : Fin 6,
        Membership.mem (convexHull Rat (vSet : Set (Fin 3 -> Rat))) (prismVerts i) :=
      fun i => subset_convexHull Rat _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    let a0 := (1 - p 2) * (1 - p 0 - p 1)
    let a1 := (1 - p 2) * p 0
    let a2 := (1 - p 2) * p 1
    let b0 := p 2 * (1 - p 0 - p 1)
    let b1 := p 2 * p 0
    let b2 := p 2 * p 1
    have hcomb : p = HSMul.hSMul a0 (prismVerts 0) + HSMul.hSMul a1 (prismVerts 1) +
        HSMul.hSMul a2 (prismVerts 2) +
        (HSMul.hSMul b0 (prismVerts 3) + HSMul.hSMul b1 (prismVerts 4) +
          HSMul.hSMul b2 (prismVerts 5)) := by
      ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;>
        simp [a0, a1, a2, b0, b1, b2, prismVerts, vec3] <;> ring
    rw [hcomb]
    exact mem_convexHull_six hK (hin 0) (hin 1) (hin 2) (hin 3) (hin 4) (hin 5)
      (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hm.1)
      (mul_nonneg (by linarith) hm.2.1) (mul_nonneg hm.2.2.2.1 (by linarith))
      (mul_nonneg hm.2.2.2.1 hm.1) (mul_nonneg hm.2.2.2.1 hm.2.1)
      (by dsimp [a0, a1, a2, b0, b1, b2]; ring)
  have hv_iff : forall v : Fin 3 -> Rat,
      IsVertex prismSys.poly v <-> Exists fun i : Fin 6 => v = prismVerts i := by
    intro v; constructor
    . intro hv
      have hm := isVertex_mem_of_subset_convexHull (fun s hs => by
        cases Finset.mem_image.mp hs with | intro i hi => rw [<- hi.2]; exact hv_mem i)
        hsub_conv hv
      cases Finset.mem_image.mp hm with | intro i hi => exact Exists.intro i hi.2.symm
    . intro hex; cases hex with | intro i hi => rw [hi]; exact hv_is i
  let vInt (i : Fin 6) (j : Fin 3) : Int :=
    match i.1 with
    | 0 => 0
    | 1 => if j.1 = 0 then 1 else 0
    | 2 => if j.1 = 1 then 1 else 0
    | 3 => if j.1 = 2 then 1 else 0
    | 4 => if j.1 = 1 then 0 else 1
    | _ => if j.1 = 0 then 0 else 1
  have hv_int : forall (i : Fin 6) (j : Fin 3), prismVerts i j = (vInt i j : Rat) := by
    refine forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin3 _ ?_ ?_ ?_ <;>
      norm_num [prismVerts, vec3, vInt]
  have hinj : Function.Injective prismVerts := by
    have hdec : forall i j : Fin 6,
        (vInt i 0 = vInt j 0 /\ vInt i 1 = vInt j 1 /\ vInt i 2 = vInt j 2) -> i = j := by decide
    intro i j heq; apply hdec i j
    refine And.intro (Int.cast_inj.mp (by rw [<- hv_int i 0, <- hv_int j 0, heq] : (vInt i 0 : Rat) = _))
      (And.intro (Int.cast_inj.mp (by rw [<- hv_int i 1, <- hv_int j 1, heq] : (vInt i 1 : Rat) = _))
        (Int.cast_inj.mp (by rw [<- hv_int i 2, <- hv_int j 2, heq] : (vInt i 2 : Rat) = _)))
  let rowInt (x : Fin 3 -> Int) (k : Fin 5) : Int :=
    match k.1 with
    | 0 => -x 0
    | 1 => -x 1
    | 2 => x 0 + x 1
    | 3 => -x 2
    | _ => x 2
  let dInt (k : Fin 5) : Int := match k.1 with | 2 => 1 | 4 => 1 | _ => 0
  have hrow_int : forall (i : Fin 6) (k : Fin 5),
      (prismSys.B.mulVec (prismVerts i)) k = (rowInt (vInt i) k : Rat) := by
    intro i k; have hr := prism_row_eval (prismVerts i); revert k
    refine forall_fin5 _ ?_ ?_ ?_ ?_ ?_
    . rw [hr.1, hv_int i 0]; simp [rowInt]
    . rw [hr.2.1, hv_int i 1]; simp [rowInt]
    . rw [hr.2.2.1, hv_int i 0, hv_int i 1]; simp [rowInt]
    . rw [hr.2.2.2.1, hv_int i 2]; simp [rowInt]
    . rw [hr.2.2.2.2, hv_int i 2]; simp [rowInt]
  have hd_int : forall k : Fin 5, prismSys.d k = (dInt k : Rat) :=
    forall_fin5 _ rfl rfl rfl rfl rfl
  have hft_dec : forall (k : Fin 5) (i : Fin 6),
      Membership.mem (prismFTable k) i <-> rowInt (vInt i) k = dInt k := by decide
  have hfTable : forall (k : Fin 5) (i : Fin 6),
      Membership.mem (prismFTable k) i <-> (prismSys.B.mulVec (prismVerts i)) k = prismSys.d k :=
    fun k i => by rw [hrow_int i k, hd_int k, Int.cast_inj]; exact hft_dec k i
  let facetOf (k : Fin 5) : Set (Fin 3 -> Rat) :=
    {x | Membership.mem prismSys.poly x /\ (prismSys.B.mulVec x) k = prismSys.d k}
  have hnon_simpl : Not (IsSimplicial prismSys.poly) := by
    intro hsimpl
    cases hsimpl (facetOf 0) (hmin.row_facet 0) with | intro vs hvs =>
    have hsub : (prismFTable 0).image prismVerts <= vs := by
      intro x hx
      cases Finset.mem_image.mp hx with | intro i hi =>
      rw [<- hi.2]
      exact (hvs.2 (prismVerts i)).mpr (And.intro (hv_is i)
        (And.intro (hv_mem i) ((hfTable 0 i).mp hi.1)))
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, hvs.1, hdim] at hcard_le
    have h4 : (prismFTable 0).card = 4 := by decide
    omega
  have htab := disjoint_facets_from_table prismSys hmin hbnd prismVerts hv_iff prismFTable hfTable
  have hdf34 : DisjointFacets prismSys.poly (facetOf 3) (facetOf 4) :=
    (htab.1 3 4).mpr (by decide)
  have hidx_eq : ((Finset.univ : Finset (Prod (Fin 5) (Fin 5))).filter
      (fun p => p.1 < p.2 /\ Disjoint (prismFTable p.1) (prismFTable p.2))) =
      ({(3, 4)} : Finset (Prod (Fin 5) (Fin 5))) := by decide
  have hfs := facets_card_of_minDesc hmin
  let vs : Finset (Fin 3 -> Rat) := Finset.univ.image prismVerts
  have hvs_spec : forall v, Membership.mem vs v <-> IsVertex prismSys.poly v := fun v => by
    simp only [vs, Finset.mem_image, Finset.mem_univ, true_and, hv_iff]
    exact Iff.intro (fun hex => Exists.elim hex (fun i hi => Exists.intro i hi.symm))
      (fun hex => Exists.elim hex (fun i hi => Exists.intro i hi.symm))
  have hvs_card : vs.card = 6 := by
    dsimp only [vs]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine Exists.intro prismSys.poly (And.intro prismSys.isRationalPolyhedron
    (And.intro hmd.2.2 (And.intro hbnd (And.intro (by rw [hdim]; omega) (And.intro hnon_simpl
      (And.intro hfs (And.intro (Exists.intro vs (And.intro hvs_spec hvs_card))
        (And.intro (Exists.intro (facetOf 3) (Exists.intro (facetOf 4)
          (And.intro hdf34 ?_))) ?_))))))))
  . intro facetPairs hfp
    have hres := htab.2 facetPairs hfp
    have heq : facetPairs = ({({facetOf 3, facetOf 4} : Finset (Set (Fin 3 -> Rat)))} :
        Finset (Finset (Set (Fin 3 -> Rat)))) := by
      rw [hres.1, hidx_eq, Finset.image_singleton]
    refine And.intro heq (And.intro (by rw [heq, Finset.card_singleton]) (fun hev => ?_))
    rw [heq, Finset.card_singleton] at hev
    cases hev with | intro m hm => omega
  . intro hex
    cases hex with | intro F1 h1 => cases h1 with | intro G1 h2 =>
    cases h2 with | intro F2 h3 => cases h3 with | intro G2 h4 =>
    cases every_facet_of_minimalDesc hmin h4.1.1 with | intro a1 ha1 =>
    cases every_facet_of_minimalDesc hmin h4.1.2.1 with | intro b1 hb1 =>
    cases every_facet_of_minimalDesc hmin h4.2.1.1 with | intro a2 ha2 =>
    cases every_facet_of_minimalDesc hmin h4.2.1.2.1 with | intro b2 hb2 =>
    have hd1 : Disjoint (prismFTable a1) (prismFTable b1) :=
      (htab.1 a1 b1).mp (by
        have hF1 : facetOf a1 = F1 := ha1.1.symm
        have hG1 : facetOf b1 = G1 := hb1.1.symm
        change DisjointFacets prismSys.poly (facetOf a1) (facetOf b1)
        rw [hF1, hG1]; exact h4.1)
    have hd2 : Disjoint (prismFTable a2) (prismFTable b2) :=
      (htab.1 a2 b2).mp (by
        have hF2 : facetOf a2 = F2 := ha2.1.symm
        have hG2 : facetOf b2 = G2 := hb2.1.symm
        change DisjointFacets prismSys.poly (facetOf a2) (facetOf b2)
        rw [hF2, hG2]; exact h4.2.1)
    have honly : forall a b : Fin 5, Disjoint (prismFTable a) (prismFTable b) ->
        (a = 3 /\ b = 4) \/ (a = 4 /\ b = 3) := by decide
    rcases honly a1 b1 hd1 with hA | hA <;> rcases honly a2 b2 hd2 with hB | hB
    . exact h4.2.2.1 (ha1.1.trans (by rw [hA.1, <- hB.1]; exact ha2.1.symm))
    . exact h4.2.2.2.1 (ha1.1.trans (by rw [hA.1, <- hB.2]; exact hb2.1.symm))
    . exact h4.2.2.2.1 (ha1.1.trans (by rw [hA.1, <- hB.2]; exact hb2.1.symm))
    . exact h4.2.2.1 (ha1.1.trans (by rw [hA.1, <- hB.1]; exact ha2.1.symm))

end Observation25

/-! ## Section 3: Observation 2.8 Parity Separation and `[Burton12-E3]` Guard -/

section Observation28AndE3

/-- Minimal-description linear system for the `3`-dimensional unit cube `[0, 1]^3`. -/
def cubeSys : LinSys 0 6 3 where
  A := 0
  b := 0
  B := Matrix.of (fun i =>
    match i.1 with
    | 0 => vec3 (-1) 0 0
    | 1 => vec3 1 0 0
    | 2 => vec3 0 (-1) 0
    | 3 => vec3 0 1 0
    | 4 => vec3 0 0 (-1)
    | _ => vec3 0 0 1)
  d := fun i => if i.1 % 2 = 0 then 0 else 1

/-- Integer coordinate representation of the `8` corners of `[0, 1]^3`. -/
def cubeVertInt (i : Fin 8) (j : Fin 3) : Int :=
  match j.1 with
  | 0 => if i.1 / 4 = 0 then 0 else 1
  | 1 => if (i.1 / 2) % 2 = 0 then 0 else 1
  | _ => if i.1 % 2 = 0 then 0 else 1

/-- The `8` vertices of `cubeSys`. -/
def cubeVerts (i : Fin 8) : Fin 3 -> Rat := fun j => (cubeVertInt i j : Rat)

/-- Tight facet-index table for the `8` vertices of `cubeSys`. -/
def cubeTable (i : Fin 8) : Finset (Fin 6) :=
  {if i.1 / 4 = 0 then Fin.mk 0 (by omega) else Fin.mk 1 (by omega),
   if (i.1 / 2) % 2 = 0 then Fin.mk 2 (by omega) else Fin.mk 3 (by omega),
   if i.1 % 2 = 0 then Fin.mk 4 (by omega) else Fin.mk 5 (by omega)}

private theorem cube_idx_card :
    ((Finset.univ : Finset (Prod (Fin 8) (Fin 8))).filter
      (fun p => p.1 < p.2 /\ Disjoint (cubeTable p.1) (cubeTable p.2))).card = 4 := by decide

private theorem cubeTable_disjoint_iff : forall i j : Fin 8,
    Disjoint (cubeTable i) (cubeTable j) <-> i.1 + j.1 = 7 := by decide

private theorem cube_idx_disj :
    forall p1 p2 : Prod (Fin 8) (Fin 8),
      Membership.mem ((Finset.univ : Finset (Prod (Fin 8) (Fin 8))).filter
        (fun p => p.1 < p.2 /\ Disjoint (cubeTable p.1) (cubeTable p.2))) p1 ->
      Membership.mem ((Finset.univ : Finset (Prod (Fin 8) (Fin 8))).filter
        (fun p => p.1 < p.2 /\ Disjoint (cubeTable p.1) (cubeTable p.2))) p2 ->
      Not (p1 = p2) ->
      Not (p1.1 = p2.1 \/ p1.1 = p2.2 \/ p1.2 = p2.1 \/ p1.2 = p2.2) := by
  intro p1 p2 hp1 hp2 hne
  have h1 := (Finset.mem_filter.mp hp1).2
  have h2 := (Finset.mem_filter.mp hp2).2
  have h1s : p1.1.1 + p1.2.1 = 7 := (cubeTable_disjoint_iff p1.1 p1.2).mp h1.2
  have h2s : p2.1.1 + p2.2.1 = 7 := (cubeTable_disjoint_iff p2.1 p2.2).mp h2.2
  have h1lt' : p1.1.1 < p1.2.1 := h1.1
  have h2lt' : p2.1.1 < p2.2.1 := h2.1
  rintro (h | h | h | h)
  . apply hne; ext <;> [exact congrArg Fin.val h; omega]
  . have hv := congrArg Fin.val h; omega
  . have hv := congrArg Fin.val h; omega
  . apply hne; ext <;> [omega; exact congrArg Fin.val h]

private theorem cube_row_eval (x : Fin 3 -> Rat) :
    (cubeSys.B.mulVec x) 0 = -x 0 /\ (cubeSys.B.mulVec x) 1 = x 0 /\
    (cubeSys.B.mulVec x) 2 = -x 1 /\ (cubeSys.B.mulVec x) 3 = x 1 /\
    (cubeSys.B.mulVec x) 4 = -x 2 /\ (cubeSys.B.mulVec x) 5 = x 2 := by
  simp [cubeSys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3]

private theorem cube_mulVec_eval (x : Fin 3 -> Rat) (k : Fin 6) :
    (cubeSys.B.mulVec x) k =
      match k.1 with
      | 0 => -x 0 | 1 => x 0 | 2 => -x 1 | 3 => x 1 | 4 => -x 2 | _ => x 2 := by
  have hr := cube_row_eval x
  revert k; exact forall_fin6 _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2

/-- Exact membership predicate for `cubeSys.poly` (`[0, 1]^3`). -/
theorem cube_mem_iff (x : Fin 3 -> Rat) :
    Membership.mem cubeSys.poly x <->
      0 <= x 0 /\ x 0 <= 1 /\ 0 <= x 1 /\ x 1 <= 1 /\ 0 <= x 2 /\ x 2 <= 1 := by
  have hr := cube_row_eval x
  constructor
  . intro hx
    have h0 := hx.2 0; have h1 := hx.2 1; have h2 := hx.2 2
    have h3 := hx.2 3; have h4 := hx.2 4; have h5 := hx.2 5
    rw [hr.1] at h0; rw [hr.2.1] at h1; rw [hr.2.2.1] at h2
    rw [hr.2.2.2.1] at h3; rw [hr.2.2.2.2.1] at h4; rw [hr.2.2.2.2.2] at h5
    change -x 0 <= 0 at h0; change x 0 <= 1 at h1
    change -x 1 <= 0 at h2; change x 1 <= 1 at h3
    change -x 2 <= 0 at h4; change x 2 <= 1 at h5
    exact And.intro (by linarith) (And.intro h1 (And.intro (by linarith)
      (And.intro h3 (And.intro (by linarith) h5))))
  . intro hm
    refine And.intro (Subsingleton.elim _ _) (forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_)
    . rw [hr.1]; change -x 0 <= 0; linarith [hm.1]
    . rw [hr.2.1]; exact hm.2.1
    . rw [hr.2.2.1]; change -x 1 <= 0; linarith [hm.2.2.1]
    . rw [hr.2.2.2.1]; exact hm.2.2.2.1
    . rw [hr.2.2.2.2.1]; change -x 2 <= 0; linarith [hm.2.2.2.2.1]
    . rw [hr.2.2.2.2.2]; exact hm.2.2.2.2.2

/-- Structural, vertex, simplicity, and `4`-pair properties of `cubeSys`. -/
theorem cube_props :
    IsMinimalDesc cubeSys.poly cubeSys /\
    affDim cubeSys.poly = 3 /\ cubeSys.poly.Nonempty /\ IsBounded cubeSys.poly /\
    IsSimple cubeSys.poly /\
    Function.Injective cubeVerts /\
    (forall v, IsVertex cubeSys.poly v <-> Exists fun i : Fin 8 => v = cubeVerts i) /\
    (forall i : Fin 8, tightRows cubeSys (cubeVerts i) = cubeTable i) /\
    (forall pairs : Finset (Finset (Fin 3 -> Rat)),
      (forall s : Finset (Fin 3 -> Rat), Membership.mem pairs s <->
        s.card = 2 /\ Exists fun u => Exists fun v =>
          Not (u = v) /\ s = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary cubeSys.poly u v) ->
      pairs.card = 4 /\ Even pairs.card /\
      forall s1 s2, Membership.mem pairs s1 -> Membership.mem pairs s2 ->
        Not (s1 = s2) -> Disjoint s1 s2) := by
  classical
  let xstar := vec3 (1 / 2) (1 / 2) (1 / 2)
  let w : Fin 6 -> Fin 3 -> Rat := fun i =>
    match i.1 with
    | 0 => vec3 0 (1 / 2) (1 / 2)
    | 1 => vec3 1 (1 / 2) (1 / 2)
    | 2 => vec3 (1 / 2) 0 (1 / 2)
    | 3 => vec3 (1 / 2) 1 (1 / 2)
    | 4 => vec3 (1 / 2) (1 / 2) 0
    | _ => vec3 (1 / 2) (1 / 2) 1
  have hmd := isMinimalDesc_zeroEq_of_strict_witnesses cubeSys xstar
    (by simp only [cube_mulVec_eval]; refine forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        norm_num [xstar, vec3, cubeSys])
    w
    (by simp only [cube_mulVec_eval]; refine forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        norm_num [w, vec3, cubeSys])
    (by simp only [cube_mulVec_eval]
        refine forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_ <;>
          (intro h; first | exact False.elim (h rfl) | norm_num [w, vec3, cubeSys]))
  have hmin := hmd.1
  have hdim : affDim cubeSys.poly = 3 := hmd.2.1
  have hbnd : IsBounded cubeSys.poly := Exists.intro 1 (fun x hx => by
    have hm := (cube_mem_iff x).mp hx
    exact forall_fin3 _
      (abs_le.mpr (And.intro (by linarith) hm.2.1))
      (abs_le.mpr (And.intro (by linarith) hm.2.2.2.1))
      (abs_le.mpr (And.intro (by linarith) hm.2.2.2.2.2)))
  have hv_bound : forall i : Fin 8, forall j : Fin 3,
      cubeVerts i j = 0 \/ cubeVerts i j = 1 := fun i j => by
    dsimp only [cubeVerts, cubeVertInt]
    match j.1 with
    | 0 => by_cases h : i.1 / 4 = 0 <;> simp [h]
    | 1 => by_cases h : (i.1 / 2) % 2 = 0 <;> simp [h]
    | _ + 2 => by_cases h : i.1 % 2 = 0 <;> simp [h]
  have hv_mem : forall i : Fin 8, Membership.mem cubeSys.poly (cubeVerts i) := fun i => by
    rw [cube_mem_iff]
    have hb0 : (0 : Rat) <= cubeVerts i 0 /\ cubeVerts i 0 <= 1 := by
      rcases hv_bound i 0 with h | h <;> rw [h] <;> norm_num
    have hb1 : (0 : Rat) <= cubeVerts i 1 /\ cubeVerts i 1 <= 1 := by
      rcases hv_bound i 1 with h | h <;> rw [h] <;> norm_num
    have hb2 : (0 : Rat) <= cubeVerts i 2 /\ cubeVerts i 2 <= 1 := by
      rcases hv_bound i 2 with h | h <;> rw [h] <;> norm_num
    exact And.intro hb0.1 (And.intro hb0.2 (And.intro hb1.1 (And.intro hb1.2
      (And.intro hb2.1 hb2.2))))
  have hv_is : forall i : Fin 8, IsVertex cubeSys.poly (cubeVerts i) := fun i => by
    let c : Fin 3 -> Rat := fun j => if cubeVertInt i j = 0 then -1 else 1
    let delta : Rat := dotProduct c (cubeVerts i)
    refine isVertex_of_linear_max (hv_mem i) c delta rfl (fun x hx => ?_) (fun x hx heq => ?_)
    . have hm := (cube_mem_iff x).mp hx
      simp only [delta, dotProduct, Fin.sum_univ_three]
      have h0 : c 0 * x 0 <= c 0 * cubeVerts i 0 := by
        dsimp only [c, cubeVerts]
        rcases (show cubeVertInt i 0 = 0 \/ cubeVertInt i 0 = 1 by
          dsimp only [cubeVertInt]; by_cases h : i.1 / 4 = 0 <;> simp [h]) with h | h <;>
          rw [h] <;> simp <;> linarith
      have h1 : c 1 * x 1 <= c 1 * cubeVerts i 1 := by
        dsimp only [c, cubeVerts]
        rcases (show cubeVertInt i 1 = 0 \/ cubeVertInt i 1 = 1 by
          dsimp only [cubeVertInt]; by_cases h : (i.1 / 2) % 2 = 0 <;> simp [h]) with h | h <;>
          rw [h] <;> simp <;> linarith
      have h2 : c 2 * x 2 <= c 2 * cubeVerts i 2 := by
        dsimp only [c, cubeVerts]
        rcases (show cubeVertInt i 2 = 0 \/ cubeVertInt i 2 = 1 by
          dsimp only [cubeVertInt]; by_cases h : i.1 % 2 = 0 <;> simp [h]) with h | h <;>
          rw [h] <;> simp <;> linarith
      linarith
    . have hm := (cube_mem_iff x).mp hx
      simp only [delta, dotProduct, Fin.sum_univ_three] at heq
      have h0le : c 0 * x 0 <= c 0 * cubeVerts i 0 := by
        dsimp only [c, cubeVerts]
        rcases (show cubeVertInt i 0 = 0 \/ cubeVertInt i 0 = 1 by
          dsimp only [cubeVertInt]; by_cases h : i.1 / 4 = 0 <;> simp [h]) with h | h <;>
          rw [h] <;> simp <;> linarith
      have h1le : c 1 * x 1 <= c 1 * cubeVerts i 1 := by
        dsimp only [c, cubeVerts]
        rcases (show cubeVertInt i 1 = 0 \/ cubeVertInt i 1 = 1 by
          dsimp only [cubeVertInt]; by_cases h : (i.1 / 2) % 2 = 0 <;> simp [h]) with h | h <;>
          rw [h] <;> simp <;> linarith
      have h2le : c 2 * x 2 <= c 2 * cubeVerts i 2 := by
        dsimp only [c, cubeVerts]
        rcases (show cubeVertInt i 2 = 0 \/ cubeVertInt i 2 = 1 by
          dsimp only [cubeVertInt]; by_cases h : i.1 % 2 = 0 <;> simp [h]) with h | h <;>
          rw [h] <;> simp <;> linarith
      have hc0 : c 0 * x 0 = c 0 * cubeVerts i 0 := by linarith
      have hc1 : c 1 * x 1 = c 1 * cubeVerts i 1 := by linarith
      have hc2 : c 2 * x 2 = c 2 * cubeVerts i 2 := by linarith
      have hne0 : Not (c 0 = 0) := by dsimp only [c]; split <;> norm_num
      have hne1 : Not (c 1 = 0) := by dsimp only [c]; split <;> norm_num
      have hne2 : Not (c 2 = 0) := by dsimp only [c]; split <;> norm_num
      exact funext (forall_fin3 _
        (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : c 0 * (x 0 - cubeVerts i 0) = 0)).resolve_left hne0))
        (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : c 1 * (x 1 - cubeVerts i 1) = 0)).resolve_left hne1))
        (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : c 2 * (x 2 - cubeVerts i 2) = 0)).resolve_left hne2)))
  let vSet : Finset (Fin 3 -> Rat) := Finset.univ.image cubeVerts
  have hsub_conv : Set.Subset cubeSys.poly (convexHull Rat (vSet : Set (Fin 3 -> Rat))) := by
    intro p hp
    have hm := (cube_mem_iff p).mp hp
    have hK := convex_convexHull Rat (vSet : Set (Fin 3 -> Rat))
    have hin : forall i : Fin 8,
        Membership.mem (convexHull Rat (vSet : Set (Fin 3 -> Rat))) (cubeVerts i) :=
      fun i => subset_convexHull Rat _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hz00 := mem_convexHull_two hK (hin 0) (hin 1)
      (a := 1 - p 2) (b := p 2) (by linarith [hm.2.2.2.2.2]) hm.2.2.2.2.1 (by ring)
    have hz01 := mem_convexHull_two hK (hin 2) (hin 3)
      (a := 1 - p 2) (b := p 2) (by linarith [hm.2.2.2.2.2]) hm.2.2.2.2.1 (by ring)
    have hz10 := mem_convexHull_two hK (hin 4) (hin 5)
      (a := 1 - p 2) (b := p 2) (by linarith [hm.2.2.2.2.2]) hm.2.2.2.2.1 (by ring)
    have hz11 := mem_convexHull_two hK (hin 6) (hin 7)
      (a := 1 - p 2) (b := p 2) (by linarith [hm.2.2.2.2.2]) hm.2.2.2.2.1 (by ring)
    have hy0 := mem_convexHull_two hK hz00 hz01
      (a := 1 - p 1) (b := p 1) (by linarith [hm.2.2.2.1]) hm.2.2.1 (by ring)
    have hy1 := mem_convexHull_two hK hz10 hz11
      (a := 1 - p 1) (b := p 1) (by linarith [hm.2.2.2.1]) hm.2.2.1 (by ring)
    have hx_all := mem_convexHull_two hK hy0 hy1
      (a := 1 - p 0) (b := p 0) (by linarith [hm.2.1]) hm.1 (by ring)
    have hcv : cubeVerts 0 = vec3 0 0 0 /\ cubeVerts 1 = vec3 0 0 1 /\ cubeVerts 2 = vec3 0 1 0 /\
        cubeVerts 3 = vec3 0 1 1 /\ cubeVerts 4 = vec3 1 0 0 /\ cubeVerts 5 = vec3 1 0 1 /\
        cubeVerts 6 = vec3 1 1 0 /\ cubeVerts 7 = vec3 1 1 1 := by
      refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_
        (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))))) <;>
        (ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;> norm_num [cubeVerts, cubeVertInt, vec3])
    have hpeq : p = HSMul.hSMul (1 - p 0) (HSMul.hSMul (1 - p 1)
        (HSMul.hSMul (1 - p 2) (cubeVerts 0) + HSMul.hSMul (p 2) (cubeVerts 1)) +
        HSMul.hSMul (p 1) (HSMul.hSMul (1 - p 2) (cubeVerts 2) + HSMul.hSMul (p 2) (cubeVerts 3))) +
        HSMul.hSMul (p 0) (HSMul.hSMul (1 - p 1)
        (HSMul.hSMul (1 - p 2) (cubeVerts 4) + HSMul.hSMul (p 2) (cubeVerts 5)) +
        HSMul.hSMul (p 1) (HSMul.hSMul (1 - p 2) (cubeVerts 6) + HSMul.hSMul (p 2) (cubeVerts 7))) := by
      ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;>
        (rw [hcv.1, hcv.2.1, hcv.2.2.1, hcv.2.2.2.1, hcv.2.2.2.2.1, hcv.2.2.2.2.2.1,
           hcv.2.2.2.2.2.2.1, hcv.2.2.2.2.2.2.2]; simp [vec3]; ring)
    rwa [<- hpeq] at hx_all
  have hv_iff : forall v : Fin 3 -> Rat,
      IsVertex cubeSys.poly v <-> Exists fun i : Fin 8 => v = cubeVerts i := by
    intro v; constructor
    . intro hv
      have hm := isVertex_mem_of_subset_convexHull (fun s hs => by
        cases Finset.mem_image.mp hs with | intro i hi => rw [<- hi.2]; exact hv_mem i)
        hsub_conv hv
      cases Finset.mem_image.mp hm with | intro i hi => exact Exists.intro i hi.2.symm
    . intro hex; cases hex with | intro i hi => rw [hi]; exact hv_is i
  have hinj : Function.Injective cubeVerts := by
    have hdec : forall i j : Fin 8,
        (cubeVertInt i 0 = cubeVertInt j 0 /\ cubeVertInt i 1 = cubeVertInt j 1 /\
         cubeVertInt i 2 = cubeVertInt j 2) -> i = j := by decide
    intro i j heq; apply hdec i j
    refine And.intro (Int.cast_inj.mp (congrFun heq 0 : (cubeVertInt i 0 : Rat) = _))
      (And.intro (Int.cast_inj.mp (congrFun heq 1 : (cubeVertInt i 1 : Rat) = _))
        (Int.cast_inj.mp (congrFun heq 2 : (cubeVertInt i 2 : Rat) = _)))
  let rowInt (x : Fin 3 -> Int) (k : Fin 6) : Int :=
    match k.1 with
    | 0 => -x 0
    | 1 => x 0
    | 2 => -x 1
    | 3 => x 1
    | 4 => -x 2
    | _ => x 2
  let dInt (k : Fin 6) : Int := if k.1 % 2 = 0 then 0 else 1
  have hrow_int : forall (i : Fin 8) (k : Fin 6),
      (cubeSys.B.mulVec (cubeVerts i)) k = (rowInt (cubeVertInt i) k : Rat) := by
    intro i k; have hr := cube_row_eval (cubeVerts i); revert k
    refine forall_fin6 _ ?_ ?_ ?_ ?_ ?_ ?_
    . rw [hr.1]; simp [cubeVerts, rowInt]
    . rw [hr.2.1]; simp [cubeVerts, rowInt]
    . rw [hr.2.2.1]; simp [cubeVerts, rowInt]
    . rw [hr.2.2.2.1]; simp [cubeVerts, rowInt]
    . rw [hr.2.2.2.2.1]; simp [cubeVerts, rowInt]
    . rw [hr.2.2.2.2.2]; simp [cubeVerts, rowInt]
  have hd_int : forall k : Fin 6, cubeSys.d k = (dInt k : Rat) :=
    forall_fin6 _ rfl rfl rfl rfl rfl rfl
  have htab_dec : forall (i : Fin 8) (k : Fin 6),
      rowInt (cubeVertInt i) k = dInt k <-> Membership.mem (cubeTable i) k := by decide
  have htable : forall i : Fin 8, tightRows cubeSys (cubeVerts i) = cubeTable i := by
    intro i; ext k; rw [mem_tightRows_iff, hrow_int i k, hd_int k, Int.cast_inj]
    exact htab_dec i k
  have hcard3 : forall i : Fin 8, (cubeTable i).card = 3 := by decide
  have hsimp : IsSimple cubeSys.poly := (isSimple_iff_tightRows_of_minDesc hmin).mpr (fun v hv => by
    cases (hv_iff v).mp hv with | intro i hi => rw [hi, htable i, hcard3 i, hdim])
  have htab := complementary_pairs_from_table cubeSys hmin cubeVerts hinj hv_iff cubeTable htable
  refine And.intro hmin (And.intro hdim (And.intro hmd.2.2 (And.intro hbnd (And.intro hsimp
    (And.intro hinj (And.intro hv_iff (And.intro htable ?_)))))))
  intro pairs hpairs
  have hres := htab.2 pairs hpairs
  have hcard4 : pairs.card = 4 := hres.2.1.trans cube_idx_card
  exact And.intro hcard4 (And.intro (by rw [hcard4]; exact Exists.intro 2 rfl)
    (hres.2.2.mpr cube_idx_disj))

/-- Observation 2.8 (`3`-cube, even): `[0, 1]^3` is a simple `3`-dimensional bounded rational
polytope with `6 = 2 * 3` facets, `8` vertices, and precisely `4` pairwise-disjoint unordered
complementary vertex pairs. -/
theorem obs2_8_cube_even :
    Exists fun P : Set (Fin 3 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ IsBounded P /\
      affDim P = 3 /\ IsSimple P /\
      (Exists fun fs : Finset (Set (Fin 3 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 2 * affDim P) /\
      (Exists fun vs : Finset (Fin 3 -> Rat) =>
        (forall v, Membership.mem vs v <-> IsVertex P v) /\ vs.card = 8) /\
      (forall pairs : Finset (Finset (Fin 3 -> Rat)),
        (forall s : Finset (Fin 3 -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary P u v) ->
        pairs.card = 4 /\ Even pairs.card /\
        forall s1 s2, Membership.mem pairs s1 -> Membership.mem pairs s2 ->
          Not (s1 = s2) -> Disjoint s1 s2) := by
  classical
  have hc := cube_props
  have hfs := facets_card_of_minDesc hc.1
  let vs : Finset (Fin 3 -> Rat) := Finset.univ.image cubeVerts
  have hvs_spec : forall v, Membership.mem vs v <-> IsVertex cubeSys.poly v := fun v => by
    simp only [vs, Finset.mem_image, Finset.mem_univ, true_and, hc.2.2.2.2.2.2.1]
    exact Iff.intro (fun hex => Exists.elim hex (fun i hi => Exists.intro i hi.symm))
      (fun hex => Exists.elim hex (fun i hi => Exists.intro i hi.symm))
  have hvs_card : vs.card = 8 := by
    dsimp only [vs]; rw [Finset.card_image_of_injective _ hc.2.2.2.2.2.1,
      Finset.card_univ, Fintype.card_fin]
  refine Exists.intro cubeSys.poly (And.intro cubeSys.isRationalPolyhedron
    (And.intro hc.2.2.1 (And.intro hc.2.2.2.1 (And.intro hc.2.1 (And.intro hc.2.2.2.2.1
      (And.intro (by cases hfs with | intro fs h => exact Exists.intro fs (And.intro h.1
        (by rw [h.2, hc.2.1])))
        (And.intro (Exists.intro vs (And.intro hvs_spec hvs_card))
          hc.2.2.2.2.2.2.2.2)))))))

/-- Minimal-description linear system for `[0, 2]^3 cap {x + y + z >= 1}` (truncated `3`-cube). -/
def truncCubeSys : LinSys 0 7 3 where
  A := 0
  b := 0
  B := Matrix.of (fun i =>
    match i.1 with
    | 0 => vec3 (-1) 0 0
    | 1 => vec3 1 0 0
    | 2 => vec3 0 (-1) 0
    | 3 => vec3 0 1 0
    | 4 => vec3 0 0 (-1)
    | 5 => vec3 0 0 1
    | _ => vec3 (-1) (-1) (-1))
  d := fun i => match i.1 with | 1 => 2 | 3 => 2 | 5 => 2 | 6 => -1 | _ => 0

/-- Integer coordinate representation of the `10` vertices of `truncCubeSys`. -/
def truncVertInt (i : Fin 10) (j : Fin 3) : Int :=
  match i.1, j.1 with
  | 0, 0 => 1 | 0, _ => 0
  | 1, 1 => 1 | 1, _ => 0
  | 2, 2 => 1 | 2, _ => 0
  | 3, 0 => 2 | 3, _ => 0
  | 4, 1 => 2 | 4, _ => 0
  | 5, 2 => 2 | 5, _ => 0
  | 6, 2 => 0 | 6, _ => 2
  | 7, 1 => 0 | 7, _ => 2
  | 8, 0 => 0 | 8, _ => 2
  | _, _ => 2

/-- The `10` vertices of `truncCubeSys`. -/
def truncVerts (i : Fin 10) : Fin 3 -> Rat := fun j => (truncVertInt i j : Rat)

/-- Tight facet-index table for the `10` vertices of `truncCubeSys`. -/
def truncTable (i : Fin 10) : Finset (Fin 7) :=
  match i.1 with
  | 0 => {2, 4, 6}
  | 1 => {0, 4, 6}
  | 2 => {0, 2, 6}
  | 3 => {1, 2, 4}
  | 4 => {0, 3, 4}
  | 5 => {0, 2, 5}
  | 6 => {1, 3, 4}
  | 7 => {1, 2, 5}
  | 8 => {0, 3, 5}
  | _ => {1, 3, 5}

private theorem trunc_row_eval (x : Fin 3 -> Rat) :
    (truncCubeSys.B.mulVec x) 0 = -x 0 /\ (truncCubeSys.B.mulVec x) 1 = x 0 /\
    (truncCubeSys.B.mulVec x) 2 = -x 1 /\ (truncCubeSys.B.mulVec x) 3 = x 1 /\
    (truncCubeSys.B.mulVec x) 4 = -x 2 /\ (truncCubeSys.B.mulVec x) 5 = x 2 /\
    (truncCubeSys.B.mulVec x) 6 = -(x 0 + x 1 + x 2) := by
  simp [truncCubeSys, Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3]
  ring

/-- Exact membership predicate for `truncCubeSys.poly`. -/
theorem trunc_mem_iff (x : Fin 3 -> Rat) :
    Membership.mem truncCubeSys.poly x <->
      0 <= x 0 /\ x 0 <= 2 /\ 0 <= x 1 /\ x 1 <= 2 /\ 0 <= x 2 /\ x 2 <= 2 /\
      1 <= x 0 + x 1 + x 2 := by
  have hr := trunc_row_eval x
  constructor
  . intro hx
    have h0 := hx.2 0; have h1 := hx.2 1; have h2 := hx.2 2; have h3 := hx.2 3
    have h4 := hx.2 4; have h5 := hx.2 5; have h6 := hx.2 6
    rw [hr.1] at h0; rw [hr.2.1] at h1; rw [hr.2.2.1] at h2; rw [hr.2.2.2.1] at h3
    rw [hr.2.2.2.2.1] at h4; rw [hr.2.2.2.2.2.1] at h5; rw [hr.2.2.2.2.2.2] at h6
    change -x 0 <= 0 at h0; change x 0 <= 2 at h1; change -x 1 <= 0 at h2; change x 1 <= 2 at h3
    change -x 2 <= 0 at h4; change x 2 <= 2 at h5; change -(x 0 + x 1 + x 2) <= -1 at h6
    exact And.intro (by linarith) (And.intro h1 (And.intro (by linarith)
      (And.intro h3 (And.intro (by linarith) (And.intro h5 (by linarith))))))
  . intro hm
    refine And.intro (Subsingleton.elim _ _) (forall_fin7 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    . rw [hr.1]; change -x 0 <= 0; linarith [hm.1]
    . rw [hr.2.1]; exact hm.2.1
    . rw [hr.2.2.1]; change -x 1 <= 0; linarith [hm.2.2.1]
    . rw [hr.2.2.2.1]; exact hm.2.2.2.1
    . rw [hr.2.2.2.2.1]; change -x 2 <= 0; linarith [hm.2.2.2.2.1]
    . rw [hr.2.2.2.2.2.1]; exact hm.2.2.2.2.2.1
    . rw [hr.2.2.2.2.2.2]; change -(x 0 + x 1 + x 2) <= -1; linarith [hm.2.2.2.2.2.2]

private theorem trunc_mulVec_eval (x : Fin 3 -> Rat) (k : Fin 7) :
    (truncCubeSys.B.mulVec x) k =
      match k.1 with
      | 0 => -x 0 | 1 => x 0 | 2 => -x 1 | 3 => x 1 | 4 => -x 2 | 5 => x 2 | _ => -(x 0 + x 1 + x 2) := by
  have hr := trunc_row_eval x
  revert k
  exact forall_fin7 _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2

private def truncW (i : Fin 7) : Fin 3 -> Rat :=
  match i.1 with
  | 0 => vec3 0 1 1
  | 1 => vec3 2 1 1
  | 2 => vec3 1 0 1
  | 3 => vec3 1 2 1
  | 4 => vec3 1 1 0
  | 5 => vec3 1 1 2
  | _ => vec3 (1 / 3) (1 / 3) (1 / 3)

private theorem trunc_hmd :
    IsMinimalDesc truncCubeSys.poly truncCubeSys /\ affDim truncCubeSys.poly = 3 /\
      truncCubeSys.poly.Nonempty := by
  refine isMinimalDesc_zeroEq_of_strict_witnesses truncCubeSys (vec3 1 1 1) ?_ truncW ?_ ?_
  . simp only [trunc_mulVec_eval]
    refine forall_fin7 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [vec3, truncCubeSys]
  . simp only [trunc_mulVec_eval]
    refine forall_fin7 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [truncW, vec3, truncCubeSys]
  . simp only [trunc_mulVec_eval]
    refine forall_fin7 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin7 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (intro h; first | exact False.elim (h rfl) | norm_num [truncW, vec3, truncCubeSys])

private theorem trunc_hv_mem : forall i : Fin 10, Membership.mem truncCubeSys.poly (truncVerts i) := by
  refine forall_fin10 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    exact (trunc_mem_iff _).mpr (by norm_num [truncVerts, truncVertInt])

private theorem trunc_vmax (i : Fin 10) (c0 c1 c2 rhs a0 a1 a2 : Rat)
    (hpt : truncVerts i 0 = a0 /\ truncVerts i 1 = a1 /\ truncVerts i 2 = a2)
    (hval : c0 * a0 + c1 * a1 + c2 * a2 = rhs)
    (hle : forall x0 x1 x2 : Rat,
      0 <= x0 -> x0 <= 2 -> 0 <= x1 -> x1 <= 2 -> 0 <= x2 -> x2 <= 2 -> 1 <= x0 + x1 + x2 ->
      c0 * x0 + c1 * x1 + c2 * x2 <= rhs)
    (heq : forall x0 x1 x2 : Rat,
      0 <= x0 -> x0 <= 2 -> 0 <= x1 -> x1 <= 2 -> 0 <= x2 -> x2 <= 2 -> 1 <= x0 + x1 + x2 ->
      c0 * x0 + c1 * x1 + c2 * x2 = rhs -> x0 = a0 /\ x1 = a1 /\ x2 = a2) :
    IsVertex truncCubeSys.poly (truncVerts i) :=
  isVertex_of_linear_max (trunc_hv_mem i) (vec3 c0 c1 c2) rhs
    (by simpa [dotProduct, Fin.sum_univ_three, vec3, hpt.1, hpt.2.1, hpt.2.2] using hval)
    (fun x hx => by
      have hm := (trunc_mem_iff x).mp hx
      simpa [dotProduct, Fin.sum_univ_three, vec3] using
        hle (x 0) (x 1) (x 2) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2)
    (fun x hx heq' => by
      have hm := (trunc_mem_iff x).mp hx
      simp [dotProduct, Fin.sum_univ_three, vec3] at heq'
      have hxyz := heq (x 0) (x 1) (x 2)
        hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2.1 hm.2.2.2.2.2.1 hm.2.2.2.2.2.2 heq'
      exact funext (forall_fin3 _ (hxyz.1.trans hpt.1.symm)
        (hxyz.2.1.trans hpt.2.1.symm) (hxyz.2.2.trans hpt.2.2.symm)))

private theorem trunc_hv_is : forall i : Fin 10, IsVertex truncCubeSys.poly (truncVerts i) := by
  refine forall_fin10 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  . exact trunc_vmax 0 (-1) (-2) (-2) (-1) 1 0 0 (by norm_num [truncVerts, truncVertInt]) (by norm_num)
      (by intros; linarith) (by intros; exact And.intro (by linarith) (And.intro (by linarith) (by linarith)))
  . exact trunc_vmax 1 (-2) (-1) (-2) (-1) 0 1 0 (by norm_num [truncVerts, truncVertInt]) (by norm_num)
      (by intros; linarith) (by intros; exact And.intro (by linarith) (And.intro (by linarith) (by linarith)))
  . exact trunc_vmax 2 (-2) (-2) (-1) (-1) 0 0 1 (by norm_num [truncVerts, truncVertInt]) (by norm_num)
      (by intros; linarith) (by intros; exact And.intro (by linarith) (And.intro (by linarith) (by linarith)))
  . exact trunc_vmax 3 1 (-1) (-1) 2 2 0 0 (by norm_num [truncVerts, truncVertInt]) (by norm_num)
      (by intros; linarith) (by intros; exact And.intro (by linarith) (And.intro (by linarith) (by linarith)))
  . exact trunc_vmax 4 (-1) 1 (-1) 2 0 2 0 (by norm_num [truncVerts, truncVertInt]) (by norm_num)
      (by intros; linarith) (by intros; exact And.intro (by linarith) (And.intro (by linarith) (by linarith)))
  . exact trunc_vmax 5 (-1) (-1) 1 2 0 0 2 (by norm_num [truncVerts, truncVertInt]) (by norm_num)
      (by intros; linarith) (by intros; exact And.intro (by linarith) (And.intro (by linarith) (by linarith)))
  . exact trunc_vmax 6 1 1 (-1) 4 2 2 0 (by norm_num [truncVerts, truncVertInt]) (by norm_num)
      (by intros; linarith) (by intros; exact And.intro (by linarith) (And.intro (by linarith) (by linarith)))
  . exact trunc_vmax 7 1 (-1) 1 4 2 0 2 (by norm_num [truncVerts, truncVertInt]) (by norm_num)
      (by intros; linarith) (by intros; exact And.intro (by linarith) (And.intro (by linarith) (by linarith)))
  . exact trunc_vmax 8 (-1) 1 1 4 0 2 2 (by norm_num [truncVerts, truncVertInt]) (by norm_num)
      (by intros; linarith) (by intros; exact And.intro (by linarith) (And.intro (by linarith) (by linarith)))
  . exact trunc_vmax 9 1 1 1 6 2 2 2 (by norm_num [truncVerts, truncVertInt]) (by norm_num)
      (by intros; linarith) (by intros; exact And.intro (by linarith) (And.intro (by linarith) (by linarith)))

private theorem trunc_sub_conv :
    Set.Subset truncCubeSys.poly
      (convexHull Rat ((Finset.univ.image truncVerts : Finset (Fin 3 -> Rat)) : Set (Fin 3 -> Rat))) := by
  classical
  let vSet : Finset (Fin 3 -> Rat) := Finset.univ.image truncVerts
  intro p hp
  have hm := (trunc_mem_iff p).mp hp
  have hK := convex_convexHull Rat (vSet : Set (Fin 3 -> Rat))
  have hin : forall i : Fin 10,
      Membership.mem (convexHull Rat (vSet : Set (Fin 3 -> Rat))) (truncVerts i) :=
    fun i => subset_convexHull Rat _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  change Membership.mem (convexHull Rat (vSet : Set (Fin 3 -> Rat))) p
  have hsub : Membership.mem (convexHull Rat (vSet : Set (Fin 3 -> Rat))) p := by
    let s := p 0 + p 1 + p 2
    have hv3 : truncVerts 3 = vec3 2 0 0 := by
      ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;> norm_num [truncVerts, truncVertInt, vec3]
    have hv4 : truncVerts 4 = vec3 0 2 0 := by
      ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;> norm_num [truncVerts, truncVertInt, vec3]
    have hv5 : truncVerts 5 = vec3 0 0 2 := by
      ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;> norm_num [truncVerts, truncVertInt, vec3]
    have hv6 : truncVerts 6 = vec3 2 2 0 := by
      ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;> norm_num [truncVerts, truncVertInt, vec3]
    have hv7 : truncVerts 7 = vec3 2 0 2 := by
      ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;> norm_num [truncVerts, truncVertInt, vec3]
    have hv8 : truncVerts 8 = vec3 0 2 2 := by
      ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;> norm_num [truncVerts, truncVertInt, vec3]
    have hv9 : truncVerts 9 = vec3 2 2 2 := by
      ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;> norm_num [truncVerts, truncVertInt, vec3]
    rcases le_or_gt s 2 with hs2 | hs2
    . have hs_pos : 0 < s := by dsimp [s]; linarith
      let a0 := (2 - s) * (p 0 / s)
      let a1 := (2 - s) * (p 1 / s)
      let a2 := (2 - s) * (p 2 / s)
      let b0 := (s - 1) * (p 0 / s)
      let b1 := (s - 1) * (p 1 / s)
      let b2 := (s - 1) * (p 2 / s)
      have hsne : Not (p 0 + p 1 + p 2 = 0) := ne_of_gt hs_pos
      have hcomb : p = HSMul.hSMul a0 (truncVerts 0) + HSMul.hSMul a1 (truncVerts 1) +
          HSMul.hSMul a2 (truncVerts 2) +
          (HSMul.hSMul b0 (truncVerts 3) + HSMul.hSMul b1 (truncVerts 4) +
            HSMul.hSMul b2 (truncVerts 5)) := by
        ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;>
          (simp [a0, a1, a2, b0, b1, b2, s, truncVerts, truncVertInt]; field_simp [hsne]; ring)
      rw [hcomb]
      exact mem_convexHull_six hK (hin 0) (hin 1) (hin 2) (hin 3) (hin 4) (hin 5)
        (mul_nonneg (by linarith) (div_nonneg hm.1 (le_of_lt hs_pos)))
        (mul_nonneg (by linarith) (div_nonneg hm.2.2.1 (le_of_lt hs_pos)))
        (mul_nonneg (by linarith) (div_nonneg hm.2.2.2.2.1 (le_of_lt hs_pos)))
        (mul_nonneg (by dsimp [s]; linarith) (div_nonneg hm.1 (le_of_lt hs_pos)))
        (mul_nonneg (by dsimp [s]; linarith) (div_nonneg hm.2.2.1 (le_of_lt hs_pos)))
        (mul_nonneg (by dsimp [s]; linarith) (div_nonneg hm.2.2.2.2.1 (le_of_lt hs_pos)))
        (by dsimp only [a0, a1, a2, b0, b1, b2, s]; field_simp [hsne]; ring)
    . rcases le_or_gt s 4 with hs4 | hs4
      . let a := p 0 / 2
        let b := p 1 / 2
        let c := p 2 / 2
        have ha0 : 0 <= a := by dsimp [a]; linarith
        have ha1 : a <= 1 := by dsimp [a]; linarith
        have hb0 : 0 <= b := by dsimp [b]; linarith
        have hb1 : b <= 1 := by dsimp [b]; linarith
        have hc0 : 0 <= c := by dsimp [c]; linarith
        have hc1 : c <= 1 := by dsimp [c]; linarith
        have habc_lo : 1 <= a + b + c := by dsimp [a, b, c, s] at *; linarith
        have habc_hi : a + b + c <= 2 := by dsimp [a, b, c, s] at *; linarith
        rcases le_or_gt (b + c) 1 with hbc | hbc
        . let wg := min b (a + b + c - 1)
          let wh := (a + b + c - 1) - wg
          let wd := 1 - b - c
          let we := b - wg
          let wf := c - wh
          have hwg0 : 0 <= wg := le_min hb0 (by linarith)
          have hwg_b : wg <= b := min_le_left _ _
          have hwg_t : wg <= a + b + c - 1 := min_le_right _ _
          have hwh_c : wh <= c := by
            rcases le_total b (a + b + c - 1) with hle | hle
            . dsimp only [wh, wg]; rw [min_eq_left hle]; linarith
            . dsimp only [wh, wg]; rw [min_eq_right hle]; linarith
          have hcomb : p = HSMul.hSMul wd (truncVerts 3) + HSMul.hSMul we (truncVerts 4) +
              HSMul.hSMul wf (truncVerts 5) +
              (HSMul.hSMul wg (truncVerts 6) + HSMul.hSMul wh (truncVerts 7) +
                HSMul.hSMul 0 (truncVerts 8)) := by
            ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;>
              (simp [hv3, hv4, hv5, hv6, hv7, hv8, vec3]; dsimp only [wd, we, wf, wh, a, b, c]; ring)
          rw [hcomb]
          exact mem_convexHull_six hK (hin 3) (hin 4) (hin 5) (hin 6) (hin 7) (hin 8)
            (by dsimp [wd]; linarith) (by dsimp [we]; linarith) (by dsimp [wf]; linarith)
            hwg0 (by dsimp [wh]; linarith) le_rfl
            (by dsimp only [wd, we, wf, wh]; ring)
        . let wk := b + c - 1
          let we := min (1 - c) (2 - a - b - c)
          let wf := (2 - a - b - c) - we
          let wg := (1 - c) - we
          let wh := (1 - b) - wf
          have hwe0 : 0 <= we := le_min (by linarith) (by linarith)
          have hwe_c : we <= 1 - c := min_le_left _ _
          have hwe_s : we <= 2 - a - b - c := min_le_right _ _
          have hwf_b : wf <= 1 - b := by
            rcases le_total (1 - c) (2 - a - b - c) with hle | hle
            . dsimp only [wf, we]; rw [min_eq_left hle]; linarith
            . dsimp only [wf, we]; rw [min_eq_right hle]; linarith
          have hcomb : p = HSMul.hSMul 0 (truncVerts 3) + HSMul.hSMul we (truncVerts 4) +
              HSMul.hSMul wf (truncVerts 5) +
              (HSMul.hSMul wg (truncVerts 6) + HSMul.hSMul wh (truncVerts 7) +
                HSMul.hSMul wk (truncVerts 8)) := by
            ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;>
              (simp [hv3, hv4, hv5, hv6, hv7, hv8, vec3]; dsimp only [wf, wg, wh, wk, a, b, c]; ring)
          rw [hcomb]
          exact mem_convexHull_six hK (hin 3) (hin 4) (hin 5) (hin 6) (hin 7) (hin 8)
            le_rfl hwe0 (by dsimp [wf]; linarith) (by dsimp [wg]; linarith)
            (by dsimp [wh]; linarith) (by dsimp [wk]; linarith)
            (by dsimp only [wf, wg, wh, wk]; ring)
      . let a8 := 1 - p 0 / 2
        let a7 := 1 - p 1 / 2
        let a6 := 1 - p 2 / 2
        let a9 := s / 2 - 2
        have hcomb : p = HSMul.hSMul a8 (truncVerts 8) + HSMul.hSMul a7 (truncVerts 7) +
            HSMul.hSMul a6 (truncVerts 6) + HSMul.hSMul a9 (truncVerts 9) := by
          ext j; revert j; refine forall_fin3 _ ?_ ?_ ?_ <;>
            (simp [hv6, hv7, hv8, hv9, vec3]; dsimp only [a8, a7, a6, a9, s]; ring)
        rw [hcomb]
        exact mem_convexHull_four hK (hin 8) (hin 7) (hin 6) (hin 9)
          (by dsimp [a8]; linarith) (by dsimp [a7]; linarith) (by dsimp [a6]; linarith)
          (by dsimp [a9, s]; linarith) (by dsimp [a8, a7, a6, a9, s]; ring)
  exact hsub

private def truncRowInt (x : Fin 3 -> Int) (k : Fin 7) : Int :=
  match k.1 with
  | 0 => -x 0 | 1 => x 0 | 2 => -x 1 | 3 => x 1 | 4 => -x 2 | 5 => x 2 | _ => -(x 0 + x 1 + x 2)

private def truncDInt (k : Fin 7) : Int := match k.1 with | 1 => 2 | 3 => 2 | 5 => 2 | 6 => -1 | _ => 0

private theorem trunc_inj_dec : forall i j : Fin 10,
    (truncVertInt i 0 = truncVertInt j 0 /\ truncVertInt i 1 = truncVertInt j 1 /\
     truncVertInt i 2 = truncVertInt j 2) -> i = j := by decide

private theorem trunc_tab_dec : forall (i : Fin 10) (k : Fin 7),
    truncRowInt (truncVertInt i) k = truncDInt k <-> Membership.mem (truncTable i) k := by decide

private theorem trunc_card3 : forall i : Fin 10, (truncTable i).card = 3 := by decide

private theorem trunc_idx_card : ((Finset.univ : Finset (Prod (Fin 10) (Fin 10))).filter
    (fun p => p.1 < p.2 /\ Disjoint (truncTable p.1) (truncTable p.2))).card = 9 := by decide

/-- Observation 2.8 (truncated `3`-cube, odd): `[0, 2]^3 cap {x + y + z >= 1}` is a simple
`3`-dimensional bounded rational polytope with `7` facets, `10` vertices, and `9` unordered
complementary vertex pairs (odd and NOT pairwise disjoint). -/
theorem obs2_8_truncated_cube_odd :
    Exists fun P : Set (Fin 3 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ IsBounded P /\
      1 < affDim P /\ IsSimple P /\
      (Exists fun fs : Finset (Set (Fin 3 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 7) /\
      (Exists fun vs : Finset (Fin 3 -> Rat) =>
        (forall v, Membership.mem vs v <-> IsVertex P v) /\ vs.card = 10) /\
      (forall pairs : Finset (Finset (Fin 3 -> Rat)),
        (forall s : Finset (Fin 3 -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary P u v) ->
        pairs.card = 9 /\ Not (Even pairs.card)) /\
      Not (forall s1 s2 : Finset (Fin 3 -> Rat),
        (s1.card = 2 /\ Exists fun u => Exists fun v =>
          Not (u = v) /\ s1 = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary P u v) ->
        (s2.card = 2 /\ Exists fun u => Exists fun v =>
          Not (u = v) /\ s2 = ({u, v} : Finset (Fin 3 -> Rat)) /\ Complementary P u v) ->
        Not (s1 = s2) -> Disjoint s1 s2) := by
  classical
  have hmd := trunc_hmd
  have hmin := hmd.1
  have hdim : affDim truncCubeSys.poly = 3 := hmd.2.1
  have hbnd : IsBounded truncCubeSys.poly := Exists.intro 2 (fun x hx => by
    have hm := (trunc_mem_iff x).mp hx
    exact forall_fin3 _
      (abs_le.mpr (And.intro (by linarith) hm.2.1))
      (abs_le.mpr (And.intro (by linarith) hm.2.2.2.1))
      (abs_le.mpr (And.intro (by linarith) hm.2.2.2.2.2.1)))
  have hv_iff : forall v : Fin 3 -> Rat,
      IsVertex truncCubeSys.poly v <-> Exists fun i : Fin 10 => v = truncVerts i := by
    intro v; constructor
    . intro hv
      have hm := isVertex_mem_of_subset_convexHull (fun s hs => by
        cases Finset.mem_image.mp hs with | intro i hi => rw [<- hi.2]; exact trunc_hv_mem i)
        trunc_sub_conv hv
      cases Finset.mem_image.mp hm with | intro i hi => exact Exists.intro i hi.2.symm
    . intro hex; cases hex with | intro i hi => rw [hi]; exact trunc_hv_is i
  have hinj : Function.Injective truncVerts := by
    intro i j heq; apply trunc_inj_dec i j
    exact And.intro (Int.cast_inj.mp (congrFun heq 0 : (truncVertInt i 0 : Rat) = _))
      (And.intro (Int.cast_inj.mp (congrFun heq 1 : (truncVertInt i 1 : Rat) = _))
        (Int.cast_inj.mp (congrFun heq 2 : (truncVertInt i 2 : Rat) = _)))
  have hrow_int : forall (i : Fin 10) (k : Fin 7),
      (truncCubeSys.B.mulVec (truncVerts i)) k = (truncRowInt (truncVertInt i) k : Rat) := by
    intro i k; have hr := trunc_row_eval (truncVerts i); revert k
    refine forall_fin7 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2,
        truncVerts, truncRowInt]
  have hd_int : forall k : Fin 7, truncCubeSys.d k = (truncDInt k : Rat) :=
    forall_fin7 _ rfl rfl rfl rfl rfl rfl rfl
  have htable : forall i : Fin 10, tightRows truncCubeSys (truncVerts i) = truncTable i := by
    intro i; ext k; rw [mem_tightRows_iff, hrow_int i k, hd_int k, Int.cast_inj]
    exact trunc_tab_dec i k
  have hsimp : IsSimple truncCubeSys.poly := (isSimple_iff_tightRows_of_minDesc hmin).mpr (fun v hv => by
    cases (hv_iff v).mp hv with | intro i hi => rw [hi, htable i, trunc_card3 i, hdim])
  have htab := complementary_pairs_from_table truncCubeSys hmin truncVerts hinj hv_iff
    truncTable htable
  have hfs := facets_card_of_minDesc hmin
  let vs : Finset (Fin 3 -> Rat) := Finset.univ.image truncVerts
  have hvs_spec : forall v, Membership.mem vs v <-> IsVertex truncCubeSys.poly v := fun v => by
    simp only [vs, Finset.mem_image, Finset.mem_univ, true_and, hv_iff]
    exact Iff.intro (fun hex => Exists.elim hex (fun i hi => Exists.intro i hi.symm))
      (fun hex => Exists.elim hex (fun i hi => Exists.intro i hi.symm))
  have hvs_card : vs.card = 10 := by
    dsimp only [vs]; rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine Exists.intro truncCubeSys.poly (And.intro truncCubeSys.isRationalPolyhedron
    (And.intro hmd.2.2 (And.intro hbnd (And.intro (by rw [hdim]; omega) (And.intro hsimp
      (And.intro hfs (And.intro (Exists.intro vs (And.intro hvs_spec hvs_card))
        (And.intro ?_ ?_))))))))
  . intro pairs hpairs
    have hcard9 : pairs.card = 9 := (htab.2 pairs hpairs).2.1.trans trunc_idx_card
    exact And.intro hcard9 (fun hev => by rw [hcard9] at hev; cases hev with | intro m hm => omega)
  . intro hdisj
    have hc09 : Complementary truncCubeSys.poly (truncVerts 0) (truncVerts 9) :=
      (htab.1 0 9).mpr (by decide)
    have hc19 : Complementary truncCubeSys.poly (truncVerts 1) (truncVerts 9) :=
      (htab.1 1 9).mpr (by decide)
    have hne09 : Not (truncVerts 0 = truncVerts 9) := fun h => by
      have h09 : (0 : Fin 10) = 9 := hinj h; omega
    have hne19 : Not (truncVerts 1 = truncVerts 9) := fun h => by
      have h19 : (1 : Fin 10) = 9 := hinj h; omega
    have hs_ne : Not (({truncVerts 0, truncVerts 9} : Finset (Fin 3 -> Rat)) =
        {truncVerts 1, truncVerts 9}) := fun heq => by
      have hm : Membership.mem ({truncVerts 1, truncVerts 9} : Finset (Fin 3 -> Rat))
          (truncVerts 0) := by rw [<- heq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hm with h01 | h09'
      . exact absurd (hinj h01) (by decide)
      . exact hne09 (Finset.mem_singleton.mp h09')
    have hd := hdisj {truncVerts 0, truncVerts 9} {truncVerts 1, truncVerts 9}
      (And.intro (Finset.card_pair hne09)
        (Exists.intro (truncVerts 0) (Exists.intro (truncVerts 9) (And.intro hne09 (And.intro rfl hc09)))))
      (And.intro (Finset.card_pair hne19)
        (Exists.intro (truncVerts 1) (Exists.intro (truncVerts 9) (And.intro hne19 (And.intro rfl hc19)))))
      hs_ne
    exact Finset.disjoint_left.mp hd
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
      (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))

/-- Minimal-description system for the `2`-dimensional pentagon `{0 <= x <= 2, 0 <= y <= 2, x + y <= 3}`. -/
def pentSys : LinSys 0 5 2 where
  A := 0
  b := 0
  B := Matrix.of (fun i =>
    match i.1 with
    | 0 => vec2 (-1) 0
    | 1 => vec2 0 (-1)
    | 2 => vec2 1 0
    | 3 => vec2 0 1
    | _ => vec2 1 1)
  d := fun i => match i.1 with | 2 => 2 | 3 => 2 | 4 => 3 | _ => 0

/-- Integer coordinate representation of the `5` vertices of `pentSys`. -/
def pentVertInt (i : Fin 5) (j : Fin 2) : Int :=
  match i.1, j.1 with
  | 0, _ => 0
  | 1, 0 => 2 | 1, _ => 0
  | 2, 0 => 2 | 2, _ => 1
  | 3, 0 => 1 | 3, _ => 2
  | 4, 0 => 0 | _, _ => 2

/-- The `5` vertices of `pentSys`. -/
def pentVerts (i : Fin 5) : Fin 2 -> Rat := fun j => (pentVertInt i j : Rat)

/-- Tight facet-index table for the `5` vertices of `pentSys`. -/
def pentTable (i : Fin 5) : Finset (Fin 5) :=
  match i.1 with
  | 0 => {0, 1}
  | 1 => {1, 2}
  | 2 => {2, 4}
  | 3 => {3, 4}
  | _ => {0, 3}

private theorem pent_row_eval (x : Fin 2 -> Rat) :
    (pentSys.B.mulVec x) 0 = -x 0 /\ (pentSys.B.mulVec x) 1 = -x 1 /\
    (pentSys.B.mulVec x) 2 = x 0 /\ (pentSys.B.mulVec x) 3 = x 1 /\
    (pentSys.B.mulVec x) 4 = x 0 + x 1 := by
  simp [pentSys, Matrix.mulVec, dotProduct, Fin.sum_univ_two, vec2]

/-- Exact membership predicate for `pentSys.poly`. -/
theorem pent_mem_iff (x : Fin 2 -> Rat) :
    Membership.mem pentSys.poly x <->
      0 <= x 0 /\ x 0 <= 2 /\ 0 <= x 1 /\ x 1 <= 2 /\ x 0 + x 1 <= 3 := by
  have hr := pent_row_eval x
  constructor
  . intro hx
    have h0 := hx.2 0; have h1 := hx.2 1; have h2 := hx.2 2
    have h3 := hx.2 3; have h4 := hx.2 4
    rw [hr.1] at h0; rw [hr.2.1] at h1; rw [hr.2.2.1] at h2
    rw [hr.2.2.2.1] at h3; rw [hr.2.2.2.2] at h4
    change -x 0 <= 0 at h0; change -x 1 <= 0 at h1; change x 0 <= 2 at h2
    change x 1 <= 2 at h3; change x 0 + x 1 <= 3 at h4
    exact And.intro (by linarith) (And.intro h2 (And.intro (by linarith) (And.intro h3 h4)))
  . intro hm
    refine And.intro (Subsingleton.elim _ _) (forall_fin5 _ ?_ ?_ ?_ ?_ ?_)
    . rw [hr.1]; change -x 0 <= 0; linarith [hm.1]
    . rw [hr.2.1]; change -x 1 <= 0; linarith [hm.2.2.1]
    . rw [hr.2.2.1]; exact hm.2.1
    . rw [hr.2.2.2.1]; exact hm.2.2.2.1
    . rw [hr.2.2.2.2]; exact hm.2.2.2.2

private theorem pent_mulVec_eval (x : Fin 2 -> Rat) (k : Fin 5) :
    (pentSys.B.mulVec x) k =
      match k.1 with | 0 => -x 0 | 1 => -x 1 | 2 => x 0 | 3 => x 1 | _ => x 0 + x 1 := by
  have hr := pent_row_eval x
  revert k; exact forall_fin5 _ hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2

private def pentW (i : Fin 5) : Fin 2 -> Rat :=
  match i.1 with
  | 0 => vec2 0 1
  | 1 => vec2 1 0
  | 2 => vec2 2 (1 / 2)
  | 3 => vec2 (1 / 2) 2
  | _ => vec2 (3 / 2) (3 / 2)

private theorem pent_hmd :
    IsMinimalDesc pentSys.poly pentSys /\ affDim pentSys.poly = 2 /\ pentSys.poly.Nonempty := by
  refine isMinimalDesc_zeroEq_of_strict_witnesses pentSys (vec2 1 1) ?_ pentW ?_ ?_
  . simp only [pent_mulVec_eval]
    refine forall_fin5 _ ?_ ?_ ?_ ?_ ?_ <;> norm_num [vec2, pentSys]
  . simp only [pent_mulVec_eval]
    refine forall_fin5 _ ?_ ?_ ?_ ?_ ?_ <;> norm_num [pentW, vec2, pentSys]
  . simp only [pent_mulVec_eval]
    refine forall_fin5 _ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin5 _ ?_ ?_ ?_ ?_ ?_ <;>
      (intro h; first | exact False.elim (h rfl) | norm_num [pentW, vec2, pentSys])

private def pentRowInt (x : Fin 2 -> Int) (k : Fin 5) : Int :=
  match k.1 with | 0 => -x 0 | 1 => -x 1 | 2 => x 0 | 3 => x 1 | _ => x 0 + x 1

private def pentDInt (k : Fin 5) : Int := match k.1 with | 2 => 2 | 3 => 2 | 4 => 3 | _ => 0

private theorem pent_inj_dec : forall i j : Fin 5,
    (pentVertInt i 0 = pentVertInt j 0 /\ pentVertInt i 1 = pentVertInt j 1) -> i = j := by decide

private theorem pent_tab_dec : forall (i : Fin 5) (k : Fin 5),
    pentRowInt (pentVertInt i) k = pentDInt k <-> Membership.mem (pentTable i) k := by decide

private theorem pent_card2 : forall i : Fin 5, (pentTable i).card = 2 := by decide

private theorem pent_idx_card : ((Finset.univ : Finset (Prod (Fin 5) (Fin 5))).filter
    (fun p => p.1 < p.2 /\ Disjoint (pentTable p.1) (pentTable p.2))).card = 5 := by decide

/-- Boundary `[Burton12-E3]`: on the `2`-dimensional simple pentagon (`5` facets, `5` odd
complementary pairs), adjacent edges form Type-B nodes in `Gamma(P)` without self-arc collapse,
and `k = 0` Type-A-to-Type-A arcs share a vertex, proving Theorem 2.1's `k >= 1` Type-B path
construction is essential. -/
theorem burton12_e3_pentagon_d2_guard :
    Exists fun P : Set (Fin 2 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ IsBounded P /\
      affDim P = 2 /\ IsSimple P /\
      (Exists fun fs : Finset (Set (Fin 2 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 5) /\
      (forall pairs : Finset (Finset (Fin 2 -> Rat)),
        (forall s : Finset (Fin 2 -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 2 -> Rat)) /\ Complementary P u v) ->
        pairs.card = 5 /\ Not (Even pairs.card)) /\
      (Exists fun Q : Polytope 2 => Q.sys.poly = P /\
        Exists fun hd : 1 < affDim Q.sys.poly => Exists fun hsimp : IsSimple Q.sys.poly =>
          let G := simplePolytopeIncidence Q hd hsimp
          Exists fun u0 : G.Node => Exists fun u1 : G.Node =>
            Exists fun u2 : G.Node => Exists fun u3 : G.Node =>
              G.adj u0 u1 /\
              (Exists fun nuB : GammaNode G => nuB.isTypeB /\ nuB.1 = ({u0, u1} : Finset G.Node) /\
                Exists fun mu1 : GammaNode G => Exists fun mu2 : GammaNode G =>
                  Not (mu1 = mu2) /\ GammaAdj G nuB mu1 /\ GammaAdj G nuB mu2) /\
              (Exists fun nuA1 : GammaNode G => Exists fun nuA2 : GammaNode G =>
                nuA1.isTypeA /\ nuA2.isTypeA /\
                nuA1.1 = ({u0, u2} : Finset G.Node) /\ nuA2.1 = ({u0, u3} : Finset G.Node) /\
                GammaAdj G nuA1 nuA2 /\ Not (Disjoint nuA1.1 nuA2.1))) := by
  classical
  have hmd := pent_hmd
  have hmin := hmd.1
  have hdim : affDim pentSys.poly = 2 := hmd.2.1
  have hbnd : IsBounded pentSys.poly := Exists.intro 2 (fun x hx => by
    have hm := (pent_mem_iff x).mp hx
    exact forall_fin2 _
      (abs_le.mpr (And.intro (by linarith) hm.2.1))
      (abs_le.mpr (And.intro (by linarith) hm.2.2.2.1)))
  have hv_mem : forall i : Fin 5, Membership.mem pentSys.poly (pentVerts i) := by
    refine forall_fin5 _ ?_ ?_ ?_ ?_ ?_ <;> exact (pent_mem_iff _).mpr (by norm_num [pentVerts, pentVertInt])
  have hv_is : forall i : Fin 5, IsVertex pentSys.poly (pentVerts i) := by
    refine forall_fin5 _ ?_ ?_ ?_ ?_ ?_
    . exact isVertex_of_linear_max (hv_mem 0) (vec2 (-1) (-1)) 0
        (by norm_num [pentVerts, pentVertInt, vec2, dotProduct, Fin.sum_univ_two])
        (fun x hx => by have hm := (pent_mem_iff x).mp hx; simp [vec2, dotProduct, Fin.sum_univ_two]; linarith)
        (fun x hx heq => by
          have hm := (pent_mem_iff x).mp hx; simp [vec2, dotProduct, Fin.sum_univ_two] at heq
          exact funext (forall_fin2 _ (by change x 0 = 0; linarith) (by change x 1 = 0; linarith)))
    . exact isVertex_of_linear_max (hv_mem 1) (vec2 1 (-1)) 2
        (by norm_num [pentVerts, pentVertInt, vec2, dotProduct, Fin.sum_univ_two])
        (fun x hx => by have hm := (pent_mem_iff x).mp hx; simp [vec2, dotProduct, Fin.sum_univ_two]; linarith)
        (fun x hx heq => by
          have hm := (pent_mem_iff x).mp hx; simp [vec2, dotProduct, Fin.sum_univ_two] at heq
          exact funext (forall_fin2 _ (by change x 0 = 2; linarith) (by change x 1 = 0; linarith)))
    . exact isVertex_of_linear_max (hv_mem 2) (vec2 2 1) 5
        (by norm_num [pentVerts, pentVertInt, vec2, dotProduct, Fin.sum_univ_two])
        (fun x hx => by have hm := (pent_mem_iff x).mp hx; simp [vec2, dotProduct, Fin.sum_univ_two]; linarith)
        (fun x hx heq => by
          have hm := (pent_mem_iff x).mp hx; simp [vec2, dotProduct, Fin.sum_univ_two] at heq
          exact funext (forall_fin2 _ (by change x 0 = 2; linarith) (by change x 1 = 1; linarith)))
    . exact isVertex_of_linear_max (hv_mem 3) (vec2 1 2) 5
        (by norm_num [pentVerts, pentVertInt, vec2, dotProduct, Fin.sum_univ_two])
        (fun x hx => by have hm := (pent_mem_iff x).mp hx; simp [vec2, dotProduct, Fin.sum_univ_two]; linarith)
        (fun x hx heq => by
          have hm := (pent_mem_iff x).mp hx; simp [vec2, dotProduct, Fin.sum_univ_two] at heq
          exact funext (forall_fin2 _ (by change x 0 = 1; linarith) (by change x 1 = 2; linarith)))
    . exact isVertex_of_linear_max (hv_mem 4) (vec2 (-1) 1) 2
        (by norm_num [pentVerts, pentVertInt, vec2, dotProduct, Fin.sum_univ_two])
        (fun x hx => by have hm := (pent_mem_iff x).mp hx; simp [vec2, dotProduct, Fin.sum_univ_two]; linarith)
        (fun x hx heq => by
          have hm := (pent_mem_iff x).mp hx; simp [vec2, dotProduct, Fin.sum_univ_two] at heq
          exact funext (forall_fin2 _ (by change x 0 = 0; linarith) (by change x 1 = 2; linarith)))
  let vSet : Finset (Fin 2 -> Rat) := Finset.univ.image pentVerts
  have hsub_conv : Set.Subset pentSys.poly (convexHull Rat (vSet : Set (Fin 2 -> Rat))) := by
    intro p hp
    have hm := (pent_mem_iff p).mp hp
    have hK := convex_convexHull Rat (vSet : Set (Fin 2 -> Rat))
    have hin : forall i : Fin 5,
        Membership.mem (convexHull Rat (vSet : Set (Fin 2 -> Rat))) (pentVerts i) :=
      fun i => subset_convexHull Rat _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    have hmid : Membership.mem (convexHull Rat (vSet : Set (Fin 2 -> Rat))) (vec2 1 1) := by
      have h1 : vec2 1 1 = HSMul.hSMul (1 / 2 : Rat) (pentVerts 1) +
          HSMul.hSMul (1 / 2 : Rat) (pentVerts 4) := by
        ext j; revert j; refine forall_fin2 _ ?_ ?_ <;> norm_num [pentVerts, pentVertInt, vec2]
      rw [h1]
      exact mem_convexHull_two hK (hin 1) (hin 4) (by norm_num) (by norm_num) (by norm_num)
    rcases le_or_gt (p 0 + p 1) 2 with hs2 | hs2
    . have hcomb : p = HSMul.hSMul (1 - (p 0 + p 1) / 2) (pentVerts 0) +
          HSMul.hSMul (p 0 / 2) (pentVerts 1) + HSMul.hSMul (p 1 / 2) (pentVerts 4) := by
        ext j; revert j; refine forall_fin2 _ ?_ ?_ <;> norm_num [pentVerts, pentVertInt]
      rw [hcomb]
      exact mem_convexHull_three hK (hin 0) (hin 1) (hin 4)
        (by linarith) (by linarith) (by linarith) (by ring)
    . rcases le_or_gt (p 1) 1 with hy1 | hy1
      . have hcomb : p = HSMul.hSMul (1 - p 1) (pentVerts 1) +
            HSMul.hSMul (p 0 + p 1 - 2) (pentVerts 2) + HSMul.hSMul (2 - p 0) (vec2 1 1) := by
          ext j; revert j; refine forall_fin2 _ ?_ ?_ <;>
            (norm_num [pentVerts, pentVertInt, vec2]; try ring)
        rw [hcomb]
        exact mem_convexHull_three hK (hin 1) (hin 2) hmid
          (by linarith) (by linarith) (by linarith) (by ring)
      . rcases le_or_gt 1 (p 0) with hx1 | hx1
        . have hcomb : p = HSMul.hSMul (p 0 - 1) (pentVerts 2) +
              HSMul.hSMul (p 1 - 1) (pentVerts 3) +
              HSMul.hSMul (3 - p 0 - p 1) (vec2 1 1) := by
            ext j; revert j; refine forall_fin2 _ ?_ ?_ <;>
              norm_num [pentVerts, pentVertInt, vec2] <;> ring
          rw [hcomb]
          exact mem_convexHull_three hK (hin 2) (hin 3) hmid
            (by linarith) (by linarith) (by linarith) (by ring)
        . have hcomb : p = HSMul.hSMul (2 - p 1) (vec2 1 1) +
              HSMul.hSMul (p 0 + p 1 - 2) (pentVerts 3) +
              HSMul.hSMul (1 - p 0) (pentVerts 4) := by
            ext j; revert j; refine forall_fin2 _ ?_ ?_ <;>
              (norm_num [pentVerts, pentVertInt, vec2]; try ring)
          rw [hcomb]
          exact mem_convexHull_three hK hmid (hin 3) (hin 4)
            (by linarith) (by linarith) (by linarith) (by ring)
  have hv_iff : forall v : Fin 2 -> Rat,
      IsVertex pentSys.poly v <-> Exists fun i : Fin 5 => v = pentVerts i := by
    intro v; constructor
    . intro hv
      have hm := isVertex_mem_of_subset_convexHull (fun s hs => by
        cases Finset.mem_image.mp hs with | intro i hi => rw [<- hi.2]; exact hv_mem i)
        hsub_conv hv
      cases Finset.mem_image.mp hm with | intro i hi => exact Exists.intro i hi.2.symm
    . intro hex; cases hex with | intro i hi => rw [hi]; exact hv_is i
  have hinj : Function.Injective pentVerts := by
    intro i j heq; apply pent_inj_dec i j
    exact And.intro (Int.cast_inj.mp (congrFun heq 0 : (pentVertInt i 0 : Rat) = _))
      (Int.cast_inj.mp (congrFun heq 1 : (pentVertInt i 1 : Rat) = _))
  have hrow_int : forall (i : Fin 5) (k : Fin 5),
      (pentSys.B.mulVec (pentVerts i)) k = (pentRowInt (pentVertInt i) k : Rat) := by
    intro i k; have hr := pent_row_eval (pentVerts i); revert k
    refine forall_fin5 _ ?_ ?_ ?_ ?_ ?_ <;>
      simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, pentVerts, pentRowInt]
  have hd_int : forall k : Fin 5, pentSys.d k = (pentDInt k : Rat) :=
    forall_fin5 _ rfl rfl rfl rfl rfl
  have htable : forall i : Fin 5, tightRows pentSys (pentVerts i) = pentTable i := by
    intro i; ext k; rw [mem_tightRows_iff, hrow_int i k, hd_int k, Int.cast_inj]
    exact pent_tab_dec i k
  have hsimp : IsSimple pentSys.poly := (isSimple_iff_tightRows_of_minDesc hmin).mpr (fun v hv => by
    cases (hv_iff v).mp hv with | intro i hi => rw [hi, htable i, pent_card2 i, hdim])
  have htab := complementary_pairs_from_table pentSys hmin pentVerts hinj hv_iff pentTable htable
  have hfs := facets_card_of_minDesc hmin
  refine Exists.intro pentSys.poly (And.intro pentSys.isRationalPolyhedron
    (And.intro hmd.2.2 (And.intro hbnd (And.intro hdim (And.intro hsimp (And.intro hfs (And.intro ?_ ?_)))))))
  . intro pairs hpairs
    have hcard5 : pairs.card = 5 := (htab.2 pairs hpairs).2.1.trans pent_idx_card
    exact And.intro hcard5 (fun hev => by rw [hcard5] at hev; cases hev with | intro m hm => omega)
  . cases Polytope.ofRational pentSys.isRationalPolyhedron hmd.2.2 hbnd with | mk Q hQ =>
    have hComp_eq : forall x y : Fin 2 -> Rat,
        Complementary Q.sys.poly x y <-> Complementary pentSys.poly x y :=
      fun x y => by rw [hQ]
    have hdQ : 1 < affDim Q.sys.poly := by rw [hQ, hdim]; omega
    have hsimpQ : IsSimple Q.sys.poly := by rw [hQ]; exact hsimp
    let G := simplePolytopeIncidence Q hdQ hsimpQ
    have hverts := (finite_vertices Q.sys).choose_spec
    have hvertQ : forall i : Fin 5, IsVertex Q.sys.poly (pentVerts i) := fun i => by
      rw [hQ]; exact hv_is i
    let u0 : G.Node := Subtype.mk (pentVerts 0) ((hverts _).mpr (hvertQ 0))
    let u1 : G.Node := Subtype.mk (pentVerts 1) ((hverts _).mpr (hvertQ 1))
    let u2 : G.Node := Subtype.mk (pentVerts 2) ((hverts _).mpr (hvertQ 2))
    let u3 : G.Node := Subtype.mk (pentVerts 3) ((hverts _).mpr (hvertQ 3))
    have hadj01 : G.adj u0 u1 := by
      change IsAdjacent Q.sys.poly (pentVerts 0) (pentVerts 1)
      rw [hQ]
      have hne01 : Not (pentVerts 0 = pentVerts 1) := fun h => by
        have h01 : (0 : Fin 5) = 1 := hinj h; omega
      have heq_f : convexHull Rat ({pentVerts 0, pentVerts 1} : Set (Fin 2 -> Rat)) =
          {x | Membership.mem pentSys.poly x /\
            forall k, Membership.mem ({1} : Finset (Fin 5)) k -> (pentSys.B.mulVec x) k = pentSys.d k} := by
        ext x
        simp only [Finset.mem_singleton, forall_eq]
        constructor
        . intro hx
          refine (convexHull_min
            (t := {y | Membership.mem pentSys.poly y /\ (pentSys.B.mulVec y) 1 = pentSys.d 1})
            (fun z hz => ?_) (fun a ha b hb r s hr hs hrs =>
              And.intro (pentSys.poly_convex ha.1 hb.1 hr hs hrs) (by
                change (pentSys.B.mulVec (HSMul.hSMul r a + HSMul.hSMul s b)) 1 = pentSys.d 1
                rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                  Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ha.2, hb.2]
                have hd1 : pentSys.d 1 = 0 := rfl
                rw [hd1]; ring))) hx
          rcases hz with rfl | rfl
          . exact And.intro (hv_mem 0) (by rw [(pent_row_eval _).2.1]; norm_num [pentVerts, pentVertInt, pentSys])
          . exact And.intro (hv_mem 1) (by rw [(pent_row_eval _).2.1]; norm_num [pentVerts, pentVertInt, pentSys])
        . intro hx
          have hm := (pent_mem_iff x).mp hx.1
          have hx1 : x 1 = 0 := by
            have h := hx.2; rw [(pent_row_eval x).2.1] at h; change -x 1 = 0 at h; linarith
          have hcomb : x = HSMul.hSMul (1 - x 0 / 2) (pentVerts 0) +
              HSMul.hSMul (x 0 / 2) (pentVerts 1) := by
            ext j; revert j; refine forall_fin2 _ ?_ ?_ <;>
              (norm_num [pentVerts, pentVertInt]; try linarith)
          rw [hcomb]
          exact mem_convexHull_two (convex_convexHull Rat _)
            (subset_convexHull Rat _ (by simp)) (subset_convexHull Rat _ (by simp))
            (a := 1 - x 0 / 2) (b := x 0 / 2) (by linarith) (by linarith) (by ring)
      refine And.intro hne01 (And.intro (hv_is 0) (And.intro (hv_is 1) ?_))
      rw [heq_f]; exact isFace_finset_inter pentSys {1}
    have hadj23 : G.adj u2 u3 := by
      change IsAdjacent Q.sys.poly (pentVerts 2) (pentVerts 3)
      rw [hQ]
      have hne23 : Not (pentVerts 2 = pentVerts 3) := fun h => by
        have h23 : (2 : Fin 5) = 3 := hinj h; omega
      have heq_f : convexHull Rat ({pentVerts 2, pentVerts 3} : Set (Fin 2 -> Rat)) =
          {x | Membership.mem pentSys.poly x /\
            forall k, Membership.mem ({4} : Finset (Fin 5)) k -> (pentSys.B.mulVec x) k = pentSys.d k} := by
        ext x
        simp only [Finset.mem_singleton, forall_eq]
        constructor
        . intro hx
          refine (convexHull_min
            (t := {y | Membership.mem pentSys.poly y /\ (pentSys.B.mulVec y) 4 = pentSys.d 4})
            (fun z hz => ?_) (fun a ha b hb r s hr hs hrs =>
              And.intro (pentSys.poly_convex ha.1 hb.1 hr hs hrs) (by
                change (pentSys.B.mulVec (HSMul.hSMul r a + HSMul.hSMul s b)) 4 = pentSys.d 4
                rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                  Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ha.2, hb.2]
                have hd4 : pentSys.d 4 = 3 := rfl
                rw [hd4]; calc r * 3 + s * 3 = (r + s) * 3 := by ring
                  _ = 3 := by rw [hrs, one_mul]))) hx
          rcases hz with rfl | rfl
          . exact And.intro (hv_mem 2) (by rw [(pent_row_eval _).2.2.2.2]; norm_num [pentVerts, pentVertInt, pentSys])
          . exact And.intro (hv_mem 3) (by rw [(pent_row_eval _).2.2.2.2]; norm_num [pentVerts, pentVertInt, pentSys])
        . intro hx
          have hm := (pent_mem_iff x).mp hx.1
          have hx4 : x 0 + x 1 = 3 := by
            have h := hx.2; rw [(pent_row_eval x).2.2.2.2] at h; exact h
          have hcomb : x = HSMul.hSMul (x 0 - 1) (pentVerts 2) +
              HSMul.hSMul (2 - x 0) (pentVerts 3) := by
            ext j; revert j; refine forall_fin2 _ ?_ ?_ <;>
              norm_num [pentVerts, pentVertInt] <;> linarith
          rw [hcomb]
          exact mem_convexHull_two (convex_convexHull Rat _)
            (subset_convexHull Rat _ (by simp)) (subset_convexHull Rat _ (by simp))
            (a := x 0 - 1) (b := 2 - x 0) (by linarith) (by linarith) (by ring)
      refine And.intro hne23 (And.intro (hv_is 2) (And.intro (hv_is 3) ?_))
      rw [heq_f]; exact isFace_finset_inter pentSys {4}
    have h01_ne : Not (u0 = u1) := fun h => G.adj_irrefl u1 (by rw [h] at hadj01; exact hadj01)
    have h01_card : (Inter.inter (G.incWalls u0) (G.incWalls u1)).card = 1 := by
      have h1 := (G.adj_iff_inter_incWalls.mp hadj01).2
      have h2 : G.dim = 2 := by change affDim Q.sys.poly = 2; rw [hQ, hdim]
      rw [h1, h2]
    let nuB := GammaNode.mkPair G h01_ne (by rw [h01_card])
    have hnuB : nuB.isTypeB := by
      change (G.commonWalls nuB.1).card = 1
      dsimp only [nuB, GammaNode.mkPair]; rw [G.commonWalls_pair, h01_card]
    cases gamma_typeB_arcs hnuB (rfl : nuB.1 = {u0, u1}) with | intro _ hB0 =>
    cases hB0 with | intro mu1 hB1 => cases hB1 with | intro mu2 hB2 =>
    have hc02P : Complementary pentSys.poly (pentVerts 0) (pentVerts 2) :=
      (htab.1 0 2).mpr (by decide)
    have hc03P : Complementary pentSys.poly (pentVerts 0) (pentVerts 3) :=
      (htab.1 0 3).mpr (by decide)
    have hc02 : G.ComplementaryNodes u0 u2 :=
      (simpleIncidence_complementary_iff Q hdQ hsimpQ u0 u2).mp ((hComp_eq u0.1 u2.1).mpr hc02P)
    have hc03 : G.ComplementaryNodes u0 u3 :=
      (simpleIncidence_complementary_iff Q hdQ hsimpQ u0 u3).mp ((hComp_eq u0.1 u3.1).mpr hc03P)
    let nuA1 := GammaNode.mkTypeA G hc02
    let nuA2 := GammaNode.mkTypeA G hc03
    cases gamma_typeA_step hc02 hadj23 with | intro nuA2' hstep =>
    have hnuA2_eq : nuA2' = nuA2 := Subtype.ext hstep.1
    have htypeB_w : Exists fun nuB : GammaNode G => nuB.isTypeB /\ nuB.1 = ({u0, u1} : Finset G.Node) /\
        Exists fun mu1 : GammaNode G => Exists fun mu2 : GammaNode G =>
          Not (mu1 = mu2) /\ GammaAdj G nuB mu1 /\ GammaAdj G nuB mu2 :=
      Exists.intro nuB (And.intro hnuB (And.intro rfl (Exists.intro mu1 (Exists.intro mu2
        (And.intro hB2.2.2.2.1 (And.intro ((hB2.2.2.2.2.2.2.1 mu1).mpr (Or.inl rfl))
          ((hB2.2.2.2.2.2.2.1 mu2).mpr (Or.inr rfl))))))))
    have htypeA_w : Exists fun nuA1 : GammaNode G => Exists fun nuA2 : GammaNode G =>
        nuA1.isTypeA /\ nuA2.isTypeA /\
        nuA1.1 = ({u0, u2} : Finset G.Node) /\ nuA2.1 = ({u0, u3} : Finset G.Node) /\
        GammaAdj G nuA1 nuA2 /\ Not (Disjoint nuA1.1 nuA2.1) :=
      Exists.intro nuA1 (Exists.intro nuA2 (And.intro (GammaNode.mkTypeA_isTypeA hc02)
        (And.intro (GammaNode.mkTypeA_isTypeA hc03) (And.intro rfl (And.intro rfl
          (And.intro (by rw [<- hnuA2_eq]; exact hstep.2.1) (fun hd =>
            Finset.disjoint_left.mp hd (Finset.mem_insert_self u0 _) (Finset.mem_insert_self u0 _))))))))
    exact Exists.intro Q (And.intro hQ (Exists.intro hdQ (Exists.intro hsimpQ
      (Exists.intro u0 (Exists.intro u1 (Exists.intro u2 (Exists.intro u3
        (And.intro hadj01 (And.intro htypeB_w htypeA_w)))))))))

end Observation28AndE3

end PNP.Burton12
