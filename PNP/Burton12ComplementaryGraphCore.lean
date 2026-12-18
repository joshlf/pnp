/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Burton12SimplePolytopeIncidenceCore

/-!
# Auxiliary Graph Gamma(G), Disjoint Complementary Pairs, and 2d-Facet Parity

This module builds Section 2 of Benjamin A. Burton, *"Complementary Vertices and Adjacency
Testing in Polytopes"* (*COCOON 2012*, LNCS 7434, pp. 507-518,
`doi:10.1007/978-3-642-32241-9_43`; expanded preprint `arXiv:1202.4045v2`, 2012) on top of
`PNP.Burton12SimplePolytopeIncidenceCore`:

1. **Auxiliary Graph `Gamma(G)` (`Section 1`):**
   - Nodes `GammaNode G` (unordered node pairs `{u, v}` sharing at most one wall), type-A
     (complementary, `0` shared walls) vs. type-B (`1` shared wall) classification, adjacency
     `GammaAdj G`, and canonical arc wall sets `arcWallSet G` (Definition 2.2).
2. **Arc Structure, Path-Following, and Parity (`Section 2`):**
   - `gamma_typeA_arcs` and `gamma_typeB_arcs` (Lemma 2.3), `gamma_follow_typeB_path`,
     `simpleIncidence_two_disjoint_complementary` (Theorem 2.1 on `SimpleIncidence`), and
     `simpleIncidence_2d_walls_even_and_disjoint` (Theorem 2.6 on `SimpleIncidence`).
3. **Simple and Simplicial Polytope Instantiations (`Section 3`):**
   - `thm2_1_simple_complementary_disjoint` (Theorem 2.1), `cor2_4_simplicial_disjoint_facets`
     (Corollary 2.4 via direct simplicial ridge-diamond `SimpleIncidence`),
     `thm2_6_simple_2d_facets_even` (Theorem 2.6), and `cor2_7_simplicial_2d_vertices_even`
     (Corollary 2.7).
4. **Concrete Rational Witnesses and Boundary Controls (`Section 4`):**
   - `obs2_5_triangular_bipyramid` and `obs2_5_triangular_prism` (Observation 2.5),
     `obs2_8_cube_even` and `obs2_8_truncated_cube_odd` (Observation 2.8, `4` vs. `9` pairs),
     `burton12_e1_d1_sharpness` (`d = 1` sharpness on `[0, 1]`), and
     `burton12_e2_unbounded_2d_ce` (unbounded 2D simple counterexample).
-/

set_option autoImplicit false

namespace PNP.Burton12

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore

/-! ## Section 1: Incidence Helpers and the Auxiliary Graph Gamma(G) -/

section AuxiliaryGraph

/-- Finset of all walls incident to node `a` in a `SimpleIncidence` structure `G`. -/
def SimpleIncidence.incWalls (G : SimpleIncidence) (a : G.Node) : Finset G.Wall :=
  Finset.univ.filter (fun w => G.inc a w)

/-- Membership in `G.incWalls a` is equivalent to `G.inc a w`. -/
@[simp]
theorem SimpleIncidence.mem_incWalls {G : SimpleIncidence} {a : G.Node} {w : G.Wall} :
    Membership.mem (G.incWalls a) w <-> G.inc a w := by
  simp [SimpleIncidence.incWalls]

/-- Every node `a` of `G` has exactly `G.dim` incident walls. -/
theorem SimpleIncidence.card_incWalls (G : SimpleIncidence) (a : G.Node) :
    (G.incWalls a).card = G.dim :=
  G.degree_eq a

/-- Two nodes of `G` are equal iff they have the same incident wall finset. -/
theorem SimpleIncidence.incWalls_eq_iff {G : SimpleIncidence} {a b : G.Node} :
    G.incWalls a = G.incWalls b <-> a = b :=
  Iff.intro G.inc_inj (fun h => by rw [h])

/-- Two nodes of `G` are adjacent iff distinct and sharing `G.dim - 1` walls. -/
theorem SimpleIncidence.adj_iff_inter_incWalls {G : SimpleIncidence} {a b : G.Node} :
    G.adj a b <-> Not (a = b) /\ (Inter.inter (G.incWalls a) (G.incWalls b)).card = G.dim - 1 :=
  G.adj_iff_inter

/-- If `G.adj a b`, then `G.incWalls a \ G.incWalls b` is a singleton `{w}` for a unique wall
`w` incident to `a` and missing from `b`. -/
theorem SimpleIncidence.adj_unique_drop_wall {G : SimpleIncidence} {a b : G.Node}
    (hab : G.adj a b) :
    Exists fun w : G.Wall =>
      G.incWalls a \ G.incWalls b = ({w} : Finset G.Wall) /\ G.inc a w /\ Not (G.inc b w) /\
      (forall w' : G.Wall, G.inc a w' -> Not (G.inc b w') -> w' = w) := by
  have hinter := (G.adj_iff_inter_incWalls.mp hab).2
  have hca := G.card_incWalls a
  have hd := G.dim_gt_one
  have h1 := Finset.card_sdiff_add_card_inter (G.incWalls a) (G.incWalls b)
  change (G.incWalls a \ G.incWalls b).card + (Inter.inter (G.incWalls a) (G.incWalls b)).card =
    (G.incWalls a).card at h1
  have hcard1 : (G.incWalls a \ G.incWalls b).card = 1 := by omega
  cases Finset.card_eq_one.mp hcard1 with | intro w hw =>
  have hwa : Membership.mem (G.incWalls a \ G.incWalls b) w := by
    rw [hw]; exact Finset.mem_singleton_self w
  have hwa' := Finset.mem_sdiff.mp hwa
  refine Exists.intro w (And.intro hw (And.intro (G.mem_incWalls.mp hwa'.1)
    (And.intro (fun hbw => hwa'.2 (G.mem_incWalls.mpr hbw)) (fun w' haw' hbw' => ?_))))
  have hm : Membership.mem (G.incWalls a \ G.incWalls b) w' :=
    Finset.mem_sdiff.mpr (And.intro (G.mem_incWalls.mpr haw') (fun hb => hbw' (G.mem_incWalls.mp hb)))
  rw [hw, Finset.mem_singleton] at hm
  exact hm

/-- Every adjacent neighbor `b` of `a` is uniquely determined by the dropped wall `w`. -/
theorem SimpleIncidence.swapWall_eq_of_adj {G : SimpleIncidence} {a b : G.Node} {w : G.Wall}
    (hab : G.adj a b) (haw : G.inc a w) (hbw : Not (G.inc b w)) :
    (G.unique_swap a w haw).choose = b :=
  ((G.unique_swap a w haw).choose_spec.2 b hab hbw).symm

/-- Adjacent nodes `a, b` with the same dropped wall `w` from `a` must be equal. -/
theorem SimpleIncidence.adj_eq_of_same_drop {G : SimpleIncidence} {a b1 b2 : G.Node} {w : G.Wall}
    (h1 : G.adj a b1) (h2 : G.adj a b2) (haw : G.inc a w)
    (hb1 : Not (G.inc b1 w)) (hb2 : Not (G.inc b2 w)) : b1 = b2 :=
  (G.unique_swap a w haw).choose_spec.2 b1 h1 hb1 |>.trans
    ((G.unique_swap a w haw).choose_spec.2 b2 h2 hb2).symm

/-- Two adjacent nodes `a, b` share `G.dim - 1` walls, so `(G.incWalls a) \ (G.incWalls b)`
is `{w}` and `G.incWalls b` contains all walls in `(G.incWalls a).erase w`. -/
theorem SimpleIncidence.erase_drop_subset_adj {G : SimpleIncidence} {a b : G.Node} {w : G.Wall}
    (hab : G.adj a b) (haw : G.inc a w) (hbw : Not (G.inc b w)) :
    (G.incWalls a).erase w <= G.incWalls b := by
  cases G.adj_unique_drop_wall hab with | intro w0 hw0 =>
  have hww0 : w = w0 := hw0.2.2.2 w haw hbw
  intro z hz
  have hza : Membership.mem (G.incWalls a) z := Finset.erase_subset w _ hz
  have hzw : Not (z = w) := (Finset.mem_erase.mp hz).1
  by_contra hzb
  have hzm : Membership.mem (G.incWalls a \ G.incWalls b) z :=
    Finset.mem_sdiff.mpr (And.intro hza hzb)
  rw [hw0.1, Finset.mem_singleton] at hzm
  exact hzw (hzm.trans hww0.symm)

/-- In `G`, every node `a` has exactly `G.dim` adjacent neighbors. -/
theorem SimpleIncidence.adj_neighbors_card (G : SimpleIncidence) (a : G.Node) :
    (Finset.univ.filter (fun b => G.adj a b)).card = G.dim := by
  let nbrs := Finset.univ.filter (fun b => G.adj a b)
  have hcard : (G.incWalls a).card = nbrs.card := by
    refine Finset.card_bij (fun w hw => (G.unique_swap a w (G.mem_incWalls.mp hw)).choose)
      (fun w hw => ?_) (fun w1 hw1 w2 hw2 heq => ?_) (fun b hb => ?_)
    . exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
        (G.unique_swap a w (G.mem_incWalls.mp hw)).choose_spec.1.1)
    . let b1 := (G.unique_swap a w1 (G.mem_incWalls.mp hw1)).choose
      have hb1_spec := (G.unique_swap a w1 (G.mem_incWalls.mp hw1)).choose_spec
      have hb2_spec := (G.unique_swap a w2 (G.mem_incWalls.mp hw2)).choose_spec
      have hbw2 : Not (G.inc b1 w2) := by dsimp only [b1]; rw [heq]; exact hb2_spec.1.2
      cases G.adj_unique_drop_wall hb1_spec.1.1 with | intro w0 hw0 =>
      exact (hw0.2.2.2 w1 (G.mem_incWalls.mp hw1) hb1_spec.1.2).trans
        (hw0.2.2.2 w2 (G.mem_incWalls.mp hw2) hbw2).symm
    . have hab : G.adj a b := (Finset.mem_filter.mp hb).2
      cases G.adj_unique_drop_wall hab with | intro w hw =>
      refine Exists.intro w (Exists.intro (G.mem_incWalls.mpr hw.2.1) ?_)
      exact ((G.unique_swap a w hw.2.1).choose_spec.2 b hab hw.2.2.1).symm
  rw [<- hcard, G.card_incWalls a]

/-- Number of walls shared by all nodes in a finset `s`. -/
def SimpleIncidence.commonWalls (G : SimpleIncidence) (s : Finset G.Node) : Finset G.Wall :=
  Finset.univ.filter (fun w => forall x, Membership.mem s x -> G.inc x w)

/-- Membership in `G.commonWalls s`. -/
@[simp]
theorem SimpleIncidence.mem_commonWalls {G : SimpleIncidence} {s : Finset G.Node} {w : G.Wall} :
    Membership.mem (G.commonWalls s) w <-> forall x, Membership.mem s x -> G.inc x w := by
  simp [SimpleIncidence.commonWalls]

/-- For a two-element finset `{u, v}`, `G.commonWalls {u, v}` equals `G.incWalls u cap G.incWalls v`. -/
theorem SimpleIncidence.commonWalls_pair (G : SimpleIncidence) (u v : G.Node) :
    G.commonWalls ({u, v} : Finset G.Node) = Inter.inter (G.incWalls u) (G.incWalls v) := by
  ext w
  simp only [SimpleIncidence.mem_commonWalls, Finset.mem_inter, SimpleIncidence.mem_incWalls,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  . intro h; exact And.intro (h u (Or.inl rfl)) (h v (Or.inr rfl))
  . intro h x hx; rcases hx with rfl | rfl; exact h.1; exact h.2

/-- Two nodes `u, v` of `G` are complementary when they share no common wall. -/
def SimpleIncidence.ComplementaryNodes (G : SimpleIncidence) (u v : G.Node) : Prop :=
  Inter.inter (G.incWalls u) (G.incWalls v) = EmptyCollection.emptyCollection

/-- Complementary nodes in `G` are automatically distinct since `G.dim > 1`. -/
theorem SimpleIncidence.ComplementaryNodes.ne {G : SimpleIncidence} {u v : G.Node}
    (hc : G.ComplementaryNodes u v) : Not (u = v) := by
  intro heq
  dsimp only [SimpleIncidence.ComplementaryNodes] at hc
  rw [heq, Finset.inter_self] at hc
  have hcard := congrArg Finset.card hc
  rw [G.card_incWalls v, Finset.card_empty] at hcard
  have hd := G.dim_gt_one
  omega

/-- Adjacent nodes in `G` share `G.dim - 1 >= 1` walls, hence are never complementary. -/
theorem SimpleIncidence.not_complementary_of_adj {G : SimpleIncidence} {u v : G.Node}
    (hadj : G.adj u v) : Not (G.ComplementaryNodes u v) := by
  intro hc
  have hi := (G.adj_iff_inter_incWalls.mp hadj).2
  rw [hc, Finset.card_empty] at hi
  have hd := G.dim_gt_one
  omega

/-- Node of the auxiliary graph `Gamma(G)`: an unordered pair `{u, v}` (`s.card = 2`)
sharing at most one wall (`(G.commonWalls s).card <= 1`). -/
def GammaNode (G : SimpleIncidence) : Type :=
  {s : Finset G.Node // s.card = 2 /\ (G.commonWalls s).card <= 1}

instance (G : SimpleIncidence) : Fintype (GammaNode G) :=
  inferInstanceAs (Fintype {s : Finset G.Node // s.card = 2 /\ (G.commonWalls s).card <= 1})

instance (G : SimpleIncidence) : DecidableEq (GammaNode G) :=
  inferInstanceAs (DecidableEq {s : Finset G.Node // s.card = 2 /\ (G.commonWalls s).card <= 1})

/-- Type-A node of `Gamma(G)`: complementary pair (`0` common walls). -/
def GammaNode.isTypeA {G : SimpleIncidence} (nu : GammaNode G) : Prop :=
  (G.commonWalls nu.1).card = 0

/-- Type-B node of `Gamma(G)`: almost-complementary pair (`1` common wall). -/
def GammaNode.isTypeB {G : SimpleIncidence} (nu : GammaNode G) : Prop :=
  (G.commonWalls nu.1).card = 1

/-- Every `GammaNode G` is either type-A or type-B, and never both. -/
theorem GammaNode.typeA_or_typeB {G : SimpleIncidence} (nu : GammaNode G) :
    (nu.isTypeA \/ nu.isTypeB) /\ Not (nu.isTypeA /\ nu.isTypeB) := by
  have hle := nu.2.2
  dsimp only [GammaNode.isTypeA, GammaNode.isTypeB]
  omega

/-- Construct a `GammaNode G` from an ordered pair `(u, v)` with `u != v` and `<= 1` shared wall. -/
def GammaNode.mkPair (G : SimpleIncidence) {u v : G.Node} (hne : Not (u = v))
    (hcard : (Inter.inter (G.incWalls u) (G.incWalls v)).card <= 1) : GammaNode G :=
  Subtype.mk ({u, v} : Finset G.Node)
    (And.intro (Finset.card_pair hne) (by rw [G.commonWalls_pair]; exact hcard))

/-- Any complementary pair `(u, v)` in `G` yields a type-A `GammaNode G`. -/
def GammaNode.mkTypeA (G : SimpleIncidence) {u v : G.Node} (hc : G.ComplementaryNodes u v) :
    GammaNode G :=
  GammaNode.mkPair G hc.ne (by rw [hc, Finset.card_empty]; exact Nat.zero_le 1)

/-- `GammaNode.mkTypeA` is indeed type-A. -/
theorem GammaNode.mkTypeA_isTypeA {G : SimpleIncidence} {u v : G.Node}
    (hc : G.ComplementaryNodes u v) : (GammaNode.mkTypeA G hc).isTypeA := by
  change (G.commonWalls ({u, v} : Finset G.Node)).card = 0
  rw [G.commonWalls_pair, hc, Finset.card_empty]

/-- Unpack a `GammaNode G` into its two distinct constituent nodes `u != v`. -/
theorem GammaNode.exists_pair {G : SimpleIncidence} (nu : GammaNode G) :
    Exists fun u : G.Node => Exists fun v : G.Node =>
      Not (u = v) /\ nu.1 = ({u, v} : Finset G.Node) :=
  Finset.card_eq_two.mp nu.2.1

/-- An arc in `Gamma(G)` connects `{u, x}` and `{u, y}` where `G.adj x y` and no wall
contains all three of `u, x, y`. -/
def GammaAdj (G : SimpleIncidence) (nu1 nu2 : GammaNode G) : Prop :=
  Exists fun u : G.Node => Exists fun x : G.Node => Exists fun y : G.Node =>
    G.adj x y /\ nu1.1 = ({u, x} : Finset G.Node) /\ nu2.1 = ({u, y} : Finset G.Node) /\
    forall w : G.Wall, Not (G.inc u w /\ G.inc x w /\ G.inc y w)

/-- Symmetry of `GammaAdj G`. -/
theorem gammaAdj_symm {G : SimpleIncidence} {nu1 nu2 : GammaNode G}
    (h : GammaAdj G nu1 nu2) : GammaAdj G nu2 nu1 := by
  cases h with | intro u h1 => cases h1 with | intro x h2 => cases h2 with | intro y h3 =>
  exact Exists.intro u (Exists.intro y (Exists.intro x (And.intro (G.adj_symm h3.1)
    (And.intro h3.2.2.1 (And.intro h3.2.1 (fun w hw => h3.2.2.2 w (And.intro hw.1 (And.intro hw.2.2 hw.2.1))))))))

/-- Irreflexivity of `GammaAdj G`. -/
theorem gammaAdj_irrefl {G : SimpleIncidence} (nu : GammaNode G) : Not (GammaAdj G nu nu) := by
  intro h
  cases h with | intro u h1 => cases h1 with | intro x h2 => cases h2 with | intro y h3 =>
  have hcard : ({u, x} : Finset G.Node).card = 2 := by rw [<- h3.2.1]; exact nu.2.1
  have hux : Not (u = x) := fun heq => by rw [heq, Finset.pair_eq_singleton, Finset.card_singleton] at hcard; omega
  have heq_set : ({u, x} : Finset G.Node) = {u, y} := h3.2.1.symm.trans h3.2.2.1
  have hx_mem : Membership.mem ({u, y} : Finset G.Node) x := by
    rw [<- heq_set]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self x))
  rcases Finset.mem_insert.mp hx_mem with hxu | hxy
  . exact hux hxu.symm
  . have hxy' : x = y := Finset.mem_singleton.mp hxy
    rw [hxy'] at h3
    exact G.adj_irrefl y h3.1

/-- Canonical wall set `Phi(alpha)` of a `Gamma(G)` arc between `nu1` and `nu2`: walls incident
to the shared pivot `nu1.1 cap nu2.1` or to both endpoints `nu1.1 \ nu2.1` and `nu2.1 \ nu1.1`. -/
def arcWallSet (G : SimpleIncidence) (nu1 nu2 : GammaNode G) : Finset G.Wall :=
  Finset.univ.filter (fun w =>
    (forall a, Membership.mem (Inter.inter nu1.1 nu2.1) a -> G.inc a w) \/
    ((forall a, Membership.mem (nu1.1 \ nu2.1) a -> G.inc a w) /\
     (forall b, Membership.mem (nu2.1 \ nu1.1) b -> G.inc b w)))

-- Decidable instance for `GammaAdj G`.
noncomputable instance instDecidableRelGammaAdj (G : SimpleIncidence) : DecidableRel (GammaAdj G) :=
  Classical.decRel _

/-- Symmetry of `arcWallSet G`. -/
theorem arcWallSet_symm (G : SimpleIncidence) (nu1 nu2 : GammaNode G) :
    arcWallSet G nu1 nu2 = arcWallSet G nu2 nu1 := by
  ext w
  simp only [arcWallSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.inter_comm]
  constructor
  . intro h; rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (And.intro h2.2 h2.1)
  . intro h; rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (And.intro h2.2 h2.1)

end AuxiliaryGraph

/-! ## Section 2: Lemma 2.3, Path-Following, and Parity on SimpleIncidence -/

section GammaPathAndParity

/-- Unpack the canonical pivot `u` and moved edge `(x, y)` of an arc `GammaAdj G nu1 nu2`,
characterizing `arcWallSet G nu1 nu2` as `G.incWalls u union (G.incWalls x cap G.incWalls y)`
of cardinality `2 * G.dim - 1`. -/
theorem gammaAdj_pivot_char {G : SimpleIncidence} {nu1 nu2 : GammaNode G}
    {u x y : G.Node} (hadj : G.adj x y)
    (h1 : nu1.1 = ({u, x} : Finset G.Node)) (h2 : nu2.1 = ({u, y} : Finset G.Node))
    (hno3 : forall w : G.Wall, Not (G.inc u w /\ G.inc x w /\ G.inc y w)) :
    Not (u = x) /\ Not (u = y) /\ Not (x = y) /\ Not (nu1 = nu2) /\
    Inter.inter nu1.1 nu2.1 = ({u} : Finset G.Node) /\
    nu1.1 \ nu2.1 = ({x} : Finset G.Node) /\ nu2.1 \ nu1.1 = ({y} : Finset G.Node) /\
    arcWallSet G nu1 nu2 = Union.union (G.incWalls u) (Inter.inter (G.incWalls x) (G.incWalls y)) /\
    Disjoint (G.incWalls u) (Inter.inter (G.incWalls x) (G.incWalls y)) /\
    (arcWallSet G nu1 nu2).card = 2 * G.dim - 1 := by
  have hux : Not (u = x) := by
    intro heq
    have hc : ({u, x} : Finset G.Node).card = 2 := by rw [<- h1]; exact nu1.2.1
    rw [heq, Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
  have huy : Not (u = y) := by
    intro heq
    have hc : ({u, y} : Finset G.Node).card = 2 := by rw [<- h2]; exact nu2.2.1
    rw [heq, Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
  have hxy : Not (x = y) := fun heq => by cases heq; exact G.adj_irrefl x hadj
  have hnu_ne : Not (nu1 = nu2) := by
    intro heq
    have hs : ({u, x} : Finset G.Node) = {u, y} := by rw [<- h1, <- h2, heq]
    have hx_mem : Membership.mem ({u, y} : Finset G.Node) x := by
      rw [<- hs]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self x))
    rcases Finset.mem_insert.mp hx_mem with hxu | hxy'
    . exact hux hxu.symm
    . exact hxy (Finset.mem_singleton.mp hxy')
  have hinter : Inter.inter nu1.1 nu2.1 = ({u} : Finset G.Node) := by
    rw [h1, h2]; ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    . intro hz; rcases hz.1 with rfl | rfl; exact rfl
      rcases hz.2 with rfl | rfl; exact False.elim (hux rfl); exact False.elim (hxy rfl)
    . intro hz; rw [hz]; exact And.intro (Or.inl rfl) (Or.inl rfl)
  have hs1 : nu1.1 \ nu2.1 = ({x} : Finset G.Node) := by
    rw [h1, h2]; ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    . intro hz; rcases hz.1 with rfl | rfl
      . exact False.elim (hz.2 (Or.inl rfl))
      . exact rfl
    . intro hz; rw [hz]; exact And.intro (Or.inr rfl) (fun h => by rcases h with h | h; exact hux h.symm; exact hxy h)
  have hs2 : nu2.1 \ nu1.1 = ({y} : Finset G.Node) := by
    rw [h1, h2]; ext z
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    . intro hz; rcases hz.1 with rfl | rfl
      . exact False.elim (hz.2 (Or.inl rfl))
      . exact rfl
    . intro hz; rw [hz]; exact And.intro (Or.inr rfl) (fun h => by
        rcases h with h | h; exact huy h.symm; exact hxy h.symm)
  have harc : arcWallSet G nu1 nu2 =
      Union.union (G.incWalls u) (Inter.inter (G.incWalls x) (G.incWalls y)) := by
    ext w
    simp only [arcWallSet, Finset.mem_filter, Finset.mem_univ, true_and, hinter, hs1, hs2,
      Finset.mem_singleton, forall_eq, Finset.mem_union, Finset.mem_inter, G.mem_incWalls]
  have hdisj : Disjoint (G.incWalls u) (Inter.inter (G.incWalls x) (G.incWalls y)) := by
    rw [Finset.disjoint_left]
    intro w hwu hwxy
    have hw' := Finset.mem_inter.mp hwxy
    exact hno3 w (And.intro (G.mem_incWalls.mp hwu)
      (And.intro (G.mem_incWalls.mp hw'.1) (G.mem_incWalls.mp hw'.2)))
  have hcard : (arcWallSet G nu1 nu2).card = 2 * G.dim - 1 := by
    rw [harc, Finset.card_union_of_disjoint hdisj, G.card_incWalls u,
      (G.adj_iff_inter_incWalls.mp hadj).2]
    have hd := G.dim_gt_one
    omega
  exact And.intro hux (And.intro huy (And.intro hxy (And.intro hnu_ne
    (And.intro hinter (And.intro hs1 (And.intro hs2 (And.intro harc (And.intro hdisj hcard))))))))

/-- Helper: if `G.adj x y` and `w` is the unique wall dropped from `x` to `y`, then
`(G.incWalls x).erase w = G.incWalls x cap G.incWalls y`. -/
theorem SimpleIncidence.erase_eq_inter_of_adj {G : SimpleIncidence} {x y : G.Node} {w : G.Wall}
    (hadj : G.adj x y) (hxw : G.inc x w) (hyw : Not (G.inc y w)) :
    (G.incWalls x).erase w = Inter.inter (G.incWalls x) (G.incWalls y) := by
  have hsub : (G.incWalls x).erase w <= Inter.inter (G.incWalls x) (G.incWalls y) :=
    Finset.subset_inter (Finset.erase_subset w _) (G.erase_drop_subset_adj hadj hxw hyw)
  have hc1 : ((G.incWalls x).erase w).card = G.dim - 1 := by
    rw [Finset.card_erase_of_mem (G.mem_incWalls.mpr hxw), G.card_incWalls x]
  have hc2 : (Inter.inter (G.incWalls x) (G.incWalls y)).card = G.dim - 1 :=
    (G.adj_iff_inter_incWalls.mp hadj).2
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Helper: for any complementary pair `(u, v)` and neighbor `x` of `v`, `{u, x}` is a
valid `GammaNode G` adjacent to `{u, v}` in `Gamma(G)`, with `arcWallSet` equal to
`(G.incWalls u union G.incWalls v).erase w_{v,x}`. -/
theorem gamma_typeA_step {G : SimpleIncidence} {u v x : G.Node}
    (hc : G.ComplementaryNodes u v) (hvx : G.adj v x) :
    Exists fun nu2 : GammaNode G =>
      nu2.1 = ({u, x} : Finset G.Node) /\
      GammaAdj G (GammaNode.mkTypeA G hc) nu2 /\
      Exists fun w : G.Wall =>
        G.inc v w /\ Not (G.inc x w) /\
        arcWallSet G (GammaNode.mkTypeA G hc) nu2 =
          (Union.union (G.incWalls u) (G.incWalls v)).erase w := by
  cases G.adj_unique_drop_wall hvx with | intro w hw =>
  have hux_ne : Not (u = x) := by
    intro heq
    rw [<- heq] at hvx
    exact G.not_complementary_of_adj (G.adj_symm hvx) hc
  have hw_drop_xv : Exists fun w1 : G.Wall =>
      G.inc x w1 /\ Not (G.inc v w1) /\
      (G.incWalls x).erase w1 <= G.incWalls v := by
    cases G.adj_unique_drop_wall (G.adj_symm hvx) with | intro w1 hw1 =>
    exact Exists.intro w1 (And.intro hw1.2.1 (And.intro hw1.2.2.1
      (G.erase_drop_subset_adj (G.adj_symm hvx) hw1.2.1 hw1.2.2.1)))
  cases hw_drop_xv with | intro w1 hw1 =>
  have hinter_sub : Inter.inter (G.incWalls u) (G.incWalls x) <= ({w1} : Finset G.Wall) := by
    intro z hz
    have hz' := Finset.mem_inter.mp hz
    by_contra hne
    have hzx_er : Membership.mem ((G.incWalls x).erase w1) z :=
      Finset.mem_erase.mpr (And.intro (fun hzw => hne (Finset.mem_singleton.mpr hzw)) hz'.2)
    have hzv : Membership.mem (G.incWalls v) z := hw1.2.2 hzx_er
    have hcm : Membership.mem (Inter.inter (G.incWalls u) (G.incWalls v)) z :=
      Finset.mem_inter.mpr (And.intro hz'.1 hzv)
    rw [hc] at hcm
    exact Finset.notMem_empty z hcm
  have hcard_le : (Inter.inter (G.incWalls u) (G.incWalls x)).card <= 1 :=
    le_trans (Finset.card_le_card hinter_sub) (by rw [Finset.card_singleton])
  let nu1 := GammaNode.mkTypeA G hc
  let nu2 := GammaNode.mkPair G hux_ne hcard_le
  have hno3 : forall z : G.Wall, Not (G.inc u z /\ G.inc v z /\ G.inc x z) := fun z hz => by
    have hcm : Membership.mem (Inter.inter (G.incWalls u) (G.incWalls v)) z :=
      Finset.mem_inter.mpr (And.intro (G.mem_incWalls.mpr hz.1) (G.mem_incWalls.mpr hz.2.1))
    rw [hc] at hcm
    exact Finset.notMem_empty z hcm
  have hgp : GammaAdj G nu1 nu2 := Exists.intro u (Exists.intro v (Exists.intro x
    (And.intro hvx (And.intro rfl (And.intro rfl hno3)))))
  have hchar := gammaAdj_pivot_char hvx (rfl : nu1.1 = {u, v}) (rfl : nu2.1 = {u, x}) hno3
  have harc_eq : arcWallSet G nu1 nu2 = (Union.union (G.incWalls u) (G.incWalls v)).erase w := by
    rw [hchar.2.2.2.2.2.2.2.1, <- G.erase_eq_inter_of_adj hvx hw.2.1 hw.2.2.1]
    have hwnot_u : Not (Membership.mem (G.incWalls u) w) := by
      intro hwu
      have hcm : Membership.mem (Inter.inter (G.incWalls u) (G.incWalls v)) w :=
        Finset.mem_inter.mpr (And.intro hwu (G.mem_incWalls.mpr hw.2.1))
      rw [hc] at hcm; exact Finset.notMem_empty w hcm
    rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hwnot_u]
  exact Exists.intro nu2 (And.intro rfl (And.intro hgp (Exists.intro w
    (And.intro hw.2.1 (And.intro hw.2.2.1 harc_eq)))))

/-- Lemma 2.3 (i): Every type-A node `nu = {u, v}` has degree `2 * G.dim` in `Gamma(G)`,
connecting to `{u, x}` (`G.adj v x`) and `{y, v}` (`G.adj u y`), and all `2 * G.dim` incident
arcs have distinct wall sets each obtained by deleting one wall from `G.incWalls u union G.incWalls v`. -/
theorem gamma_typeA_arcs {G : SimpleIncidence} {nu : GammaNode G} (htA : nu.isTypeA)
    {u v : G.Node} (huv : nu.1 = ({u, v} : Finset G.Node)) :
    G.ComplementaryNodes u v /\
    (forall mu : GammaNode G, GammaAdj G nu mu <->
      (Exists fun x : G.Node => G.adj v x /\ mu.1 = ({u, x} : Finset G.Node)) \/
      (Exists fun y : G.Node => G.adj u y /\ mu.1 = ({y, v} : Finset G.Node))) /\
    (Finset.univ.filter (fun mu => GammaAdj G nu mu)).card = 2 * G.dim /\
    (forall mu1 mu2 : GammaNode G, GammaAdj G nu mu1 -> GammaAdj G nu mu2 ->
      arcWallSet G nu mu1 = arcWallSet G nu mu2 -> mu1 = mu2) := by
  have hc : G.ComplementaryNodes u v := by
    have h0 : (G.commonWalls nu.1).card = 0 := htA
    rw [huv, G.commonWalls_pair] at h0
    exact Finset.card_eq_zero.mp h0
  have hnu_eq : nu = GammaNode.mkTypeA G hc := Subtype.ext huv
  have hiff : forall mu : GammaNode G, GammaAdj G nu mu <->
      (Exists fun x : G.Node => G.adj v x /\ mu.1 = ({u, x} : Finset G.Node)) \/
      (Exists fun y : G.Node => G.adj u y /\ mu.1 = ({y, v} : Finset G.Node)) := by
    intro mu
    constructor
    . intro hadj
      cases hadj with | intro p h1 => cases h1 with | intro a h2 => cases h2 with | intro b h3 =>
      have hpa : ({p, a} : Finset G.Node) = {u, v} := h3.2.1.symm.trans huv
      have hp_mem : Membership.mem ({u, v} : Finset G.Node) p := by
        rw [<- hpa]; exact Finset.mem_insert_self p _
      rcases Finset.mem_insert.mp hp_mem with hpu | hpv
      . have ha_eq : a = v := by
          have ha_mem : Membership.mem ({u, v} : Finset G.Node) a := by
            rw [<- hpa]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self a))
          rcases Finset.mem_insert.mp ha_mem with hau | hav
          . exfalso
            have hc1 : ({p, a} : Finset G.Node).card = 2 := by rw [<- h3.2.1]; exact nu.2.1
            rw [hpu, hau, Finset.pair_eq_singleton, Finset.card_singleton] at hc1; omega
          . exact Finset.mem_singleton.mp hav
        rw [hpu, ha_eq] at h3
        exact Or.inl (Exists.intro b (And.intro h3.1 h3.2.2.1))
      . have hpv' : p = v := Finset.mem_singleton.mp hpv
        have ha_eq : a = u := by
          have ha_mem : Membership.mem ({u, v} : Finset G.Node) a := by
            rw [<- hpa]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self a))
          rcases Finset.mem_insert.mp ha_mem with hau | hav
          . exact hau
          . exfalso
            have hc1 : ({p, a} : Finset G.Node).card = 2 := by rw [<- h3.2.1]; exact nu.2.1
            rw [hpv', Finset.mem_singleton.mp hav, Finset.pair_eq_singleton,
              Finset.card_singleton] at hc1; omega
        rw [hpv', ha_eq] at h3
        exact Or.inr (Exists.intro b (And.intro h3.1 (by rw [h3.2.2.1, Finset.pair_comm])))
    . intro hor
      rcases hor with horx | hory
      . cases horx with | intro x hx =>
        cases hx with | intro hvx hmu =>
        cases gamma_typeA_step hc hvx with | intro mu' hmu' =>
        have heq : mu = mu' := Subtype.ext (hmu.trans hmu'.1.symm)
        rw [hnu_eq, heq]; exact hmu'.2.1
      . cases hory with | intro y hy =>
        cases hy with | intro huy hmu =>
        have hcvu : G.ComplementaryNodes v u := by
          change Inter.inter (G.incWalls v) (G.incWalls u) = _; rw [Finset.inter_comm]; exact hc
        cases gamma_typeA_step hcvu huy with | intro mu' hmu' =>
        have heq : mu = mu' := Subtype.ext (hmu.trans (by rw [hmu'.1, Finset.pair_comm]))
        have hnu_eq' : nu = GammaNode.mkTypeA G hcvu :=
          Subtype.ext (huv.trans (Finset.pair_comm u v))
        rw [hnu_eq', heq]; exact hmu'.2.1
  have harc_char : forall mu : GammaNode G, GammaAdj G nu mu ->
      Exists fun w : G.Wall =>
        Membership.mem (Union.union (G.incWalls u) (G.incWalls v)) w /\
        arcWallSet G nu mu = (Union.union (G.incWalls u) (G.incWalls v)).erase w /\
        ((Membership.mem (G.incWalls v) w /\ Exists fun x : G.Node =>
            G.adj v x /\ Not (G.inc x w) /\ mu.1 = ({u, x} : Finset G.Node)) \/
         (Membership.mem (G.incWalls u) w /\ Exists fun y : G.Node =>
            G.adj u y /\ Not (G.inc y w) /\ mu.1 = ({y, v} : Finset G.Node))) := by
    intro mu hmu
    rcases (hiff mu).mp hmu with horx | hory
    . cases horx with | intro x hx =>
      cases hx with | intro hvx hmu_eq =>
      cases gamma_typeA_step hc hvx with | intro mu' hmu' =>
      have heq : mu = mu' := Subtype.ext (hmu_eq.trans hmu'.1.symm)
      cases hmu'.2.2 with | intro w hw =>
      refine Exists.intro w (And.intro (Finset.mem_union_right _ (G.mem_incWalls.mpr hw.1))
        (And.intro (by rw [hnu_eq, heq]; exact hw.2.2) (Or.inl (And.intro (G.mem_incWalls.mpr hw.1)
          (Exists.intro x (And.intro hvx (And.intro hw.2.1 hmu_eq)))))))
    . cases hory with | intro y hy =>
      cases hy with | intro huy hmu_eq =>
      have hcvu : G.ComplementaryNodes v u := by
        change Inter.inter (G.incWalls v) (G.incWalls u) = _; rw [Finset.inter_comm]; exact hc
      cases gamma_typeA_step hcvu huy with | intro mu' hmu' =>
      have heq : mu = mu' := Subtype.ext (hmu_eq.trans (by rw [hmu'.1, Finset.pair_comm]))
      have hnu_eq' : nu = GammaNode.mkTypeA G hcvu := Subtype.ext (huv.trans (Finset.pair_comm u v))
      cases hmu'.2.2 with | intro w hw =>
      refine Exists.intro w (And.intro (Finset.mem_union_left _ (G.mem_incWalls.mpr hw.1))
        (And.intro (by rw [hnu_eq', heq, Finset.union_comm]; exact hw.2.2) (Or.inr (And.intro (G.mem_incWalls.mpr hw.1)
          (Exists.intro y (And.intro huy (And.intro hw.2.1 hmu_eq)))))))
  have hinj_arc : forall mu1 mu2 : GammaNode G, GammaAdj G nu mu1 -> GammaAdj G nu mu2 ->
      arcWallSet G nu mu1 = arcWallSet G nu mu2 -> mu1 = mu2 := by
    intro mu1 mu2 h1 h2 heq_arc
    cases harc_char mu1 h1 with | intro w1 hw1 =>
    cases harc_char mu2 h2 with | intro w2 hw2 =>
    have hw_eq : w1 = w2 := by
      have hm1 : Not (Membership.mem ((Union.union (G.incWalls u) (G.incWalls v)).erase w1) w1) :=
        Finset.notMem_erase w1 _
      rw [<- hw1.2.1, heq_arc, hw2.2.1] at hm1
      by_contra hne
      exact hm1 (Finset.mem_erase.mpr (And.intro hne hw1.1))
    rw [<- hw_eq] at hw2
    rcases hw1.2.2 with hw1v | hw1u
    . cases hw1v with | intro hv1 hx1p =>
      cases hx1p with | intro x1 hx1 =>
      rcases hw2.2.2 with hw2v | hw2u
      . cases hw2v with | intro _ hx2p =>
        cases hx2p with | intro x2 hx2 =>
        have hx12 : x1 = x2 := G.adj_eq_of_same_drop hx1.1 hx2.1 (G.mem_incWalls.mp hv1) hx1.2.1 hx2.2.1
        exact Subtype.ext (hx1.2.2.trans (by rw [hx12]; exact hx2.2.2.symm))
      . cases hw2u with | intro hu2 _ =>
        exfalso
        have hcm : Membership.mem (Inter.inter (G.incWalls u) (G.incWalls v)) w1 :=
          Finset.mem_inter.mpr (And.intro hu2 hv1)
        rw [hc] at hcm; exact Finset.notMem_empty w1 hcm
    . cases hw1u with | intro hu1 hy1p =>
      cases hy1p with | intro y1 hy1 =>
      rcases hw2.2.2 with hw2v | hw2u
      . cases hw2v with | intro hv2 _ =>
        exfalso
        have hcm : Membership.mem (Inter.inter (G.incWalls u) (G.incWalls v)) w1 :=
          Finset.mem_inter.mpr (And.intro hu1 hv2)
        rw [hc] at hcm; exact Finset.notMem_empty w1 hcm
      . cases hw2u with | intro _ hy2p =>
        cases hy2p with | intro y2 hy2 =>
        have hy12 : y1 = y2 := G.adj_eq_of_same_drop hy1.1 hy2.1 (G.mem_incWalls.mp hu1) hy1.2.1 hy2.2.1
        exact Subtype.ext (hy1.2.2.trans (by rw [hy12]; exact hy2.2.2.symm))
  have hdeg : (Finset.univ.filter (fun mu => GammaAdj G nu mu)).card = 2 * G.dim := by
    let gNbrs := Finset.univ.filter (fun mu => GammaAdj G nu mu)
    let U := Union.union (G.incWalls u) (G.incWalls v)
    have hdisj_uv : Disjoint (G.incWalls u) (G.incWalls v) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hc
    have hU_card : U.card = 2 * G.dim := by
      dsimp only [U]
      rw [Finset.card_union_of_disjoint hdisj_uv, G.card_incWalls u, G.card_incWalls v]
      omega
    have hcard_bij : gNbrs.card = U.card := by
      refine Finset.card_bij (fun mu hmu => (harc_char mu (Finset.mem_filter.mp hmu).2).choose)
        (fun mu hmu => (harc_char mu (Finset.mem_filter.mp hmu).2).choose_spec.1)
        (fun mu1 h1 mu2 h2 heq_w => ?_) (fun w hw => ?_)
      . have hs1 := (harc_char mu1 (Finset.mem_filter.mp h1).2).choose_spec
        have hs2 := (harc_char mu2 (Finset.mem_filter.mp h2).2).choose_spec
        have heq_a : arcWallSet G nu mu1 = arcWallSet G nu mu2 := by
          rw [hs1.2.1, hs2.2.1, heq_w]
        exact hinj_arc mu1 mu2 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 heq_a
      . rcases Finset.mem_union.mp hw with hwu | hwv
        . cases G.unique_swap u w (G.mem_incWalls.mp hwu) with | intro y hy =>
          have hcvu : G.ComplementaryNodes v u := by
            change Inter.inter (G.incWalls v) (G.incWalls u) = _; rw [Finset.inter_comm]; exact hc
          cases gamma_typeA_step hcvu hy.1.1 with | intro mu hmu =>
          have hnu_eq' : nu = GammaNode.mkTypeA G hcvu := Subtype.ext (huv.trans (Finset.pair_comm u v))
          have hmu_adj : GammaAdj G nu mu := by rw [hnu_eq']; exact hmu.2.1
          refine Exists.intro mu (Exists.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ mu) hmu_adj)) ?_)
          have hsp := (harc_char mu hmu_adj).choose_spec
          have hw_mu : arcWallSet G nu mu = U.erase w := by
            cases hmu.2.2 with | intro w' hw' =>
            have hww' : w = w' := by
              cases G.adj_unique_drop_wall hy.1.1 with | intro w0 hw0 =>
              exact (hw0.2.2.2 w (G.mem_incWalls.mp hwu) hy.1.2).trans
                (hw0.2.2.2 w' hw'.1 hw'.2.1).symm
            dsimp only [U] at *
            rw [hnu_eq', hww', Finset.union_comm (G.incWalls u) (G.incWalls v)]
            exact hw'.2.2
          have hm1 : Not (Membership.mem (U.erase ((harc_char mu hmu_adj).choose)) w) := by
            rw [<- hsp.2.1, hw_mu]; exact Finset.notMem_erase w U
          by_contra hne
          exact hm1 (Finset.mem_erase.mpr (And.intro (Ne.symm hne) hw))
        . cases G.unique_swap v w (G.mem_incWalls.mp hwv) with | intro x hx =>
          cases gamma_typeA_step hc hx.1.1 with | intro mu hmu =>
          have hmu_adj : GammaAdj G nu mu := by rw [hnu_eq]; exact hmu.2.1
          refine Exists.intro mu (Exists.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ mu) hmu_adj)) ?_)
          have hsp := (harc_char mu hmu_adj).choose_spec
          have hw_mu : arcWallSet G nu mu = U.erase w := by
            cases hmu.2.2 with | intro w' hw' =>
            have hww' : w = w' := by
              cases G.adj_unique_drop_wall hx.1.1 with | intro w0 hw0 =>
              exact (hw0.2.2.2 w (G.mem_incWalls.mp hwv) hx.1.2).trans
                (hw0.2.2.2 w' hw'.1 hw'.2.1).symm
            rw [hnu_eq, hww']; exact hw'.2.2
          have hm1 : Not (Membership.mem (U.erase ((harc_char mu hmu_adj).choose)) w) := by
            rw [<- hsp.2.1, hw_mu]; exact Finset.notMem_erase w U
          by_contra hne
          exact hm1 (Finset.mem_erase.mpr (And.intro (Ne.symm hne) hw))
    exact hcard_bij.trans hU_card
  exact And.intro hc (And.intro hiff (And.intro hdeg hinj_arc))

/-- Helper: for a type-B pair `{u, v}` with unique common wall `F`, moving `v` along its
unique adjacent edge leaving `F` yields an adjacent type-A or type-B node `{u, x}` with
`arcWallSet = G.incWalls u union G.incWalls v`. -/
theorem gamma_typeB_step {G : SimpleIncidence} {u v : G.Node} {F : G.Wall}
    (hne : Not (u = v)) (hinter : Inter.inter (G.incWalls u) (G.incWalls v) = ({F} : Finset G.Wall))
    {x : G.Node} (hvx : G.adj v x) (hnx : Not (G.inc x F)) :
    Exists fun nu2 : GammaNode G =>
      nu2.1 = ({u, x} : Finset G.Node) /\
      GammaAdj G (GammaNode.mkPair G hne (by rw [hinter, Finset.card_singleton])) nu2 /\
      arcWallSet G (GammaNode.mkPair G hne (by rw [hinter, Finset.card_singleton])) nu2 =
        Union.union (G.incWalls u) (G.incWalls v) := by
  have hFu : G.inc u F := by
    have hm : Membership.mem (Inter.inter (G.incWalls u) (G.incWalls v)) F := by
      rw [hinter]; exact Finset.mem_singleton_self F
    exact G.mem_incWalls.mp (Finset.mem_inter.mp hm).1
  have hFv : G.inc v F := by
    have hm : Membership.mem (Inter.inter (G.incWalls u) (G.incWalls v)) F := by
      rw [hinter]; exact Finset.mem_singleton_self F
    exact G.mem_incWalls.mp (Finset.mem_inter.mp hm).2
  have hux_ne : Not (u = x) := fun heq => hnx (by rw [<- heq]; exact hFu)
  cases G.adj_unique_drop_wall (G.adj_symm hvx) with | intro w1 hw1 =>
  have hsub_er : (G.incWalls x).erase w1 <= G.incWalls v :=
    G.erase_drop_subset_adj (G.adj_symm hvx) hw1.2.1 hw1.2.2.1
  have hinter_sub : Inter.inter (G.incWalls u) (G.incWalls x) <= ({w1} : Finset G.Wall) := by
    intro z hz
    have hz' := Finset.mem_inter.mp hz
    by_contra hne_w
    have hzx : Membership.mem ((G.incWalls x).erase w1) z :=
      Finset.mem_erase.mpr (And.intro (fun h => hne_w (Finset.mem_singleton.mpr h)) hz'.2)
    have hzv : Membership.mem (G.incWalls v) z := hsub_er hzx
    have hzm : Membership.mem (Inter.inter (G.incWalls u) (G.incWalls v)) z :=
      Finset.mem_inter.mpr (And.intro hz'.1 hzv)
    rw [hinter, Finset.mem_singleton] at hzm
    exact hnx (by rw [<- hzm]; exact G.mem_incWalls.mp hz'.2)
  have hcard_le : (Inter.inter (G.incWalls u) (G.incWalls x)).card <= 1 :=
    le_trans (Finset.card_le_card hinter_sub) (by rw [Finset.card_singleton])
  let nu1 := GammaNode.mkPair G hne (by rw [hinter, Finset.card_singleton])
  let nu2 := GammaNode.mkPair G hux_ne hcard_le
  have hno3 : forall z : G.Wall, Not (G.inc u z /\ G.inc v z /\ G.inc x z) := fun z hz => by
    have hzm : Membership.mem (Inter.inter (G.incWalls u) (G.incWalls v)) z :=
      Finset.mem_inter.mpr (And.intro (G.mem_incWalls.mpr hz.1) (G.mem_incWalls.mpr hz.2.1))
    rw [hinter, Finset.mem_singleton] at hzm
    exact hnx (by rw [<- hzm]; exact hz.2.2)
  have hadj_g : GammaAdj G nu1 nu2 := Exists.intro u (Exists.intro v (Exists.intro x
    (And.intro hvx (And.intro rfl (And.intro rfl hno3)))))
  have hchar := gammaAdj_pivot_char hvx (rfl : nu1.1 = {u, v}) (rfl : nu2.1 = {u, x}) hno3
  have harc_eq : arcWallSet G nu1 nu2 = Union.union (G.incWalls u) (G.incWalls v) := by
    rw [hchar.2.2.2.2.2.2.2.1, <- G.erase_eq_inter_of_adj hvx hFv hnx]
    ext z
    simp only [Finset.mem_union, Finset.mem_erase, G.mem_incWalls]
    constructor
    . intro hz; rcases hz with hz | hz; exact Or.inl hz; exact Or.inr hz.2
    . intro hz; rcases hz with hz | hz; exact Or.inl hz
      by_cases hzF : z = F
      . exact Or.inl (by rw [hzF]; exact hFu)
      . exact Or.inr (And.intro hzF hz)
  exact Exists.intro nu2 (And.intro rfl (And.intro hadj_g harc_eq))

/-- Lemma 2.3 (ii): Every type-B node `nu = {u, v}` with unique common wall `F` has degree `2`
in `Gamma(G)`, joining `nu` to `{u, x}` and `{y, v}` (`x` unique neighbor of `v` outside `F`,
`y` unique neighbor of `u` outside `F`), and both incident arcs share the identical wall set
`G.incWalls u union G.incWalls v`. -/
theorem gamma_typeB_arcs {G : SimpleIncidence} {nu : GammaNode G} (htB : nu.isTypeB)
    {u v : G.Node} (huv : nu.1 = ({u, v} : Finset G.Node)) :
    Exists fun F : G.Wall => Exists fun mux : GammaNode G => Exists fun muy : GammaNode G =>
      Inter.inter (G.incWalls u) (G.incWalls v) = ({F} : Finset G.Wall) /\
      G.inc u F /\ G.inc v F /\
      Not (mux = muy) /\
      (Exists fun x : G.Node => G.adj v x /\ Not (G.inc x F) /\ mux.1 = ({u, x} : Finset G.Node)) /\
      (Exists fun y : G.Node => G.adj u y /\ Not (G.inc y F) /\ muy.1 = ({y, v} : Finset G.Node)) /\
      (forall mu : GammaNode G, GammaAdj G nu mu <-> mu = mux \/ mu = muy) /\
      (Finset.univ.filter (fun mu => GammaAdj G nu mu)).card = 2 /\
      arcWallSet G nu mux = Union.union (G.incWalls u) (G.incWalls v) /\
      arcWallSet G nu muy = Union.union (G.incWalls u) (G.incWalls v) := by
  have hne_uv : Not (u = v) := by
    intro heq
    have hc : ({u, v} : Finset G.Node).card = 2 := by rw [<- huv]; exact nu.2.1
    rw [heq, Finset.pair_eq_singleton, Finset.card_singleton] at hc; omega
  have hcard1 : (Inter.inter (G.incWalls u) (G.incWalls v)).card = 1 := by
    have h1 : (G.commonWalls nu.1).card = 1 := htB
    rwa [huv, G.commonWalls_pair] at h1
  cases Finset.card_eq_one.mp hcard1 with | intro F hF =>
  have hFm : Membership.mem (Inter.inter (G.incWalls u) (G.incWalls v)) F := by
    rw [hF]; exact Finset.mem_singleton_self F
  have hFu : G.inc u F := G.mem_incWalls.mp (Finset.mem_inter.mp hFm).1
  have hFv : G.inc v F := G.mem_incWalls.mp (Finset.mem_inter.mp hFm).2
  have hnu_eq : nu = GammaNode.mkPair G hne_uv (by rw [hF, Finset.card_singleton]) := Subtype.ext huv
  cases G.unique_swap v F hFv with | intro x hx =>
  cases G.unique_swap u F hFu with | intro y hy =>
  cases gamma_typeB_step hne_uv hF hx.1.1 hx.1.2 with | intro mux hmux =>
  have hFvu : Inter.inter (G.incWalls v) (G.incWalls u) = ({F} : Finset G.Wall) := by
    rw [Finset.inter_comm]; exact hF
  cases gamma_typeB_step (Ne.symm hne_uv) hFvu hy.1.1 hy.1.2 with | intro muy hmuy =>
  have hnu_eq' : nu = GammaNode.mkPair G (Ne.symm hne_uv) (by rw [hFvu, Finset.card_singleton]) :=
    Subtype.ext (huv.trans (Finset.pair_comm u v))
  have hmuy_eq : muy.1 = ({y, v} : Finset G.Node) := hmuy.1.trans (Finset.pair_comm v y)
  have hne_mu : Not (mux = muy) := by
    intro heq
    have hs : ({u, x} : Finset G.Node) = {y, v} := by rw [<- hmux.1, <- hmuy_eq, heq]
    have hu_mem : Membership.mem ({y, v} : Finset G.Node) u := by
      rw [<- hs]; exact Finset.mem_insert_self u _
    rcases Finset.mem_insert.mp hu_mem with huy_eq | huv_eq
    . exact hy.1.2 (by rw [<- huy_eq]; exact hFu)
    . exact hne_uv (Finset.mem_singleton.mp huv_eq)
  have hiff : forall mu : GammaNode G, GammaAdj G nu mu <-> mu = mux \/ mu = muy := by
    intro mu
    constructor
    . intro hadj
      cases hadj with | intro p h1 => cases h1 with | intro a h2 => cases h2 with | intro b h3 =>
      have hpa : ({p, a} : Finset G.Node) = {u, v} := h3.2.1.symm.trans huv
      have hp_mem : Membership.mem ({u, v} : Finset G.Node) p := by
        rw [<- hpa]; exact Finset.mem_insert_self p _
      rcases Finset.mem_insert.mp hp_mem with hpu | hpv
      . have ha_eq : a = v := by
          have ha_mem : Membership.mem ({u, v} : Finset G.Node) a := by
            rw [<- hpa]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self a))
          rcases Finset.mem_insert.mp ha_mem with hau | hav
          . exfalso
            have hc1 : ({p, a} : Finset G.Node).card = 2 := by rw [<- h3.2.1]; exact nu.2.1
            rw [hpu, hau, Finset.pair_eq_singleton, Finset.card_singleton] at hc1; omega
          . exact Finset.mem_singleton.mp hav
        rw [hpu, ha_eq] at h3
        have hbF : Not (G.inc b F) := fun hbF => h3.2.2.2 F (And.intro hFu (And.intro hFv hbF))
        have hbx : b = x := hx.2 b h3.1 hbF
        exact Or.inl (Subtype.ext (h3.2.2.1.trans (by rw [hbx, hmux.1])))
      . have hpv' : p = v := Finset.mem_singleton.mp hpv
        have ha_eq : a = u := by
          have ha_mem : Membership.mem ({u, v} : Finset G.Node) a := by
            rw [<- hpa]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self a))
          rcases Finset.mem_insert.mp ha_mem with hau | hav
          . exact hau
          . exfalso
            have hc1 : ({p, a} : Finset G.Node).card = 2 := by rw [<- h3.2.1]; exact nu.2.1
            rw [hpv', Finset.mem_singleton.mp hav, Finset.pair_eq_singleton,
              Finset.card_singleton] at hc1; omega
        rw [hpv', ha_eq] at h3
        have hbF : Not (G.inc b F) := fun hbF => h3.2.2.2 F (And.intro hFv (And.intro hFu hbF))
        have hby : b = y := hy.2 b h3.1 hbF
        exact Or.inr (Subtype.ext (h3.2.2.1.trans (by rw [hby, hmuy_eq, Finset.pair_comm])))
    . intro hor
      rcases hor with rfl | rfl
      . rw [hnu_eq]; exact hmux.2.1
      . rw [hnu_eq']; exact hmuy.2.1
  have hdeg : (Finset.univ.filter (fun mu => GammaAdj G nu mu)).card = 2 := by
    have heq_f : Finset.univ.filter (fun mu => GammaAdj G nu mu) = ({mux, muy} : Finset (GammaNode G)) := by
      ext mu; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hiff]
    rw [heq_f, Finset.card_pair hne_mu]
  refine Exists.intro F (Exists.intro mux (Exists.intro muy (And.intro hF (And.intro hFu
    (And.intro hFv (And.intro hne_mu (And.intro (Exists.intro x (And.intro hx.1.1 (And.intro hx.1.2 hmux.1)))
      (And.intro (Exists.intro y (And.intro hy.1.1 (And.intro hy.1.2 hmuy_eq)))
        (And.intro hiff (And.intro hdeg (And.intro ?_ ?_)))))))))))
  . rw [hnu_eq]; exact hmux.2.2
  . rw [hnu_eq', Finset.union_comm]; exact hmuy.2.2

/-- Non-backtracking, duplicate-free walk through type-B nodes in `Gamma(G)` starting from
a type-A node `nu0` along an initial arc with wall set `Phi`. -/
private inductive ValidBWalk (G : SimpleIncidence) (Phi : Finset G.Wall) (nu0 : GammaNode G) :
    List (GammaNode G) -> GammaNode G -> GammaNode G -> Prop where
  | start (mu1 : GammaNode G) :
      GammaAdj G nu0 mu1 -> arcWallSet G nu0 mu1 = Phi -> Not (mu1 = nu0) ->
      ValidBWalk G Phi nu0 [nu0] mu1 nu0
  | step {hist : List (GammaNode G)} {prev cur nxt : GammaNode G} :
      ValidBWalk G Phi nu0 hist cur prev -> cur.isTypeB ->
      GammaAdj G cur nxt -> Not (nxt = prev) -> Not (Membership.mem hist nxt) -> Not (nxt = cur) ->
      ValidBWalk G Phi nu0 (cur :: hist) nxt cur

private theorem gamma_typeB_pair_props {G : SimpleIncidence} {z a b : GammaNode G}
    (hzB : z.isTypeB) (hza : GammaAdj G z a) (hzb : GammaAdj G z b) (hab : Not (a = b)) :
    arcWallSet G a z = arcWallSet G z b /\
    forall c : GammaNode G, GammaAdj G z c -> c = a \/ c = b := by
  cases z.exists_pair with | intro u hu => cases hu with | intro v huv =>
  cases gamma_typeB_arcs hzB huv.2 with | intro _ hw0 =>
  cases hw0 with | intro mux hw1 => cases hw1 with | intro muy hw2 =>
  have hadj_iff := hw2.2.2.2.2.2.2.1
  have harc_x := hw2.2.2.2.2.2.2.2.2.1
  have harc_y := hw2.2.2.2.2.2.2.2.2.2
  have h1 : a = mux \/ a = muy := (hadj_iff a).mp hza
  have h2 : b = mux \/ b = muy := (hadj_iff b).mp hzb
  refine And.intro ?_ (fun c hzc => ?_)
  . rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    . exact False.elim (hab rfl)
    . rw [arcWallSet_symm, harc_x, harc_y]
    . rw [arcWallSet_symm, harc_y, harc_x]
    . exact False.elim (hab rfl)
  . rcases (hadj_iff c).mp hzc with rfl | rfl <;> rcases h1 with rfl | rfl <;>
    rcases h2 with rfl | rfl
    . exact Or.inl rfl
    . exact Or.inl rfl
    . exact Or.inr rfl
    . exact False.elim (hab rfl)
    . exact False.elim (hab rfl)
    . exact Or.inr rfl
    . exact Or.inl rfl
    . exact Or.inr rfl

private theorem validBWalk_props {G : SimpleIncidence} {Phi : Finset G.Wall} {nu0 : GammaNode G}
    (htA0 : nu0.isTypeA) {hist : List (GammaNode G)} {cur prev : GammaNode G}
    (hw : ValidBWalk G Phi nu0 hist cur prev) :
    GammaAdj G prev cur /\ arcWallSet G prev cur = Phi /\
    Not (Membership.mem hist cur) /\ Not (cur = prev) /\
    Membership.mem hist nu0 /\ Membership.mem hist prev /\ hist.Nodup /\
    (forall z, Membership.mem hist z -> Not (z = nu0) -> Not (z = prev) ->
      z.isTypeB /\ Exists fun a : GammaNode G => Exists fun b : GammaNode G =>
        Not (a = b) /\ GammaAdj G z a /\ GammaAdj G z b /\
        Membership.mem hist a /\ Membership.mem hist b) /\
    (forall _hsub : Not (prev = nu0),
      prev.isTypeB /\ Exists fun p2 : GammaNode G =>
        GammaAdj G prev p2 /\ Not (p2 = cur) /\ Membership.mem hist p2) /\
    (forall mu1 : GammaNode G, hist.length >= 2 ->
      GammaAdj G nu0 mu1 -> arcWallSet G nu0 mu1 = Phi -> Membership.mem hist mu1) := by
  induction hw with
  | start mu1 hadj harc hne =>
    refine And.intro hadj (And.intro harc (And.intro (fun hm => hne (List.mem_singleton.mp hm))
      (And.intro hne (And.intro (List.mem_singleton.mpr rfl) (And.intro (List.mem_singleton.mpr rfl)
        (And.intro (List.nodup_singleton nu0) (And.intro ?_ (And.intro ?_ ?_))))))))
    . intro z hz hnu _; exact False.elim (hnu (List.mem_singleton.mp hz))
    . intro hne0; exact False.elim (hne0 rfl)
    . intro mu hlen _ _; simp only [List.length_singleton] at hlen; omega
  | @step hist prev cur nxt hw' hcurB hadj_cn hnp hnot_mem hnc ih =>
    have hpre : forall hne0 : Not (prev = nu0),
        prev.isTypeB /\ Exists fun p2 => GammaAdj G prev p2 /\ Not (p2 = cur) /\ Membership.mem hist p2 :=
      ih.2.2.2.2.2.2.2.2.1
    refine And.intro hadj_cn (And.intro ?_ (And.intro ?_ (And.intro hnc
      (And.intro (List.mem_cons_of_mem cur ih.2.2.2.2.1) (And.intro List.mem_cons_self
        (And.intro (List.nodup_cons.mpr (And.intro ih.2.2.1 ih.2.2.2.2.2.2.1))
          (And.intro ?_ (And.intro ?_ ?_))))))))
    . have hbp := gamma_typeB_pair_props hcurB (gammaAdj_symm ih.1) hadj_cn (Ne.symm hnp)
      rw [<- hbp.1]; exact ih.2.1
    . intro hm
      rcases List.mem_cons.mp hm with rfl | hm'
      . exact hnc rfl
      . exact hnot_mem hm'
    . intro z hz hznu hzc
      rcases List.mem_cons.mp hz with rfl | hz'
      . exact False.elim (hzc rfl)
      . by_cases hzp : z = prev
        . rw [hzp] at hznu; rw [hzp]
          cases hpre hznu with | intro hpB hp2 => cases hp2 with | intro p2 hp2_sp =>
          refine And.intro hpB (Exists.intro cur (Exists.intro p2
            (And.intro (Ne.symm hp2_sp.2.1) (And.intro ih.1 (And.intro hp2_sp.1
              (And.intro List.mem_cons_self (List.mem_cons_of_mem cur hp2_sp.2.2)))))))
        . have hih := ih.2.2.2.2.2.2.2.1 z hz' hznu hzp
          cases hih.2 with | intro a ha => cases ha with | intro b hab =>
          exact And.intro hih.1 (Exists.intro a (Exists.intro b (And.intro hab.1
            (And.intro hab.2.1 (And.intro hab.2.2.1 (And.intro (List.mem_cons_of_mem cur hab.2.2.2.1)
              (List.mem_cons_of_mem cur hab.2.2.2.2)))))))
    . intro _
      exact And.intro hcurB (Exists.intro prev (And.intro (gammaAdj_symm ih.1)
        (And.intro (Ne.symm hnp) (List.mem_cons_of_mem cur ih.2.2.2.2.2.1))))
    . intro mu1 hlen hmu1 harc1
      by_cases hlen1 : hist.length >= 2
      . exact List.mem_cons_of_mem cur (ih.2.2.2.2.2.2.2.2.2 mu1 hlen1 hmu1 harc1)
      . have hlen_ge1 : hist.length >= 1 := List.length_pos_of_mem ih.2.2.2.2.1
        have hlen_eq : hist.length = 1 := by omega
        cases List.length_eq_one_iff.mp hlen_eq with | intro x hx =>
        have hmem0 := ih.2.2.2.2.1
        have hmemp := ih.2.2.2.2.2.1
        rw [hx] at hmem0 hmemp
        have hp_nu : prev = nu0 := (List.mem_singleton.mp hmemp).trans (List.mem_singleton.mp hmem0).symm
        have hcp' : GammaAdj G nu0 cur := by rw [<- hp_nu]; exact ih.1
        have harc_c : arcWallSet G nu0 cur = Phi := by rw [<- hp_nu]; exact ih.2.1
        cases nu0.exists_pair with | intro u0 hu0 => cases hu0 with | intro v0 huv0 =>
        have hcur_eq : cur = mu1 :=
          (gamma_typeA_arcs htA0 huv0.2).2.2.2 cur mu1 hcp' hmu1 (harc_c.trans harc1.symm)
        exact List.mem_cons.mpr (Or.inl hcur_eq.symm)

/-- Path-following lemma in `Gamma(G)`: starting at any type-A node `nu0` along an adjacent
arc to `mu1`, following the unique forward edges through type-B nodes reaches a distinct
type-A node `nu'` whose incoming arc has the same wall set as `(nu0, mu1)`. -/
theorem gamma_follow_typeB_path {G : SimpleIncidence} {nu0 mu1 : GammaNode G}
    (htA0 : nu0.isTypeA) (hadj0 : GammaAdj G nu0 mu1) :
    Exists fun nu' : GammaNode G => Exists fun prev' : GammaNode G =>
      nu'.isTypeA /\ Not (nu' = nu0) /\ GammaAdj G prev' nu' /\
      arcWallSet G prev' nu' = arcWallSet G nu0 mu1 /\
      (mu1.isTypeB -> Not (prev' = nu0)) := by
  let Phi := arcWallSet G nu0 mu1
  have hne01 : Not (mu1 = nu0) := fun h => by
    rw [h] at hadj0; exact gammaAdj_irrefl nu0 hadj0
  have hmain : forall (k : Nat) (hist : List (GammaNode G)) (cur prev : GammaNode G),
      ValidBWalk G Phi nu0 hist cur prev ->
      Fintype.card (GammaNode G) - hist.length <= k ->
      Exists fun nu' : GammaNode G => Exists fun prev' : GammaNode G =>
        nu'.isTypeA /\ Not (nu' = nu0) /\ GammaAdj G prev' nu' /\ arcWallSet G prev' nu' = Phi := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hist cur prev hw hrem
      rcases cur.typeA_or_typeB.1 with hcurA | hcurB
      . have hprops := validBWalk_props htA0 hw
        have hcur_ne : Not (cur = nu0) := fun heq => hprops.2.2.1 (by rw [heq]; exact hprops.2.2.2.2.1)
        exact Exists.intro cur (Exists.intro prev (And.intro hcurA (And.intro hcur_ne
          (And.intro hprops.1 hprops.2.1))))
      . have hprops := validBWalk_props htA0 hw
        cases cur.exists_pair with | intro u hu => cases hu with | intro v huv =>
        cases gamma_typeB_arcs hcurB huv.2 with | intro _ hw0 =>
        cases hw0 with | intro mux hw1 => cases hw1 with | intro muy hw2 =>
        have hmu_ne := hw2.2.2.2.1
        have hadj_iff := hw2.2.2.2.2.2.2.1
        have hcp : GammaAdj G cur prev := gammaAdj_symm hprops.1
        let nxt := if prev = mux then muy else mux
        have hcn : GammaAdj G cur nxt := by
          dsimp only [nxt]; by_cases hpm : prev = mux
          . simp only [hpm, ite_true]; exact (hadj_iff muy).mpr (Or.inr rfl)
          . simp only [hpm, ite_false]; exact (hadj_iff mux).mpr (Or.inl rfl)
        have hnp : Not (nxt = prev) := by
          dsimp only [nxt]; by_cases hpm : prev = mux
          . simp only [hpm, ite_true]; exact Ne.symm hmu_ne
          . simp only [hpm, ite_false]; exact Ne.symm hpm
        have hnc : Not (nxt = cur) := fun h => by
          rw [h] at hcn; exact gammaAdj_irrefl cur hcn
        have hnot_mem : Not (Membership.mem hist nxt) := by
          intro hm
          by_cases hnu : nxt = nu0
          . have harc_nc : arcWallSet G nu0 cur = Phi := by
              have hbp := gamma_typeB_pair_props hcurB hcp hcn (Ne.symm hnp)
              rw [<- hnu, arcWallSet_symm, <- hbp.1]
              exact hprops.2.1
            have hcn_sym : GammaAdj G nu0 cur := by rw [<- hnu]; exact gammaAdj_symm hcn
            have hcur_ne_mu1 : Not (cur = mu1) := by
              intro hcm
              by_cases hlen2 : hist.length >= 2
              . exact hprops.2.2.1 (by rw [hcm]; exact hprops.2.2.2.2.2.2.2.2.2 mu1 hlen2 hadj0 rfl)
              . have hlen1 : hist.length >= 1 := List.length_pos_of_mem hprops.2.2.2.2.1
                have hlen_eq : hist.length = 1 := by omega
                cases List.length_eq_one_iff.mp hlen_eq with | intro x hx =>
                have hmem0 := hprops.2.2.2.2.1
                have hmemp := hprops.2.2.2.2.2.1
                rw [hx] at hmem0 hmemp
                have hp_eq : prev = nu0 := (List.mem_singleton.mp hmemp).trans (List.mem_singleton.mp hmem0).symm
                exact hnp (hnu.trans hp_eq.symm)
            cases nu0.exists_pair with | intro u0 hu0 => cases hu0 with | intro v0 huv0 =>
            exact hcur_ne_mu1 ((gamma_typeA_arcs htA0 huv0.2).2.2.2 cur mu1 hcn_sym hadj0 harc_nc)
          . have hih := hprops.2.2.2.2.2.2.2.1 nxt hm hnu hnp
            cases hih.2 with | intro a ha => cases ha with | intro b hab =>
            have hbp := gamma_typeB_pair_props hih.1 hab.2.1 hab.2.2.1 hab.1
            rcases hbp.2 cur (gammaAdj_symm hcn) with hca | hcb
            . exact hprops.2.2.1 (by rw [hca]; exact hab.2.2.2.1)
            . exact hprops.2.2.1 (by rw [hcb]; exact hab.2.2.2.2)
        have hstep := ValidBWalk.step hw hcurB hcn hnp hnot_mem hnc
        have hlen_le : (cur :: hist).length <= Fintype.card (GammaNode G) :=
          (validBWalk_props htA0 hstep).2.2.2.2.2.2.1.length_le_card
        have hlt_rem : Fintype.card (GammaNode G) - (cur :: hist).length < k := by
          simp only [List.length_cons] at hlen_le
          simp only [List.length_cons]
          have hpos : 0 < (Fintype.card (GammaNode G) - hist.length) := by omega
          omega
        exact ih _ hlt_rem (cur :: hist) nxt cur hstep le_rfl
  cases hmain (Fintype.card (GammaNode G)) [nu0] mu1 nu0
      (ValidBWalk.start mu1 hadj0 rfl hne01) (Nat.sub_le _ _) with | intro nu' h1 =>
  cases h1 with | intro prev' h2 =>
  refine Exists.intro nu' (Exists.intro prev' (And.intro h2.1 (And.intro h2.2.1
    (And.intro h2.2.2.1 (And.intro h2.2.2.2 (fun hmu1B heq => ?_))))))
  rw [heq] at h2
  cases nu0.exists_pair with | intro u0 hu0 => cases hu0 with | intro v0 huv0 =>
  have hnu'_eq : nu' = mu1 :=
    (gamma_typeA_arcs htA0 huv0.2).2.2.2 nu' mu1 h2.2.2.1 hadj0 h2.2.2.2
  rw [hnu'_eq] at h2
  exact mu1.typeA_or_typeB.2 (And.intro h2.1 hmu1B)

/-- Theorem 2.1 (abstract `SimpleIncidence` core): if `G` has a complementary node pair
`(u, v)`, then `G` has two vertex-disjoint complementary pairs `{u1, v1}` and `{u2, v2}`
(`4` distinct nodes). -/
theorem simpleIncidence_two_disjoint_complementary (G : SimpleIncidence)
    {u v : G.Node} (hc : G.ComplementaryNodes u v) :
    Exists fun u1 : G.Node => Exists fun v1 : G.Node =>
      Exists fun u2 : G.Node => Exists fun v2 : G.Node =>
        G.ComplementaryNodes u1 v1 /\ G.ComplementaryNodes u2 v2 /\
        Disjoint ({u1, v1} : Finset G.Node) {u2, v2} := by
  have hwalk_trans : forall z : G.Node, AdjPath G.adj u z ->
      Not (G.ComplementaryNodes z v) ->
      Exists fun a : G.Node => Exists fun b : G.Node =>
        G.adj a b /\ G.ComplementaryNodes a v /\ Not (G.ComplementaryNodes b v) := by
    intro z hp
    induction hp with
    | refl => intro hnot; exact False.elim (hnot hc)
    | @tail y z _ hyz ih =>
      intro hz
      by_cases hcy : G.ComplementaryNodes y v
      . exact Exists.intro y (Exists.intro z (And.intro hyz (And.intro hcy hz)))
      . exact ih hcy
  have hv_not : Not (G.ComplementaryNodes v v) := fun hv => hv.ne rfl
  cases hwalk_trans v (G.connected u v) hv_not with | intro y hy =>
  cases hy with | intro z hz =>
  have hz_card : (Inter.inter (G.incWalls z) (G.incWalls v)).card = 1 := by
    cases G.adj_unique_drop_wall (G.adj_symm hz.1) with | intro w hw =>
    have hsub_er : (G.incWalls z).erase w <= G.incWalls y :=
      G.erase_drop_subset_adj (G.adj_symm hz.1) hw.2.1 hw.2.2.1
    have hsub_w : Inter.inter (G.incWalls z) (G.incWalls v) <= ({w} : Finset G.Wall) := by
      intro q hq
      have hq' := Finset.mem_inter.mp hq
      by_contra hqw
      have hqe : Membership.mem ((G.incWalls z).erase w) q :=
        Finset.mem_erase.mpr (And.intro (fun h => hqw (Finset.mem_singleton.mpr h)) hq'.1)
      have hqm : Membership.mem (Inter.inter (G.incWalls y) (G.incWalls v)) q :=
        Finset.mem_inter.mpr (And.intro (hsub_er hqe) hq'.2)
      rw [hz.2.1] at hqm
      exact Finset.notMem_empty q hqm
    have hle1 : (Inter.inter (G.incWalls z) (G.incWalls v)).card <= 1 :=
      le_trans (Finset.card_le_card hsub_w) (by rw [Finset.card_singleton])
    have hge1 : 1 <= (Inter.inter (G.incWalls z) (G.incWalls v)).card := by
      by_contra h0
      have he0 : (Inter.inter (G.incWalls z) (G.incWalls v)).card = 0 := by omega
      exact hz.2.2 (Finset.card_eq_zero.mp he0)
    omega
  have hc_vy : G.ComplementaryNodes v y := by
    change Inter.inter (G.incWalls v) (G.incWalls y) = _; rw [Finset.inter_comm]; exact hz.2.1
  cases gamma_typeA_step hc_vy hz.1 with | intro mu1' hmu1' =>
  let nu0 : GammaNode G := GammaNode.mkTypeA G hz.2.1
  have hnu0_eq : nu0 = GammaNode.mkTypeA G hc_vy := Subtype.ext (Finset.pair_comm y v)
  have hmu1_adj : GammaAdj G nu0 mu1' := by rw [hnu0_eq]; exact hmu1'.2.1
  have hmu1_eq : mu1'.1 = ({z, v} : Finset G.Node) := hmu1'.1.trans (Finset.pair_comm v z)
  have hmu1_B : mu1'.isTypeB := by
    change (G.commonWalls mu1'.1).card = 1
    rw [hmu1_eq, G.commonWalls_pair]; exact hz_card
  have hnu0_A : nu0.isTypeA := GammaNode.mkTypeA_isTypeA hz.2.1
  cases gamma_follow_typeB_path hnu0_A hmu1_adj with | intro nu' h1 =>
  cases h1 with | intro prev' h2 =>
  cases nu'.exists_pair with | intro u' hu' => cases hu' with | intro v' huv' =>
  have hc_uv' : G.ComplementaryNodes u' v' := (gamma_typeA_arcs h2.1 huv'.2).1
  by_cases hdisj : Disjoint nu0.1 nu'.1
  . refine Exists.intro y (Exists.intro v (Exists.intro u' (Exists.intro v'
      (And.intro hz.2.1 (And.intro hc_uv' ?_)))))
    change Disjoint nu0.1 nu'.1 at hdisj
    rwa [<- huv'.2]
  . exfalso
    rw [Finset.not_disjoint_iff] at hdisj
    cases hdisj with | intro a ha =>
    have ha0 : Membership.mem nu0.1 a := ha.1
    have ha' : Membership.mem nu'.1 a := ha.2
    have hnu0_er : Exists fun b : G.Node => Not (a = b) /\ nu0.1 = ({a, b} : Finset G.Node) := by
      change Membership.mem ({y, v} : Finset G.Node) a at ha0
      rcases Finset.mem_insert.mp ha0 with rfl | hav
      . exact Exists.intro v (And.intro hz.2.1.ne rfl)
      . rw [Finset.mem_singleton.mp hav]
        exact Exists.intro y (And.intro (Ne.symm hz.2.1.ne) (Finset.pair_comm y v))
    have hnu'_er : Exists fun c : G.Node => Not (a = c) /\ nu'.1 = ({a, c} : Finset G.Node) := by
      rw [huv'.2] at ha'
      rcases Finset.mem_insert.mp ha' with rfl | hav
      . exact Exists.intro v' (And.intro hc_uv'.ne huv'.2)
      . rw [Finset.mem_singleton.mp hav]
        exact Exists.intro u' (And.intro (Ne.symm hc_uv'.ne) (huv'.2.trans (Finset.pair_comm u' v')))
    cases hnu0_er with | intro b hb =>
    cases hnu'_er with | intro c hc_node =>
    have hbc_ne : Not (b = c) := fun hbc => h2.2.1 (Subtype.ext (hc_node.2.trans (by rw [<- hbc, <- hb.2])))
    have hca_ab : G.ComplementaryNodes a b := (gamma_typeA_arcs hnu0_A hb.2).1
    have hca_ac : G.ComplementaryNodes a c := (gamma_typeA_arcs h2.1 hc_node.2).1
    let Phi := arcWallSet G nu0 mu1'
    have hPhi1 : Exists fun w0 : G.Wall =>
        Membership.mem (Union.union (G.incWalls a) (G.incWalls b)) w0 /\
        Phi = (Union.union (G.incWalls a) (G.incWalls b)).erase w0 := by
      have ha1 := gamma_typeA_arcs hnu0_A hb.2
      cases ha1.2.1 mu1' |>.mp hmu1_adj with
      | inl hx =>
        cases hx with | intro x hx =>
        cases gamma_typeA_step hca_ab hx.1 with | intro mu_s hms =>
        have heq_m : mu1' = mu_s := Subtype.ext (hx.2.trans hms.1.symm)
        cases hms.2.2 with | intro w0 hw0 =>
        refine Exists.intro w0 (And.intro (Finset.mem_union_right _ (G.mem_incWalls.mpr hw0.1)) ?_)
        dsimp only [Phi]; rw [heq_m, show nu0 = GammaNode.mkTypeA G hca_ab from Subtype.ext hb.2]
        exact hw0.2.2
      | inr hy2 =>
        cases hy2 with | intro y2 hy2 =>
        have hcba : G.ComplementaryNodes b a := by
          change Inter.inter (G.incWalls b) (G.incWalls a) = _; rw [Finset.inter_comm]; exact hca_ab
        cases gamma_typeA_step hcba hy2.1 with | intro mu_s hms =>
        have heq_m : mu1' = mu_s := Subtype.ext (hy2.2.trans (by rw [hms.1, Finset.pair_comm]))
        cases hms.2.2 with | intro w0 hw0 =>
        refine Exists.intro w0 (And.intro (Finset.mem_union_left _ (G.mem_incWalls.mpr hw0.1)) ?_)
        dsimp only [Phi]; rw [heq_m,
          show nu0 = GammaNode.mkTypeA G hcba from Subtype.ext (hb.2.trans (Finset.pair_comm a b)),
          Finset.union_comm (G.incWalls a) (G.incWalls b)]
        exact hw0.2.2
    have hPhi2 : Exists fun w1 : G.Wall =>
        Membership.mem (Union.union (G.incWalls a) (G.incWalls c)) w1 /\
        Phi = (Union.union (G.incWalls a) (G.incWalls c)).erase w1 := by
      have ha2 := gamma_typeA_arcs h2.1 hc_node.2
      have hadj_np : GammaAdj G nu' prev' := gammaAdj_symm h2.2.2.1
      cases ha2.2.1 prev' |>.mp hadj_np with
      | inl hx =>
        cases hx with | intro x hx =>
        cases gamma_typeA_step hca_ac hx.1 with | intro mu_s hms =>
        have heq_m : prev' = mu_s := Subtype.ext (hx.2.trans hms.1.symm)
        cases hms.2.2 with | intro w1 hw1 =>
        refine Exists.intro w1 (And.intro (Finset.mem_union_right _ (G.mem_incWalls.mpr hw1.1)) ?_)
        dsimp only [Phi]; rw [<- h2.2.2.2.1, arcWallSet_symm, heq_m,
          show nu' = GammaNode.mkTypeA G hca_ac from Subtype.ext hc_node.2]
        exact hw1.2.2
      | inr hy2 =>
        cases hy2 with | intro y2 hy2 =>
        have hcca : G.ComplementaryNodes c a := by
          change Inter.inter (G.incWalls c) (G.incWalls a) = _; rw [Finset.inter_comm]; exact hca_ac
        cases gamma_typeA_step hcca hy2.1 with | intro mu_s hms =>
        have heq_m : prev' = mu_s := Subtype.ext (hy2.2.trans (by rw [hms.1, Finset.pair_comm]))
        cases hms.2.2 with | intro w1 hw1 =>
        refine Exists.intro w1 (And.intro (Finset.mem_union_left _ (G.mem_incWalls.mpr hw1.1)) ?_)
        dsimp only [Phi]; rw [<- h2.2.2.2.1, arcWallSet_symm, heq_m,
          show nu' = GammaNode.mkTypeA G hcca from Subtype.ext (hc_node.2.trans (Finset.pair_comm a c)),
          Finset.union_comm (G.incWalls a) (G.incWalls c)]
        exact hw1.2.2
    cases hPhi1 with | intro w0 hw0 =>
    cases hPhi2 with | intro w1 hw1 =>
    by_cases hsub_a : G.incWalls a <= Phi
    . have hsub_b : Phi \ G.incWalls a <= G.incWalls b := by
        intro q hq; have hq' := Finset.mem_sdiff.mp hq; rw [hw0.2] at hq'
        rcases Finset.mem_union.mp (Finset.erase_subset w0 _ hq'.1) with hqa | hqb
        . exact False.elim (hq'.2 hqa)
        . exact hqb
      have hsub_c : Phi \ G.incWalls a <= G.incWalls c := by
        intro q hq; have hq' := Finset.mem_sdiff.mp hq; rw [hw1.2] at hq'
        rcases Finset.mem_union.mp (Finset.erase_subset w1 _ hq'.1) with hqa | hqc
        . exact False.elim (hq'.2 hqa)
        . exact hqc
      have hPhi_card : Phi.card = 2 * G.dim - 1 := by
        rw [hw0.2, Finset.card_erase_of_mem hw0.1,
          Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hca_ab),
          G.card_incWalls a, G.card_incWalls b]
        omega
      have hsdiff_card : (Phi \ G.incWalls a).card = G.dim - 1 := by
        have hs := Finset.card_sdiff_add_card_inter Phi (G.incWalls a)
        have hinter_eq : Inter.inter Phi (G.incWalls a) = G.incWalls a := Finset.inter_eq_right.mpr hsub_a
        rw [hinter_eq, G.card_incWalls a] at hs; omega
      have hinter_bc_ge : G.dim - 1 <= (Inter.inter (G.incWalls b) (G.incWalls c)).card := by
        rw [<- hsdiff_card]; exact Finset.card_le_card (Finset.subset_inter hsub_b hsub_c)
      have hinter_bc_lt : (Inter.inter (G.incWalls b) (G.incWalls c)).card < G.dim := by
        by_contra hge
        have hsub1 : Inter.inter (G.incWalls b) (G.incWalls c) <= G.incWalls b := Finset.inter_subset_left
        have hsub2 : Inter.inter (G.incWalls b) (G.incWalls c) <= G.incWalls c := Finset.inter_subset_right
        have heq1 := Finset.eq_of_subset_of_card_le hsub1 (by rw [G.card_incWalls b]; omega)
        have heq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [G.card_incWalls c]; omega)
        exact hbc_ne (G.inc_inj (heq1.symm.trans heq2))
      have hadj_bc : G.adj b c := G.adj_iff_inter_incWalls.mpr (And.intro hbc_ne (by omega))
      have hno3_abc : forall q : G.Wall, Not (G.inc a q /\ G.inc b q /\ G.inc c q) := fun q hq => by
        have hm : Membership.mem (Inter.inter (G.incWalls a) (G.incWalls b)) q :=
          Finset.mem_inter.mpr (And.intro (G.mem_incWalls.mpr hq.1) (G.mem_incWalls.mpr hq.2.1))
        rw [hca_ab] at hm; exact Finset.notMem_empty q hm
      have hadj_0p : GammaAdj G nu0 nu' :=
        Exists.intro a (Exists.intro b (Exists.intro c
          (And.intro hadj_bc (And.intro hb.2 (And.intro hc_node.2 hno3_abc)))))
      have hchar := gammaAdj_pivot_char hadj_bc hb.2 hc_node.2 hno3_abc
      have heq_bc : Inter.inter (G.incWalls b) (G.incWalls c) = Phi \ G.incWalls a :=
        (Finset.eq_of_subset_of_card_le (Finset.subset_inter hsub_b hsub_c)
          (by rw [hsdiff_card, (G.adj_iff_inter_incWalls.mp hadj_bc).2])).symm
      have harc_0p : arcWallSet G nu0 nu' = Phi := by
        rw [hchar.2.2.2.2.2.2.2.1, heq_bc]
        ext q; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
      have hnu'_eq_mu1 : nu' = mu1' :=
        (gamma_typeA_arcs hnu0_A hb.2).2.2.2 nu' mu1' hadj_0p hmu1_adj harc_0p
      rw [hnu'_eq_mu1] at h2
      exact mu1'.typeA_or_typeB.2 (And.intro h2.1 hmu1_B)
    . have hw0_in_a : Membership.mem (G.incWalls a) w0 := by
        by_contra hna; apply hsub_a; intro q hqa; rw [hw0.2]
        exact Finset.mem_erase.mpr (And.intro (fun h => hna (by rw [<- h]; exact hqa))
          (Finset.mem_union_left _ hqa))
      have hw1_in_a : Membership.mem (G.incWalls a) w1 := by
        by_contra hna; apply hsub_a; intro q hqa; rw [hw1.2]
        exact Finset.mem_erase.mpr (And.intro (fun h => hna (by rw [<- h]; exact hqa))
          (Finset.mem_union_left _ hqa))
      have hsub_b : G.incWalls b <= Phi \ G.incWalls a := by
        intro q hqb
        have hqn : Not (Membership.mem (G.incWalls a) q) := fun hqa => by
          have hm : Membership.mem (Inter.inter (G.incWalls a) (G.incWalls b)) q :=
            Finset.mem_inter.mpr (And.intro hqa hqb)
          rw [hca_ab] at hm; exact Finset.notMem_empty q hm
        refine Finset.mem_sdiff.mpr (And.intro ?_ hqn)
        rw [hw0.2]
        exact Finset.mem_erase.mpr (And.intro (fun h => hqn (by rw [h]; exact hw0_in_a))
          (Finset.mem_union_right _ hqb))
      have hsub_c : G.incWalls c <= Phi \ G.incWalls a := by
        intro q hqc
        have hqn : Not (Membership.mem (G.incWalls a) q) := fun hqa => by
          have hm : Membership.mem (Inter.inter (G.incWalls a) (G.incWalls c)) q :=
            Finset.mem_inter.mpr (And.intro hqa hqc)
          rw [hca_ac] at hm; exact Finset.notMem_empty q hm
        refine Finset.mem_sdiff.mpr (And.intro ?_ hqn)
        rw [hw1.2]
        exact Finset.mem_erase.mpr (And.intro (fun h => hqn (by rw [h]; exact hw1_in_a))
          (Finset.mem_union_right _ hqc))
      have hphi_sub_b : Phi \ G.incWalls a <= G.incWalls b := by
        intro q hq; have hq' := Finset.mem_sdiff.mp hq; rw [hw0.2] at hq'
        rcases Finset.mem_union.mp (Finset.erase_subset w0 _ hq'.1) with hqa | hqb
        . exact False.elim (hq'.2 hqa)
        . exact hqb
      have hphi_sub_c : Phi \ G.incWalls a <= G.incWalls c := by
        intro q hq; have hq' := Finset.mem_sdiff.mp hq; rw [hw1.2] at hq'
        rcases Finset.mem_union.mp (Finset.erase_subset w1 _ hq'.1) with hqa | hqc
        . exact False.elim (hq'.2 hqa)
        . exact hqc
      exact hbc_ne (G.inc_inj
        ((Finset.Subset.antisymm hsub_b hphi_sub_b).trans (Finset.Subset.antisymm hsub_c hphi_sub_c).symm))

/-- Theorem 2.6 (abstract `SimpleIncidence` core): when `G` has precisely `2 * G.dim` walls,
the number of unordered complementary pairs `(u, v)` is even and all such pairs are pairwise
disjoint. -/
theorem simpleIncidence_2d_walls_even_and_disjoint (G : SimpleIncidence)
    (h2d : Fintype.card G.Wall = 2 * G.dim) :
    letI : DecidablePred (fun nu : GammaNode G => nu.isTypeA) := Classical.decPred _
    let typeA := (Finset.univ : Finset (GammaNode G)).filter (fun nu => nu.isTypeA)
    Even typeA.card /\
    forall nu1 nu2 : GammaNode G, Membership.mem typeA nu1 -> Membership.mem typeA nu2 ->
      Not (nu1 = nu2) -> Disjoint nu1.1 nu2.1 := by
  classical
  let typeA := (Finset.univ : Finset (GammaNode G)).filter (fun nu => nu.isTypeA)
  have hdisj_all : forall nu1 nu2 : GammaNode G, Membership.mem typeA nu1 -> Membership.mem typeA nu2 ->
      Not (nu1 = nu2) -> Disjoint nu1.1 nu2.1 := by
    intro nu1 nu2 h1 h2 hne
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have hA1 : nu1.isTypeA := (Finset.mem_filter.mp h1).2
    have hA2 : nu2.isTypeA := (Finset.mem_filter.mp h2).2
    cases nu1.exists_pair with | intro u1 hu1 => cases hu1 with | intro v1 huv1 =>
    cases nu2.exists_pair with | intro u2 hu2 => cases hu2 with | intro v2 huv2 =>
    have h1_pair : Exists fun b : G.Node => Not (a = b) /\ nu1.1 = ({a, b} : Finset G.Node) := by
      rw [huv1.2] at ha1; rcases Finset.mem_insert.mp ha1 with rfl | hb
      . exact Exists.intro v1 (And.intro huv1.1 huv1.2)
      . rw [Finset.mem_singleton.mp hb]
        exact Exists.intro u1 (And.intro (Ne.symm huv1.1) (huv1.2.trans (Finset.pair_comm u1 v1)))
    have h2_pair : Exists fun c : G.Node => Not (a = c) /\ nu2.1 = ({a, c} : Finset G.Node) := by
      rw [huv2.2] at ha2; rcases Finset.mem_insert.mp ha2 with rfl | hc
      . exact Exists.intro v2 (And.intro huv2.1 huv2.2)
      . rw [Finset.mem_singleton.mp hc]
        exact Exists.intro u2 (And.intro (Ne.symm huv2.1) (huv2.2.trans (Finset.pair_comm u2 v2)))
    cases h1_pair with | intro b hb =>
    cases h2_pair with | intro c hc =>
    have hc_ab : G.ComplementaryNodes a b := (gamma_typeA_arcs hA1 hb.2).1
    have hc_ac : G.ComplementaryNodes a c := (gamma_typeA_arcs hA2 hc.2).1
    have hun_ab : Union.union (G.incWalls a) (G.incWalls b) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hc_ab),
        G.card_incWalls a, G.card_incWalls b, h2d]; omega
    have hun_ac : Union.union (G.incWalls a) (G.incWalls c) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hc_ac),
        G.card_incWalls a, G.card_incWalls c, h2d]; omega
    have hb_eq : G.incWalls b = Finset.univ \ G.incWalls a := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      . intro hwb hwa
        have hm : Membership.mem (Inter.inter (G.incWalls a) (G.incWalls b)) w :=
          Finset.mem_inter.mpr (And.intro hwa hwb)
        rw [hc_ab] at hm; exact Finset.notMem_empty w hm
      . intro hna
        have hwu : Membership.mem (Union.union (G.incWalls a) (G.incWalls b)) w := by
          rw [hun_ab]; exact Finset.mem_univ w
        rcases Finset.mem_union.mp hwu with hwa | hwb; exact False.elim (hna hwa); exact hwb
    have hc_eq : G.incWalls c = Finset.univ \ G.incWalls a := by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      . intro hwc hwa
        have hm : Membership.mem (Inter.inter (G.incWalls a) (G.incWalls c)) w :=
          Finset.mem_inter.mpr (And.intro hwa hwc)
        rw [hc_ac] at hm; exact Finset.notMem_empty w hm
      . intro hna
        have hwu : Membership.mem (Union.union (G.incWalls a) (G.incWalls c)) w := by
          rw [hun_ac]; exact Finset.mem_univ w
        rcases Finset.mem_union.mp hwu with hwa | hwc; exact False.elim (hna hwa); exact hwc
    have hbc : b = c := G.inc_inj (hb_eq.trans hc_eq.symm)
    exact hne (Subtype.ext (hb.2.trans (by rw [hbc, <- hc.2])))
  have hne_wall : Nonempty G.Wall := Fintype.card_pos_iff.mp (by have hd := G.dim_gt_one; omega)
  let w0 : G.Wall := Classical.arbitrary G.Wall
  let Phi1 : Finset G.Wall := Finset.univ.erase w0
  let deg1 (nu : GammaNode G) : Finset (GammaNode G) :=
    Finset.univ.filter (fun mu => GammaAdj G nu mu /\ arcWallSet G nu mu = Phi1)
  have hdeg_typeA : forall nu : GammaNode G, nu.isTypeA -> (deg1 nu).card = 1 := by
    intro nu hnuA
    cases nu.exists_pair with | intro u hu => cases hu with | intro v huv =>
    have hc := (gamma_typeA_arcs hnuA huv.2).1
    have hnu_eq : nu = GammaNode.mkTypeA G hc := Subtype.ext huv.2
    have hun : Union.union (G.incWalls u) (G.incWalls v) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hc),
        G.card_incWalls u, G.card_incWalls v, h2d]; omega
    have hex_mu : Exists fun mu : GammaNode G => GammaAdj G nu mu /\ arcWallSet G nu mu = Phi1 := by
      by_cases hwu : Membership.mem (G.incWalls u) w0
      . cases G.unique_swap u w0 (G.mem_incWalls.mp hwu) with | intro y hy =>
        have hcvu : G.ComplementaryNodes v u := by
          change Inter.inter (G.incWalls v) (G.incWalls u) = _; rw [Finset.inter_comm]; exact hc
        cases gamma_typeA_step hcvu hy.1.1 with | intro mu hmu =>
        have hnu_eq' : nu = GammaNode.mkTypeA G hcvu := Subtype.ext (huv.2.trans (Finset.pair_comm u v))
        refine Exists.intro mu (And.intro (by rw [hnu_eq']; exact hmu.2.1) ?_)
        cases hmu.2.2 with | intro w' hw' =>
        have hww' : w0 = w' := by
          cases G.adj_unique_drop_wall hy.1.1 with | intro w1 hw1 =>
          exact (hw1.2.2.2 w0 (G.mem_incWalls.mp hwu) hy.1.2).trans (hw1.2.2.2 w' hw'.1 hw'.2.1).symm
        rw [hnu_eq', hw'.2.2, <- hww', Finset.union_comm, hun]
      . have hwv : Membership.mem (G.incWalls v) w0 := by
          have hm : Membership.mem (Union.union (G.incWalls u) (G.incWalls v)) w0 := by
            rw [hun]; exact Finset.mem_univ w0
          rcases Finset.mem_union.mp hm with h | h; exact False.elim (hwu h); exact h
        cases G.unique_swap v w0 (G.mem_incWalls.mp hwv) with | intro x hx =>
        cases gamma_typeA_step hc hx.1.1 with | intro mu hmu =>
        refine Exists.intro mu (And.intro (by rw [hnu_eq]; exact hmu.2.1) ?_)
        cases hmu.2.2 with | intro w' hw' =>
        have hww' : w0 = w' := by
          cases G.adj_unique_drop_wall hx.1.1 with | intro w1 hw1 =>
          exact (hw1.2.2.2 w0 (G.mem_incWalls.mp hwv) hx.1.2).trans (hw1.2.2.2 w' hw'.1 hw'.2.1).symm
        rw [hnu_eq, hw'.2.2, <- hww', hun]
    cases hex_mu with | intro mu0 hmu0 =>
    have heq_s : deg1 nu = ({mu0} : Finset (GammaNode G)) := by
      ext mu
      simp only [deg1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      . intro hmu
        exact (gamma_typeA_arcs hnuA huv.2).2.2.2 mu mu0 hmu.1 hmu0.1 (hmu.2.trans hmu0.2.symm)
      . intro hmeq; rw [hmeq]; exact hmu0
    rw [heq_s, Finset.card_singleton]
  have hdeg_typeB : forall nu : GammaNode G, Not nu.isTypeA -> Even (deg1 nu).card := by
    intro nu hnotA
    have hnuB : nu.isTypeB := Or.resolve_left nu.typeA_or_typeB.1 hnotA
    cases nu.exists_pair with | intro u hu => cases hu with | intro v huv =>
    cases gamma_typeB_arcs hnuB huv.2 with | intro _ hw0 =>
    cases hw0 with | intro mux hw1 => cases hw1 with | intro muy hw2 =>
    have hmu_ne := hw2.2.2.2.1
    have hadj_iff := hw2.2.2.2.2.2.2.1
    have harc_x := hw2.2.2.2.2.2.2.2.2.1
    have harc_y := hw2.2.2.2.2.2.2.2.2.2
    by_cases hPhi : arcWallSet G nu mux = Phi1
    . have heq_s : deg1 nu = ({mux, muy} : Finset (GammaNode G)) := by
        ext mu; simp only [deg1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        . intro hmu; exact (hadj_iff mu).mp hmu.1
        . intro hor; rcases hor with hmx | hmy
          . rw [hmx]; exact And.intro ((hadj_iff mux).mpr (Or.inl rfl)) hPhi
          . rw [hmy]; exact And.intro ((hadj_iff muy).mpr (Or.inr rfl)) (by rw [harc_y, <- harc_x, hPhi])
      rw [heq_s, Finset.card_pair hmu_ne]; exact Exists.intro 1 rfl
    . have heq_s : deg1 nu = EmptyCollection.emptyCollection := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro mu hmu
        have hmu' := Finset.mem_filter.mp hmu
        rcases (hadj_iff mu).mp hmu'.2.1 with hmx | hmy
        . rw [hmx] at hmu'; exact hPhi hmu'.2.2
        . rw [hmy] at hmu'; exact hPhi (by rw [harc_x, <- harc_y]; exact hmu'.2.2)
      rw [heq_s, Finset.card_empty]; exact Exists.intro 0 rfl
  let E1 : Finset (Prod (GammaNode G) (GammaNode G)) :=
    Finset.univ.filter (fun p => GammaAdj G p.1 p.2 /\ arcWallSet G p.1 p.2 = Phi1)
  have hE1_even : Even E1.card := by
    let eqv := Fintype.equivFin (GammaNode G)
    let E1_lo := E1.filter (fun p => eqv p.1 < eqv p.2)
    let E1_hi := E1.filter (fun p => eqv p.2 < eqv p.1)
    have hdisj_lh : Disjoint E1_lo E1_hi := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      omega
    have hun_lh : Union.union E1_lo E1_hi = E1 := by
      ext p; simp only [E1_lo, E1_hi, E1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      . intro h; rcases h with h | h; exact h.1; exact h.1
      . intro h
        have hne : Not (p.1 = p.2) := fun heq => by
          have hp := h.1; rw [<- heq] at hp; exact gammaAdj_irrefl p.1 hp
        have hne_fin : Not (eqv p.1 = eqv p.2) := fun heq => hne (eqv.injective heq)
        rcases lt_or_gt_of_ne hne_fin with hlt | hgt
        . exact Or.inl (And.intro h hlt)
        . exact Or.inr (And.intro h hgt)
    have hbij_lh : E1_lo.card = E1_hi.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) (fun p hp => ?_)
        (fun p1 _ p2 _ heq => Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq))
        (fun q hq => ?_)
      . have hp' := Finset.mem_filter.mp hp
        have hp1 := (Finset.mem_filter.mp hp'.1).2
        refine Finset.mem_filter.mpr (And.intro (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
          (And.intro (gammaAdj_symm hp1.1) (by rw [arcWallSet_symm]; exact hp1.2)))) hp'.2)
      . have hq' := Finset.mem_filter.mp hq
        have hq1 := (Finset.mem_filter.mp hq'.1).2
        refine Exists.intro (q.2, q.1) (Exists.intro (Finset.mem_filter.mpr (And.intro
          (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _)
            (And.intro (gammaAdj_symm hq1.1) (by rw [arcWallSet_symm]; exact hq1.2)))) hq'.2)) rfl)
    rw [<- hun_lh, Finset.card_union_of_disjoint hdisj_lh, <- hbij_lh]
    exact Exists.intro E1_lo.card (by ring)
  have hE1_sum : E1.card = Finset.univ.sum (fun nu : GammaNode G => (deg1 nu).card) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := E1) (t := Finset.univ)
      (fun p _ => Finset.mem_univ p.1)]
    refine Finset.sum_congr rfl (fun nu _ => ?_)
    refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_)
      (fun p1 hp1 p2 hp2 heq => Prod.ext
        ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq)
      (fun mu hmu => ?_)
    . have hp' := Finset.mem_filter.mp hp
      have hpE := (Finset.mem_filter.mp hp'.1).2
      rw [hp'.2] at hpE
      exact Finset.mem_filter.mpr (And.intro (Finset.mem_univ p.2) hpE)
    . have hmu' := (Finset.mem_filter.mp hmu).2
      exact Exists.intro (nu, mu) (Exists.intro (Finset.mem_filter.mpr (And.intro
        (Finset.mem_filter.mpr (And.intro (Finset.mem_univ _) hmu')) rfl)) rfl)
  have hsum_split : Finset.univ.sum (fun nu : GammaNode G => (deg1 nu).card) =
      typeA.card + (Finset.univ.filter (fun nu : GammaNode G => Not nu.isTypeA)).sum
        (fun nu => (deg1 nu).card) := by
    rw [<- Finset.sum_filter_add_sum_filter_not Finset.univ (fun nu : GammaNode G => nu.isTypeA)
      (fun nu => (deg1 nu).card)]
    congr 1
    calc (Finset.univ.filter (fun nu : GammaNode G => nu.isTypeA)).sum (fun nu => (deg1 nu).card) =
          typeA.sum (fun _ => 1) := Finset.sum_congr rfl (fun nu hnu => hdeg_typeA nu (Finset.mem_filter.mp hnu).2)
      _ = typeA.card := by simp
  have hB_even : Even ((Finset.univ.filter (fun nu : GammaNode G => Not nu.isTypeA)).sum
      (fun nu => (deg1 nu).card)) := by
    have aux : forall s : Finset (GammaNode G), (forall nu, Membership.mem s nu -> Not nu.isTypeA) ->
        Even (s.sum (fun nu => (deg1 nu).card)) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s hna ih =>
        rw [Finset.sum_insert hna]
        exact (hdeg_typeB a (hs a (Finset.mem_insert_self a s))).add
          (ih (fun nu hnu => hs nu (Finset.mem_insert_of_mem hnu)))
    exact aux _ (fun nu hnu => (Finset.mem_filter.mp hnu).2)
  rw [hE1_sum, hsum_split] at hE1_even
  cases hE1_even with | intro m hm =>
  cases hB_even with | intro b hb =>
  have hb' : (Finset.univ.filter (fun nu : GammaNode G => Not nu.isTypeA)).sum
      (fun nu => (deg1 nu).card) = b + b := hb
  rw [hb'] at hm
  have hEven : Even typeA.card := by
    refine Exists.intro (m - b) ?_
    omega
  exact And.intro hEven hdisj_all

end GammaPathAndParity

/-! ## Section 3: Polytope and Simplicial Instantiations (Thm 2.1, Cor 2.4, Thm 2.6, Cor 2.7) -/

section PolytopeTheorems

/-- Two facets `P.facet i` and `P.facet j` of a `Polytope n` are disjoint iff they share
no common vertex of `P`. -/
theorem Polytope.facet_disjoint_iff_no_common_vertex {n : Nat} (P : Polytope n) (i j : Fin P.q) :
    Disjoint (P.facet i) (P.facet j) <->
      Not (Exists fun v : Fin n -> Rat =>
        IsVertex P.sys.poly v /\ Membership.mem (P.facet i) v /\ Membership.mem (P.facet j) v) := by
  constructor
  . intro hdisj hex
    cases hex with | intro v hv =>
    exact Set.disjoint_left.mp hdisj hv.2.1 hv.2.2
  . intro hno
    rw [Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hne' : (Inter.inter (P.facet i) (P.facet j)).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hne
    have hface : IsFace P.sys.poly (Inter.inter (P.facet i) (P.facet j)) := by
      have hs : {x | Membership.mem P.sys.poly x /\
          forall k, Membership.mem ({i, j} : Finset (Fin P.q)) k ->
            (P.sys.B.mulVec x) k = P.sys.d k} = Inter.inter (P.facet i) (P.facet j) := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Polytope.facet, Finset.mem_insert,
          Finset.mem_singleton]
        exact Iff.intro (fun hx => And.intro (And.intro hx.1 (hx.2 i (Or.inl rfl)))
            (And.intro hx.1 (hx.2 j (Or.inr rfl))))
          (fun hx => And.intro hx.1.1 (fun k hk => by rcases hk with rfl | rfl; exact hx.1.2; exact hx.2.2))
      have hf := isFace_finset_inter P.sys ({i, j} : Finset (Fin P.q))
      rwa [hs] at hf
    cases P.exists_vertex_in_face hface hne' with | intro v hv =>
    exact hno (Exists.intro v (And.intro hv.1 (And.intro hv.2.1 hv.2.2)))

/-- Two facets `F` and `G` of a polyhedron `P` are disjoint (`IsFacet P F`, `IsFacet P G`,
`Disjoint F G`). -/
def DisjointFacets {n : Nat} (P F G : Set (Fin n -> Rat)) : Prop :=
  IsFacet P F /\ IsFacet P G /\ Disjoint F G

/-- Helper: `Complementary P.sys.poly u.1 v.1` agrees with `G.ComplementaryNodes u v` in
`G := simplePolytopeIncidence P hd hsimp`. -/
theorem simpleIncidence_complementary_iff {n : Nat} (P : Polytope n)
    (hd : 1 < affDim P.sys.poly) (hsimp : IsSimple P.sys.poly) :
    let G := simplePolytopeIncidence P hd hsimp
    forall u v : G.Node, Complementary P.sys.poly u.1 v.1 <-> G.ComplementaryNodes u v := by
  intro G u v
  have hverts := (finite_vertices P.sys).choose_spec
  have hu : IsVertex P.sys.poly u.1 := (hverts u.1).mp u.2
  have hv : IsVertex P.sys.poly v.1 := (hverts v.1).mp v.2
  constructor
  . intro hc
    rw [SimpleIncidence.ComplementaryNodes, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have hi' := Finset.mem_inter.mp hi
    have hiu : G.inc u i := (G.mem_incWalls.mp hi'.1)
    have hiv : G.inc v i := (G.mem_incWalls.mp hi'.2)
    exact hc.2.2 (Exists.intro (P.facet i) (And.intro (P.facet_isFacet i)
      (And.intro (And.intro hu.1 hiu) (And.intro hv.1 hiv))))
  . intro hc
    refine And.intro hu (And.intro hv (fun hex => ?_))
    cases hex with | intro F hF =>
    cases P.existsUnique_facet_idx hF.1 with | intro i hi =>
    have hFi : P.facet i = F := hi.1.symm
    have hiu : G.inc u i := by have h' := hF.2.1; rw [<- hFi] at h'; exact h'.2
    have hiv : G.inc v i := by have h' := hF.2.2; rw [<- hFi] at h'; exact h'.2
    have hm : Membership.mem (Inter.inter (G.incWalls u) (G.incWalls v)) i :=
      Finset.mem_inter.mpr (And.intro (G.mem_incWalls.mpr hiu) (G.mem_incWalls.mpr hiv))
    rw [hc] at hm
    exact Finset.notMem_empty i hm

/-- Theorem 2.1: Every simple bounded rational polytope `P` of dimension `d > 1` with a
complementary vertex pair `(u, v)` admits two vertex-disjoint complementary pairs
`{u1, v1}` and `{u2, v2}` (`4` distinct vertices). -/
theorem thm2_1_simple_complementary_disjoint {n : Nat} {P : Set (Fin n -> Rat)}
    (hrat : IsRationalPolyhedron P) (hbnd : IsBounded P) (hd : 1 < affDim P) (hsimp : IsSimple P)
    {u v : Fin n -> Rat} (hc : Complementary P u v) :
    Exists fun u1 : Fin n -> Rat => Exists fun v1 : Fin n -> Rat =>
      Exists fun u2 : Fin n -> Rat => Exists fun v2 : Fin n -> Rat =>
        Complementary P u1 v1 /\ Complementary P u2 v2 /\
        Disjoint ({u1, v1} : Finset (Fin n -> Rat)) {u2, v2} := by
  cases Polytope.ofRational hrat (Exists.intro u hc.1.1) hbnd with | mk Q hQ =>
  have hComp_eq : forall x y : Fin n -> Rat, Complementary Q.sys.poly x y <-> Complementary P x y :=
    fun x y => by rw [hQ]
  have hd' : 1 < affDim Q.sys.poly := by rw [hQ]; exact hd
  have hsimp' : IsSimple Q.sys.poly := by rw [hQ]; exact hsimp
  let G := simplePolytopeIncidence Q hd' hsimp'
  have hverts := (finite_vertices Q.sys).choose_spec
  have hcQ : Complementary Q.sys.poly u v := (hComp_eq u v).mpr hc
  let uN : G.Node := Subtype.mk u ((hverts u).mpr hcQ.1)
  let vN : G.Node := Subtype.mk v ((hverts v).mpr hcQ.2.1)
  have hcN : G.ComplementaryNodes uN vN :=
    (simpleIncidence_complementary_iff Q hd' hsimp' uN vN).mp hcQ
  cases simpleIncidence_two_disjoint_complementary G hcN with | intro u1 h1 =>
  cases h1 with | intro v1 h2 => cases h2 with | intro u2 h3 => cases h3 with | intro v2 h4 =>
  have hc1 : Complementary P u1.1 v1.1 :=
    (hComp_eq u1.1 v1.1).mp ((simpleIncidence_complementary_iff Q hd' hsimp' u1 v1).mpr h4.1)
  have hc2 : Complementary P u2.1 v2.1 :=
    (hComp_eq u2.1 v2.1).mp ((simpleIncidence_complementary_iff Q hd' hsimp' u2 v2).mpr h4.2.1)
  have hdisj : Disjoint ({u1.1, v1.1} : Finset (Fin n -> Rat)) {u2.1, v2.1} := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hd_sub := Finset.disjoint_left.mp h4.2.2
    rcases Finset.mem_insert.mp hx1 with rfl | hx1s
    . rcases Finset.mem_insert.mp hx2 with heq | hx2s
      . have heq' : u1 = u2 := Subtype.ext heq
        exact hd_sub (Finset.mem_insert_self u1 _) (by rw [heq']; exact Finset.mem_insert_self u2 _)
      . have heq' : u1 = v2 := Subtype.ext (Finset.mem_singleton.mp hx2s)
        exact hd_sub (Finset.mem_insert_self u1 _)
          (by rw [heq']; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self v2)))
    . have hx1v := Finset.mem_singleton.mp hx1s
      rcases Finset.mem_insert.mp hx2 with heq | hx2s
      . have heq' : v1 = u2 := Subtype.ext (hx1v.symm.trans heq)
        exact hd_sub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self v1)))
          (by rw [heq']; exact Finset.mem_insert_self u2 _)
      . have heq' : v1 = v2 := Subtype.ext (hx1v.symm.trans (Finset.mem_singleton.mp hx2s))
        exact hd_sub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self v1)))
          (by rw [heq']; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self v2)))
  exact Exists.intro u1.1 (Exists.intro v1.1 (Exists.intro u2.1 (Exists.intro v2.1
    (And.intro hc1 (And.intro hc2 hdisj)))))

/-- Corollary 2.4 (`[Burton12-P2-1]` direct simplicial ridge-diamond): every simplicial
bounded rational polytope `P` of dimension `d > 1` with a pair of disjoint facets `(F, G)`
admits two disjoint pairs of disjoint facets `{F1, G1}` and `{F2, G2}` (`4` distinct facets). -/
theorem cor2_4_simplicial_disjoint_facets {n : Nat} {P : Set (Fin n -> Rat)}
    (hrat : IsRationalPolyhedron P) (hbnd : IsBounded P) (hd : 1 < affDim P) (hsimpl : IsSimplicial P)
    {F G : Set (Fin n -> Rat)} (hFG : DisjointFacets P F G) :
    Exists fun F1 : Set (Fin n -> Rat) => Exists fun G1 : Set (Fin n -> Rat) =>
      Exists fun F2 : Set (Fin n -> Rat) => Exists fun G2 : Set (Fin n -> Rat) =>
        DisjointFacets P F1 G1 /\ DisjointFacets P F2 G2 /\
        Not (F1 = F2) /\ Not (F1 = G2) /\ Not (G1 = F2) /\ Not (G1 = G2) := by
  cases Polytope.ofRational hrat (Exists.intro hFG.1.1.some (hFG.1.2.1.subset hFG.1.1.some_mem)) hbnd with
  | mk Q hQ =>
  have hFac_eq : forall H : Set (Fin n -> Rat), IsFacet Q.sys.poly H <-> IsFacet P H := fun H => by rw [hQ]
  have hDF_eq : forall A B : Set (Fin n -> Rat), DisjointFacets Q.sys.poly A B <-> DisjointFacets P A B :=
    fun A B => by rw [hQ]
  have hd' : 1 < affDim Q.sys.poly := by rw [hQ]; exact hd
  have hsimpl' : IsSimplicial Q.sys.poly := by rw [hQ]; exact hsimpl
  let GI := simplicialPolytopeIncidence Q hd' hsimpl'
  have hverts := (finite_vertices Q.sys).choose_spec
  have hiff : forall i j : GI.Node, Disjoint (Q.facet i) (Q.facet j) <-> GI.ComplementaryNodes i j := by
    intro i j
    rw [Q.facet_disjoint_iff_no_common_vertex i j]
    constructor
    . intro hno
      rw [SimpleIncidence.ComplementaryNodes, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hw' := Finset.mem_inter.mp hw
      exact hno (Exists.intro w.1 (And.intro ((hverts w.1).mp w.2)
        (And.intro (GI.mem_incWalls.mp hw'.1) (GI.mem_incWalls.mp hw'.2))))
    . intro hc hex
      cases hex with | intro v hv =>
      let w : GI.Wall := Subtype.mk v ((hverts v).mpr hv.1)
      have hm : Membership.mem (Inter.inter (GI.incWalls i) (GI.incWalls j)) w :=
        Finset.mem_inter.mpr (And.intro (GI.mem_incWalls.mpr hv.2.1) (GI.mem_incWalls.mpr hv.2.2))
      rw [hc] at hm
      exact Finset.notMem_empty w hm
  cases Q.existsUnique_facet_idx ((hFac_eq F).mpr hFG.1) with | intro i0 hi0 =>
  cases Q.existsUnique_facet_idx ((hFac_eq G).mpr hFG.2.1) with | intro j0 hj0 =>
  have hdisj0 : Disjoint (Q.facet i0) (Q.facet j0) := by
    rw [<- hi0.1, <- hj0.1]; exact hFG.2.2
  cases simpleIncidence_two_disjoint_complementary GI ((hiff i0 j0).mp hdisj0) with | intro i1 h1 =>
  cases h1 with | intro j1 h2 => cases h2 with | intro i2 h3 => cases h3 with | intro j2 h4 =>
  have hdf1 : DisjointFacets P (Q.facet i1) (Q.facet j1) :=
    (hDF_eq _ _).mp (And.intro (Q.facet_isFacet i1) (And.intro (Q.facet_isFacet j1) ((hiff i1 j1).mpr h4.1)))
  have hdf2 : DisjointFacets P (Q.facet i2) (Q.facet j2) :=
    (hDF_eq _ _).mp (And.intro (Q.facet_isFacet i2) (And.intro (Q.facet_isFacet j2) ((hiff i2 j2).mpr h4.2.1)))
  have hd_sub := Finset.disjoint_left.mp h4.2.2
  have h12 : Not (Q.facet i1 = Q.facet i2) := fun heq => by
    have heq' : (i1 : Fin Q.q) = (i2 : Fin Q.q) := Q.facet_inj heq
    exact hd_sub (Finset.mem_insert_self i1 _) (by rw [heq']; exact Finset.mem_insert_self i2 _)
  have h12' : Not (Q.facet i1 = Q.facet j2) := fun heq => by
    have heq' : (i1 : Fin Q.q) = (j2 : Fin Q.q) := Q.facet_inj heq
    exact hd_sub (Finset.mem_insert_self i1 _)
      (by rw [heq']; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self j2)))
  have h21 : Not (Q.facet j1 = Q.facet i2) := fun heq => by
    have heq' : (j1 : Fin Q.q) = (i2 : Fin Q.q) := Q.facet_inj heq
    exact hd_sub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self j1)))
      (by rw [heq']; exact Finset.mem_insert_self i2 _)
  have h22 : Not (Q.facet j1 = Q.facet j2) := fun heq => by
    have heq' : (j1 : Fin Q.q) = (j2 : Fin Q.q) := Q.facet_inj heq
    exact hd_sub (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self j1)))
      (by rw [heq']; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self j2)))
  exact Exists.intro (Q.facet i1) (Exists.intro (Q.facet j1)
    (Exists.intro (Q.facet i2) (Exists.intro (Q.facet j2)
      (And.intro hdf1 (And.intro hdf2 (And.intro h12 (And.intro h12' (And.intro h21 h22))))))))

/-- Theorem 2.6: If a simple bounded rational polytope `P` of dimension `d > 1` has
precisely `2 * d` facets, then the number of unordered pairs `{u, v}` of complementary
vertices is even, and all such pairs are pairwise disjoint. -/
theorem thm2_6_simple_2d_facets_even {n : Nat} {P : Set (Fin n -> Rat)}
    (hrat : IsRationalPolyhedron P) (hne : P.Nonempty) (hbnd : IsBounded P)
    (hd : 1 < affDim P) (hsimp : IsSimple P)
    {fs : Finset (Set (Fin n -> Rat))} (hfs : forall F, Membership.mem fs F <-> IsFacet P F)
    (h2d : fs.card = 2 * affDim P) :
    letI : DecidablePred (fun s : Finset (Fin n -> Rat) =>
      s.card = 2 /\ forall u v, Membership.mem s u -> Membership.mem s v -> Not (u = v) ->
        Complementary P u v) := Classical.decPred _
    Exists fun pairs : Finset (Finset (Fin n -> Rat)) =>
      (forall s : Finset (Fin n -> Rat), Membership.mem pairs s <->
        s.card = 2 /\ Exists fun u => Exists fun v =>
          Not (u = v) /\ s = ({u, v} : Finset (Fin n -> Rat)) /\ Complementary P u v) /\
      Even pairs.card /\
      (forall s1 s2, Membership.mem pairs s1 -> Membership.mem pairs s2 -> Not (s1 = s2) -> Disjoint s1 s2) := by
  classical
  cases Polytope.ofRational hrat hne hbnd with | mk Q hQ =>
  have hComp_eq : forall x y : Fin n -> Rat, Complementary Q.sys.poly x y <-> Complementary P x y :=
    fun x y => by rw [hQ]
  have hFac_eq : forall H : Set (Fin n -> Rat), IsFacet Q.sys.poly H <-> IsFacet P H := fun H => by rw [hQ]
  have hd' : 1 < affDim Q.sys.poly := by rw [hQ]; exact hd
  have hsimp' : IsSimple Q.sys.poly := by rw [hQ]; exact hsimp
  let G := simplePolytopeIncidence Q hd' hsimp'
  have hq_eq : Q.q = 2 * affDim Q.sys.poly := by
    have hbij : Finset.univ.image Q.facet = fs := by
      ext F; simp only [Finset.mem_image, Finset.mem_univ, true_and, hfs]
      constructor
      . intro h; cases h with | intro i hi => rw [<- hi]; exact (hFac_eq _).mp (Q.facet_isFacet i)
      . intro hF; cases Q.existsUnique_facet_idx ((hFac_eq F).mpr hF) with | intro i hi =>
        exact Exists.intro i hi.1.symm
    have hcard_f : (Finset.univ.image Q.facet).card = Q.q := by
      rw [Finset.card_image_of_injective _ Q.facet_inj, Finset.card_univ, Fintype.card_fin]
    calc Q.q = (Finset.univ.image Q.facet).card := hcard_f.symm
      _ = fs.card := congrArg Finset.card hbij
      _ = 2 * affDim P := h2d
      _ = 2 * affDim Q.sys.poly := by rw [hQ]
  have h2d_G : Fintype.card G.Wall = 2 * G.dim := by
    change Fintype.card (Fin Q.q) = 2 * affDim Q.sys.poly
    rw [Fintype.card_fin]; exact hq_eq
  have hres := simpleIncidence_2d_walls_even_and_disjoint G h2d_G
  let typeA := (Finset.univ : Finset (GammaNode G)).filter (fun nu => nu.isTypeA)
  let liftVal : G.Node -> Fin n -> Rat := Subtype.val
  let liftPair (nu : GammaNode G) : Finset (Fin n -> Rat) := nu.1.image liftVal
  let pairs := typeA.image liftPair
  have hcard_eq : pairs.card = typeA.card := by
    refine Finset.card_image_of_injOn (fun nu1 _ nu2 _ heq => ?_)
    apply Subtype.ext
    ext x
    have hm := congrArg (fun s : Finset (Fin n -> Rat) => Membership.mem s (liftVal x)) heq
    simp only [liftPair, Finset.mem_image] at hm
    constructor
    . intro hx
      cases hm.mp (Exists.intro x (And.intro hx rfl)) with | intro y hy =>
      rw [(Subtype.ext hy.2.symm : x = y)]; exact hy.1
    . intro hx
      cases hm.mpr (Exists.intro x (And.intro hx rfl)) with | intro y hy =>
      rw [(Subtype.ext hy.2.symm : x = y)]; exact hy.1
  have hverts := (finite_vertices Q.sys).choose_spec
  refine Exists.intro pairs (And.intro (fun s => ?_) (And.intro (by rw [hcard_eq]; exact hres.1) ?_))
  . constructor
    . intro hs
      cases Finset.mem_image.mp hs with | intro nu hnu =>
      rw [<- hnu.2]
      have hnuA : nu.isTypeA := (Finset.mem_filter.mp hnu.1).2
      cases nu.exists_pair with | intro u hu => cases hu with | intro v huv =>
      have hne_val : Not (u.1 = v.1) := fun h => huv.1 (Subtype.ext h)
      have him_eq : liftPair nu = ({u.1, v.1} : Finset (Fin n -> Rat)) := by
        dsimp only [liftPair]; rw [huv.2, Finset.image_insert, Finset.image_singleton]
      have hcP : Complementary P u.1 v.1 :=
        (hComp_eq u.1 v.1).mp ((simpleIncidence_complementary_iff Q hd' hsimp' u v).mpr
          (gamma_typeA_arcs hnuA huv.2).1)
      rw [him_eq]
      exact And.intro (Finset.card_pair hne_val)
        (Exists.intro u.1 (Exists.intro v.1 (And.intro hne_val (And.intro rfl hcP))))
    . intro h
      cases h.2 with | intro u hu => cases hu with | intro v hv =>
      have hne_uv := hv.1
      have hs_eq := hv.2.1
      have hcP := hv.2.2
      have hcQ : Complementary Q.sys.poly u v := (hComp_eq u v).mpr hcP
      let uN : G.Node := Subtype.mk u ((hverts u).mpr hcQ.1)
      let vN : G.Node := Subtype.mk v ((hverts v).mpr hcQ.2.1)
      have hcN : G.ComplementaryNodes uN vN :=
        (simpleIncidence_complementary_iff Q hd' hsimp' uN vN).mp hcQ
      let nu := GammaNode.mkTypeA G hcN
      refine Finset.mem_image.mpr (Exists.intro nu (And.intro
        (Finset.mem_filter.mpr (And.intro (Finset.mem_univ nu) (GammaNode.mkTypeA_isTypeA hcN))) ?_))
      dsimp only [liftPair, nu, GammaNode.mkTypeA, GammaNode.mkPair]
      rw [Finset.image_insert, Finset.image_singleton, hs_eq]
  . intro s1 s2 hs1 hs2 hsne
    cases Finset.mem_image.mp hs1 with | intro nu1 hnu1 =>
    cases Finset.mem_image.mp hs2 with | intro nu2 hnu2 =>
    rw [<- hnu1.2, <- hnu2.2] at hsne
    have hnu_ne : Not (nu1 = nu2) := fun heq => hsne (congrArg liftPair heq)
    have hd_nodes := hres.2 nu1 nu2 hnu1.1 hnu2.1 hnu_ne
    rw [<- hnu1.2, <- hnu2.2, Finset.disjoint_left]
    intro x hx1 hx2
    cases Finset.mem_image.mp hx1 with | intro a1 ha1 =>
    cases Finset.mem_image.mp hx2 with | intro a2 ha2 =>
    have ha_eq : a1 = a2 := Subtype.ext (ha1.2.trans ha2.2.symm)
    exact Finset.disjoint_left.mp hd_nodes ha1.1 (by rw [ha_eq]; exact ha2.1)

/-- Corollary 2.7 (`[Burton12-P2-1]` direct simplicial ridge-diamond): if a simplicial bounded
rational polytope `P` of dimension `d > 1` has precisely `2 * d` vertices, then the number of
unordered pairs `{F, G}` of disjoint facets is even, and all such pairs are pairwise disjoint. -/
theorem cor2_7_simplicial_2d_vertices_even {n : Nat} {P : Set (Fin n -> Rat)}
    (hrat : IsRationalPolyhedron P) (hne : P.Nonempty) (hbnd : IsBounded P)
    (hd : 1 < affDim P) (hsimpl : IsSimplicial P)
    {vs : Finset (Fin n -> Rat)} (hvs : forall v, Membership.mem vs v <-> IsVertex P v)
    (h2d : vs.card = 2 * affDim P) :
    Exists fun facetPairs : Finset (Finset (Set (Fin n -> Rat))) =>
      (forall s : Finset (Set (Fin n -> Rat)), Membership.mem facetPairs s <->
        s.card = 2 /\ Exists fun F => Exists fun G =>
          Not (F = G) /\ s = ({F, G} : Finset (Set (Fin n -> Rat))) /\ DisjointFacets P F G) /\
      Even facetPairs.card /\
      (forall s1 s2, Membership.mem facetPairs s1 -> Membership.mem facetPairs s2 ->
        Not (s1 = s2) -> Disjoint s1 s2) := by
  classical
  cases Polytope.ofRational hrat hne hbnd with | mk Q hQ =>
  have hFac_eq : forall H : Set (Fin n -> Rat), IsFacet Q.sys.poly H <-> IsFacet P H := fun H => by rw [hQ]
  have hDF_eq : forall A B : Set (Fin n -> Rat), DisjointFacets Q.sys.poly A B <-> DisjointFacets P A B :=
    fun A B => by rw [hQ]
  have hd' : 1 < affDim Q.sys.poly := by rw [hQ]; exact hd
  have hsimpl' : IsSimplicial Q.sys.poly := by rw [hQ]; exact hsimpl
  let GI := simplicialPolytopeIncidence Q hd' hsimpl'
  have hverts := (finite_vertices Q.sys).choose_spec
  have hwall_card : Fintype.card GI.Wall = 2 * GI.dim := by
    let verts := (finite_vertices Q.sys).choose
    have hveq : verts = vs := by
      ext v; rw [hverts v, hvs v, hQ]
    change Fintype.card {v : Fin n -> Rat // Membership.mem verts v} = 2 * affDim Q.sys.poly
    rw [Fintype.card_coe, hveq, h2d, <- hQ]
  have hres := simpleIncidence_2d_walls_even_and_disjoint GI hwall_card
  let typeA := (Finset.univ : Finset (GammaNode GI)).filter (fun nu => nu.isTypeA)
  let fFacet : GI.Node -> Set (Fin n -> Rat) := Q.facet
  let liftFacetPair (nu : GammaNode GI) : Finset (Set (Fin n -> Rat)) := nu.1.image fFacet
  let facetPairs := typeA.image liftFacetPair
  have hf_inj : Function.Injective fFacet := Q.facet_inj
  have hcard_eq : facetPairs.card = typeA.card := by
    refine Finset.card_image_of_injOn (fun nu1 _ nu2 _ heq => ?_)
    apply Subtype.ext; ext i
    have hm := congrArg (fun s : Finset (Set (Fin n -> Rat)) => Membership.mem s (fFacet i)) heq
    simp only [liftFacetPair, Finset.mem_image] at hm
    constructor
    . intro hi
      cases (hm.mp (Exists.intro i (And.intro hi rfl))) with | intro j hj =>
      rw [hf_inj hj.2.symm]; exact hj.1
    . intro hi
      cases (hm.mpr (Exists.intro i (And.intro hi rfl))) with | intro j hj =>
      rw [hf_inj hj.2.symm]; exact hj.1
  have hiff : forall i j : GI.Node, Disjoint (fFacet i) (fFacet j) <-> GI.ComplementaryNodes i j := by
    intro i j
    rw [Q.facet_disjoint_iff_no_common_vertex i j]
    constructor
    . intro hno
      rw [SimpleIncidence.ComplementaryNodes, Finset.eq_empty_iff_forall_notMem]
      intro w hw; have hw' := Finset.mem_inter.mp hw
      exact hno (Exists.intro w.1 (And.intro ((hverts w.1).mp w.2)
        (And.intro (GI.mem_incWalls.mp hw'.1) (GI.mem_incWalls.mp hw'.2))))
    . intro hc hex; cases hex with | intro v hv =>
      let w : GI.Wall := Subtype.mk v ((hverts v).mpr hv.1)
      have hm : Membership.mem (Inter.inter (GI.incWalls i) (GI.incWalls j)) w :=
        Finset.mem_inter.mpr (And.intro (GI.mem_incWalls.mpr hv.2.1) (GI.mem_incWalls.mpr hv.2.2))
      rw [hc] at hm; exact Finset.notMem_empty w hm
  refine Exists.intro facetPairs (And.intro (fun s => ?_) (And.intro (by rw [hcard_eq]; exact hres.1) ?_))
  . constructor
    . intro hs
      cases Finset.mem_image.mp hs with | intro nu hnu =>
      rw [<- hnu.2]
      have hnuA : nu.isTypeA := (Finset.mem_filter.mp hnu.1).2
      cases nu.exists_pair with | intro i hi => cases hi with | intro j hij =>
      have hne_f : Not (fFacet i = fFacet j) := fun h => hij.1 (hf_inj h)
      have him_eq : liftFacetPair nu = ({fFacet i, fFacet j} : Finset (Set (Fin n -> Rat))) := by
        dsimp only [liftFacetPair]; rw [hij.2, Finset.image_insert, Finset.image_singleton]
      have hdf : DisjointFacets P (fFacet i) (fFacet j) :=
        (hDF_eq _ _).mp (And.intro (Q.facet_isFacet i) (And.intro (Q.facet_isFacet j)
          ((hiff i j).mpr (gamma_typeA_arcs hnuA hij.2).1)))
      rw [him_eq]
      exact And.intro (Finset.card_pair hne_f)
        (Exists.intro (fFacet i) (Exists.intro (fFacet j) (And.intro hne_f (And.intro rfl hdf))))
    . intro h
      cases h.2 with | intro F hF => cases hF with | intro G hG =>
      have hne_FG := hG.1
      have hs_eq := hG.2.1
      have hdf := hG.2.2
      cases Q.existsUnique_facet_idx ((hFac_eq F).mpr hdf.1) with | intro i hi =>
      cases Q.existsUnique_facet_idx ((hFac_eq G).mpr hdf.2.1) with | intro j hj =>
      let iG : GI.Node := i
      let jG : GI.Node := j
      have hcN : GI.ComplementaryNodes iG jG :=
        (hiff iG jG).mp (by change Disjoint (Q.facet iG) (Q.facet jG); rw [<- hi.1, <- hj.1]; exact hdf.2.2)
      let nu := GammaNode.mkTypeA GI hcN
      refine Finset.mem_image.mpr (Exists.intro nu (And.intro
        (Finset.mem_filter.mpr (And.intro (Finset.mem_univ nu) (GammaNode.mkTypeA_isTypeA hcN))) ?_))
      dsimp only [liftFacetPair, nu, GammaNode.mkTypeA, GammaNode.mkPair]
      rw [Finset.image_insert, Finset.image_singleton]
      have hi' : fFacet iG = F := hi.1.symm
      have hj' : fFacet jG = G := hj.1.symm
      rw [hi', hj', hs_eq]
  . intro s1 s2 hs1 hs2 hsne
    cases Finset.mem_image.mp hs1 with | intro nu1 hnu1 =>
    cases Finset.mem_image.mp hs2 with | intro nu2 hnu2 =>
    rw [<- hnu1.2, <- hnu2.2] at hsne
    have hnu_ne : Not (nu1 = nu2) := fun heq => hsne (congrArg liftFacetPair heq)
    have hd_nodes := hres.2 nu1 nu2 hnu1.1 hnu2.1 hnu_ne
    rw [<- hnu1.2, <- hnu2.2, Finset.disjoint_left]
    intro F hF1 hF2
    cases Finset.mem_image.mp hF1 with | intro i1 hi1 =>
    cases Finset.mem_image.mp hF2 with | intro i2 hi2 =>
    have hi_eq : i1 = i2 := hf_inj (hi1.2.trans hi2.2.symm)
    exact Finset.disjoint_left.mp hd_nodes hi1.1 (by rw [hi_eq]; exact hi2.1)

end PolytopeTheorems

section ConcreteWitnesses

/-! ### Section 4: Concrete Rational Witnesses & Boundary Controls

Self-contained rational witnesses establishing sharpness and boundary necessity:
1. `burton12_e1_d1_sharpness` (`[Burton12-E1]`): `d = 1` sharpness on `[0, 1]`.
2. `burton12_e2_unbounded_2d_ce` (`[Burton12-E2]`): unbounded 2D simple counterexample
   refuting Theorems 2.1, 2.6, 3.3 and Corollary 3.7.
3. `obs2_5_triangular_bipyramid` and `obs2_5_triangular_prism` (`Obs 2.5`).
4. `obs2_8_cube_even` (`4` pairs) vs `obs2_8_truncated_cube_odd` (`9` pairs) (`Obs 2.8`). -/

private theorem forall_fin2 (P : Fin 2 -> Prop) (h0 : P 0) (h1 : P 1) : forall i, P i := by
  intro i
  cases i with | mk k hk =>
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | _ + 2 => omega

private theorem forall_fin3 (P : Fin 3 -> Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    forall i, P i := by
  intro i
  cases i with | mk k hk =>
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

private theorem forall_fin4 (P : Fin 4 -> Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : forall i, P i := by
  intro i
  cases i with | mk k hk =>
  match k with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | _ + 4 => omega

private theorem forall_fin5 (P : Fin 5 -> Prop)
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

private theorem forall_fin6 (P : Fin 6 -> Prop)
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

private theorem forall_fin7 (P : Fin 7 -> Prop)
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

private theorem list_pos_step_mem {q n : Nat} (S : LinSys 0 q n) {w v : Fin n -> Rat} :
    forall l : List (Fin q),
      (forall k : Fin q, Membership.mem l k ->
        (S.B.mulVec w) k <= S.d k /\
        (0 < (S.B.mulVec v) k -> (S.B.mulVec w) k < S.d k)) ->
      Exists fun eps : Rat => 0 < eps /\
        forall k : Fin q, Membership.mem l k ->
          (S.B.mulVec (w + HSMul.hSMul eps v)) k <= S.d k := by
  intro l hl
  induction l with
  | nil => exact Exists.intro 1 (And.intro zero_lt_one (fun k hk => False.elim (List.not_mem_nil hk)))
  | cons k ks ih =>
    have hk_p := hl k List.mem_cons_self
    cases ih (fun k' hk' => hl k' (List.mem_cons_of_mem k hk')) with | intro eps1 heps1 =>
    have hmul : forall (e : Rat) (r : Fin q),
        (S.B.mulVec (w + HSMul.hSMul e v)) r =
          (S.B.mulVec w) r + e * (S.B.mulVec v) r := fun e r => by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt ((S.B.mulVec v) k) 0 with hvk | hvk
    . refine Exists.intro eps1 (And.intro heps1.1 (fun r hr => ?_))
      rcases List.mem_cons.mp hr with rfl | hr'
      . rw [hmul]; nlinarith [heps1.1, hk_p.1, hvk]
      . exact heps1.2 r hr'
    . have hwk : (S.B.mulVec w) k < S.d k := hk_p.2 hvk
      let eps := min eps1 ((S.d k - (S.B.mulVec w) k) / (S.B.mulVec v) k)
      have heps_pos : 0 < eps := lt_min heps1.1 (div_pos (sub_pos.mpr hwk) hvk)
      refine Exists.intro eps (And.intro heps_pos (fun r hr => ?_))
      rcases List.mem_cons.mp hr with hrk | hr'
      . rw [hrk, hmul]
        have hle1 : eps <= (S.d k - (S.B.mulVec w) k) / (S.B.mulVec v) k := min_le_right _ _
        have hle2 : eps * (S.B.mulVec v) k <=
            ((S.d k - (S.B.mulVec w) k) / (S.B.mulVec v) k) * (S.B.mulVec v) k :=
          mul_le_mul_of_nonneg_right hle1 (le_of_lt hvk)
        have hcan : ((S.d k - (S.B.mulVec w) k) / (S.B.mulVec v) k) * (S.B.mulVec v) k =
            S.d k - (S.B.mulVec w) k := by field_simp [ne_of_gt hvk]
        linarith [hle2, hcan]
      . have hrec := heps1.2 r hr'
        rw [hmul] at hrec
        rw [hmul]
        have hle1 : eps <= eps1 := min_le_left _ _
        rcases le_or_gt ((S.B.mulVec v) r) 0 with hvr | hvr
        . have hwr := (hl r (List.mem_cons_of_mem k hr')).1
          nlinarith [heps_pos, hvr, hwr]
        . nlinarith [hle1, hvr, hrec]

/-- Reusable minimal-description witness builder for `0`-equality rational systems
`S : LinSys 0 q n` with a strictly interior point `xstar` and strict facet witnesses `w i`. -/
theorem isMinimalDesc_zeroEq_of_strict_witnesses {q n : Nat} (S : LinSys 0 q n)
    (xstar : Fin n -> Rat) (hx : forall i : Fin q, (S.B.mulVec xstar) i < S.d i)
    (w : Fin q -> Fin n -> Rat) (hw_eq : forall i : Fin q, (S.B.mulVec (w i)) i = S.d i)
    (hw_lt : forall i j : Fin q, Not (j = i) -> (S.B.mulVec (w i)) j < S.d j) :
    IsMinimalDesc S.poly S /\ affDim S.poly = n /\ S.poly.Nonempty := by
  classical
  have hxS : Membership.mem S.poly xstar :=
    And.intro (Subsingleton.elim _ _) (fun i => le_of_lt (hx i))
  have hne : S.poly.Nonempty := Exists.intro xstar hxS
  have hstrict : forall j : Fin q, Exists fun x => Membership.mem S.poly x /\ (S.B.mulVec x) j < S.d j :=
    fun j => Exists.intro xstar (And.intro hxS (hx j))
  have hrel := S.exists_relInt_and_affDir_eq_ker hne hstrict
  have hker_top : LinearMap.ker S.A.mulVecLin = (Top.top : Submodule Rat (Fin n -> Rat)) :=
    Submodule.eq_top_iff'.mpr (fun v => LinearMap.mem_ker.mpr (Subsingleton.elim _ _))
  have haff_top : affDir S.poly = Top.top := by
    rw [hrel.2, hker_top]
  have haff_dim : affDim S.poly = n := by
    rw [affDim, haff_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hmin : IsMinimalDesc S.poly S := by
    refine IsMinimalDesc.mk rfl hrel.2.symm (fun i => ?_) (fun i j hij heq => ?_)
    . let F := {x | Membership.mem S.poly x /\ (S.B.mulVec x) i = S.d i}
      have hwi_S : Membership.mem S.poly (w i) := by
        refine And.intro (Subsingleton.elim _ _) (fun k => ?_)
        by_cases hki : k = i
        . rw [hki]; exact le_of_eq (hw_eq i)
        . exact le_of_lt (hw_lt i k hki)
      have hwi_F : Membership.mem F (w i) := And.intro hwi_S (hw_eq i)
      have hF_ne : F.Nonempty := Exists.intro (w i) hwi_F
      have hF_prop := (Set.ssubset_iff_of_subset (fun _ (hx' : Membership.mem F _) => hx'.1)).mpr
        (Exists.intro xstar (And.intro hxS (fun hxF => ne_of_lt (hx i) hxF.2)))
      have hF_face : IsFace S.poly F :=
        And.intro (fun _ hx' => hx'.1)
          (Or.inr (Exists.intro (S.B i) (Exists.intro (S.d i)
            (And.intro (fun x hx' => hx'.2 i) rfl))))
      have hdim_lt := affDim_lt_of_proper_face hF_ne hF_prop hF_face
      have hker_F : forall v : Fin n -> Rat,
          Membership.mem (affDir S.poly) v -> dotProduct (S.B i) v = 0 ->
          Membership.mem (affDir F) v := by
        intro v _ hv_ker
        have hstep := list_pos_step_mem S (w := w i) (v := v) (List.finRange q) (fun k _ => by
          refine And.intro (hwi_S.2 k) (fun hk_pos => ?_)
          by_cases hki : k = i
          . exfalso
            have hv0 : (S.B.mulVec v) k = 0 := by rw [hki]; exact hv_ker
            linarith
          . exact hw_lt i k hki)
        cases hstep with | intro eps heps =>
        have hw_eps_S : Membership.mem S.poly (w i + HSMul.hSMul eps v) :=
          And.intro (Subsingleton.elim _ _) (fun k => heps.2 k (List.mem_finRange k))
        have hw_eps_eq : (S.B.mulVec (w i + HSMul.hSMul eps v)) i = S.d i := by
          change dotProduct (S.B i) (w i + HSMul.hSMul eps v) = S.d i
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hv_ker, mul_zero, add_zero]
          exact hw_eq i
        have hw_eps_F : Membership.mem F (w i + HSMul.hSMul eps v) :=
          And.intro hw_eps_S hw_eps_eq
        have hv_eq : v = HSMul.hSMul (1 / eps) ((w i + HSMul.hSMul eps v) - w i) := by
          rw [add_sub_cancel_left, smul_smul,
            (by field_simp [ne_of_gt heps.1] : (1 / eps) * eps = 1), one_smul]
        rw [hv_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          (Exists.intro (w i + HSMul.hSMul eps v)
            (And.intro hw_eps_F (Exists.intro (w i) (And.intro hwi_F rfl)))))
      have hdim_le := affDim_le_face_add_one (S.B i) (S.d i) hker_F
      have hFeq : F = {x | Membership.mem S.poly x /\ dotProduct (S.B i) x = S.d i} := rfl
      rw [<- hFeq] at hdim_le
      have hdim_eq : affDim F + 1 = affDim S.poly := by omega
      exact And.intro hF_ne (And.intro hF_prop (And.intro hF_face hdim_eq))
    . have hwi_S : Membership.mem S.poly (w i) := by
        refine And.intro (Subsingleton.elim _ _) (fun k => ?_)
        by_cases hki : k = i
        . rw [hki]; exact le_of_eq (hw_eq i)
        . exact le_of_lt (hw_lt i k hki)
      have hwi_Fi : Membership.mem {x | Membership.mem S.poly x /\ (S.B.mulVec x) i = S.d i} (w i) :=
        And.intro hwi_S (hw_eq i)
      rw [heq] at hwi_Fi
      exact ne_of_lt (hw_lt i j (Ne.symm hij)) hwi_Fi.2
  exact And.intro hmin (And.intro haff_dim hne)

private theorem isSimple_iff_tightRows_of_minDesc {p q n : Nat} {P : Set (Fin n -> Rat)}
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

private theorem not_isVertex_of_symm_step {n : Nat} {P : Set (Fin n -> Rat)}
    {v d : Fin n -> Rat} (hd : Not (d = 0))
    (hp : Membership.mem P (v + d)) (hm : Membership.mem P (v - d)) :
    Not (IsVertex P v) := by
  intro hv
  rcases hv.2.2 with hEmpty | hsup
  . have hv_mem : Membership.mem ({v} : Set (Fin n -> Rat)) v := Set.mem_singleton v
    rw [hEmpty] at hv_mem
    exact hv_mem
  . cases hsup with | intro c hc => cases hc with | intro delta hcd =>
    have hc_v : dotProduct c v = delta := by
      have hv_eq : Membership.mem {x | Membership.mem P x /\ dotProduct c x = delta} v := by
        rw [<- hcd.2]; exact Set.mem_singleton v
      exact hv_eq.2
    have hcp := hcd.1 (v + d) hp
    have hcm := hcd.1 (v - d) hm
    rw [dotProduct_add, hc_v] at hcp
    rw [dotProduct_sub, hc_v] at hcm
    have hcd0 : dotProduct c d = 0 := by linarith
    have hp_mem : Membership.mem {x | Membership.mem P x /\ dotProduct c x = delta} (v + d) :=
      And.intro hp (by rw [dotProduct_add, hc_v, hcd0, add_zero])
    rw [<- hcd.2] at hp_mem
    have hvd : v + d = v := Set.mem_singleton_iff.mp hp_mem
    exact hd (by simpa using congrArg (fun x => x - v) hvd)

private theorem isVertex_of_linear_max {n : Nat} {P : Set (Fin n -> Rat)} {v : Fin n -> Rat}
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

private theorem isVertex_mem_of_subset_convexHull {n : Nat} {P : Set (Fin n -> Rat)}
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

private theorem mem_unit_interval_convexHull {n : Nat} {K : Set (Fin n -> Rat)} (hK : Convex Rat K)
    {x y : Fin n -> Rat} (hx : Membership.mem K x) (hy : Membership.mem K y)
    {t : Rat} (ht0 : 0 <= t) (ht1 : t <= 1) :
    Membership.mem K (HSMul.hSMul (1 - t) x + HSMul.hSMul t y) :=
  hK hx hy (by linarith) ht0 (by ring)

/-- Boundary `[Burton12-E1]`: the `1`-dimensional bounded rational polytope `[0, 1]` is simple,
has `2 = 2 * affDim P` facets, admits a complementary vertex pair `{0, 1}`, yet fails
Theorem 2.1 (no two vertex-disjoint pairs) and Theorem 2.6 (`1` unordered pair, not even). -/
theorem burton12_e1_d1_sharpness :
    Exists fun P : Set (Fin 1 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ IsBounded P /\ affDim P = 1 /\ IsSimple P /\
      (Exists fun fs : Finset (Set (Fin 1 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 2 * affDim P) /\
      (Exists fun u : Fin 1 -> Rat => Exists fun v : Fin 1 -> Rat => Complementary P u v) /\
      (forall pairs : Finset (Finset (Fin 1 -> Rat)),
        (forall s : Finset (Fin 1 -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 1 -> Rat)) /\ Complementary P u v) ->
        pairs.card = 1 /\ Not (Even pairs.card)) /\
      Not (Exists fun u1 : Fin 1 -> Rat => Exists fun v1 : Fin 1 -> Rat =>
        Exists fun u2 : Fin 1 -> Rat => Exists fun v2 : Fin 1 -> Rat =>
          Complementary P u1 v1 /\ Complementary P u2 v2 /\
          Disjoint ({u1, v1} : Finset (Fin 1 -> Rat)) {u2, v2}) := by
  classical
  let B1 : Matrix (Fin 2) (Fin 1) Rat := Matrix.of (fun i _ => if i.1 = 0 then -1 else 1)
  let d1 : Fin 2 -> Rat := fun i => if i.1 = 0 then 0 else 1
  let S1 : LinSys 0 2 1 := LinSys.mk 0 0 B1 d1
  let P1 := S1.poly
  have hmem : forall x : Fin 1 -> Rat, Membership.mem P1 x <-> (0 <= x 0 /\ x 0 <= 1) := by
    intro x
    have hdot0 : (S1.B.mulVec x) 0 = -x 0 := by
      simp [S1, B1, Matrix.mulVec, dotProduct]
    have hdot1 : (S1.B.mulVec x) 1 = x 0 := by
      simp [S1, B1, Matrix.mulVec, dotProduct]
    constructor
    . intro hx
      have h0 := hx.2 0; have h1 := hx.2 1
      rw [hdot0] at h0; rw [hdot1] at h1
      change (-x 0 <= 0) at h0; change (x 0 <= 1) at h1
      exact And.intro (by linarith) h1
    . intro hx
      refine And.intro (Subsingleton.elim _ _) (forall_fin2 _ ?_ ?_)
      . rw [hdot0]; change -x 0 <= 0; linarith
      . rw [hdot1]; exact hx.2
  let xstar : Fin 1 -> Rat := fun _ => 1 / 2
  let w : Fin 2 -> Fin 1 -> Rat := fun i _ => if i.1 = 0 then 0 else 1
  have hmd := isMinimalDesc_zeroEq_of_strict_witnesses S1 xstar
    (forall_fin2 _ (by norm_num [S1, B1, d1, xstar, Matrix.mulVec, dotProduct])
      (by norm_num [S1, B1, d1, xstar, Matrix.mulVec, dotProduct]))
    w
    (forall_fin2 _ (by norm_num [S1, B1, d1, w, Matrix.mulVec, dotProduct])
      (by norm_num [S1, B1, d1, w, Matrix.mulVec, dotProduct]))
    (forall_fin2 _
      (forall_fin2 _ (fun h => False.elim (h rfl))
        (fun _ => by norm_num [S1, B1, d1, w, Matrix.mulVec, dotProduct]))
      (forall_fin2 _ (fun _ => by norm_num [S1, B1, d1, w, Matrix.mulVec, dotProduct])
        (fun h => False.elim (h rfl))))
  have hmin := hmd.1
  have hdim : affDim P1 = 1 := hmd.2.1
  have hbnd : IsBounded P1 := Exists.intro 1 (fun x hx i => by
    rw [Subsingleton.elim i 0]
    have hm := (hmem x).mp hx
    exact abs_le.mpr (And.intro (by linarith) hm.2))
  let v0 : Fin 1 -> Rat := fun _ => 0
  let v1 : Fin 1 -> Rat := fun _ => 1
  have hne01 : Not (v0 = v1) := fun h => by
    have hv := congrFun h 0
    norm_num [v0, v1] at hv
  have hv0 : IsVertex P1 v0 := isVertex_of_linear_max ((hmem v0).mpr (by norm_num [v0]))
    (fun _ => -1) 0 (by norm_num [v0, dotProduct])
    (fun x hx => by simp [dotProduct]; linarith [(hmem x).mp hx])
    (fun x hx heq => by
      simp [dotProduct] at heq
      ext i; rw [Subsingleton.elim i 0]; change x 0 = 0; linarith)
  have hv1 : IsVertex P1 v1 := isVertex_of_linear_max ((hmem v1).mpr (by norm_num [v1]))
    (fun _ => 1) 1 (by norm_num [v1, dotProduct])
    (fun x hx => by simp [dotProduct]; linarith [(hmem x).mp hx])
    (fun x hx heq => by
      simp [dotProduct] at heq
      ext i; rw [Subsingleton.elim i 0]; exact heq)
  have hv_iff : forall v : Fin 1 -> Rat, IsVertex P1 v <-> v = v0 \/ v = v1 := by
    intro v
    constructor
    . intro hv
      have hconv : Set.Subset P1 (convexHull Rat (({v0, v1} : Finset (Fin 1 -> Rat)) : Set (Fin 1 -> Rat))) := by
        intro x hx
        have hxm := (hmem x).mp hx
        have hsub : x = HSMul.hSMul (1 - x 0) v0 + HSMul.hSMul (x 0) v1 := by
          ext i; rw [Subsingleton.elim i 0]; norm_num [v0, v1]
        rw [hsub]
        exact mem_unit_interval_convexHull (convex_convexHull Rat _)
          (subset_convexHull Rat _ (by simp)) (subset_convexHull Rat _ (by simp))
          hxm.1 hxm.2
      have hm := isVertex_mem_of_subset_convexHull (fun s hs => by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        . exact hv0.1
        . rw [Finset.mem_singleton.mp hs']; exact hv1.1) hconv hv
      simpa using hm
    . intro hor; rcases hor with rfl | rfl; exact hv0; exact hv1
  have htight0 : tightRows S1 v0 = ({0} : Finset (Fin 2)) := by
    ext i; simp only [mem_tightRows_iff, Finset.mem_singleton]
    revert i
    refine forall_fin2 _ ?_ ?_
    . norm_num [S1, B1, d1, v0, Matrix.mulVec, dotProduct]
    . constructor
      . intro h; exfalso; norm_num [S1, B1, d1, v0, Matrix.mulVec, dotProduct] at h
      . intro h; exact absurd h (by decide)
  have htight1 : tightRows S1 v1 = ({1} : Finset (Fin 2)) := by
    ext i; simp only [mem_tightRows_iff, Finset.mem_singleton]
    revert i
    refine forall_fin2 _ ?_ ?_
    . constructor
      . intro h; exfalso; norm_num [S1, B1, d1, v1, Matrix.mulVec, dotProduct] at h
      . intro h; exact absurd h (by decide)
    . norm_num [S1, B1, d1, v1, Matrix.mulVec, dotProduct]
  have hsimp : IsSimple P1 := (isSimple_iff_tightRows_of_minDesc hmin).mpr (fun v hv => by
    rcases (hv_iff v).mp hv with rfl | rfl
    . rw [htight0, Finset.card_singleton, hdim]
    . rw [htight1, Finset.card_singleton, hdim])
  let facet1 (i : Fin 2) : Set (Fin 1 -> Rat) :=
    {x | Membership.mem P1 x /\ (S1.B.mulVec x) i = S1.d i}
  have hfs_eq : Exists fun fs : Finset (Set (Fin 1 -> Rat)) =>
      (forall F, Membership.mem fs F <-> IsFacet P1 F) /\ fs.card = 2 * affDim P1 := by
    refine Exists.intro (Finset.univ.image facet1) (And.intro (fun F => ?_) ?_)
    . simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      . intro hi; cases hi with | intro i hi => rw [<- hi]; exact hmin.row_facet i
      . intro hF; cases every_facet_of_minimalDesc hmin hF with | intro i hi =>
        exact Exists.intro i hi.1.symm
    . rw [Finset.card_image_of_injective _ (fun i j hij => by
        by_contra hne; exact hmin.rows_distinct i j hne hij),
        Finset.card_univ, Fintype.card_fin, hdim]
  have hv0_F0 : Membership.mem (facet1 0) v0 :=
    And.intro hv0.1 (by norm_num [S1, B1, d1, v0, Matrix.mulVec, dotProduct])
  have hv1_F1 : Membership.mem (facet1 1) v1 :=
    And.intro hv1.1 (by norm_num [S1, B1, d1, v1, Matrix.mulVec, dotProduct])
  have hcomp01 : Complementary P1 v0 v1 := by
    refine And.intro hv0 (And.intro hv1 (fun hex => ?_))
    cases hex with | intro F hF =>
    cases every_facet_of_minimalDesc hmin hF.1 with | intro i hi =>
    have h0 : Membership.mem (facet1 i) v0 := by
      change Membership.mem {x | Membership.mem S1.poly x /\ (S1.B.mulVec x) i = S1.d i} v0
      rw [<- hi.1]; exact hF.2.1
    have h1 : Membership.mem (facet1 i) v1 := by
      change Membership.mem {x | Membership.mem S1.poly x /\ (S1.B.mulVec x) i = S1.d i} v1
      rw [<- hi.1]; exact hF.2.2
    have hfalse : forall j : Fin 2,
        Membership.mem (facet1 j) v0 -> Membership.mem (facet1 j) v1 -> False :=
      forall_fin2 (fun j => Membership.mem (facet1 j) v0 -> Membership.mem (facet1 j) v1 -> False)
        (fun _ h1' => absurd h1'.2 (by norm_num [S1, B1, d1, v1, Matrix.mulVec, dotProduct]))
        (fun h0' _ => absurd h0'.2 (by norm_num [S1, B1, d1, v0, Matrix.mulVec, dotProduct]))
    exact hfalse i h0 h1
  have hcomp_char : forall u v : Fin 1 -> Rat, Complementary P1 u v ->
      (u = v0 /\ v = v1) \/ (u = v1 /\ v = v0) := by
    intro u v hc
    have hne : Not (u = v) := fun heq => by
      rcases (hv_iff u).mp hc.1 with rfl | rfl
      . exact hc.2.2 (Exists.intro (facet1 0)
          (And.intro (hmin.row_facet 0) (And.intro hv0_F0 (by rw [<- heq]; exact hv0_F0))))
      . exact hc.2.2 (Exists.intro (facet1 1)
          (And.intro (hmin.row_facet 1) (And.intro hv1_F1 (by rw [<- heq]; exact hv1_F1))))
    rcases (hv_iff u).mp hc.1 with rfl | rfl <;> rcases (hv_iff v).mp hc.2.1 with rfl | rfl
    . exact False.elim (hne rfl)
    . exact Or.inl (And.intro rfl rfl)
    . exact Or.inr (And.intro rfl rfl)
    . exact False.elim (hne rfl)
  refine Exists.intro P1 (And.intro S1.isRationalPolyhedron (And.intro hmd.2.2
    (And.intro hbnd (And.intro hdim (And.intro hsimp (And.intro hfs_eq
      (And.intro (Exists.intro v0 (Exists.intro v1 hcomp01)) (And.intro ?_ ?_))))))))
  . intro pairs hp
    have heq : pairs = ({({v0, v1} : Finset (Fin 1 -> Rat))} : Finset (Finset (Fin 1 -> Rat))) := by
      ext s
      rw [hp, Finset.mem_singleton]
      constructor
      . intro hs
        cases hs.2 with | intro u hu => cases hu with | intro v hv =>
        rcases hcomp_char u v hv.2.2 with huv | huv
        . rw [hv.2.1, huv.1, huv.2]
        . rw [hv.2.1, huv.1, huv.2, Finset.pair_comm]
      . intro hs
        rw [hs]
        exact And.intro (Finset.card_pair hne01)
          (Exists.intro v0 (Exists.intro v1 (And.intro hne01 (And.intro rfl hcomp01))))
    rw [heq, Finset.card_singleton]
    refine And.intro rfl (fun hev => ?_)
    cases hev with | intro m hm => omega
  . intro hex
    cases hex with | intro u1 h1 => cases h1 with | intro v1' h2 =>
    cases h2 with | intro u2 h3 => cases h3 with | intro v2' h4 =>
    have hd := Finset.disjoint_left.mp h4.2.2
    rcases hcomp_char u1 v1' h4.1 with hA | hA <;> rcases hcomp_char u2 v2' h4.2.1 with hB | hB
    . exact hd (by rw [hA.1]; exact Finset.mem_insert_self _ _)
        (by rw [hB.1]; exact Finset.mem_insert_self _ _)
    . exact hd (by rw [hA.1]; exact Finset.mem_insert_self _ _)
        (by rw [hB.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
    . exact hd (by rw [hA.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
        (by rw [hB.1]; exact Finset.mem_insert_self _ _)
    . exact hd (by rw [hA.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
        (by rw [hB.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))

private def vec2 (a b : Rat) : Fin 2 -> Rat := fun j => if j.1 = 0 then a else b

/-- Boundary `[Burton12-E2]`: the `2`-dimensional unbounded simple rational polyhedron
`{ (x, y) | x >= 0, y >= 0, 2x + y >= 3, x + 2y >= 3 }` has `affDim P = 2 > 1` and `4 = 2 * affDim P`
facets, yet admits only `1` complementary vertex pair `{(0, 3), (3, 0)}` (refuting Theorems 2.1
and 2.6 without boundedness), and `faceJoin P {A} {C} = P` despite `Not (IsAdjacent P A C)`
(refuting Theorem 3.3 and Corollary 3.7 without boundedness). -/
theorem burton12_e2_unbounded_2d_ce :
    Exists fun P : Set (Fin 2 -> Rat) =>
      IsRationalPolyhedron P /\ P.Nonempty /\ Not (IsBounded P) /\
      1 < affDim P /\ IsSimple P /\
      (Exists fun fs : Finset (Set (Fin 2 -> Rat)) =>
        (forall F, Membership.mem fs F <-> IsFacet P F) /\ fs.card = 2 * affDim P) /\
      (Exists fun A : Fin 2 -> Rat => Exists fun C : Fin 2 -> Rat =>
        Complementary P A C /\ Not (IsAdjacent P A C) /\ faceJoin P {A} {C} = P /\
        (forall u v : Fin 2 -> Rat, Complementary P u v ->
          (u = A /\ v = C) \/ (u = C /\ v = A)) /\
        (forall u v : Fin 2 -> Rat, IsVertex P u -> IsVertex P v -> Not (u = v) ->
          faceJoin P {u} {v} = P -> (u = A /\ v = C) \/ (u = C /\ v = A))) /\
      (forall pairs : Finset (Finset (Fin 2 -> Rat)),
        (forall s : Finset (Fin 2 -> Rat), Membership.mem pairs s <->
          s.card = 2 /\ Exists fun u => Exists fun v =>
            Not (u = v) /\ s = ({u, v} : Finset (Fin 2 -> Rat)) /\ Complementary P u v) ->
        pairs.card = 1 /\ Not (Even pairs.card)) /\
      Not (Exists fun u1 : Fin 2 -> Rat => Exists fun v1 : Fin 2 -> Rat =>
        Exists fun u2 : Fin 2 -> Rat => Exists fun v2 : Fin 2 -> Rat =>
          Complementary P u1 v1 /\ Complementary P u2 v2 /\
          Disjoint ({u1, v1} : Finset (Fin 2 -> Rat)) {u2, v2}) := by
  classical
  let B2 : Matrix (Fin 4) (Fin 2) Rat := Matrix.of (fun i =>
    match i.1 with
    | 0 => vec2 (-1) 0
    | 1 => vec2 0 (-1)
    | 2 => vec2 (-2) (-1)
    | _ => vec2 (-1) (-2))
  let d2 : Fin 4 -> Rat := fun i =>
    match i.1 with | 0 => 0 | 1 => 0 | 2 => -3 | _ => -3
  let S2 : LinSys 0 4 2 := LinSys.mk 0 0 B2 d2
  let P2 := S2.poly
  have hrow : forall (x : Fin 2 -> Rat),
      (S2.B.mulVec x) 0 = -x 0 /\
      (S2.B.mulVec x) 1 = -x 1 /\
      (S2.B.mulVec x) 2 = -(2 * x 0 + x 1) /\
      (S2.B.mulVec x) 3 = -(x 0 + 2 * x 1) := by
    intro x
    simp [S2, B2, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact And.intro (by ring) (by ring)
  have hmem : forall x : Fin 2 -> Rat, Membership.mem P2 x <->
      (0 <= x 0 /\ 0 <= x 1 /\ 3 <= 2 * x 0 + x 1 /\ 3 <= x 0 + 2 * x 1) := by
    intro x
    have hr := hrow x
    constructor
    . intro hx
      have h0 := hx.2 0; have h1 := hx.2 1; have h2 := hx.2 2; have h3 := hx.2 3
      rw [hr.1] at h0; rw [hr.2.1] at h1; rw [hr.2.2.1] at h2; rw [hr.2.2.2] at h3
      change -x 0 <= 0 at h0; change -x 1 <= 0 at h1
      change -(2 * x 0 + x 1) <= -3 at h2; change -(x 0 + 2 * x 1) <= -3 at h3
      exact And.intro (by linarith) (And.intro (by linarith) (And.intro (by linarith) (by linarith)))
    . intro hx
      refine And.intro (Subsingleton.elim _ _) (forall_fin4 _ ?_ ?_ ?_ ?_)
      . rw [hr.1]; change -x 0 <= 0; linarith
      . rw [hr.2.1]; change -x 1 <= 0; linarith
      . rw [hr.2.2.1]; change -(2 * x 0 + x 1) <= -3; linarith
      . rw [hr.2.2.2]; change -(x 0 + 2 * x 1) <= -3; linarith
  let xstar := vec2 2 2
  let w : Fin 4 -> Fin 2 -> Rat := fun i =>
    match i.1 with | 0 => vec2 0 4 | 1 => vec2 4 0 | 2 => vec2 (1 / 2) 2 | _ => vec2 2 (1 / 2)
  have hmd := isMinimalDesc_zeroEq_of_strict_witnesses S2 xstar
    (forall_fin4 _ (by norm_num [S2, B2, d2, xstar, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (by norm_num [S2, B2, d2, xstar, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (by norm_num [S2, B2, d2, xstar, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (by norm_num [S2, B2, d2, xstar, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
    w
    (forall_fin4 _
      (by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
      (by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
    (forall_fin4 _
      (forall_fin4 _ (fun h => False.elim (h rfl))
        (fun _ => by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        (fun _ => by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        (fun _ => by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
      (forall_fin4 _
        (fun _ => by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        (fun h => False.elim (h rfl))
        (fun _ => by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        (fun _ => by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
      (forall_fin4 _
        (fun _ => by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        (fun _ => by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        (fun h => False.elim (h rfl))
        (fun _ => by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
      (forall_fin4 _
        (fun _ => by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        (fun _ => by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        (fun _ => by norm_num [S2, B2, d2, w, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
        (fun h => False.elim (h rfl))))
  have hmin := hmd.1
  have hdim : affDim P2 = 2 := hmd.2.1
  have hunbnd : Not (IsBounded P2) := by
    intro hb
    cases hb with | intro M hM =>
    let y := vec2 (max M 0 + 3) (max M 0 + 3)
    have hyP : Membership.mem P2 y := (hmem y).mpr (by
      have hm0 : 0 <= max M 0 := le_max_right M 0
      have hy0' : y 0 = max M 0 + 3 := by simp [y, vec2]
      have hy1' : y 1 = max M 0 + 3 := by simp [y, vec2]
      rw [hy0', hy1']
      exact And.intro (by linarith) (And.intro (by linarith) (And.intro (by linarith) (by linarith))))
    have hle := hM y hyP 0
    have hy0 : y 0 = max M 0 + 3 := by simp [y, vec2]
    rw [hy0] at hle
    have := (abs_le.mp hle).2
    linarith [le_max_left M 0]
  let A := vec2 0 3
  let B := vec2 1 1
  let C := vec2 3 0
  have hvA : IsVertex P2 A := isVertex_of_linear_max ((hmem A).mpr (by norm_num [A, vec2]))
    (vec2 (-3) (-1)) (-3) (by norm_num [A, vec2, dotProduct, Fin.sum_univ_two])
    (fun x hx => by
      have hm := (hmem x).mp hx
      simp [vec2, dotProduct, Fin.sum_univ_two]; linarith)
    (fun x hx heq => by
      have hm := (hmem x).mp hx
      simp [vec2, dotProduct, Fin.sum_univ_two] at heq
      exact funext (forall_fin2 _ (by change x 0 = 0; linarith) (by change x 1 = 3; linarith)))
  have hvB : IsVertex P2 B := isVertex_of_linear_max ((hmem B).mpr (by norm_num [B, vec2]))
    (vec2 (-1) (-1)) (-2) (by norm_num [B, vec2, dotProduct, Fin.sum_univ_two])
    (fun x hx => by
      have hm := (hmem x).mp hx
      simp [vec2, dotProduct, Fin.sum_univ_two]; linarith)
    (fun x hx heq => by
      have hm := (hmem x).mp hx
      simp [vec2, dotProduct, Fin.sum_univ_two] at heq
      exact funext (forall_fin2 _ (by change x 0 = 1; linarith) (by change x 1 = 1; linarith)))
  have hvC : IsVertex P2 C := isVertex_of_linear_max ((hmem C).mpr (by norm_num [C, vec2]))
    (vec2 (-1) (-3)) (-3) (by norm_num [C, vec2, dotProduct, Fin.sum_univ_two])
    (fun x hx => by
      have hm := (hmem x).mp hx
      simp [vec2, dotProduct, Fin.sum_univ_two]; linarith)
    (fun x hx heq => by
      have hm := (hmem x).mp hx
      simp [vec2, dotProduct, Fin.sum_univ_two] at heq
      exact funext (forall_fin2 _ (by change x 0 = 3; linarith) (by change x 1 = 0; linarith)))
  have hv_iff : forall v : Fin 2 -> Rat, IsVertex P2 v <-> v = A \/ v = B \/ v = C := by
    intro v
    constructor
    . intro hv
      have hm := (hmem v).mp hv.1
      have hm0 := hm.1; have hm1 := hm.2.1; have hm2 := hm.2.2.1; have hm3 := hm.2.2.2
      by_cases hx0 : v 0 = 0
      . by_cases hy3 : 2 * v 0 + v 1 = 3
        . left; ext i; cases i with | mk k hk => match k with
          | 0 => exact hx0
          | 1 => change v 1 = 3; linarith
          | _ + 2 => omega
        . exfalso
          have hm2_gt := lt_of_le_of_ne hm2 (Ne.symm hy3)
          let s := min 1 (v 1 - 3)
          have hs : 0 < s := lt_min zero_lt_one (by linarith)
          have hs1 : s <= 1 := min_le_left _ _
          have hs2 : s <= v 1 - 3 := min_le_right _ _
          let d := vec2 0 s
          have hd : Not (d = 0) := fun h => by
            have hd1 := congrFun h 1
            simp [d, vec2] at hd1; linarith
          exact not_isVertex_of_symm_step hd
            ((hmem (v + d)).mpr (by
              simp [d, vec2, Pi.add_apply]
              exact And.intro (by linarith) (And.intro (by linarith)
                (And.intro (by linarith) (by linarith)))))
            ((hmem (v - d)).mpr (by
              simp [d, vec2, Pi.sub_apply]
              exact And.intro (by linarith) (And.intro (by linarith)
                (And.intro (by linarith) (by linarith))))) hv
      . by_cases hy0 : v 1 = 0
        . by_cases h3 : v 0 + 2 * v 1 = 3
          . right; right; ext i; cases i with | mk k hk => match k with
            | 0 => change v 0 = 3; linarith
            | 1 => exact hy0
            | _ + 2 => omega
          . exfalso
            have hm3_gt := lt_of_le_of_ne hm3 (Ne.symm h3)
            let s := min 1 (v 0 - 3)
            have hs : 0 < s := lt_min zero_lt_one (by linarith)
            have hs1 : s <= 1 := min_le_left _ _
            have hs2 : s <= v 0 - 3 := min_le_right _ _
            let d := vec2 s 0
            have hd : Not (d = 0) := fun h => by
              have hd0 := congrFun h 0; simp [d, vec2] at hd0; linarith
            exact not_isVertex_of_symm_step hd
              ((hmem (v + d)).mpr (by
                simp [d, vec2, Pi.add_apply]
                exact And.intro (by linarith) (And.intro (by linarith)
                  (And.intro (by linarith) (by linarith)))))
              ((hmem (v - d)).mpr (by
                simp [d, vec2, Pi.sub_apply]
                exact And.intro (by linarith) (And.intro (by linarith)
                  (And.intro (by linarith) (by linarith))))) hv
        . have hx_pos : 0 < v 0 := lt_of_le_of_ne hm0 (Ne.symm hx0)
          have hy_pos : 0 < v 1 := lt_of_le_of_ne hm1 (Ne.symm hy0)
          by_cases h2 : 2 * v 0 + v 1 = 3
          . by_cases h3 : v 0 + 2 * v 1 = 3
            . right; left; ext i; cases i with | mk k hk => match k with
              | 0 => change v 0 = 1; linarith
              | 1 => change v 1 = 1; linarith
              | _ + 2 => omega
            . exfalso
              let s := min (v 0 / 2) (min (v 1 / 4) ((v 0 + 2 * v 1 - 3) / 6))
              have hs : 0 < s := lt_min (by linarith) (lt_min (by linarith)
                (by linarith [lt_of_le_of_ne hm3 (Ne.symm h3)]))
              let d := vec2 s (-2 * s)
              have hd : Not (d = 0) := fun h => by
                have hd0 := congrFun h 0; simp [d, vec2] at hd0; linarith
              have hs1 : s <= v 0 / 2 := min_le_left _ _
              have hs2 : s <= v 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
              have hs3 : s <= (v 0 + 2 * v 1 - 3) / 6 := le_trans (min_le_right _ _) (min_le_right _ _)
              exact not_isVertex_of_symm_step hd
                ((hmem (v + d)).mpr (by
                  simp [d, vec2, Pi.add_apply]
                  exact And.intro (by linarith) (And.intro (by linarith)
                    (And.intro (by linarith) (by linarith)))))
                ((hmem (v - d)).mpr (by
                  simp [d, vec2, Pi.sub_apply]
                  exact And.intro (by linarith) (And.intro (by linarith)
                    (And.intro (by linarith) (by linarith))))) hv
          . by_cases h3 : v 0 + 2 * v 1 = 3
            . exfalso
              let s := min (v 1 / 2) (min (v 0 / 4) ((2 * v 0 + v 1 - 3) / 6))
              have hs : 0 < s := lt_min (by linarith) (lt_min (by linarith)
                (by linarith [lt_of_le_of_ne hm2 (Ne.symm h2)]))
              let d := vec2 (-2 * s) s
              have hd : Not (d = 0) := fun h => by
                have hd1 := congrFun h 1; simp [d, vec2] at hd1; linarith
              have hs1 : s <= v 1 / 2 := min_le_left _ _
              have hs2 : s <= v 0 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
              have hs3 : s <= (2 * v 0 + v 1 - 3) / 6 := le_trans (min_le_right _ _) (min_le_right _ _)
              exact not_isVertex_of_symm_step hd
                ((hmem (v + d)).mpr (by
                  simp [d, vec2, Pi.add_apply]
                  exact And.intro (by linarith) (And.intro (by linarith)
                    (And.intro (by linarith) (by linarith)))))
                ((hmem (v - d)).mpr (by
                  simp [d, vec2, Pi.sub_apply]
                  exact And.intro (by linarith) (And.intro (by linarith)
                    (And.intro (by linarith) (by linarith))))) hv
            . exfalso
              let s := min (v 0 / 2) (min ((2 * v 0 + v 1 - 3) / 4) ((v 0 + 2 * v 1 - 3) / 4))
              have hs : 0 < s := lt_min (by linarith) (lt_min
                (by linarith [lt_of_le_of_ne hm2 (Ne.symm h2)])
                (by linarith [lt_of_le_of_ne hm3 (Ne.symm h3)]))
              let d := vec2 s 0
              have hd : Not (d = 0) := fun h => by
                have hd0 := congrFun h 0; simp [d, vec2] at hd0; linarith
              have hs1 : s <= v 0 / 2 := min_le_left _ _
              have hs2 : s <= (2 * v 0 + v 1 - 3) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
              have hs3 : s <= (v 0 + 2 * v 1 - 3) / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
              exact not_isVertex_of_symm_step hd
                ((hmem (v + d)).mpr (by
                  simp [d, vec2, Pi.add_apply]
                  exact And.intro (by linarith) (And.intro (by linarith)
                    (And.intro (by linarith) (by linarith)))))
                ((hmem (v - d)).mpr (by
                  simp [d, vec2, Pi.sub_apply]
                  exact And.intro (by linarith) (And.intro (by linarith)
                    (And.intro (by linarith) (by linarith))))) hv
    . intro hor; rcases hor with rfl | rfl | rfl; exact hvA; exact hvB; exact hvC
  have htA : tightRows S2 A = ({0, 2} : Finset (Fin 4)) := by
    ext i; simp only [mem_tightRows_iff, Finset.mem_insert, Finset.mem_singleton]
    revert i
    refine forall_fin4 _ ?_ ?_ ?_ ?_
    . simp [S2, B2, d2, A, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    . constructor
      . intro h; exfalso; norm_num [S2, B2, d2, A, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      . intro h; rcases h with h | h <;> exact absurd h (by decide)
    . simp [S2, B2, d2, A, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    . constructor
      . intro h; exfalso; norm_num [S2, B2, d2, A, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      . intro h; rcases h with h | h <;> exact absurd h (by decide)
  have htB : tightRows S2 B = ({2, 3} : Finset (Fin 4)) := by
    ext i; simp only [mem_tightRows_iff, Finset.mem_insert, Finset.mem_singleton]
    revert i
    refine forall_fin4 _ ?_ ?_ ?_ ?_
    . constructor
      . intro h; exfalso; norm_num [S2, B2, d2, B, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      . intro h; rcases h with h | h <;> exact absurd h (by decide)
    . constructor
      . intro h; exfalso; norm_num [S2, B2, d2, B, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      . intro h; rcases h with h | h <;> exact absurd h (by decide)
    . simp [S2, B2, d2, B, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    . simp [S2, B2, d2, B, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
  have htC : tightRows S2 C = ({1, 3} : Finset (Fin 4)) := by
    ext i; simp only [mem_tightRows_iff, Finset.mem_insert, Finset.mem_singleton]
    revert i
    refine forall_fin4 _ ?_ ?_ ?_ ?_
    . constructor
      . intro h; exfalso; norm_num [S2, B2, d2, C, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      . intro h; rcases h with h | h <;> exact absurd h (by decide)
    . simp [S2, B2, d2, C, vec2, Matrix.mulVec, dotProduct]
    . constructor
      . intro h; exfalso; norm_num [S2, B2, d2, C, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h
      . intro h; rcases h with h | h <;> exact absurd h (by decide)
    . simp [S2, B2, d2, C, vec2, Matrix.mulVec, dotProduct]
  have hsimp : IsSimple P2 := (isSimple_iff_tightRows_of_minDesc hmin).mpr (fun v hv => by
    rcases (hv_iff v).mp hv with rfl | rfl | rfl
    . rw [htA, Finset.card_pair (by decide), hdim]
    . rw [htB, Finset.card_pair (by decide), hdim]
    . rw [htC, Finset.card_pair (by decide), hdim])
  let facet2 (i : Fin 4) : Set (Fin 2 -> Rat) :=
    {x | Membership.mem P2 x /\ (S2.B.mulVec x) i = S2.d i}
  have hfs_eq : Exists fun fs : Finset (Set (Fin 2 -> Rat)) =>
      (forall F, Membership.mem fs F <-> IsFacet P2 F) /\ fs.card = 2 * affDim P2 := by
    refine Exists.intro (Finset.univ.image facet2) (And.intro (fun F => ?_) ?_)
    . simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      . intro hi; cases hi with | intro i hi => rw [<- hi]; exact hmin.row_facet i
      . intro hF; cases every_facet_of_minimalDesc hmin hF with | intro i hi =>
        exact Exists.intro i hi.1.symm
    . rw [Finset.card_image_of_injective _ (fun i j hij => by
        by_contra hne; exact hmin.rows_distinct i j hne hij),
        Finset.card_univ, Fintype.card_fin, hdim]
  have hAB_f2 : Membership.mem (facet2 2) A /\ Membership.mem (facet2 2) B := by
    refine And.intro (And.intro hvA.1 ?_) (And.intro hvB.1 ?_)
    . norm_num [S2, B2, d2, A, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    . norm_num [S2, B2, d2, B, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hBC_f3 : Membership.mem (facet2 3) B /\ Membership.mem (facet2 3) C := by
    refine And.intro (And.intro hvB.1 ?_) (And.intro hvC.1 ?_)
    . norm_num [S2, B2, d2, B, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    . norm_num [S2, B2, d2, C, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hA_f0 : Membership.mem (facet2 0) A :=
    And.intro hvA.1 (by norm_num [S2, B2, d2, A, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hC_f1 : Membership.mem (facet2 1) C :=
    And.intro hvC.1 (by norm_num [S2, B2, d2, C, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  have hneAC : Not (A = C) := fun h => by
    have hv := congrFun h 0; norm_num [A, C, vec2] at hv
  have hcompAC : Complementary P2 A C := by
    refine And.intro hvA (And.intro hvC (fun hex => ?_))
    cases hex with | intro F hF =>
    cases every_facet_of_minimalDesc hmin hF.1 with | intro i hi =>
    have hAi : Membership.mem (facet2 i) A := by
      change Membership.mem {x | Membership.mem S2.poly x /\ (S2.B.mulVec x) i = S2.d i} A
      rw [<- hi.1]; exact hF.2.1
    have hCi : Membership.mem (facet2 i) C := by
      change Membership.mem {x | Membership.mem S2.poly x /\ (S2.B.mulVec x) i = S2.d i} C
      rw [<- hi.1]; exact hF.2.2
    have hfalse : forall j : Fin 4,
        Membership.mem (facet2 j) A -> Membership.mem (facet2 j) C -> False :=
      forall_fin4 (fun j => Membership.mem (facet2 j) A -> Membership.mem (facet2 j) C -> False)
        (fun _ hC => absurd hC.2 (by norm_num [S2, B2, d2, C, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
        (fun hA _ => absurd hA.2 (by norm_num [S2, B2, d2, A, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
        (fun _ hC => absurd hC.2 (by norm_num [S2, B2, d2, C, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
        (fun hA _ => absurd hA.2 (by norm_num [S2, B2, d2, A, vec2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]))
    exact hfalse i hAi hCi
  have hcomp_char : forall u v : Fin 2 -> Rat, Complementary P2 u v ->
      (u = A /\ v = C) \/ (u = C /\ v = A) := by
    intro u v hc
    rcases (hv_iff u).mp hc.1 with rfl | rfl | rfl <;> rcases (hv_iff v).mp hc.2.1 with rfl | rfl | rfl
    . exact False.elim (hc.2.2 (Exists.intro (facet2 0) (And.intro (hmin.row_facet 0) (And.intro hA_f0 hA_f0))))
    . exact False.elim (hc.2.2 (Exists.intro (facet2 2) (And.intro (hmin.row_facet 2) hAB_f2)))
    . exact Or.inl (And.intro rfl rfl)
    . exact False.elim (hc.2.2 (Exists.intro (facet2 2) (And.intro (hmin.row_facet 2) (And.intro hAB_f2.2 hAB_f2.1))))
    . exact False.elim (hc.2.2 (Exists.intro (facet2 2) (And.intro (hmin.row_facet 2) (And.intro hAB_f2.2 hAB_f2.2))))
    . exact False.elim (hc.2.2 (Exists.intro (facet2 3) (And.intro (hmin.row_facet 3) hBC_f3)))
    . exact Or.inr (And.intro rfl rfl)
    . exact False.elim (hc.2.2 (Exists.intro (facet2 3) (And.intro (hmin.row_facet 3) (And.intro hBC_f3.2 hBC_f3.1))))
    . exact False.elim (hc.2.2 (Exists.intro (facet2 1) (And.intro (hmin.row_facet 1) (And.intro hC_f1 hC_f1))))
  have hmid : vec2 (3 / 2) (3 / 2) =
      HSMul.hSMul (1 / 2 : Rat) A + HSMul.hSMul (1 / 2 : Rat) C :=
    funext (forall_fin2 _ (by norm_num [A, C, vec2]) (by norm_num [A, C, vec2]))
  have hsup_eq_P2 : forall H : Set (Fin 2 -> Rat), IsFace P2 H ->
      Membership.mem H A -> Membership.mem H C -> H = P2 := by
    intro H hH hHA hHC
    have hH_conv : Convex Rat H := by
      rcases hH.2 with rfl | hsup
      . exact False.elim (Set.notMem_empty _ hHA)
      . cases hsup with | intro c hc => cases hc with | intro delta hcd =>
        rw [hcd.2]
        intro x hx y hy a b ha hb hab
        refine And.intro (S2.poly_convex hx.1 hy.1 ha hb hab) ?_
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hx.2, hy.2]
        calc a * delta + b * delta = (a + b) * delta := by ring
          _ = delta := by rw [hab, one_mul]
    have hH_mid : Membership.mem H (vec2 (3 / 2) (3 / 2)) := by
      rw [hmid]
      exact hH_conv hHA hHC (by norm_num) (by norm_num) (by norm_num)
    rcases hH.2 with rfl | hsup
    . exact False.elim (Set.notMem_empty _ hHA)
    . cases hsup with | intro c hc => cases hc with | intro delta hcd =>
      have hc_mid : dotProduct c (vec2 (3 / 2) (3 / 2)) = delta := by
        have hm' : Membership.mem {x | Membership.mem P2 x /\ dotProduct c x = delta}
            (vec2 (3 / 2) (3 / 2)) := by
          rw [<- hcd.2]; exact hH_mid
        exact hm'.2
      have hplus : forall d : Fin 2 -> Rat, Membership.mem P2 (vec2 (3 / 2) (3 / 2) + d) ->
          Membership.mem P2 (vec2 (3 / 2) (3 / 2) - d) -> dotProduct c d = 0 := by
        intro d hp hm
        have hp' := hcd.1 _ hp; have hm' := hcd.1 _ hm
        rw [dotProduct_add, hc_mid] at hp'; rw [dotProduct_sub, hc_mid] at hm'; linarith
      have hc0 : c 0 = 0 := by
        have hdp := hplus (vec2 (1 / 4) 0)
          ((hmem _).mpr (by norm_num [vec2])) ((hmem _).mpr (by norm_num [vec2]))
        simp [vec2, dotProduct] at hdp; linarith
      have hc1 : c 1 = 0 := by
        have hdp := hplus (vec2 0 (1 / 4))
          ((hmem _).mpr (by norm_num [vec2])) ((hmem _).mpr (by norm_num [vec2]))
        simp [vec2, dotProduct] at hdp; linarith
      have hdelta0 : delta = 0 := by
        rw [<- hc_mid]; simp [dotProduct, Fin.sum_univ_two, hc0, hc1]
      rw [hcd.2]; ext x; simp only [Set.mem_ofPred_eq]
      constructor
      . intro hx; exact hx.1
      . intro hx; exact And.intro hx (by simp [dotProduct, Fin.sum_univ_two, hc0, hc1, hdelta0])
  have hnadjAC : Not (IsAdjacent P2 A C) := by
    intro hadj
    have hch_eq : convexHull Rat ({A, C} : Set (Fin 2 -> Rat)) = P2 :=
      hsup_eq_P2 _ hadj.2.2.2 (subset_convexHull Rat _ (by simp)) (subset_convexHull Rat _ (by simp))
    have hB_in : Membership.mem (convexHull Rat ({A, C} : Set (Fin 2 -> Rat))) B := by
      rw [hch_eq]; exact hvB.1
    let H3 : Set (Fin 2 -> Rat) := {x | x 0 + x 1 = 3}
    have hH3_conv : Convex Rat H3 := fun x hx y hy a b ha hb hab => by
      change a * x 0 + b * y 0 + (a * x 1 + b * y 1) = 3
      change x 0 + x 1 = 3 at hx; change y 0 + y 1 = 3 at hy
      calc a * x 0 + b * y 0 + (a * x 1 + b * y 1)
          = a * (x 0 + x 1) + b * (y 0 + y 1) := by ring
        _ = 3 := by rw [hx, hy]; linarith
    have hsub3 : Set.Subset ({A, C} : Set (Fin 2 -> Rat)) H3 := fun x hx => by
      rcases hx with rfl | rfl <;> norm_num [H3, A, C, vec2]
    have hB3 : B 0 + B 1 = 3 := convexHull_min hsub3 hH3_conv hB_in
    norm_num [B, vec2] at hB3
  have hjoinAC : faceJoin P2 {A} {C} = P2 := by
    ext x
    constructor
    . intro hx; exact hx.1
    . intro hx
      refine And.intro hx (fun H hH hAH hCH => ?_)
      rw [hsup_eq_P2 H hH (hAH (Set.mem_singleton A)) (hCH (Set.mem_singleton C))]
      exact hx
  have hjoin_uniq : forall u v : Fin 2 -> Rat, IsVertex P2 u -> IsVertex P2 v -> Not (u = v) ->
      faceJoin P2 {u} {v} = P2 -> (u = A /\ v = C) \/ (u = C /\ v = A) := by
    intro u v hu hv huv hj
    rcases (hv_iff u).mp hu with rfl | rfl | rfl <;> rcases (hv_iff v).mp hv with rfl | rfl | rfl
    . exact False.elim (huv rfl)
    . exfalso
      have hsub := faceJoin_minimal (hmin.row_facet 2).2.2.1
        (Set.singleton_subset_iff.mpr hAB_f2.1) (Set.singleton_subset_iff.mpr hAB_f2.2)
      rw [hj] at hsub
      exact (hmin.row_facet 2).2.1.ne (Set.Subset.antisymm (hmin.row_facet 2).2.1.subset hsub)
    . exact Or.inl (And.intro rfl rfl)
    . exfalso
      have hsub := faceJoin_minimal (hmin.row_facet 2).2.2.1
        (Set.singleton_subset_iff.mpr hAB_f2.2) (Set.singleton_subset_iff.mpr hAB_f2.1)
      rw [hj] at hsub
      exact (hmin.row_facet 2).2.1.ne (Set.Subset.antisymm (hmin.row_facet 2).2.1.subset hsub)
    . exact False.elim (huv rfl)
    . exfalso
      have hsub := faceJoin_minimal (hmin.row_facet 3).2.2.1
        (Set.singleton_subset_iff.mpr hBC_f3.1) (Set.singleton_subset_iff.mpr hBC_f3.2)
      rw [hj] at hsub
      exact (hmin.row_facet 3).2.1.ne (Set.Subset.antisymm (hmin.row_facet 3).2.1.subset hsub)
    . exact Or.inr (And.intro rfl rfl)
    . exfalso
      have hsub := faceJoin_minimal (hmin.row_facet 3).2.2.1
        (Set.singleton_subset_iff.mpr hBC_f3.2) (Set.singleton_subset_iff.mpr hBC_f3.1)
      rw [hj] at hsub
      exact (hmin.row_facet 3).2.1.ne (Set.Subset.antisymm (hmin.row_facet 3).2.1.subset hsub)
    . exact False.elim (huv rfl)
  refine Exists.intro P2 (And.intro S2.isRationalPolyhedron (And.intro hmd.2.2
    (And.intro hunbnd (And.intro (by rw [hdim]; omega) (And.intro hsimp (And.intro hfs_eq
      (And.intro (Exists.intro A (Exists.intro C (And.intro hcompAC (And.intro hnadjAC
        (And.intro hjoinAC (And.intro hcomp_char hjoin_uniq)))))) (And.intro ?_ ?_))))))))
  . intro pairs hp
    have heq : pairs = ({({A, C} : Finset (Fin 2 -> Rat))} : Finset (Finset (Fin 2 -> Rat))) := by
      ext s
      rw [hp, Finset.mem_singleton]
      constructor
      . intro hs
        cases hs.2 with | intro u hu => cases hu with | intro v hv =>
        rcases hcomp_char u v hv.2.2 with huv | huv
        . rw [hv.2.1, huv.1, huv.2]
        . rw [hv.2.1, huv.1, huv.2, Finset.pair_comm]
      . intro hs
        rw [hs]
        exact And.intro (Finset.card_pair hneAC)
          (Exists.intro A (Exists.intro C (And.intro hneAC (And.intro rfl hcompAC))))
    rw [heq, Finset.card_singleton]
    refine And.intro rfl (fun hev => ?_)
    cases hev with | intro m hm => omega
  . intro hex
    cases hex with | intro u1 h1 => cases h1 with | intro v1' h2 =>
    cases h2 with | intro u2 h3 => cases h3 with | intro v2' h4 =>
    have hd := Finset.disjoint_left.mp h4.2.2
    rcases hcomp_char u1 v1' h4.1 with h1' | h1' <;> rcases hcomp_char u2 v2' h4.2.1 with h2' | h2'
    . exact hd (by rw [h1'.1]; exact Finset.mem_insert_self _ _)
        (by rw [h2'.1]; exact Finset.mem_insert_self _ _)
    . exact hd (by rw [h1'.1]; exact Finset.mem_insert_self _ _)
        (by rw [h2'.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
    . exact hd (by rw [h1'.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
        (by rw [h2'.1]; exact Finset.mem_insert_self _ _)
    . exact hd (by rw [h1'.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
        (by rw [h2'.2]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))

end ConcreteWitnesses
