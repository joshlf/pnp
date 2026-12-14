/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Tree Decompositions, Nice Tree Decompositions, and CSP Basic LP (Kolman–Koutecký 2015)

This module establishes the graph-theoretic and polyhedral foundations for Petr Kolman and
Martin Koutecký, *"Extended Formulation for CSP that is Compact for Instances of Bounded
Treewidth"*, *The Electronic Journal of Combinatorics* **22**(4):P4.30 (2015),
`https://doi.org/10.37236/5474` (`arXiv:1502.05361`).

## Main Contents

1. **General Tree Decompositions (`Section 1`):**
   - `TreeDecomp G` on finite node index `Fin numNodes` with `tree.IsTree`, bag map, vertex/edge
     coverage, and path-based running intersection.
   - Leaf peeling (`isTree_exists_leaf`, `deleteLeafGraph_isTree`) and redundant edge contraction
     (`TreeDecomp.exists_nonRedundant`).
   - Non-redundant tree decompositions on a nonempty vertex set satisfy `T.numNodes ≤ |V|`
     (`TreeDecomp.nonRedundant_card_le`) and every tree-edge separator has size at most `T.width`
     (`TreeDecomp.nonRedundant_inter_card_le`).
   - Clique-in-bag lemma (`TreeDecomp.clique_subset_bag`): every clique `U` of `G` is contained in
     some bag of `T`, supporting arbitrary-arity CSP constraints without binary restriction.
2. **Nice Tree Decompositions (`Section 2`):**
   - Inductive `NiceTree V` (`leaf`, `introduce`, `forget`, `join`) with unique tree addresses
     `NodeAddr t`, graph conversion `NiceTree.toSimpleGraph` (proved `IsTree`), and inductive
     running-intersection predicate `NiceTree.IsRunningInter`.
   - Self-contained conversion `TreeDecomp.exists_niceTreeDecomp` from any width-`τ` tree
     decomposition with `b` bags on a nonempty vertex set to a width-`τ` nice tree decomposition
     with at most `(3 * τ + 4) * b` nodes (and at most `τ + 1` nodes when `b = 1`).
   - Sharp refutation of the linear `≤ 4 * b` nice-tree-decomposition claim under `|B(leaf)| = 1`
     (`kk15_nc7_k6_refutes_4b` and general `kk15_nc7_complete_refutes_linear_b` on `K_{c+1}`).
3. **CSP Instances and Basic LP `(1)–(3)` (`Section 3`):**
   - General-arity CSP instances `CSPInstance 𝕜` over any linearly ordered field `𝕜`, constraint
     graph `constraintGraph Q`, `λ`-padded configurations `configs Q W ⊆ (Fin n → Option 𝕜)` with
     exact cardinality bound `|configs Q W| ≤ D^|W|` (equality when `H = ∅`).
   - Feasible sets `F(Q)`, `F^{ex}(Q)`, polytopes `CSP(Q)` and `CSP'(Q)`, linear projections
     `projV`, `projE`, `projId`, and the basic LP relaxation `(1)–(3)` with linear projection
     `proj1`, exact integral bijection, and weighted/payoff objective identities.
   - Explicit `K_3` independent-set `3/2 > 1` integrality gap witness (`kk15_nc5_k3_basicLP_gap`)
     showing that the basic LP `(1)–(3)` is not integral even on `K_3`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace PNP.KK15NiceTreeDecompAndCSPCore

/-! ## Section 1: General Tree Decompositions, Leaf Peeling, Contraction, and Clique-in-Bag -/

section GeneralTreeDecomp

/-- A tree decomposition `T = (V_T, E_T)` of a simple graph `G` indexed by `Fin numNodes`. -/
structure TreeDecomp {V : Type} (G : SimpleGraph V) where
  -- Number of bags (nodes) in the decomposition tree.
  numNodes : ℕ
  -- Underlying undirected tree on `Fin numNodes`.
  tree : SimpleGraph (Fin numNodes)
  -- Proof that `tree` is connected and acyclic.
  isTree : tree.IsTree
  -- Bag `B(a) ⊆ V` assigned to each tree node `a`.
  bag : Fin numNodes → Finset V
  -- Every vertex of `G` belongs to at least one bag.
  cover_vert : ∀ v : V, ∃ a : Fin numNodes, v ∈ bag a
  -- Every edge of `G` has both endpoints together in some bag.
  cover_edge : ∀ u v : V, G.Adj u v → ∃ a : Fin numNodes, u ∈ bag a ∧ v ∈ bag a
  -- Running intersection: if `v` appears in bags `a` and `b`, it appears on the `a`–`b` path.
  running_inter : ∀ (a b c : Fin numNodes) (p : tree.Path a b),
    c ∈ p.1.support → ∀ v : V, v ∈ bag a → v ∈ bag b → v ∈ bag c

/-- Treewidth `tw(T) = max_a (|B(a)| - 1)` of a tree decomposition `T`. -/
def TreeDecomp.width {V : Type} {G : SimpleGraph V} (T : TreeDecomp G) : ℕ :=
  Finset.univ.sup fun a => (T.bag a).card - 1

/-- Predicate stating that every bag of `T` has cardinality at most `τ + 1`. -/
def TreeDecomp.HasWidth {V : Type} {G : SimpleGraph V} (T : TreeDecomp G) (τ : ℕ) : Prop :=
  ∀ a : Fin T.numNodes, (T.bag a).card ≤ τ + 1

/-- `T.HasWidth T.width` holds for every tree decomposition. -/
theorem TreeDecomp.hasWidth_width {V : Type} {G : SimpleGraph V} (T : TreeDecomp G) :
    T.HasWidth T.width := by
  intro a
  have hle : (T.bag a).card - 1 ≤ T.width :=
    Finset.le_sup (f := fun x => (T.bag x).card - 1) (Finset.mem_univ a)
  omega

/-- If `T.HasWidth τ` then `T.width ≤ τ`. -/
theorem TreeDecomp.width_le_of_hasWidth {V : Type} {G : SimpleGraph V} {T : TreeDecomp G} {τ : ℕ}
    (h : T.HasWidth τ) : T.width ≤ τ := by
  unfold TreeDecomp.width
  refine Finset.sup_le fun a _ => ?_
  have := h a
  omega

/-- Every tree decomposition has at least one node (`0 < T.numNodes`). -/
theorem TreeDecomp.numNodes_pos {V : Type} {G : SimpleGraph V} (T : TreeDecomp G) :
    0 < T.numNodes := by
  have : Nonempty (Fin T.numNodes) := T.isTree.connected.nonempty
  exact (Fintype.card_pos_iff.mpr this).trans_eq (Fintype.card_fin _)

/-- A tree decomposition is non-redundant if no adjacent bags satisfy `B(a) ⊆ B(b)`. -/
def TreeDecomp.IsNonRedundant {V : Type} {G : SimpleGraph V} (T : TreeDecomp G) : Prop :=
  ∀ a b : Fin T.numNodes, T.tree.Adj a b → ¬(T.bag a ⊆ T.bag b)

/-- Bijection between `Fin (k + 1)` and `{x : Fin (k + 2) // x ≠ l}` induced by `Fin.succAbove l`. -/
noncomputable def succAboveNeEquiv {k : ℕ} (l : Fin (k + 2)) :
    Fin (k + 1) ≃ {x : Fin (k + 2) // x ≠ l} :=
  Equiv.ofBijective (fun x => ⟨l.succAbove x, Fin.succAbove_ne l x⟩)
    ⟨fun _ _ h => Fin.succAbove_right_injective (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by
       obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hy
       exact ⟨x, Subtype.ext hx⟩⟩

/-- Every finite tree on `Fin (k + 2)` possesses a leaf `l` with a unique neighbor `p`. -/
theorem isTree_exists_leaf {k : ℕ} {T : SimpleGraph (Fin (k + 2))} (hT : T.IsTree) :
    ∃ l p : Fin (k + 2), T.Adj l p ∧ ∀ w : Fin (k + 2), T.Adj l w → w = p := by
  classical
  have : Nontrivial (Fin (k + 2)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨l, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hlp, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  exact ⟨l, p, hlp, huniq⟩

/-- The induced graph obtained by deleting a single vertex `l` from a graph on `Fin (k + 2)`,
reindexed onto `Fin (k + 1)` via `Fin.succAbove l`. -/
def deleteLeafGraph {k : ℕ} (T : SimpleGraph (Fin (k + 2))) (l : Fin (k + 2)) :
    SimpleGraph (Fin (k + 1)) :=
  T.comap (Fin.succAbove l)

/-- Graph isomorphism between `deleteLeafGraph T l` and `T.induce ({l}ᶜ)`. -/
noncomputable def deleteLeafGraphIso {k : ℕ} (T : SimpleGraph (Fin (k + 2))) (l : Fin (k + 2)) :
    deleteLeafGraph T l ≃g T.induce ({l}ᶜ : Set (Fin (k + 2))) where
  toEquiv :=
    (succAboveNeEquiv l).trans
      (Equiv.subtypeEquivRight fun x => by simp [Set.mem_compl_iff, Set.mem_singleton_iff])
  map_rel_iff' := Iff.rfl

/-- Deleting a leaf `l` (unique neighbor `p`) from a tree on `Fin (k + 2)` yields a tree on
`Fin (k + 1)`. -/
theorem deleteLeafGraph_isTree {k : ℕ} {T : SimpleGraph (Fin (k + 2))} (hT : T.IsTree)
    {l p : Fin (k + 2)} (hlp : T.Adj l p) (huniq : ∀ w, T.Adj l w → w = p) :
    (deleteLeafGraph T l).IsTree := by
  classical
  have hdeg : T.degree l = 1 :=
    SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ⟨p, hlp, huniq⟩
  have hind : (T.induce ({l}ᶜ : Set (Fin (k + 2)))).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce _⟩
  exact (deleteLeafGraphIso T l).isTree_iff.mpr hind

/-- Any path in `T` starting at a leaf `l` (unique neighbor `p`) and ending at `a ≠ l` passes
through `p`. -/
theorem mem_support_of_leaf_path {k : ℕ} {T : SimpleGraph (Fin (k + 2))}
    {l p a : Fin (k + 2)} (huniq : ∀ w, T.Adj l w → w = p) (hne : a ≠ l)
    (q : T.Path l a) : p ∈ q.1.support := by
  cases hq : q.1 with
  | nil => exact absurd rfl hne
  | cons hadj rest =>
    have hwp : _ = p := huniq _ hadj
    subst hwp
    simp [SimpleGraph.Walk.support_cons]

/-- In a tree, any path between two nodes in `deleteLeafGraph T l` lifts to a path in `T`. -/
def liftDeleteLeafPath {k : ℕ} {T : SimpleGraph (Fin (k + 2))} {l : Fin (k + 2)}
    {a b : Fin (k + 1)} (q : (deleteLeafGraph T l).Path a b) :
    T.Path (l.succAbove a) (l.succAbove b) :=
  let f : deleteLeafGraph T l →g T := ⟨l.succAbove, fun h => h⟩
  ⟨q.1.map f, q.2.map Fin.succAbove_right_injective⟩

/-- Support of a lifted leaf-deleted path is the image of the original support. -/
theorem liftDeleteLeafPath_support {k : ℕ} {T : SimpleGraph (Fin (k + 2))} {l : Fin (k + 2)}
    {a b : Fin (k + 1)} (q : (deleteLeafGraph T l).Path a b) :
    (liftDeleteLeafPath q).1.support = q.1.support.map l.succAbove := by
  simp [liftDeleteLeafPath, SimpleGraph.Walk.support_map]
  intro _ _
  rfl

/-- Abstract running-intersection property on a bag-labeled finite tree. -/
def HasRunningInter {V : Type} {m : ℕ} (T : SimpleGraph (Fin m)) (bag : Fin m → Finset V) :
    Prop :=
  ∀ (a b c : Fin m) (p : T.Path a b),
    c ∈ p.1.support → ∀ v : V, v ∈ bag a → v ∈ bag b → v ∈ bag c

/-- Running intersection is inherited by `deleteLeafGraph T l`. -/
theorem hasRunningInter_deleteLeaf {V : Type} {k : ℕ} {T : SimpleGraph (Fin (k + 2))}
    {bag : Fin (k + 2) → Finset V} (hri : HasRunningInter T bag) (l : Fin (k + 2)) :
    HasRunningInter (deleteLeafGraph T l) (fun a => bag (l.succAbove a)) := by
  intro a b c q hc v ha hb
  have hc' : l.succAbove c ∈ (liftDeleteLeafPath q).1.support := by
    rw [liftDeleteLeafPath_support]
    exact List.mem_map_of_mem hc
  exact hri _ _ _ (liftDeleteLeafPath q) hc' v ha hb

/-- Abstract clique-in-bag lemma proved by leaf-peeling induction on `m` without changing `V`. -/
theorem clique_subset_bag_aux {V : Type} :
    ∀ (m : ℕ) (T : SimpleGraph (Fin m)) (_ : T.IsTree) (bag : Fin m → Finset V),
      HasRunningInter T bag →
      ∀ (U : Finset V),
        (∀ u ∈ U, ∃ a : Fin m, u ∈ bag a) →
        (∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ a : Fin m, u ∈ bag a ∧ v ∈ bag a) →
        ∃ a : Fin m, U ⊆ bag a
  | 0, _, hT, _, _, _, _, _ => by
    exfalso
    exact Fin.elim0 hT.connected.nonempty.some
  | 1, _, _, bag, _, U, hcov, _ => by
    refine ⟨0, fun u hu => ?_⟩
    obtain ⟨a, ha⟩ := hcov u hu
    rwa [Subsingleton.elim a 0] at ha
  | k + 2, T, hT, bag, hri, U, hcov, hpair => by
    classical
    obtain ⟨l, p, hlp, huniq⟩ := isTree_exists_leaf hT
    by_cases hUl : U ⊆ bag l
    · exact ⟨l, hUl⟩
    · obtain ⟨u0, hu0U, hu0l⟩ := Finset.not_subset.mp hUl
      have hno_exc : ∀ w ∈ U, w ∈ bag l → w ∈ bag p := by
        intro w hwU hwl
        have hne : w ≠ u0 := fun heq => hu0l (heq ▸ hwl)
        obtain ⟨a, hwa, hu0a⟩ := hpair w hwU u0 hu0U hne
        have hal : a ≠ l := fun heq => hu0l (heq ▸ hu0a)
        obtain ⟨q, hq⟩ := hT.connected.exists_isPath l a
        exact hri l a p ⟨q, hq⟩ (mem_support_of_leaf_path huniq hal ⟨q, hq⟩) w hwl hwa
      have hT' : (deleteLeafGraph T l).IsTree := deleteLeafGraph_isTree hT hlp huniq
      have hri' : HasRunningInter (deleteLeafGraph T l) (fun a => bag (l.succAbove a)) :=
        hasRunningInter_deleteLeaf hri l
      have hcov' : ∀ u ∈ U, ∃ a : Fin (k + 1), u ∈ bag (l.succAbove a) := by
        intro u huU
        obtain ⟨a, hua⟩ := hcov u huU
        by_cases hal : a = l
        · subst hal
          obtain ⟨p', hp'⟩ := Fin.exists_succAbove_eq hlp.ne.symm
          exact ⟨p', hp'.symm ▸ hno_exc u huU hua⟩
        · obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hal
          exact ⟨a', ha'.symm ▸ hua⟩
      have hpair' : ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
          ∃ a : Fin (k + 1), u ∈ bag (l.succAbove a) ∧ v ∈ bag (l.succAbove a) := by
        intro u huU v hvU huv
        obtain ⟨a, hua, hva⟩ := hpair u huU v hvU huv
        by_cases hal : a = l
        · subst hal
          obtain ⟨p', hp'⟩ := Fin.exists_succAbove_eq hlp.ne.symm
          exact ⟨p', hp'.symm ▸ hno_exc u huU hua, hp'.symm ▸ hno_exc v hvU hva⟩
        · obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hal
          exact ⟨a', ha'.symm ▸ hua, ha'.symm ▸ hva⟩
      obtain ⟨a', ha'⟩ := clique_subset_bag_aux (k + 1) (deleteLeafGraph T l) hT'
        (fun a => bag (l.succAbove a)) hri' U hcov' hpair'
      exact ⟨l.succAbove a', ha'⟩

/-- **Clique-in-Bag Lemma (`[KK15-E5]`):** Every clique `U` of `G` is contained in some bag of
any tree decomposition `T` of `G`. -/
theorem TreeDecomp.clique_subset_bag {V : Type} {G : SimpleGraph V}
    (T : TreeDecomp G) (U : Finset V) (hU : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) :
    ∃ a : Fin T.numNodes, U ⊆ T.bag a :=
  clique_subset_bag_aux T.numNodes T.tree T.isTree T.bag T.running_inter U
    (fun u _ => T.cover_vert u) (fun u hu v hv huv => T.cover_edge u v (hU u hu v hv huv))

/-- Abstract leaf-peeling upper bound: any non-redundant bag-labeled tree with nonempty bag union
has at most `|⋃_a B(a)|` nodes. -/
theorem nonRedundant_card_le_aux {V : Type} [DecidableEq V] :
    ∀ (m : ℕ) (T : SimpleGraph (Fin m)) (_ : T.IsTree) (bag : Fin m → Finset V),
      HasRunningInter T bag →
      (∀ a b : Fin m, T.Adj a b → ¬(bag a ⊆ bag b)) →
      (Finset.univ.biUnion bag).Nonempty →
      m ≤ (Finset.univ.biUnion bag).card
  | 0, _, _, _, _, _, _ => Nat.zero_le _
  | 1, _, _, _, _, _, hne => Finset.Nonempty.card_pos hne
  | k + 2, T, hT, bag, hri, hnr, _ => by
    obtain ⟨l, p, hlp, huniq⟩ := isTree_exists_leaf hT
    obtain ⟨vl, hvl_l, hvl_p⟩ := Finset.not_subset.mp (hnr l p hlp)
    have hvl_not_other : ∀ a : Fin (k + 1), vl ∉ bag (l.succAbove a) := by
      intro a hmem
      obtain ⟨q, hq⟩ := hT.connected.exists_isPath l (l.succAbove a)
      exact hvl_p (hri l (l.succAbove a) p ⟨q, hq⟩
        (mem_support_of_leaf_path huniq (Fin.succAbove_ne l a) ⟨q, hq⟩) vl hvl_l hmem)
    have hT' : (deleteLeafGraph T l).IsTree := deleteLeafGraph_isTree hT hlp huniq
    have hne' : (Finset.univ.biUnion (fun a : Fin (k + 1) => bag (l.succAbove a))).Nonempty := by
      obtain ⟨vp, hvp_p, _⟩ := Finset.not_subset.mp (hnr p l hlp.symm)
      obtain ⟨p', hp'⟩ := Fin.exists_succAbove_eq hlp.ne.symm
      exact ⟨vp, Finset.mem_biUnion.mpr ⟨p', Finset.mem_univ _, hp'.symm ▸ hvp_p⟩⟩
    have hih := nonRedundant_card_le_aux (k + 1) (deleteLeafGraph T l) hT'
      (fun a => bag (l.succAbove a)) (hasRunningInter_deleteLeaf hri l)
      (fun a b hab => hnr (l.succAbove a) (l.succAbove b) hab) hne'
    have hsub : Finset.univ.biUnion (fun a : Fin (k + 1) => bag (l.succAbove a)) ⊆
        (Finset.univ.biUnion bag).erase vl := by
      intro v hv
      obtain ⟨a, _, hva⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_erase.mpr ⟨fun heq => hvl_not_other a (heq ▸ hva),
        Finset.mem_biUnion.mpr ⟨l.succAbove a, Finset.mem_univ _, hva⟩⟩
    have hvl_in : vl ∈ Finset.univ.biUnion bag :=
      Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hvl_l⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hvl_in] at h1
    have hpos : 0 < (Finset.univ.biUnion bag).card := Finset.card_pos.mpr ⟨vl, hvl_in⟩
    omega

/-- **Non-Redundant Bag-Count Bound (`[KK15-E7]`):** Every non-redundant tree decomposition of a
graph on a finite nonempty vertex set `V` has at most `|V|` nodes. -/
theorem TreeDecomp.nonRedundant_card_le {V : Type} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (T : TreeDecomp G) (hnr : T.IsNonRedundant) : T.numNodes ≤ Fintype.card V := by
  classical
  have hne : (Finset.univ.biUnion T.bag).Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨a, ha⟩ := T.cover_vert v
    exact ⟨v, Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ha⟩⟩
  exact le_trans (nonRedundant_card_le_aux T.numNodes T.tree T.isTree T.bag T.running_inter hnr hne)
    (Finset.card_le_univ _)

/-- On any edge `a ~ b` of a non-redundant tree decomposition `T`, the separator `B(a) ∩ B(b)`
has cardinality at most `T.width`. -/
theorem TreeDecomp.nonRedundant_inter_card_le {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (T : TreeDecomp G) (hnr : T.IsNonRedundant) {a b : Fin T.numNodes} (hab : T.tree.Adj a b) :
    (T.bag a ∩ T.bag b).card ≤ T.width := by
  have hss : T.bag a ∩ T.bag b ⊂ T.bag a :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq =>
      hnr a b hab (heq ▸ Finset.inter_subset_right)⟩
  have hlt := Finset.card_lt_card hss
  have hw := T.hasWidth_width a
  omega

/-- Edge contraction of vertex `a` into an adjacent vertex `b` in a graph on `Fin (k + 2)`,
reindexed onto `Fin (k + 1)` via `Fin.succAbove a`. -/
def contractEdgeGraph {k : ℕ} (T : SimpleGraph (Fin (k + 2))) (a b : Fin (k + 2)) :
    SimpleGraph (Fin (k + 1)) where
  Adj x y := x ≠ y ∧
    (T.Adj (a.succAbove x) (a.succAbove y) ∨
      (a.succAbove x = b ∧ T.Adj a (a.succAbove y)) ∨
      (a.succAbove y = b ∧ T.Adj a (a.succAbove x)))
  symm := ⟨fun _ _ ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr ⟨h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h2, h3⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Vertex contraction projection `Fin (k + 2) → Fin (k + 1)` mapping `a` to `b_idx` (where
`a.succAbove b_idx = b`) and every other vertex to its `succAbove` preimage. -/
noncomputable def contractProj {k : ℕ} (a : Fin (k + 2)) (b_idx : Fin (k + 1))
    (u : Fin (k + 2)) : Fin (k + 1) :=
  if h : u = a then b_idx else (succAboveNeEquiv a).symm ⟨u, h⟩

/-- `contractProj` is a left inverse to `a.succAbove`. -/
theorem contractProj_succAbove {k : ℕ} (a : Fin (k + 2)) (b_idx : Fin (k + 1)) (x : Fin (k + 1)) :
    contractProj a b_idx (a.succAbove x) = x := by
  simp only [contractProj, Fin.succAbove_ne, ↓reduceDIte]
  exact (succAboveNeEquiv a).symm_apply_apply x

/-- `contractProj` maps `a` to `b_idx`. -/
theorem contractProj_self {k : ℕ} (a : Fin (k + 2)) (b_idx : Fin (k + 1)) :
    contractProj a b_idx a = b_idx := by
  simp [contractProj]

/-- `a.succAbove (contractProj a b_idx u)` equals `b` when `u = a` and `u` otherwise. -/
theorem succAbove_contractProj {k : ℕ} {a b : Fin (k + 2)} {b_idx : Fin (k + 1)}
    (hb : a.succAbove b_idx = b) (u : Fin (k + 2)) :
    a.succAbove (contractProj a b_idx u) = if u = a then b else u := by
  by_cases h : u = a
  · subst h; simp [contractProj_self, hb]
  · simp only [h, ↓reduceIte]
    unfold contractProj
    simp only [h, ↓reduceDIte]
    exact congrArg Subtype.val ((succAboveNeEquiv a).apply_symm_apply ⟨u, h⟩)

/-- Every edge of `T` either collapses under `contractProj` or maps to an edge of
`contractEdgeGraph T a b`. -/
theorem contractProj_adj {k : ℕ} {T : SimpleGraph (Fin (k + 2))} {a b : Fin (k + 2)}
    {b_idx : Fin (k + 1)} (hb : a.succAbove b_idx = b) {u v : Fin (k + 2)}
    (huv : T.Adj u v) (hne : contractProj a b_idx u ≠ contractProj a b_idx v) :
    (contractEdgeGraph T a b).Adj (contractProj a b_idx u) (contractProj a b_idx v) := by
  refine ⟨hne, ?_⟩
  rw [succAbove_contractProj hb u, succAbove_contractProj hb v]
  by_cases hu : u = a
  · subst hu
    have hv : v ≠ u := huv.ne.symm
    simp only [↓reduceIte, hv]
    exact Or.inr (Or.inl ⟨trivial, huv⟩)
  · by_cases hv : v = a
    · subst hv
      simp only [hu, ↓reduceIte]
      exact Or.inr (Or.inr ⟨trivial, huv.symm⟩)
    · simp only [hu, hv, ↓reduceIte]
      exact Or.inl huv

/-- Project any walk `w` in `T` to a walk in `contractEdgeGraph T a b` whose support is contained
in the image of `w.support` under `contractProj a b_idx`. -/
theorem projectWalk_contract {k : ℕ} {T : SimpleGraph (Fin (k + 2))} {a b : Fin (k + 2)}
    {b_idx : Fin (k + 1)} (hb : a.succAbove b_idx = b) {u v : Fin (k + 2)} (w : T.Walk u v) :
    ∃ q : (contractEdgeGraph T a b).Walk (contractProj a b_idx u) (contractProj a b_idx v),
      ∀ z ∈ q.support, ∃ t ∈ w.support, contractProj a b_idx t = z := by
  induction w with
  | nil =>
    exact ⟨SimpleGraph.Walk.nil, fun z hz => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      exact ⟨_, SimpleGraph.Walk.start_mem_support _, hz.symm⟩⟩
  | @cons u1 u2 u3 hadj rest ih =>
    obtain ⟨q, hq⟩ := ih
    by_cases heq : contractProj a b_idx u1 = contractProj a b_idx u2
    · refine ⟨q.copy heq.symm rfl, fun z hz => ?_⟩
      have hz' : z ∈ q.support := by simpa using hz
      obtain ⟨t, ht, rfl⟩ := hq z hz'
      exact ⟨t, by simp [SimpleGraph.Walk.support_cons, ht], rfl⟩
    · refine ⟨SimpleGraph.Walk.cons (contractProj_adj hb hadj heq) q, fun z hz => ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact ⟨u1, SimpleGraph.Walk.start_mem_support _, rfl⟩
      · obtain ⟨t, ht, rfl⟩ := hq z hz'
        exact ⟨t, by simp [SimpleGraph.Walk.support_cons, ht], rfl⟩

/-- Contracting an edge `a ~ b` of a tree on `Fin (k + 2)` yields a tree on `Fin (k + 1)`. -/
theorem contractEdgeGraph_isTree {k : ℕ} {T : SimpleGraph (Fin (k + 2))} (hT : T.IsTree)
    {a b : Fin (k + 2)} (hab : T.Adj a b) :
    (contractEdgeGraph T a b).IsTree := by
  classical
  obtain ⟨b_idx, hb⟩ := Fin.exists_succAbove_eq hab.ne.symm
  have hconn : (contractEdgeGraph T a b).Connected := by
    refine SimpleGraph.Connected.mk fun x y => ?_
    obtain ⟨w⟩ := hT.connected (a.succAbove x) (a.succAbove y)
    obtain ⟨q, _⟩ := projectWalk_contract hb w
    rw [contractProj_succAbove, contractProj_succAbove] at q
    exact ⟨q⟩
  let H := contractEdgeGraph T a b
  have hcard_T : T.edgeFinset.card + 1 = k + 2 := by
    simpa [Fintype.card_fin] using hT.card_edgeFinset
  have hab_mem : s(a, b) ∈ T.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
  have hsub_img : H.edgeFinset ⊆
      (T.edgeFinset.erase s(a, b)).image (Sym2.map (contractProj a b_idx)) := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : H.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      rcases hxy.2 with h1 | ⟨hx, h2⟩ | ⟨hy, h2⟩
      · refine Finset.mem_image.mpr ⟨s(a.succAbove x, a.succAbove y), ?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨?_, SimpleGraph.mem_edgeFinset.mpr h1⟩
          intro heq
          have ha_mem : a ∈ s(a.succAbove x, a.succAbove y) := heq ▸ Sym2.mem_mk_left a b
          rcases Sym2.mem_iff.mp ha_mem with hax | hay
          · exact Fin.succAbove_ne a x hax.symm
          · exact Fin.succAbove_ne a y hay.symm
        · simp [Sym2.map_mk, contractProj_succAbove]
      · refine Finset.mem_image.mpr ⟨s(a, a.succAbove y), ?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨?_, SimpleGraph.mem_edgeFinset.mpr h2⟩
          intro heq
          have hby : a.succAbove y = b := by
            have hb_mem : b ∈ s(a, a.succAbove y) := heq ▸ Sym2.mem_mk_right a b
            rcases Sym2.mem_iff.mp hb_mem with hba | hby'
            · exact absurd hba.symm hab.ne
            · exact hby'.symm
          exact hxy.1 (Fin.succAbove_right_injective (hx.trans hby.symm))
        · have hx_eq : x = b_idx := Fin.succAbove_right_injective (hx.trans hb.symm)
          simp [Sym2.map_mk, contractProj_self, contractProj_succAbove, hx_eq]
      · refine Finset.mem_image.mpr ⟨s(a.succAbove x, a), ?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨?_, SimpleGraph.mem_edgeFinset.mpr h2.symm⟩
          intro heq
          have hbx : a.succAbove x = b := by
            have hb_mem : b ∈ s(a.succAbove x, a) := heq ▸ Sym2.mem_mk_right a b
            rcases Sym2.mem_iff.mp hb_mem with hbx' | hba
            · exact hbx'.symm
            · exact absurd hba.symm hab.ne
          exact hxy.1 (Fin.succAbove_right_injective (hbx.trans hy.symm))
        · have hy_eq : y = b_idx := Fin.succAbove_right_injective (hy.trans hb.symm)
          simp [Sym2.map_mk, contractProj_self, contractProj_succAbove, hy_eq]
  have hcard_le : H.edgeFinset.card ≤ k := by
    have h1 := Finset.card_le_card hsub_img
    have h2 := Finset.card_image_le (s := T.edgeFinset.erase s(a, b))
      (f := Sym2.map (contractProj a b_idx))
    rw [Finset.card_erase_of_mem hab_mem] at h2
    omega
  have hcard_ge : Fintype.card (Fin (k + 1)) ≤ H.edgeFinset.card + 1 := by
    simpa [SimpleGraph.edgeFinset, Set.toFinset_card] using
      hconn.card_vert_le_card_edgeSet_add_one
  rw [Fintype.card_fin] at hcard_ge
  have hcard_eq : Nat.card H.edgeSet + 1 = Nat.card (Fin (k + 1)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      Fintype.card_fin]
    omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard_eq⟩

/-- Contracting a redundant edge `B(a) ⊆ B(b)` preserves running intersection on `Fin (k + 1)`
via walk projection and path uniqueness in trees. -/
theorem running_inter_contractEdge {V : Type} {k : ℕ} {T : SimpleGraph (Fin (k + 2))}
    (hT : T.IsTree) {bag : Fin (k + 2) → Finset V} (hri : HasRunningInter T bag)
    {a b : Fin (k + 2)} (hab : T.Adj a b) (hsub : bag a ⊆ bag b) :
    HasRunningInter (contractEdgeGraph T a b) (fun x => bag (a.succAbove x)) := by
  classical
  obtain ⟨b_idx, hb⟩ := Fin.exists_succAbove_eq hab.ne.symm
  have hH_tree : (contractEdgeGraph T a b).IsTree := contractEdgeGraph_isTree hT hab
  intro x y c q hc v hx hy
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath (a.succAbove x) (a.succAbove y)
  obtain ⟨w, hw⟩ := projectWalk_contract hb p
  have hx_eq : contractProj a b_idx (a.succAbove x) = x := contractProj_succAbove a b_idx x
  have hy_eq : contractProj a b_idx (a.succAbove y) = y := contractProj_succAbove a b_idx y
  let w' : (contractEdgeGraph T a b).Walk x y := w.copy hx_eq hy_eq
  have hq_eq : q = w'.toPath := (hH_tree.isAcyclic.subsingleton_path x y).elim _ _
  have hc_w' : c ∈ w'.support :=
    SimpleGraph.Walk.support_toPath_subset_support w' (hq_eq ▸ hc)
  have hc_w : c ∈ w.support := by simpa [w'] using hc_w'
  obtain ⟨t, ht, htc⟩ := hw c hc_w
  have hvt : v ∈ bag t := hri _ _ _ ⟨p, hp⟩ ht v hx hy
  have hsc := succAbove_contractProj hb t
  rw [htc] at hsc
  dsimp only
  rw [hsc]
  split_ifs with hta
  · subst hta; exact hsub hvt
  · exact hvt

/-- **Non-Redundant Contraction Theorem (`[KK15-E7]`):** Every tree decomposition `T` of `G`
contracts to a non-redundant tree decomposition `T'` of `G` with `T'.numNodes ≤ T.numNodes`
and `T'.width ≤ T.width`. -/
theorem TreeDecomp.exists_nonRedundant {V : Type} {G : SimpleGraph V} (T : TreeDecomp G) :
    ∃ T' : TreeDecomp G, T'.IsNonRedundant ∧ T'.numNodes ≤ T.numNodes ∧ T'.width ≤ T.width := by
  classical
  suffices h : ∀ m : ℕ, ∀ T0 : TreeDecomp G, T0.numNodes = m →
      ∃ T' : TreeDecomp G, T'.IsNonRedundant ∧ T'.numNodes ≤ T0.numNodes ∧ T'.width ≤ T0.width from
    h T.numNodes T rfl
  intro m
  induction m with
  | zero =>
    intro T0 hm
    have := T0.numNodes_pos
    omega
  | succ k ih =>
    intro T0 hm
    by_cases hnr : T0.IsNonRedundant
    · exact ⟨T0, hnr, le_rfl, le_rfl⟩
    · cases T0 with | mk numNodes tree isTree bag covV covE ri =>
      dsimp only at hm
      subst hm
      cases k with
      | zero =>
        exfalso
        apply hnr
        intro a b hab
        have ha := a.isLt
        have hb := b.isLt
        dsimp only at ha hb
        exact absurd (Fin.ext (by omega)) hab.ne
      | succ k' =>
        unfold TreeDecomp.IsNonRedundant at hnr
        push Not at hnr
        obtain ⟨a, b, hab, hsub⟩ := hnr
        obtain ⟨b_idx, hb⟩ := Fin.exists_succAbove_eq hab.ne.symm
        let T1 : TreeDecomp G :=
          { numNodes := k' + 1
            tree := contractEdgeGraph tree a b
            isTree := contractEdgeGraph_isTree isTree hab
            bag := fun x => bag (a.succAbove x)
            cover_vert := fun v => by
              obtain ⟨u, hu⟩ := covV v
              by_cases hua : u = a
              · subst hua; exact ⟨b_idx, hb.symm ▸ hsub hu⟩
              · obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hua
                exact ⟨x, hx.symm ▸ hu⟩
            cover_edge := fun u v huv => by
              obtain ⟨w, hwu, hwv⟩ := covE u v huv
              by_cases hwa : w = a
              · subst hwa; exact ⟨b_idx, hb.symm ▸ hsub hwu, hb.symm ▸ hsub hwv⟩
              · obtain ⟨x, hx⟩ := Fin.exists_succAbove_eq hwa
                exact ⟨x, hx.symm ▸ hwu, hx.symm ▸ hwv⟩
            running_inter := running_inter_contractEdge isTree ri hab hsub }
        have hT1_width : T1.width ≤ (TreeDecomp.mk (k' + 2) tree isTree bag covV covE ri).width := by
          apply TreeDecomp.width_le_of_hasWidth
          intro x
          exact (TreeDecomp.mk (k' + 2) tree isTree bag covV covE ri).hasWidth_width (a.succAbove x)
        obtain ⟨T', hnr', hn', hw'⟩ := ih T1 rfl
        exact ⟨T', hnr', by dsimp only [T1] at hn' ⊢; omega, le_trans hw' hT1_width⟩

/-- Every bag of a non-redundant tree decomposition of a graph on a nonempty vertex set is
nonempty. -/
theorem TreeDecomp.bag_nonempty_of_isNonRedundant {V : Type} [Nonempty V] {G : SimpleGraph V}
    (T : TreeDecomp G) (hnr : T.IsNonRedundant) (a : Fin T.numNodes) :
    (T.bag a).Nonempty := by
  by_cases h1 : T.numNodes = 1
  · obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨b, hb⟩ := T.cover_vert v
    have hab : b = a := Fin.ext (by have := b.isLt; have := a.isLt; omega)
    exact ⟨v, hab ▸ hb⟩
  · have hpos := T.numNodes_pos
    have h2 : 2 ≤ T.numNodes := by omega
    obtain ⟨b, hne⟩ : ∃ b : Fin T.numNodes, b ≠ a := by
      by_cases ha0 : a.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
    obtain ⟨q, _⟩ := T.isTree.connected.exists_isPath a b
    cases q with
    | nil => exact absurd rfl hne.symm
    | @cons _ w _ haw _ =>
      obtain ⟨v, hv, _⟩ := Finset.not_subset.mp (hnr a w haw)
      exact ⟨v, hv⟩

end GeneralTreeDecomp

/-! ## Section 2: Nice Tree Decompositions, Self-Contained Conversion, and `NC7` Refutation -/

section NiceTreeDecomp

/-- Inductive rooted nice tree decomposition syntax (leaf of size `1`, introduce, forget, join). -/
inductive NiceTree (V : Type) where
  -- Leaf node with singleton bag `{v}`.
  | leaf (v : V) : NiceTree V
  -- Introduce node adding a fresh vertex `v` to its single child's bag.
  | introduce (v : V) (child : NiceTree V) : NiceTree V
  -- Forget node removing vertex `v` from its single child's bag.
  | forget (v : V) (child : NiceTree V) : NiceTree V
  -- Join node combining two children with identical root bags.
  | join (left right : NiceTree V) : NiceTree V

/-- Root bag `B(r)` of a `NiceTree`. -/
def NiceTree.rootBag {V : Type} [DecidableEq V] : NiceTree V → Finset V
  | .leaf v => {v}
  | .introduce v c => insert v c.rootBag
  | .forget v c => c.rootBag.erase v
  | .join l _ => l.rootBag

/-- Total number of nodes `|V_T|` of a `NiceTree`. -/
def NiceTree.numNodes {V : Type} : NiceTree V → ℕ
  | .leaf _ => 1
  | .introduce _ c => c.numNodes + 1
  | .forget _ c => c.numNodes + 1
  | .join l r => l.numNodes + r.numNodes + 1

/-- Every `NiceTree` has at least one node. -/
theorem NiceTree.numNodes_pos {V : Type} (t : NiceTree V) : 0 < t.numNodes := by
  cases t <;> simp [NiceTree.numNodes]

/-- Union of all bags occurring anywhere in a `NiceTree`. -/
def NiceTree.allVerts {V : Type} [DecidableEq V] : NiceTree V → Finset V
  | .leaf v => {v}
  | .introduce v c => insert v c.allVerts
  | .forget _ c => c.allVerts
  | .join l r => l.allVerts ∪ r.allVerts

/-- Root bag is always a subset of `allVerts`. -/
theorem NiceTree.rootBag_subset_allVerts {V : Type} [DecidableEq V] :
    ∀ t : NiceTree V, t.rootBag ⊆ t.allVerts
  | .leaf _ => Finset.Subset.refl _
  | .introduce _ c => Finset.insert_subset_insert _ (rootBag_subset_allVerts c)
  | .forget _ c => (Finset.erase_subset _ _).trans (rootBag_subset_allVerts c)
  | .join l _ => (rootBag_subset_allVerts l).trans Finset.subset_union_left

/-- Structural well-formedness of a `NiceTree` matching Kloks / Kolman–Koutecký Sec. 1.1. -/
def NiceTree.IsWellFormed {V : Type} [DecidableEq V] : NiceTree V → Prop
  | .leaf _ => True
  | .introduce v c => v ∉ c.rootBag ∧ c.IsWellFormed
  | .forget v c => v ∈ c.rootBag ∧ c.IsWellFormed
  | .join l r => l.rootBag = r.rootBag ∧ l.IsWellFormed ∧ r.IsWellFormed

/-- Local inductive running-intersection invariant for a `NiceTree`. -/
def NiceTree.IsRunningInter {V : Type} [DecidableEq V] : NiceTree V → Prop
  | .leaf _ => True
  | .introduce v c => v ∉ c.allVerts ∧ c.IsRunningInter
  | .forget _ c => c.IsRunningInter
  | .join l r => l.allVerts ∩ r.allVerts ⊆ l.rootBag ∧ l.IsRunningInter ∧ r.IsRunningInter

/-- Unique node addresses in a `NiceTree`, preventing bag-set collisions (`[KK15-E1]`). -/
inductive NodeAddr {V : Type} : NiceTree V → Type where
  -- Root address of the current subtree.
  | here {t : NiceTree V} : NodeAddr t
  -- Address inside the child of an introduce node.
  | introChild {v : V} {c : NiceTree V} : NodeAddr c → NodeAddr (.introduce v c)
  -- Address inside the child of a forget node.
  | forgetChild {v : V} {c : NiceTree V} : NodeAddr c → NodeAddr (.forget v c)
  -- Address inside the left child of a join node.
  | joinLeft {l r : NiceTree V} : NodeAddr l → NodeAddr (.join l r)
  -- Address inside the right child of a join node.
  | joinRight {l r : NiceTree V} : NodeAddr r → NodeAddr (.join l r)

/-- Decidable equality on `NodeAddr t`. -/
def NodeAddr.decEq {V : Type} : ∀ {t : NiceTree V} (a b : NodeAddr t), Decidable (a = b)
  | _, .here, .here => isTrue rfl
  | _, .introChild a, .introChild b =>
    match NodeAddr.decEq a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun heq => h (by cases heq; rfl))
  | _, .forgetChild a, .forgetChild b =>
    match NodeAddr.decEq a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun heq => h (by cases heq; rfl))
  | _, .joinLeft a, .joinLeft b =>
    match NodeAddr.decEq a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun heq => h (by cases heq; rfl))
  | _, .joinRight a, .joinRight b =>
    match NodeAddr.decEq a b with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun heq => h (by cases heq; rfl))
  | _, .here, .introChild _ => isFalse (fun h => by cases h)
  | _, .here, .forgetChild _ => isFalse (fun h => by cases h)
  | _, .here, .joinLeft _ => isFalse (fun h => by cases h)
  | _, .here, .joinRight _ => isFalse (fun h => by cases h)
  | _, .introChild _, .here => isFalse (fun h => by cases h)
  | _, .forgetChild _, .here => isFalse (fun h => by cases h)
  | _, .joinLeft _, .here => isFalse (fun h => by cases h)
  | _, .joinLeft _, .joinRight _ => isFalse (fun h => by cases h)
  | _, .joinRight _, .here => isFalse (fun h => by cases h)
  | _, .joinRight _, .joinLeft _ => isFalse (fun h => by cases h)

instance {V : Type} {t : NiceTree V} : DecidableEq (NodeAddr t) := NodeAddr.decEq

/-- Equivalence between `NodeAddr t` and `Fin t.numNodes`. -/
def NodeAddr.equivFin {V : Type} : (t : NiceTree V) → NodeAddr t ≃ Fin t.numNodes
  | .leaf _ =>
    { toFun := fun _ => ⟨0, by simp [NiceTree.numNodes]⟩
      invFun := fun _ => .here
      left_inv := fun a => by cases a; rfl
      right_inv := fun i => Fin.ext (by have hi := i.isLt; dsimp [NiceTree.numNodes] at hi ⊢; omega) }
  | .introduce _ c =>
    let e := NodeAddr.equivFin c
    { toFun := fun
        | .here => ⟨c.numNodes, by simp [NiceTree.numNodes]⟩
        | .introChild a => ⟨(e a).val, by have := (e a).isLt; simp only [NiceTree.numNodes]; omega⟩
      invFun := fun i =>
        if h : i.val < c.numNodes then .introChild (e.symm ⟨i.val, h⟩) else .here
      left_inv := fun a => by
        cases a with
        | here => simp
        | introChild a =>
          have hlt : (e a).val < c.numNodes := (e a).isLt
          simp [hlt]
      right_inv := fun i => by
        by_cases h : i.val < c.numNodes
        · simp only [h, ↓reduceDIte]
          ext; dsimp
          exact congrArg Fin.val (e.apply_symm_apply ⟨i.val, h⟩)
        · have hi := i.isLt
          simp only [NiceTree.numNodes] at hi
          simp only [h, ↓reduceDIte]
          ext; dsimp; omega }
  | .forget _ c =>
    let e := NodeAddr.equivFin c
    { toFun := fun
        | .here => ⟨c.numNodes, by simp [NiceTree.numNodes]⟩
        | .forgetChild a => ⟨(e a).val, by have := (e a).isLt; simp only [NiceTree.numNodes]; omega⟩
      invFun := fun i =>
        if h : i.val < c.numNodes then .forgetChild (e.symm ⟨i.val, h⟩) else .here
      left_inv := fun a => by
        cases a with
        | here => simp
        | forgetChild a =>
          have hlt : (e a).val < c.numNodes := (e a).isLt
          simp [hlt]
      right_inv := fun i => by
        by_cases h : i.val < c.numNodes
        · simp only [h, ↓reduceDIte]
          ext; dsimp
          exact congrArg Fin.val (e.apply_symm_apply ⟨i.val, h⟩)
        · have hi := i.isLt
          simp only [NiceTree.numNodes] at hi
          simp only [h, ↓reduceDIte]
          ext; dsimp; omega }
  | .join l r =>
    let el := NodeAddr.equivFin l
    let er := NodeAddr.equivFin r
    { toFun := fun
        | .here => ⟨l.numNodes + r.numNodes, by simp [NiceTree.numNodes]⟩
        | .joinLeft a => ⟨(el a).val, by have := (el a).isLt; simp only [NiceTree.numNodes]; omega⟩
        | .joinRight b =>
            ⟨l.numNodes + (er b).val, by have := (er b).isLt; simp only [NiceTree.numNodes]; omega⟩
      invFun := fun i =>
        if h1 : i.val < l.numNodes then .joinLeft (el.symm ⟨i.val, h1⟩)
        else if h2 : i.val < l.numNodes + r.numNodes then
          .joinRight (er.symm ⟨i.val - l.numNodes, by omega⟩)
        else .here
      left_inv := fun a => by
        cases a with
        | here =>
          have h1 : ¬(l.numNodes + r.numNodes < l.numNodes) := by omega
          simp [h1]
        | joinLeft a =>
          have h1 : (el a).val < l.numNodes := (el a).isLt
          simp [h1]
        | joinRight b =>
          have h1 : ¬(l.numNodes + (er b).val < l.numNodes) := by omega
          have h2 : l.numNodes + (er b).val < l.numNodes + r.numNodes := by
            have := (er b).isLt; omega
          simp [h1, h2]
      right_inv := fun i => by
        by_cases h1 : i.val < l.numNodes
        · simp only [h1, ↓reduceDIte]; ext; dsimp
          exact congrArg Fin.val (el.apply_symm_apply ⟨i.val, h1⟩)
        · by_cases h2 : i.val < l.numNodes + r.numNodes
          · simp only [h1, h2, ↓reduceDIte]
            ext; dsimp
            have he := congrArg Fin.val (er.apply_symm_apply ⟨i.val - l.numNodes, by omega⟩)
            dsimp at he; omega
          · have hi := i.isLt
            simp only [NiceTree.numNodes] at hi
            simp only [h1, h2, ↓reduceDIte]; ext; dsimp; omega }

instance {V : Type} {t : NiceTree V} : Fintype (NodeAddr t) :=
  Fintype.ofEquiv (Fin t.numNodes) (NodeAddr.equivFin t).symm

/-- Exact cardinality of `NodeAddr t` equals `t.numNodes`. -/
theorem card_nodeAddr {V : Type} (t : NiceTree V) :
    Fintype.card (NodeAddr t) = t.numNodes := by
  rw [Fintype.card_congr (NodeAddr.equivFin t), Fintype.card_fin]

/-- Subtree rooted at node address `a` in `t`. -/
def NiceTree.subtreeAt {V : Type} : {t : NiceTree V} → NodeAddr t → NiceTree V
  | t, .here => t
  | .introduce _ _, .introChild a => NiceTree.subtreeAt a
  | .forget _ _, .forgetChild a => NiceTree.subtreeAt a
  | .join _ _, .joinLeft a => NiceTree.subtreeAt a
  | .join _ _, .joinRight a => NiceTree.subtreeAt a

/-- Bag `B(a)` at node address `a` in `t`. -/
def NiceTree.bagAt {V : Type} [DecidableEq V] {t : NiceTree V} (a : NodeAddr t) : Finset V :=
  (t.subtreeAt a).rootBag

/-- Every bag in `t` is contained in `t.allVerts`. -/
theorem NiceTree.bagAt_subset_allVerts {V : Type} [DecidableEq V] :
    ∀ {t : NiceTree V} (a : NodeAddr t), t.bagAt a ⊆ t.allVerts
  | _, .here => NiceTree.rootBag_subset_allVerts _
  | .introduce _ _, .introChild a => (bagAt_subset_allVerts a).trans (Finset.subset_insert _ _)
  | .forget _ _, .forgetChild a => bagAt_subset_allVerts a
  | .join _ _, .joinLeft a => (bagAt_subset_allVerts a).trans Finset.subset_union_left
  | .join _ _, .joinRight a => (bagAt_subset_allVerts a).trans Finset.subset_union_right

/-- Width `tw(t) = max_a (|B(a)| - 1)` of a `NiceTree`. -/
def NiceTree.width {V : Type} [DecidableEq V] (t : NiceTree V) : ℕ :=
  Finset.univ.sup fun a : NodeAddr t => (t.bagAt a).card - 1

/-- Every bag of `t` has cardinality at most `t.width + 1`. -/
theorem NiceTree.bagAt_card_le_width_succ {V : Type} [DecidableEq V] (t : NiceTree V)
    (a : NodeAddr t) : (t.bagAt a).card ≤ t.width + 1 := by
  have hle : (t.bagAt a).card - 1 ≤ t.width :=
    Finset.le_sup (f := fun x : NodeAddr t => (t.bagAt x).card - 1) (Finset.mem_univ a)
  omega

/-- Optional immediate parent of a node address in `t` (`none` iff root `.here`). -/
def NodeAddr.parent? {V : Type} : {t : NiceTree V} → NodeAddr t → Option (NodeAddr t)
  | _, .here => none
  | _, .introChild a => some ((NodeAddr.parent? a).elim .here .introChild)
  | _, .forgetChild a => some ((NodeAddr.parent? a).elim .here .forgetChild)
  | _, .joinLeft a => some ((NodeAddr.parent? a).elim .here .joinLeft)
  | _, .joinRight a => some ((NodeAddr.parent? a).elim .here .joinRight)

/-- Immediate parent-child relation on `NodeAddr t`: `p` is the parent of `a`. -/
def NiceTree.IsParent {V : Type} {t : NiceTree V} (p a : NodeAddr t) : Prop :=
  NodeAddr.parent? a = some p

/-- `IsParent` is irreflexive. -/
theorem NiceTree.not_isParent_self {V : Type} :
    ∀ {t : NiceTree V} (a : NodeAddr t), ¬NiceTree.IsParent a a
  | _, .here => by simp [NiceTree.IsParent, NodeAddr.parent?]
  | _, .introChild a => by
    simp only [NiceTree.IsParent, NodeAddr.parent?, Option.some.injEq]
    cases hp : NodeAddr.parent? a with
    | none => simp
    | some p =>
      intro heq
      cases heq
      exact not_isParent_self a hp
  | _, .forgetChild a => by
    simp only [NiceTree.IsParent, NodeAddr.parent?, Option.some.injEq]
    cases hp : NodeAddr.parent? a with
    | none => simp
    | some p =>
      intro heq
      cases heq
      exact not_isParent_self a hp
  | _, .joinLeft a => by
    simp only [NiceTree.IsParent, NodeAddr.parent?, Option.some.injEq]
    cases hp : NodeAddr.parent? a with
    | none => simp
    | some p =>
      intro heq
      cases heq
      exact not_isParent_self a hp
  | _, .joinRight a => by
    simp only [NiceTree.IsParent, NodeAddr.parent?, Option.some.injEq]
    cases hp : NodeAddr.parent? a with
    | none => simp
    | some p =>
      intro heq
      cases heq
      exact not_isParent_self a hp

/-- Undirected simple graph of a `NiceTree` on `NodeAddr t`. -/
def NiceTree.toSimpleGraph {V : Type} (t : NiceTree V) : SimpleGraph (NodeAddr t) where
  Adj a b := NiceTree.IsParent a b ∨ NiceTree.IsParent b a
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun a h => h.elim (NiceTree.not_isParent_self a) (NiceTree.not_isParent_self a)⟩

/-- Embedding of `c.toSimpleGraph` into `(NiceTree.introduce v c).toSimpleGraph`. -/
def NiceTree.introChildHom {V : Type} (v : V) (c : NiceTree V) :
    c.toSimpleGraph →g (NiceTree.introduce v c).toSimpleGraph where
  toFun := NodeAddr.introChild
  map_rel' := by
    intro a b h
    rcases h with h | h
    · left; unfold NiceTree.IsParent at h ⊢; simp [NodeAddr.parent?, h]
    · right; unfold NiceTree.IsParent at h ⊢; simp [NodeAddr.parent?, h]

/-- Embedding of `c.toSimpleGraph` into `(NiceTree.forget v c).toSimpleGraph`. -/
def NiceTree.forgetChildHom {V : Type} (v : V) (c : NiceTree V) :
    c.toSimpleGraph →g (NiceTree.forget v c).toSimpleGraph where
  toFun := NodeAddr.forgetChild
  map_rel' := by
    intro a b h
    rcases h with h | h
    · left; unfold NiceTree.IsParent at h ⊢; simp [NodeAddr.parent?, h]
    · right; unfold NiceTree.IsParent at h ⊢; simp [NodeAddr.parent?, h]

/-- Embedding of `l.toSimpleGraph` into `(NiceTree.join l r).toSimpleGraph`. -/
def NiceTree.joinLeftHom {V : Type} (l r : NiceTree V) :
    l.toSimpleGraph →g (NiceTree.join l r).toSimpleGraph where
  toFun := NodeAddr.joinLeft
  map_rel' := by
    intro a b h
    rcases h with h | h
    · left; unfold NiceTree.IsParent at h ⊢; simp [NodeAddr.parent?, h]
    · right; unfold NiceTree.IsParent at h ⊢; simp [NodeAddr.parent?, h]

/-- Embedding of `r.toSimpleGraph` into `(NiceTree.join l r).toSimpleGraph`. -/
def NiceTree.joinRightHom {V : Type} (l r : NiceTree V) :
    r.toSimpleGraph →g (NiceTree.join l r).toSimpleGraph where
  toFun := NodeAddr.joinRight
  map_rel' := by
    intro a b h
    rcases h with h | h
    · left; unfold NiceTree.IsParent at h ⊢; simp [NodeAddr.parent?, h]
    · right; unfold NiceTree.IsParent at h ⊢; simp [NodeAddr.parent?, h]

/-- Every node in `t.toSimpleGraph` is reachable from `NodeAddr.here`. -/
theorem NiceTree.reachable_here {V : Type} :
    ∀ {t : NiceTree V} (a : NodeAddr t), t.toSimpleGraph.Reachable a .here
  | .leaf _, .here => SimpleGraph.Reachable.refl _
  | .introduce _ _, .here => SimpleGraph.Reachable.refl _
  | .introduce v c, .introChild a => by
    have h2 : (NiceTree.introduce v c).toSimpleGraph.Adj (.introChild .here) .here :=
      Or.inr (by simp [NiceTree.IsParent, NodeAddr.parent?])
    exact ((reachable_here a).map (NiceTree.introChildHom v c)).trans h2.reachable
  | .forget _ _, .here => SimpleGraph.Reachable.refl _
  | .forget v c, .forgetChild a => by
    have h2 : (NiceTree.forget v c).toSimpleGraph.Adj (.forgetChild .here) .here :=
      Or.inr (by simp [NiceTree.IsParent, NodeAddr.parent?])
    exact ((reachable_here a).map (NiceTree.forgetChildHom v c)).trans h2.reachable
  | .join _ _, .here => SimpleGraph.Reachable.refl _
  | .join l r, .joinLeft a => by
    have h2 : (NiceTree.join l r).toSimpleGraph.Adj (.joinLeft .here) .here :=
      Or.inr (by simp [NiceTree.IsParent, NodeAddr.parent?])
    exact ((reachable_here a).map (NiceTree.joinLeftHom l r)).trans h2.reachable
  | .join l r, .joinRight b => by
    have h2 : (NiceTree.join l r).toSimpleGraph.Adj (.joinRight .here) .here :=
      Or.inr (by simp [NiceTree.IsParent, NodeAddr.parent?])
    exact ((reachable_here b).map (NiceTree.joinRightHom l r)).trans h2.reachable

/-- `t.toSimpleGraph` is always a tree (`SimpleGraph.IsTree`), proved via connectedness and the
parent-edge surjection `a ≠ .here ↦ s(parent a, a)` bounding `|E| ≤ |V| - 1`. -/
theorem NiceTree.toSimpleGraph_isTree {V : Type} (t : NiceTree V) :
    t.toSimpleGraph.IsTree := by
  classical
  have : Nonempty (NodeAddr t) := ⟨.here⟩
  have hconn : t.toSimpleGraph.Connected :=
    SimpleGraph.Connected.mk fun a b =>
      (NiceTree.reachable_here a).trans (NiceTree.reachable_here b).symm
  let edgeOf : NodeAddr t → Sym2 (NodeAddr t) := fun a =>
    s((NodeAddr.parent? a).getD .here, a)
  have hsub : t.toSimpleGraph.edgeFinset ⊆
      (Finset.univ.erase (NodeAddr.here (t := t))).image edgeOf := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : t.toSimpleGraph.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      rcases hxy with hp | hp
      · unfold NiceTree.IsParent at hp
        have hy : y ≠ .here := by
          intro h; subst h; simp [NodeAddr.parent?] at hp
        refine Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩, ?_⟩
        simp [edgeOf, hp]
      · unfold NiceTree.IsParent at hp
        have hx : x ≠ .here := by
          intro h; subst h; simp [NodeAddr.parent?] at hp
        refine Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩, ?_⟩
        simp [edgeOf, hp, Sym2.eq_swap]
  have hle : t.toSimpleGraph.edgeFinset.card + 1 ≤ Fintype.card (NodeAddr t) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le
      (s := Finset.univ.erase (NodeAddr.here (t := t))) (f := edgeOf)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h2
    have hpos : 0 < Fintype.card (NodeAddr t) := by rw [card_nodeAddr]; exact t.numNodes_pos
    omega
  have hge : Fintype.card (NodeAddr t) ≤ t.toSimpleGraph.edgeFinset.card + 1 := by
    simpa [SimpleGraph.edgeFinset, Set.toFinset_card] using
      hconn.card_vert_le_card_edgeSet_add_one
  have hcard : Nat.card t.toSimpleGraph.edgeSet + 1 = Nat.card (NodeAddr t) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
    exact le_antisymm hle hge
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩

/-- Every vertex `v ∈ t.bagAt a ∩ t.rootBag` lies in every bag along the unique path from `a`
to `here` whenever `t.IsRunningInter` and `t.IsWellFormed`. -/
theorem NiceTree.mem_path_to_here_of_runningInter {V : Type} [DecidableEq V] :
    ∀ {t : NiceTree V} (_ : t.IsWellFormed) (_ : t.IsRunningInter)
      (a c : NodeAddr t) (p : t.toSimpleGraph.Path a .here),
      c ∈ p.1.support → ∀ v : V, v ∈ t.bagAt a → v ∈ t.rootBag → v ∈ t.bagAt c
  | .leaf _, _, _, a, c, _, _, v, ha, _ => by
    cases a; cases c; exact ha
  | .introduce u child, ⟨hu_not, hwf⟩, ⟨hu_all, hri⟩, a, c, p, hc, v, ha, hr => by
    cases a with
    | here =>
      have hp_nil : p = ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩ :=
        ((NiceTree.toSimpleGraph_isTree _).isAcyclic.subsingleton_path .here .here).elim _ _
      rw [hp_nil] at hc
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc
      subst hc; exact hr
    | introChild a' =>
      have hv_all : v ∈ child.allVerts := bagAt_subset_allVerts a' ha
      have hv_ne : v ≠ u := fun h => hu_all (h ▸ hv_all)
      have hv_child : v ∈ child.rootBag := (Finset.mem_insert.mp hr).resolve_left hv_ne
      obtain ⟨q, hq⟩ := child.toSimpleGraph_isTree.connected.exists_isPath a' .here
      let f := NiceTree.introChildHom u child
      have hadj_top : (NiceTree.introduce u child).toSimpleGraph.Adj (.introChild .here) .here :=
        Or.inr (by simp [NiceTree.IsParent, NodeAddr.parent?])
      let q_lift : (NiceTree.introduce u child).toSimpleGraph.Walk (.introChild a') .here :=
        (q.map f).concat hadj_top
      have hq_lift_path : q_lift.IsPath :=
        (hq.map fun _ _ h => by cases h; rfl).concat
          (by simp [SimpleGraph.Walk.support_map, f, NiceTree.introChildHom]) hadj_top
      have hp_eq : p = ⟨q_lift, hq_lift_path⟩ :=
        ((NiceTree.toSimpleGraph_isTree _).isAcyclic.subsingleton_path _ _).elim _ _
      rw [hp_eq] at hc
      simp only [q_lift, SimpleGraph.Walk.support_concat, List.mem_append,
        SimpleGraph.Walk.support_map, List.mem_map, List.mem_singleton, f,
        NiceTree.introChildHom] at hc
      rcases hc with ⟨c', hc', rfl⟩ | rfl
      · exact mem_path_to_here_of_runningInter hwf hri a' c' ⟨q, hq⟩ hc' v ha hv_child
      · exact hr
  | .forget u child, ⟨_, hwf⟩, hri, a, c, p, hc, v, ha, hr => by
    cases a with
    | here =>
      have hp_nil : p = ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩ :=
        ((NiceTree.toSimpleGraph_isTree _).isAcyclic.subsingleton_path .here .here).elim _ _
      rw [hp_nil] at hc
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc
      subst hc; exact hr
    | forgetChild a' =>
      have hv_child : v ∈ child.rootBag := Finset.erase_subset u child.rootBag hr
      obtain ⟨q, hq⟩ := child.toSimpleGraph_isTree.connected.exists_isPath a' .here
      let f := NiceTree.forgetChildHom u child
      have hadj_top : (NiceTree.forget u child).toSimpleGraph.Adj (.forgetChild .here) .here :=
        Or.inr (by simp [NiceTree.IsParent, NodeAddr.parent?])
      let q_lift : (NiceTree.forget u child).toSimpleGraph.Walk (.forgetChild a') .here :=
        (q.map f).concat hadj_top
      have hq_lift_path : q_lift.IsPath :=
        (hq.map fun _ _ h => by cases h; rfl).concat
          (by simp [SimpleGraph.Walk.support_map, f, NiceTree.forgetChildHom]) hadj_top
      have hp_eq : p = ⟨q_lift, hq_lift_path⟩ :=
        ((NiceTree.toSimpleGraph_isTree _).isAcyclic.subsingleton_path _ _).elim _ _
      rw [hp_eq] at hc
      simp only [q_lift, SimpleGraph.Walk.support_concat, List.mem_append,
        SimpleGraph.Walk.support_map, List.mem_map, List.mem_singleton, f,
        NiceTree.forgetChildHom] at hc
      rcases hc with ⟨c', hc', rfl⟩ | rfl
      · exact mem_path_to_here_of_runningInter hwf hri a' c' ⟨q, hq⟩ hc' v ha hv_child
      · exact hr
  | .join l r, ⟨hlr, hwfl, hwfr⟩, ⟨_, hril, hrir⟩, a, c, p, hc, v, ha, hr => by
    cases a with
    | here =>
      have hp_nil : p = ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil⟩ :=
        ((NiceTree.toSimpleGraph_isTree _).isAcyclic.subsingleton_path .here .here).elim _ _
      rw [hp_nil] at hc
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hc
      subst hc; exact hr
    | joinLeft a' =>
      obtain ⟨q, hq⟩ := l.toSimpleGraph_isTree.connected.exists_isPath a' .here
      let f := NiceTree.joinLeftHom l r
      have hadj_top : (NiceTree.join l r).toSimpleGraph.Adj (.joinLeft .here) .here :=
        Or.inr (by simp [NiceTree.IsParent, NodeAddr.parent?])
      let q_lift : (NiceTree.join l r).toSimpleGraph.Walk (.joinLeft a') .here :=
        (q.map f).concat hadj_top
      have hq_lift_path : q_lift.IsPath :=
        (hq.map fun _ _ h => by cases h; rfl).concat
          (by simp [SimpleGraph.Walk.support_map, f, NiceTree.joinLeftHom]) hadj_top
      have hp_eq : p = ⟨q_lift, hq_lift_path⟩ :=
        ((NiceTree.toSimpleGraph_isTree _).isAcyclic.subsingleton_path _ _).elim _ _
      rw [hp_eq] at hc
      simp only [q_lift, SimpleGraph.Walk.support_concat, List.mem_append,
        SimpleGraph.Walk.support_map, List.mem_map, List.mem_singleton, f,
        NiceTree.joinLeftHom] at hc
      rcases hc with ⟨c', hc', rfl⟩ | rfl
      · exact mem_path_to_here_of_runningInter hwfl hril a' c' ⟨q, hq⟩ hc' v ha hr
      · exact hr
    | joinRight b' =>
      obtain ⟨q, hq⟩ := r.toSimpleGraph_isTree.connected.exists_isPath b' .here
      let f := NiceTree.joinRightHom l r
      have hadj_top : (NiceTree.join l r).toSimpleGraph.Adj (.joinRight .here) .here :=
        Or.inr (by simp [NiceTree.IsParent, NodeAddr.parent?])
      let q_lift : (NiceTree.join l r).toSimpleGraph.Walk (.joinRight b') .here :=
        (q.map f).concat hadj_top
      have hq_lift_path : q_lift.IsPath :=
        (hq.map fun _ _ h => by cases h; rfl).concat
          (by simp [SimpleGraph.Walk.support_map, f, NiceTree.joinRightHom]) hadj_top
      have hp_eq : p = ⟨q_lift, hq_lift_path⟩ :=
        ((NiceTree.toSimpleGraph_isTree _).isAcyclic.subsingleton_path _ _).elim _ _
      rw [hp_eq] at hc
      simp only [q_lift, SimpleGraph.Walk.support_concat, List.mem_append,
        SimpleGraph.Walk.support_map, List.mem_map, List.mem_singleton, f,
        NiceTree.joinRightHom] at hc
      rcases hc with ⟨c', hc', rfl⟩ | rfl
      · exact mem_path_to_here_of_runningInter hwfr hrir b' c' ⟨q, hq⟩ hc' v ha (hlr ▸ hr)
      · exact hr

/-- Local inductive running intersection implies global path-based running intersection on
`t.toSimpleGraph`. -/
theorem NiceTree.running_inter_path {V : Type} [DecidableEq V] :
    ∀ {t : NiceTree V} (_ : t.IsWellFormed) (_ : t.IsRunningInter)
      (a b c : NodeAddr t) (p : t.toSimpleGraph.Path a b),
      c ∈ p.1.support → ∀ v : V, v ∈ t.bagAt a → v ∈ t.bagAt b → v ∈ t.bagAt c
  | .leaf _, _, _, a, b, c, _, _, v, ha, _ => by
    cases a; cases b; cases c; exact ha
  | .introduce u child, ⟨hu_not, hwf⟩, ⟨hu_all, hri⟩, a, b, c, p, hc, v, ha, hb => by
    cases a with
    | here =>
      have hp_rev : c ∈ p.1.reverse.support := by
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact mem_path_to_here_of_runningInter (t := .introduce u child) ⟨hu_not, hwf⟩ ⟨hu_all, hri⟩
        b c ⟨p.1.reverse, SimpleGraph.Walk.IsPath.reverse p.2⟩ hp_rev v hb ha
    | introChild a' =>
      cases b with
      | here =>
        exact mem_path_to_here_of_runningInter (t := .introduce u child) ⟨hu_not, hwf⟩
          ⟨hu_all, hri⟩ (.introChild a') c p hc v ha hb
      | introChild b' =>
        obtain ⟨q, hq⟩ := child.toSimpleGraph_isTree.connected.exists_isPath a' b'
        let f := NiceTree.introChildHom u child
        have hql : (q.map f).IsPath := hq.map fun _ _ h => by cases h; rfl
        have hp_eq : p = ⟨q.map f, hql⟩ :=
          ((NiceTree.toSimpleGraph_isTree _).isAcyclic.subsingleton_path _ _).elim _ _
        rw [hp_eq] at hc
        simp only [SimpleGraph.Walk.support_map, List.mem_map, f, NiceTree.introChildHom] at hc
        obtain ⟨c', hc', rfl⟩ := hc
        exact running_inter_path hwf hri a' b' c' ⟨q, hq⟩ hc' v ha hb
  | .forget u child, ⟨hu_mem, hwf⟩, hri, a, b, c, p, hc, v, ha, hb => by
    cases a with
    | here =>
      have hp_rev : c ∈ p.1.reverse.support := by
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact mem_path_to_here_of_runningInter (t := .forget u child) ⟨hu_mem, hwf⟩ hri b c
        ⟨p.1.reverse, SimpleGraph.Walk.IsPath.reverse p.2⟩ hp_rev v hb ha
    | forgetChild a' =>
      cases b with
      | here =>
        exact mem_path_to_here_of_runningInter (t := .forget u child) ⟨hu_mem, hwf⟩ hri
          (.forgetChild a') c p hc v ha hb
      | forgetChild b' =>
        obtain ⟨q, hq⟩ := child.toSimpleGraph_isTree.connected.exists_isPath a' b'
        let f := NiceTree.forgetChildHom u child
        have hql : (q.map f).IsPath := hq.map fun _ _ h => by cases h; rfl
        have hp_eq : p = ⟨q.map f, hql⟩ :=
          ((NiceTree.toSimpleGraph_isTree _).isAcyclic.subsingleton_path _ _).elim _ _
        rw [hp_eq] at hc
        simp only [SimpleGraph.Walk.support_map, List.mem_map, f, NiceTree.forgetChildHom] at hc
        obtain ⟨c', hc', rfl⟩ := hc
        exact running_inter_path hwf hri a' b' c' ⟨q, hq⟩ hc' v ha hb
  | .join l r, ⟨hlr, hwfl, hwfr⟩, ⟨hsep, hril, hrir⟩, a, b, c, p, hc, v, ha, hb => by
    have hcross : ∀ (a' : NodeAddr l) (b' : NodeAddr r)
        (q : (NiceTree.join l r).toSimpleGraph.Path (.joinLeft a') (.joinRight b')),
        c ∈ q.1.support → v ∈ (NiceTree.join l r).bagAt (.joinLeft a') →
        v ∈ (NiceTree.join l r).bagAt (.joinRight b') → v ∈ (NiceTree.join l r).bagAt c := by
      intro a' b' q hcq ha' hb'
      have hv_root : v ∈ l.rootBag :=
        hsep (Finset.mem_inter.mpr ⟨bagAt_subset_allVerts a' ha', bagAt_subset_allVerts b' hb'⟩)
      obtain ⟨ql, hql⟩ := l.toSimpleGraph_isTree.connected.exists_isPath a' .here
      obtain ⟨qr, hqr⟩ := r.toSimpleGraph_isTree.connected.exists_isPath .here b'
      let fL := NiceTree.joinLeftHom l r
      let fR := NiceTree.joinRightHom l r
      have hadjL : (NiceTree.join l r).toSimpleGraph.Adj (fL .here) .here :=
        Or.inr (by simp [NiceTree.IsParent, NodeAddr.parent?, fL, NiceTree.joinLeftHom])
      have hadjR : (NiceTree.join l r).toSimpleGraph.Adj .here (fR .here) :=
        Or.inl (by simp [NiceTree.IsParent, NodeAddr.parent?, fR, NiceTree.joinRightHom])
      let w1 := (ql.map fL).concat hadjL
      let w2 := SimpleGraph.Walk.cons hadjR (qr.map fR)
      let w := w1.append w2
      have hw1_sup : w1.support = ql.support.map NodeAddr.joinLeft ++ [.here] := by
        dsimp only [w1]; rw [SimpleGraph.Walk.support_concat, SimpleGraph.Walk.support_map]; rfl
      have hw2_sup : w2.support = .here :: qr.support.map NodeAddr.joinRight := by
        dsimp only [w2]; rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_map]; rfl
      have hw_sup : w.support =
          (ql.support.map NodeAddr.joinLeft ++ [.here]) ++ qr.support.map NodeAddr.joinRight := by
        dsimp only [w]; rw [SimpleGraph.Walk.support_append, hw1_sup, hw2_sup]; simp
      have hw : w.IsPath := by
        refine SimpleGraph.Walk.IsPath.mk' ?_
        rw [hw_sup, List.nodup_append]
        refine ⟨?_, hqr.support_nodup.map (fun _ _ h => by cases h; rfl), ?_⟩
        · rw [List.nodup_append]
          refine ⟨hql.support_nodup.map (fun _ _ h => by cases h; rfl),
            List.nodup_singleton _, fun x hx y hy heq => ?_⟩
          subst heq
          simp only [List.mem_singleton] at hy; subst hy
          simp only [List.mem_map] at hx
          obtain ⟨_, _, hcon⟩ := hx; cases hcon
        · intro x hx y hy heq
          subst heq
          simp only [List.mem_append, List.mem_map, List.mem_singleton] at hx hy
          obtain ⟨_, _, hyeq⟩ := hy; subst hyeq
          rcases hx with ⟨_, _, hcon⟩ | hcon <;> cases hcon
      have hq_eq : q = ⟨w, hw⟩ :=
        ((NiceTree.toSimpleGraph_isTree _).isAcyclic.subsingleton_path _ _).elim _ _
      have hcw : c ∈ w.support := by
        have hsup : q.1.support = w.support :=
          congrArg (fun (p : (NiceTree.join l r).toSimpleGraph.Path (.joinLeft a') (.joinRight b')) =>
            p.1.support) hq_eq
        exact hsup ▸ hcq
      rw [hw_sup] at hcw
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hcw
      rcases hcw with (⟨c', hc', rfl⟩ | rfl) | ⟨c', hc', rfl⟩
      · exact mem_path_to_here_of_runningInter hwfl hril a' c' ⟨ql, hql⟩ hc' v ha' hv_root
      · exact hv_root
      · have hc'r : c' ∈ qr.reverse.support := by
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact mem_path_to_here_of_runningInter hwfr hrir b' c'
          ⟨qr.reverse, SimpleGraph.Walk.IsPath.reverse hqr⟩ hc'r v hb' (hlr ▸ hv_root)
    cases a with
    | here =>
      have hp_rev : c ∈ p.1.reverse.support := by
        rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact mem_path_to_here_of_runningInter (t := .join l r) ⟨hlr, hwfl, hwfr⟩
        ⟨hsep, hril, hrir⟩ b c ⟨p.1.reverse, SimpleGraph.Walk.IsPath.reverse p.2⟩ hp_rev v hb ha
    | joinLeft a' =>
      cases b with
      | here =>
        exact mem_path_to_here_of_runningInter (t := .join l r) ⟨hlr, hwfl, hwfr⟩
          ⟨hsep, hril, hrir⟩ (.joinLeft a') c p hc v ha hb
      | joinLeft b' =>
        obtain ⟨q, hq⟩ := l.toSimpleGraph_isTree.connected.exists_isPath a' b'
        let f := NiceTree.joinLeftHom l r
        have hql : (q.map f).IsPath := hq.map fun _ _ h => by cases h; rfl
        have hp_eq : p = ⟨q.map f, hql⟩ :=
          ((NiceTree.toSimpleGraph_isTree _).isAcyclic.subsingleton_path _ _).elim _ _
        rw [hp_eq] at hc
        simp only [SimpleGraph.Walk.support_map, List.mem_map, f, NiceTree.joinLeftHom] at hc
        obtain ⟨c', hc', rfl⟩ := hc
        exact running_inter_path hwfl hril a' b' c' ⟨q, hq⟩ hc' v ha hb
      | joinRight b' => exact hcross a' b' p hc ha hb
    | joinRight a' =>
      cases b with
      | here =>
        exact mem_path_to_here_of_runningInter (t := .join l r) ⟨hlr, hwfl, hwfr⟩
          ⟨hsep, hril, hrir⟩ (.joinRight a') c p hc v ha hb
      | joinRight b' =>
        obtain ⟨q, hq⟩ := r.toSimpleGraph_isTree.connected.exists_isPath a' b'
        let f := NiceTree.joinRightHom l r
        have hql : (q.map f).IsPath := hq.map fun _ _ h => by cases h; rfl
        have hp_eq : p = ⟨q.map f, hql⟩ :=
          ((NiceTree.toSimpleGraph_isTree _).isAcyclic.subsingleton_path _ _).elim _ _
        rw [hp_eq] at hc
        simp only [SimpleGraph.Walk.support_map, List.mem_map, f, NiceTree.joinRightHom] at hc
        obtain ⟨c', hc', rfl⟩ := hc
        exact running_inter_path hwfr hrir a' b' c' ⟨q, hq⟩ hc' v ha hb
      | joinLeft b' =>
        have hp_rev : c ∈ p.1.reverse.support := by
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hcross b' a' ⟨p.1.reverse, SimpleGraph.Walk.IsPath.reverse p.2⟩ hp_rev hb ha

/-- A nice tree decomposition of `G` with inductive tree `tree`, structural well-formedness,
vertex/edge coverage, and running intersection. -/
structure NiceTreeDecomp {V : Type} [DecidableEq V] (G : SimpleGraph V) where
  -- Rooted nice decomposition tree.
  tree : NiceTree V
  -- Structural nice-tree invariant (`|B(leaf)| = 1`, `introduce`, `forget`, `join`).
  wf : tree.IsWellFormed
  -- Local running-intersection invariant.
  running_inter : tree.IsRunningInter
  -- Every vertex of `G` belongs to some bag.
  cover_vert : ∀ v : V, ∃ a : NodeAddr tree, v ∈ tree.bagAt a
  -- Every edge of `G` lies in some bag.
  cover_edge : ∀ u v : V, G.Adj u v → ∃ a : NodeAddr tree, u ∈ tree.bagAt a ∧ v ∈ tree.bagAt a

/-- Convert any `NiceTreeDecomp G` into a general `TreeDecomp G` preserving nodes, bags, and
width. -/
def NiceTreeDecomp.toTreeDecomp {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (N : NiceTreeDecomp G) : TreeDecomp G :=
  let e := NodeAddr.equivFin N.tree
  { numNodes := N.tree.numNodes
    tree := N.tree.toSimpleGraph.comap e.symm
    isTree := by
      have iso : N.tree.toSimpleGraph.comap e.symm ≃g N.tree.toSimpleGraph :=
        ⟨e.symm, Iff.rfl⟩
      exact iso.isTree_iff.mpr N.tree.toSimpleGraph_isTree
    bag := fun i => N.tree.bagAt (e.symm i)
    cover_vert := fun v => by
      obtain ⟨a, ha⟩ := N.cover_vert v
      exact ⟨e a, by simpa using ha⟩
    cover_edge := fun u v huv => by
      obtain ⟨a, hu, hv⟩ := N.cover_edge u v huv
      exact ⟨e a, by simpa using hu, by simpa using hv⟩
    running_inter := fun a b c p hc v ha hb => by
      let f : N.tree.toSimpleGraph.comap e.symm →g N.tree.toSimpleGraph := ⟨e.symm, fun h => h⟩
      let p' : N.tree.toSimpleGraph.Path (e.symm a) (e.symm b) :=
        ⟨p.1.map f, p.2.map e.symm.injective⟩
      have hc' : e.symm c ∈ p'.1.support := by
        simp only [p', SimpleGraph.Walk.support_map, List.mem_map, f]
        exact ⟨c, hc, rfl⟩
      exact NiceTree.running_inter_path N.wf N.running_inter _ _ _ p' hc' v ha hb }

/-- Width of `N.toTreeDecomp` equals `N.tree.width`. -/
theorem NiceTreeDecomp.toTreeDecomp_width {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (N : NiceTreeDecomp G) : N.toTreeDecomp.width = N.tree.width := by
  unfold TreeDecomp.width NiceTree.width NiceTreeDecomp.toTreeDecomp
  dsimp only
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    exact Finset.le_sup (f := fun a : NodeAddr N.tree => (N.tree.bagAt a).card - 1)
      (Finset.mem_univ ((NodeAddr.equivFin N.tree).symm i))
  · refine Finset.sup_le fun a _ => ?_
    have h := Finset.le_sup
      (f := fun i : Fin N.tree.numNodes =>
        (N.tree.bagAt ((NodeAddr.equivFin N.tree).symm i)).card - 1)
      (Finset.mem_univ (NodeAddr.equivFin N.tree a))
    simpa using h

/-- For every well-formed `NiceTree`, its root bag has size at most `t.numNodes`. -/
theorem niceTree_rootBag_card_le_numNodes {V : Type} [DecidableEq V] :
    ∀ {t : NiceTree V}, t.IsWellFormed → t.rootBag.card ≤ t.numNodes
  | .leaf _, _ => by simp [NiceTree.rootBag, NiceTree.numNodes]
  | .introduce v c, ⟨hv, hc⟩ => by
    have ih := niceTree_rootBag_card_le_numNodes hc
    simp only [NiceTree.rootBag, NiceTree.numNodes, Finset.card_insert_of_notMem hv]
    omega
  | .forget v c, ⟨hv, hc⟩ => by
    have ih := niceTree_rootBag_card_le_numNodes hc
    simp only [NiceTree.rootBag, NiceTree.numNodes, Finset.card_erase_of_mem hv]
    omega
  | .join l r, ⟨_, hl, _⟩ => by
    have ih := niceTree_rootBag_card_le_numNodes hl
    simp only [NiceTree.rootBag, NiceTree.numNodes]
    omega

/-- Any subtree of a well-formed `NiceTree` is well-formed and has at most `t.numNodes` nodes. -/
theorem niceTree_subtree_wf_and_le {V : Type} [DecidableEq V] :
    ∀ {t : NiceTree V} (_ : t.IsWellFormed) (a : NodeAddr t),
      (t.subtreeAt a).IsWellFormed ∧ (t.subtreeAt a).numNodes ≤ t.numNodes
  | _, hwf, .here => ⟨hwf, le_rfl⟩
  | .introduce _ _, ⟨_, hwf⟩, .introChild a => by
    obtain ⟨h1, h2⟩ := niceTree_subtree_wf_and_le hwf a
    exact ⟨h1, by dsimp only [NiceTree.subtreeAt, NiceTree.numNodes]; omega⟩
  | .forget _ _, ⟨_, hwf⟩, .forgetChild a => by
    obtain ⟨h1, h2⟩ := niceTree_subtree_wf_and_le hwf a
    exact ⟨h1, by dsimp only [NiceTree.subtreeAt, NiceTree.numNodes]; omega⟩
  | .join _ _, ⟨_, hwfl, _⟩, .joinLeft a => by
    obtain ⟨h1, h2⟩ := niceTree_subtree_wf_and_le hwfl a
    exact ⟨h1, by dsimp only [NiceTree.subtreeAt, NiceTree.numNodes]; omega⟩
  | .join _ _, ⟨_, _, hwfr⟩, .joinRight a => by
    obtain ⟨h1, h2⟩ := niceTree_subtree_wf_and_le hwfr a
    exact ⟨h1, by dsimp only [NiceTree.subtreeAt, NiceTree.numNodes]; omega⟩

/-- Every bag in a well-formed `NiceTree` has cardinality at most `t.numNodes`. -/
theorem niceTree_bagAt_card_le_numNodes {V : Type} [DecidableEq V] {t : NiceTree V}
    (hwf : t.IsWellFormed) (a : NodeAddr t) : (t.bagAt a).card ≤ t.numNodes := by
  obtain ⟨h1, h2⟩ := niceTree_subtree_wf_and_le hwf a
  exact le_trans (niceTree_rootBag_card_le_numNodes h1) h2

/-- Every clique `U` of `G` has cardinality at most `N.tree.numNodes` in any nice tree
decomposition `N` of `G`. -/
theorem niceTreeDecomp_clique_card_le_numNodes {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (N : NiceTreeDecomp G) (U : Finset V) (hU : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → G.Adj u v) :
    U.card ≤ N.tree.numNodes := by
  obtain ⟨i, hi⟩ := N.toTreeDecomp.clique_subset_bag U hU
  exact le_trans (Finset.card_le_card hi)
    (niceTree_bagAt_card_le_numNodes N.wf ((NodeAddr.equivFin N.tree).symm i))

/-- Trivial 1-bag tree decomposition of any graph on `Fin n` (with width `n - 1` and `b = 1`). -/
def trivialOneBagTreeDecomp {n : ℕ} (G : SimpleGraph (Fin n)) : TreeDecomp G where
  numNodes := 1
  tree := ⊥
  isTree := SimpleGraph.IsTree.of_subsingleton
  bag := fun _ => Finset.univ
  cover_vert := fun v => ⟨0, Finset.mem_univ v⟩
  cover_edge := fun u v _ => ⟨0, Finset.mem_univ u, Finset.mem_univ v⟩
  running_inter := fun _ _ _ _ _ v _ _ => Finset.mem_univ v

/-- **General `NC7` Refutation (`[KK15-E7]`):** For every constant `c`, the complete graph
`K_{c+1}` has a 1-bag tree decomposition (`b = 1`, width `c`), yet every nice tree decomposition
with `|B(leaf)| = 1` has at least `c + 1 > c * 1` nodes. -/
theorem kk15_nc7_complete_refutes_linear_b (c : ℕ) :
    ∃ (T : TreeDecomp (⊤ : SimpleGraph (Fin (c + 1)))),
      T.numNodes = 1 ∧ T.width = c ∧
      ∀ N : NiceTreeDecomp (⊤ : SimpleGraph (Fin (c + 1))),
        c * T.numNodes < N.tree.numNodes := by
  refine ⟨trivialOneBagTreeDecomp ⊤, rfl, ?_, fun N => ?_⟩
  · unfold TreeDecomp.width trivialOneBagTreeDecomp
    dsimp only
    simp
  · have hclique : (Finset.univ : Finset (Fin (c + 1))).card ≤ N.tree.numNodes :=
      niceTreeDecomp_clique_card_le_numNodes N Finset.univ fun u _ v _ huv => huv
    simp only [Finset.card_univ, Fintype.card_fin] at hclique
    dsimp only [trivialOneBagTreeDecomp]
    omega

/-- **Concrete `K_6` `NC7` Refutation (`[KK15-E7]`):** `K_6` has a 1-bag tree decomposition
(`b = 1`, width `5`), yet every nice tree decomposition of `K_6` with `|B(leaf)| = 1` has at least
`6 > 4 * 1` nodes, refuting the paper's `|V_T| ≤ 4b` bound. -/
theorem kk15_nc7_k6_refutes_4b :
    ∃ (T : TreeDecomp (⊤ : SimpleGraph (Fin 6))),
      T.numNodes = 1 ∧ T.width = 5 ∧
      ∀ N : NiceTreeDecomp (⊤ : SimpleGraph (Fin 6)),
        6 ≤ N.tree.numNodes ∧ 4 * T.numNodes < N.tree.numNodes := by
  refine ⟨trivialOneBagTreeDecomp ⊤, rfl, ?_, fun N => ?_⟩
  · unfold TreeDecomp.width trivialOneBagTreeDecomp
    dsimp only
    simp
  · have hclique : (Finset.univ : Finset (Fin 6)).card ≤ N.tree.numNodes :=
      niceTreeDecomp_clique_card_le_numNodes N Finset.univ fun u _ v _ huv => huv
    simp only [Finset.card_univ, Fintype.card_fin] at hclique
    dsimp only [trivialOneBagTreeDecomp]
    omega

/-- Chain of forget nodes removing every vertex in `xs` one by one from a `NiceTree`. -/
def forgetList {V : Type} : List V → NiceTree V → NiceTree V
  | [], t => t
  | v :: xs, t => .forget v (forgetList xs t)

/-- Chain of introduce nodes adding every vertex in `xs` one by one to a `NiceTree`. -/
def introduceList {V : Type} : List V → NiceTree V → NiceTree V
  | [], t => t
  | v :: xs, t => .introduce v (introduceList xs t)

/-- Node count of `forgetList xs t`. -/
theorem forgetList_numNodes {V : Type} (xs : List V) (t : NiceTree V) :
    (forgetList xs t).numNodes = t.numNodes + xs.length := by
  induction xs with
  | nil => simp [forgetList]
  | cons _ _ ih => simp only [forgetList, NiceTree.numNodes, List.length_cons, ih, Nat.add_assoc]

/-- Node count of `introduceList xs t`. -/
theorem introduceList_numNodes {V : Type} (xs : List V) (t : NiceTree V) :
    (introduceList xs t).numNodes = t.numNodes + xs.length := by
  induction xs with
  | nil => simp [introduceList]
  | cons _ _ ih => simp only [introduceList, NiceTree.numNodes, List.length_cons, ih, Nat.add_assoc]

/-- Root bag of `forgetList xs t` removes all elements of `xs`. -/
theorem forgetList_rootBag {V : Type} [DecidableEq V] (xs : List V) (t : NiceTree V) :
    (forgetList xs t).rootBag = t.rootBag \ xs.toFinset := by
  induction xs with
  | nil => simp [forgetList]
  | cons v xs ih => ext u; simp [forgetList, NiceTree.rootBag, ih]; tauto

/-- Root bag of `introduceList xs t` inserts all elements of `xs`. -/
theorem introduceList_rootBag {V : Type} [DecidableEq V] (xs : List V) (t : NiceTree V) :
    (introduceList xs t).rootBag = t.rootBag ∪ xs.toFinset := by
  induction xs with
  | nil => simp [introduceList]
  | cons v xs ih => ext u; simp [introduceList, NiceTree.rootBag, ih]

/-- `allVerts` of `forgetList xs t` equals `t.allVerts`. -/
theorem forgetList_allVerts {V : Type} [DecidableEq V] (xs : List V) (t : NiceTree V) :
    (forgetList xs t).allVerts = t.allVerts := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [forgetList, NiceTree.allVerts, ih]

/-- `allVerts` of `introduceList xs t` equals `t.allVerts ∪ xs.toFinset`. -/
theorem introduceList_allVerts {V : Type} [DecidableEq V] (xs : List V) (t : NiceTree V) :
    (introduceList xs t).allVerts = t.allVerts ∪ xs.toFinset := by
  induction xs with
  | nil => simp [introduceList]
  | cons v xs ih => ext u; simp [introduceList, NiceTree.allVerts, ih]

/-- Well-formedness, running intersection, and bag-size bound for `forgetList xs t`. -/
theorem forgetList_wf_ri {V : Type} [DecidableEq V] {xs : List V} {t : NiceTree V}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ t.rootBag)
    (hwf : t.IsWellFormed) (hri : t.IsRunningInter) :
    (forgetList xs t).IsWellFormed ∧ (forgetList xs t).IsRunningInter ∧
    (∀ a, ((forgetList xs t).bagAt a).card ≤ max t.rootBag.card (t.width + 1)) := by
  induction xs with
  | nil => exact ⟨hwf, hri, fun a => le_trans (t.bagAt_card_le_width_succ a) (le_max_right _ _)⟩
  | cons v xs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hwf', hri', hcard'⟩ := ih hnd.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
    have hv_in : v ∈ (forgetList xs t).rootBag := by
      rw [forgetList_rootBag, Finset.mem_sdiff, List.mem_toFinset]
      exact ⟨hsub v List.mem_cons_self, hnd.1⟩
    refine ⟨⟨hv_in, hwf'⟩, hri', fun a => ?_⟩
    cases a with
    | here =>
      have hsub_bag : (forgetList (v :: xs) t).rootBag ⊆ t.rootBag := by
        rw [forgetList_rootBag]; exact Finset.sdiff_subset
      exact le_trans (Finset.card_le_card hsub_bag) (le_max_left _ _)
    | forgetChild a' => exact hcard' a'

/-- Well-formedness, running intersection, and bag-size bound for `introduceList xs t`. -/
theorem introduceList_wf_ri {V : Type} [DecidableEq V] {xs : List V} {t : NiceTree V}
    (hnd : xs.Nodup) (hdisj : ∀ x ∈ xs, x ∉ t.allVerts)
    (hwf : t.IsWellFormed) (hri : t.IsRunningInter) :
    (introduceList xs t).IsWellFormed ∧ (introduceList xs t).IsRunningInter ∧
    (∀ a, ((introduceList xs t).bagAt a).card ≤
      max (t.rootBag ∪ xs.toFinset).card (t.width + 1)) := by
  induction xs with
  | nil => exact ⟨hwf, hri, fun a => le_trans (t.bagAt_card_le_width_succ a) (le_max_right _ _)⟩
  | cons v xs ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hwf', hri', hcard'⟩ := ih hnd.2 (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))
    have hv_all : v ∉ (introduceList xs t).allVerts := by
      rw [introduceList_allVerts, Finset.mem_union, List.mem_toFinset]
      push Not; exact ⟨hdisj v List.mem_cons_self, hnd.1⟩
    refine ⟨⟨fun h => hv_all (NiceTree.rootBag_subset_allVerts _ h), hwf'⟩, ⟨hv_all, hri'⟩,
      fun a => ?_⟩
    cases a with
    | here =>
      rw [NiceTree.bagAt, NiceTree.subtreeAt, introduceList_rootBag]
      exact le_max_left _ _
    | introChild a' =>
      have hle : (t.rootBag ∪ xs.toFinset).card ≤ (t.rootBag ∪ (v :: xs).toFinset).card := by
        refine Finset.card_le_card (Finset.union_subset_union_right fun u hu => ?_)
        simp only [List.mem_toFinset] at hu ⊢; exact List.mem_cons_of_mem _ hu
      exact le_trans (hcard' a') (max_le_max_right _ hle)

/-- Build a nice tree whose root bag equals a nonempty finite set `B`, using `|B|` nodes. -/
noncomputable def buildLeafBag {V : Type} [DecidableEq V] (B : Finset V) (hB : B.Nonempty) :
    NiceTree V :=
  introduceList (B.erase hB.choose).toList (.leaf hB.choose)

/-- Full specification of `buildLeafBag`. -/
theorem buildLeafBag_spec {V : Type} [DecidableEq V] (B : Finset V) (hB : B.Nonempty) :
    (buildLeafBag B hB).rootBag = B ∧
    (buildLeafBag B hB).allVerts = B ∧
    (buildLeafBag B hB).IsWellFormed ∧
    (buildLeafBag B hB).IsRunningInter ∧
    (buildLeafBag B hB).numNodes = B.card ∧
    (∀ a, ((buildLeafBag B hB).bagAt a).card ≤ B.card) := by
  classical
  set v := hB.choose
  have hv : v ∈ B := hB.choose_spec
  set xs := (B.erase v).toList
  have hxs_fin : xs.toFinset = B.erase v := by ext u; simp [xs]
  have hroot : (buildLeafBag B hB).rootBag = B := by
    unfold buildLeafBag; rw [introduceList_rootBag, hxs_fin]
    ext u; simp only [NiceTree.rootBag, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, hu⟩)
      · exact hv
      · exact hu
    · intro hu; by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨huv, hu⟩
  have hall : (buildLeafBag B hB).allVerts = B := by
    unfold buildLeafBag; rw [introduceList_allVerts, hxs_fin]
    ext u; simp only [NiceTree.allVerts, Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_, hu⟩)
      · exact hv
      · exact hu
    · intro hu; by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨huv, hu⟩
  have hdisj : ∀ x ∈ xs, x ∉ (NiceTree.leaf v).allVerts := fun x hx => by
    simp only [xs, Finset.mem_toList, Finset.mem_erase, NiceTree.allVerts,
      Finset.mem_singleton] at hx ⊢
    exact hx.1
  obtain ⟨hwf, hri, hcard⟩ := introduceList_wf_ri (Finset.nodup_toList _) hdisj trivial trivial
  have hnum : (buildLeafBag B hB).numNodes = B.card := by
    unfold buildLeafBag
    rw [introduceList_numNodes, NiceTree.numNodes, Finset.length_toList, Finset.card_erase_of_mem hv]
    have hpos : 0 < B.card := Finset.card_pos.mpr hB
    omega
  have hleaf_w : (NiceTree.leaf v).width = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold NiceTree.width; refine Finset.sup_le fun a _ => ?_
    cases a; simp [NiceTree.bagAt, NiceTree.subtreeAt, NiceTree.rootBag]
  refine ⟨hroot, hall, hwf, hri, hnum, fun a => ?_⟩
  have hc : ((buildLeafBag B hB).bagAt a).card ≤ max ((NiceTree.leaf v).rootBag ∪ xs.toFinset).card
      ((NiceTree.leaf v).width + 1) := hcard a
  have h1 : (NiceTree.leaf v).rootBag ∪ xs.toFinset = B := by
    rw [← introduceList_rootBag]; exact hroot
  rw [h1, hleaf_w] at hc
  have hpos : 1 ≤ B.card := Finset.card_pos.mpr hB
  omega

/-- Forget `t.rootBag \ B_to` then introduce `B_to \ t.rootBag` to transition root bag to `B_to`. -/
noncomputable def transitionBag {V : Type} [DecidableEq V] (B_to : Finset V) (t : NiceTree V) :
    NiceTree V :=
  introduceList (B_to \ t.rootBag).toList (forgetList (t.rootBag \ B_to).toList t)

/-- Full specification of `transitionBag`. -/
theorem transitionBag_spec {V : Type} [DecidableEq V] {B_to : Finset V} {t : NiceTree V}
    (hwf : t.IsWellFormed) (hri : t.IsRunningInter)
    (hfresh : Disjoint (B_to \ t.rootBag) t.allVerts) :
    (transitionBag B_to t).rootBag = B_to ∧
    (transitionBag B_to t).allVerts = t.allVerts ∪ B_to ∧
    (transitionBag B_to t).IsWellFormed ∧
    (transitionBag B_to t).IsRunningInter ∧
    (transitionBag B_to t).numNodes =
      t.numNodes + (t.rootBag \ B_to).card + (B_to \ t.rootBag).card ∧
    (∀ a, ((transitionBag B_to t).bagAt a).card ≤ max B_to.card (t.width + 1)) := by
  classical
  set t1 := forgetList (t.rootBag \ B_to).toList t
  obtain ⟨hwf1, hri1, hcard1⟩ := forgetList_wf_ri (Finset.nodup_toList _)
    (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1) hwf hri
  have hroot1 : t1.rootBag = t.rootBag ∩ B_to := by
    simp only [t1, forgetList_rootBag]
    ext u; simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_toList, Finset.mem_inter]
    tauto
  have hall1 : t1.allVerts = t.allVerts := forgetList_allVerts _ _
  obtain ⟨hwf2, hri2, hcard2⟩ := introduceList_wf_ri (Finset.nodup_toList _)
    (fun x hx => hall1 ▸ Finset.disjoint_left.mp hfresh (Finset.mem_toList.mp hx)) hwf1 hri1
  have hroot2 : (transitionBag B_to t).rootBag = B_to := by
    unfold transitionBag; rw [introduceList_rootBag]
    change t1.rootBag ∪ (B_to \ t.rootBag).toList.toFinset = B_to
    rw [hroot1]; ext u
    simp only [Finset.mem_union, Finset.mem_inter, List.mem_toFinset, Finset.mem_toList,
      Finset.mem_sdiff]
    by_cases h : u ∈ t.rootBag <;> simp [h]
  have hall2 : (transitionBag B_to t).allVerts = t.allVerts ∪ B_to := by
    unfold transitionBag; rw [introduceList_allVerts]
    change t1.allVerts ∪ (B_to \ t.rootBag).toList.toFinset = t.allVerts ∪ B_to
    rw [hall1]; ext u
    simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_toList, Finset.mem_sdiff]
    by_cases h : u ∈ t.rootBag
    · simp [h, NiceTree.rootBag_subset_allVerts t h]
    · simp [h]
  have hnum : (transitionBag B_to t).numNodes =
      t.numNodes + (t.rootBag \ B_to).card + (B_to \ t.rootBag).card := by
    unfold transitionBag
    rw [introduceList_numNodes, forgetList_numNodes, Finset.length_toList, Finset.length_toList]
  have ht1_w : t1.width + 1 ≤ t.width + 1 := by
    have : t1.width ≤ t.width := by
      change Finset.univ.sup (fun a : NodeAddr t1 => (t1.bagAt a).card - 1) ≤ t.width
      refine Finset.sup_le fun a _ => ?_
      have hca := hcard1 a
      have hr : t.rootBag.card ≤ t.width + 1 := by
        simpa [NiceTree.bagAt, NiceTree.subtreeAt] using t.bagAt_card_le_width_succ .here
      have hmax : max t.rootBag.card (t.width + 1) ≤ t.width + 1 := max_le hr le_rfl
      omega
    omega
  have hroot2_eq : t1.rootBag ∪ (B_to \ t.rootBag).toList.toFinset = B_to := by
    rw [← introduceList_rootBag]; exact hroot2
  refine ⟨hroot2, hall2, hwf2, hri2, hnum, fun a => ?_⟩
  have hc := hcard2 a; rw [hroot2_eq] at hc
  exact le_trans hc (max_le_max_left _ ht1_w)

/-- Reachable component of `r` inside `S ⊆ Fin m`. -/
noncomputable def reachIn {m : ℕ} (T : SimpleGraph (Fin m)) (S : Finset (Fin m)) (r : Fin m) :
    Finset (Fin m) :=
  letI : DecidablePred fun x => ∃ w : T.Walk r x, ∀ z ∈ w.support, z ∈ S := Classical.decPred _
  S.filter fun x => ∃ w : T.Walk r x, ∀ z ∈ w.support, z ∈ S

/-- Distinct neighbors `u ≠ v` of `r` in a tree `T` have disjoint reachable sets in `S.erase r`. -/
theorem reachIn_disjoint_of_tree {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {S : Finset (Fin m)} {r u v : Fin m}
    (hru : T.Adj r u) (hrv : T.Adj r v) (huv : u ≠ v) :
    Disjoint (reachIn T (S.erase r) u) (reachIn T (S.erase r) v) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxu hxv
  simp only [reachIn, Finset.mem_filter] at hxu hxv
  obtain ⟨_, w1, hw1⟩ := hxu
  obtain ⟨_, w2, hw2⟩ := hxv
  let p1 := w1.toPath
  let p2 := w2.toPath
  have hr1 : r ∉ p1.1.support := fun hr =>
    (Finset.mem_erase.mp (hw1 r (SimpleGraph.Walk.support_toPath_subset_support w1 hr))).1 rfl
  have hr2 : r ∉ p2.1.support := fun hr =>
    (Finset.mem_erase.mp (hw2 r (SimpleGraph.Walk.support_toPath_subset_support w2 hr))).1 rfl
  have hpeq : (⟨SimpleGraph.Walk.cons hru p1.1, p1.2.cons hr1⟩ : T.Path r x) =
      ⟨SimpleGraph.Walk.cons hrv p2.1, p2.2.cons hr2⟩ :=
    (hT.isAcyclic.subsingleton_path r x).elim _ _
  have hsup : (SimpleGraph.Walk.cons hru p1.1).support =
      (SimpleGraph.Walk.cons hrv p2.1).support :=
    congrArg (fun q : T.Path r x => q.1.support) hpeq
  simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsup
  have hhd := congrArg (fun l : List (Fin m) => l.head?) hsup.2
  rw [List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil _),
      List.head?_eq_some_head (SimpleGraph.Walk.support_ne_nil _),
      SimpleGraph.Walk.head_support, SimpleGraph.Walk.head_support] at hhd
  exact huv (Option.some.inj hhd)

/-- Any path between distinct child components of `r` passes through `r`. -/
theorem mem_path_r_of_disjoint_child {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {S : Finset (Fin m)} {r u v x y : Fin m}
    (hru : T.Adj r u) (hrv : T.Adj r v) (huv : u ≠ v)
    (hx : x ∈ reachIn T (S.erase r) u) (hy : y ∈ reachIn T (S.erase r) v) :
    ∃ p : T.Path x y, r ∈ p.1.support := by
  classical
  simp only [reachIn, Finset.mem_filter] at hx hy
  obtain ⟨_, w1, hw1⟩ := hx
  obtain ⟨_, w2, hw2⟩ := hy
  let p1 := w1.toPath
  let p2 := w2.toPath
  have hr1 : r ∉ p1.1.support := fun hr =>
    (Finset.mem_erase.mp (hw1 r (SimpleGraph.Walk.support_toPath_subset_support w1 hr))).1 rfl
  have hr2 : r ∉ p2.1.support := fun hr =>
    (Finset.mem_erase.mp (hw2 r (SimpleGraph.Walk.support_toPath_subset_support w2 hr))).1 rfl
  let q1 : T.Walk x r := (SimpleGraph.Walk.cons hru p1.1).reverse
  let q2 : T.Walk r y := SimpleGraph.Walk.cons hrv p2.1
  have hq1 : q1.IsPath := SimpleGraph.Walk.IsPath.reverse (p1.2.cons hr1)
  have hq2 : q2.IsPath := p2.2.cons hr2
  let q := q1.append q2
  have hq : q.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    rw [SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨hq1.support_nodup, hq2.support_nodup.tail, fun z hz1 z2 hz2 heq => ?_⟩
    subst heq
    simp only [q2, SimpleGraph.Walk.support_cons, List.tail_cons] at hz2
    simp only [q1, SimpleGraph.Walk.support_reverse, List.mem_reverse,
      SimpleGraph.Walk.support_cons, List.mem_cons] at hz1
    rcases hz1 with rfl | hz1'
    · exact hr2 hz2
    · have h1 : z ∈ reachIn T (S.erase r) u := by
        simp only [reachIn, Finset.mem_filter]
        exact ⟨hw1 z (SimpleGraph.Walk.support_toPath_subset_support w1 hz1'),
          p1.1.takeUntil z hz1', fun t ht =>
            hw1 t (SimpleGraph.Walk.support_toPath_subset_support w1
              (SimpleGraph.Walk.support_takeUntil_subset_support p1.1 hz1' ht))⟩
      have h2 : z ∈ reachIn T (S.erase r) v := by
        simp only [reachIn, Finset.mem_filter]
        exact ⟨hw2 z (SimpleGraph.Walk.support_toPath_subset_support w2 hz2),
          p2.1.takeUntil z hz2, fun t ht =>
            hw2 t (SimpleGraph.Walk.support_toPath_subset_support w2
              (SimpleGraph.Walk.support_takeUntil_subset_support p2.1 hz2 ht))⟩
      exact Finset.disjoint_left.mp (reachIn_disjoint_of_tree hT hru hrv huv) h1 h2
  exact ⟨⟨q, hq⟩, (SimpleGraph.Walk.mem_support_append_iff q1 q2).mpr
    (Or.inl (SimpleGraph.Walk.end_mem_support _))⟩

/-- Every `x ∈ reachIn T S r` with `x ≠ r` lies in `reachIn T (S.erase r) w` for some child `w`. -/
theorem mem_reachIn_child {m : ℕ} {T : SimpleGraph (Fin m)}
    {S : Finset (Fin m)} {r x : Fin m} (hx : x ∈ reachIn T S r) (hne : x ≠ r) :
    letI : DecidableRel T.Adj := Classical.decRel _
    ∃ w ∈ (S.erase r).filter fun u => T.Adj r u, x ∈ reachIn T (S.erase r) w := by
  classical
  simp only [reachIn, Finset.mem_filter] at hx ⊢
  obtain ⟨_, w, hw⟩ := hx
  let p := w.toPath
  cases hp : p.1 with
  | nil => exact absurd rfl hne.symm
  | @cons _ u _ hru rest =>
    have hnd := p.2.support_nodup
    rw [hp, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
    have hrest_sub : ∀ z ∈ rest.support, z ∈ S.erase r := fun z hz => by
      have hz_p : z ∈ p.1.support := by
        rw [hp, SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hz
      exact Finset.mem_erase.mpr
        ⟨fun h => hnd.1 (h ▸ hz), hw z (SimpleGraph.Walk.support_toPath_subset_support w hz_p)⟩
    exact ⟨u, ⟨hrest_sub u (SimpleGraph.Walk.start_mem_support _), hru⟩,
      hrest_sub x (SimpleGraph.Walk.end_mem_support _), rest, hrest_sub⟩

/-- Exact cardinality partition of `reachIn T S r` into `{r}` and its child components. -/
theorem card_reachIn_eq {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {S : Finset (Fin m)} {r : Fin m} (hr : r ∈ S) :
    letI : DecidableRel T.Adj := Classical.decRel _
    (reachIn T S r).card =
      1 + ∑ w ∈ (S.erase r).filter fun u => T.Adj r u, (reachIn T (S.erase r) w).card := by
  classical
  set kids := (S.erase r).filter fun u => T.Adj r u
  have hr_mem : r ∈ reachIn T S r := by
    simp only [reachIn, Finset.mem_filter]
    exact ⟨hr, SimpleGraph.Walk.nil, fun z hz => by
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hr⟩
  have hpart : reachIn T S r = insert r (kids.biUnion fun w => reachIn T (S.erase r) w) := by
    ext x; simp only [Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · intro hx
      by_cases hxr : x = r
      · exact Or.inl hxr
      · exact Or.inr (mem_reachIn_child hx hxr)
    · rintro (rfl | ⟨w, hw, hx⟩)
      · exact hr_mem
      · simp only [kids, reachIn, Finset.mem_filter] at hw hx ⊢
        obtain ⟨hx_er, walk, hwalk⟩ := hx
        refine ⟨Finset.mem_of_mem_erase hx_er, SimpleGraph.Walk.cons hw.2 walk, fun z hz => ?_⟩
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hr
        · exact Finset.mem_of_mem_erase (hwalk z hz')
  have hr_not : r ∉ kids.biUnion fun w => reachIn T (S.erase r) w := by
    simp only [Finset.mem_biUnion, reachIn, Finset.mem_filter, Finset.mem_erase]
    rintro ⟨_, _, ⟨⟨hne, _⟩, _⟩⟩; exact hne rfl
  have hpw : (kids : Set (Fin m)).PairwiseDisjoint (fun w => reachIn T (S.erase r) w) :=
    fun _ hu _ hv huv =>
      reachIn_disjoint_of_tree hT (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
  rw [hpart, Finset.card_insert_of_notMem hr_not, Finset.card_biUnion hpw]; omega

/-- Existence of a nice tree covering `reachIn T S r` with root bag `bag r`, proved by strong
induction on `S.card` and `Finset` induction over the children of `r`. -/
theorem buildNice_exists {V : Type} [DecidableEq V] {m : ℕ}
    (T : SimpleGraph (Fin m)) (hT : T.IsTree) (bag : Fin m → Finset V) (τ : ℕ)
    (hri : HasRunningInter T bag) (hw : ∀ a, (bag a).card ≤ τ + 1) :
    ∀ (S : Finset (Fin m)) (r : Fin m), r ∈ S → (∀ a ∈ S, (bag a).Nonempty) →
      ∃ t : NiceTree V,
        t.rootBag = bag r ∧
        t.allVerts = (reachIn T S r).biUnion bag ∧
        t.IsWellFormed ∧
        t.IsRunningInter ∧
        (∀ a : NodeAddr t, (t.bagAt a).card ≤ τ + 1) ∧
        (∀ u ∈ reachIn T S r, ∃ a : NodeAddr t, bag u ⊆ t.bagAt a) ∧
        t.numNodes + (2 * τ + 3) ≤ (3 * τ + 4) * (reachIn T S r).card := by
  classical
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    intro r hr hne
    set kidsFin := (S.erase r).filter fun w => T.Adj r w
    by_cases hkids_empty : kidsFin = ∅
    · obtain ⟨hroot, hall, hwf, hri_t, hnum, hcard⟩ := buildLeafBag_spec (bag r) (hne r hr)
      have hreach : reachIn T S r = {r} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx; by_contra hxr
          obtain ⟨w, hw', _⟩ := mem_reachIn_child hx hxr
          have hw_k : w ∈ kidsFin := by simpa [kidsFin] using hw'
          rw [hkids_empty] at hw_k; exact Finset.notMem_empty _ hw_k
        · rintro rfl; simp only [reachIn, Finset.mem_filter]
          exact ⟨hr, SimpleGraph.Walk.nil, fun z hz => by
            simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hr⟩
      refine ⟨buildLeafBag (bag r) (hne r hr), hroot, ?_, hwf, hri_t,
        fun a => le_trans (hcard a) (hw r), ?_, ?_⟩
      · rw [hall, hreach, Finset.singleton_biUnion]
      · intro u hu; rw [hreach, Finset.mem_singleton] at hu; subst hu
        exact ⟨.here, by rw [NiceTree.bagAt, NiceTree.subtreeAt, hroot]⟩
      · rw [hreach, Finset.card_singleton, hnum]; have := hw r; omega
    · have hcard_er : (S.erase r).card < k := by rw [← hn]; exact Finset.card_erase_lt_of_mem hr
      have hne_er : ∀ a ∈ S.erase r, (bag a).Nonempty :=
        fun a ha => hne a (Finset.mem_of_mem_erase ha)
      have hliftF : ∀ (xs : List V) (t0 : NiceTree V) (a0 : NodeAddr t0),
          ∃ a1 : NodeAddr (forgetList xs t0), (forgetList xs t0).bagAt a1 = t0.bagAt a0 := by
        intro xs t0 a0; induction xs with
        | nil => exact ⟨a0, rfl⟩
        | cons _ _ ihf => obtain ⟨a1, ha1⟩ := ihf; exact ⟨.forgetChild a1, ha1⟩
      have hliftI : ∀ (xs : List V) (t0 : NiceTree V) (a0 : NodeAddr t0),
          ∃ a1 : NodeAddr (introduceList xs t0), (introduceList xs t0).bagAt a1 = t0.bagAt a0 := by
        intro xs t0 a0; induction xs with
        | nil => exact ⟨a0, rfl⟩
        | cons _ _ ihi => obtain ⟨a1, ha1⟩ := ihi; exact ⟨.introChild a1, ha1⟩
      have hchild : ∀ u ∈ kidsFin, ∃ tc : NiceTree V,
          tc.rootBag = bag r ∧
          tc.allVerts = (reachIn T (S.erase r) u).biUnion bag ∪ bag r ∧
          tc.IsWellFormed ∧ tc.IsRunningInter ∧
          (∀ a : NodeAddr tc, (tc.bagAt a).card ≤ τ + 1) ∧
          (∀ x ∈ reachIn T (S.erase r) u, ∃ a : NodeAddr tc, bag x ⊆ tc.bagAt a) ∧
          tc.numNodes + 1 ≤ (3 * τ + 4) * (reachIn T (S.erase r) u).card := by
        intro u hu
        have hu' : u ∈ S.erase r := (Finset.mem_filter.mp hu).1
        have hru : T.Adj r u := (Finset.mem_filter.mp hu).2
        obtain ⟨sub, hr_c, hall_c, hwf_c, hri_c, hcard_c, hcov_c, hnum_c⟩ :=
          ih (S.erase r).card hcard_er (S.erase r) rfl u hu' hne_er
        have hfresh : Disjoint (bag r \ sub.rootBag) sub.allVerts := by
          rw [hr_c, hall_c, Finset.disjoint_left]
          intro v hv_diff hv_bi
          rw [Finset.mem_sdiff] at hv_diff
          obtain ⟨x, hx, hvx⟩ := Finset.mem_biUnion.mp hv_bi
          simp only [reachIn, Finset.mem_filter] at hx
          obtain ⟨_, walk, hwalk⟩ := hx
          let p := walk.toPath
          have hr_not : r ∉ p.1.support := fun hrp =>
            (Finset.mem_erase.mp (hwalk r
              (SimpleGraph.Walk.support_toPath_subset_support walk hrp))).1 rfl
          let q : T.Path r x := ⟨SimpleGraph.Walk.cons hru p.1, p.2.cons hr_not⟩
          have hu_sup : u ∈ q.1.support := by simp [q, SimpleGraph.Walk.support_cons]
          exact hv_diff.2 (hri r x u q hu_sup v hv_diff.1 hvx)
        obtain ⟨hr_t, hall_t, hwf_t, hri_t, hnum_t, hcard_t⟩ :=
          transitionBag_spec (B_to := bag r) hwf_c hri_c hfresh
        have hw_sub : sub.width + 1 ≤ τ + 1 := by
          have : sub.width ≤ τ := by
            unfold NiceTree.width; refine Finset.sup_le fun a _ => ?_; have := hcard_c a; omega
          omega
        refine ⟨transitionBag (bag r) sub, hr_t, hall_t.trans (by rw [hall_c]), hwf_t, hri_t,
          fun a => le_trans (hcard_t a) (max_le (hw r) hw_sub), ?_, ?_⟩
        · intro x hx
          obtain ⟨a, ha⟩ := hcov_c x hx
          obtain ⟨a1, ha1⟩ := hliftF (sub.rootBag \ bag r).toList sub a
          obtain ⟨a2, ha2⟩ := hliftI (bag r \ sub.rootBag).toList _ a1
          refine ⟨a2, ?_⟩
          change bag x ⊆ (introduceList _ (forgetList _ sub)).bagAt a2
          rw [ha2, ha1]; exact ha
        · rw [hnum_t, hr_c]
          have hs1 : (bag u \ bag r).card ≤ τ + 1 :=
            le_trans (Finset.card_le_card Finset.sdiff_subset) (hw u)
          have hs2 : (bag r \ bag u).card ≤ τ + 1 :=
            le_trans (Finset.card_le_card Finset.sdiff_subset) (hw r)
          omega
      have hcomb : ∀ D : Finset (Fin m), D ⊆ kidsFin → D.Nonempty →
          ∃ res : NiceTree V,
            res.rootBag = bag r ∧
            res.allVerts = (D.biUnion fun u => reachIn T (S.erase r) u).biUnion bag ∪ bag r ∧
            res.IsWellFormed ∧ res.IsRunningInter ∧
            (∀ a : NodeAddr res, (res.bagAt a).card ≤ τ + 1) ∧
            (∀ u ∈ D, ∀ x ∈ reachIn T (S.erase r) u, ∃ a : NodeAddr res, bag x ⊆ res.bagAt a) ∧
            res.numNodes + 1 ≤ (3 * τ + 4) * ∑ u ∈ D, (reachIn T (S.erase r) u).card := by
        intro D
        induction D using Finset.induction with
        | empty => intro _ hneD; exact absurd hneD (by simp)
        | insert u D0 hu_not ihD =>
          intro hsubD _
          have hu_k : u ∈ kidsFin := hsubD (Finset.mem_insert_self u D0)
          obtain ⟨tu, hr_u, hall_u, hwf_u, hri_u, hcard_u, hcov_u, hnum_u⟩ := hchild u hu_k
          by_cases hD0 : D0 = ∅
          · subst hD0
            refine ⟨tu, hr_u, ?_, hwf_u, hri_u, hcard_u, ?_, ?_⟩
            · simpa [Finset.biUnion_singleton] using hall_u
            · intro z hz x hx
              rw [Finset.mem_singleton.mp hz] at hx; exact hcov_u x hx
            · simpa using hnum_u
          · have hD0_ne : D0.Nonempty := Finset.nonempty_iff_ne_empty.mpr hD0
            have hD0_sub : D0 ⊆ kidsFin :=
              (Finset.subset_insert u D0).trans hsubD
            obtain ⟨acc, hr_a, hall_a, hwf_a, hri_a, hcard_a, hcov_a, hnum_a⟩ := ihD hD0_sub hD0_ne
            have hu_adj : T.Adj r u := (Finset.mem_filter.mp hu_k).2
            have hsep : acc.allVerts ∩ tu.allVerts ⊆ acc.rootBag := by
              rw [hr_a, hall_a, hall_u]
              intro v hv; rw [Finset.mem_inter, Finset.mem_union, Finset.mem_union] at hv
              rcases hv with ⟨h1 | h1, h2 | h2⟩
              · obtain ⟨x1, hx1, hv1⟩ := Finset.mem_biUnion.mp h1
                obtain ⟨d, hd_done, hx1d⟩ := Finset.mem_biUnion.mp hx1
                obtain ⟨x2, hx2, hv2⟩ := Finset.mem_biUnion.mp h2
                have hd_adj : T.Adj r d := (Finset.mem_filter.mp (hD0_sub hd_done)).2
                have hdu : d ≠ u := fun h => hu_not (h ▸ hd_done)
                obtain ⟨p, hp⟩ := mem_path_r_of_disjoint_child hT hd_adj hu_adj hdu hx1d hx2
                exact hri x1 x2 r p hp v hv1 hv2
              · exact h2
              · exact h1
              · exact h1
            refine ⟨NiceTree.join acc tu, hr_a, ?_, ⟨hr_a.trans hr_u.symm, hwf_a, hwf_u⟩,
              ⟨hsep, hri_a, hri_u⟩, ?_, ?_, ?_⟩
            · simp only [NiceTree.allVerts, hall_a, hall_u]
              ext v
              simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_insert]
              constructor
              · rintro ((⟨x, ⟨u', hu', hxu⟩, hvx⟩ | hvr) | (⟨x, hxu, hvx⟩ | hvr))
                · exact Or.inl ⟨x, ⟨u', Or.inr hu', hxu⟩, hvx⟩
                · exact Or.inr hvr
                · exact Or.inl ⟨x, ⟨u, Or.inl rfl, hxu⟩, hvx⟩
                · exact Or.inr hvr
              · rintro (⟨x, ⟨u', rfl | hu', hxu⟩, hvx⟩ | hvr)
                · exact Or.inr (Or.inl ⟨x, hxu, hvx⟩)
                · exact Or.inl (Or.inl ⟨x, ⟨u', hu', hxu⟩, hvx⟩)
                · exact Or.inl (Or.inr hvr)
            · intro a; cases a with
              | here => change acc.rootBag.card ≤ τ + 1; rw [hr_a]; exact hw r
              | joinLeft a' => exact hcard_a a'
              | joinRight a' => exact hcard_u a'
            · intro z hz y hy
              rcases Finset.mem_insert.mp hz with rfl | hzd
              · obtain ⟨a, ha⟩ := hcov_u y hy; exact ⟨.joinRight a, ha⟩
              · obtain ⟨a, ha⟩ := hcov_a z hzd y hy; exact ⟨.joinLeft a, ha⟩
            · rw [Finset.sum_insert hu_not, Nat.mul_add]
              dsimp only [NiceTree.numNodes]
              omega
      obtain ⟨res, hroot_f, hall_f, hwf_f, hri_f, hcard_f, hcov_f, hnum_f⟩ :=
        hcomb kidsFin Finset.Subset.rfl (Finset.nonempty_iff_ne_empty.mpr hkids_empty)
      have hpart_reach : reachIn T S r =
          insert r (kidsFin.biUnion fun u => reachIn T (S.erase r) u) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_biUnion]
        constructor
        · intro hx; by_cases hxr : x = r
          · exact Or.inl hxr
          · obtain ⟨u, hu, hxu⟩ := mem_reachIn_child hx hxr
            exact Or.inr ⟨u, by simpa [kidsFin] using hu, hxu⟩
        · rintro (rfl | ⟨u, hu, hx⟩)
          · simp only [reachIn, Finset.mem_filter]
            exact ⟨hr, SimpleGraph.Walk.nil, fun z hz => by
              simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hr⟩
          · simp only [kidsFin, reachIn, Finset.mem_filter] at hu hx ⊢
            obtain ⟨hx_er, walk, hwalk⟩ := hx
            refine ⟨Finset.mem_of_mem_erase hx_er, SimpleGraph.Walk.cons hu.2 walk, fun z hz => ?_⟩
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'
            · exact hr
            · exact Finset.mem_of_mem_erase (hwalk z hz')
      have hall_eq : (kidsFin.biUnion fun u => reachIn T (S.erase r) u).biUnion bag ∪ bag r =
          (reachIn T S r).biUnion bag := by
        rw [hpart_reach, Finset.biUnion_insert, Finset.union_comm]
      have hcard_reach : (reachIn T S r).card =
          1 + ∑ u ∈ kidsFin, (reachIn T (S.erase r) u).card := by
        simpa [kidsFin] using card_reachIn_eq hT hr
      refine ⟨res, hroot_f, hall_f.trans hall_eq, hwf_f, hri_f, hcard_f, ?_, ?_⟩
      · intro x hx; rw [hpart_reach, Finset.mem_insert, Finset.mem_biUnion] at hx
        rcases hx with rfl | ⟨u, hu, hxu⟩
        · exact ⟨.here, by rw [NiceTree.bagAt, NiceTree.subtreeAt, hroot_f]⟩
        · exact hcov_f u hu x hxu
      · rw [hcard_reach, Nat.mul_add, Nat.mul_one]; omega

/-- **Self-Contained Nice Tree Decomposition Conversion (`[KK15-E7]`):**
Every width-`τ` tree decomposition `T` of `G` with `b = T.numNodes` bags on a finite nonempty
vertex set `V` converts into a nice tree decomposition `N` of `G` of width `≤ τ` with
`N.tree.numNodes ≤ (3 * τ + 4) * b` (and `≤ τ + 1` when `b = 1`). -/
theorem TreeDecomp.exists_niceTreeDecomp {V : Type} [Fintype V] [Nonempty V] [DecidableEq V]
    {G : SimpleGraph V} (T : TreeDecomp G) :
    ∃ N : NiceTreeDecomp G,
      N.tree.width ≤ T.width ∧
      N.tree.numNodes ≤ (3 * T.width + 4) * T.numNodes ∧
      (T.numNodes = 1 → N.tree.numNodes ≤ T.width + 1) := by
  classical
  obtain ⟨T', hnr', hnodes', hwidth'⟩ := T.exists_nonRedundant
  have hne' : ∀ a : Fin T'.numNodes, (T'.bag a).Nonempty :=
    T'.bag_nonempty_of_isNonRedundant hnr'
  let r : Fin T'.numNodes := ⟨0, T'.numNodes_pos⟩
  have hreach_univ : reachIn T'.tree Finset.univ r = Finset.univ := by
    ext x; simp only [reachIn, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨w⟩ := T'.isTree.connected r x
    exact ⟨w, fun _ _ => trivial⟩
  obtain ⟨t, _, _, hwf, hri, hcard, hcov, hnum⟩ :=
    buildNice_exists T'.tree T'.isTree T'.bag T'.width T'.running_inter T'.hasWidth_width
      Finset.univ r (Finset.mem_univ r) (fun a _ => hne' a)
  rw [hreach_univ] at hcov hnum
  let N : NiceTreeDecomp G :=
    { tree := t
      wf := hwf
      running_inter := hri
      cover_vert := fun v => by
        obtain ⟨u, hu⟩ := T'.cover_vert v
        obtain ⟨a, ha⟩ := hcov u (Finset.mem_univ u)
        exact ⟨a, ha hu⟩
      cover_edge := fun u v huv => by
        obtain ⟨w, hwu, hwv⟩ := T'.cover_edge u v huv
        obtain ⟨a, ha⟩ := hcov w (Finset.mem_univ w)
        exact ⟨a, ha hwu, ha hwv⟩ }
  have hNw : N.tree.width ≤ T'.width := by
    unfold NiceTree.width; refine Finset.sup_le fun a _ => ?_; have := hcard a; omega
  have hNnum : N.tree.numNodes + (2 * T'.width + 3) ≤ (3 * T'.width + 4) * T'.numNodes := by
    simpa [Fintype.card_fin] using hnum
  refine ⟨N, le_trans hNw hwidth', ?_, ?_⟩
  · have hmul : (3 * T'.width + 4) * T'.numNodes ≤ (3 * T.width + 4) * T.numNodes :=
      Nat.mul_le_mul (by omega) hnodes'
    omega
  · intro hb1
    have hT'1 : T'.numNodes = 1 := by have := T'.numNodes_pos; omega
    rw [hT'1, Nat.mul_one] at hNnum; omega

end NiceTreeDecomp

/-! ## Section 3: CSP Instances, Configurations `K(W)`, Basic LP `(1)–(3)`, and `K_3` `3/2 > 1` Gap -/

section CSPAndBasicLP

/-- Restriction `K ↾ U` of a `λ`-padded partial configuration `K : Fin n → Option 𝕜` to `U`. -/
def restrictCfg {𝕜 : Type*} {n : ℕ} (K : Fin n → Option 𝕜) (U : Finset (Fin n)) :
    Fin n → Option 𝕜 :=
  fun v => if v ∈ U then K v else none

/-- Double restriction `((K ↾ W) ↾ U)` equals `K ↾ U` whenever `U ⊆ W`. -/
theorem restrictCfg_restrictCfg {𝕜 : Type*} {n : ℕ} (K : Fin n → Option 𝕜)
    {U W : Finset (Fin n)} (hUW : U ⊆ W) :
    restrictCfg (restrictCfg K W) U = restrictCfg K U := by
  funext v; by_cases hv : v ∈ U <;> simp [restrictCfg, hv, fun h => hUW h]

/-- `restrictCfg` is idempotent. -/
@[simp] theorem restrictCfg_idem {𝕜 : Type*} {n : ℕ} (K : Fin n → Option 𝕜)
    (U : Finset (Fin n)) :
    restrictCfg (restrictCfg K U) U = restrictCfg K U :=
  restrictCfg_restrictCfg K Finset.Subset.rfl

/-- Evaluation of `restrictCfg K U` on `v ∈ U`. -/
@[simp] theorem restrictCfg_apply_of_mem {𝕜 : Type*} {n : ℕ} (K : Fin n → Option 𝕜)
    {U : Finset (Fin n)} {v : Fin n} (hv : v ∈ U) :
    restrictCfg K U v = K v := by simp [restrictCfg, hv]

/-- Evaluation of `restrictCfg K U` on `v ∉ U`. -/
@[simp] theorem restrictCfg_apply_of_notMem {𝕜 : Type*} {n : ℕ} (K : Fin n → Option 𝕜)
    {U : Finset (Fin n)} {v : Fin n} (hv : v ∉ U) :
    restrictCfg K U v = none := by simp [restrictCfg, hv]

/-- A general-arity constraint `C_U` on scope `U ⊆ Fin n`. -/
structure Constraint (𝕜 : Type*) (n : ℕ) where
  -- Scope `U ⊆ Fin n` of variables involved in this constraint.
  scope : Finset (Fin n)
  -- Acceptance predicate on `λ`-padded configurations restricted to `scope`.
  accepts : (Fin n → Option 𝕜) → Prop

/-- Whether partial configuration `K` satisfies constraint `C` (depends only on `K ↾ C.scope`). -/
def Constraint.satCfg {𝕜 : Type*} {n : ℕ} (C : Constraint 𝕜 n) (K : Fin n → Option 𝕜) : Prop :=
  C.accepts (restrictCfg K C.scope)

/-- Total assignment embedding `z ↦ (some ∘ z)`. -/
def assignToCfg {𝕜 : Type*} {n : ℕ} (z : Fin n → 𝕜) : Fin n → Option 𝕜 :=
  fun v => some (z v)

/-- Whether total assignment `z : Fin n → 𝕜` satisfies constraint `C`. -/
def Constraint.satAssign {𝕜 : Type*} {n : ℕ} (C : Constraint 𝕜 n) (z : Fin n → 𝕜) : Prop :=
  C.satCfg (assignToCfg z)

/-- `C.satCfg (restrictCfg K W)` equals `C.satCfg K` whenever `C.scope ⊆ W`. -/
theorem Constraint.satCfg_restrictCfg {𝕜 : Type*} {n : ℕ} (C : Constraint 𝕜 n)
    (K : Fin n → Option 𝕜) {W : Finset (Fin n)} (hW : C.scope ⊆ W) :
    C.satCfg (restrictCfg K W) ↔ C.satCfg K := by
  simp only [Constraint.satCfg, restrictCfg_restrictCfg K hW]

/-- A CSP instance `Q = (V, D, H, C)` over field `𝕜` (Kolman–Koutecký Sec. 1.1). -/
structure CSPInstance (𝕜 : Type*) where
  -- Number of variables `n = |V|`.
  n : ℕ
  -- Finite domain `D_v ⊆ 𝕜` for each variable `v : Fin n`.
  dom : Fin n → Finset 𝕜
  -- Number of hard constraints `|H|`.
  numHard : ℕ
  -- Indexed family of hard constraints `H`.
  hard : Fin numHard → Constraint 𝕜 n
  -- Number of soft constraints `|C|`.
  numSoft : ℕ
  -- Indexed family of soft constraints `C`.
  soft : Fin numSoft → Constraint 𝕜 n

/-- Maximal domain size `D = max_{v ∈ V} |D_v|` of a CSP instance `Q`. -/
def CSPInstance.maxDomSize {𝕜 : Type*} (Q : CSPInstance 𝕜) : ℕ :=
  Finset.univ.sup fun v : Fin Q.n => (Q.dom v).card

/-- Every variable domain has cardinality at most `Q.maxDomSize`. -/
theorem CSPInstance.card_dom_le_maxDomSize {𝕜 : Type*} (Q : CSPInstance 𝕜) (v : Fin Q.n) :
    (Q.dom v).card ≤ Q.maxDomSize :=
  Finset.le_sup (f := fun u : Fin Q.n => (Q.dom u).card) (Finset.mem_univ v)

/-- Constraint graph `G = (V, E)` of `Q`. -/
def CSPInstance.constraintGraph {𝕜 : Type*} (Q : CSPInstance 𝕜) : SimpleGraph (Fin Q.n) where
  Adj u v := u ≠ v ∧
    ((∃ j : Fin Q.numHard, u ∈ (Q.hard j).scope ∧ v ∈ (Q.hard j).scope) ∨
     (∃ j : Fin Q.numSoft, u ∈ (Q.soft j).scope ∧ v ∈ (Q.soft j).scope))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp
    (fun ⟨j, hu, hv⟩ => ⟨j, hv, hu⟩) (fun ⟨j, hu, hv⟩ => ⟨j, hv, hu⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Every hard constraint scope is a clique of `Q.constraintGraph`. -/
theorem CSPInstance.hard_scope_isClique {𝕜 : Type*} (Q : CSPInstance 𝕜) (j : Fin Q.numHard) :
    ∀ u ∈ (Q.hard j).scope, ∀ v ∈ (Q.hard j).scope, u ≠ v → Q.constraintGraph.Adj u v :=
  fun _ hu _ hv huv => ⟨huv, Or.inl ⟨j, hu, hv⟩⟩

/-- Every soft constraint scope is a clique of `Q.constraintGraph`. -/
theorem CSPInstance.soft_scope_isClique {𝕜 : Type*} (Q : CSPInstance 𝕜) (j : Fin Q.numSoft) :
    ∀ u ∈ (Q.soft j).scope, ∀ v ∈ (Q.soft j).scope, u ≠ v → Q.constraintGraph.Adj u v :=
  fun _ hu _ hv huv => ⟨huv, Or.inr ⟨j, hu, hv⟩⟩

/-- Every hard constraint scope lies inside some bag of any tree decomposition (`[KK15-E5]`). -/
theorem CSPInstance.exists_bag_superset_hard {𝕜 : Type*} (Q : CSPInstance 𝕜)
    (T : TreeDecomp Q.constraintGraph) (j : Fin Q.numHard) :
    ∃ a : Fin T.numNodes, (Q.hard j).scope ⊆ T.bag a :=
  T.clique_subset_bag (Q.hard j).scope (Q.hard_scope_isClique j)

/-- Every soft constraint scope lies inside some bag of any tree decomposition (`[KK15-E5]`). -/
theorem CSPInstance.exists_bag_superset_soft {𝕜 : Type*} (Q : CSPInstance 𝕜)
    (T : TreeDecomp Q.constraintGraph) (j : Fin Q.numSoft) :
    ∃ a : Fin T.numNodes, (Q.soft j).scope ⊆ T.bag a :=
  T.clique_subset_bag (Q.soft j).scope (Q.soft_scope_isClique j)

/-- All `λ`-padded domain assignments supported on `W ⊆ Fin n`. -/
noncomputable def allPartialAssignments {𝕜 : Type*} [DecidableEq 𝕜] {n : ℕ}
    (dom : Fin n → Finset 𝕜) (W : Finset (Fin n)) : Finset (Fin n → Option 𝕜) :=
  Fintype.piFinset fun v : Fin n =>
    if v ∈ W then (dom v).map ⟨Option.some, Option.some_injective 𝕜⟩ else {none}

/-- Membership characterization for `allPartialAssignments`. -/
theorem mem_allPartialAssignments {𝕜 : Type*} [DecidableEq 𝕜] {n : ℕ}
    (dom : Fin n → Finset 𝕜) (W : Finset (Fin n)) (K : Fin n → Option 𝕜) :
    K ∈ allPartialAssignments dom W ↔
      (∀ v ∈ W, ∃ α ∈ dom v, K v = some α) ∧ (∀ v, v ∉ W → K v = none) := by
  simp only [allPartialAssignments, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · have h1 := h v; simp only [hv, ↓reduceIte, Finset.mem_map, Function.Embedding.coeFn_mk] at h1
      obtain ⟨α, hα, heq⟩ := h1; exact ⟨α, hα, heq.symm⟩
    · have h1 := h v; simp only [hv, ↓reduceIte, Finset.mem_singleton] at h1; exact h1
  · rintro ⟨h1, h2⟩ v
    by_cases hv : v ∈ W
    · simp only [hv, ↓reduceIte, Finset.mem_map, Function.Embedding.coeFn_mk]
      obtain ⟨α, hα, heq⟩ := h1 v hv; exact ⟨α, hα, heq.symm⟩
    · simp only [hv, ↓reduceIte, Finset.mem_singleton]; exact h2 v hv

/-- Exact cardinality of `allPartialAssignments dom W` equals `∏ v ∈ W, |dom v|`. -/
theorem card_allPartialAssignments {𝕜 : Type*} [DecidableEq 𝕜] {n : ℕ}
    (dom : Fin n → Finset 𝕜) (W : Finset (Fin n)) :
    (allPartialAssignments dom W).card = ∏ v ∈ W, (dom v).card := by
  unfold allPartialAssignments; rw [Fintype.card_piFinset]
  have hterm : ∀ v : Fin n,
      (if v ∈ W then (dom v).map ⟨Option.some, Option.some_injective 𝕜⟩ else {none}).card =
        if v ∈ W then (dom v).card else 1 := fun v => by by_cases hv : v ∈ W <;> simp [hv]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Set `K(W)` of valid `λ`-padded configurations on `W ⊆ Fin Q.n` (Sec. 2.1). -/
noncomputable def configs {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜) (W : Finset (Fin Q.n)) :
    Finset (Fin Q.n → Option 𝕜) :=
  letI : DecidablePred fun K : Fin Q.n → Option 𝕜 =>
    ∀ j : Fin Q.numHard, (Q.hard j).scope ⊆ W → (Q.hard j).satCfg K := Classical.decPred _
  (allPartialAssignments Q.dom W).filter fun K =>
    ∀ j : Fin Q.numHard, (Q.hard j).scope ⊆ W → (Q.hard j).satCfg K

/-- Membership characterization of `K(W) = configs Q W`. -/
theorem mem_configs {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜) (W : Finset (Fin Q.n))
    (K : Fin Q.n → Option 𝕜) :
    K ∈ configs Q W ↔
      (∀ v ∈ W, ∃ α ∈ Q.dom v, K v = some α) ∧
      (∀ v, v ∉ W → K v = none) ∧
      (∀ j : Fin Q.numHard, (Q.hard j).scope ⊆ W → (Q.hard j).satCfg K) := by
  simp only [configs, Finset.mem_filter, mem_allPartialAssignments]; tauto

/-- Restriction of a configuration in `K(W)` to `W` is itself. -/
theorem restrictCfg_eq_self_of_mem_configs {𝕜 : Type*} [DecidableEq 𝕜] {Q : CSPInstance 𝕜}
    {W : Finset (Fin Q.n)} {K : Fin Q.n → Option 𝕜} (hK : K ∈ configs Q W) :
    restrictCfg K W = K := by
  funext v; by_cases hv : v ∈ W
  · simp [restrictCfg, hv]
  · simp [restrictCfg, hv, ((mem_configs Q W K).mp hK).2.1 v hv]

/-- Restricting a configuration `K ∈ K(W)` to `U ⊆ W` yields a configuration in `K(U)`. -/
theorem restrictCfg_mem_configs {𝕜 : Type*} [DecidableEq 𝕜] {Q : CSPInstance 𝕜}
    {U W : Finset (Fin Q.n)} (hUW : U ⊆ W) {K : Fin Q.n → Option 𝕜} (hK : K ∈ configs Q W) :
    restrictCfg K U ∈ configs Q U := by
  rw [mem_configs] at hK ⊢
  refine ⟨fun v hv => by simpa [restrictCfg, hv] using hK.1 v (hUW hv),
    fun v hv => by simp [restrictCfg, hv], fun j hj => ?_⟩
  rw [(Q.hard j).satCfg_restrictCfg K hj]; exact hK.2.2 j (hj.trans hUW)

/-- Exact cardinality upper bound `|K(W)| ≤ D^|W|` (`[KK15-E2]`). -/
theorem card_configs_le {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜) (W : Finset (Fin Q.n)) :
    (configs Q W).card ≤ Q.maxDomSize ^ W.card := by
  calc (configs Q W).card
      ≤ (allPartialAssignments Q.dom W).card := by
        unfold configs
        exact @Finset.card_filter_le _ _ _ (Classical.decPred _)
    _ = ∏ v ∈ W, (Q.dom v).card := card_allPartialAssignments Q.dom W
    _ ≤ ∏ _v ∈ W, Q.maxDomSize :=
        Finset.prod_le_prod (fun v _ => Q.card_dom_le_maxDomSize v)
    _ = Q.maxDomSize ^ W.card := by rw [Finset.prod_const]

/-- When `H = ∅`, `|K(W)| = ∏_{v ∈ W} |D_v|` exactly (used for `NC4` tightness). -/
theorem card_configs_eq_of_no_hard {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜)
    (hH : Q.numHard = 0) (W : Finset (Fin Q.n)) :
    (configs Q W).card = ∏ v ∈ W, (Q.dom v).card := by
  have heq : configs Q W = allPartialAssignments Q.dom W := by
    ext K; simp only [configs, Finset.mem_filter, and_iff_left_iff_imp]
    intro _ j; exact Fin.elim0 (hH ▸ j)
  rw [heq, card_allPartialAssignments]

/-- Feasible assignments `F(Q)` of a CSP instance `Q`. -/
def feasibleAssigns {𝕜 : Type*} (Q : CSPInstance 𝕜) : Set (Fin Q.n → 𝕜) :=
  {z | (∀ v : Fin Q.n, z v ∈ Q.dom v) ∧ ∀ j : Fin Q.numHard, (Q.hard j).satAssign z}

/-- Extended feasible assignment `ex(z) = (z, h)`. -/
noncomputable def extAssign {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (Q : CSPInstance 𝕜) (z : Fin Q.n → 𝕜) :
    (Fin Q.n → 𝕜) × (Fin Q.numSoft → 𝕜) :=
  letI : DecidablePred fun j : Fin Q.numSoft => (Q.soft j).satAssign z := Classical.decPred _
  (z, fun j => if (Q.soft j).satAssign z then 1 else 0)

/-- Set `F^{ex}(Q) = {ex(z) | z ∈ F(Q)}` of all extended feasible assignments. -/
def extFeasibleAssigns {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (Q : CSPInstance 𝕜) :
    Set ((Fin Q.n → 𝕜) × (Fin Q.numSoft → 𝕜)) :=
  extAssign Q '' feasibleAssigns Q

/-- Polytope `CSP(Q) = conv(F^{ex}(Q))`. -/
def cspPolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) : Set ((Fin Q.n → 𝕜) × (Fin Q.numSoft → 𝕜)) :=
  convexHull 𝕜 (extFeasibleAssigns Q)

/-- Polytope `CSP'(Q) = conv(F(Q))`. -/
def cspAssignPolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) : Set (Fin Q.n → 𝕜) :=
  convexHull 𝕜 (feasibleAssigns Q)

/-- Linear projection `proj_V(z, h) = z` (Sec. 1.1). -/
def projV (𝕜 : Type*) [Semiring 𝕜] (Q : CSPInstance 𝕜) :
    ((Fin Q.n → 𝕜) × (Fin Q.numSoft → 𝕜)) →ₗ[𝕜] (Fin Q.n → 𝕜) :=
  LinearMap.fst 𝕜 (Fin Q.n → 𝕜) (Fin Q.numSoft → 𝕜)

/-- Linear projection `proj_E(z, h) = h` (Sec. 1.1). -/
def projE (𝕜 : Type*) [Semiring 𝕜] (Q : CSPInstance 𝕜) :
    ((Fin Q.n → 𝕜) × (Fin Q.numSoft → 𝕜)) →ₗ[𝕜] (Fin Q.numSoft → 𝕜) :=
  LinearMap.snd 𝕜 (Fin Q.n → 𝕜) (Fin Q.numSoft → 𝕜)

/-- Identity projection `proj_{id}(z, h) = (z, h)` (Sec. 1.1). -/
def projId (𝕜 : Type*) [Semiring 𝕜] (Q : CSPInstance 𝕜) :
    ((Fin Q.n → 𝕜) × (Fin Q.numSoft → 𝕜)) →ₗ[𝕜] ((Fin Q.n → 𝕜) × (Fin Q.numSoft → 𝕜)) :=
  LinearMap.id

/-- `proj_V(CSP(Q)) = CSP'(Q)` (Sec. 1.1). -/
theorem projV_image_cspPolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) :
    projV 𝕜 Q '' cspPolytope Q = cspAssignPolytope Q := by
  unfold cspPolytope cspAssignPolytope extFeasibleAssigns
  rw [LinearMap.image_convexHull]; congr 1; ext z
  simp only [Set.mem_image, exists_exists_and_eq_and, projV, LinearMap.fst_apply, extAssign]
  exact ⟨fun ⟨z', hz', heq⟩ => heq ▸ hz', fun hz => ⟨z, hz, rfl⟩⟩

/-- Restricting a feasible assignment `z ∈ F(Q)` to `W` yields a configuration in `configs Q W`. -/
theorem restrictCfg_assignToCfg_mem_configs {𝕜 : Type*} [DecidableEq 𝕜] {Q : CSPInstance 𝕜}
    {z : Fin Q.n → 𝕜} (hz : z ∈ feasibleAssigns Q) (W : Finset (Fin Q.n)) :
    restrictCfg (assignToCfg z) W ∈ configs Q W := by
  rw [mem_configs]
  refine ⟨fun v hv => ⟨z v, hz.1 v, by simp [restrictCfg, assignToCfg, hv]⟩,
    fun v hv => by simp [restrictCfg, hv], fun j hj => ?_⟩
  rw [(Q.hard j).satCfg_restrictCfg (assignToCfg z) hj]; exact hz.2 j

/-- Variable index type for the Basic LP `(1)–(3)`. -/
abbrev BasicIdx {𝕜 : Type*} [DecidableEq 𝕜] (Q : CSPInstance 𝕜) : Type _ :=
  (Σ v : Fin Q.n, {i : 𝕜 // i ∈ Q.dom v}) ⊕
  (Σ j : Fin Q.numHard, {K : Fin Q.n → Option 𝕜 // K ∈ configs Q (Q.hard j).scope}) ⊕
  (Σ j : Fin Q.numSoft, {K : Fin Q.n → Option 𝕜 // K ∈ configs Q (Q.soft j).scope})

/-- Extract the `y_v^i` coordinate of a Basic LP vector. -/
def basicY {𝕜 : Type*} [DecidableEq 𝕜] {Q : CSPInstance 𝕜} (x : BasicIdx Q → 𝕜)
    (v : Fin Q.n) (i : {α : 𝕜 // α ∈ Q.dom v}) : 𝕜 := x (Sum.inl ⟨v, i⟩)

/-- Extract the `g_hard(j, K)` coordinate of a Basic LP vector. -/
def basicGH {𝕜 : Type*} [DecidableEq 𝕜] {Q : CSPInstance 𝕜} (x : BasicIdx Q → 𝕜)
    (j : Fin Q.numHard) (K : {K // K ∈ configs Q (Q.hard j).scope}) : 𝕜 :=
  x (Sum.inr (Sum.inl ⟨j, K⟩))

/-- Extract the `g_soft(j, K)` coordinate of a Basic LP vector. -/
def basicGS {𝕜 : Type*} [DecidableEq 𝕜] {Q : CSPInstance 𝕜} (x : BasicIdx Q → 𝕜)
    (j : Fin Q.numSoft) (K : {K // K ∈ configs Q (Q.soft j).scope}) : 𝕜 :=
  x (Sum.inr (Sum.inr ⟨j, K⟩))

/-- Constraints `(1)–(3)` of the Basic LP relaxation (Kolman–Koutecký Sec. 2.1). -/
def InBasicLP {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (x : BasicIdx Q → 𝕜) : Prop :=
  (∀ v : Fin Q.n, ∑ i : {α // α ∈ Q.dom v}, basicY x v i = 1) ∧
  (∀ j : Fin Q.numHard, ∑ K : {K // K ∈ configs Q (Q.hard j).scope}, basicGH x j K = 1) ∧
  (∀ j : Fin Q.numSoft, ∑ K : {K // K ∈ configs Q (Q.soft j).scope}, basicGS x j K = 1) ∧
  (∀ (j : Fin Q.numHard) (v : Fin Q.n), v ∈ (Q.hard j).scope →
    ∀ i : {α // α ∈ Q.dom v},
      ∑ K ∈ Finset.univ.filter (fun K : {K // K ∈ configs Q (Q.hard j).scope} =>
        K.1 v = some i.1), basicGH x j K = basicY x v i) ∧
  (∀ (j : Fin Q.numSoft) (v : Fin Q.n), v ∈ (Q.soft j).scope →
    ∀ i : {α // α ∈ Q.dom v},
      ∑ K ∈ Finset.univ.filter (fun K : {K // K ∈ configs Q (Q.soft j).scope} =>
        K.1 v = some i.1), basicGS x j K = basicY x v i) ∧
  (∀ idx : BasicIdx Q, 0 ≤ x idx ∧ x idx ≤ 1)

/-- The polytope of the Basic LP relaxation `(1)–(3)`. -/
def basicPolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) : Set (BasicIdx Q → 𝕜) := {x | InBasicLP Q x}

/-- Predicate stating that a vector is `{0, 1}`-valued on every coordinate. -/
def IsBinaryVec {𝕜 : Type*} [Zero 𝕜] [One 𝕜] {ι : Type*} (x : ι → 𝕜) : Prop :=
  ∀ i : ι, x i = 0 ∨ x i = 1

/-- Linear projection `proj_1` from Basic LP space `(y, g)` to `(z, h)` (Sec. 2.1). -/
noncomputable def proj1 {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) :
    (BasicIdx Q → 𝕜) →ₗ[𝕜] ((Fin Q.n → 𝕜) × (Fin Q.numSoft → 𝕜)) where
  toFun x :=
    (fun v => ∑ i : {α // α ∈ Q.dom v}, i.1 * basicY x v i,
     fun j =>
       letI : DecidablePred fun K : {K // K ∈ configs Q (Q.soft j).scope} =>
         (Q.soft j).satCfg K.1 := Classical.decPred _
       ∑ K ∈ Finset.univ.filter (fun K : {K // K ∈ configs Q (Q.soft j).scope} =>
         (Q.soft j).satCfg K.1), basicGS x j K)
  map_add' x y := by
    ext v
    · simp only [Prod.fst_add, Pi.add_apply, basicY, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [Prod.snd_add, Pi.add_apply, basicGS, ← Finset.sum_add_distrib]
  map_smul' c x := by
    ext v
    · simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, basicY,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, basicGS,
        Finset.mul_sum]

/-- Canonical `{0, 1}`-encoding of a feasible assignment `z ∈ F(Q)` as a Basic LP point. -/
noncomputable def encodeBasic {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (z : Fin Q.n → 𝕜) : BasicIdx Q → 𝕜
  | Sum.inl ⟨v, i⟩ => if z v = i.1 then 1 else 0
  | Sum.inr (Sum.inl ⟨j, K⟩) => if restrictCfg (assignToCfg z) (Q.hard j).scope = K.1 then 1 else 0
  | Sum.inr (Sum.inr ⟨j, K⟩) => if restrictCfg (assignToCfg z) (Q.soft j).scope = K.1 then 1 else 0

/-- `encodeBasic Q z` is binary and belongs to `basicPolytope Q` whenever `z ∈ F(Q)`. -/
theorem encodeBasic_mem_basicPolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {z : Fin Q.n → 𝕜} (hz : z ∈ feasibleAssigns Q) :
    encodeBasic Q z ∈ basicPolytope Q ∧ IsBinaryVec (encodeBasic Q z) := by
  classical
  have hbin : IsBinaryVec (encodeBasic Q z) := fun idx => by
    rcases idx with ⟨v, i⟩ | ⟨j, K⟩ | ⟨j, K⟩ <;> simp only [encodeBasic] <;> split_ifs <;> simp
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hbin⟩
  · intro v
    let i0 : {α // α ∈ Q.dom v} := ⟨z v, hz.1 v⟩
    rw [Finset.sum_eq_single i0]
    · simp [basicY, encodeBasic, i0]
    · intro i _ hne; have : z v ≠ i.1 := fun h => hne (Subtype.ext h.symm)
      simp [basicY, encodeBasic, this]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · intro j
    let K0 : {K // K ∈ configs Q (Q.hard j).scope} :=
      ⟨restrictCfg (assignToCfg z) (Q.hard j).scope,
        restrictCfg_assignToCfg_mem_configs hz (Q.hard j).scope⟩
    rw [Finset.sum_eq_single K0]
    · simp [basicGH, encodeBasic, K0]
    · intro K _ hne
      have : restrictCfg (assignToCfg z) (Q.hard j).scope ≠ K.1 := fun h => hne (Subtype.ext h.symm)
      simp [basicGH, encodeBasic, this]
    · intro h; exact absurd (Finset.mem_univ K0) h
  · intro j
    let K0 : {K // K ∈ configs Q (Q.soft j).scope} :=
      ⟨restrictCfg (assignToCfg z) (Q.soft j).scope,
        restrictCfg_assignToCfg_mem_configs hz (Q.soft j).scope⟩
    rw [Finset.sum_eq_single K0]
    · simp [basicGS, encodeBasic, K0]
    · intro K _ hne
      have : restrictCfg (assignToCfg z) (Q.soft j).scope ≠ K.1 := fun h => hne (Subtype.ext h.symm)
      simp [basicGS, encodeBasic, this]
    · intro h; exact absurd (Finset.mem_univ K0) h
  · intro j v hv i
    let K0 : {K // K ∈ configs Q (Q.hard j).scope} :=
      ⟨restrictCfg (assignToCfg z) (Q.hard j).scope,
        restrictCfg_assignToCfg_mem_configs hz (Q.hard j).scope⟩
    by_cases hzi : z v = i.1
    · have hK0_mem : K0 ∈ Finset.univ.filter
          (fun K : {K // K ∈ configs Q (Q.hard j).scope} => K.1 v = some i.1) := by
        simp [K0, restrictCfg, assignToCfg, hv, hzi]
      rw [Finset.sum_eq_single K0]
      · simp [basicGH, basicY, encodeBasic, K0, hzi]
      · intro K _ hne
        have : restrictCfg (assignToCfg z) (Q.hard j).scope ≠ K.1 := fun h => hne (Subtype.ext h.symm)
        simp [basicGH, encodeBasic, this]
      · intro h; exact absurd hK0_mem h
    · rw [Finset.sum_eq_zero]
      · simp [basicY, encodeBasic, hzi]
      · intro K hK
        have hKv : K.1 v = some i.1 := (Finset.mem_filter.mp hK).2
        have hne : restrictCfg (assignToCfg z) (Q.hard j).scope ≠ K.1 := fun heq => by
          have h1 := congrFun heq v
          simp only [restrictCfg, assignToCfg, hv, ↓reduceIte, hKv, Option.some.injEq] at h1
          exact hzi h1
        simp [basicGH, encodeBasic, hne]
  · intro j v hv i
    let K0 : {K // K ∈ configs Q (Q.soft j).scope} :=
      ⟨restrictCfg (assignToCfg z) (Q.soft j).scope,
        restrictCfg_assignToCfg_mem_configs hz (Q.soft j).scope⟩
    by_cases hzi : z v = i.1
    · have hK0_mem : K0 ∈ Finset.univ.filter
          (fun K : {K // K ∈ configs Q (Q.soft j).scope} => K.1 v = some i.1) := by
        simp [K0, restrictCfg, assignToCfg, hv, hzi]
      rw [Finset.sum_eq_single K0]
      · simp [basicGS, basicY, encodeBasic, K0, hzi]
      · intro K _ hne
        have : restrictCfg (assignToCfg z) (Q.soft j).scope ≠ K.1 := fun h => hne (Subtype.ext h.symm)
        simp [basicGS, encodeBasic, this]
      · intro h; exact absurd hK0_mem h
    · rw [Finset.sum_eq_zero]
      · simp [basicY, encodeBasic, hzi]
      · intro K hK
        have hKv : K.1 v = some i.1 := (Finset.mem_filter.mp hK).2
        have hne : restrictCfg (assignToCfg z) (Q.soft j).scope ≠ K.1 := fun heq => by
          have h1 := congrFun heq v
          simp only [restrictCfg, assignToCfg, hv, ↓reduceIte, hKv, Option.some.injEq] at h1
          exact hzi h1
        simp [basicGS, encodeBasic, hne]
  · intro idx
    rcases hbin idx with h0 | h1
    · rw [h0]; exact ⟨le_rfl, zero_le_one⟩
    · rw [h1]; exact ⟨zero_le_one, le_rfl⟩

/-- `proj1 (encodeBasic Q z) = extAssign Q z` for every `z ∈ F(Q)`. -/
theorem proj1_encodeBasic {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {Q : CSPInstance 𝕜} {z : Fin Q.n → 𝕜} (hz : z ∈ feasibleAssigns Q) :
    proj1 Q (encodeBasic Q z) = extAssign Q z := by
  classical
  ext v
  · simp only [proj1, LinearMap.coe_mk, AddHom.coe_mk, extAssign]
    let i0 : {α // α ∈ Q.dom v} := ⟨z v, hz.1 v⟩
    rw [Finset.sum_eq_single i0]
    · simp [basicY, encodeBasic, i0]
    · intro i _ hne; have : z v ≠ i.1 := fun h => hne (Subtype.ext h.symm)
      simp [basicY, encodeBasic, this]
    · intro h; exact absurd (Finset.mem_univ i0) h
  · simp only [proj1, LinearMap.coe_mk, AddHom.coe_mk, extAssign]
    let K0 : {K // K ∈ configs Q (Q.soft v).scope} :=
      ⟨restrictCfg (assignToCfg z) (Q.soft v).scope,
        restrictCfg_assignToCfg_mem_configs hz (Q.soft v).scope⟩
    have hsat_iff : (Q.soft v).satCfg K0.1 ↔ (Q.soft v).satAssign z := by
      simp [K0, Constraint.satAssign, (Q.soft v).satCfg_restrictCfg _ Finset.Subset.rfl]
    by_cases hsat : (Q.soft v).satAssign z
    · simp only [hsat, ↓reduceIte]
      have hK0_mem : K0 ∈ Finset.univ.filter
          (fun K : {K // K ∈ configs Q (Q.soft v).scope} => (Q.soft v).satCfg K.1) := by
        simp [hsat_iff, hsat]
      rw [Finset.sum_eq_single K0]
      · simp [basicGS, encodeBasic, K0]
      · intro K _ hne
        have : restrictCfg (assignToCfg z) (Q.soft v).scope ≠ K.1 := fun h => hne (Subtype.ext h.symm)
        simp [basicGS, encodeBasic, this]
      · intro h; exact absurd hK0_mem h
    · simp only [hsat, ↓reduceIte]
      rw [Finset.sum_eq_zero]
      intro K hK
      have hne : restrictCfg (assignToCfg z) (Q.soft v).scope ≠ K.1 := fun heq =>
        hsat (hsat_iff.mp (by simpa [K0, heq] using (Finset.mem_filter.mp hK).2))
      simp [basicGS, encodeBasic, hne]

/-- If a `{0, 1}`-valued function on a finite set sums to `1`, it equals `1` at a unique element. -/
theorem existsUnique_one_of_binary_sum_eq_one {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {ι : Type*} [DecidableEq ι] {s : Finset ι} {f : ι → 𝕜}
    (hbin : ∀ i ∈ s, f i = 0 ∨ f i = 1) (hsum : ∑ i ∈ s, f i = 1) :
    ∃! i0, i0 ∈ s ∧ f i0 = 1 := by
  have hex : ∃ i0 ∈ s, f i0 = 1 := by
    by_contra hall; push Not at hall
    have h0 : ∑ i ∈ s, f i = 0 := Finset.sum_eq_zero fun i hi => (hbin i hi).resolve_right (hall i hi)
    linarith [zero_lt_one (α := 𝕜)]
  obtain ⟨i0, hi0, hfi0⟩ := hex
  refine ⟨i0, ⟨hi0, hfi0⟩, ?_⟩
  rintro i1 ⟨hi1, hfi1⟩
  by_contra hne
  have hnonneg : ∀ i ∈ s, 0 ≤ f i := fun i hi =>
    (hbin i hi).elim (fun h => h ▸ le_rfl) (fun h => h ▸ zero_le_one)
  have hsub : ({i0, i1} : Finset ι) ⊆ s := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hi0
    · exact (Finset.mem_singleton.mp hx') ▸ hi1
  have h2 : f i0 + f i1 ≤ ∑ i ∈ s, f i := calc
    f i0 + f i1 = ∑ i ∈ ({i0, i1} : Finset ι), f i := (Finset.sum_pair (Ne.symm hne)).symm
    _ ≤ ∑ i ∈ s, f i := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => hnonneg i hi
  linarith [zero_lt_one (α := 𝕜)]

/-- Every binary solution of the Basic LP `(1)–(3)` is `encodeBasic Q z` for a unique `z ∈ F(Q)`. -/
theorem eq_encodeBasic_of_binary_mem_basicPolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {Q : CSPInstance 𝕜} {x : BasicIdx Q → 𝕜}
    (hx : x ∈ basicPolytope Q) (hbin : IsBinaryVec x) :
    ∃! z : Fin Q.n → 𝕜, z ∈ feasibleAssigns Q ∧ x = encodeBasic Q z := by
  classical
  rcases hx with ⟨hy1, hgH1, hgS1, hconsH, hconsS, h01⟩
  have huniqY : ∀ v : Fin Q.n, ∃! i : {α // α ∈ Q.dom v}, basicY x v i = 1 := fun v => by
    obtain ⟨i0, ⟨_, hi0⟩, huniq⟩ := existsUnique_one_of_binary_sum_eq_one
      (s := Finset.univ) (f := basicY x v) (fun i _ => hbin (Sum.inl ⟨v, i⟩)) (hy1 v)
    exact ⟨i0, hi0, fun i hi => huniq i ⟨Finset.mem_univ _, hi⟩⟩
  let z : Fin Q.n → 𝕜 := fun v => (huniqY v).choose.1
  have hz_dom : ∀ v, z v ∈ Q.dom v := fun v => (huniqY v).choose.2
  have hz_y1 : ∀ v, basicY x v ⟨z v, hz_dom v⟩ = 1 := fun v => (huniqY v).choose_spec.1
  have hy_eq : ∀ v (i : {α // α ∈ Q.dom v}), basicY x v i = if z v = i.1 then 1 else 0 := by
    intro v i; by_cases h : z v = i.1
    · have hi : i = ⟨z v, hz_dom v⟩ := Subtype.ext h.symm
      rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), hi]; exact hz_y1 v
    · simp only [h, ↓reduceIte]
      exact (hbin (Sum.inl ⟨v, i⟩)).resolve_right fun h1 =>
        h (congrArg Subtype.val ((huniqY v).choose_spec.2 i h1).symm)
  have hgH_char : ∀ j : Fin Q.numHard, (Q.hard j).satAssign z ∧
      ∀ K : {K // K ∈ configs Q (Q.hard j).scope},
        basicGH x j K = if restrictCfg (assignToCfg z) (Q.hard j).scope = K.1 then 1 else 0 := by
    intro j
    obtain ⟨K0, ⟨_, hK0⟩, huniqK⟩ := existsUnique_one_of_binary_sum_eq_one
      (s := Finset.univ) (f := basicGH x j) (fun K _ => hbin (Sum.inr (Sum.inl ⟨j, K⟩))) (hgH1 j)
    have hK0_eq : K0.1 = restrictCfg (assignToCfg z) (Q.hard j).scope := by
      funext v; by_cases hv : v ∈ (Q.hard j).scope
      · obtain ⟨α, hα, hKv⟩ := ((mem_configs Q _ K0.1).mp K0.2).1 v hv
        have hy_ge : basicGH x j K0 ≤ basicY x v ⟨α, hα⟩ := by
          rw [← hconsH j v hv ⟨α, hα⟩]
          exact Finset.single_le_sum (f := basicGH x j) (fun K _ => (h01 _).1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ K0, hKv⟩)
        have hy_1 : basicY x v ⟨α, hα⟩ = 1 := le_antisymm (h01 _).2 (hK0 ▸ hy_ge)
        have hzv : z v = α := congrArg Subtype.val ((huniqY v).choose_spec.2 ⟨α, hα⟩ hy_1).symm
        simp [restrictCfg, assignToCfg, hv, hKv, hzv]
      · simp [restrictCfg, hv, ((mem_configs Q _ K0.1).mp K0.2).2.1 v hv]
    have hsat : (Q.hard j).satAssign z := by
      have h1 := ((mem_configs Q _ K0.1).mp K0.2).2.2 j Finset.Subset.rfl
      rwa [hK0_eq, (Q.hard j).satCfg_restrictCfg _ Finset.Subset.rfl] at h1
    refine ⟨hsat, fun K => ?_⟩
    by_cases h : restrictCfg (assignToCfg z) (Q.hard j).scope = K.1
    · have hKK0 : K = K0 := Subtype.ext (h.symm.trans hK0_eq.symm)
      rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), hKK0]; exact hK0
    · simp only [h, ↓reduceIte]
      exact (hbin (Sum.inr (Sum.inl ⟨j, K⟩))).resolve_right fun h1 =>
        h (hK0_eq.symm.trans (congrArg Subtype.val (huniqK K ⟨Finset.mem_univ _, h1⟩).symm))
  have hgS_char : ∀ j : Fin Q.numSoft, ∀ K : {K // K ∈ configs Q (Q.soft j).scope},
      basicGS x j K = if restrictCfg (assignToCfg z) (Q.soft j).scope = K.1 then 1 else 0 := by
    intro j
    obtain ⟨K0, ⟨_, hK0⟩, huniqK⟩ := existsUnique_one_of_binary_sum_eq_one
      (s := Finset.univ) (f := basicGS x j) (fun K _ => hbin (Sum.inr (Sum.inr ⟨j, K⟩))) (hgS1 j)
    have hK0_eq : K0.1 = restrictCfg (assignToCfg z) (Q.soft j).scope := by
      funext v; by_cases hv : v ∈ (Q.soft j).scope
      · obtain ⟨α, hα, hKv⟩ := ((mem_configs Q _ K0.1).mp K0.2).1 v hv
        have hy_ge : basicGS x j K0 ≤ basicY x v ⟨α, hα⟩ := by
          rw [← hconsS j v hv ⟨α, hα⟩]
          exact Finset.single_le_sum (f := basicGS x j) (fun K _ => (h01 _).1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ K0, hKv⟩)
        have hy_1 : basicY x v ⟨α, hα⟩ = 1 := le_antisymm (h01 _).2 (hK0 ▸ hy_ge)
        have hzv : z v = α := congrArg Subtype.val ((huniqY v).choose_spec.2 ⟨α, hα⟩ hy_1).symm
        simp [restrictCfg, assignToCfg, hv, hKv, hzv]
      · simp [restrictCfg, hv, ((mem_configs Q _ K0.1).mp K0.2).2.1 v hv]
    intro K; by_cases h : restrictCfg (assignToCfg z) (Q.soft j).scope = K.1
    · have hKK0 : K = K0 := Subtype.ext (h.symm.trans hK0_eq.symm)
      rw [ite_eq_left_iff.mpr (fun hn => absurd h hn), hKK0]; exact hK0
    · simp only [h, ↓reduceIte]
      exact (hbin (Sum.inr (Sum.inr ⟨j, K⟩))).resolve_right fun h1 =>
        h (hK0_eq.symm.trans (congrArg Subtype.val (huniqK K ⟨Finset.mem_univ _, h1⟩).symm))
  have hz_feas : z ∈ feasibleAssigns Q := ⟨hz_dom, fun j => (hgH_char j).1⟩
  have hx_eq : x = encodeBasic Q z := by
    funext idx; rcases idx with ⟨v, i⟩ | ⟨j, K⟩ | ⟨j, K⟩
    · exact hy_eq v i
    · exact (hgH_char j).2 K
    · exact hgS_char j K
  refine ⟨z, ⟨hz_feas, hx_eq⟩, ?_⟩
  rintro z' ⟨hz', hx'⟩
  have heq : encodeBasic Q z' = encodeBasic Q z := hx'.symm.trans hx_eq
  funext v
  have h1 := congrFun heq (Sum.inl ⟨v, ⟨z' v, hz'.1 v⟩⟩)
  simp only [encodeBasic, ↓reduceIte] at h1
  by_contra hne
  have h2 : z v ≠ z' v := Ne.symm hne
  simp only [h2, ↓reduceIte] at h1
  exact one_ne_zero h1

/-- **Basic LP Integral Bijection (Sec. 2.1):** `proj1` maps the binary points of the Basic LP
`(1)–(3)` onto `F^{ex}(Q)`. -/
theorem proj1_image_binary_basicPolytope {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (Q : CSPInstance 𝕜) :
    proj1 Q '' (basicPolytope Q ∩ {x | IsBinaryVec x}) = extFeasibleAssigns Q := by
  ext p; constructor
  · rintro ⟨x, ⟨hx, hbin⟩, rfl⟩
    obtain ⟨z, ⟨hz, rfl⟩, _⟩ := eq_encodeBasic_of_binary_mem_basicPolytope hx hbin
    exact ⟨z, hz, (proj1_encodeBasic hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hm, hb⟩ := encodeBasic_mem_basicPolytope hz
    exact ⟨encodeBasic Q z, ⟨hm, hb⟩, proj1_encodeBasic hz⟩

/-- Weighted soft-constraint objective identity (Sec. 2.1). -/
theorem weightedObj_eq_basicLP {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (w : Fin Q.numSoft → 𝕜) (x : BasicIdx Q → 𝕜) :
    letI : ∀ j : Fin Q.numSoft,
        DecidablePred fun K : {K // K ∈ configs Q (Q.soft j).scope} => (Q.soft j).satCfg K.1 :=
      fun _ => Classical.decPred _
    ∑ j : Fin Q.numSoft, w j * (proj1 Q x).2 j =
      ∑ j : Fin Q.numSoft, w j *
        ∑ K ∈ Finset.univ.filter (fun K : {K // K ∈ configs Q (Q.soft j).scope} =>
          (Q.soft j).satCfg K.1), basicGS x j K := rfl

/-- General payoff-function objective identity (Sec. 1.1 & Sec. 2.1 Footnote 1). -/
theorem payoffObj_eq_encodeBasic {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (Q : CSPInstance 𝕜) (payoff : Fin Q.numSoft → (Fin Q.n → Option 𝕜) → 𝕜)
    {z : Fin Q.n → 𝕜} (hz : z ∈ feasibleAssigns Q) :
    ∑ j : Fin Q.numSoft,
      ∑ K : {K // K ∈ configs Q (Q.soft j).scope},
        payoff j K.1 * basicGS (encodeBasic Q z) j K =
      ∑ j : Fin Q.numSoft, payoff j (restrictCfg (assignToCfg z) (Q.soft j).scope) := by
  classical
  refine Finset.sum_congr rfl fun j _ => ?_
  let K0 : {K // K ∈ configs Q (Q.soft j).scope} :=
    ⟨restrictCfg (assignToCfg z) (Q.soft j).scope,
      restrictCfg_assignToCfg_mem_configs hz (Q.soft j).scope⟩
  rw [Finset.sum_eq_single K0]
  · simp [basicGS, encodeBasic, K0]
  · intro K _ hne
    have : restrictCfg (assignToCfg z) (Q.soft j).scope ≠ K.1 := fun h => hne (Subtype.ext h.symm)
    simp [basicGS, encodeBasic, this]
  · intro h; exact absurd (Finset.mem_univ K0) h

/-- Helper rewriting a filtered subtype sum over `{x // x ∈ s}` into a filtered `Finset` sum. -/
theorem sum_filter_subtype_eq {α β : Type*} [AddCommMonoid β] (s : Finset α)
    (p : α → Prop) [DecidablePred p] (f : α → β) :
    (∑ x ∈ Finset.univ.filter (fun x : {a // a ∈ s} => p x.1), f x.1) =
      ∑ a ∈ s.filter p, f a := by
  refine Finset.sum_nbij Subtype.val ?_ ?_ ?_ ?_
  · intro x hx; exact Finset.mem_filter.mpr ⟨x.2, (Finset.mem_filter.mp hx).2⟩
  · intro a _ b _ hab; exact Subtype.ext hab
  · intro y hy
    have hy' := Finset.mem_filter.mp hy
    exact ⟨⟨y, hy'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy'.2⟩, rfl⟩
  · intro _ _; rfl

/-- The three edges of `K_3` as pairs of vertices in `Fin 3`. -/
def k3EdgePair : Fin 3 → Fin 3 × Fin 3
  | 0 => (0, 1)
  | 1 => (1, 2)
  | 2 => (0, 2)

/-- Independent-set CSP instance on `K_3` (Sec. 2.1). -/
abbrev k3IndSetCSP (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    CSPInstance 𝕜 where
  n := 3
  dom := fun _ => {0, 1}
  numHard := 3
  hard := fun e =>
    let p := k3EdgePair e
    { scope := {p.1, p.2}
      accepts := fun K => ¬(K p.1 = some 1 ∧ K p.2 = some 1) }
  numSoft := 3
  soft := fun v => { scope := {v}, accepts := fun K => K v = some 1 }

/-- Fractional Basic LP solution for `k3IndSetCSP 𝕜` with `y_v^0 = y_v^1 = 1/2`. -/
noncomputable def k3HalfBasicPoint (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    BasicIdx (k3IndSetCSP 𝕜) → 𝕜
  | Sum.inl _ => (1 : 𝕜) / 2
  | Sum.inr (Sum.inl ⟨e, K⟩) =>
    let p := k3EdgePair e
    if K.1 p.1 = some 0 ∧ K.1 p.2 = some 0 then 0 else (1 : 𝕜) / 2
  | Sum.inr (Sum.inr _) => (1 : 𝕜) / 2

/-- Every feasible assignment of `k3IndSetCSP 𝕜` has at most one vertex set to `1`. -/
theorem k3IndSetCSP_sum_le_one {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {z : Fin 3 → 𝕜} (hz : z ∈ feasibleAssigns (k3IndSetCSP 𝕜)) :
    ∑ v : Fin 3, (extAssign (k3IndSetCSP 𝕜) z).2 v ≤ 1 := by
  have hdom : ∀ v : Fin 3, z v = 0 ∨ z v = 1 := fun v => by simpa [k3IndSetCSP] using hz.1 v
  have hEdge : ∀ e : Fin 3, ¬(z (k3EdgePair e).1 = 1 ∧ z (k3EdgePair e).2 = 1) := fun e => by
    have h := hz.2 e
    simp only [k3IndSetCSP, Constraint.satAssign, Constraint.satCfg, restrictCfg, assignToCfg,
      Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
      Option.some.injEq] at h
    exact h
  have hsat : ∀ v : Fin 3, (extAssign (k3IndSetCSP 𝕜) z).2 v = if z v = 1 then 1 else 0 := fun v => by
    simp only [extAssign, k3IndSetCSP, Constraint.satAssign, Constraint.satCfg, restrictCfg,
      assignToCfg, Finset.mem_singleton, ↓reduceIte, Option.some.injEq]
  change ∑ v : Fin 3, (extAssign (k3IndSetCSP 𝕜) z).2 v ≤ 1
  rw [Fin.sum_univ_three, hsat 0, hsat 1, hsat 2]
  have h01 := hEdge 0; have h12 := hEdge 1; have h02 := hEdge 2
  dsimp [k3EdgePair] at h01 h12 h02
  rcases hdom 0 with h0 | h0 <;> rcases hdom 1 with h1 | h1 <;> rcases hdom 2 with h2 | h2
  · simp [h0, h1, h2]
  · simp [h0, h1, h2]
  · simp [h0, h1, h2]
  · exact absurd ⟨h1, h2⟩ h12
  · simp [h0, h1, h2]
  · exact absurd ⟨h0, h2⟩ h02
  · exact absurd ⟨h0, h1⟩ h01
  · exact absurd ⟨h0, h1⟩ h01

/-- Every point `(z, h) ∈ CSP(k3IndSetCSP 𝕜)` satisfies `∑ v, h v ≤ 1`. -/
theorem k3IndSetCSP_cspPolytope_sum_le_one {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {p : (Fin 3 → 𝕜) × (Fin 3 → 𝕜)}
    (hp : p ∈ cspPolytope (k3IndSetCSP 𝕜)) :
    ∑ v : Fin 3, p.2 v ≤ 1 := by
  refine (convexHull_min (s := extFeasibleAssigns (k3IndSetCSP 𝕜))
    (t := {q | ∑ v : Fin 3, q.2 v ≤ 1}) ?_ ?_) hp
  · rintro q ⟨z, hz, rfl⟩; exact k3IndSetCSP_sum_le_one hz
  · intro x hx y hy a b ha hb hab
    change ∑ v : Fin 3, (a * x.2 v + b * y.2 v) ≤ 1
    rw [Finset.sum_add_distrib]
    have h1 : ∑ v : Fin 3, a * x.2 v = a * ∑ v : Fin 3, x.2 v := (Finset.mul_sum _ _ _).symm
    have h2 : ∑ v : Fin 3, b * y.2 v = b * ∑ v : Fin 3, y.2 v := (Finset.mul_sum _ _ _).symm
    rw [h1, h2]
    have hx' : ∑ v : Fin 3, x.2 v ≤ 1 := hx
    have hy' : ∑ v : Fin 3, y.2 v ≤ 1 := hy
    nlinarith

/-- Construct a configuration on `{u, w} ⊆ Fin 3` with prescribed values `a, b`. -/
def k3PairCfg {𝕜 : Type*} (u w : Fin 3) (a b : 𝕜) : Fin 3 → Option 𝕜 :=
  fun x => if x = u then some a else if x = w then some b else none

/-- **Basic LP `K_3` Integrality Gap `3/2 > 1` (`NC5`, Sec. 2.1):**
The fractional point `k3HalfBasicPoint 𝕜` lies in `basicPolytope (k3IndSetCSP 𝕜)` with
objective `3/2`, whereas every point of `CSP(k3IndSetCSP 𝕜)` satisfies `∑ v, h_v ≤ 1`. -/
theorem kk15_nc5_k3_basicLP_gap (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    k3HalfBasicPoint 𝕜 ∈ basicPolytope (k3IndSetCSP 𝕜) ∧
    (∑ v : Fin 3, (proj1 (k3IndSetCSP 𝕜) (k3HalfBasicPoint 𝕜)).2 v) = (3 : 𝕜) / 2 ∧
    (∀ p ∈ cspPolytope (k3IndSetCSP 𝕜), ∑ v : Fin 3, p.2 v ≤ 1) ∧
    proj1 (k3IndSetCSP 𝕜) (k3HalfBasicPoint 𝕜) ∉ cspPolytope (k3IndSetCSP 𝕜) := by
  have h0ne1 : (0 : 𝕜) ≠ 1 := zero_ne_one
  have hhalf0 : (0 : 𝕜) ≤ (1 : 𝕜) / 2 := by positivity
  have hhalf1 : (1 : 𝕜) / 2 ≤ 1 := by linarith [zero_lt_one (α := 𝕜)]
  have hpair_configs : ∀ (e : Fin 3),
      let p := k3EdgePair e
      p.1 ≠ p.2 ∧
      configs (k3IndSetCSP 𝕜) {p.1, p.2} =
        {k3PairCfg p.1 p.2 (0 : 𝕜) 0, k3PairCfg p.1 p.2 (1 : 𝕜) 0,
         k3PairCfg p.1 p.2 (0 : 𝕜) 1} ∧
      k3PairCfg p.1 p.2 (0 : 𝕜) 0 ≠ k3PairCfg p.1 p.2 (1 : 𝕜) 0 ∧
      k3PairCfg p.1 p.2 (0 : 𝕜) 0 ≠ k3PairCfg p.1 p.2 (0 : 𝕜) 1 ∧
      k3PairCfg p.1 p.2 (1 : 𝕜) 0 ≠ k3PairCfg p.1 p.2 (0 : 𝕜) 1 := by
    intro e
    have hpne : (k3EdgePair e).1 ≠ (k3EdgePair e).2 := by fin_cases e <;> decide
    refine ⟨hpne, ?_, ?_, ?_, ?_⟩
    · ext K; rw [mem_configs]
      constructor
      · rintro ⟨hdom, hnone, hhard⟩
        obtain ⟨a, ha, hKa⟩ := hdom (k3EdgePair e).1 (Finset.mem_insert_self _ _)
        obtain ⟨b, hb, hKb⟩ :=
          hdom (k3EdgePair e).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have ha' : a = 0 ∨ a = 1 := by simpa [k3IndSetCSP] using ha
        have hb' : b = 0 ∨ b = 1 := by simpa [k3IndSetCSP] using hb
        have hnot11 : ¬(a = 1 ∧ b = 1) := by
          have he := hhard e Finset.Subset.rfl
          simp only [k3IndSetCSP, Constraint.satCfg, restrictCfg, Finset.mem_insert,
            Finset.mem_singleton, true_or, or_true, ↓reduceIte, hKa, hKb, Option.some.injEq] at he
          exact he
        have hKeq : K = k3PairCfg (k3EdgePair e).1 (k3EdgePair e).2 a b := by
          funext x; unfold k3PairCfg
          by_cases hx1 : x = (k3EdgePair e).1
          · subst hx1; simp [hKa]
          · by_cases hx2 : x = (k3EdgePair e).2
            · subst hx2; simp [hpne.symm, hKb]
            · have hx_not : x ∉ ({(k3EdgePair e).1, (k3EdgePair e).2} : Finset (Fin 3)) := by
                simp [hx1, hx2]
              simp [hx1, hx2, hnone x hx_not]
        rw [hKeq]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
        · exact absurd ⟨rfl, rfl⟩ hnot11
      · intro hK
        simp only [Finset.mem_insert, Finset.mem_singleton] at hK
        have hcheck : ∀ a b : 𝕜, (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → ¬(a = 1 ∧ b = 1) →
            (∀ v ∈ ({(k3EdgePair e).1, (k3EdgePair e).2} : Finset (Fin 3)),
              ∃ α ∈ (k3IndSetCSP 𝕜).dom v,
                k3PairCfg (k3EdgePair e).1 (k3EdgePair e).2 a b v = some α) ∧
            (∀ v, v ∉ ({(k3EdgePair e).1, (k3EdgePair e).2} : Finset (Fin 3)) →
              k3PairCfg (k3EdgePair e).1 (k3EdgePair e).2 a b v = none) ∧
            (∀ j : Fin 3, ((k3IndSetCSP 𝕜).hard j).scope ⊆
                {(k3EdgePair e).1, (k3EdgePair e).2} →
              ((k3IndSetCSP 𝕜).hard j).satCfg
                (k3PairCfg (k3EdgePair e).1 (k3EdgePair e).2 a b)) := by
          intro a b ha hb hnot11
          refine ⟨fun v hv => ?_, fun v hv => ?_, fun j hj => ?_⟩
          · rcases Finset.mem_insert.mp hv with rfl | hv2
            · exact ⟨a, by simpa [k3IndSetCSP] using ha, by simp [k3PairCfg]⟩
            · rw [Finset.mem_singleton.mp hv2]
              exact ⟨b, by simpa [k3IndSetCSP] using hb, by simp [k3PairCfg, hpne.symm]⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
            simp [k3PairCfg, hv.1, hv.2]
          · have hje : j = e := by
              fin_cases e <;> fin_cases j <;> simp_all [k3IndSetCSP, k3EdgePair, Finset.subset_iff]
            subst hje
            simpa [k3IndSetCSP, Constraint.satCfg, restrictCfg, k3PairCfg, hpne.symm] using hnot11
        rcases hK with hK | hK | hK <;> rw [hK]
        · exact hcheck 0 0 (Or.inl rfl) (Or.inl rfl) (fun h => h0ne1 h.1)
        · exact hcheck 1 0 (Or.inr rfl) (Or.inl rfl) (fun h => h0ne1 h.2)
        · exact hcheck 0 1 (Or.inl rfl) (Or.inr rfl) (fun h => h0ne1 h.1)
    · intro h; have := congrFun h (k3EdgePair e).1; simp [k3PairCfg] at this
    · intro h; have := congrFun h (k3EdgePair e).2; simp [k3PairCfg, hpne.symm] at this
    · intro h; have := congrFun h (k3EdgePair e).1; simp [k3PairCfg] at this
  have hsing_configs : ∀ (v : Fin 3),
      configs (k3IndSetCSP 𝕜) {v} =
        {fun x => if x = v then some (0 : 𝕜) else none,
         fun x => if x = v then some (1 : 𝕜) else none} ∧
      (fun x : Fin 3 => if x = v then some (0 : 𝕜) else none) ≠
        (fun x => if x = v then some 1 else none) := by
    intro v
    refine ⟨?_, fun h => by have := congrFun h v; simp at this⟩
    ext K; rw [mem_configs]
    constructor
    · rintro ⟨hdom, hnone, _⟩
      obtain ⟨a, ha, hKa⟩ := hdom v (Finset.mem_singleton_self v)
      have ha' : a = 0 ∨ a = 1 := by simpa [k3IndSetCSP] using ha
      have hKeq : K = fun x => if x = v then some a else none := by
        funext x; by_cases hx : x = v
        · subst hx; simp [hKa]
        · have hx_not : x ∉ ({v} : Finset (Fin 3)) := by simp [hx]
          simp [hx, hnone x hx_not]
      rw [hKeq]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases ha' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      have hsub_false : ∀ j : Fin 3, ¬(((k3IndSetCSP 𝕜).hard j).scope ⊆ {v}) := fun j hsub => by
        have h1 := Finset.mem_singleton.mp (hsub (Finset.mem_insert_self _ _))
        have h2 := Finset.mem_singleton.mp
          (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        have hne : (k3EdgePair j).1 ≠ (k3EdgePair j).2 := by fin_cases j <;> decide
        exact hne (h1.trans h2.symm)
      rcases hK with hK | hK <;> rw [hK]
      · refine ⟨fun u hu => ⟨0, by simp, by simp [Finset.mem_singleton.mp hu]⟩,
          fun u hu => by simp [Finset.mem_singleton.not.mp hu],
          fun j hj => absurd hj (hsub_false j)⟩
      · refine ⟨fun u hu => ⟨1, by simp, by simp [Finset.mem_singleton.mp hu]⟩,
          fun u hu => by simp [Finset.mem_singleton.not.mp hu],
          fun j hj => absurd hj (hsub_false j)⟩
  have hmem : k3HalfBasicPoint 𝕜 ∈ basicPolytope (k3IndSetCSP 𝕜) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      have hcard : Fintype.card {α : 𝕜 // α ∈ (k3IndSetCSP 𝕜).dom v} = 2 := by
        rw [Fintype.card_coe]; exact Finset.card_pair h0ne1
      simp only [basicY, k3HalfBasicPoint, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      norm_num
    · intro e
      obtain ⟨hpne, hcfg, h01, h02, h12⟩ := hpair_configs e
      simp only [basicGH, k3HalfBasicPoint]
      rw [Finset.sum_coe_sort (configs (k3IndSetCSP 𝕜) ((k3IndSetCSP 𝕜).hard e).scope)
        (fun K => if K (k3EdgePair e).1 = some 0 ∧ K (k3EdgePair e).2 = some 0
                  then (0 : 𝕜) else 1 / 2)]
      change ∑ K ∈ configs (k3IndSetCSP 𝕜) {(k3EdgePair e).1, (k3EdgePair e).2}, _ = 1
      have hnotmem : k3PairCfg (k3EdgePair e).1 (k3EdgePair e).2 0 0 ∉
          ({k3PairCfg (k3EdgePair e).1 (k3EdgePair e).2 1 0,
            k3PairCfg (k3EdgePair e).1 (k3EdgePair e).2 0 1} : Finset (Fin 3 → Option 𝕜)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩
      rw [hcfg, Finset.sum_insert hnotmem, Finset.sum_pair h12]
      simp [k3PairCfg, hpne.symm]; norm_num
    · intro v
      obtain ⟨hcfg, h01⟩ := hsing_configs v
      have hcard : Fintype.card {K // K ∈ configs (k3IndSetCSP 𝕜) ((k3IndSetCSP 𝕜).soft v).scope} = 2 := by
        rw [Fintype.card_coe]; change (configs (k3IndSetCSP 𝕜) {v}).card = 2
        rw [hcfg, Finset.card_pair h01]
      simp only [basicGS, k3HalfBasicPoint, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      norm_num
    · intro e v hv i
      obtain ⟨hpne, hcfg, _, _, _⟩ := hpair_configs e
      change (∑ K ∈ Finset.univ.filter (fun K : {K // K ∈ configs (k3IndSetCSP 𝕜)
        {(k3EdgePair e).1, (k3EdgePair e).2}} => K.1 v = some i.1),
          (if K.1 (k3EdgePair e).1 = some 0 ∧ K.1 (k3EdgePair e).2 = some 0
           then (0 : 𝕜) else 1 / 2)) = 1 / 2
      rw [sum_filter_subtype_eq (configs (k3IndSetCSP 𝕜) {(k3EdgePair e).1, (k3EdgePair e).2})
        (fun K => K v = some i.1)
        (fun K => if K (k3EdgePair e).1 = some 0 ∧ K (k3EdgePair e).2 = some 0
                  then (0 : 𝕜) else 1 / 2),
        hcfg, Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      have hv_cases : v = (k3EdgePair e).1 ∨ v = (k3EdgePair e).2 := by
        simpa [k3IndSetCSP, Finset.mem_insert, Finset.mem_singleton] using hv
      have hi_cases : i.1 = 0 ∨ i.1 = 1 := by
        have hi := i.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
      rcases hv_cases with rfl | rfl <;> rcases hi_cases with hi | hi <;>
        simp [k3PairCfg, hpne.symm, hi, h0ne1, h0ne1.symm]
    · intro v u hu i
      obtain ⟨hcfg, _⟩ := hsing_configs v
      have huv : u = v := Finset.mem_singleton.mp hu
      subst huv
      change (∑ K ∈ Finset.univ.filter (fun K : {K // K ∈ configs (k3IndSetCSP 𝕜) {u}} =>
        K.1 u = some i.1), (1 : 𝕜) / 2) = 1 / 2
      rw [sum_filter_subtype_eq (configs (k3IndSetCSP 𝕜) {u}) (fun K => K u = some i.1)
        (fun _ => (1 : 𝕜) / 2), hcfg, Finset.filter_insert, Finset.filter_singleton]
      have hi_cases : i.1 = 0 ∨ i.1 = 1 := by
        have hi := i.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; exact hi
      rcases hi_cases with hi | hi <;> simp [hi, h0ne1, h0ne1.symm]
    · intro idx; rcases idx with _ | ⟨e, K⟩ | _
      · exact ⟨hhalf0, hhalf1⟩
      · simp only [k3HalfBasicPoint]; split_ifs
        · exact ⟨le_rfl, zero_le_one⟩
        · exact ⟨hhalf0, hhalf1⟩
      · exact ⟨hhalf0, hhalf1⟩
  have hobj_v : ∀ v : Fin 3, (proj1 (k3IndSetCSP 𝕜) (k3HalfBasicPoint 𝕜)).2 v = (1 : 𝕜) / 2 := by
    intro v; obtain ⟨hcfg, _⟩ := hsing_configs v
    let : DecidablePred fun K : Fin 3 → Option 𝕜 =>
      ((k3IndSetCSP 𝕜).soft v).satCfg K := Classical.decPred _
    change (∑ K ∈ Finset.univ.filter (fun K : {K // K ∈ configs (k3IndSetCSP 𝕜) {v}} =>
      ((k3IndSetCSP 𝕜).soft v).satCfg K.1), (1 : 𝕜) / 2) = 1 / 2
    rw [sum_filter_subtype_eq (configs (k3IndSetCSP 𝕜) {v})
      (fun K => ((k3IndSetCSP 𝕜).soft v).satCfg K) (fun _ => (1 : 𝕜) / 2),
      hcfg, Finset.filter_insert, Finset.filter_singleton]
    simp [k3IndSetCSP, Constraint.satCfg, restrictCfg]
  have hobj : ∑ v : Fin 3, (proj1 (k3IndSetCSP 𝕜) (k3HalfBasicPoint 𝕜)).2 v = (3 : 𝕜) / 2 := by
    rw [Fin.sum_univ_three, hobj_v 0, hobj_v 1, hobj_v 2]; ring
  refine ⟨hmem, hobj, fun p hp => k3IndSetCSP_cspPolytope_sum_le_one hp, fun hcontra => ?_⟩
  have hle := k3IndSetCSP_cspPolytope_sum_le_one hcontra
  rw [hobj] at hle
  linarith [zero_lt_one (α := 𝕜)]

end CSPAndBasicLP

end PNP.KK15NiceTreeDecompAndCSPCore
