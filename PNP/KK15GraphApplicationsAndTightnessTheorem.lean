/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KK15TreewidthLPIntegralityCore
import PNP.PY84PolytopeFacetsAndCriticalityCore

/-!
# Graph Applications, `PY84` Independent-Set Bridge, and `D^{τ+1}` Tightness (`KK15` Sec. 3)

This module formalizes Section 3 and the tightness/errata witnesses of Petr Kolman and Martin
Koutecký, *"Extended Formulation for CSP that is Compact for Instances of Bounded Treewidth"*,
*The Electronic Journal of Combinatorics* **22**(4):P4.30 (2015), `doi:10.37236/5474`,
`arXiv:1502.05361`.

## Contents

1. **Graph-to-CSP Helpers & Self-Contained Chromatic Bound `χ(G) ≤ τ + 1` (`Section 1`):**
   Finite numeric domains `finDom 𝕜 q`, canonical undirected edge enumeration `graphEdges`/`edgeAt`,
   binary and unary constraint builders `pairConstraint`/`unaryConstraint`, subgraph lifting
   `TreeDecomp.ofSubgraph`, and a self-contained leaf-peeling proof of
   `exists_proper_coloring_of_treeDecomp` (`χ(G) ≤ τ + 1`).
2. **All Eight Section 3 Graph Applications (`Section 2`):**
   - `Coloring` / Chromatic Number (`q`-coloring EF of size `≤ n · q^{τ+1}`, nonemptiness at
     `q = τ + 1`, plus the `K_3` 2-coloring empty-polytope witness `F(Q) = ∅`),
   - `List-H-Coloring` / List Homomorphism (`≤ n · L_max^{τ+1}`) with explicit special-case
     corollaries for `List Coloring`, `Precoloring Extension`, and `H-Coloring`,
   - `Unique Games` (`≤ n · t^{τ+1}` via `projId`, exact satisfied-edge objective),
   - Repaired `Min Multiway Cut` (`[KK15-E3]` with unary terminal hard constraints
     `H_{s_i} = {(i)}`, `≤ n · t^{τ+1}`) together with `kk15_nc6_multiwayCut_published_bug_refuted`
     refuting the published `H = ∅` encoding on `K_2` (`0` cut vs true `1`),
   - `Max Cut` & `Edge Bipartization` (`≤ n · 2^{τ+1}` onto the exact Cut Polytope, with the
     parametric dual identity `cut + uncut = |E(G)|`),
   - `Min Vertex Cover` (`≤ n · 2^{τ+1}` onto the Vertex Cover Polytope),
   - `Max Independent Set` (`≤ n · 2^{τ+1}`) bridged directly over `ℚ` to
     `PNP.PY84DPFacets.indSetVerts G` (exact vertex-set equality, `IsFullDim`, lifted
     Chvátal–Padberg clique inequalities `isValidIneq_clique`, and facet characterization
     `isFacet_cliqueIneq_iff_isMaximalClique`),
   - `Odd Cycle Transversal` (`≤ n · 3^{τ+1}` via the linear projection `projOCT` onto `y_v^2`).
3. **Exact `D^{τ+1}` Lower Bound & Refutation of `O(D^τ n)` on `K_2` (`Section 3`, `[KK15-E2]`):**
   Universal lower bound `D^2 ≤ |EdgeVarIdx|` and `D^2 ≤ |NiceVarIdx|` on `K_2` (`τ = 1, n = 2`)
   for every tree decomposition and nice tree decomposition, concrete `D = 6` witness
   (`36 > 24 = 2 · 6^1 · 2`), and universal refutation of `O(D^τ n)` across all constants `C`.
-/

set_option autoImplicit false

namespace PNP.KK15GraphApplicationsAndTightnessTheorem

open scoped BigOperators
open PNP.KK15NiceTreeDecompAndCSPCore
open PNP.KK15TreewidthLPIntegralityCore
open PNP.RationalPolyhedronBitSizeCore
open PNP.PY84DPClassAndReductionCore
open PNP.PY84DPFacets

/-! ## Section 1: Graph-to-CSP Helpers and Self-Contained `χ(G) ≤ τ + 1` Bound -/

section GraphHelpers

/-- Canonical `q`-element numeric domain `{0, 1, ..., q - 1} ⊆ 𝕜`. -/
def finDom (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (q : ℕ) : Finset 𝕜 :=
  Finset.univ.image fun i : Fin q => (i.val : 𝕜)

/-- Casts from `Fin q` into a linearly ordered field are injective. -/
theorem finVal_cast_inj {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {q : ℕ}
    {i j : Fin q} (h : (i.val : 𝕜) = (j.val : 𝕜)) : i = j :=
  Fin.ext (Nat.cast_injective h)

/-- Membership characterization for `finDom 𝕜 q`. -/
theorem mem_finDom_iff {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {q : ℕ}
    (x : 𝕜) : x ∈ finDom 𝕜 q ↔ ∃ i : Fin q, x = (i.val : 𝕜) := by
  simp only [finDom, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩

/-- Every `(i.val : 𝕜)` belongs to `finDom 𝕜 q`. -/
theorem natCast_mem_finDom {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {q : ℕ}
    (i : Fin q) : (i.val : 𝕜) ∈ finDom 𝕜 q :=
  (mem_finDom_iff _).mpr ⟨i, rfl⟩

/-- Exact cardinality `|finDom 𝕜 q| = q`. -/
@[simp] theorem card_finDom (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (q : ℕ) :
    (finDom 𝕜 q).card = q := by
  unfold finDom
  rw [Finset.card_image_of_injective _ (fun _ _ h => finVal_cast_inj h), Finset.card_fin]

/-- Exact cardinality of `{0, 1} ⊆ 𝕜` is `2`. -/
theorem card_pair_zero_one (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    ({(0 : 𝕜), 1} : Finset 𝕜).card = 2 :=
  Finset.card_pair zero_ne_one

/-- Exact cardinality of `{0, 1, 2} ⊆ 𝕜` is `3`. -/
theorem card_triple_zero_one_two (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    ({(0 : 𝕜), 1, 2} : Finset 𝕜).card = 3 := by
  have h01 : (0 : 𝕜) ≠ 1 := zero_ne_one
  have h02 : (0 : 𝕜) ≠ 2 := by norm_num
  have h12 : (1 : 𝕜) ≠ 2 := by norm_num
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]

/-- Canonical ordered set of undirected edges `{(u, v) | u < v ∧ G.Adj u v}` of `G`. -/
def graphEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

/-- Canonical bijection `Fin (graphEdges G).card ≃ {p // p ∈ graphEdges G}`. -/
noncomputable def graphEdgeEquiv {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin (graphEdges G).card ≃ {p // p ∈ graphEdges G} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe (graphEdges G))).symm

/-- The `e`-th undirected edge `(u, v)` (`u < v`) of `G`. -/
noncomputable def edgeAt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin (graphEdges G).card) : Fin n × Fin n :=
  (graphEdgeEquiv G e).1

/-- Endpoints of `edgeAt G e` satisfy `(edgeAt G e).1 < (edgeAt G e).2`. -/
theorem edgeAt_lt {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin (graphEdges G).card) : (edgeAt G e).1 < (edgeAt G e).2 :=
  (Finset.mem_filter.mp (graphEdgeEquiv G e).2).2.1

/-- Endpoints of `edgeAt G e` are distinct. -/
theorem edgeAt_ne {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin (graphEdges G).card) : (edgeAt G e).1 ≠ (edgeAt G e).2 :=
  ne_of_lt (edgeAt_lt G e)

/-- Endpoints of `edgeAt G e` are adjacent in `G`. -/
theorem edgeAt_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Fin (graphEdges G).card) : G.Adj (edgeAt G e).1 (edgeAt G e).2 :=
  (Finset.mem_filter.mp (graphEdgeEquiv G e).2).2.2

/-- `edgeAt G` is injective on edge indices. -/
theorem edgeAt_injective {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Function.Injective (edgeAt G) := fun _ _ h =>
  (graphEdgeEquiv G).injective (Subtype.ext h)

/-- Every ordered edge `(u, v)` with `u < v` and `G.Adj u v` appears at a unique index `e`. -/
theorem exists_edgeAt_of_lt_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (hlt : u < v) (hadj : G.Adj u v) :
    ∃ e : Fin (graphEdges G).card, edgeAt G e = (u, v) := by
  have hmem : (u, v) ∈ graphEdges G :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj⟩
  refine ⟨(graphEdgeEquiv G).symm ⟨(u, v), hmem⟩, ?_⟩
  unfold edgeAt
  simp only [Equiv.apply_symm_apply]

/-- Every adjacent pair `(u, v)` in `G` appears in `edgeAt G` in one of its two orientations. -/
theorem exists_edgeAt_of_adj {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (hadj : G.Adj u v) :
    ∃ e : Fin (graphEdges G).card, edgeAt G e = (u, v) ∨ edgeAt G e = (v, u) := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · obtain ⟨e, he⟩ := exists_edgeAt_of_lt_adj G hlt hadj
    exact ⟨e, Or.inl he⟩
  · exact absurd rfl (G.ne_of_adj hadj)
  · obtain ⟨e, he⟩ := exists_edgeAt_of_lt_adj G hgt hadj.symm
    exact ⟨e, Or.inr he⟩

/-- Binary constraint on `{u, v}` accepting `K` iff `K u = some a`, `K v = some b`, and `R a b`. -/
def pairConstraint {𝕜 : Type*} {n : ℕ} (u v : Fin n) (R : 𝕜 → 𝕜 → Prop) : Constraint 𝕜 n where
  scope := {u, v}
  accepts K := ∃ a b : 𝕜, K u = some a ∧ K v = some b ∧ R a b

/-- Unary constraint on `{v}` accepting `K` iff `K v = some a` and `P a`. -/
def unaryConstraint {𝕜 : Type*} {n : ℕ} (v : Fin n) (P : 𝕜 → Prop) : Constraint 𝕜 n where
  scope := {v}
  accepts K := ∃ a : 𝕜, K v = some a ∧ P a

/-- Satisfaction of a binary `pairConstraint u v R` by total assignment `z`. -/
@[simp] theorem pairConstraint_satAssign {𝕜 : Type*} {n : ℕ} (u v : Fin n) (R : 𝕜 → 𝕜 → Prop)
    (z : Fin n → 𝕜) :
    (pairConstraint u v R).satAssign z ↔ R (z u) (z v) := by
  simp [Constraint.satAssign, Constraint.satCfg, pairConstraint, assignToCfg, restrictCfg]

/-- Satisfaction of a unary `unaryConstraint v P` by total assignment `z`. -/
@[simp] theorem unaryConstraint_satAssign {𝕜 : Type*} {n : ℕ} (v : Fin n) (P : 𝕜 → Prop)
    (z : Fin n → 𝕜) :
    (unaryConstraint v P).satAssign z ↔ P (z v) := by
  simp [Constraint.satAssign, Constraint.satCfg, unaryConstraint, assignToCfg, restrictCfg]

/-- Helper: two distinct vertices in `{u, v}` where `G.Adj u v` are adjacent in `G`. -/
theorem adj_of_mem_pair_scope {n : ℕ} {G : SimpleGraph (Fin n)} {u v x y : Fin n}
    (huv : G.Adj u v) (hxy : x ≠ y)
    (hx : x ∈ ({u, v} : Finset (Fin n))) (hy : y ∈ ({u, v} : Finset (Fin n))) :
    G.Adj x y := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact huv
  · exact huv.symm
  · exact absurd rfl hxy

/-- Helper: a singleton scope `{w}` contains no pair of distinct vertices. -/
theorem not_mem_unary_scope_ne {n : ℕ} {w x y : Fin n} (hxy : x ≠ y)
    (hx : x ∈ ({w} : Finset (Fin n))) (hy : y ∈ ({w} : Finset (Fin n))) : False := by
  simp only [Finset.mem_singleton] at hx hy
  exact hxy (hx.trans hy.symm)

/-- General equality criterion `Q.constraintGraph = G` from scope containment and coverage. -/
theorem constraintGraph_eq_of_scopes {𝕜 : Type*} {n : ℕ} (G : SimpleGraph (Fin n))
    (dom : Fin n → Finset 𝕜)
    (numHard : ℕ) (hard : Fin numHard → Constraint 𝕜 n)
    (numSoft : ℕ) (soft : Fin numSoft → Constraint 𝕜 n)
    (hH_sub : ∀ j x y, x ≠ y → x ∈ (hard j).scope → y ∈ (hard j).scope → G.Adj x y)
    (hS_sub : ∀ j x y, x ≠ y → x ∈ (soft j).scope → y ∈ (soft j).scope → G.Adj x y)
    (hcov : ∀ x y, G.Adj x y →
      (∃ j, x ∈ (hard j).scope ∧ y ∈ (hard j).scope) ∨
      (∃ j, x ∈ (soft j).scope ∧ y ∈ (soft j).scope)) :
    (CSPInstance.mk n dom numHard hard numSoft soft).constraintGraph = G := by
  ext x y
  constructor
  · rintro ⟨hxy, ⟨j, hx, hy⟩ | ⟨j, hx, hy⟩⟩
    · exact hH_sub j x y hxy hx hy
    · exact hS_sub j x y hxy hx hy
  · intro hadj
    exact ⟨hadj.ne, hcov x y hadj⟩

/-- Constant-domain `maxDomSize` equals `D.card` when `0 < n`. -/
theorem maxDomSize_const {𝕜 : Type*} {n : ℕ} (hn : 0 < n) (D : Finset 𝕜)
    (numHard : ℕ) (hard : Fin numHard → Constraint 𝕜 n)
    (numSoft : ℕ) (soft : Fin numSoft → Constraint 𝕜 n) :
    (CSPInstance.mk n (fun _ => D) numHard hard numSoft soft).maxDomSize = D.card := by
  unfold CSPInstance.maxDomSize
  apply le_antisymm
  · exact Finset.sup_le fun _ _ => le_rfl
  · exact Finset.le_sup (f := fun _ : Fin n => D.card) (Finset.mem_univ ⟨0, hn⟩)

/-- Constant-domain `maxDomSize` is always at most `D.card`. -/
theorem maxDomSize_const_le {𝕜 : Type*} {n : ℕ} (D : Finset 𝕜)
    (numHard : ℕ) (hard : Fin numHard → Constraint 𝕜 n)
    (numSoft : ℕ) (soft : Fin numSoft → Constraint 𝕜 n) :
    (CSPInstance.mk n (fun _ => D) numHard hard numSoft soft).maxDomSize ≤ D.card :=
  Finset.sup_le fun _ _ => le_rfl

/-- Transfer a tree decomposition `T` of `G` to any subgraph `H ≤ G` with identical bags, tree,
and width (definitionally cast-free). -/
def treeDecompOfSubgraph {V : Type} {H G : SimpleGraph V} (hle : H ≤ G)
    (T : TreeDecomp G) : TreeDecomp H where
  numNodes := T.numNodes
  tree := T.tree
  isTree := T.isTree
  bag := T.bag
  cover_vert := T.cover_vert
  cover_edge := fun u v huv => T.cover_edge u v (hle huv)
  running_inter := T.running_inter

/-- `treeDecompOfSubgraph` preserves `width` definitionally. -/
@[simp] theorem treeDecompOfSubgraph_width {V : Type} {H G : SimpleGraph V} (hle : H ≤ G)
    (T : TreeDecomp G) : (treeDecompOfSubgraph hle T).width = T.width := rfl

/-- Evaluating the soft-constraint indicator coordinate of `extAssign Q z` with a decidable
predicate equivalent to `(Q.soft j).satAssign z`. -/
theorem extAssign_snd_eq_ite {𝕜 : Type*} [Zero 𝕜] [One 𝕜] (Q : CSPInstance 𝕜) (z : Fin Q.n → 𝕜)
    (j : Fin Q.numSoft) (p : Prop) [Decidable p] (hp : (Q.soft j).satAssign z ↔ p) :
    (extAssign Q z).2 j = if p then 1 else 0 := by
  unfold extAssign
  dsimp only
  by_cases h : p
  · have hsat : (Q.soft j).satAssign z := hp.mpr h
    simp [h, hsat]
  · have hnsat : ¬(Q.soft j).satAssign z := fun hs => h (hp.mp hs)
    simp [h, hnsat]

/-- A proper `q`-coloring of `G : SimpleGraph V`. -/
def IsProperColoring {V : Type*} (G : SimpleGraph V) (q : ℕ) (c : V → Fin q) : Prop :=
  ∀ u v : V, G.Adj u v → c u ≠ c v

/-- Existence of an injective map from a finite set `N` into a finite set `A` with `N.card ≤ A.card`. -/
theorem exists_inj_of_card_le {α β : Type*} [DecidableEq α] [DecidableEq β]
    {N : Finset α} {A : Finset β} (hcard : N.card ≤ A.card) :
    ∃ φ : {x // x ∈ N} → {y // y ∈ A}, Function.Injective φ := by
  let eN : {x // x ∈ N} ≃ Fin N.card := Fintype.equivFinOfCardEq (Fintype.card_coe N)
  let eA : {y // y ∈ A} ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  refine ⟨fun x => eA.symm (Fin.castLE hcard (eN x)), ?_⟩
  intro x1 x2 h
  have h1 := eA.symm.injective h
  exact eN.injective (Fin.castLE_injective hcard h1)

/-- Leaf-peeling induction for the `0`-BB chromatic-number upper bound `χ(G) ≤ τ + 1`. -/
theorem exists_proper_coloring_aux {V : Type} [DecidableEq V] (G : SimpleGraph V) (τ : ℕ) :
    ∀ (m : ℕ) (t : SimpleGraph (Fin m)) (_ : t.IsTree) (bag : Fin m → Finset V),
      HasRunningInter t bag →
      (∀ a : Fin m, (bag a).card ≤ τ + 1) →
      (∀ u ∈ Finset.univ.biUnion bag, ∀ v ∈ Finset.univ.biUnion bag, G.Adj u v →
        ∃ a : Fin m, u ∈ bag a ∧ v ∈ bag a) →
      ∃ c : V → Fin (τ + 1),
        ∀ u ∈ Finset.univ.biUnion bag, ∀ v ∈ Finset.univ.biUnion bag, G.Adj u v → c u ≠ c v
  | 0, _, ht, _, _, _, _ => Fin.elim0 ht.connected.nonempty.some
  | 1, _, _, bag, _, hcard, _ => by
    have hle : (bag 0).card ≤ (Finset.univ : Finset (Fin (τ + 1))).card := by
      simpa [Fintype.card_fin] using hcard 0
    obtain ⟨φ, hφ⟩ := exists_inj_of_card_le hle
    refine ⟨fun x => if hx : x ∈ bag 0 then (φ ⟨x, hx⟩).1 else ⟨0, Nat.succ_pos τ⟩, ?_⟩
    intro u hu v hv huv
    have hu0 : u ∈ bag 0 := by
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hu
      rwa [Subsingleton.elim a 0] at ha
    have hv0 : v ∈ bag 0 := by
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hv
      rwa [Subsingleton.elim a 0] at ha
    simp only [hu0, hv0, ↓reduceDIte]
    intro heq
    exact huv.ne (congrArg Subtype.val (hφ (Subtype.ext heq)))
  | k + 2, t, ht, bag, hri, hcard, hedge => by
    obtain ⟨l, p, hlp, huniq⟩ := isTree_exists_leaf ht
    have ht' : (deleteLeafGraph t l).IsTree := deleteLeafGraph_isTree ht hlp huniq
    let bag' : Fin (k + 1) → Finset V := fun a => bag (l.succAbove a)
    have hri' : HasRunningInter (deleteLeafGraph t l) bag' := hasRunningInter_deleteLeaf hri l
    set S' : Finset V := Finset.univ.biUnion bag'
    have hmem_p_of_l_S' : ∀ w : V, w ∈ bag l → w ∈ S' → w ∈ bag p := by
      intro w hwl hwS'
      obtain ⟨a', _, hwa'⟩ := Finset.mem_biUnion.mp hwS'
      obtain ⟨q, hq⟩ := ht.connected.exists_isPath l (l.succAbove a')
      exact hri l (l.succAbove a') p ⟨q, hq⟩
        (mem_support_of_leaf_path huniq (Fin.succAbove_ne l a') ⟨q, hq⟩) w hwl hwa'
    have hedge' : ∀ u ∈ S', ∀ v ∈ S', G.Adj u v → ∃ a' : Fin (k + 1), u ∈ bag' a' ∧ v ∈ bag' a' := by
      intro u huS' v hvS' huv
      have huS : u ∈ Finset.univ.biUnion bag := by
        obtain ⟨a', _, ha'⟩ := Finset.mem_biUnion.mp huS'
        exact Finset.mem_biUnion.mpr ⟨l.succAbove a', Finset.mem_univ _, ha'⟩
      have hvS : v ∈ Finset.univ.biUnion bag := by
        obtain ⟨a', _, ha'⟩ := Finset.mem_biUnion.mp hvS'
        exact Finset.mem_biUnion.mpr ⟨l.succAbove a', Finset.mem_univ _, ha'⟩
      obtain ⟨a, hua, hva⟩ := hedge u huS v hvS huv
      by_cases hal : a = l
      · subst a
        obtain ⟨p', hp'⟩ := Fin.exists_succAbove_eq hlp.ne.symm
        refine ⟨p', ?_, ?_⟩
        · change u ∈ bag (l.succAbove p'); rw [hp']; exact hmem_p_of_l_S' u hua huS'
        · change v ∈ bag (l.succAbove p'); rw [hp']; exact hmem_p_of_l_S' v hva hvS'
      · obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hal
        refine ⟨a', ?_, ?_⟩
        · change u ∈ bag (l.succAbove a'); rw [ha']; exact hua
        · change v ∈ bag (l.succAbove a'); rw [ha']; exact hva
    obtain ⟨c', hc'⟩ := exists_proper_coloring_aux G τ (k + 1) (deleteLeafGraph t l) ht' bag'
      hri' (fun a => hcard (l.succAbove a)) hedge'
    let K : Finset V := bag l ∩ S'
    let N : Finset V := bag l \ S'
    let avail : Finset (Fin (τ + 1)) := Finset.univ \ (K.image c')
    have hKN : K.card + N.card = (bag l).card := by
      have hpart : bag l = K ∪ N := by
        ext x; simp only [K, N, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdisj : Disjoint K N := Finset.disjoint_left.mpr fun x hxK hxN =>
        (Finset.mem_sdiff.mp hxN).2 (Finset.mem_inter.mp hxK).2
      rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
    have hcard_N_le : N.card ≤ avail.card := by
      have hsub : K.image c' ⊆ (Finset.univ : Finset (Fin (τ + 1))) := Finset.subset_univ _
      have havail : avail.card = (τ + 1) - (K.image c').card := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
      have himg : (K.image c').card ≤ K.card := Finset.card_image_le
      have hbl : (bag l).card ≤ τ + 1 := hcard l
      omega
    obtain ⟨φ, hφ⟩ := exists_inj_of_card_le hcard_N_le
    let c : V → Fin (τ + 1) := fun x => if hx : x ∈ N then (φ ⟨x, hx⟩).1 else c' x
    have hcov_part : ∀ x ∈ Finset.univ.biUnion bag, x ∈ N ∨ x ∈ S' := by
      intro x hx
      by_cases hxS' : x ∈ S'
      · exact Or.inr hxS'
      · obtain ⟨a, _, hxa⟩ := Finset.mem_biUnion.mp hx
        have hal : a = l := by
          by_contra hne
          obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hne
          exact hxS' (Finset.mem_biUnion.mpr ⟨a', Finset.mem_univ _,
            by change x ∈ bag (l.succAbove a'); rw [ha']; exact hxa⟩)
        subst hal
        exact Or.inl (Finset.mem_sdiff.mpr ⟨hxa, hxS'⟩)
    have hcross : ∀ u v, u ∈ N → v ∈ S' → G.Adj u v → c u ≠ c v := by
      intro u v huN hvS' huv
      have huS : u ∈ Finset.univ.biUnion bag :=
        Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, (Finset.mem_sdiff.mp huN).1⟩
      have hvS : v ∈ Finset.univ.biUnion bag := by
        obtain ⟨a', _, ha'⟩ := Finset.mem_biUnion.mp hvS'
        exact Finset.mem_biUnion.mpr ⟨l.succAbove a', Finset.mem_univ _, ha'⟩
      obtain ⟨a, hua, hva⟩ := hedge u huS v hvS huv
      have hal : a = l := by
        by_contra hne
        obtain ⟨a', ha'⟩ := Fin.exists_succAbove_eq hne
        exact (Finset.mem_sdiff.mp huN).2
          (Finset.mem_biUnion.mpr ⟨a', Finset.mem_univ _,
            by change u ∈ bag (l.succAbove a'); rw [ha']; exact hua⟩)
      subst hal
      have hvK : v ∈ K := Finset.mem_inter.mpr ⟨hva, hvS'⟩
      have hvNotN : v ∉ N := fun h => (Finset.mem_sdiff.mp h).2 hvS'
      have hcu : c u ∈ avail := by simp only [c, huN, ↓reduceDIte]; exact (φ ⟨u, huN⟩).2
      have hcv : c v ∈ K.image c' := by
        simp only [c, hvNotN, ↓reduceDIte]; exact Finset.mem_image_of_mem c' hvK
      intro heq
      exact (Finset.mem_sdiff.mp hcu).2 (heq ▸ hcv)
    refine ⟨c, fun u hu v hv huv => ?_⟩
    rcases hcov_part u hu with huN | huS' <;> rcases hcov_part v hv with hvN | hvS'
    · simp only [c, huN, hvN, ↓reduceDIte]
      intro heq
      exact huv.ne (congrArg Subtype.val (hφ (Subtype.ext heq)))
    · exact hcross u v huN hvS' huv
    · exact (hcross v u hvN huS' huv.symm).symm
    · have huNotN : u ∉ N := fun h => (Finset.mem_sdiff.mp h).2 huS'
      have hvNotN : v ∉ N := fun h => (Finset.mem_sdiff.mp h).2 hvS'
      simp only [c, huNotN, hvNotN, ↓reduceDIte]
      exact hc' u huS' v hvS' huv

/-- **Self-Contained Chromatic Number Bound `χ(G) ≤ τ + 1`:** Every graph admitting a width-`τ`
tree decomposition admits a proper `(τ + 1)`-coloring. -/
theorem exists_proper_coloring_of_treeDecomp {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (T : TreeDecomp G) :
    ∃ c : V → Fin (T.width + 1), IsProperColoring G (T.width + 1) c := by
  have hcov : ∀ v : V, v ∈ Finset.univ.biUnion T.bag := fun v => by
    obtain ⟨a, ha⟩ := T.cover_vert v
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ha⟩
  obtain ⟨c, hc⟩ := exists_proper_coloring_aux G T.width T.numNodes T.tree T.isTree T.bag
    T.running_inter T.hasWidth_width (fun u _ v _ huv => T.cover_edge u v huv)
  exact ⟨c, fun u v huv => hc u (hcov u) v (hcov v) huv⟩

/-- Converting a `FinGraph` (from `PNP.PY84DPClassAndReductionCore`) into a `SimpleGraph (Fin G.n)`. -/
def finGraphToSimpleGraph (G : FinGraph) : SimpleGraph (Fin G.n) where
  Adj u v := G.hasEdge u.val v.val = true
  symm := ⟨fun u v h => by rw [G.hasEdge_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [G.hasEdge_self] at h; exact Bool.noConfusion h⟩

/-- Decidability of adjacency for `finGraphToSimpleGraph G`. -/
instance instDecidableRelFinGraphToSimpleGraph (G : FinGraph) :
    DecidableRel (finGraphToSimpleGraph G).Adj :=
  fun u v => inferInstanceAs (Decidable (G.hasEdge u.val v.val = true))

end GraphHelpers

/-! ## Section 2: All Eight Section 3 Graph Applications -/

section EightGraphApplications

/-! ### Application 1: Graph Coloring / Chromatic Number -/

/-- `q`-Coloring CSP instance `Q_col(G, q)`: `D_v = {0, ..., q - 1}`, `H_e: z_u ≠ z_v`, `C = ∅`. -/
noncomputable abbrev coloringCSP (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : ℕ) : CSPInstance 𝕜 where
  n := n
  dom := fun _ => finDom 𝕜 q
  numHard := (graphEdges G).card
  hard := fun e => pairConstraint (edgeAt G e).1 (edgeAt G e).2 (· ≠ ·)
  numSoft := 0
  soft := Fin.elim0

/-- Constraint graph of `coloringCSP 𝕜 G q` equals `G`. -/
theorem coloringCSP_constraintGraph (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : ℕ) :
    (coloringCSP 𝕜 G q).constraintGraph = G :=
  constraintGraph_eq_of_scopes G _ _ _ _ _
    (fun e _ _ hxy hx hy => adj_of_mem_pair_scope (edgeAt_adj G e) hxy hx hy)
    (fun j => Fin.elim0 j)
    (fun u v huv => by
      obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
      · exact Or.inl ⟨e, by simp [pairConstraint, he]⟩
      · exact Or.inl ⟨e, by simp [pairConstraint, he]⟩)

/-- Exact maximal domain size `D = q` for `coloringCSP 𝕜 G q` when `0 < n`. -/
theorem coloringCSP_maxDomSize (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : ℕ) :
    (coloringCSP 𝕜 G q).maxDomSize = q := by
  simpa [coloringCSP] using maxDomSize_const hn (finDom 𝕜 q) _ _ _ _

/-- Feasible assignments of `coloringCSP 𝕜 G q` are precisely proper `q`-colorings of `G`. -/
theorem coloringCSP_feasible_iff {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (q : ℕ) (z : Fin n → 𝕜) :
    z ∈ feasibleAssigns (coloringCSP 𝕜 G q) ↔
      ∃ c : Fin n → Fin q, IsProperColoring G q c ∧ z = fun v => ((c v).val : 𝕜) := by
  constructor
  · rintro ⟨hdom, hhard⟩
    have hpick : ∀ v : Fin n, ∃ i : Fin q, z v = (i.val : 𝕜) :=
      fun v => (mem_finDom_iff (z v)).mp (hdom v)
    choose c hc using hpick
    refine ⟨c, fun u v huv hceq => ?_, funext hc⟩
    obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
    · have hne : z (edgeAt G e).1 ≠ z (edgeAt G e).2 := (pairConstraint_satAssign _ _ _ z).mp (hhard e)
      rw [he] at hne; exact hne (by rw [hc u, hc v, hceq])
    · have hne : z (edgeAt G e).1 ≠ z (edgeAt G e).2 := (pairConstraint_satAssign _ _ _ z).mp (hhard e)
      rw [he] at hne; exact hne (by rw [hc u, hc v, hceq])
  · rintro ⟨c, hcol, rfl⟩
    refine ⟨fun v => natCast_mem_finDom (c v), fun e => ?_⟩
    rw [pairConstraint_satAssign]
    intro heq
    exact hcol _ _ (edgeAt_adj G e) (finVal_cast_inj heq)

/-- Coloring polytope `conv{z_c | c is a proper q-coloring of G}`. -/
def coloringPolytope (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) : Set (Fin n → 𝕜) :=
  convexHull 𝕜 {z : Fin n → 𝕜 | ∃ c : Fin n → Fin q,
    IsProperColoring G q c ∧ z = fun v => ((c v).val : 𝕜)}

/-- **Application 1 (`Coloring` / Chromatic Number, `KK15` Sec. 3, `[KK15-E2]`):**
For any `n > 0`, `q ≥ 1`, and width-`τ` tree decomposition `T` of `G`, `coloringCSP 𝕜 G q` admits
an integral extended formulation of `≤ n · q^{τ+1}` variables and `≤ n + (n - 1) · q^τ` equations
projecting onto `coloringPolytope 𝕜 G q`, which is guaranteed nonempty whenever `τ + 1 ≤ q`. -/
theorem kk15_app1_coloring_ef (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (q : ℕ) (hq : 1 ≤ q) (T : TreeDecomp G) :
    let Q := coloringCSP 𝕜 G q
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      T'.IsNonRedundant ∧
      Fintype.card (EdgeVarIdx Q T') ≤ n * q ^ (T.width + 1) ∧
      numEdgeLPEqs Q T' ≤ n + (n - 1) * q ^ T.width ∧
      edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
      (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = coloringPolytope 𝕜 G q ∧
      (T.width + 1 ≤ q → (edgePolytope Q T').Nonempty) := by
  intro Q
  have hG : Q.constraintGraph = G := coloringCSP_constraintGraph 𝕜 G q
  have hD : Q.maxDomSize = q := coloringCSP_maxDomSize 𝕜 hn G q
  have hD1 : 1 ≤ Q.maxDomSize := hD.symm ▸ hq
  let T0 : TreeDecomp Q.constraintGraph := treeDecompOfSubgraph (le_of_eq hG) T
  obtain ⟨T', hw, hnr, hvars, heqs, _, hEFV⟩ := kk15_nonRedundant_edgeLP_compact_ef Q hn hD1 T0
  have hvars' : Fintype.card (EdgeVarIdx Q T') ≤ n * q ^ (T.width + 1) := by simpa [Q, hD, T0] using hvars
  have heqs' : numEdgeLPEqs Q T' ≤ n + (n - 1) * q ^ T.width := by simpa [Q, hD, T0] using heqs
  have hpoly : cspAssignPolytope Q = coloringPolytope 𝕜 G q := by
    unfold cspAssignPolytope coloringPolytope
    congr 1; ext z; exact coloringCSP_feasible_iff G q z
  refine ⟨T', hw, hnr, hvars', heqs', edgePolytope_eq_convexHull_binary Q T', hEFV.trans hpoly, ?_⟩
  intro hle
  obtain ⟨c, hc⟩ := exists_proper_coloring_of_treeDecomp T
  let c' : Fin n → Fin q := fun v => Fin.castLE hle (c v)
  have hc' : IsProperColoring G q c' := fun u v huv heq =>
    hc u v huv (Fin.castLE_injective hle heq)
  have hz : (fun v => ((c' v).val : 𝕜)) ∈ feasibleAssigns Q :=
    (coloringCSP_feasible_iff G q _).mpr ⟨c', hc', rfl⟩
  exact ⟨encodeEdge Q T' (fun v => ((c' v).val : 𝕜)),
    (encodeEdge_mem_edgePolytope_and_binary T' hz).1⟩

/-- **Empty-Polytope Witness (`K_3` 2-Coloring, `[KK15-E4]`):**
For `K_3` with `q = 2`, `feasibleAssigns`, `coloringPolytope`, and `edgePolytope` are all empty. -/
theorem kk15_k3_twoColoring_empty_polytope (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    let Q := coloringCSP 𝕜 (⊤ : SimpleGraph (Fin 3)) 2
    feasibleAssigns Q = ∅ ∧
    coloringPolytope 𝕜 (⊤ : SimpleGraph (Fin 3)) 2 = ∅ ∧
    ∀ T : TreeDecomp Q.constraintGraph, edgePolytope Q T = ∅ := by
  intro Q
  have hF : feasibleAssigns Q = ∅ := by
    ext z; simp only [Set.mem_empty_iff_false, iff_false]
    intro hz
    obtain ⟨c, hc, _⟩ := (coloringCSP_feasible_iff (⊤ : SimpleGraph (Fin 3)) 2 z).mp hz
    have h01 : c 0 ≠ c 1 := hc 0 1 (by decide)
    have h02 : c 0 ≠ c 2 := hc 0 2 (by decide)
    have h12 : c 1 ≠ c 2 := hc 1 2 (by decide)
    have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
    have h01' : (c 0).val ≠ (c 1).val := fun h => h01 (Fin.ext h)
    have h02' : (c 0).val ≠ (c 2).val := fun h => h02 (Fin.ext h)
    have h12' : (c 1).val ≠ (c 2).val := fun h => h12 (Fin.ext h)
    omega
  have hP : coloringPolytope 𝕜 (⊤ : SimpleGraph (Fin 3)) 2 = ∅ := by
    have heq : {z : Fin 3 → 𝕜 | ∃ c : Fin 3 → Fin 2,
        IsProperColoring (⊤ : SimpleGraph (Fin 3)) 2 c ∧ z = fun v => ((c v).val : 𝕜)} = ∅ := by
      rw [← hF]; ext z; exact (coloringCSP_feasible_iff _ 2 z).symm
    simp [coloringPolytope, heq]
  exact ⟨hF, hP, fun T => (edgePolytope_eq_empty_iff Q T).mpr hF⟩

/-! ### Application 2: List-`H`-Coloring (and List Coloring, Precoloring Extension, `H`-Coloring) -/

/-- A list homomorphism from `G` to `H` respecting vertex lists `L : Fin n → Finset (Fin h)`. -/
def IsListHom {n h : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin h))
    (L : Fin n → Finset (Fin h)) (c : Fin n → Fin h) : Prop :=
  (∀ v : Fin n, c v ∈ L v) ∧ ∀ u v : Fin n, G.Adj u v → H.Adj (c u) (c v)

/-- Maximum list size `max_v |L v|`. -/
def maxListSize {n h : ℕ} (L : Fin n → Finset (Fin h)) : ℕ :=
  Finset.univ.sup fun v : Fin n => (L v).card

/-- List-`H`-Coloring CSP instance `Q_{L,H}(G)`. -/
noncomputable abbrev listHColoringCSP (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n h : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin h)) (L : Fin n → Finset (Fin h)) : CSPInstance 𝕜 where
  n := n
  dom := fun v => (L v).image fun c : Fin h => (c.val : 𝕜)
  numHard := (graphEdges G).card
  hard := fun e => pairConstraint (edgeAt G e).1 (edgeAt G e).2
    (fun a b => ∃ ca cb : Fin h, a = (ca.val : 𝕜) ∧ b = (cb.val : 𝕜) ∧ H.Adj ca cb)
  numSoft := 0
  soft := Fin.elim0

/-- Constraint graph of `listHColoringCSP 𝕜 G H L` equals `G`. -/
theorem listHColoringCSP_constraintGraph (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n h : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin h)) (L : Fin n → Finset (Fin h)) :
    (listHColoringCSP 𝕜 G H L).constraintGraph = G :=
  constraintGraph_eq_of_scopes G _ _ _ _ _
    (fun e _ _ hxy hx hy => adj_of_mem_pair_scope (edgeAt_adj G e) hxy hx hy)
    (fun j => Fin.elim0 j)
    (fun u v huv => by
      obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
      · exact Or.inl ⟨e, by simp [pairConstraint, he]⟩
      · exact Or.inl ⟨e, by simp [pairConstraint, he]⟩)

/-- Exact maximal domain size `maxDomSize = maxListSize L` for `listHColoringCSP`. -/
theorem listHColoringCSP_maxDomSize (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n h : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin h)) (L : Fin n → Finset (Fin h)) :
    (listHColoringCSP 𝕜 G H L).maxDomSize = maxListSize L := by
  unfold CSPInstance.maxDomSize maxListSize listHColoringCSP
  dsimp only
  refine Finset.sup_congr rfl fun v _ => ?_
  exact Finset.card_image_of_injective _ (fun _ _ h => finVal_cast_inj h)

/-- Feasible assignments of `listHColoringCSP 𝕜 G H L` are precisely list homomorphisms. -/
theorem listHColoringCSP_feasible_iff {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n h : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin h)) (L : Fin n → Finset (Fin h)) (z : Fin n → 𝕜) :
    z ∈ feasibleAssigns (listHColoringCSP 𝕜 G H L) ↔
      ∃ c : Fin n → Fin h, IsListHom G H L c ∧ z = fun v => ((c v).val : 𝕜) := by
  constructor
  · rintro ⟨hdom, hhard⟩
    have hpick : ∀ v : Fin n, ∃ c ∈ L v, z v = (c.val : 𝕜) := fun v => by
      obtain ⟨c, hcL, hceq⟩ := Finset.mem_image.mp (hdom v)
      exact ⟨c, hcL, hceq.symm⟩
    choose c hcL hcz using hpick
    refine ⟨c, ⟨hcL, fun u v huv => ?_⟩, funext hcz⟩
    obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
    · obtain ⟨ca, cb, ha, hb, hadj⟩ := (pairConstraint_satAssign _ _ _ z).mp (hhard e)
      rw [he] at ha hb
      have h1 : c u = ca := finVal_cast_inj ((hcz u).symm.trans ha)
      have h2 : c v = cb := finVal_cast_inj ((hcz v).symm.trans hb)
      rwa [h1, h2]
    · obtain ⟨ca, cb, ha, hb, hadj⟩ := (pairConstraint_satAssign _ _ _ z).mp (hhard e)
      rw [he] at ha hb
      have h1 : c v = ca := finVal_cast_inj ((hcz v).symm.trans ha)
      have h2 : c u = cb := finVal_cast_inj ((hcz u).symm.trans hb)
      rw [h1, h2]; exact hadj.symm
  · rintro ⟨c, ⟨hcL, hhom⟩, rfl⟩
    refine ⟨fun v => Finset.mem_image.mpr ⟨c v, hcL v, rfl⟩, fun e => ?_⟩
    rw [pairConstraint_satAssign]
    exact ⟨c (edgeAt G e).1, c (edgeAt G e).2, rfl, rfl, hhom _ _ (edgeAt_adj G e)⟩

/-- List-`H`-Coloring polytope `conv{z_c | IsListHom G H L c}`. -/
def listHColoringPolytope (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n h : ℕ} (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin h))
    (L : Fin n → Finset (Fin h)) : Set (Fin n → 𝕜) :=
  convexHull 𝕜 {z : Fin n → 𝕜 | ∃ c : Fin n → Fin h,
    IsListHom G H L c ∧ z = fun v => ((c v).val : 𝕜)}

/-- **Application 2 (`List-H-Coloring`, `KK15` Sec. 3, `[KK15-E2]`):**
Compact integral EF of `≤ n · (maxListSize L)^{τ+1}` variables and
`≤ n + (n - 1) · (maxListSize L)^τ` equations projecting onto `listHColoringPolytope 𝕜 G H L`. -/
theorem kk15_app2_listHColoring_ef (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n h : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (H : SimpleGraph (Fin h)) (L : Fin n → Finset (Fin h)) (hL : 1 ≤ maxListSize L)
    (T : TreeDecomp G) :
    let Q := listHColoringCSP 𝕜 G H L
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      T'.IsNonRedundant ∧
      Fintype.card (EdgeVarIdx Q T') ≤ n * (maxListSize L) ^ (T.width + 1) ∧
      numEdgeLPEqs Q T' ≤ n + (n - 1) * (maxListSize L) ^ T.width ∧
      edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
      (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
        listHColoringPolytope 𝕜 G H L := by
  intro Q
  have hG : Q.constraintGraph = G := listHColoringCSP_constraintGraph 𝕜 G H L
  have hD : Q.maxDomSize = maxListSize L := listHColoringCSP_maxDomSize 𝕜 G H L
  have hD1 : 1 ≤ Q.maxDomSize := hD.symm ▸ hL
  let T0 : TreeDecomp Q.constraintGraph := treeDecompOfSubgraph (le_of_eq hG) T
  obtain ⟨T', hw, hnr, hvars, heqs, _, hEFV⟩ := kk15_nonRedundant_edgeLP_compact_ef Q hn hD1 T0
  have hpoly : cspAssignPolytope Q = listHColoringPolytope 𝕜 G H L := by
    unfold cspAssignPolytope listHColoringPolytope
    congr 1; ext z; exact listHColoringCSP_feasible_iff G H L z
  exact ⟨T', hw, hnr, by simpa [Q, hD, T0] using hvars, by simpa [Q, hD, T0] using heqs,
    edgePolytope_eq_convexHull_binary Q T', hEFV.trans hpoly⟩

/-- Special case 2a (`List Coloring`): `H = ⊤` on `Fin h`, so `IsListHom` is proper list coloring. -/
theorem kk15_app2a_listColoring_cor (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n h : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (L : Fin n → Finset (Fin h)) (hL : 1 ≤ maxListSize L) (T : TreeDecomp G) :
    let Q := listHColoringCSP 𝕜 G (⊤ : SimpleGraph (Fin h)) L
    (∀ z, z ∈ feasibleAssigns Q ↔
      ∃ c : Fin n → Fin h, (∀ v, c v ∈ L v) ∧ IsProperColoring G h c ∧
        z = fun v => ((c v).val : 𝕜)) ∧
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      Fintype.card (EdgeVarIdx Q T') ≤ n * (maxListSize L) ^ (T.width + 1) ∧
      (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
        listHColoringPolytope 𝕜 G (⊤ : SimpleGraph (Fin h)) L := by
  intro Q
  refine ⟨fun z => ?_, ?_⟩
  · rw [listHColoringCSP_feasible_iff]
    simp [IsListHom, IsProperColoring, and_assoc]
  · obtain ⟨T', hw, _, hvars, _, _, hproj⟩ :=
      kk15_app2_listHColoring_ef 𝕜 hn G (⊤ : SimpleGraph (Fin h)) L hL T
    exact ⟨T', hw, hvars, hproj⟩

/-- Precoloring list map: fixed singleton `{c}` where `pre v = some c`, else `Finset.univ`. -/
def precolorLists {n h : ℕ} (pre : Fin n → Option (Fin h)) : Fin n → Finset (Fin h) :=
  fun v => match pre v with | some c => {c} | none => Finset.univ

/-- Special case 2b (`Precoloring Extension`): `H = ⊤`, `L = precolorLists pre`, `|L_v| ≤ h`. -/
theorem kk15_app2b_precoloringExt_cor (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n h : ℕ} (hn : 0 < n) (hh : 1 ≤ h)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (pre : Fin n → Option (Fin h)) (T : TreeDecomp G) :
    let L := precolorLists pre
    let Q := listHColoringCSP 𝕜 G (⊤ : SimpleGraph (Fin h)) L
    (∀ z, z ∈ feasibleAssigns Q ↔
      ∃ c : Fin n → Fin h, (∀ v c0, pre v = some c0 → c v = c0) ∧ IsProperColoring G h c ∧
        z = fun v => ((c v).val : 𝕜)) ∧
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      Fintype.card (EdgeVarIdx Q T') ≤ n * h ^ (T.width + 1) ∧
      (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
        listHColoringPolytope 𝕜 G (⊤ : SimpleGraph (Fin h)) L := by
  intro L Q
  have hmax_le : maxListSize L ≤ h := by
    unfold maxListSize; refine Finset.sup_le fun v _ => ?_
    simpa [Fintype.card_fin] using Finset.card_le_univ (L v)
  have hmax_pos : 1 ≤ maxListSize L := by
    let v0 : Fin n := ⟨0, hn⟩
    have h1 : 1 ≤ (L v0).card := by
      cases hp : pre v0 with
      | some c0 => simp [L, precolorLists, hp]
      | none => simpa [L, precolorLists, hp, Fintype.card_fin] using hh
    exact le_trans h1 (Finset.le_sup (f := fun v => (L v).card) (Finset.mem_univ v0))
  refine ⟨fun z => ?_, ?_⟩
  · rw [listHColoringCSP_feasible_iff]
    constructor
    · rintro ⟨c, ⟨hmem, hhom⟩, rfl⟩
      refine ⟨c, fun v c0 hpre => ?_, fun u v huv => hhom u v huv, rfl⟩
      have hv := hmem v; simp [L, precolorLists, hpre] at hv; exact hv
    · rintro ⟨c, hpre, hcol, rfl⟩
      refine ⟨c, ⟨fun v => ?_, fun u v huv => hcol u v huv⟩, rfl⟩
      cases hp : pre v with
      | some c0 => simp [L, precolorLists, hp, hpre v c0 hp]
      | none => simp [L, precolorLists, hp]
  · obtain ⟨T', hw, _, hvars, _, _, hproj⟩ :=
      kk15_app2_listHColoring_ef 𝕜 hn G (⊤ : SimpleGraph (Fin h)) L hmax_pos T
    refine ⟨T', hw, le_trans hvars (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmax_le _)), hproj⟩

/-- Special case 2c (`H-Coloring` / Graph Homomorphism): `L v = Finset.univ`, `≤ n · h^{τ+1}` vars. -/
theorem kk15_app2c_hColoring_cor (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n h : ℕ} (hn : 0 < n) (hh : 1 ≤ h)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (H : SimpleGraph (Fin h)) (T : TreeDecomp G) :
    let L : Fin n → Finset (Fin h) := fun _ => Finset.univ
    let Q := listHColoringCSP 𝕜 G H L
    (∀ z, z ∈ feasibleAssigns Q ↔
      ∃ φ : G →g H, z = fun v => ((φ v).val : 𝕜)) ∧
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      Fintype.card (EdgeVarIdx Q T') ≤ n * h ^ (T.width + 1) ∧
      (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
        listHColoringPolytope 𝕜 G H L := by
  intro L Q
  have hmax : maxListSize L = h := by
    unfold maxListSize
    apply le_antisymm
    · exact Finset.sup_le fun _ _ => by simp [L, Fintype.card_fin]
    · exact le_trans (by simp [L, Fintype.card_fin])
        (Finset.le_sup (f := fun v : Fin n => (L v).card) (Finset.mem_univ ⟨0, hn⟩))
  refine ⟨fun z => ?_, ?_⟩
  · rw [listHColoringCSP_feasible_iff]
    constructor
    · rintro ⟨c, ⟨_, hhom⟩, rfl⟩; exact ⟨⟨c, fun huv => hhom _ _ huv⟩, rfl⟩
    · rintro ⟨φ, rfl⟩; exact ⟨φ, ⟨fun _ => Finset.mem_univ _, fun _ _ huv => φ.map_rel huv⟩, rfl⟩
  · obtain ⟨T', hw, _, hvars, _, _, hproj⟩ :=
      kk15_app2_listHColoring_ef 𝕜 hn G H L (hmax.symm ▸ hh) T
    exact ⟨T', hw, hmax ▸ hvars, hproj⟩

/-! ### Application 3: Unique Games -/

/-- Unique Games CSP instance `Q_UG(G, π)`: `D_v = {0, ..., t - 1}`, `H = ∅`, soft `π_e(z_u) = z_v`. -/
noncomputable abbrev uniqueGamesCSP (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Fin (graphEdges G).card → Equiv.Perm (Fin t)) : CSPInstance 𝕜 where
  n := n
  dom := fun _ => finDom 𝕜 t
  numHard := 0
  hard := Fin.elim0
  numSoft := (graphEdges G).card
  soft := fun e => pairConstraint (edgeAt G e).1 (edgeAt G e).2
    (fun a b => ∃ ca cb : Fin t, a = (ca.val : 𝕜) ∧ b = (cb.val : 𝕜) ∧ π e ca = cb)

/-- Constraint graph of `uniqueGamesCSP 𝕜 G π` equals `G`. -/
theorem uniqueGamesCSP_constraintGraph (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Fin (graphEdges G).card → Equiv.Perm (Fin t)) :
    (uniqueGamesCSP 𝕜 G π).constraintGraph = G :=
  constraintGraph_eq_of_scopes G _ _ _ _ _
    (fun j => Fin.elim0 j)
    (fun e _ _ hxy hx hy => adj_of_mem_pair_scope (edgeAt_adj G e) hxy hx hy)
    (fun u v huv => by
      obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
      · exact Or.inr ⟨e, by simp [pairConstraint, he]⟩
      · exact Or.inr ⟨e, by simp [pairConstraint, he]⟩)

/-- Exact maximal domain size `D = t` for `uniqueGamesCSP` when `0 < n`. -/
theorem uniqueGamesCSP_maxDomSize (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n t : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Fin (graphEdges G).card → Equiv.Perm (Fin t)) :
    (uniqueGamesCSP 𝕜 G π).maxDomSize = t := by
  simpa [uniqueGamesCSP] using maxDomSize_const hn (finDom 𝕜 t) _ _ _ _

/-- Exact satisfaction & satisfied-edge count for `uniqueGamesCSP 𝕜 G π`. -/
theorem uniqueGamesCSP_extAssign_spec {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Fin (graphEdges G).card → Equiv.Perm (Fin t)) (c : Fin n → Fin t) :
    let Q := uniqueGamesCSP 𝕜 G π
    let z : Fin n → 𝕜 := fun v => ((c v).val : 𝕜)
    z ∈ feasibleAssigns Q ∧
    (∀ e : Fin (graphEdges G).card,
      (extAssign Q z).2 e = if π e (c (edgeAt G e).1) = c (edgeAt G e).2 then 1 else 0) ∧
    (∑ e : Fin (graphEdges G).card, (extAssign Q z).2 e) =
      ((Finset.univ.filter fun e => π e (c (edgeAt G e).1) = c (edgeAt G e).2).card : 𝕜) := by
  intro Q z
  have hfeas : z ∈ feasibleAssigns Q := ⟨fun v => natCast_mem_finDom (c v), fun j => Fin.elim0 j⟩
  have heq : ∀ e : Fin (graphEdges G).card,
      (extAssign Q z).2 e = if π e (c (edgeAt G e).1) = c (edgeAt G e).2 then 1 else 0 := by
    intro e
    refine extAssign_snd_eq_ite Q z e (π e (c (edgeAt G e).1) = c (edgeAt G e).2) ?_
    change (pairConstraint (edgeAt G e).1 (edgeAt G e).2 _).satAssign z ↔ _
    rw [pairConstraint_satAssign]
    constructor
    · rintro ⟨ca, cb, ha, hb, hπ⟩
      have h1 : c (edgeAt G e).1 = ca := finVal_cast_inj ha
      have h2 : c (edgeAt G e).2 = cb := finVal_cast_inj hb
      rwa [h1, h2]
    · intro hπ; exact ⟨c (edgeAt G e).1, c (edgeAt G e).2, rfl, rfl, hπ⟩
  refine ⟨hfeas, heq, ?_⟩
  simp_rw [heq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Application 3 (`Unique Games`, `KK15` Sec. 3, `[KK15-E2]`):**
Compact integral EF of `≤ n · t^{τ+1}` variables and `≤ n + (n - 1) · t^τ` equations projecting
via `projId` onto `cspPolytope (uniqueGamesCSP 𝕜 G π)`. -/
theorem kk15_app3_uniqueGames_ef (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (π : Fin (graphEdges G).card → Equiv.Perm (Fin t)) (T : TreeDecomp G) :
    let Q := uniqueGamesCSP 𝕜 G π
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      T'.IsNonRedundant ∧
      Fintype.card (EdgeVarIdx Q T') ≤ n * t ^ (T.width + 1) ∧
      numEdgeLPEqs Q T' ≤ n + (n - 1) * t ^ T.width ∧
      edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
      (projId 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = cspPolytope Q := by
  intro Q
  have hG : Q.constraintGraph = G := uniqueGamesCSP_constraintGraph 𝕜 G π
  have hD : Q.maxDomSize = t := uniqueGamesCSP_maxDomSize 𝕜 hn G π
  let T0 : TreeDecomp Q.constraintGraph := treeDecompOfSubgraph (le_of_eq hG) T
  obtain ⟨T', hw, hnr, hvars, heqs, hEF, _⟩ :=
    kk15_nonRedundant_edgeLP_compact_ef Q hn (hD.symm ▸ ht) T0
  exact ⟨T', hw, hnr, by simpa [Q, hD, T0] using hvars, by simpa [Q, hD, T0] using heqs,
    edgePolytope_eq_convexHull_binary Q T', by simpa [projId] using hEF⟩

/-! ### Application 4: Repaired `Min Multiway Cut` (`[KK15-E3]`) & `NC6` Bug Refutation -/

/-- A `t`-terminal partition `c : Fin n → Fin t` fixing each terminal `s i` to part `i`. -/
def IsMultiwayPartition {n t : ℕ} (s : Fin t → Fin n) (c : Fin n → Fin t) : Prop :=
  ∀ i : Fin t, c (s i) = i

/-- **Repaired `Min Multiway Cut` CSP (`[KK15-E3]`):**
`D_v = {0, ..., t - 1}`, unary hard terminal constraints `H_{s_i} = {(i)}` for `i : Fin t`,
and soft equality constraints `C_e = {(c, c)}` (`h_e = 1` iff edge `e` is NOT cut). -/
noncomputable abbrev multiwayCutCSP (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin t → Fin n) :
    CSPInstance 𝕜 where
  n := n
  dom := fun _ => finDom 𝕜 t
  numHard := t
  hard := fun i => unaryConstraint (s i) (· = (i.val : 𝕜))
  numSoft := (graphEdges G).card
  soft := fun e => pairConstraint (edgeAt G e).1 (edgeAt G e).2 (· = ·)

/-- Constraint graph of `multiwayCutCSP 𝕜 G s` equals `G` (unary terminal constraints add 0 edges). -/
theorem multiwayCutCSP_constraintGraph (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Fin t → Fin n) :
    (multiwayCutCSP 𝕜 G s).constraintGraph = G :=
  constraintGraph_eq_of_scopes G _ _ _ _ _
    (fun _ _ _ hxy hx hy => False.elim (not_mem_unary_scope_ne hxy hx hy))
    (fun e _ _ hxy hx hy => adj_of_mem_pair_scope (edgeAt_adj G e) hxy hx hy)
    (fun u v huv => by
      obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
      · exact Or.inr ⟨e, by simp [pairConstraint, he]⟩
      · exact Or.inr ⟨e, by simp [pairConstraint, he]⟩)

/-- Exact maximal domain size `D = t` for `multiwayCutCSP` when `0 < n`. -/
theorem multiwayCutCSP_maxDomSize (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n t : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Fin t → Fin n) :
    (multiwayCutCSP 𝕜 G s).maxDomSize = t := by
  simpa [multiwayCutCSP] using maxDomSize_const hn (finDom 𝕜 t) _ _ _ _

/-- Feasible assignments of `multiwayCutCSP 𝕜 G s` are precisely valid `t`-terminal partitions. -/
theorem multiwayCutCSP_feasible_iff {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin t → Fin n)
    (z : Fin n → 𝕜) :
    z ∈ feasibleAssigns (multiwayCutCSP 𝕜 G s) ↔
      ∃ c : Fin n → Fin t, IsMultiwayPartition s c ∧ z = fun v => ((c v).val : 𝕜) := by
  constructor
  · rintro ⟨hdom, hhard⟩
    have hpick : ∀ v : Fin n, ∃ c : Fin t, z v = (c.val : 𝕜) :=
      fun v => (mem_finDom_iff (z v)).mp (hdom v)
    choose c hc using hpick
    refine ⟨c, fun i => ?_, funext hc⟩
    have hi : z (s i) = (i.val : 𝕜) := (unaryConstraint_satAssign _ _ z).mp (hhard i)
    exact finVal_cast_inj ((hc (s i)).symm.trans hi)
  · rintro ⟨c, hpart, rfl⟩
    refine ⟨fun v => natCast_mem_finDom (c v), fun i => ?_⟩
    rw [unaryConstraint_satAssign]
    exact congrArg (fun x : Fin t => (x.val : 𝕜)) (hpart i)

/-- Uncut edge-indicator polytope `conv{h_c | IsMultiwayPartition s c}` where `h_c(e) = 1` iff
`c(u) = c(v)` (equivalently `1 - h_c(e) = 1` iff edge `e` is cut). -/
def multiwayUncutPolytope (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin t → Fin n) :
    Set (Fin (graphEdges G).card → 𝕜) :=
  convexHull 𝕜 {w : Fin (graphEdges G).card → 𝕜 | ∃ c : Fin n → Fin t,
    IsMultiwayPartition s c ∧ w = fun e => if c (edgeAt G e).1 = c (edgeAt G e).2 then 1 else 0}

/-- Exact cut-count identity for `multiwayCutCSP`: `∑ e, (1 - h_e)` equals the number of cut edges. -/
theorem multiwayCutCSP_cut_count {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (s : Fin t → Fin n)
    (c : Fin n → Fin t) :
    let Q := multiwayCutCSP 𝕜 G s
    let z : Fin n → 𝕜 := fun v => ((c v).val : 𝕜)
    (∀ e, 1 - (extAssign Q z).2 e = if c (edgeAt G e).1 ≠ c (edgeAt G e).2 then 1 else 0) ∧
    (∑ e : Fin (graphEdges G).card, (1 - (extAssign Q z).2 e)) =
      ((Finset.univ.filter fun e => c (edgeAt G e).1 ≠ c (edgeAt G e).2).card : 𝕜) := by
  intro Q z
  have h1 : ∀ e : Fin (graphEdges G).card,
      (extAssign Q z).2 e = if c (edgeAt G e).1 = c (edgeAt G e).2 then 1 else 0 := fun e => by
    refine extAssign_snd_eq_ite Q z e (c (edgeAt G e).1 = c (edgeAt G e).2) ?_
    change (pairConstraint (edgeAt G e).1 (edgeAt G e).2 (· = ·)).satAssign z ↔ _
    rw [pairConstraint_satAssign]
    exact ⟨finVal_cast_inj, fun h => congrArg (fun x : Fin t => (x.val : 𝕜)) h⟩
  have hcut : ∀ e : Fin (graphEdges G).card,
      1 - (extAssign Q z).2 e = if c (edgeAt G e).1 ≠ c (edgeAt G e).2 then 1 else 0 := fun e => by
    rw [h1 e]; by_cases h : c (edgeAt G e).1 = c (edgeAt G e).2 <;> simp [h]
  refine ⟨hcut, ?_⟩
  simp_rw [hcut]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Application 4 (Repaired `Min Multiway Cut`, `KK15` Sec. 3, `[KK15-E2, E3]`):**
Compact integral EF of `≤ n · t^{τ+1}` variables and `≤ n + (n - 1) · t^τ` equations projecting
via `projE ∘ₗ proj1 ∘ₗ proj2Edge` onto `multiwayUncutPolytope 𝕜 G s`. -/
theorem kk15_app4_multiwayCut_ef (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Fin t → Fin n) (T : TreeDecomp G) :
    let Q := multiwayCutCSP 𝕜 G s
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      T'.IsNonRedundant ∧
      Fintype.card (EdgeVarIdx Q T') ≤ n * t ^ (T.width + 1) ∧
      numEdgeLPEqs Q T' ≤ n + (n - 1) * t ^ T.width ∧
      edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
      (projE 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
        multiwayUncutPolytope 𝕜 G s := by
  intro Q
  have hG : Q.constraintGraph = G := multiwayCutCSP_constraintGraph 𝕜 G s
  have hD : Q.maxDomSize = t := multiwayCutCSP_maxDomSize 𝕜 hn G s
  let T0 : TreeDecomp Q.constraintGraph := treeDecompOfSubgraph (le_of_eq hG) T
  obtain ⟨T', hw, hnr, hvars, heqs, hEF, _⟩ :=
    kk15_nonRedundant_edgeLP_compact_ef Q hn (hD.symm ▸ ht) T0
  have hprojE : projE 𝕜 Q '' cspPolytope Q = multiwayUncutPolytope 𝕜 G s := by
    unfold cspPolytope extFeasibleAssigns multiwayUncutPolytope
    rw [image_convexHull_linearMap]
    congr 1; ext w; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨c, hpart, rfl⟩ := (multiwayCutCSP_feasible_iff G s z).mp hz
      refine ⟨c, hpart, funext fun e => ?_⟩
      change (extAssign Q (fun v => ((c v).val : 𝕜))).2 e = _
      refine extAssign_snd_eq_ite Q _ e (c (edgeAt G e).1 = c (edgeAt G e).2) ?_
      change (pairConstraint _ _ (· = ·)).satAssign _ ↔ _
      rw [pairConstraint_satAssign]
      exact ⟨finVal_cast_inj, fun h => congrArg (fun x : Fin t => (x.val : 𝕜)) h⟩
    · rintro ⟨c, hpart, rfl⟩
      let z : Fin n → 𝕜 := fun v => ((c v).val : 𝕜)
      refine ⟨extAssign Q z, ⟨z, (multiwayCutCSP_feasible_iff G s z).mpr ⟨c, hpart, rfl⟩, rfl⟩,
        funext fun e => ?_⟩
      change (extAssign Q z).2 e = _
      refine extAssign_snd_eq_ite Q z e (c (edgeAt G e).1 = c (edgeAt G e).2) ?_
      change (pairConstraint _ _ (· = ·)).satAssign z ↔ _
      rw [pairConstraint_satAssign]
      exact ⟨finVal_cast_inj, fun h => congrArg (fun x : Fin t => (x.val : 𝕜)) h⟩
  have hcomp : (projE 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
      projE 𝕜 Q '' ((proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T') := by
    rw [← Set.image_comp]; rfl
  exact ⟨T', hw, hnr, by simpa [Q, hD, T0] using hvars, by simpa [Q, hD, T0] using heqs,
    edgePolytope_eq_convexHull_binary Q T', hcomp.trans (hEF.symm ▸ hprojE)⟩

/-- Published unrepaired `Min Multiway Cut` CSP (`EJC` p. 12) setting `H = ∅` (omitting `H_{s_i}`). -/
noncomputable abbrev multiwayCutCSPUnrepaired (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (t : ℕ) :
    CSPInstance 𝕜 where
  n := n
  dom := fun _ => finDom 𝕜 t
  numHard := 0
  hard := Fin.elim0
  numSoft := (graphEdges G).card
  soft := fun e => pairConstraint (edgeAt G e).1 (edgeAt G e).2 (· = ·)

/-- **Refutation of Published `Min Multiway Cut` `H = ∅` Bug (`NC6`, `[KK15-E3]`):**
On `K_2` with `t = 2` distinct terminals `s = id`, the unrepaired `H = ∅` CSP admits the constant
assignment `z ≡ 0` with cut value `0`, whereas every feasible assignment of the repaired CSP
`multiwayCutCSP` separates `s 0 = 0` from `s 1 = 1` and has cut value `1` (`0 < 1`). -/
theorem kk15_nc6_multiwayCut_published_bug_refuted (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    let K2 : SimpleGraph (Fin 2) := ⊤
    let Q_bug := multiwayCutCSPUnrepaired 𝕜 K2 2
    let Q_fix := multiwayCutCSP 𝕜 K2 id
    (∃ z ∈ feasibleAssigns Q_bug,
      (∑ e : Fin (graphEdges K2).card, (1 - (extAssign Q_bug z).2 e)) = 0) ∧
    (∀ z ∈ feasibleAssigns Q_fix,
      (∑ e : Fin (graphEdges K2).card, (1 - (extAssign Q_fix z).2 e)) = 1) ∧
    (0 : 𝕜) < 1 := by
  intro K2 Q_bug Q_fix
  have hcardK2 : (graphEdges K2).card = 1 := by
    have hset : graphEdges K2 = {(0, 1)} := by
      ext ⟨a, b⟩
      simp only [graphEdges, K2, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Prod.mk.injEq, SimpleGraph.top_adj]
      have ha := a.isLt; have hb := b.isLt
      constructor
      · rintro ⟨hlt, _⟩
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · rintro ⟨rfl, rfl⟩; exact ⟨by decide, by decide⟩
    rw [hset, Finset.card_singleton]
  refine ⟨?_, ?_, zero_lt_one⟩
  · refine ⟨fun _ => (0 : 𝕜),
      ⟨fun _ => by simpa using natCast_mem_finDom (𝕜 := 𝕜) (0 : Fin 2), fun j => Fin.elim0 j⟩, ?_⟩
    refine Finset.sum_eq_zero fun e _ => ?_
    have h1 : (extAssign Q_bug (fun _ => (0 : 𝕜))).2 e = 1 := by
      have hi := extAssign_snd_eq_ite Q_bug (fun _ => (0 : 𝕜)) e True (by
        change (pairConstraint _ _ (· = ·)).satAssign _ ↔ True
        simp [pairConstraint_satAssign])
      simpa using hi
    rw [h1, sub_self]
  · intro z hz
    obtain ⟨c, hpart, rfl⟩ := (multiwayCutCSP_feasible_iff K2 id z).mp hz
    have h0 : c 0 = 0 := hpart 0
    have h1 : c 1 = 1 := hpart 1
    have hcut := (multiwayCutCSP_cut_count (𝕜 := 𝕜) K2 id c).2
    have hfilt : (Finset.univ.filter fun e : Fin (graphEdges K2).card =>
        c (edgeAt K2 e).1 ≠ c (edgeAt K2 e).2) = Finset.univ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hlt := edgeAt_lt K2 e
      have ha := (edgeAt K2 e).1.isLt; have hb := (edgeAt K2 e).2.isLt
      have h1' : (edgeAt K2 e).1 = 0 := Fin.ext (by omega)
      have h2' : (edgeAt K2 e).2 = 1 := Fin.ext (by omega)
      rw [h1', h2', h0, h1]; decide
    rw [hcut, hfilt, Finset.card_univ, Fintype.card_fin, hcardK2, Nat.cast_one]

/-! ### Application 5: `Max Cut` and `Edge Bipartization` (Parametric Dual) -/

/-- `Max Cut` / `Edge Bipartization` CSP instance: `D_v = {0, 1}`, `H = ∅`, soft `z_u ≠ z_v`. -/
noncomputable abbrev maxCutCSP (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : CSPInstance 𝕜 where
  n := n
  dom := fun _ => {0, 1}
  numHard := 0
  hard := Fin.elim0
  numSoft := (graphEdges G).card
  soft := fun e => pairConstraint (edgeAt G e).1 (edgeAt G e).2 (· ≠ ·)

/-- Constraint graph of `maxCutCSP 𝕜 G` equals `G`. -/
theorem maxCutCSP_constraintGraph (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (maxCutCSP 𝕜 G).constraintGraph = G :=
  constraintGraph_eq_of_scopes G _ _ _ _ _
    (fun j => Fin.elim0 j)
    (fun e _ _ hxy hx hy => adj_of_mem_pair_scope (edgeAt_adj G e) hxy hx hy)
    (fun u v huv => by
      obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
      · exact Or.inr ⟨e, by simp [pairConstraint, he]⟩
      · exact Or.inr ⟨e, by simp [pairConstraint, he]⟩)

/-- Exact maximal domain size `D = 2` for `maxCutCSP 𝕜 G` when `0 < n`. -/
theorem maxCutCSP_maxDomSize (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (maxCutCSP 𝕜 G).maxDomSize = 2 := by
  simpa [maxCutCSP, card_pair_zero_one] using maxDomSize_const hn ({(0 : 𝕜), 1} : Finset 𝕜) _ _ _ _

/-- Exact Cut Polytope `CUT(G) = conv{χ(δ(S)) | S ⊆ V}`. -/
def cutPolytope (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Set (Fin (graphEdges G).card → 𝕜) :=
  convexHull 𝕜 {w : Fin (graphEdges G).card → 𝕜 | ∃ S : Finset (Fin n),
    w = fun e => if ((edgeAt G e).1 ∈ S ↔ (edgeAt G e).2 ∉ S) then 1 else 0}

/-- **Application 5 (`Max Cut` & `Edge Bipartization`, `KK15` Sec. 3, `[KK15-E2]`):**
Compact integral EF of `≤ n · 2^{τ+1}` variables and `≤ n + (n - 1) · 2^τ` equations projecting
onto `cutPolytope 𝕜 G`, together with the parametric dual identity
`∑ e, w_e + ∑ e, (1 - w_e) = |E(G)|` linking `Max Cut` and `Min Edge Bipartization`. -/
theorem kk15_app5_maxCut_edgeBipartization_ef (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (T : TreeDecomp G) :
    let Q := maxCutCSP 𝕜 G
    (∀ w : Fin (graphEdges G).card → 𝕜,
      (∑ e, w e) + (∑ e, (1 - w e)) = ((graphEdges G).card : 𝕜)) ∧
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      T'.IsNonRedundant ∧
      Fintype.card (EdgeVarIdx Q T') ≤ n * 2 ^ (T.width + 1) ∧
      numEdgeLPEqs Q T' ≤ n + (n - 1) * 2 ^ T.width ∧
      edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
      (projE 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = cutPolytope 𝕜 G := by
  intro Q
  have hdual : ∀ w : Fin (graphEdges G).card → 𝕜,
      (∑ e, w e) + (∑ e, (1 - w e)) = ((graphEdges G).card : 𝕜) := fun w => by
    rw [← Finset.sum_add_distrib]
    simp only [add_sub_cancel, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  have hG : Q.constraintGraph = G := maxCutCSP_constraintGraph 𝕜 G
  have hD : Q.maxDomSize = 2 := maxCutCSP_maxDomSize 𝕜 hn G
  let T0 : TreeDecomp Q.constraintGraph := treeDecompOfSubgraph (le_of_eq hG) T
  obtain ⟨T', hw, hnr, hvars, heqs, hEF, _⟩ :=
    kk15_nonRedundant_edgeLP_compact_ef Q hn (by omega : 1 ≤ Q.maxDomSize) T0
  have hprojE : projE 𝕜 Q '' cspPolytope Q = cutPolytope 𝕜 G := by
    unfold cspPolytope extFeasibleAssigns cutPolytope
    rw [image_convexHull_linearMap]
    congr 1; ext w; constructor
    · rintro ⟨_, ⟨z, ⟨hdom, _⟩, rfl⟩, rfl⟩
      let S : Finset (Fin n) := Finset.univ.filter fun v => z v = 1
      refine ⟨S, funext fun e => ?_⟩
      change (extAssign Q z).2 e = _
      refine extAssign_snd_eq_ite Q z e ((edgeAt G e).1 ∈ S ↔ (edgeAt G e).2 ∉ S) ?_
      change (pairConstraint _ _ (· ≠ ·)).satAssign z ↔ _
      rw [pairConstraint_satAssign]
      have h1 : z (edgeAt G e).1 = 0 ∨ z (edgeAt G e).1 = 1 := by
        simpa [Q, maxCutCSP] using hdom (edgeAt G e).1
      have h2 : z (edgeAt G e).2 = 0 ∨ z (edgeAt G e).2 = 1 := by
        simpa [Q, maxCutCSP] using hdom (edgeAt G e).2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        simp [h1, h2, zero_ne_one, one_ne_zero]
    · rintro ⟨S, rfl⟩
      let z : Fin n → 𝕜 := fun v => if v ∈ S then 1 else 0
      have hz : z ∈ feasibleAssigns Q :=
        ⟨fun v => by by_cases hv : v ∈ S <;> simp [Q, z, hv], fun j => Fin.elim0 j⟩
      refine ⟨extAssign Q z, ⟨z, hz, rfl⟩, funext fun e => ?_⟩
      change (extAssign Q z).2 e = _
      refine extAssign_snd_eq_ite Q z e ((edgeAt G e).1 ∈ S ↔ (edgeAt G e).2 ∉ S) ?_
      change (pairConstraint _ _ (· ≠ ·)).satAssign z ↔ _
      rw [pairConstraint_satAssign]
      by_cases h1 : (edgeAt G e).1 ∈ S <;> by_cases h2 : (edgeAt G e).2 ∈ S <;>
        simp [z, h1, h2, zero_ne_one, one_ne_zero]
  have hcomp : (projE 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
      projE 𝕜 Q '' ((proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T') := by
    rw [← Set.image_comp]; rfl
  exact ⟨hdual, T', hw, hnr, by simpa [Q, hD, T0] using hvars, by simpa [Q, hD, T0] using heqs,
    edgePolytope_eq_convexHull_binary Q T', hcomp.trans (hEF.symm ▸ hprojE)⟩

/-! ### Application 6: `Min Vertex Cover` -/

/-- Vertex-cover predicate on `SimpleGraph (Fin n)`. -/
def IsSimpleVertexCover {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u v : Fin n, G.Adj u v → u ∈ S ∨ v ∈ S

/-- `Min Vertex Cover` CSP (`EJC` Sec. 3): `D_v = {0, 1}`, hard `z_u = 1 ∨ z_v = 1`, soft `z_v = 0`. -/
noncomputable abbrev vertexCoverCSP (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : CSPInstance 𝕜 where
  n := n
  dom := fun _ => {0, 1}
  numHard := (graphEdges G).card
  hard := fun e => pairConstraint (edgeAt G e).1 (edgeAt G e).2 (fun a b => a = 1 ∨ b = 1)
  numSoft := n
  soft := fun v => unaryConstraint v (· = 0)

/-- Constraint graph of `vertexCoverCSP 𝕜 G` equals `G`. -/
theorem vertexCoverCSP_constraintGraph (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (vertexCoverCSP 𝕜 G).constraintGraph = G :=
  constraintGraph_eq_of_scopes G _ _ _ _ _
    (fun e _ _ hxy hx hy => adj_of_mem_pair_scope (edgeAt_adj G e) hxy hx hy)
    (fun _ _ _ hxy hx hy => False.elim (not_mem_unary_scope_ne hxy hx hy))
    (fun u v huv => by
      obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
      · exact Or.inl ⟨e, by simp [pairConstraint, he]⟩
      · exact Or.inl ⟨e, by simp [pairConstraint, he]⟩)

/-- Exact maximal domain size `D = 2` for `vertexCoverCSP 𝕜 G` when `0 < n`. -/
theorem vertexCoverCSP_maxDomSize (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (vertexCoverCSP 𝕜 G).maxDomSize = 2 := by
  simpa [vertexCoverCSP, card_pair_zero_one] using
    maxDomSize_const hn ({(0 : 𝕜), 1} : Finset 𝕜) _ _ _ _

/-- Feasible assignments of `vertexCoverCSP 𝕜 G` are indicator vectors of vertex covers. -/
theorem vertexCoverCSP_feasible_iff {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (z : Fin n → 𝕜) :
    z ∈ feasibleAssigns (vertexCoverCSP 𝕜 G) ↔
      ∃ S : Finset (Fin n), IsSimpleVertexCover G S ∧ z = fun v => if v ∈ S then 1 else 0 := by
  constructor
  · rintro ⟨hdom, hhard⟩
    let S : Finset (Fin n) := Finset.univ.filter fun v => z v = 1
    refine ⟨S, fun u v huv => ?_, funext fun v => ?_⟩
    · obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
      · have h1 := (pairConstraint_satAssign _ _ _ z).mp (hhard e)
        rw [he] at h1
        exact h1.imp (fun hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
          (fun hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      · have h1 := (pairConstraint_satAssign _ _ _ z).mp (hhard e)
        rw [he] at h1
        exact h1.symm.imp (fun hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
          (fun hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
    · have hv : z v = 0 ∨ z v = 1 := by simpa [vertexCoverCSP] using hdom v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with hv | hv <;> simp [hv, zero_ne_one]
  · rintro ⟨S, hvc, rfl⟩
    refine ⟨fun v => by by_cases hv : v ∈ S <;> simp [hv], fun e => ?_⟩
    rw [pairConstraint_satAssign]
    rcases hvc _ _ (edgeAt_adj G e) with h1 | h2
    · exact Or.inl (by simp [h1])
    · exact Or.inr (by simp [h2])

/-- Vertex Cover Polytope `VC(G) = conv{χ(S) | S is a vertex cover of G}`. -/
def vertexCoverPolytope (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Fin n → 𝕜) :=
  convexHull 𝕜 {z : Fin n → 𝕜 | ∃ S : Finset (Fin n),
    IsSimpleVertexCover G S ∧ z = fun v => if v ∈ S then 1 else 0}

/-- **Application 6 (`Min Vertex Cover`, `KK15` Sec. 3, `[KK15-E2]`):**
Compact integral EF of `≤ n · 2^{τ+1}` variables and `≤ n + (n - 1) · 2^τ` equations projecting
onto `vertexCoverPolytope 𝕜 G`, with soft-objective duality `h_v = 1 - z_v`. -/
theorem kk15_app6_vertexCover_ef (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : TreeDecomp G) :
    let Q := vertexCoverCSP 𝕜 G
    (∀ z ∈ feasibleAssigns Q, ∀ v : Fin n, (extAssign Q z).2 v = 1 - z v) ∧
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      T'.IsNonRedundant ∧
      Fintype.card (EdgeVarIdx Q T') ≤ n * 2 ^ (T.width + 1) ∧
      numEdgeLPEqs Q T' ≤ n + (n - 1) * 2 ^ T.width ∧
      edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
      (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
        vertexCoverPolytope 𝕜 G := by
  intro Q
  have hsoft : ∀ z ∈ feasibleAssigns Q, ∀ v : Fin n, (extAssign Q z).2 v = 1 - z v := by
    intro z hz v
    have hv : z v = 0 ∨ z v = 1 := by simpa [Q, vertexCoverCSP] using hz.1 v
    rw [extAssign_snd_eq_ite Q z v (z v = 0) (by
      change (unaryConstraint v (· = 0)).satAssign z ↔ _; exact unaryConstraint_satAssign _ _ _)]
    rcases hv with hv | hv <;> simp [hv, one_ne_zero]
  have hG : Q.constraintGraph = G := vertexCoverCSP_constraintGraph 𝕜 G
  have hD : Q.maxDomSize = 2 := vertexCoverCSP_maxDomSize 𝕜 hn G
  let T0 : TreeDecomp Q.constraintGraph := treeDecompOfSubgraph (le_of_eq hG) T
  obtain ⟨T', hw, hnr, hvars, heqs, _, hEFV⟩ :=
    kk15_nonRedundant_edgeLP_compact_ef Q hn (by omega : 1 ≤ Q.maxDomSize) T0
  have hpoly : cspAssignPolytope Q = vertexCoverPolytope 𝕜 G := by
    unfold cspAssignPolytope vertexCoverPolytope
    congr 1; ext z; exact vertexCoverCSP_feasible_iff G z
  exact ⟨hsoft, T', hw, hnr, by simpa [Q, hD, T0] using hvars, by simpa [Q, hD, T0] using heqs,
    edgePolytope_eq_convexHull_binary Q T', hEFV.trans hpoly⟩

/-! ### Application 7: `Max Independent Set` and Direct Bridge to `PY84.indSetVerts` -/

/-- Independent-set predicate on `SimpleGraph (Fin n)`. -/
def IsSimpleIndSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v

/-- `Max Independent Set` CSP (`EJC` Sec. 3): `D_v = {0, 1}`, hard `¬(z_u = 1 ∧ z_v = 1)`,
soft `z_v = 1`. -/
noncomputable abbrev indSetCSP (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : CSPInstance 𝕜 where
  n := n
  dom := fun _ => {0, 1}
  numHard := (graphEdges G).card
  hard := fun e => pairConstraint (edgeAt G e).1 (edgeAt G e).2 (fun a b => ¬(a = 1 ∧ b = 1))
  numSoft := n
  soft := fun v => unaryConstraint v (· = 1)

/-- Constraint graph of `indSetCSP 𝕜 G` equals `G`. -/
theorem indSetCSP_constraintGraph (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (indSetCSP 𝕜 G).constraintGraph = G :=
  constraintGraph_eq_of_scopes G _ _ _ _ _
    (fun e _ _ hxy hx hy => adj_of_mem_pair_scope (edgeAt_adj G e) hxy hx hy)
    (fun _ _ _ hxy hx hy => False.elim (not_mem_unary_scope_ne hxy hx hy))
    (fun u v huv => by
      obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
      · exact Or.inl ⟨e, by simp [pairConstraint, he]⟩
      · exact Or.inl ⟨e, by simp [pairConstraint, he]⟩)

/-- Exact maximal domain size `D = 2` for `indSetCSP 𝕜 G` when `0 < n`. -/
theorem indSetCSP_maxDomSize (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (indSetCSP 𝕜 G).maxDomSize = 2 := by
  simpa [indSetCSP, card_pair_zero_one] using
    maxDomSize_const hn ({(0 : 𝕜), 1} : Finset 𝕜) _ _ _ _

/-- Feasible assignments of `indSetCSP 𝕜 G` are precisely indicator vectors of independent sets. -/
theorem indSetCSP_feasible_iff {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (z : Fin n → 𝕜) :
    z ∈ feasibleAssigns (indSetCSP 𝕜 G) ↔
      ∃ S : Finset (Fin n), IsSimpleIndSet G S ∧ z = fun v => if v ∈ S then 1 else 0 := by
  constructor
  · rintro ⟨hdom, hhard⟩
    let S : Finset (Fin n) := Finset.univ.filter fun v => z v = 1
    refine ⟨S, fun u hu v hv huv => ?_, funext fun v => ?_⟩
    · have hu1 : z u = 1 := (Finset.mem_filter.mp hu).2
      have hv1 : z v = 1 := (Finset.mem_filter.mp hv).2
      obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
      · have hnot := (pairConstraint_satAssign _ _ _ z).mp (hhard e)
        rw [he] at hnot; exact hnot ⟨hu1, hv1⟩
      · have hnot := (pairConstraint_satAssign _ _ _ z).mp (hhard e)
        rw [he] at hnot; exact hnot ⟨hv1, hu1⟩
    · have hv : z v = 0 ∨ z v = 1 := by simpa [indSetCSP] using hdom v
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hv with hv | hv <;> simp [hv, zero_ne_one]
  · rintro ⟨S, his, rfl⟩
    refine ⟨fun v => by by_cases hv : v ∈ S <;> simp [hv], fun e => ?_⟩
    rw [pairConstraint_satAssign]
    rintro ⟨h1, h2⟩
    have hu : (edgeAt G e).1 ∈ S := by
      by_contra hnot; simp [hnot] at h1
    have hv : (edgeAt G e).2 ∈ S := by
      by_contra hnot; simp [hnot] at h2
    exact his _ hu _ hv (edgeAt_adj G e)

/-- Independent-Set Polytope `STAB(G) = conv{χ(S) | S is an independent set of G}`. -/
def indSetPolytope (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Fin n → 𝕜) :=
  convexHull 𝕜 {z : Fin n → 𝕜 | ∃ S : Finset (Fin n),
    IsSimpleIndSet G S ∧ z = fun v => if v ∈ S then 1 else 0}

/-- **Application 7 (`Max Independent Set`, `KK15` Sec. 3, `[KK15-E2]`):**
Compact integral EF of `≤ n · 2^{τ+1}` variables and `≤ n + (n - 1) · 2^τ` equations projecting
onto `indSetPolytope 𝕜 G`, with soft-objective identity `h_v = z_v`. -/
theorem kk15_app7_indSet_ef (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : TreeDecomp G) :
    let Q := indSetCSP 𝕜 G
    (∀ z ∈ feasibleAssigns Q, ∀ v : Fin n, (extAssign Q z).2 v = z v) ∧
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      T'.IsNonRedundant ∧
      Fintype.card (EdgeVarIdx Q T') ≤ n * 2 ^ (T.width + 1) ∧
      numEdgeLPEqs Q T' ≤ n + (n - 1) * 2 ^ T.width ∧
      edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
      (projV 𝕜 Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = indSetPolytope 𝕜 G := by
  intro Q
  have hsoft : ∀ z ∈ feasibleAssigns Q, ∀ v : Fin n, (extAssign Q z).2 v = z v := by
    intro z hz v
    have hv : z v = 0 ∨ z v = 1 := by simpa [Q, indSetCSP] using hz.1 v
    rw [extAssign_snd_eq_ite Q z v (z v = 1) (by
      change (unaryConstraint v (· = 1)).satAssign z ↔ _; exact unaryConstraint_satAssign _ _ _)]
    rcases hv with hv | hv <;> simp [hv, zero_ne_one]
  have hG : Q.constraintGraph = G := indSetCSP_constraintGraph 𝕜 G
  have hD : Q.maxDomSize = 2 := indSetCSP_maxDomSize 𝕜 hn G
  let T0 : TreeDecomp Q.constraintGraph := treeDecompOfSubgraph (le_of_eq hG) T
  obtain ⟨T', hw, hnr, hvars, heqs, _, hEFV⟩ :=
    kk15_nonRedundant_edgeLP_compact_ef Q hn (by omega : 1 ≤ Q.maxDomSize) T0
  have hpoly : cspAssignPolytope Q = indSetPolytope 𝕜 G := by
    unfold cspAssignPolytope indSetPolytope
    congr 1; ext z; exact indSetCSP_feasible_iff G z
  exact ⟨hsoft, T', hw, hnr, by simpa [Q, hD, T0] using hvars, by simpa [Q, hD, T0] using heqs,
    edgePolytope_eq_convexHull_binary Q T', hEFV.trans hpoly⟩

/-- Exact equivalence between `FinGraph.isIndSet` and `IsSimpleIndSet (finGraphToSimpleGraph G)`. -/
theorem finGraph_isIndSet_iff_isSimpleIndSet (G : FinGraph) (S : Finset (Fin G.n)) :
    G.isIndSet S ↔ IsSimpleIndSet (finGraphToSimpleGraph G) S := by
  unfold FinGraph.isIndSet IsSimpleIndSet finGraphToSimpleGraph
  simp only [Bool.eq_false_iff]

/-- Exact vertex-set bridge: `feasibleAssigns (indSetCSP ℚ (finGraphToSimpleGraph G))` equals
`PNP.PY84DPFacets.indSetVerts G`. -/
theorem feasibleAssigns_indSetCSP_eq_py84_indSetVerts (G : FinGraph) :
    feasibleAssigns (indSetCSP ℚ (finGraphToSimpleGraph G)) = indSetVerts G := by
  ext z
  rw [indSetCSP_feasible_iff]
  unfold indSetVerts indVec
  simp only [Set.mem_ofPred_eq, finGraph_isIndSet_iff_isSimpleIndSet]

/-- Any valid rational inequality `IsValidIneq V a b` holds on all of `convexHull ℚ V`. -/
theorem isValidIneq_convexHull {d : ℕ} {V : Set (Fin d → ℚ)} {a : Fin d → ℚ} {b : ℚ}
    (hV : IsValidIneq V a b) :
    ∀ y ∈ convexHull ℚ V, dot a y ≤ b := by
  have hconv : Convex ℚ {y : Fin d → ℚ | dot a y ≤ b} := by
    intro x hx y hy α β hα hβ hαβ
    change dot a (α • x + β • y) ≤ b
    have hlin : dot a (α • x + β • y) = α * dot a x + β * dot a y := by
      unfold dot
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hlin]
    have h1 : α * dot a x ≤ α * b := mul_le_mul_of_nonneg_left hx hα
    have h2 : β * dot a y ≤ β * b := mul_le_mul_of_nonneg_left hy hβ
    calc α * dot a x + β * dot a y ≤ α * b + β * b := add_le_add h1 h2
      _ = (α + β) * b := by ring
      _ = b := by rw [hαβ, one_mul]
  exact convexHull_min hV hconv

/-- **Direct `PY84` Independent-Set Polytope & Clique-Facet Bridge (`KK15` × `PY84`):**
For any `G : FinGraph` (`0 < G.n`) and width-`τ` tree decomposition `T` of
`finGraphToSimpleGraph G`:
1. `indSetCSP ℚ (finGraphToSimpleGraph G)` has a non-redundant `IsIntegerPolyhedron` extended
   formulation of `≤ G.n · 2^{τ+1}` variables and `≤ G.n + (G.n - 1) · 2^τ` equations projecting
   linearly onto `convexHull ℚ (PY84DPFacets.indSetVerts G)`;
2. `indSetVerts G` is full-dimensional (`PY84DPFacets.IsFullDim`);
3. Every clique inequality `∑_{i ∈ C} x_i ≤ 1` (`G.isClique C`) is satisfied by the projection of
   every point `f ∈ edgePolytope`, and defines a facet of `indSetVerts G` iff `G.isMaximalClique C`. -/
theorem kk15_app7_py84_indSet_bridge (G : FinGraph) (hn : 0 < G.n)
    (T : TreeDecomp (finGraphToSimpleGraph G)) :
    let Q := indSetCSP ℚ (finGraphToSimpleGraph G)
    IsFullDim (indSetVerts G) ∧
    (∀ C : Finset (Fin G.n), G.isClique C →
      (IsFacet (indSetVerts G) (indVec C) 1 ↔ G.isMaximalClique C)) ∧
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      T'.IsNonRedundant ∧
      Fintype.card (EdgeVarIdx Q T') ≤ G.n * 2 ^ (T.width + 1) ∧
      numEdgeLPEqs Q T' ≤ G.n + (G.n - 1) * 2 ^ T.width ∧
      IsIntegerPolyhedron (edgePolytopeFin Q T') ∧
      (projV ℚ Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
        convexHull ℚ (indSetVerts G) ∧
      (∀ C : Finset (Fin G.n), G.isClique C →
        ∀ f ∈ edgePolytope Q T',
          dot (indVec C) ((projV ℚ Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') f) ≤ 1) := by
  intro Q
  obtain ⟨_, T', hw, hnr, hvars, heqs, _, hproj⟩ :=
    kk15_app7_indSet_ef ℚ hn (finGraphToSimpleGraph G) T
  have hpoly : indSetPolytope ℚ (finGraphToSimpleGraph G) = convexHull ℚ (indSetVerts G) := by
    rw [← feasibleAssigns_indSetCSP_eq_py84_indSetVerts G]
    unfold indSetPolytope
    congr 1; ext z; exact (indSetCSP_feasible_iff (finGraphToSimpleGraph G) z).symm
  have hproj' : (projV ℚ Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') '' edgePolytope Q T' =
      convexHull ℚ (indSetVerts G) := hproj.trans hpoly
  refine ⟨isFullDim_indSetVerts G, fun C hC => isFacet_cliqueIneq_iff_isMaximalClique hC,
    T', hw, hnr, hvars, heqs, edgePolytopeFin_isIntegerPolyhedron Q T', hproj', ?_⟩
  intro C hC f hf
  have hmem : (projV ℚ Q ∘ₗ proj1 Q ∘ₗ proj2Edge Q T') f ∈ convexHull ℚ (indSetVerts G) := by
    rw [← hproj']; exact ⟨f, hf, rfl⟩
  exact isValidIneq_convexHull (isValidIneq_clique hC) _ hmem

/-! ### Application 8: `Odd Cycle Transversal` (`OCT`) via `projOCT` -/

/-- A subset `W ⊆ Fin n` is an Odd Cycle Transversal of `G` iff `G - W` is bipartite (2-colorable). -/
def IsOCT {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : Prop :=
  ∃ b : Fin n → Bool, ∀ u v : Fin n, G.Adj u v → u ∉ W → v ∉ W → b u ≠ b v

/-- `Odd Cycle Transversal` CSP (`EJC` Sec. 3): `D_v = {0, 1, 2}`, hard constraints forbid
adjacent `(0, 0)` and `(1, 1)` (value `2` means deleted in `W`), soft `z_v ∈ {0, 1}`. -/
noncomputable abbrev octCSP (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : CSPInstance 𝕜 where
  n := n
  dom := fun _ => {0, 1, 2}
  numHard := (graphEdges G).card
  hard := fun e => pairConstraint (edgeAt G e).1 (edgeAt G e).2
    (fun a b => (a = 0 → b ≠ 0) ∧ (a = 1 → b ≠ 1))
  numSoft := n
  soft := fun v => unaryConstraint v (fun a => a = 0 ∨ a = 1)

/-- Constraint graph of `octCSP 𝕜 G` equals `G`. -/
theorem octCSP_constraintGraph (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (octCSP 𝕜 G).constraintGraph = G :=
  constraintGraph_eq_of_scopes G _ _ _ _ _
    (fun e _ _ hxy hx hy => adj_of_mem_pair_scope (edgeAt_adj G e) hxy hx hy)
    (fun _ _ _ hxy hx hy => False.elim (not_mem_unary_scope_ne hxy hx hy))
    (fun u v huv => by
      obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
      · exact Or.inl ⟨e, by simp [pairConstraint, he]⟩
      · exact Or.inl ⟨e, by simp [pairConstraint, he]⟩)

/-- Exact maximal domain size `D = 3` for `octCSP 𝕜 G` when `0 < n`. -/
theorem octCSP_maxDomSize (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (octCSP 𝕜 G).maxDomSize = 3 := by
  simpa [octCSP, card_triple_zero_one_two] using
    maxDomSize_const hn ({(0 : 𝕜), 1, 2} : Finset 𝕜) _ _ _ _

/-- Linear projection `projOCT` reading the deletion indicators `y_v^2` from `BasicIdx (octCSP 𝕜 G)`. -/
noncomputable def projOCT (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (BasicIdx (octCSP 𝕜 G) → 𝕜) →ₗ[𝕜] (Fin n → 𝕜) where
  toFun x v := basicY x v ⟨2, by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Odd Cycle Transversal Polytope `OCT(G) = conv{χ(W) | IsOCT G W}`. -/
def octPolytope (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Fin n → 𝕜) :=
  convexHull 𝕜 {w : Fin n → 𝕜 | ∃ W : Finset (Fin n),
    IsOCT G W ∧ w = fun v => if v ∈ W then 1 else 0}

/-- Exact correspondence between `octCSP` feasible assignments and Odd Cycle Transversals. -/
theorem octCSP_projOCT_image_eq {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (fun z => projOCT 𝕜 G (encodeBasic (octCSP 𝕜 G) z)) '' feasibleAssigns (octCSP 𝕜 G) =
      {w : Fin n → 𝕜 | ∃ W : Finset (Fin n),
        IsOCT G W ∧ w = fun v => if v ∈ W then 1 else 0} := by
  have h01 : (0 : 𝕜) ≠ 1 := zero_ne_one
  have h02 : (0 : 𝕜) ≠ 2 := by norm_num
  have h12 : (1 : 𝕜) ≠ 2 := by norm_num
  ext w; constructor
  · rintro ⟨z, ⟨hdom, hhard⟩, rfl⟩
    let W : Finset (Fin n) := Finset.univ.filter fun v => z v = 2
    refine ⟨W, ⟨fun v => decide (z v = 1), fun u v huv huW hvW hb => ?_⟩, funext fun v => ?_⟩
    · have hu_dom : z u = 0 ∨ z u = 1 ∨ z u = 2 := by simpa [octCSP] using hdom u
      have hv_dom : z v = 0 ∨ z v = 1 ∨ z v = 2 := by simpa [octCSP] using hdom v
      have hu2 : z u ≠ 2 := fun h => huW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hv2 : z v ≠ 2 := fun h => hvW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hbad : (z u = 0 ∧ z v = 0) ∨ (z u = 1 ∧ z v = 1) := by
        rcases hu_dom with hu0 | hu1 | hu2'
        · rcases hv_dom with hv0 | hv1 | hv2'
          · exact Or.inl ⟨hu0, hv0⟩
          · simp [hu0, hv1, h01] at hb
          · exact absurd hv2' hv2
        · rcases hv_dom with hv0 | hv1 | hv2'
          · simp [hu1, hv0, h01] at hb
          · exact Or.inr ⟨hu1, hv1⟩
          · exact absurd hv2' hv2
        · exact absurd hu2' hu2
      obtain ⟨e, he | he⟩ := exists_edgeAt_of_adj G huv
      · have hcon := (pairConstraint_satAssign _ _ _ z).mp (hhard e)
        rw [he] at hcon
        rcases hbad with ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩
        · exact hcon.1 hu0 hv0
        · exact hcon.2 hu1 hv1
      · have hcon := (pairConstraint_satAssign _ _ _ z).mp (hhard e)
        rw [he] at hcon
        rcases hbad with ⟨hu0, hv0⟩ | ⟨hu1, hv1⟩
        · exact hcon.1 hv0 hu0
        · exact hcon.2 hv1 hu1
    · simp only [projOCT, LinearMap.coe_mk, AddHom.coe_mk, basicY, encodeBasic, W,
        Finset.mem_filter, Finset.mem_univ, true_and]
  · rintro ⟨W, ⟨b, hb⟩, rfl⟩
    let z : Fin n → 𝕜 := fun v => if v ∈ W then 2 else if b v then 1 else 0
    have hz : z ∈ feasibleAssigns (octCSP 𝕜 G) := by
      refine ⟨fun v => ?_, fun e => ?_⟩
      · by_cases hv : v ∈ W
        · simp [z, hv]
        · cases hb' : b v <;> simp [z, hv, hb']
      · rw [pairConstraint_satAssign]
        have hadj := edgeAt_adj G e
        set u := (edgeAt G e).1; set v := (edgeAt G e).2
        constructor
        · intro hu0 hv0
          have huW : u ∉ W := fun h => by simp [z, h, h02.symm] at hu0
          have hvW : v ∉ W := fun h => by simp [z, h, h02.symm] at hv0
          have hbu : b u = false := by
            cases h : b u
            · rfl
            · simp [z, huW, h, one_ne_zero] at hu0
          have hbv : b v = false := by
            cases h : b v
            · rfl
            · simp [z, hvW, h, one_ne_zero] at hv0
          exact hb u v hadj huW hvW (hbu.trans hbv.symm)
        · intro hu1 hv1
          have huW : u ∉ W := fun h => by simp [z, h, h12.symm] at hu1
          have hvW : v ∉ W := fun h => by simp [z, h, h12.symm] at hv1
          have hbu : b u = true := by
            cases h : b u
            · simp [z, huW, h, zero_ne_one] at hu1
            · rfl
          have hbv : b v = true := by
            cases h : b v
            · simp [z, hvW, h, zero_ne_one] at hv1
            · rfl
          exact hb u v hadj huW hvW (hbu.trans hbv.symm)
    refine ⟨z, hz, funext fun v => ?_⟩
    simp only [projOCT, LinearMap.coe_mk, AddHom.coe_mk, basicY, encodeBasic]
    by_cases hv : v ∈ W
    · simp [z, hv]
    · cases h : b v <;> simp [z, hv, h, h02, h12]

/-- **Application 8 (`Odd Cycle Transversal`, `KK15` Sec. 3, `[KK15-E2]`):**
Compact integral EF of `≤ n · 3^{τ+1}` variables and `≤ n + (n - 1) · 3^τ` equations projecting
linearly via `projOCT ∘ₗ proj2Edge` onto `octPolytope 𝕜 G`, with soft-objective duality
`h_v = 1 - y_v^2` (`|V \ W| = n - |W|`). -/
theorem kk15_app8_oct_ef (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (T : TreeDecomp G) :
    let Q := octCSP 𝕜 G
    (∀ z ∈ feasibleAssigns Q, ∀ v : Fin n,
      (extAssign Q z).2 v = 1 - projOCT 𝕜 G (encodeBasic Q z) v) ∧
    ∃ T' : TreeDecomp Q.constraintGraph,
      T'.width ≤ T.width ∧
      T'.IsNonRedundant ∧
      Fintype.card (EdgeVarIdx Q T') ≤ n * 3 ^ (T.width + 1) ∧
      numEdgeLPEqs Q T' ≤ n + (n - 1) * 3 ^ T.width ∧
      edgePolytope Q T' = convexHull 𝕜 (edgePolytope Q T' ∩ {f | IsBinaryVec f}) ∧
      (projOCT 𝕜 G ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = octPolytope 𝕜 G := by
  intro Q
  have h02 : (0 : 𝕜) ≠ 2 := by norm_num
  have h12 : (1 : 𝕜) ≠ 2 := by norm_num
  have hsoft : ∀ z ∈ feasibleAssigns Q, ∀ v : Fin n,
      (extAssign Q z).2 v = 1 - projOCT 𝕜 G (encodeBasic Q z) v := by
    intro z hz v
    have hv : z v = 0 ∨ z v = 1 ∨ z v = 2 := by simpa [Q, octCSP] using hz.1 v
    rw [extAssign_snd_eq_ite Q z v (z v = 0 ∨ z v = 1) (by
      change (unaryConstraint v _).satAssign z ↔ _; exact unaryConstraint_satAssign _ _ _)]
    simp only [projOCT, LinearMap.coe_mk, AddHom.coe_mk, basicY, encodeBasic]
    rcases hv with hv | hv | hv <;> simp [hv, h02, h12]
  have hG : Q.constraintGraph = G := octCSP_constraintGraph 𝕜 G
  have hD : Q.maxDomSize = 3 := octCSP_maxDomSize 𝕜 hn G
  let T0 : TreeDecomp Q.constraintGraph := treeDecompOfSubgraph (le_of_eq hG) T
  obtain ⟨T', hw, hnr, hvars, heqs, _, _⟩ :=
    kk15_nonRedundant_edgeLP_compact_ef Q hn (by omega : 1 ≤ Q.maxDomSize) T0
  have hproj : (projOCT 𝕜 G ∘ₗ proj2Edge Q T') '' edgePolytope Q T' = octPolytope 𝕜 G := by
    rw [edgePolytope_eq_convexHull_encodeEdge Q T', image_convexHull_linearMap]
    unfold octPolytope
    congr 1
    rw [← octCSP_projOCT_image_eq G]
    ext w; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, (congrArg (projOCT 𝕜 G) (proj2Edge_encodeEdge T' hz)).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨encodeEdge Q T' z, ⟨z, hz, rfl⟩,
        congrArg (projOCT 𝕜 G) (proj2Edge_encodeEdge T' hz)⟩
  exact ⟨hsoft, T', hw, hnr, by simpa [Q, hD, T0] using hvars, by simpa [Q, hD, T0] using heqs,
    edgePolytope_eq_convexHull_binary Q T', hproj⟩

end EightGraphApplications

/-! ## Section 3: Exact `D^{τ+1}` Lower Bound & Refutation of `O(D^τ n)` (`NC4`, `[KK15-E2]`) -/

section TightnessNC4

/-- Two-vertex `K_2` CSP with `D`-element domains, `H = ∅`, and one unconstrained soft edge
constraint on `{0, 1}` (hence `constraintGraph = K_2`, `τ = 1`, `n = 2`). -/
noncomputable abbrev k2NoHardCSP (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (D : ℕ) : CSPInstance 𝕜 where
  n := 2
  dom := fun _ => finDom 𝕜 D
  numHard := 0
  hard := Fin.elim0
  numSoft := 1
  soft := fun _ => pairConstraint 0 1 (fun _ _ => True)

/-- Constraint graph of `k2NoHardCSP 𝕜 D` is `K_2 = ⊤ : SimpleGraph (Fin 2)`. -/
theorem k2NoHardCSP_constraintGraph (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (D : ℕ) : (k2NoHardCSP 𝕜 D).constraintGraph = (⊤ : SimpleGraph (Fin 2)) := by
  ext u v; simp only [CSPInstance.constraintGraph, k2NoHardCSP, SimpleGraph.top_adj]
  constructor
  · intro h; exact h.1
  · intro huv
    refine ⟨huv, Or.inr ⟨0, ?_, ?_⟩⟩
    · have hu : u.val < 2 := u.isLt
      simp only [pairConstraint, Finset.mem_insert, Finset.mem_singleton]
      by_cases h0 : u.val = 0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (by change u.val = 1; omega))
    · have hv : v.val < 2 := v.isLt
      simp only [pairConstraint, Finset.mem_insert, Finset.mem_singleton]
      by_cases h0 : v.val = 0
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext (by change v.val = 1; omega))

/-- Maximal domain size of `k2NoHardCSP 𝕜 D` equals `D`. -/
theorem k2NoHardCSP_maxDomSize (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    (D : ℕ) : (k2NoHardCSP 𝕜 D).maxDomSize = D := by
  simpa [k2NoHardCSP] using maxDomSize_const (by omega : 0 < 2) (finDom 𝕜 D) _ _ _ _

/-- `K_2` admits a 1-bag tree decomposition of width `1`. -/
theorem k2NoHardCSP_exists_td_width_one (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (D : ℕ) :
    ∃ T : TreeDecomp (k2NoHardCSP 𝕜 D).constraintGraph, T.numNodes = 1 ∧ T.width = 1 := by
  let T : TreeDecomp (k2NoHardCSP 𝕜 D).constraintGraph :=
    { numNodes := 1
      tree := ⊥
      isTree := by
        refine ⟨SimpleGraph.Connected.mk fun u v => by rw [Subsingleton.elim u v], ?_⟩
        · intro u c hc
          cases c with
          | nil => exact absurd rfl hc.ne_nil
          | cons hadj _ => exact False.elim hadj
      bag := fun _ => Finset.univ
      cover_vert := fun v => ⟨0, Finset.mem_univ v⟩
      cover_edge := fun u v _ => ⟨0, Finset.mem_univ u, Finset.mem_univ v⟩
      running_inter := fun _ _ _ _ _ v _ _ => Finset.mem_univ v }
  refine ⟨T, rfl, ?_⟩
  unfold TreeDecomp.width
  have h1 : (Finset.univ : Finset (Fin 1)).sup (fun a => (T.bag a).card - 1) =
      (T.bag 0).card - 1 := by
    apply le_antisymm
    · exact Finset.sup_le fun a _ => by rw [Subsingleton.elim a 0]
    · exact Finset.le_sup (f := fun a => (T.bag a).card - 1) (Finset.mem_univ 0)
  rw [h1]; simp [T, Fintype.card_fin]

/-- Exact configuration count `|K(univ)| = D^2` on `k2NoHardCSP 𝕜 D`. -/
theorem k2NoHardCSP_card_configs_univ (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (D : ℕ) :
    (configs (k2NoHardCSP 𝕜 D) Finset.univ).card = D ^ 2 := by
  rw [card_configs_eq_of_no_hard _ rfl]
  simp [k2NoHardCSP, Finset.prod_const, Fintype.card_fin]

/-- **Universal `D^2` Lower Bound on Every Tree Decomposition (`[KK15-E2]`):**
Every tree decomposition `T` of `k2NoHardCSP 𝕜 D` has a bag equal to `{0, 1}`, forcing at least
`D^2 = D^{τ+1}` LP variables in `EdgeVarIdx`. -/
theorem k2NoHardCSP_edgeVarIdx_ge_sq (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (D : ℕ) (T : TreeDecomp (k2NoHardCSP 𝕜 D).constraintGraph) :
    D ^ 2 ≤ Fintype.card (EdgeVarIdx (k2NoHardCSP 𝕜 D) T) := by
  have hadj : (k2NoHardCSP 𝕜 D).constraintGraph.Adj 0 1 := by
    rw [k2NoHardCSP_constraintGraph]; simp [SimpleGraph.top_adj]
  obtain ⟨a, h0, h1⟩ := T.cover_edge 0 1 hadj
  have hbag : T.bag a = Finset.univ := by
    ext v; simp only [Finset.mem_univ, iff_true]
    have hv : v.val < 2 := v.isLt
    by_cases hv0 : v.val = 0
    · exact (Fin.ext hv0 : v = 0) ▸ h0
    · exact (Fin.ext (by change v.val = 1; omega) : v = 1) ▸ h1
  rw [← k2NoHardCSP_card_configs_univ 𝕜 D, ← hbag]
  unfold EdgeVarIdx BagTreeVarIdx
  rw [Fintype.card_sigma]
  have ha : (configs (k2NoHardCSP 𝕜 D) (T.bag a)).card =
      Fintype.card {K // K ∈ configs (k2NoHardCSP 𝕜 D) (T.bag a)} :=
    (Fintype.card_coe _).symm
  rw [ha]
  exact Finset.single_le_sum
    (f := fun i => Fintype.card {K // K ∈ configs (k2NoHardCSP 𝕜 D) ((toBagTree T).bag i)})
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)

/-- **Universal `D^2` Lower Bound on Every Nice Tree Decomposition (`[KK15-E2]`):**
Every nice tree decomposition `N` of `k2NoHardCSP 𝕜 D` has at least `D^2` LP variables in
`NiceVarIdx`. -/
theorem k2NoHardCSP_niceVarIdx_ge_sq (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (D : ℕ) (N : NiceTreeDecomp (k2NoHardCSP 𝕜 D).constraintGraph) :
    D ^ 2 ≤ Fintype.card (NiceVarIdx (k2NoHardCSP 𝕜 D) N.tree) := by
  rw [Fintype.card_congr (niceToEdgeIdxEquiv (k2NoHardCSP 𝕜 D) N)]
  exact k2NoHardCSP_edgeVarIdx_ge_sq 𝕜 D N.toTreeDecomp

/-- **`NC4` Tightness Witness & Universal Refutation of `O(D^τ n)` (`[KK15-E2]`):**
On `K_2` (`n = 2`, treewidth `τ = 1`),
1. At `D = 6`, every TD and nice TD requires `≥ 36 > 24 = 2 · 6^1 · 2` variables;
2. For every constant `C : ℕ`, choosing `D = 2 C + 1` yields a treewidth-`1` CSP where every TD
   and nice TD strictly exceeds `C · D^1 · n` variables, refuting `O(D^τ n)` for unbounded `D`. -/
theorem kk15_nc4_refutes_D_pow_tau_n (𝕜 : Type*) [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] :
    (∀ T : TreeDecomp (k2NoHardCSP 𝕜 6).constraintGraph,
      2 * 6 ^ 1 * (k2NoHardCSP 𝕜 6).n < Fintype.card (EdgeVarIdx (k2NoHardCSP 𝕜 6) T)) ∧
    (∀ N : NiceTreeDecomp (k2NoHardCSP 𝕜 6).constraintGraph,
      2 * 6 ^ 1 * (k2NoHardCSP 𝕜 6).n < Fintype.card (NiceVarIdx (k2NoHardCSP 𝕜 6) N.tree)) ∧
    (∀ C : ℕ, ∃ D : ℕ, 1 ≤ D ∧
      (∃ T : TreeDecomp (k2NoHardCSP 𝕜 D).constraintGraph, T.width = 1) ∧
      (∀ T : TreeDecomp (k2NoHardCSP 𝕜 D).constraintGraph,
        C * D ^ 1 * (k2NoHardCSP 𝕜 D).n < Fintype.card (EdgeVarIdx (k2NoHardCSP 𝕜 D) T)) ∧
      (∀ N : NiceTreeDecomp (k2NoHardCSP 𝕜 D).constraintGraph,
        C * D ^ 1 * (k2NoHardCSP 𝕜 D).n < Fintype.card (NiceVarIdx (k2NoHardCSP 𝕜 D) N.tree))) := by
  refine ⟨fun T => ?_, fun N => ?_, fun C => ?_⟩
  · have h := k2NoHardCSP_edgeVarIdx_ge_sq 𝕜 6 T
    change 2 * 6 ^ 1 * 2 < _; omega
  · have h := k2NoHardCSP_niceVarIdx_ge_sq 𝕜 6 N
    change 2 * 6 ^ 1 * 2 < _; omega
  · refine ⟨2 * C + 1, by omega, ?_, fun T => ?_, fun N => ?_⟩
    · obtain ⟨T, _, hw⟩ := k2NoHardCSP_exists_td_width_one 𝕜 (2 * C + 1)
      exact ⟨T, hw⟩
    · have h := k2NoHardCSP_edgeVarIdx_ge_sq 𝕜 (2 * C + 1) T
      have hgt : C * (2 * C + 1) ^ 1 * 2 < (2 * C + 1) ^ 2 := by nlinarith
      exact lt_of_lt_of_le hgt h
    · have h := k2NoHardCSP_niceVarIdx_ge_sq 𝕜 (2 * C + 1) N
      have hgt : C * (2 * C + 1) ^ 1 * 2 < (2 * C + 1) ^ 2 := by nlinarith
      exact lt_of_lt_of_le hgt h

end TightnessNC4

end PNP.KK15GraphApplicationsAndTightnessTheorem
