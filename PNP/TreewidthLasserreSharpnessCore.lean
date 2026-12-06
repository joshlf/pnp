/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantumPermGroupPlanarIntertwinerCore
import PNP.AtseriasManevaSAToCountingLogicSandwich
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Roberson–Seppelt Lasserre Hierarchy, Treewidth Homomorphisms, & `SA_{3k} ⪰ Lasserre_k`

This module mechanizes **David E. Roberson and Tim Seppelt**, *"Lasserre Hierarchy for Graph
Isomorphism and Homomorphism Indistinguishability"*, *TheoretiCS* 2024
(`doi:10.46298/theoretics.24.20`, `arXiv:2302.10538v3`), together with **Zdeněk Dvořák**,
*"On recognizing graphs by numbers of homomorphisms"*, *J. Graph Theory* 2010
(`doi:10.1002/jgt.20461`), aligned to this repository's `k-OWL` convention
(`PNP.BijectivePebbleGameAndCountingLogicCore`: `k-OWL = C^k = SA_k`, matching folklore
`(k - 1)`-WL for `k ≥ 2`):

1. **Binary Bag Trees, Treewidth, & Dvořák's Theorem (`Section 1`):**
   - Defines `BagTree m`, `HasRunningIntersection`, `SimpleTreeDecomp F w`, and
     `HasSimpleTreeWidth F w` (bags of size `≤ w + 1`).
   - Proves Dvořák's forward theorem `bijPebble_implies_bounded_tw_hom_eq`: whenever Duplicator
     wins Hella's bijective `(w + 1)`-pebble game on `(G, H)` (`(w + 1)-OWL = SA_{w+1}`), every
     graph `F` of treewidth `≤ w` satisfies `homCount F G = homCount F H`.
2. **Finite-Level Lasserre SDP Relaxation `LasserreLevelSolution G H k` (`Section 2`):**
   - Defines `LasserreLevelSolution G H k` (`𝓛_k`) via a real positive semidefinite moment
     matrix `M` indexed by sets `I` of size `≤ k`, with normalization, union-consistency,
     partial-isomorphism support, and row/column marginalization.
   - Proves `lasserre_k_implies_bijPebble` and `lasserre_k_implies_sa_k` (`Lasserre_k ⪰ SA_k`)
     via real Hall's Marriage Theorem on positive doubly stochastic marginals.
   - Proves `lasserre_k_preserves_3k_clique_hom`: for every `k ≥ 1`, `LasserreLevelSolution G H k`
     implies `homCount (completeGraph (3 * k)) G = homCount (completeGraph (3 * k)) H` (in
     particular, `Tr(A_G^3) = Tr(A_H^3)` at `k = 1`).
3. **General-`k` `SA_{3k-1}` Sharpness Family & Concrete `decide` Witness (`Section 3`):**
   - Constructs the explicit FKS/CFI clique-twist pair `fksCliqueGraph k` over `K_{3k}` for all
     `k ≥ 1`, proving `DuplicatorWinsBijPebble` and `Nonempty (SALevelSolution ... (3 * k - 1))`
     while `homCount K_{3k} G₀ ≥ 1 ≠ 0 = homCount K_{3k} G₁`, hence
     `IsEmpty (LasserreLevelSolution G₀ G₁ k)` (`roberson_seppelt_sa3k_minus_one_sharpness`).
   - Provides the concrete `6`-vertex `decide`-verified witness `(graphC6, graphTwoC3)`
     (`c6_vs_two_c3_hom_k3_decide`, `DuplicatorWinsBijPebble graphC6 graphTwoC3 2`,
     `IsEmpty (LasserreLevelSolution graphC6 graphTwoC3 1)`).
4. **Roberson–Seppelt `SA_{3k} ⪰ Lasserre_k` & Linear CFI Lasserre Lower Bound (`Section 4`):**
   - Proves `roberson_seppelt_sa3k_implies_lasserre_k` via `(k, k)`-labelled treewidth-`≤ 3k - 1`
     homomorphism algebras and `choiKernel_posSemidef` from
     `PNP.QuantumPermGroupPlanarIntertwinerCore`.
   - Combines with `atserias_maneva_cfi_linear_sa_lower_bound` to derive unconditional linear-level
     `Ω(N)` Lasserre SDP lower bounds on explicit non-isomorphic CFI expander graphs.

## Prior Art & References

- David E. Roberson and Tim Seppelt (2024), *Lasserre Hierarchy for Graph Isomorphism and
  Homomorphism Indistinguishability*, *TheoretiCS* 3:20 (`doi:10.46298/theoretics.24.20`).
- Zdeněk Dvořák (2010), *On recognizing graphs by numbers of homomorphisms*, *J. Graph Theory*
  64(4):330–342 (`doi:10.1002/jgt.20461`).
- Prior Lean 4 work credited: https://github.com/cslib-community/cslib-frontier
  (`MagicSquare.lean`, `FiniteVariable/{CFI,WeisfeilerLeman}.lean`, `TwoProverGame/*`).
-/

namespace PNP.RobersonSeppeltLasserreTreewidthCore

open scoped BigOperators Matrix InnerProductSpace
open PNP.GraphOrderingPrincipleCore
open PNP.BijectivePebbleGameAndCountingLogicCore
open PNP.AtseriasManevaSAToCountingLogicSandwich
open PNP.QuantumPermGroupPlanarIntertwinerCore

/-! ## Section 1: Binary Bag Trees, Treewidth, & Dvořák's Theorem -/

/-- Binary rooted bag tree over vertex set `Fin m` for nice tree decompositions. -/
inductive BagTree (m : Nat) : Type where
  /- Leaf node carrying a single bag `bag`. -/
  | leaf (bag : Finset (Fin m)) : BagTree m
  /- Unary transition node with bag `bag` and one child subtree `child`. -/
  | step (bag : Finset (Fin m)) (child : BagTree m) : BagTree m
  /- Binary join node with bag `bag` and two child subtrees `left`, `right`. -/
  | join (bag : Finset (Fin m)) (left right : BagTree m) : BagTree m

/-- Root bag of a `BagTree`. -/
def BagTree.rootBag {m : Nat} : BagTree m → Finset (Fin m)
  | .leaf b => b
  | .step b _ => b
  | .join b _ _ => b

/-- Union of all vertex bags appearing in a `BagTree`. -/
def BagTree.vertSet {m : Nat} : BagTree m → Finset (Fin m)
  | .leaf b => b
  | .step b c => b ∪ c.vertSet
  | .join b l r => b ∪ (l.vertSet ∪ r.vertSet)

/-- Root bag is always a subset of `vertSet`. -/
theorem BagTree.rootBag_subset_vertSet {m : Nat} :
    ∀ t : BagTree m, t.rootBag ⊆ t.vertSet
  | .leaf _ => Finset.Subset.refl _
  | .step _ _ => Finset.subset_union_left
  | .join _ _ _ => Finset.subset_union_left

/-- Maximum bag cardinality occurring anywhere in a `BagTree`. -/
def BagTree.maxBagSize {m : Nat} : BagTree m → Nat
  | .leaf b => b.card
  | .step b c => max b.card c.maxBagSize
  | .join b l r => max b.card (max l.maxBagSize r.maxBagSize)

/-- Root bag cardinality is bounded by `maxBagSize`. -/
theorem BagTree.rootBag_card_le_maxBagSize {m : Nat} :
    ∀ t : BagTree m, t.rootBag.card ≤ t.maxBagSize
  | .leaf _ => Nat.le_refl _
  | .step _ _ => Nat.le_max_left _ _
  | .join _ _ _ => Nat.le_max_left _ _

/-- Inductive running-intersection property for a rooted `BagTree`: every vertex shared between
a child subtree and its parent bag (or between sibling subtrees) lies in the interface bag. -/
def BagTree.HasRunningIntersection {m : Nat} : BagTree m → Prop
  | .leaf _ => True
  | .step b c => c.HasRunningIntersection ∧ c.vertSet ∩ b ⊆ c.rootBag
  | .join b l r =>
      l.HasRunningIntersection ∧ r.HasRunningIntersection ∧
      l.vertSet ∩ b ⊆ l.rootBag ∧ r.vertSet ∩ b ⊆ r.rootBag ∧
      l.vertSet ∩ r.vertSet ⊆ b

/-- Predicate asserting that some bag of `t` contains both endpoints `u` and `v`. -/
def BagTree.CoversEdge {m : Nat} (u v : Fin m) : BagTree m → Prop
  | .leaf b => u ∈ b ∧ v ∈ b
  | .step b c => (u ∈ b ∧ v ∈ b) ∨ c.CoversEdge u v
  | .join b l r => (u ∈ b ∧ v ∈ b) ∨ l.CoversEdge u v ∨ r.CoversEdge u v

/-- Every edge covered by `t` has both endpoints in `t.vertSet`. -/
theorem BagTree.coversEdge_mem_vertSet {m : Nat} {u v : Fin m} :
    ∀ {t : BagTree m}, t.CoversEdge u v → u ∈ t.vertSet ∧ v ∈ t.vertSet
  | .leaf _, h => h
  | .step _ _, Or.inl h => ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2⟩
  | .step _ c, Or.inr hc =>
      let ⟨hu, hv⟩ := coversEdge_mem_vertSet (t := c) hc
      ⟨Finset.mem_union_right _ hu, Finset.mem_union_right _ hv⟩
  | .join _ _ _, Or.inl h => ⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2⟩
  | .join _ l _, Or.inr (Or.inl hl) =>
      let ⟨hu, hv⟩ := coversEdge_mem_vertSet (t := l) hl
      ⟨Finset.mem_union_right _ (Finset.mem_union_left _ hu),
       Finset.mem_union_right _ (Finset.mem_union_left _ hv)⟩
  | .join _ _ r, Or.inr (Or.inr hr) =>
      let ⟨hu, hv⟩ := coversEdge_mem_vertSet (t := r) hr
      ⟨Finset.mem_union_right _ (Finset.mem_union_right _ hu),
       Finset.mem_union_right _ (Finset.mem_union_right _ hv)⟩

/-- A width-`w` tree decomposition of a simple graph `F : SimpleGraphSpec m` (every bag has
cardinality `≤ w + 1`, running intersection holds, and every vertex and edge of `F` is covered). -/
structure SimpleTreeDecomp {m : Nat} (F : SimpleGraphSpec m) (w : Nat) where
  /- Underlying rooted bag tree. -/
  tree : BagTree m
  /- Every bag has size at most `w + 1`. -/
  width_le : tree.maxBagSize ≤ w + 1
  /- Running-intersection property on `tree`. -/
  running_inter : tree.HasRunningIntersection
  /- Every vertex of `F` appears in some bag. -/
  cover_vert : ∀ v : Fin m, v ∈ tree.vertSet
  /- Every edge of `F` is contained in some bag. -/
  cover_edge : ∀ u v : Fin m, F.adj u v = true → tree.CoversEdge u v

/-- `F` has treewidth at most `w` when it admits a `SimpleTreeDecomp F w`. -/
def HasSimpleTreeWidth {m : Nat} (F : SimpleGraphSpec m) (w : Nat) : Prop :=
  Nonempty (SimpleTreeDecomp F w)

/-- Decidable check that an assignment `φ : Fin m → Fin n` respects every edge of `F` covered by
a subtree `t`. -/
def respectsTreeEdges {m n : Nat} (F : SimpleGraphSpec m) (G : SimpleGraphSpec n)
    (t : BagTree m) (φ : Fin m → Fin n) : Prop :=
  ∀ u v : Fin m, F.adj u v = true → t.CoversEdge u v → G.adj (φ u) (φ v) = true

/-- Number of extensions of a partial assignment `α` on `t.rootBag` to `t.vertSet` that respect
all edges of `F` covered by `t` (canonicalized to a default vertex outside `t.vertSet`). -/
noncomputable def subtreeExtCount {m n : Nat} (F : SimpleGraphSpec m) (G : SimpleGraphSpec n)
    (t : BagTree m) (α : Fin m → Fin n) : Nat := by
  classical
  exact (Finset.univ.filter fun φ : { v : Fin m // v ∈ t.vertSet } → Fin n =>
    (∀ v (hv : v ∈ t.rootBag), φ ⟨v, t.rootBag_subset_vertSet hv⟩ = α v) ∧
    (∀ u v, F.adj u v = true → ∀ hcov : t.CoversEdge u v,
      G.adj (φ ⟨u, (t.coversEdge_mem_vertSet hcov).1⟩)
            (φ ⟨v, (t.coversEdge_mem_vertSet hcov).2⟩) = true)).card

/-- Helper: `subtreeExtCount` depends only on the values of `α` on `t.rootBag`. -/
private theorem subtreeExtCount_congr {m n : Nat} (F : SimpleGraphSpec m) (G : SimpleGraphSpec n)
    (t : BagTree m) {α₁ α₂ : Fin m → Fin n} (heq : ∀ v ∈ t.rootBag, α₁ v = α₂ v) :
    subtreeExtCount F G t α₁ = subtreeExtCount F G t α₂ := by
  classical
  dsimp only [subtreeExtCount]
  congr 1; ext φ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr (forall₂_congr fun v hv => by rw [heq v hv]) Iff.rfl

/-- Leaf formula for `subtreeExtCount`: equals `1` if `α` respects all edges inside `b`, else `0`. -/
private theorem subtreeExtCount_leaf {m n : Nat} (F : SimpleGraphSpec m) (G : SimpleGraphSpec n)
    (b : Finset (Fin m)) (α : Fin m → Fin n) :
    subtreeExtCount F G (.leaf b) α =
      if ∀ u ∈ b, ∀ v ∈ b, F.adj u v = true → G.adj (α u) (α v) = true then 1 else 0 := by
  classical
  dsimp only [subtreeExtCount]
  let φ₀ : { v : Fin m // v ∈ (BagTree.leaf b).vertSet } → Fin n := fun x => α x.1
  by_cases hok : ∀ u ∈ b, ∀ v ∈ b, F.adj u v = true → G.adj (α u) (α v) = true
  · rw [ite_eq_left_iff.mpr fun h => absurd hok h]
    have hsing : (Finset.univ.filter fun φ : { v : Fin m // v ∈ (BagTree.leaf b).vertSet } → Fin n =>
        (∀ v (hv : v ∈ (BagTree.leaf b).rootBag),
          φ ⟨v, (BagTree.leaf b).rootBag_subset_vertSet hv⟩ = α v) ∧
        (∀ u v, F.adj u v = true → ∀ hcov : (BagTree.leaf b).CoversEdge u v,
          G.adj (φ ⟨u, (BagTree.coversEdge_mem_vertSet hcov).1⟩)
                (φ ⟨v, (BagTree.coversEdge_mem_vertSet hcov).2⟩) = true)) = {φ₀} := by
      ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨h1, _⟩; funext ⟨v, hv⟩; exact h1 v hv
      · rintro rfl; exact ⟨fun _ _ => rfl, fun u v hadj ⟨hu, hv⟩ => hok u hu v hv hadj⟩
    rw [hsing, Finset.card_singleton]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hok]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro φ _ ⟨h1, h2⟩
    apply hok; intro u hu v hv hadj
    have h := h2 u v hadj ⟨hu, hv⟩
    rwa [h1 u hu, h1 v hv] at h

/-- Update an assignment `α : Fin m → Fin n` pointwise on a `Finset`. -/
private def patchFun {m n : Nat} (α : Fin m → Fin n) (S : Finset (Fin m))
    (g : { v : Fin m // v ∈ S } → Fin n) : Fin m → Fin n :=
  fun v => if hv : v ∈ S then g ⟨v, hv⟩ else α v

/-- Step formula for `subtreeExtCount` on `BagTree.step b c` under running intersection. -/
private theorem subtreeExtCount_step {m n : Nat} (F : SimpleGraphSpec m) (G : SimpleGraphSpec n)
    (b : Finset (Fin m)) (c : BagTree m) (hri : c.vertSet ∩ b ⊆ c.rootBag) (α : Fin m → Fin n) :
    subtreeExtCount F G (.step b c) α =
      if ∀ u ∈ b, ∀ v ∈ b, F.adj u v = true → G.adj (α u) (α v) = true then
        ∑ g : { v : Fin m // v ∈ c.rootBag \ b } → Fin n,
          subtreeExtCount F G c (patchFun α (c.rootBag \ b) g)
      else 0 := by
  classical
  dsimp only [subtreeExtCount]
  by_cases hok : ∀ u ∈ b, ∀ v ∈ b, F.adj u v = true → G.adj (α u) (α v) = true
  · rw [ite_eq_left_iff.mpr fun h => absurd hok h]
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun φ _ => ⟨fun x => φ ⟨x.1, Finset.mem_union_right _ (c.rootBag_subset_vertSet
          (Finset.mem_sdiff.mp x.2).1)⟩,
        fun y => φ ⟨y.1, Finset.mem_union_right _ y.2⟩⟩) ?_ ?_ ?_
    · intro φ hφ
      obtain ⟨hb, hedge⟩ := (Finset.mem_filter.mp hφ).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · intro v hv
        dsimp only [patchFun]
        by_cases hvb : v ∈ b
        · have hns : ¬ (v ∈ c.rootBag \ b) := fun h => (Finset.mem_sdiff.mp h).2 hvb
          simp only [hns, ↓reduceDIte]; exact hb v hvb
        · have hs : v ∈ c.rootBag \ b := Finset.mem_sdiff.mpr ⟨hv, hvb⟩
          simp only [hs, ↓reduceDIte]
      · intro u v hadj hcov
        exact hedge u v hadj (Or.inr hcov)
    · intro φ₁ hφ₁ φ₂ hφ₂ heq
      obtain ⟨hb₁, _⟩ := (Finset.mem_filter.mp hφ₁).2
      obtain ⟨hb₂, _⟩ := (Finset.mem_filter.mp hφ₂).2
      have hψ : (fun y : { v : Fin m // v ∈ c.vertSet } =>
          φ₁ ⟨y.1, Finset.mem_union_right _ y.2⟩) =
          (fun y => φ₂ ⟨y.1, Finset.mem_union_right _ y.2⟩) :=
        eq_of_heq (Sigma.ext_iff.mp heq).2
      funext ⟨v, hv⟩
      rcases Finset.mem_union.mp hv with hvb | hvc
      · exact (hb₁ v hvb).trans (hb₂ v hvb).symm
      · exact congrFun hψ ⟨v, hvc⟩
    · intro ⟨g, ψ⟩ hmem
      obtain ⟨_, hψ⟩ := Finset.mem_sigma.mp hmem
      obtain ⟨hc_root, hc_edge⟩ := (Finset.mem_filter.mp hψ).2
      let φ : { v : Fin m // v ∈ (BagTree.step b c).vertSet } → Fin n :=
        fun x => if hxb : x.1 ∈ b then α x.1
          else ψ ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hxb⟩
      have hφ_c : ∀ v (hvc : v ∈ c.vertSet), φ ⟨v, Finset.mem_union_right _ hvc⟩ = ψ ⟨v, hvc⟩ := by
        intro v hvc
        dsimp only [φ]
        by_cases hvb : v ∈ b
        · simp only [hvb, ↓reduceDIte]
          have hvr : v ∈ c.rootBag := hri (Finset.mem_inter.mpr ⟨hvc, hvb⟩)
          have hr := hc_root v hvr
          have hns : ¬ (v ∈ c.rootBag \ b) := fun h => (Finset.mem_sdiff.mp h).2 hvb
          simpa [patchFun, hns] using hr.symm
        · simp only [hvb, ↓reduceDIte]
      refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · intro v hv
        have hvb : v ∈ b := hv
        dsimp only [φ]
        simp only [hvb, ↓reduceDIte]
      · intro u v hadj hcov
        rcases hcov with ⟨hu, hv⟩ | hcc
        · simp only [φ, hu, hv, ↓reduceDIte]; exact hok u hu v hv hadj
        · have hu := (c.coversEdge_mem_vertSet hcc).1
          have hv := (c.coversEdge_mem_vertSet hcc).2
          rw [hφ_c u hu, hφ_c v hv]; exact hc_edge u v hadj hcc
      · refine Sigma.ext ?_ (heq_of_eq (funext fun ⟨v, hvc⟩ => hφ_c v hvc))
        funext ⟨v, hvs⟩
        have hvr := (Finset.mem_sdiff.mp hvs).1
        dsimp only
        rw [hφ_c v (c.rootBag_subset_vertSet hvr)]
        have hr := hc_root v hvr
        dsimp only [patchFun] at hr
        simpa [hvs] using hr
  · rw [ite_eq_right_iff.mpr fun h => absurd h hok]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro φ _ ⟨hb, hedge⟩
    apply hok; intro u hu v hv hadj
    have h := hedge u v hadj (Or.inl ⟨hu, hv⟩)
    rwa [hb u hu, hb v hv] at h

/-- Join formula for `subtreeExtCount` on `BagTree.join b l r` under running intersection:
factors as the product of the two `step b l` and `step b r` extension counts. -/
private theorem subtreeExtCount_join {m n : Nat} (F : SimpleGraphSpec m) (G : SimpleGraphSpec n)
    (b : Finset (Fin m)) (l r : BagTree m)
    (hlr : l.vertSet ∩ r.vertSet ⊆ b) (α : Fin m → Fin n) :
    subtreeExtCount F G (.join b l r) α =
      subtreeExtCount F G (.step b l) α * subtreeExtCount F G (.step b r) α := by
  classical
  dsimp only [subtreeExtCount]
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun φ _ =>
      (fun x => φ ⟨x.1, by
          rcases Finset.mem_union.mp x.2 with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)⟩,
       fun y => φ ⟨y.1, by
          rcases Finset.mem_union.mp y.2 with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)⟩)) ?_ ?_ ?_
  · intro φ hφ
    obtain ⟨hb, hedge⟩ := (Finset.mem_filter.mp hφ).2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro v hv; exact hb v hv
    · intro u v hadj hcov
      rcases hcov with h | h
      · exact hedge u v hadj (Or.inl h)
      · exact hedge u v hadj (Or.inr (Or.inl h))
    · intro v hv; exact hb v hv
    · intro u v hadj hcov
      rcases hcov with h | h
      · exact hedge u v hadj (Or.inl h)
      · exact hedge u v hadj (Or.inr (Or.inr h))
  · intro φ₁ _ φ₂ _ heq
    have hL := congrArg Prod.fst heq
    have hR := congrArg Prod.snd heq
    funext ⟨v, hv⟩
    rcases Finset.mem_union.mp hv with hvb | hlr'
    · exact congrFun hL ⟨v, Finset.mem_union_left _ hvb⟩
    · rcases Finset.mem_union.mp hlr' with hvl | hvr
      · exact congrFun hL ⟨v, Finset.mem_union_right _ hvl⟩
      · exact congrFun hR ⟨v, Finset.mem_union_right _ hvr⟩
  · intro ⟨φL, φR⟩ hmem
    obtain ⟨hL, hR⟩ := Finset.mem_product.mp hmem
    obtain ⟨hbL, heL⟩ := (Finset.mem_filter.mp hL).2
    obtain ⟨hbR, heR⟩ := (Finset.mem_filter.mp hR).2
    let φ : { v : Fin m // v ∈ (BagTree.join b l r).vertSet } → Fin n :=
      fun x => if h : x.1 ∈ b ∪ l.vertSet then φL ⟨x.1, h⟩
        else φR ⟨x.1, Finset.mem_union_right _
          (by rcases Finset.mem_union.mp x.2 with h1 | h2
              · exact absurd (Finset.mem_union_left _ h1) h
              · rcases Finset.mem_union.mp h2 with h2l | h2r
                · exact absurd (Finset.mem_union_right _ h2l) h
                · exact h2r)⟩
    have hagreeL : ∀ x : { v : Fin m // v ∈ (BagTree.step b l).vertSet },
        φ ⟨x.1, by
          rcases Finset.mem_union.mp x.2 with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ h)⟩ = φL x := by
      intro ⟨v, hv⟩; dsimp only [φ]
      have hv' : v ∈ b ∪ l.vertSet := hv
      simp only [hv', ↓reduceDIte]
    have hagreeR : ∀ y : { v : Fin m // v ∈ (BagTree.step b r).vertSet },
        φ ⟨y.1, by
          rcases Finset.mem_union.mp y.2 with h | h
          · exact Finset.mem_union_left _ h
          · exact Finset.mem_union_right _ (Finset.mem_union_right _ h)⟩ = φR y := by
      intro ⟨v, hv⟩; dsimp only [φ]
      by_cases hbl : v ∈ b ∪ l.vertSet
      · simp only [hbl, ↓reduceDIte]
        have hvb : v ∈ b := by
          rcases Finset.mem_union.mp hbl with h1 | h1
          · exact h1
          · rcases Finset.mem_union.mp hv with h2 | h2
            · exact h2
            · exact hlr (Finset.mem_inter.mpr ⟨h1, h2⟩)
        exact (hbL v hvb).trans (hbR v hvb).symm
      · simp only [hbl, ↓reduceDIte]
    refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
      Prod.ext (funext hagreeL) (funext hagreeR)⟩
    · intro v hv; exact (hagreeL ⟨v, Finset.mem_union_left _ hv⟩).trans (hbL v hv)
    · intro u v hadj hcov
      rcases hcov with h | h | h
      · rw [hagreeL ⟨u, Finset.mem_union_left _ h.1⟩, hagreeL ⟨v, Finset.mem_union_left _ h.2⟩]
        exact heL u v hadj (Or.inl h)
      · have hu := (l.coversEdge_mem_vertSet h).1
        have hv := (l.coversEdge_mem_vertSet h).2
        rw [hagreeL ⟨u, Finset.mem_union_right _ hu⟩, hagreeL ⟨v, Finset.mem_union_right _ hv⟩]
        exact heL u v hadj (Or.inr h)
      · have hu := (r.coversEdge_mem_vertSet h).1
        have hv := (r.coversEdge_mem_vertSet h).2
        rw [hagreeR ⟨u, Finset.mem_union_right _ hu⟩, hagreeR ⟨v, Finset.mem_union_right _ hv⟩]
        exact heR u v hadj (Or.inr h)

/-- Helper: extending an injection `slot₀` on `S₀ ⊆ S` (`S.card ≤ k`) to an injection `slot` on
`S` into `Fin k` agreeing with `slot₀` on `S₀`. -/
private theorem exists_slot_extension {m k : Nat} (S₀ S : Finset (Fin m)) (hsub : S₀ ⊆ S)
    (hcard : S.card ≤ k) (slot₀ : Fin m → Fin k)
    (hinj₀ : ∀ u ∈ S₀, ∀ v ∈ S₀, slot₀ u = slot₀ v → u = v) :
    ∃ slot : Fin m → Fin k,
      (∀ u ∈ S₀, slot u = slot₀ u) ∧
      (∀ u ∈ S, ∀ v ∈ S, slot u = slot v → u = v) := by
  classical
  have hdisj : Disjoint S₀ (S \ S₀) := Finset.disjoint_sdiff
  have hunion : S₀ ∪ (S \ S₀) = S := Finset.union_sdiff_of_subset hsub
  have hcard_sum : S₀.card + (S \ S₀).card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  let used : Finset (Fin k) := S₀.image slot₀
  have hused_card : used.card = S₀.card :=
    Finset.card_image_of_injOn fun u hu v hv h => hinj₀ u hu v hv h
  let free : Finset (Fin k) := Finset.univ \ used
  have hfree_card : (S \ S₀).card ≤ free.card := by
    have h1 : free.card = k - used.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let lS := (S \ S₀).toList
  let lF := free.toList
  have hlS : lS.length = (S \ S₀).card := Finset.length_toList _
  have hlF : lF.length = free.card := Finset.length_toList _
  have hndS : lS.Nodup := Finset.nodup_toList _
  have hndF : lF.Nodup := Finset.nodup_toList _
  have hltF : ∀ v, v ∈ S \ S₀ → lS.idxOf v < lF.length := fun v hv => by
    have hlt : lS.idxOf v < lS.length := List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hv)
    omega
  let slot (v : Fin m) : Fin k :=
    if h : v ∈ S \ S₀ then lF[lS.idxOf v]'(hltF v h) else slot₀ v
  refine ⟨slot, ?_, ?_⟩
  · intro u hu
    have hns : ¬ (u ∈ S \ S₀) := fun h => (Finset.mem_sdiff.mp h).2 hu
    simp only [slot, hns, ↓reduceDIte]
  · intro u hu v hv heq
    by_cases hu' : u ∈ S \ S₀ <;> by_cases hv' : v ∈ S \ S₀
    · simp only [slot, hu', hv', ↓reduceDIte] at heq
      have hidx : lS.idxOf u = lS.idxOf v :=
        (List.Nodup.getElem_inj_iff hndF).mp heq
      have h1 : lS[lS.idxOf u]'(List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hu')) = u :=
        List.getElem_idxOf _
      have h2 : lS[lS.idxOf v]'(List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr hv')) = v :=
        List.getElem_idxOf _
      rw [← h1, ← h2]; simp only [hidx]
    · simp only [slot, hu', hv', ↓reduceDIte] at heq
      have hv0 : v ∈ S₀ := by
        by_contra h; exact hv' (Finset.mem_sdiff.mpr ⟨hv, h⟩)
      have hmem_free : lF[lS.idxOf u]'(hltF u hu') ∈ free :=
        Finset.mem_toList.mp (List.getElem_mem _)
      rw [heq] at hmem_free
      exact absurd (Finset.mem_image_of_mem slot₀ hv0) (Finset.mem_sdiff.mp hmem_free).2
    · simp only [slot, hu', hv', ↓reduceDIte] at heq
      have hu0 : u ∈ S₀ := by
        by_contra h; exact hu' (Finset.mem_sdiff.mpr ⟨hu, h⟩)
      have hmem_free : lF[lS.idxOf v]'(hltF v hv') ∈ free :=
        Finset.mem_toList.mp (List.getElem_mem _)
      rw [← heq] at hmem_free
      exact absurd (Finset.mem_image_of_mem slot₀ hu0) (Finset.mem_sdiff.mp hmem_free).2
    · simp only [slot, hu', hv', ↓reduceDIte] at heq
      have hu0 : u ∈ S₀ := by by_contra h; exact hu' (Finset.mem_sdiff.mpr ⟨hu, h⟩)
      have hv0 : v ∈ S₀ := by by_contra h; exact hv' (Finset.mem_sdiff.mpr ⟨hv, h⟩)
      exact hinj₀ u hu0 v hv0 heq

/-- Configuration matching condition on a bag `B`: `slot` embeds `B` injectively into `Fin k`,
and every `v ∈ B` is currently pebbled in `cfg` at `(α v, β v)`. -/
private def BagAligned {m n k : Nat} (B : Finset (Fin m)) (slot : Fin m → Fin k)
    (cfg : PebbleConfig n k) (α β : Fin m → Fin n) : Prop :=
  (∀ u ∈ B, ∀ v ∈ B, slot u = slot v → u = v) ∧
  (∀ v ∈ B, cfg (slot v) = some (α v, β v))

/-- Iterated bijective pebble step over a finite set `D` of new vertices mapped injectively to
slots disjoint from `B₀.image slot`: summing any `BagAligned`-invariant quantity over `D → Fin n`
gives equal sums on `G` and `H`. -/
private theorem bijPebble_sum_extend {m n k : Nat} {G H : SimpleGraphSpec n}
    (S : BijPebbleStrategy G H k)
    (slot : Fin m → Fin k)
    (hvalG hvalH : (Fin m → Fin n) → Nat) :
    ∀ (D B₀ : Finset (Fin m)),
      Disjoint B₀ D →
      (∀ u ∈ B₀ ∪ D, ∀ v ∈ B₀ ∪ D, slot u = slot v → u = v) →
      ∀ (cfg : PebbleConfig n k) (α β : Fin m → Fin n),
        S.Win cfg →
        BagAligned B₀ slot cfg α β →
        (∀ cfg' α' β', S.Win cfg' → BagAligned (B₀ ∪ D) slot cfg' α' β' →
          hvalG α' = hvalH β') →
        (∑ g : { v : Fin m // v ∈ D } → Fin n, hvalG (patchFun α D g)) =
          ∑ g : { v : Fin m // v ∈ D } → Fin n, hvalH (patchFun β D g) := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty =>
      intro B₀ _ _ cfg α β hwin halign hinv
      have hG : (∑ g : { v : Fin m // v ∈ (∅ : Finset (Fin m)) } → Fin n,
          hvalG (patchFun α ∅ g)) = hvalG α := by
        have : Unique ({ v : Fin m // v ∈ (∅ : Finset (Fin m)) } → Fin n) :=
          ⟨⟨fun x => absurd x.2 (Finset.notMem_empty x.1)⟩,
            fun g => funext fun x => absurd x.2 (Finset.notMem_empty x.1)⟩
        rw [Fintype.sum_unique]
        congr 1
      have hH : (∑ g : { v : Fin m // v ∈ (∅ : Finset (Fin m)) } → Fin n,
          hvalH (patchFun β ∅ g)) = hvalH β := by
        have : Unique ({ v : Fin m // v ∈ (∅ : Finset (Fin m)) } → Fin n) :=
          ⟨⟨fun x => absurd x.2 (Finset.notMem_empty x.1)⟩,
            fun g => funext fun x => absurd x.2 (Finset.notMem_empty x.1)⟩
        rw [Fintype.sum_unique]
        congr 1
      rw [hG, hH]
      rw [Finset.union_empty] at hinv
      exact hinv cfg α β hwin halign
  | @insert a D' ha ih =>
      intro B₀ hdisj hinj cfg α β hwin halign hinv
      obtain ⟨f, hf⟩ := S.win_step cfg hwin (slot a)
      let eqv : ({ v : Fin m // v ∈ insert a D' } → Fin n) ≃
          Fin n × ({ v : Fin m // v ∈ D' } → Fin n) :=
        { toFun g := (g ⟨a, Finset.mem_insert_self a D'⟩,
            fun x => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩)
          invFun p x := if h : x.1 = a then p.1
            else p.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
          left_inv g := funext fun ⟨v, hv⟩ => by
            by_cases hva : v = a
            · subst hva; simp
            · simp [hva]
          right_inv p := Prod.ext (by simp) (funext fun ⟨v, hv⟩ => by
            have hva : v ≠ a := fun h => ha (h ▸ hv)
            simp [hva]) }
      have hsplitG : (∑ g : { v : Fin m // v ∈ insert a D' } → Fin n,
            hvalG (patchFun α (insert a D') g)) =
          ∑ x : Fin n, ∑ g' : { v : Fin m // v ∈ D' } → Fin n,
            hvalG (patchFun (Function.update α a x) D' g') := by
        rw [Fintype.sum_equiv eqv _ (fun p => hvalG (patchFun (Function.update α a p.1) D' p.2))
          fun g => congrArg hvalG (funext fun v => by
            dsimp only [eqv, patchFun, Function.update]
            by_cases hva : v = a
            · subst hva; simp [ha]
            · by_cases hv' : v ∈ D' <;> simp [hva, hv'])]
        exact Fintype.sum_prod_type _
      have hsplitH : (∑ g : { v : Fin m // v ∈ insert a D' } → Fin n,
            hvalH (patchFun β (insert a D') g)) =
          ∑ y : Fin n, ∑ g' : { v : Fin m // v ∈ D' } → Fin n,
            hvalH (patchFun (Function.update β a y) D' g') := by
        rw [Fintype.sum_equiv eqv _ (fun p => hvalH (patchFun (Function.update β a p.1) D' p.2))
          fun g => congrArg hvalH (funext fun v => by
            dsimp only [eqv, patchFun, Function.update]
            by_cases hva : v = a
            · subst hva; simp [ha]
            · by_cases hv' : v ∈ D' <;> simp [hva, hv'])]
        exact Fintype.sum_prod_type _
      rw [hsplitG, hsplitH]
      let fEquiv : Fin n ≃ Fin n := ⟨f.toFun, f.invFun, f.left_inv, f.right_inv⟩
      rw [← Fintype.sum_equiv fEquiv
        (fun x => ∑ g' : { v : Fin m // v ∈ D' } → Fin n,
          hvalH (patchFun (Function.update β a (f.toFun x)) D' g'))
        (fun y => ∑ g' : { v : Fin m // v ∈ D' } → Fin n,
          hvalH (patchFun (Function.update β a y) D' g'))
        fun _ => rfl]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hdisj' : Disjoint (insert a B₀) D' := by
        rw [Finset.disjoint_insert_left]
        exact ⟨ha, Finset.disjoint_of_subset_right (Finset.subset_insert a D') hdisj⟩
      have hunion' : insert a B₀ ∪ D' = B₀ ∪ insert a D' := by
        ext v; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      have hinj' : ∀ u ∈ insert a B₀ ∪ D', ∀ v ∈ insert a B₀ ∪ D', slot u = slot v → u = v := by
        rw [hunion']; exact hinj
      have halign' : BagAligned (insert a B₀) slot
          (setPebble cfg (slot a) (some (x, f.toFun x)))
          (Function.update α a x) (Function.update β a (f.toFun x)) := by
        refine ⟨fun u hu v hv h => hinj u (by rw [← hunion']; exact Finset.mem_union_left _ hu)
          v (by rw [← hunion']; exact Finset.mem_union_left _ hv) h, fun v hv => ?_⟩
        rcases Finset.mem_insert.mp hv with rfl | hvb
        · simp [setPebble]
        · have hne : v ≠ a := fun h => by
            subst h
            exact (Finset.disjoint_left.mp hdisj hvb) (Finset.mem_insert_self _ _)
          have hslot_ne : slot v ≠ slot a := fun hs =>
            hne (hinj v (Finset.mem_union_left _ hvb) a
              (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) hs)
          simp [setPebble, hslot_ne, hne, halign.2 v hvb]
      exact ih (insert a B₀) hdisj' hinj' (setPebble cfg (slot a) (some (x, f.toFun x)))
        (Function.update α a x) (Function.update β a (f.toFun x))
        (hf x) halign' (fun cfg' α' β' hw ha' => hinv cfg' α' β' hw (hunion' ▸ ha'))

/-- Step helper for `bijPebble_subtreeExtCount_eq` enabling clean structural recursion. -/
private theorem bijPebble_subtreeExtCount_step {m n w : Nat} (F : SimpleGraphSpec m)
    {G H : SimpleGraphSpec n} (S : BijPebbleStrategy G H (w + 1))
    (b : Finset (Fin m)) (c : BagTree m)
    (hc_width : c.maxBagSize ≤ w + 1) (hri_c : c.vertSet ∩ b ⊆ c.rootBag)
    (ih : ∀ (slot : Fin m → Fin (w + 1)) (cfg : PebbleConfig n (w + 1)) (α β : Fin m → Fin n),
      S.Win cfg → BagAligned c.rootBag slot cfg α β →
      subtreeExtCount F G c α = subtreeExtCount F H c β)
    (slot : Fin m → Fin (w + 1)) (cfg : PebbleConfig n (w + 1)) (α β : Fin m → Fin n)
    (hwin : S.Win cfg) (halign : BagAligned b slot cfg α β) :
    subtreeExtCount F G (.step b c) α = subtreeExtCount F H (.step b c) β := by
  rw [subtreeExtCount_step F G b c hri_c α, subtreeExtCount_step F H b c hri_c β]
  have hp := (isPartialIso_eq_true_iff G H cfg).mp (S.win_partialIso cfg hwin)
  have hiff : (∀ u ∈ b, ∀ v ∈ b, F.adj u v = true → G.adj (α u) (α v) = true) ↔
      (∀ u ∈ b, ∀ v ∈ b, F.adj u v = true → H.adj (β u) (β v) = true) :=
    ⟨fun h u hu v hv hadj => by
      rw [← (hp (slot u) (slot v) (α u) (β u) (α v) (β v) (halign.2 u hu) (halign.2 v hv)).2]
      exact h u hu v hv hadj,
     fun h u hu v hv hadj => by
      rw [(hp (slot u) (slot v) (α u) (β u) (α v) (β v) (halign.2 u hu) (halign.2 v hv)).2]
      exact h u hu v hv hadj⟩
  by_cases hok : ∀ u ∈ b, ∀ v ∈ b, F.adj u v = true → G.adj (α u) (α v) = true
  · have hokH : ∀ u ∈ b, ∀ v ∈ b, F.adj u v = true → H.adj (β u) (β v) = true := hiff.mp hok
    rw [ite_eq_left_iff.mpr fun h => absurd hok h, ite_eq_left_iff.mpr fun h => absurd hokH h]
    have hc_card : c.rootBag.card ≤ w + 1 := le_trans c.rootBag_card_le_maxBagSize hc_width
    let B₀ : Finset (Fin m) := c.rootBag ∩ b
    obtain ⟨slot', hslot_agree, hslot_inj⟩ :=
      exists_slot_extension B₀ c.rootBag Finset.inter_subset_left hc_card slot
        (fun u hu v hv h => halign.1 u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 h)
    have hunion : B₀ ∪ (c.rootBag \ b) = c.rootBag := by
      ext v; simp only [B₀, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj : Disjoint B₀ (c.rootBag \ b) := by
      rw [Finset.disjoint_left]; intro v hv hsd
      exact (Finset.mem_sdiff.mp hsd).2 (Finset.mem_inter.mp hv).2
    have halign₀ : BagAligned B₀ slot' cfg α β :=
      ⟨fun u hu v hv h => hslot_inj u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 h,
       fun v hv => by rw [hslot_agree v hv]; exact halign.2 v (Finset.mem_inter.mp hv).2⟩
    exact bijPebble_sum_extend S slot' (subtreeExtCount F G c) (subtreeExtCount F H c)
      (c.rootBag \ b) B₀ hdisj (hunion.symm ▸ hslot_inj) cfg α β hwin halign₀
      (fun cfg' α' β' hw' ha' => ih slot' cfg' α' β' hw' (hunion ▸ ha'))
  · have hnokH : ¬ ∀ u ∈ b, ∀ v ∈ b, F.adj u v = true → H.adj (β u) (β v) = true :=
      fun h => hok (hiff.mpr h)
    rw [ite_eq_right_iff.mpr fun h => absurd h hok, ite_eq_right_iff.mpr fun h => absurd h hnokH]

/-- Core inductive invariance of `subtreeExtCount` under a bijective `(w + 1)`-pebble strategy. -/
theorem bijPebble_subtreeExtCount_eq {m n w : Nat} (F : SimpleGraphSpec m)
    {G H : SimpleGraphSpec n} (S : BijPebbleStrategy G H (w + 1)) :
    ∀ (t : BagTree m),
      t.maxBagSize ≤ w + 1 →
      t.HasRunningIntersection →
      ∀ (slot : Fin m → Fin (w + 1)) (cfg : PebbleConfig n (w + 1)) (α β : Fin m → Fin n),
        S.Win cfg →
        BagAligned t.rootBag slot cfg α β →
        subtreeExtCount F G t α = subtreeExtCount F H t β
  | .leaf b, _, _, slot, cfg, α, β, hwin, halign => by
      rw [subtreeExtCount_leaf, subtreeExtCount_leaf]
      have hp := (isPartialIso_eq_true_iff G H cfg).mp (S.win_partialIso cfg hwin)
      refine if_congr ⟨fun h u hu v hv hadj => ?_, fun h u hu v hv hadj => ?_⟩ rfl rfl
      · have hpair := hp (slot u) (slot v) (α u) (β u) (α v) (β v) (halign.2 u hu) (halign.2 v hv)
        rw [← hpair.2]; exact h u hu v hv hadj
      · have hpair := hp (slot u) (slot v) (α u) (β u) (α v) (β v) (halign.2 u hu) (halign.2 v hv)
        rw [hpair.2]; exact h u hu v hv hadj
  | .step b c, hwidth, hri, slot, cfg, α, β, hwin, halign =>
      bijPebble_subtreeExtCount_step F S b c (le_trans (Nat.le_max_right _ _) hwidth) hri.2
        (bijPebble_subtreeExtCount_eq F S c (le_trans (Nat.le_max_right _ _) hwidth) hri.1)
        slot cfg α β hwin halign
  | .join b l r, hwidth, hri, slot, cfg, α, β, hwin, halign => by
      rw [subtreeExtCount_join F G b l r hri.2.2.2.2 α,
        subtreeExtCount_join F H b l r hri.2.2.2.2 β]
      have hl_w : l.maxBagSize ≤ w + 1 :=
        le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) hwidth)
      have hr_w : r.maxBagSize ≤ w + 1 :=
        le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) hwidth)
      have hL := bijPebble_subtreeExtCount_step F S b l hl_w hri.2.2.1
        (bijPebble_subtreeExtCount_eq F S l hl_w hri.1) slot cfg α β hwin halign
      have hR := bijPebble_subtreeExtCount_step F S b r hr_w hri.2.2.2.1
        (bijPebble_subtreeExtCount_eq F S r hr_w hri.2.1) slot cfg α β hwin halign
      rw [hL, hR]

/-- **Dvořák's Theorem (`bijPebble_implies_bounded_tw_hom_eq`):**
if Duplicator wins Hella's bijective `(w + 1)`-pebble game on `(G, H)` (`(w + 1)-OWL = SA_{w+1}`),
then `homCount F G = homCount F H` for every simple graph `F` of treewidth at most `w`. -/
theorem bijPebble_implies_bounded_tw_hom_eq {m n w : Nat} (F : SimpleGraphSpec m)
    {G H : SimpleGraphSpec n} (hwin : DuplicatorWinsBijPebble G H (w + 1))
    (htw : HasSimpleTreeWidth F w) :
    homCount F G = homCount F H := by
  classical
  by_cases hn : n = 0
  · subst hn
    have hGH : G = H := by
      cases G; cases H; congr; funext u; exact Fin.elim0 u
    rw [hGH]
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨S⟩ := hwin
    obtain ⟨td⟩ := htw
    let t0 : BagTree m := .step ∅ td.tree
    have hw0 : t0.maxBagSize ≤ w + 1 := by
      dsimp only [t0, BagTree.maxBagSize]; exact max_le (by simp) td.width_le
    have hri0 : t0.HasRunningIntersection := ⟨td.running_inter, by simp⟩
    let α₀ : Fin m → Fin n := fun _ => ⟨0, hpos⟩
    let slot₀ : Fin m → Fin (w + 1) := fun _ => ⟨0, Nat.succ_pos w⟩
    have hhom_eq : ∀ (K : SimpleGraphSpec n),
        homCount F K = subtreeExtCount F K t0 α₀ := fun K => by
      rw [homCount_eq_sum]
      have hcard : (∑ φ : Fin m → Fin n, if isGraphHom F K φ = true then 1 else 0) =
          (Finset.univ.filter fun φ : Fin m → Fin n => isGraphHom F K φ = true).card := by
        rw [Finset.card_filter]
      rw [hcard]
      dsimp only [subtreeExtCount]
      refine Finset.card_bij (fun (φ : Fin m → Fin n) _ (x : { v : Fin m // v ∈ t0.vertSet }) =>
        φ x.1) ?_ ?_ ?_
      · intro φ hφ
        have hok := isGraphHom_iff.mp (Finset.mem_filter.mp hφ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => absurd hv (Finset.notMem_empty v),
          fun u v hadj _ => hok u v hadj⟩
      · intro φ₁ _ φ₂ _ heq
        funext u
        exact congrFun heq ⟨u, Finset.mem_union_right _ (td.cover_vert u)⟩
      · intro ψ hψ
        have hedge := (Finset.mem_filter.mp hψ).2.2
        refine ⟨fun u => ψ ⟨u, Finset.mem_union_right _ (td.cover_vert u)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, isGraphHom_iff.mpr fun u v hadj =>
            hedge u v hadj (Or.inr (td.cover_edge u v hadj))⟩, ?_⟩
        funext ⟨u, hu⟩; rfl
    rw [hhom_eq G, hhom_eq H]
    exact bijPebble_subtreeExtCount_eq F S t0 hw0 hri0 slot₀ (emptyConfig n (w + 1)) α₀ α₀
      S.start_win ⟨fun _ hu => absurd hu (Finset.notMem_empty _),
        fun _ hv => absurd hv (Finset.notMem_empty _)⟩

/-! ## Section 2: Level-`k` Lasserre SDP Relaxation `LasserreLevelSolution`, `Lasserre_k ⪰ SA_k`,
& `3k`-Clique Preservation -/

open PNP.AtseriasManevaSAToCountingLogicSandwich

/-- Index type for the level-`k` Lasserre moment matrix: sets of vertex pairs of size `≤ k`. -/
abbrev LasserreIndex (n k : Nat) : Type :=
  { I : Finset (Fin n × Fin n) // I.card ≤ k }

/-- **Level-`k` Lasserre SDP relaxation `𝓛_k(G, H)`** of Graph Isomorphism (Roberson–Seppelt '24,
*TheoretiCS* `doi:10.46298/theoretics.24.20`): a real positive semidefinite moment matrix
`M` indexed by vertex-pair subsets of size `≤ k`, normalized at `(∅, ∅)`, union-consistent
(`M_{I, J}` depends only on `I ∪ J`), supported on partial isomorphisms, and satisfying row and
column marginalization whenever `|I| < k`. -/
structure LasserreLevelSolution {n : Nat} (G H : SimpleGraphSpec n) (k : Nat) where
  M : Matrix (LasserreIndex n k) (LasserreIndex n k) ℝ
  psd : M.PosSemidef
  norm_empty : M ⟨∅, Nat.zero_le k⟩ ⟨∅, Nat.zero_le k⟩ = 1
  union_consistent : ∀ I₁ J₁ I₂ J₂ : LasserreIndex n k,
    I₁.1 ∪ J₁.1 = I₂.1 ∪ J₂.1 → M I₁ J₁ = M I₂ J₂
  partial_iso_support : ∀ I J : LasserreIndex n k,
    ¬ IsFinsetPartialIso G H (I.1 ∪ J.1) → M I J = 0
  row_marginal : ∀ (I J : LasserreIndex n k) (hI : I.1.card < k) (g : Fin n),
    (∑ h : Fin n, M ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩ J) = M I J
  col_marginal : ∀ (I J : LasserreIndex n k) (hI : I.1.card < k) (h : Fin n),
    (∑ g : Fin n, M ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩ J) = M I J

/-- Symmetry of the real PSD Lasserre moment matrix. -/
theorem LasserreLevelSolution.symm {n k : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H k) (I J : LasserreIndex n k) :
    L.M I J = L.M J I := by
  have h := congrFun (congrFun L.psd.isHermitian J) I
  simpa [Matrix.conjTranspose_apply] using h

/-- Every diagonal entry `L.M I I` of a Lasserre solution is nonnegative. -/
theorem LasserreLevelSolution.diag_nonneg {n k : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H k) (I : LasserreIndex n k) :
    0 ≤ L.M I I := by
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp L.psd).2
    (fun J => if J = I then (1 : ℝ) else 0)
  simpa [dotProduct, Matrix.mulVec] using h

/-- Right-side row marginalization derived from symmetry and `row_marginal`. -/
theorem LasserreLevelSolution.row_marginal_right {n k : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H k) (I J : LasserreIndex n k) (hJ : J.1.card < k) (g : Fin n) :
    (∑ h : Fin n, L.M I ⟨insert (g, h) J.1, (Finset.card_insert_le _ _).trans hJ⟩) = L.M I J := by
  calc (∑ h : Fin n, L.M I ⟨insert (g, h) J.1, (Finset.card_insert_le _ _).trans hJ⟩)
      = ∑ h : Fin n, L.M ⟨insert (g, h) J.1, (Finset.card_insert_le _ _).trans hJ⟩ I :=
        Finset.sum_congr rfl fun h _ => L.symm I _
    _ = L.M J I := L.row_marginal J I hJ g
    _ = L.M I J := L.symm J I

/-- Right-side column marginalization derived from symmetry and `col_marginal`. -/
theorem LasserreLevelSolution.col_marginal_right {n k : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H k) (I J : LasserreIndex n k) (hJ : J.1.card < k) (h : Fin n) :
    (∑ g : Fin n, L.M I ⟨insert (g, h) J.1, (Finset.card_insert_le _ _).trans hJ⟩) = L.M I J := by
  calc (∑ g : Fin n, L.M I ⟨insert (g, h) J.1, (Finset.card_insert_le _ _).trans hJ⟩)
      = ∑ g : Fin n, L.M ⟨insert (g, h) J.1, (Finset.card_insert_le _ _).trans hJ⟩ I :=
        Finset.sum_congr rfl fun g _ => L.symm I _
    _ = L.M J I := L.col_marginal J I hJ h
    _ = L.M I J := L.symm J I

/-- Diagonal row marginalization: `∑_h L.M (insert (g, h) I) (insert (g, h) I) = L.M I I`. -/
theorem LasserreLevelSolution.diag_row_marginal {n k : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H k) (I : LasserreIndex n k) (hI : I.1.card < k) (g : Fin n) :
    (∑ h : Fin n,
      L.M ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩
          ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩) = L.M I I := by
  calc (∑ h : Fin n,
        L.M ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩
            ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩)
      = ∑ h : Fin n, L.M ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩ I :=
        Finset.sum_congr rfl fun h _ => L.union_consistent _ _ _ _ (by simp)
    _ = L.M I I := L.row_marginal I I hI g

/-- Diagonal column marginalization: `∑_g L.M (insert (g, h) I) (insert (g, h) I) = L.M I I`. -/
theorem LasserreLevelSolution.diag_col_marginal {n k : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H k) (I : LasserreIndex n k) (hI : I.1.card < k) (h : Fin n) :
    (∑ g : Fin n,
      L.M ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩
          ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩) = L.M I I := by
  calc (∑ g : Fin n,
        L.M ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩
            ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩)
      = ∑ g : Fin n, L.M ⟨insert (g, h) I.1, (Finset.card_insert_le _ _).trans hI⟩ I :=
        Finset.sum_congr rfl fun g _ => L.union_consistent _ _ _ _ (by simp)
    _ = L.M I I := L.col_marginal I I hI h

/-- Real-valued Hall's Marriage Theorem: every `n × n` real doubly stochastic matrix admits a
bijection `f : FinBij n` supported strictly on positive entries. -/
private theorem real_doubly_stochastic_has_pos_bijection {n : Nat} (W : Fin n → Fin n → ℝ)
    (hnn : ∀ u v : Fin n, 0 ≤ W u v)
    (hrow : ∀ u : Fin n, (∑ v : Fin n, W u v) = 1)
    (hcol : ∀ v : Fin n, (∑ u : Fin n, W u v) = 1) :
    ∃ f : FinBij n, ∀ u : Fin n, 0 < W u (f.toFun u) := by
  classical
  let t : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (fun v => 0 < W u v)
  have hhall : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := by
    intro s
    let T := s.biUnion t
    have hr : (s.card : ℝ) ≤ (T.card : ℝ) := by
      calc (s.card : ℝ)
          = ∑ _u ∈ s, (1 : ℝ) := by simp
        _ = ∑ u ∈ s, ∑ v : Fin n, W u v :=
            Finset.sum_congr rfl fun u _ => (hrow u).symm
        _ = ∑ u ∈ s, ∑ v ∈ T, W u v := by
            refine Finset.sum_congr rfl fun u hu => ?_
            refine (Finset.sum_subset (Finset.subset_univ T) fun v _ hvT => ?_).symm
            rcases lt_or_eq_of_le (hnn u v) with hpos | hzero
            · exact False.elim
                (hvT (Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩⟩))
            · exact hzero.symm
        _ = ∑ v ∈ T, ∑ u ∈ s, W u v := Finset.sum_comm
        _ ≤ ∑ v ∈ T, ∑ u : Fin n, W u v :=
            Finset.sum_le_sum fun v _ => Finset.sum_le_univ_sum_of_nonneg fun u => hnn u v
        _ = ∑ _v ∈ T, (1 : ℝ) := Finset.sum_congr rfl fun v _ => hcol v
        _ = (T.card : ℝ) := by simp
    exact_mod_cast hr
  obtain ⟨f, hinj, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hhall
  refine ⟨finBijOfInjective f hinj, fun u => ?_⟩
  have hm := hmem u
  dsimp only [t] at hm
  exact (Finset.mem_filter.mp hm).2

/-- **Monotonicity `Lasserre_k ⪰ BijPebble_k`:** any level-`k` Lasserre SDP solution induces a
winning Duplicator strategy in Hella's bijective `k`-pebble game (`k-OWL`). -/
theorem lasserre_k_implies_bijPebble {n k : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H k) :
    DuplicatorWinsBijPebble G H k := by
  classical
  refine ⟨{
    Win := fun cfg => 0 < L.M ⟨setOfCfg cfg, setOfCfg_card_le cfg⟩ ⟨setOfCfg cfg, setOfCfg_card_le cfg⟩
    start_win := by
      have hempty : (⟨setOfCfg (emptyConfig n k), setOfCfg_card_le _⟩ : LasserreIndex n k) =
          ⟨∅, Nat.zero_le k⟩ := Subtype.ext (setOfCfg_empty n k)
      rw [hempty, L.norm_empty]; norm_num
    win_partialIso := fun cfg hwin => by
      have hpiso : IsFinsetPartialIso G H (setOfCfg cfg) := by
        by_contra hnot
        have hzero : L.M ⟨setOfCfg cfg, setOfCfg_card_le cfg⟩
            ⟨setOfCfg cfg, setOfCfg_card_le cfg⟩ = 0 :=
          L.partial_iso_support _ _ (by simpa using hnot)
        linarith
      rw [isPartialIso_eq_true_iff]
      intro i j u₁ v₁ u₂ v₂ hci hcj
      have hp : (u₁, v₁) ∈ setOfCfg cfg := (mem_setOfCfg_iff cfg (u₁, v₁)).mpr ⟨i, hci⟩
      have hq : (u₂, v₂) ∈ setOfCfg cfg := (mem_setOfCfg_iff cfg (u₂, v₂)).mpr ⟨j, hcj⟩
      exact hpiso (u₁, v₁) hp (u₂, v₂) hq
    win_step := fun cfg hwin i => by
      let cfg' := setPebble cfg i none
      let I' : LasserreIndex n k := ⟨setOfCfg cfg', setOfCfg_card_le cfg'⟩
      have hI'_lt : I'.1.card < k := setOfCfg_erase_card_lt cfg i
      have hI'_pos : 0 < L.M I' I' := by
        cases hci : cfg i with
        | none =>
            have heq : cfg' = cfg := by
              funext j; dsimp only [cfg', setPebble]
              by_cases hji : j = i
              · subst hji; simp only [↓reduceIte]; exact hci.symm
              · simp [hji]
            have hidx : I' = ⟨setOfCfg cfg, setOfCfg_card_le cfg⟩ :=
              Subtype.ext (congrArg setOfCfg heq)
            rwa [hidx]
        | some p =>
            have hset : setOfCfg cfg = insert p I'.1 := by
              ext q
              simp only [mem_setOfCfg_iff, Finset.mem_insert, I', cfg', setPebble]
              constructor
              · rintro ⟨j, hj⟩
                by_cases hji : j = i
                · subst hji; rw [hci] at hj; exact Or.inl (Option.some.inj hj).symm
                · exact Or.inr ⟨j, by simpa [hji] using hj⟩
              · rintro (rfl | ⟨j, hj⟩)
                · exact ⟨i, hci⟩
                · by_cases hji : j = i
                  · simp [hji] at hj
                  · exact ⟨j, by simpa [hji] using hj⟩
            have hsum := L.diag_row_marginal I' hI'_lt p.1
            have hle : L.M ⟨insert (p.1, p.2) I'.1, (Finset.card_insert_le _ _).trans hI'_lt⟩
                ⟨insert (p.1, p.2) I'.1, (Finset.card_insert_le _ _).trans hI'_lt⟩ ≤
                ∑ h : Fin n, L.M ⟨insert (p.1, h) I'.1, (Finset.card_insert_le _ _).trans hI'_lt⟩
                  ⟨insert (p.1, h) I'.1, (Finset.card_insert_le _ _).trans hI'_lt⟩ :=
              Finset.single_le_sum
                (f := fun h : Fin n =>
                  L.M ⟨insert (p.1, h) I'.1, (Finset.card_insert_le _ _).trans hI'_lt⟩
                      ⟨insert (p.1, h) I'.1, (Finset.card_insert_le _ _).trans hI'_lt⟩)
                (fun h _ => L.diag_nonneg _) (Finset.mem_univ p.2)
            rw [hsum] at hle
            have heq : (⟨insert (p.1, p.2) I'.1, (Finset.card_insert_le _ _).trans hI'_lt⟩ :
                LasserreIndex n k) = ⟨setOfCfg cfg, setOfCfg_card_le cfg⟩ :=
              Subtype.ext hset.symm
            rw [heq] at hle
            linarith
      let W : Fin n → Fin n → ℝ := fun g h =>
        L.M ⟨insert (g, h) I'.1, (Finset.card_insert_le _ _).trans hI'_lt⟩
            ⟨insert (g, h) I'.1, (Finset.card_insert_le _ _).trans hI'_lt⟩ / L.M I' I'
      have hnn : ∀ g h : Fin n, 0 ≤ W g h := fun g h =>
        div_nonneg (L.diag_nonneg _) hI'_pos.le
      have hrow : ∀ g : Fin n, (∑ h : Fin n, W g h) = 1 := fun g => by
        dsimp only [W]
        rw [← Finset.sum_div, L.diag_row_marginal I' hI'_lt g, div_self hI'_pos.ne']
      have hcol : ∀ h : Fin n, (∑ g : Fin n, W g h) = 1 := fun h => by
        dsimp only [W]
        rw [← Finset.sum_div, L.diag_col_marginal I' hI'_lt h, div_self hI'_pos.ne']
      obtain ⟨f, hf⟩ := real_doubly_stochastic_has_pos_bijection W hnn hrow hcol
      refine ⟨f, fun g => ?_⟩
      have hpos_div : 0 < W g (f.toFun g) := hf g
      have hpos : 0 < L.M ⟨insert (g, f.toFun g) I'.1, (Finset.card_insert_le _ _).trans hI'_lt⟩
          ⟨insert (g, f.toFun g) I'.1, (Finset.card_insert_le _ _).trans hI'_lt⟩ := by
        have hm := mul_pos hpos_div hI'_pos
        dsimp only [W] at hm
        rwa [div_mul_cancel₀ _ hI'_pos.ne'] at hm
      have hset : setOfCfg (setPebble cfg i (some (g, f.toFun g))) = insert (g, f.toFun g) I'.1 := by
        ext q
        simp only [mem_setOfCfg_iff, Finset.mem_insert, I', cfg', setPebble]
        constructor
        · rintro ⟨j, hj⟩
          by_cases hji : j = i
          · simp only [hji, ↓reduceIte] at hj; exact Or.inl (Option.some.inj hj).symm
          · simp only [hji, ↓reduceIte] at hj; exact Or.inr ⟨j, by simpa [hji] using hj⟩
        · rintro (rfl | ⟨j, hj⟩)
          · exact ⟨i, by simp⟩
          · by_cases hji : j = i
            · simp [hji] at hj
            · exact ⟨j, by simpa [hji] using hj⟩
      have hidx : (⟨setOfCfg (setPebble cfg i (some (g, f.toFun g))), setOfCfg_card_le _⟩ :
          LasserreIndex n k) =
          ⟨insert (g, f.toFun g) I'.1, (Finset.card_insert_le _ _).trans hI'_lt⟩ :=
        Subtype.ext hset
      rwa [hidx]
  }⟩

/-- **Monotonicity `Lasserre_k ⪰ SA_k`:** any level-`k` Lasserre SDP solution yields a level-`k`
rational Sherali–Adams solution (`SALevelSolution G H k`). -/
theorem lasserre_k_implies_sa_k {n k : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H k) :
    Nonempty (SALevelSolution G H k) :=
  bijPebble_implies_saLevel (lasserre_k_implies_bijPebble L)

/-- Algebraic PSD nullspace lemma: if `M` is real symmetric positive semidefinite and
`v ⬝ᵥ (M *ᵥ v) = 0`, then `M *ᵥ v = 0`. -/
theorem posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {α : Type*} [Fintype α]
    {M : Matrix α α ℝ} (hM : M.PosSemidef) {v : α → ℝ} (hv : v ⬝ᵥ (M *ᵥ v) = 0) :
    M *ᵥ v = 0 := by
  let w : α → ℝ := M *ᵥ v
  have hsym : ∀ a b : α → ℝ, a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := fun a b => by
    have hMsym : Mᵀ = M := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian
    calc a ⬝ᵥ (M *ᵥ b) = (Mᵀ *ᵥ a) ⬝ᵥ b := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = (M *ᵥ a) ⬝ᵥ b := by rw [hMsym]
      _ = b ⬝ᵥ (M *ᵥ a) := dotProduct_comm _ _
  have hww_nn : 0 ≤ w ⬝ᵥ w :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have hquad_nn : 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 w
  have hden_pos : 0 < w ⬝ᵥ (M *ᵥ w) + 1 := by linarith
  let t : ℝ := -(w ⬝ᵥ w) / (w ⬝ᵥ (M *ᵥ w) + 1)
  have hge : 0 ≤ (v + t • w) ⬝ᵥ (M *ᵥ (v + t • w)) := by
    simpa using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (v + t • w)
  have hexp : (v + t • w) ⬝ᵥ (M *ᵥ (v + t • w)) =
      2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [hv, hsym v w]
    change 0 + t * (w ⬝ᵥ w) + (t * (w ⬝ᵥ w) + t * (t * (w ⬝ᵥ (M *ᵥ w)))) = _
    ring
  rw [hexp] at hge
  have hval : 2 * t * (w ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) =
      -((w ⬝ᵥ w) ^ 2 * (w ⬝ᵥ (M *ᵥ w) + 2)) / (w ⬝ᵥ (M *ᵥ w) + 1) ^ 2 := by
    dsimp only [t]
    field_simp [hden_pos.ne']
    ring
  rw [hval] at hge
  have hnum_le : (w ⬝ᵥ w) ^ 2 * (w ⬝ᵥ (M *ᵥ w) + 2) ≤ 0 := by
    have hmul := mul_nonneg hge (sq_nonneg (w ⬝ᵥ (M *ᵥ w) + 1))
    have hden2 : (w ⬝ᵥ (M *ᵥ w) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hden_pos.ne'
    rw [div_mul_cancel₀ _ hden2] at hmul
    linarith
  have hfac_pos : 0 < w ⬝ᵥ (M *ᵥ w) + 2 := by linarith
  have hsq_le : (w ⬝ᵥ w) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hnum_le hfac_pos
  have hww_zero : w ⬝ᵥ w = 0 := by
    have hsq_zero : (w ⬝ᵥ w) ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq_zero
  funext i
  have hi : w i * w i = 0 := by
    have hle : w i * w i ≤ ∑ j : α, w j * w j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (w j)) (Finset.mem_univ i)
    exact le_antisymm (hle.trans hww_zero.le) (mul_self_nonneg _)
  exact mul_self_eq_zero.mp hi

/-- The complete graph `K_m` on `Fin m`: distinct vertices are adjacent. -/
def completeGraph (m : Nat) : SimpleGraphSpec m where
  adj u v := decide (u ≠ v)
  symm u v := by by_cases h : u = v <;> simp [h, ne_comm]
  irrefl u := by simp

/-- Image of a pair of `k`-tuples `(a, b)` as a `LasserreIndex n k`. -/
private def tuplePairIdx {n k : Nat} (a b : Fin k → Fin n) : LasserreIndex n k :=
  ⟨Finset.univ.image fun i : Fin k => (a i, b i), by
    calc (Finset.univ.image fun i : Fin k => (a i, b i)).card
        ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp⟩

/-- Prefix subset of `(a, b)` on coordinates `i < r`. -/
private def tuplePrefixIdx {n k : Nat} (r : Nat) (_hr : r ≤ k)
    (a b : Fin k → Fin n) : LasserreIndex n k :=
  ⟨(Finset.univ.filter fun i : Fin k => i.val < r).image fun i => (a i, b i), by
    calc ((Finset.univ.filter fun i : Fin k => i.val < r).image fun i => (a i, b i)).card
        ≤ (Finset.univ.filter fun i : Fin k => i.val < r).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = k := by simp⟩

private theorem tuplePrefixIdx_card_le {n k : Nat} (r : Nat) (hr : r ≤ k)
    (a b : Fin k → Fin n) : (tuplePrefixIdx r hr a b).1.card ≤ r := by
  calc (tuplePrefixIdx r hr a b).1.card
      ≤ (Finset.univ.filter fun i : Fin k => i.val < r).card := Finset.card_image_le
    _ = r := by
        have hbij : (Finset.univ.filter fun i : Fin k => i.val < r).card =
            (Finset.univ : Finset (Fin r)).card :=
          Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hr⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
        simpa using hbij

/-- Iterated row marginalization over a full `k`-tuple `b : Fin k → Fin n`. -/
private theorem lasserre_sum_right_tuple {n k : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H k) (a : Fin k → Fin n) (J : LasserreIndex n k) :
    (∑ b : Fin k → Fin n, L.M (tuplePairIdx a b) J) = L.M ⟨∅, Nat.zero_le k⟩ J := by
  classical
  have hind : ∀ r (hr : r ≤ k),
      (∑ b : Fin r → Fin n,
        L.M (tuplePrefixIdx r hr a (fun i => if h : i.val < r then b ⟨i.val, h⟩ else a i)) J) =
      L.M ⟨∅, Nat.zero_le k⟩ J := by
    intro r
    induction r with
    | zero =>
        intro hr
        have : Unique (Fin 0 → Fin n) := ⟨⟨Fin.elim0⟩, fun f => funext fun x => Fin.elim0 x⟩
        rw [Fintype.sum_unique]
        congr 1
        apply Subtype.ext
        ext p; simp [tuplePrefixIdx]
    | succ r ih =>
        intro hr
        have hle : r ≤ k := Nat.le_of_succ_le hr
        let eqv : (Fin (r + 1) → Fin n) ≃ (Fin r → Fin n) × Fin n :=
          { toFun b := (fun i => b ⟨i.val, by omega⟩, b ⟨r, Nat.lt_succ_self r⟩)
            invFun p j := if h : j.val < r then p.1 ⟨j.val, h⟩ else p.2
            left_inv b := funext fun j => by
              by_cases hj : j.val < r
              · simp [hj]
              · have hj_lt : j.val < r + 1 := j.isLt
                have heq : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; omega)
                subst heq; simp
            right_inv p := Prod.ext (funext fun i => by simp [i.isLt]) (by simp) }
        rw [Fintype.sum_equiv eqv _
          (fun p : (Fin r → Fin n) × Fin n =>
            L.M (tuplePrefixIdx (r + 1) hr a
              (fun i => if h : i.val < r + 1 then eqv.symm p ⟨i.val, h⟩ else a i)) J)
          (fun b => by simp)]
        rw [Fintype.sum_prod_type]
        calc (∑ b' : Fin r → Fin n, ∑ y : Fin n,
              L.M (tuplePrefixIdx (r + 1) hr a
                (fun i => if h : i.val < r + 1 then eqv.symm (b', y) ⟨i.val, h⟩ else a i)) J)
            = ∑ b' : Fin r → Fin n,
                L.M (tuplePrefixIdx r hle a
                  (fun i => if h : i.val < r then b' ⟨i.val, h⟩ else a i)) J := by
              refine Finset.sum_congr rfl fun b' _ => ?_
              let I0 := tuplePrefixIdx r hle a
                (fun i => if h : i.val < r then b' ⟨i.val, h⟩ else a i)
              have hI0_lt : I0.1.card < k :=
                Nat.lt_of_le_of_lt (tuplePrefixIdx_card_le r hle a _) hr
              have hterm : ∀ y : Fin n,
                  tuplePrefixIdx (r + 1) hr a
                    (fun i => if h : i.val < r + 1 then eqv.symm (b', y) ⟨i.val, h⟩ else a i) =
                  ⟨insert (a ⟨r, hr⟩, y) I0.1, (Finset.card_insert_le _ _).trans hI0_lt⟩ := fun y => by
                apply Subtype.ext
                ext p
                simp only [tuplePrefixIdx, I0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_insert, eqv, Equiv.coe_fn_symm_mk]
                constructor
                · rintro ⟨i, hi, rfl⟩
                  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
                  · right; exact ⟨i, hlt, by simp [hi, hlt]⟩
                  · left
                    have hir : i = ⟨r, hr⟩ := Fin.ext heq
                    subst hir; simp
                · rintro (rfl | ⟨i, hlt, rfl⟩)
                  · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, by simp⟩
                  · exact ⟨i, Nat.lt_succ_of_lt hlt, by simp [Nat.lt_succ_of_lt hlt, hlt]⟩
              simp_rw [hterm]
              exact L.row_marginal I0 J hI0_lt (a ⟨r, hr⟩)
          _ = L.M ⟨∅, Nat.zero_le k⟩ J := ih hle
  have hfull := hind k (le_refl k)
  refine (Finset.sum_congr rfl fun b _ => ?_).trans hfull
  congr 1; apply Subtype.ext; ext p
  simp [tuplePairIdx, tuplePrefixIdx]

/-- Iterated column marginalization over a full `k`-tuple `a : Fin k → Fin n`. -/
private theorem lasserre_sum_left_tuple {n k : Nat} {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H k) (b : Fin k → Fin n) (J : LasserreIndex n k) :
    (∑ a : Fin k → Fin n, L.M (tuplePairIdx a b) J) = L.M ⟨∅, Nat.zero_le k⟩ J := by
  classical
  have hind : ∀ r (hr : r ≤ k),
      (∑ a : Fin r → Fin n,
        L.M (tuplePrefixIdx r hr (fun i => if h : i.val < r then a ⟨i.val, h⟩ else b i) b) J) =
      L.M ⟨∅, Nat.zero_le k⟩ J := by
    intro r
    induction r with
    | zero =>
        intro hr
        have : Unique (Fin 0 → Fin n) := ⟨⟨Fin.elim0⟩, fun f => funext fun x => Fin.elim0 x⟩
        rw [Fintype.sum_unique]
        congr 1; apply Subtype.ext; ext p; simp [tuplePrefixIdx]
    | succ r ih =>
        intro hr
        have hle : r ≤ k := Nat.le_of_succ_le hr
        let eqv : (Fin (r + 1) → Fin n) ≃ (Fin r → Fin n) × Fin n :=
          { toFun a := (fun i => a ⟨i.val, by omega⟩, a ⟨r, Nat.lt_succ_self r⟩)
            invFun p j := if h : j.val < r then p.1 ⟨j.val, h⟩ else p.2
            left_inv a := funext fun j => by
              by_cases hj : j.val < r
              · simp [hj]
              · have hj_lt : j.val < r + 1 := j.isLt
                have heq : j = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by dsimp only; omega)
                subst heq; simp
            right_inv p := Prod.ext (funext fun i => by simp [i.isLt]) (by simp) }
        rw [Fintype.sum_equiv eqv _
          (fun p : (Fin r → Fin n) × Fin n =>
            L.M (tuplePrefixIdx (r + 1) hr
              (fun i => if h : i.val < r + 1 then eqv.symm p ⟨i.val, h⟩ else b i) b) J)
          (fun a => by simp)]
        rw [Fintype.sum_prod_type]
        calc (∑ a' : Fin r → Fin n, ∑ x : Fin n,
              L.M (tuplePrefixIdx (r + 1) hr
                (fun i => if h : i.val < r + 1 then eqv.symm (a', x) ⟨i.val, h⟩ else b i) b) J)
            = ∑ a' : Fin r → Fin n,
                L.M (tuplePrefixIdx r hle
                  (fun i => if h : i.val < r then a' ⟨i.val, h⟩ else b i) b) J := by
              refine Finset.sum_congr rfl fun a' _ => ?_
              let I0 := tuplePrefixIdx r hle
                (fun i => if h : i.val < r then a' ⟨i.val, h⟩ else b i) b
              have hI0_lt : I0.1.card < k :=
                Nat.lt_of_le_of_lt (tuplePrefixIdx_card_le r hle _ b) hr
              have hterm : ∀ x : Fin n,
                  tuplePrefixIdx (r + 1) hr
                    (fun i => if h : i.val < r + 1 then eqv.symm (a', x) ⟨i.val, h⟩ else b i) b =
                  ⟨insert (x, b ⟨r, hr⟩) I0.1, (Finset.card_insert_le _ _).trans hI0_lt⟩ := fun x => by
                apply Subtype.ext
                ext p
                simp only [tuplePrefixIdx, I0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.mem_insert, eqv, Equiv.coe_fn_symm_mk]
                constructor
                · rintro ⟨i, hi, rfl⟩
                  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
                  · right; exact ⟨i, hlt, by simp [hi, hlt]⟩
                  · left
                    have hir : i = ⟨r, hr⟩ := Fin.ext heq
                    subst hir; simp
                · rintro (rfl | ⟨i, hlt, rfl⟩)
                  · exact ⟨⟨r, hr⟩, Nat.lt_succ_self r, by simp⟩
                  · exact ⟨i, Nat.lt_succ_of_lt hlt, by simp [Nat.lt_succ_of_lt hlt, hlt]⟩
              simp_rw [hterm]
              exact L.col_marginal I0 J hI0_lt (b ⟨r, hr⟩)
          _ = L.M ⟨∅, Nat.zero_le k⟩ J := ih hle
  have hfull := hind k (le_refl k)
  refine (Finset.sum_congr rfl fun a _ => ?_).trans hfull
  congr 1; apply Subtype.ext; ext p
  simp [tuplePairIdx, tuplePrefixIdx]

/- Indicator `K2k G a b ∈ {0, 1}` of two `k`-cliques `a, b` with all cross-edges present in `G`. -/
private noncomputable def cliquePairInd {n k : Nat} (G : SimpleGraphSpec n)
    (a b : Fin k → Fin n) : ℝ :=
  if (∀ i j : Fin k, i ≠ j → G.adj (a i) (a j) = true) ∧
     (∀ i j : Fin k, i ≠ j → G.adj (b i) (b j) = true) ∧
     (∀ i j : Fin k, G.adj (a i) (b j) = true) then 1 else 0

private theorem cliquePairInd_symm {n k : Nat} (G : SimpleGraphSpec n)
    (a b : Fin k → Fin n) : cliquePairInd G a b = cliquePairInd G b a := by
  dsimp only [cliquePairInd]
  refine if_congr ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, fun i j => by rw [G.symm]; exact h3 j i⟩,
    fun ⟨h2, h1, h3⟩ => ⟨h1, h2, fun i j => by rw [G.symm]; exact h3 j i⟩⟩ rfl rfl

private theorem cliquePairInd_mul_self {n k : Nat} (G : SimpleGraphSpec n)
    (a b : Fin k → Fin n) : cliquePairInd G a b * cliquePairInd G a b = cliquePairInd G a b := by
  dsimp only [cliquePairInd]; split_ifs <;> ring

/-- On the partial-isomorphism support of `L.M (tuplePairIdx a₁ b₁) (tuplePairIdx a₂ b₂)`,
`cliquePairInd G a₁ a₂ = cliquePairInd H b₁ b₂`. -/
private theorem cliquePairInd_eq_of_partialIso {n k : Nat} {G H : SimpleGraphSpec n}
    {a₁ a₂ b₁ b₂ : Fin k → Fin n}
    (hp : IsFinsetPartialIso G H ((tuplePairIdx a₁ b₁).1 ∪ (tuplePairIdx a₂ b₂).1)) :
    cliquePairInd G a₁ a₂ = cliquePairInd H b₁ b₂ := by
  have h1 : ∀ i : Fin k, (a₁ i, b₁ i) ∈ (tuplePairIdx a₁ b₁).1 ∪ (tuplePairIdx a₂ b₂).1 :=
    fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have h2 : ∀ i : Fin k, (a₂ i, b₂ i) ∈ (tuplePairIdx a₁ b₁).1 ∪ (tuplePairIdx a₂ b₂).1 :=
    fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  dsimp only [cliquePairInd]
  refine if_congr ?_ rfl rfl
  refine and_congr (forall₃_congr fun i j _ => ?_)
    (and_congr (forall₃_congr fun i j _ => ?_) (forall₂_congr fun i j => ?_))
  · rw [(hp _ (h1 i) _ (h1 j)).2]
  · rw [(hp _ (h2 i) _ (h2 j)).2]
  · rw [(hp _ (h1 i) _ (h2 j)).2]

/-- Trace of the cube of `cliquePairInd G` equals `homCount (completeGraph (3 * k)) G`. -/
private theorem sum_cliquePairInd_cube_eq_homCount {n k : Nat} (G : SimpleGraphSpec n) :
    (∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n, ∑ c : Fin k → Fin n,
      cliquePairInd G a b * cliquePairInd G b c * cliquePairInd G c a) =
    (homCount (completeGraph (3 * k)) G : ℝ) := by
  classical
  rw [homCount_eq_sum]
  push_cast
  let eqv : (Fin (3 * k) → Fin n) ≃ (Fin k → Fin n) × (Fin k → Fin n) × (Fin k → Fin n) :=
    { toFun φ := (fun i => φ ⟨i.val, by omega⟩,
        fun i => φ ⟨k + i.val, by omega⟩,
        fun i => φ ⟨2 * k + i.val, by omega⟩)
      invFun t x :=
        if h1 : x.val < k then t.1 ⟨x.val, h1⟩
        else if h2 : x.val < 2 * k then t.2.1 ⟨x.val - k, by omega⟩
        else t.2.2 ⟨x.val - 2 * k, by have := x.isLt; omega⟩
      left_inv φ := funext fun x => by
        by_cases h1 : x.val < k
        · simp [h1]
        · by_cases h2 : x.val < 2 * k
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg φ (Fin.ext (by dsimp only; omega))
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg φ (Fin.ext (by dsimp only; omega))
      right_inv t := Prod.ext
        (funext fun i => by simp [i.isLt])
        (Prod.ext
          (funext fun i => by
            have h1 : ¬ (k + i.val < k) := by omega
            have h2 : k + i.val < 2 * k := by omega
            simp only [h1, h2, ↓reduceDIte]
            exact congrArg t.2.1 (Fin.ext (by dsimp only; omega)))
          (funext fun i => by
            have h1 : ¬ (2 * k + i.val < k) := by omega
            have h2 : ¬ (2 * k + i.val < 2 * k) := by omega
            simp only [h1, h2, ↓reduceDIte]
            exact congrArg t.2.2 (Fin.ext (by dsimp only; omega)))) }
  symm
  refine (Fintype.sum_equiv eqv _
    (fun t => cliquePairInd G t.1 t.2.1 * cliquePairInd G t.2.1 t.2.2 * cliquePairInd G t.2.2 t.1)
    fun φ => ?_).trans ?_
  · dsimp only [eqv, Equiv.coe_fn_mk, cliquePairInd]
    have hiff : (isGraphHom (completeGraph (3 * k)) G φ = true) ↔
        ((∀ i j : Fin k, i ≠ j → G.adj (φ ⟨i.val, by omega⟩) (φ ⟨j.val, by omega⟩) = true) ∧
         (∀ i j : Fin k, i ≠ j → G.adj (φ ⟨k + i.val, by omega⟩) (φ ⟨k + j.val, by omega⟩) = true) ∧
         (∀ i j : Fin k, G.adj (φ ⟨i.val, by omega⟩) (φ ⟨k + j.val, by omega⟩) = true)) ∧
        ((∀ i j : Fin k, i ≠ j → G.adj (φ ⟨k + i.val, by omega⟩) (φ ⟨k + j.val, by omega⟩) = true) ∧
         (∀ i j : Fin k, i ≠ j →
            G.adj (φ ⟨2 * k + i.val, by omega⟩) (φ ⟨2 * k + j.val, by omega⟩) = true) ∧
         (∀ i j : Fin k,
            G.adj (φ ⟨k + i.val, by omega⟩) (φ ⟨2 * k + j.val, by omega⟩) = true)) ∧
        ((∀ i j : Fin k, i ≠ j →
            G.adj (φ ⟨2 * k + i.val, by omega⟩) (φ ⟨2 * k + j.val, by omega⟩) = true) ∧
         (∀ i j : Fin k, i ≠ j → G.adj (φ ⟨i.val, by omega⟩) (φ ⟨j.val, by omega⟩) = true) ∧
         (∀ i j : Fin k,
            G.adj (φ ⟨2 * k + i.val, by omega⟩) (φ ⟨j.val, by omega⟩) = true)) := by
      rw [isGraphHom_iff]
      constructor
      · intro h
        refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
        · intro i j hij; exact h _ _ (by simp [completeGraph, Fin.ext_iff]; exact Fin.val_ne_of_ne hij)
        · intro i j hij; exact h _ _ (by simp [completeGraph, Fin.ext_iff]; omega)
        · intro i j; exact h _ _ (by simp [completeGraph, Fin.ext_iff]; omega)
        · intro i j hij; exact h _ _ (by simp [completeGraph, Fin.ext_iff]; omega)
        · intro i j hij; exact h _ _ (by simp [completeGraph, Fin.ext_iff]; omega)
        · intro i j; exact h _ _ (by simp [completeGraph, Fin.ext_iff]; omega)
        · intro i j hij; exact h _ _ (by simp [completeGraph, Fin.ext_iff]; omega)
        · intro i j hij; exact h _ _ (by simp [completeGraph, Fin.ext_iff]; exact Fin.val_ne_of_ne hij)
        · intro i j; exact h _ _ (by simp [completeGraph, Fin.ext_iff]; omega)
      · rintro ⟨⟨haa, hbb, hab⟩, ⟨_, hcc, hbc⟩, ⟨_, _, hca⟩⟩ u v huv
        have hne : u ≠ v := by simpa [completeGraph] using huv
        by_cases hu1 : u.val < k <;> by_cases hv1 : v.val < k
        · exact haa ⟨u.val, hu1⟩ ⟨v.val, hv1⟩
            (by intro he; exact hne (Fin.ext (by simpa using congrArg Fin.val he)))
        · by_cases hv2 : v.val < 2 * k
          · have h := hab ⟨u.val, hu1⟩ ⟨v.val - k, by omega⟩
            convert h using 3; ext; dsimp only; omega
          · have h := hca ⟨v.val - 2 * k, by omega⟩ ⟨u.val, hu1⟩
            rw [G.symm] at h; convert h using 3; ext; dsimp only; omega
        · by_cases hu2 : u.val < 2 * k
          · have h := hab ⟨v.val, hv1⟩ ⟨u.val - k, by omega⟩
            rw [G.symm] at h; convert h using 3; ext; dsimp only; omega
          · have h := hca ⟨u.val - 2 * k, by omega⟩ ⟨v.val, hv1⟩
            convert h using 3; ext; dsimp only; omega
        · by_cases hu2 : u.val < 2 * k <;> by_cases hv2 : v.val < 2 * k
          · have h := hbb ⟨u.val - k, by omega⟩ ⟨v.val - k, by omega⟩
              (by intro he; exact hne (Fin.ext (by have := congrArg Fin.val he; dsimp only at this; omega)))
            convert h using 3 <;> (ext; dsimp only; omega)
          · have h := hbc ⟨u.val - k, by omega⟩ ⟨v.val - 2 * k, by omega⟩
            convert h using 3 <;> (ext; dsimp only; omega)
          · have h := hbc ⟨v.val - k, by omega⟩ ⟨u.val - 2 * k, by omega⟩
            rw [G.symm] at h; convert h using 3 <;> (ext; dsimp only; omega)
          · have h := hcc ⟨u.val - 2 * k, by omega⟩ ⟨v.val - 2 * k, by omega⟩
              (by intro he; exact hne (Fin.ext (by have := congrArg Fin.val he; dsimp only at this; omega)))
            convert h using 3 <;> (ext; dsimp only; omega)
    split_ifs with hL h1 h2 h3 <;> simp_all
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Fintype.sum_prod_type _

/-- **Level-`k` Lasserre preserves `K_{3k}` homomorphism counts (Roberson–Seppelt '24):**
for every `k ≥ 1`, whenever `LasserreLevelSolution G H k` exists, `G` and `H` have the same
number of homomorphisms from the complete graph `K_{3k}` (in particular, `Tr(A_G^3) = Tr(A_H^3)`
at `k = 1`). -/
theorem lasserre_k_preserves_3k_clique_hom {n k : Nat} (_hk : 1 ≤ k) {G H : SimpleGraphSpec n}
    (L : LasserreLevelSolution G H k) :
    homCount (completeGraph (3 * k)) G = homCount (completeGraph (3 * k)) H := by
  classical
  -- Step 1: PSD nullspace intertwining `L.M *ᵥ vG a b = L.M *ᵥ vH a b`.
  have hinter : ∀ (a b c d : Fin k → Fin n),
      (∑ a' : Fin k → Fin n, cliquePairInd G a a' * L.M (tuplePairIdx c d) (tuplePairIdx a' b)) =
      ∑ b' : Fin k → Fin n, cliquePairInd H b' b * L.M (tuplePairIdx c d) (tuplePairIdx a b') := by
    intro a b c d
    let vG : LasserreIndex n k → ℝ := fun I =>
      ∑ a' : Fin k → Fin n, cliquePairInd G a a' * (if I = tuplePairIdx a' b then (1 : ℝ) else 0)
    let vH : LasserreIndex n k → ℝ := fun I =>
      ∑ b' : Fin k → Fin n, cliquePairInd H b' b * (if I = tuplePairIdx a b' then (1 : ℝ) else 0)
    have hmulG : ∀ I, (L.M *ᵥ vG) I =
        ∑ a' : Fin k → Fin n, cliquePairInd G a a' * L.M I (tuplePairIdx a' b) := fun I => by
      dsimp only [Matrix.mulVec, dotProduct, vG]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single (tuplePairIdx a' b)]
      · simp [mul_comm]
      · intro J _ hne; simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hmulH : ∀ I, (L.M *ᵥ vH) I =
        ∑ b' : Fin k → Fin n, cliquePairInd H b' b * L.M I (tuplePairIdx a b') := fun I => by
      dsimp only [Matrix.mulVec, dotProduct, vH]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single (tuplePairIdx a b')]
      · simp [mul_comm]
      · intro J _ hne; simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hdotG : ∀ w : LasserreIndex n k → ℝ, vG ⬝ᵥ w =
        ∑ a' : Fin k → Fin n, cliquePairInd G a a' * w (tuplePairIdx a' b) := fun w => by
      dsimp only [dotProduct, vG]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_eq_single (tuplePairIdx a' b)]
      · simp
      · intro J _ hne; simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hdotH : ∀ w : LasserreIndex n k → ℝ, vH ⬝ᵥ w =
        ∑ b' : Fin k → Fin n, cliquePairInd H b' b * w (tuplePairIdx a b') := fun w => by
      dsimp only [dotProduct, vH]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Finset.sum_eq_single (tuplePairIdx a b')]
      · simp
      · intro J _ hne; simp [hne]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hGG : vG ⬝ᵥ (L.M *ᵥ vG) =
        ∑ a' : Fin k → Fin n, cliquePairInd G a a' * L.M (tuplePairIdx a' b) ⟨∅, Nat.zero_le k⟩ := by
      rw [hdotG]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [hmulG, Finset.mul_sum]
      rw [Finset.sum_eq_single a₁]
      · rw [← mul_assoc, cliquePairInd_mul_self]
        congr 1; exact L.union_consistent _ _ _ _ (by simp)
      · intro a₂ _ hne
        have hzero : L.M (tuplePairIdx a₁ b) (tuplePairIdx a₂ b) = 0 := by
          apply L.partial_iso_support
          intro hp
          apply hne; funext i
          have h1 : (a₁ i, b i) ∈ (tuplePairIdx a₁ b).1 ∪ (tuplePairIdx a₂ b).1 :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          have h2 : (a₂ i, b i) ∈ (tuplePairIdx a₁ b).1 ∪ (tuplePairIdx a₂ b).1 :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          exact ((hp _ h1 _ h2).1.mpr rfl).symm
        rw [hzero, mul_zero, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hHH : vH ⬝ᵥ (L.M *ᵥ vH) =
        ∑ b' : Fin k → Fin n, cliquePairInd H b' b * L.M (tuplePairIdx a b') ⟨∅, Nat.zero_le k⟩ := by
      rw [hdotH]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [hmulH, Finset.mul_sum]
      rw [Finset.sum_eq_single b₁]
      · rw [← mul_assoc, cliquePairInd_mul_self]
        congr 1; exact L.union_consistent _ _ _ _ (by simp)
      · intro b₂ _ hne
        have hzero : L.M (tuplePairIdx a b₁) (tuplePairIdx a b₂) = 0 := by
          apply L.partial_iso_support
          intro hp
          apply hne; funext i
          have h1 : (a i, b₁ i) ∈ (tuplePairIdx a b₁).1 ∪ (tuplePairIdx a b₂).1 :=
            Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          have h2 : (a i, b₂ i) ∈ (tuplePairIdx a b₁).1 ∪ (tuplePairIdx a b₂).1 :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          exact ((hp _ h1 _ h2).1.mp rfl).symm
        rw [hzero, mul_zero, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    have hGH_eq_GG : vG ⬝ᵥ (L.M *ᵥ vH) = vG ⬝ᵥ (L.M *ᵥ vG) := by
      rw [hdotG, hGG]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [hmulH, Finset.mul_sum]
      have hrep : ∀ b' : Fin k → Fin n,
          cliquePairInd G a a' * (cliquePairInd H b' b * L.M (tuplePairIdx a' b) (tuplePairIdx a b')) =
          cliquePairInd G a a' * L.M (tuplePairIdx a' b) (tuplePairIdx a b') := fun b' => by
        by_cases hp : IsFinsetPartialIso G H ((tuplePairIdx a' b).1 ∪ (tuplePairIdx a b').1)
        · have heq := cliquePairInd_eq_of_partialIso hp
          rw [cliquePairInd_symm G a' a, cliquePairInd_symm H b b'] at heq
          rw [← heq, ← mul_assoc, cliquePairInd_mul_self]
        · rw [L.partial_iso_support _ _ hp, mul_zero, mul_zero]
      simp_rw [hrep]
      rw [← Finset.mul_sum]
      congr 1
      calc (∑ b' : Fin k → Fin n, L.M (tuplePairIdx a' b) (tuplePairIdx a b'))
          = ∑ b' : Fin k → Fin n, L.M (tuplePairIdx a b') (tuplePairIdx a' b) :=
            Finset.sum_congr rfl fun b' _ => L.symm _ _
        _ = L.M ⟨∅, Nat.zero_le k⟩ (tuplePairIdx a' b) := lasserre_sum_right_tuple L a _
        _ = L.M (tuplePairIdx a' b) ⟨∅, Nat.zero_le k⟩ := L.symm _ _
    have hGH_eq_HH : vG ⬝ᵥ (L.M *ᵥ vH) = vH ⬝ᵥ (L.M *ᵥ vH) := by
      rw [hdotG, hHH]
      simp_rw [hmulH, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      have hrep : ∀ a' : Fin k → Fin n,
          cliquePairInd G a a' * (cliquePairInd H b' b * L.M (tuplePairIdx a' b) (tuplePairIdx a b')) =
          cliquePairInd H b' b * L.M (tuplePairIdx a' b) (tuplePairIdx a b') := fun a' => by
        by_cases hp : IsFinsetPartialIso G H ((tuplePairIdx a' b).1 ∪ (tuplePairIdx a b').1)
        · have heq := cliquePairInd_eq_of_partialIso hp
          rw [cliquePairInd_symm G a' a, cliquePairInd_symm H b b'] at heq
          rw [heq, ← mul_assoc, cliquePairInd_mul_self]
        · rw [L.partial_iso_support _ _ hp, mul_zero, mul_zero]
      simp_rw [hrep]
      rw [← Finset.mul_sum]
      congr 1
      calc (∑ a' : Fin k → Fin n, L.M (tuplePairIdx a' b) (tuplePairIdx a b'))
          = L.M ⟨∅, Nat.zero_le k⟩ (tuplePairIdx a b') := lasserre_sum_left_tuple L b _
        _ = L.M (tuplePairIdx a b') ⟨∅, Nat.zero_le k⟩ := L.symm _ _
    have hHG_eq_GH : vH ⬝ᵥ (L.M *ᵥ vG) = vG ⬝ᵥ (L.M *ᵥ vH) := by
      have hMsym : L.Mᵀ = L.M := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
          L.psd.isHermitian
      calc vH ⬝ᵥ (L.M *ᵥ vG) = (L.Mᵀ *ᵥ vH) ⬝ᵥ vG := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = (L.M *ᵥ vH) ⬝ᵥ vG := by rw [hMsym]
        _ = vG ⬝ᵥ (L.M *ᵥ vH) := dotProduct_comm _ _
    have hzero_quad : (vG - vH) ⬝ᵥ (L.M *ᵥ (vG - vH)) = 0 := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hHG_eq_GH, hGH_eq_GG]
      linarith [hGH_eq_GG, hGH_eq_HH]
    have hnull := posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero L.psd hzero_quad
    have hval := congrFun hnull (tuplePairIdx c d)
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero, hmulG, hmulH] at hval
    exact hval
  -- Step 2: Contract `cliquePairInd G c a * cliquePairInd H b d` against `hinter` and marginalize.
  have hreal : (homCount (completeGraph (3 * k)) G : ℝ) =
      (homCount (completeGraph (3 * k)) H : ℝ) := by
    rw [← sum_cliquePairInd_cube_eq_homCount G, ← sum_cliquePairInd_cube_eq_homCount H]
    have hdouble_right : ∀ c a' : Fin k → Fin n,
        (∑ b : Fin k → Fin n, ∑ d : Fin k → Fin n,
          L.M (tuplePairIdx c d) (tuplePairIdx a' b)) = 1 := fun c a' => by
      calc (∑ b : Fin k → Fin n, ∑ d : Fin k → Fin n, L.M (tuplePairIdx c d) (tuplePairIdx a' b))
          = ∑ b : Fin k → Fin n, L.M ⟨∅, Nat.zero_le k⟩ (tuplePairIdx a' b) :=
            Finset.sum_congr rfl fun b _ => lasserre_sum_right_tuple L c _
        _ = ∑ b : Fin k → Fin n, L.M (tuplePairIdx a' b) ⟨∅, Nat.zero_le k⟩ :=
            Finset.sum_congr rfl fun b _ => L.symm _ _
        _ = L.M ⟨∅, Nat.zero_le k⟩ ⟨∅, Nat.zero_le k⟩ := lasserre_sum_right_tuple L a' _
        _ = 1 := L.norm_empty
    have hdouble_left : ∀ d b' : Fin k → Fin n,
        (∑ a : Fin k → Fin n, ∑ c : Fin k → Fin n,
          L.M (tuplePairIdx c d) (tuplePairIdx a b')) = 1 := fun d b' => by
      calc (∑ a : Fin k → Fin n, ∑ c : Fin k → Fin n, L.M (tuplePairIdx c d) (tuplePairIdx a b'))
          = ∑ a : Fin k → Fin n, L.M ⟨∅, Nat.zero_le k⟩ (tuplePairIdx a b') :=
            Finset.sum_congr rfl fun a _ => lasserre_sum_left_tuple L d _
        _ = ∑ a : Fin k → Fin n, L.M (tuplePairIdx a b') ⟨∅, Nat.zero_le k⟩ :=
            Finset.sum_congr rfl fun a _ => L.symm _ _
        _ = L.M ⟨∅, Nat.zero_le k⟩ ⟨∅, Nat.zero_le k⟩ := lasserre_sum_left_tuple L b' _
        _ = 1 := L.norm_empty
    have hLHS : (∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n, ∑ c : Fin k → Fin n,
        ∑ d : Fin k → Fin n,
          cliquePairInd G c a * cliquePairInd H b d *
            ∑ a' : Fin k → Fin n, cliquePairInd G a a' * L.M (tuplePairIdx c d) (tuplePairIdx a' b)) =
        ∑ c : Fin k → Fin n, ∑ a : Fin k → Fin n, ∑ a' : Fin k → Fin n,
          cliquePairInd G c a * cliquePairInd G a a' * cliquePairInd G a' c := by
      have hterm : ∀ a b c d a' : Fin k → Fin n,
          cliquePairInd G c a * cliquePairInd H b d *
            (cliquePairInd G a a' * L.M (tuplePairIdx c d) (tuplePairIdx a' b)) =
          (cliquePairInd G c a * cliquePairInd G a a' * cliquePairInd G a' c) *
            L.M (tuplePairIdx c d) (tuplePairIdx a' b) := fun a b c d a' => by
        by_cases hp : IsFinsetPartialIso G H ((tuplePairIdx c d).1 ∪ (tuplePairIdx a' b).1)
        · have heq := cliquePairInd_eq_of_partialIso hp
          rw [cliquePairInd_symm G c a', cliquePairInd_symm H d b] at heq
          rw [← heq]; ring
        · rw [L.partial_iso_support _ _ hp]; ring
      simp_rw [Finset.mul_sum, hterm]
      calc (∑ a, ∑ b, ∑ c, ∑ d, ∑ a',
            (cliquePairInd G c a * cliquePairInd G a a' * cliquePairInd G a' c) *
              L.M (tuplePairIdx c d) (tuplePairIdx a' b))
          = ∑ a, ∑ c, ∑ b, ∑ a', ∑ d,
              (cliquePairInd G c a * cliquePairInd G a a' * cliquePairInd G a' c) *
                L.M (tuplePairIdx c d) (tuplePairIdx a' b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ a', ∑ b, ∑ d,
              (cliquePairInd G c a * cliquePairInd G a a' * cliquePairInd G a' c) *
                L.M (tuplePairIdx c d) (tuplePairIdx a' b) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ c, ∑ a, ∑ a',
              (cliquePairInd G c a * cliquePairInd G a a' * cliquePairInd G a' c) *
                (∑ b, ∑ d, L.M (tuplePairIdx c d) (tuplePairIdx a' b)) := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun a' _ => ?_
            simp_rw [← Finset.mul_sum]
        _ = _ := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun a' _ => by rw [hdouble_right c a', mul_one]
    have hRHS : (∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n, ∑ c : Fin k → Fin n,
        ∑ d : Fin k → Fin n,
          cliquePairInd G c a * cliquePairInd H b d *
            ∑ b' : Fin k → Fin n, cliquePairInd H b' b * L.M (tuplePairIdx c d) (tuplePairIdx a b')) =
        ∑ d : Fin k → Fin n, ∑ b' : Fin k → Fin n, ∑ b : Fin k → Fin n,
          cliquePairInd H d b' * cliquePairInd H b' b * cliquePairInd H b d := by
      have hterm : ∀ a b c d b' : Fin k → Fin n,
          cliquePairInd G c a * cliquePairInd H b d *
            (cliquePairInd H b' b * L.M (tuplePairIdx c d) (tuplePairIdx a b')) =
          (cliquePairInd H d b' * cliquePairInd H b' b * cliquePairInd H b d) *
            L.M (tuplePairIdx c d) (tuplePairIdx a b') := fun a b c d b' => by
        by_cases hp : IsFinsetPartialIso G H ((tuplePairIdx c d).1 ∪ (tuplePairIdx a b').1)
        · have heq := cliquePairInd_eq_of_partialIso hp
          rw [heq]; ring
        · rw [L.partial_iso_support _ _ hp]; ring
      simp_rw [Finset.mul_sum, hterm]
      calc (∑ a, ∑ b, ∑ c, ∑ d, ∑ b',
            (cliquePairInd H d b' * cliquePairInd H b' b * cliquePairInd H b d) *
              L.M (tuplePairIdx c d) (tuplePairIdx a b'))
          = ∑ b, ∑ a, ∑ d, ∑ b', ∑ c,
              (cliquePairInd H d b' * cliquePairInd H b' b * cliquePairInd H b d) *
                L.M (tuplePairIdx c d) (tuplePairIdx a b') := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
        _ = ∑ b, ∑ d, ∑ b', ∑ a, ∑ c,
              (cliquePairInd H d b' * cliquePairInd H b' b * cliquePairInd H b d) *
                L.M (tuplePairIdx c d) (tuplePairIdx a b') := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
        _ = ∑ d, ∑ b', ∑ b,
              (cliquePairInd H d b' * cliquePairInd H b' b * cliquePairInd H b d) *
                (∑ a, ∑ c, L.M (tuplePairIdx c d) (tuplePairIdx a b')) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
            simp_rw [← Finset.mul_sum]
        _ = _ := by
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b' _ =>
              Finset.sum_congr rfl fun b _ => by rw [hdouble_left d b', mul_one]
    have hmid : (∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n, ∑ c : Fin k → Fin n,
        ∑ d : Fin k → Fin n,
          cliquePairInd G c a * cliquePairInd H b d *
            ∑ a' : Fin k → Fin n, cliquePairInd G a a' * L.M (tuplePairIdx c d) (tuplePairIdx a' b)) =
        ∑ a : Fin k → Fin n, ∑ b : Fin k → Fin n, ∑ c : Fin k → Fin n,
        ∑ d : Fin k → Fin n,
          cliquePairInd G c a * cliquePairInd H b d *
            ∑ b' : Fin k → Fin n, cliquePairInd H b' b * L.M (tuplePairIdx c d) (tuplePairIdx a b') :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hinter a b c d]
    exact hLHS.symm.trans (hmid.trans hRHS)
  exact_mod_cast hreal

/-! ## Section 3: General-`k` `SA_{3k-1}` Sharpness Family & Concrete `(C_6, 2 C_3)` Witness -/

/-- Vertex fiber element of the FKS/CFI clique-twist construction over `K_m` with charge
`charge : Fin m → ZMod 2`: a base vertex `u : Fin m` together with incident edge bits
`x : Fin m → ZMod 2` satisfying `x u = 0` and `∑ w, x w = charge u`. -/
abbrev FKSFiber (m : Nat) (charge : Fin m → ZMod 2) : Type :=
  { p : Fin m × (Fin m → ZMod 2) // p.2 p.1 = 0 ∧ (∑ w : Fin m, p.2 w) = charge p.1 }

/-- Number of vertices of `fksCliqueGraph m hm charge`: `m * 2 ^ (m - 2)`. -/
def fksCliqueNumV (m : Nat) : Nat := m * 2 ^ (m - 2)

/-- Explicit index of the `j`-th non-partner, non-self neighbor of `u` in `Fin m` (`m ≥ 2`). -/
private def fksOtherIdx {m : Nat} (hm : 2 ≤ m) (u : Fin m) (j : Fin (m - 2)) : Fin m :=
  ⟨(u.val + 2 + j.val) % m, Nat.mod_lt _ (by omega)⟩

/-- Parity-completion partner `(u + 1) mod m` of `u` in `Fin m` (`m ≥ 2`). -/
private def fksPartner {m : Nat} (hm : 2 ≤ m) (u : Fin m) : Fin m :=
  ⟨(u.val + 1) % m, Nat.mod_lt _ (by omega)⟩

private theorem fksPartner_ne_self {m : Nat} (hm : 2 ≤ m) (u : Fin m) :
    fksPartner hm u ≠ u := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [fksPartner] at hv
  have hu := u.isLt
  rcases Nat.lt_or_ge (u.val + 1) m with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : u.val + 1 = m := by omega
    rw [heq, Nat.mod_self] at hv; omega

private theorem fksOtherIdx_ne_self {m : Nat} (hm : 2 ≤ m) (u : Fin m) (j : Fin (m - 2)) :
    fksOtherIdx hm u j ≠ u := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [fksOtherIdx] at hv
  have hu := u.isLt; have hj := j.isLt
  rcases Nat.lt_or_ge (u.val + 2 + j.val) m with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hsub : (u.val + 2 + j.val) % m = u.val + 2 + j.val - m := by
      have hlt2 : u.val + 2 + j.val - m < m := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
    rw [hsub] at hv; omega

private theorem fksOtherIdx_ne_partner {m : Nat} (hm : 2 ≤ m) (u : Fin m) (j : Fin (m - 2)) :
    fksOtherIdx hm u j ≠ fksPartner hm u := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [fksOtherIdx, fksPartner] at hv
  have hu := u.isLt; have hj := j.isLt
  rcases Nat.lt_or_ge (u.val + 1) m with h1lt | h1ge <;>
    rcases Nat.lt_or_ge (u.val + 2 + j.val) m with h2lt | h2ge
  · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hv; omega
  · have hs2 : (u.val + 2 + j.val) % m = u.val + 2 + j.val - m := by
      rw [Nat.mod_eq_sub_mod h2ge, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt h1lt, hs2] at hv; omega
  · omega
  · have hs1 : (u.val + 1) % m = 0 := by
      have : u.val + 1 = m := by omega
      rw [this, Nat.mod_self]
    have hs2 : (u.val + 2 + j.val) % m = u.val + 2 + j.val - m := by
      rw [Nat.mod_eq_sub_mod h2ge, Nat.mod_eq_of_lt (by omega)]
    rw [hs1, hs2] at hv; omega

private theorem fksOtherIdx_injective {m : Nat} (hm : 2 ≤ m) (u : Fin m) :
    Function.Injective (fksOtherIdx hm u) := by
  intro j₁ j₂ h
  have hv := congrArg Fin.val h
  dsimp only [fksOtherIdx] at hv
  have hu := u.isLt; have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
  ext
  have h1 : (u.val + 2 + j₁.val) % m = (u.val + 2 + j₂.val) % m := hv
  rcases Nat.lt_or_ge (u.val + 2 + j₁.val) m with hlt1 | hge1 <;>
    rcases Nat.lt_or_ge (u.val + 2 + j₂.val) m with hlt2 | hge2
  · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
  · have hs2 : (u.val + 2 + j₂.val) % m = u.val + 2 + j₂.val - m := by
      rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt hlt1, hs2] at h1; omega
  · have hs1 : (u.val + 2 + j₁.val) % m = u.val + 2 + j₁.val - m := by
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
    rw [hs1, Nat.mod_eq_of_lt hlt2] at h1; omega
  · have hs1 : (u.val + 2 + j₁.val) % m = u.val + 2 + j₁.val - m := by
      rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega)]
    have hs2 : (u.val + 2 + j₂.val) % m = u.val + 2 + j₂.val - m := by
      rw [Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)]
    rw [hs1, hs2] at h1; omega

/-- Every `w ∈ Fin m` with `w ≠ u` and `w ≠ fksPartner hm u` lies in the range of `fksOtherIdx`. -/
private theorem fksOtherIdx_surj {m : Nat} (hm : 2 ≤ m) (u w : Fin m)
    (h1 : w ≠ u) (h2 : w ≠ fksPartner hm u) :
    ∃ j : Fin (m - 2), fksOtherIdx hm u j = w := by
  have hu := u.isLt; have hw := w.isLt
  have hne1 : w.val ≠ u.val := fun h => h1 (Fin.ext h)
  have hne2 : w.val ≠ (u.val + 1) % m := fun h => h2 (Fin.ext h)
  let d := (w.val + m - u.val) % m
  have hd_lt : d < m := Nat.mod_lt _ (by omega)
  have hd0 : d ≠ 0 := by
    intro h0
    dsimp only [d] at h0
    rcases Nat.lt_or_ge w.val u.val with hlt | hge
    · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
    · have : (w.val + m - u.val) % m = w.val - u.val := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [this] at h0; omega
  have hd1 : d ≠ 1 := by
    intro h1'
    dsimp only [d] at h1'
    rcases Nat.lt_or_ge w.val u.val with hlt | hge
    · rw [Nat.mod_eq_of_lt (by omega)] at h1'
      have hu1 : u.val + 1 = m := by omega
      have hw0 : w.val = 0 := by omega
      rw [hu1, Nat.mod_self] at hne2; exact hne2 hw0
    · have hs : (w.val + m - u.val) % m = w.val - u.val := by
        have hge' : m ≤ w.val + m - u.val := by omega
        rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hs] at h1'
      have hw1 : w.val = u.val + 1 := by omega
      rw [Nat.mod_eq_of_lt (by omega)] at hne2; exact hne2 hw1
  refine ⟨⟨d - 2, by omega⟩, ?_⟩
  ext
  dsimp only [fksOtherIdx]
  have hd_eq : 2 + (d - 2) = d := by omega
  have hmod : (u.val + 2 + (d - 2)) % m = (u.val + d) % m := by
    congr 1; omega
  rw [hmod]
  dsimp only [d]
  rcases Nat.lt_or_ge w.val u.val with hlt | hge
  · rw [Nat.mod_eq_of_lt (by omega : w.val + m - u.val < m)]
    have hsum : u.val + (w.val + m - u.val) = w.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
  · have hs : (w.val + m - u.val) % m = w.val - u.val := by
      have hge' : m ≤ w.val + m - u.val := by omega
      rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hs]
    have hsum : u.val + (w.val - u.val) = w.val := by omega
    rw [hsum, Nat.mod_eq_of_lt hw]

/- Explicit equivalence between `FKSFiber m charge` and `Fin m × (Fin (m - 2) → ZMod 2)`. -/
private noncomputable def fksFiberEquiv {m : Nat} (hm : 2 ≤ m) (charge : Fin m → ZMod 2) :
    FKSFiber m charge ≃ Fin m × (Fin (m - 2) → ZMod 2) := by
  classical
  let toFun : FKSFiber m charge → Fin m × (Fin (m - 2) → ZMod 2) :=
    fun v => (v.1.1, fun j => v.1.2 (fksOtherIdx hm v.1.1 j))
  let invVec (u : Fin m) (b : Fin (m - 2) → ZMod 2) : Fin m → ZMod 2 := fun w =>
    if w = u then 0
    else if w = fksPartner hm u then charge u + ∑ j : Fin (m - 2), b j
    else if h : ∃ j : Fin (m - 2), fksOtherIdx hm u j = w then b h.choose
    else 0
  have hinv_other : ∀ u b (j : Fin (m - 2)), invVec u b (fksOtherIdx hm u j) = b j := by
    intro u b j
    have h1 := fksOtherIdx_ne_self hm u j
    have h2 := fksOtherIdx_ne_partner hm u j
    have hex : ∃ j', fksOtherIdx hm u j' = fksOtherIdx hm u j := ⟨j, rfl⟩
    dsimp only [invVec]
    simp only [h1, h2, hex, ↓reduceIte, ↓reduceDIte]
    exact congrArg b (fksOtherIdx_injective hm u hex.choose_spec)
  have hinv_sum : ∀ u b, (∑ w : Fin m, invVec u b w) = charge u := by
    intro u b
    let S : Finset (Fin m) := Finset.univ.image (fksOtherIdx hm u)
    have hu_not_S : u ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j => fksOtherIdx_ne_self hm u j
    have hp_not_S : fksPartner hm u ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j => fksOtherIdx_ne_partner hm u j
    have huniv : (Finset.univ : Finset (Fin m)) = insert u (insert (fksPartner hm u) S) := by
      ext w; simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
      by_cases h1 : w = u
      · exact Or.inl h1
      · by_cases h2 : w = fksPartner hm u
        · exact Or.inr (Or.inl h2)
        · obtain ⟨j, rfl⟩ := fksOtherIdx_surj hm u w h1 h2
          exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [huniv, Finset.sum_insert (by simp [Ne.symm (fksPartner_ne_self hm u), hu_not_S]),
      Finset.sum_insert hp_not_S]
    have hu0 : invVec u b u = 0 := by simp [invVec]
    have hpv : invVec u b (fksPartner hm u) = charge u + ∑ j : Fin (m - 2), b j := by
      simp [invVec, fksPartner_ne_self hm u]
    have hS : (∑ w ∈ S, invVec u b w) = ∑ j : Fin (m - 2), b j := by
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => fksOtherIdx_injective hm u h)]
      exact Finset.sum_congr rfl fun j _ => hinv_other u b j
    rw [hu0, hpv, hS, zero_add, add_assoc]
    have htwo : (∑ j : Fin (m - 2), b j) + (∑ j : Fin (m - 2), b j) = 0 := by
      have : ∀ x : ZMod 2, x + x = 0 := by decide
      exact this _
    rw [htwo, add_zero]
  refine
    { toFun := toFun
      invFun := fun p => ⟨(p.1, invVec p.1 p.2), by simp [invVec], hinv_sum p.1 p.2⟩
      left_inv := fun v => by
        apply Subtype.ext; dsimp only [toFun]; refine Prod.ext rfl ?_
        funext w
        by_cases h1 : w = v.1.1
        · subst h1; simp [invVec, v.2.1]
        · by_cases h2 : w = fksPartner hm v.1.1
          · subst h2
            dsimp only [toFun, invVec]
            simp only [fksPartner_ne_self hm v.1.1, ↓reduceIte]
            let vf : Fin m → ZMod 2 := v.1.2
            have hsum_v : (∑ x ∈ (Finset.univ : Finset (Fin m)), vf x) = charge v.1.1 := v.2.2
            let S : Finset (Fin m) := Finset.univ.image (fksOtherIdx hm v.1.1)
            have huniv : (Finset.univ : Finset (Fin m)) =
                insert v.1.1 (insert (fksPartner hm v.1.1) S) := by
              ext x; simp only [Finset.mem_univ, Finset.mem_insert, true_iff]
              by_cases hx1 : x = v.1.1
              · exact Or.inl hx1
              · by_cases hx2 : x = fksPartner hm v.1.1
                · exact Or.inr (Or.inl hx2)
                · obtain ⟨j, rfl⟩ := fksOtherIdx_surj hm v.1.1 x hx1 hx2
                  exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
            have hu_not_S : v.1.1 ∉ S := by
              simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              exact fun j => fksOtherIdx_ne_self hm v.1.1 j
            have hp_not_S : fksPartner hm v.1.1 ∉ S := by
              simp only [S, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
              exact fun j => fksOtherIdx_ne_partner hm v.1.1 j
            have hsum_eq : (∑ x ∈ (Finset.univ : Finset (Fin m)), vf x) =
                ∑ x ∈ insert v.1.1 (insert (fksPartner hm v.1.1) S), vf x :=
              congrArg (fun s => ∑ x ∈ s, vf x) huniv
            rw [hsum_eq, Finset.sum_insert (by simp [Ne.symm (fksPartner_ne_self hm v.1.1), hu_not_S]),
              Finset.sum_insert hp_not_S] at hsum_v
            have hv0 : vf v.1.1 = 0 := v.2.1
            rw [hv0, zero_add] at hsum_v
            have hS : (∑ x ∈ S, vf x) = ∑ j : Fin (m - 2), vf (fksOtherIdx hm v.1.1 j) :=
              Finset.sum_image (fun j₁ _ j₂ _ h => fksOtherIdx_injective hm v.1.1 h)
            rw [hS] at hsum_v
            have h2add : ∀ a c : ZMod 2, a + c + c = a := by decide
            rw [← hsum_v]
            exact h2add _ _
          · obtain ⟨j, rfl⟩ := fksOtherIdx_surj hm v.1.1 w h1 h2
            exact hinv_other v.1.1 (fun j' => v.1.2 (fksOtherIdx hm v.1.1 j')) j
      right_inv := fun ⟨u, b⟩ => Prod.ext rfl (funext fun j => hinv_other u b j) }

/- Explicit equivalence `Fin (fksCliqueNumV m) ≃ FKSFiber m charge` for `2 ≤ m`. -/
private noncomputable def fksVertexEquiv {m : Nat} (hm : 2 ≤ m) (charge : Fin m → ZMod 2) :
    Fin (fksCliqueNumV m) ≃ FKSFiber m charge := by
  have hcard : Fintype.card (Fin m × (Fin (m - 2) → ZMod 2)) = fksCliqueNumV m := by
    simp [fksCliqueNumV]
  exact ((Fintype.equivFinOfCardEq hcard).symm).trans (fksFiberEquiv hm charge).symm

/-- **FKS/CFI clique-twist graph `fksCliqueGraph m hm charge`** over `K_m` (`m ≥ 2`):
vertices are pairs `(u, x)` in `FKSFiber m charge`, and `(u, x) ~ (v, y)` iff `u ≠ v` and
`x v = y u`. -/
noncomputable def fksCliqueGraph (m : Nat) (hm : 2 ≤ m) (charge : Fin m → ZMod 2) :
    SimpleGraphSpec (fksCliqueNumV m) where
  adj a b :=
    let p := (fksVertexEquiv hm charge a).1
    let q := (fksVertexEquiv hm charge b).1
    decide (p.1 ≠ q.1 ∧ p.2 q.1 = q.2 p.1)
  symm a b := by
    dsimp only
    exact decide_eq_decide.mpr ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  irrefl a := by
    dsimp only
    rw [decide_eq_false_iff_not]
    exact fun h => h.1 rfl

/-- The untwisted (`charge = 0`) and single-defect (`charge = δ_0`) FKS clique-twist graphs over
`K_{3k}` (`k ≥ 1`). -/
noncomputable def fksCliqueGraph0 (k : Nat) (hk : 1 ≤ k) : SimpleGraphSpec (fksCliqueNumV (3 * k)) :=
  fksCliqueGraph (3 * k) (by omega) (fun _ => 0)

/-- Single-defect FKS clique-twist graph over `K_{3k}` (`k ≥ 1`) with charge `1` at vertex `0`. -/
noncomputable def fksCliqueGraph1 (k : Nat) (hk : 1 ≤ k) : SimpleGraphSpec (fksCliqueNumV (3 * k)) :=
  fksCliqueGraph (3 * k) (by omega) (fun u => if u.val = 0 then 1 else 0)

/-- Double sum of any symmetric zero-diagonal matrix over `ZMod 2` is `0`. -/
private theorem sum_symm_irrefl_zmod2 {m : Nat} (M : Fin m → Fin m → ZMod 2)
    (hsym : ∀ u v, M u v = M v u) (hirr : ∀ u, M u u = 0) :
    (∑ u : Fin m, ∑ v : Fin m, M u v) = 0 := by
  classical
  have hsplit : (∑ u : Fin m, ∑ v : Fin m, M u v) =
      (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1.val < p.2.val), M p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2.val < p.1.val), M p.1 p.2) := by
    rw [← Fintype.sum_prod_type (f := fun p : Fin m × Fin m => M p.1 p.2)]
    let L := Finset.univ.filter (fun p : Fin m × Fin m => p.1.val < p.2.val)
    let R := Finset.univ.filter (fun p : Fin m × Fin m => p.2.val < p.1.val)
    let D := Finset.univ.filter (fun p : Fin m × Fin m => p.1.val = p.2.val)
    have huniv : (Finset.univ : Finset (Fin m × Fin m)) = (L ∪ R) ∪ D := by
      ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, L, R, D]
      omega
    have hd1 : Disjoint (L ∪ R) D := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_union, Finset.mem_filter, L, R, D] at hp1 hp2
      omega
    have hd2 : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, L, R] at hp1 hp2
      omega
    have hD0 : (∑ p ∈ D, M p.1 p.2) = 0 :=
      Finset.sum_eq_zero fun p hp => by
        have heq : p.1 = p.2 := Fin.ext (Finset.mem_filter.mp hp).2
        rw [heq, hirr]
    calc (∑ p : Fin m × Fin m, M p.1 p.2)
        = ∑ p ∈ (L ∪ R) ∪ D, M p.1 p.2 := by rw [← huniv]
      _ = (∑ p ∈ L, M p.1 p.2) + (∑ p ∈ R, M p.1 p.2) + (∑ p ∈ D, M p.1 p.2) := by
          rw [Finset.sum_union hd1, Finset.sum_union hd2]
      _ = (∑ p ∈ L, M p.1 p.2) + (∑ p ∈ R, M p.1 p.2) := by rw [hD0, add_zero]
  rw [hsplit]
  have heq : (∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2.val < p.1.val), M p.1 p.2) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1.val < p.2.val), M p.1 p.2 :=
    Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp => ⟨(p.2, p.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun p _ => hsym p.1 p.2)
  rw [heq]
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h2 _

/-- The untwisted FKS clique-twist graph `fksCliqueGraph0 k hk` admits a `K_{3k}` homomorphism
(the all-zero section), so `1 ≤ homCount (completeGraph (3 * k)) (fksCliqueGraph0 k hk)`. -/
theorem fksCliqueGraph0_hom_pos (k : Nat) (hk : 1 ≤ k) :
    1 ≤ homCount (completeGraph (3 * k)) (fksCliqueGraph0 k hk) := by
  rw [homCount_eq_sum]
  let φ : Fin (3 * k) → Fin (fksCliqueNumV (3 * k)) := fun u =>
    (fksVertexEquiv (m := 3 * k) (by omega) (fun _ => 0)).symm
      ⟨(u, fun _ => 0), rfl, by simp⟩
  have hhom : isGraphHom (completeGraph (3 * k)) (fksCliqueGraph0 k hk) φ = true := by
    rw [isGraphHom_iff]
    intro u v huv
    have hne : u ≠ v := by simpa [completeGraph] using huv
    dsimp only [fksCliqueGraph0, fksCliqueGraph, φ]
    simp only [Equiv.apply_symm_apply, hne, ne_eq, not_false_eq_true, and_self, decide_true]
  have hle : (if isGraphHom (completeGraph (3 * k)) (fksCliqueGraph0 k hk) φ = true then 1 else 0) ≤
      ∑ ψ : Fin (3 * k) → Fin (fksCliqueNumV (3 * k)),
        if isGraphHom (completeGraph (3 * k)) (fksCliqueGraph0 k hk) ψ = true then 1 else 0 :=
    Finset.single_le_sum (f := fun ψ =>
      if isGraphHom (completeGraph (3 * k)) (fksCliqueGraph0 k hk) ψ = true then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ φ)
  simpa [hhom] using hle

/-- The twisted FKS clique-twist graph `fksCliqueGraph1 k hk` has ZERO homomorphisms from `K_{3k}`:
every `K_{3k}`-clique must pick one vertex per fiber, forcing a symmetric zero-diagonal `ZMod 2`
matrix whose total parity is simultaneously `0` and `1`. -/
theorem fksCliqueGraph1_hom_zero (k : Nat) (hk : 1 ≤ k) :
    homCount (completeGraph (3 * k)) (fksCliqueGraph1 k hk) = 0 := by
  classical
  rw [homCount_eq_sum]
  refine Finset.sum_eq_zero fun φ _ => ?_
  by_cases hhom : isGraphHom (completeGraph (3 * k)) (fksCliqueGraph1 k hk) φ = true
  · exfalso
    have hadj := isGraphHom_iff.mp hhom
    let charge : Fin (3 * k) → ZMod 2 := fun u => if u.val = 0 then 1 else 0
    let e := fksVertexEquiv (m := 3 * k) (by omega) charge
    let fib : Fin (3 * k) → Fin (3 * k) := fun i => (e (φ i)).1.1
    have hinj : Function.Injective fib := by
      intro i j hij
      by_contra hne
      have h := hadj i j (by simp [completeGraph, hne])
      dsimp only [fksCliqueGraph1, fksCliqueGraph] at h
      have h' : (e (φ i)).1.1 ≠ (e (φ j)).1.1 ∧
          (e (φ i)).1.2 (e (φ j)).1.1 = (e (φ j)).1.2 (e (φ i)).1.1 := by
        simpa [e, charge] using h
      exact h'.1 hij
    let σ : Fin (3 * k) ≃ Fin (3 * k) := Equiv.ofBijective fib (Finite.injective_iff_bijective.mp hinj)
    let M : Fin (3 * k) → Fin (3 * k) → ZMod 2 := fun u v => (e (φ (σ.symm u))).1.2 v
    have hfib_inv : ∀ u : Fin (3 * k), (e (φ (σ.symm u))).1.1 = u := fun u => σ.apply_symm_apply u
    have hirr : ∀ u : Fin (3 * k), M u u = 0 := fun u => by
      have h0 := (e (φ (σ.symm u))).2.1
      rwa [hfib_inv u] at h0
    have hsym : ∀ u v : Fin (3 * k), M u v = M v u := fun u v => by
      by_cases huv : u = v
      · subst huv; rfl
      · have hne : σ.symm u ≠ σ.symm v := fun h => huv (σ.symm.injective h)
        have h := hadj (σ.symm u) (σ.symm v) (by simp [completeGraph, hne])
        dsimp only [fksCliqueGraph1, fksCliqueGraph] at h
        have h' : (e (φ (σ.symm u))).1.1 ≠ (e (φ (σ.symm v))).1.1 ∧
            (e (φ (σ.symm u))).1.2 (e (φ (σ.symm v))).1.1 =
            (e (φ (σ.symm v))).1.2 (e (φ (σ.symm u))).1.1 := by
          simpa [e, charge] using h
        have h2 := h'.2
        rwa [hfib_inv u, hfib_inv v] at h2
    have hzero := sum_symm_irrefl_zmod2 M hsym hirr
    have hone : (∑ u : Fin (3 * k), ∑ v : Fin (3 * k), M u v) = 1 := by
      have hrow : ∀ u : Fin (3 * k), (∑ v : Fin (3 * k), M u v) = charge u := fun u => by
        have hs := (e (φ (σ.symm u))).2.2
        rwa [hfib_inv u] at hs
      simp_rw [hrow]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (3 * k))]
      · simp [charge]
      · intro u _ hne
        have hu0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [charge, hu0]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    rw [hzero] at hone
    exact (by decide : (0 : ZMod 2) ≠ 1) hone
  · simp [hhom]

/-- Symmetric zero-diagonal shift predicate for defect fiber `c` over `K_m`. -/
private def IsFKSShift {m : Nat} (v0 c : Fin m) (t : Fin m → Fin m → ZMod 2) : Prop :=
  (∀ u, t u u = 0) ∧ (∀ u v, t u v = t v u) ∧
  (∀ u, (∑ w : Fin m, t u w) = (if u = v0 then (1 : ZMod 2) else 0) + (if u = c then 1 else 0))

/-- Elementary single-edge toggle matrix `E_{c, d}` on `Fin m` (`c ≠ d`). -/
private def edgeToggle {m : Nat} (c d u v : Fin m) : ZMod 2 :=
  if (u = c ∧ v = d) ∨ (u = d ∧ v = c) then 1 else 0

private theorem isFKSShift_slide {m : Nat} {v0 c d : Fin m} (hcd : c ≠ d)
    {t : Fin m → Fin m → ZMod 2} (ht : IsFKSShift v0 c t) :
    IsFKSShift v0 d (fun u v => t u v + edgeToggle c d u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u; dsimp only; rw [ht.1 u, zero_add]
    have h0 : ¬ ((u = c ∧ u = d) ∨ (u = d ∧ u = c)) := by
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact hcd (by first | exact h | exact h.symm)
    simp [edgeToggle, h0]
  · intro u v; dsimp only; rw [ht.2.1 u v]; congr 1
    dsimp only [edgeToggle]; exact if_congr (by tauto) rfl rfl
  · intro u
    dsimp only
    rw [Finset.sum_add_distrib, ht.2.2 u]
    have hsumE : (∑ w : Fin m, edgeToggle c d u w) =
        (if u = c then (1 : ZMod 2) else 0) + (if u = d then 1 else 0) := by
      by_cases huc : u = c
      · subst huc
        rw [Finset.sum_eq_single d]
        · simp [edgeToggle, hcd]
        · intro w _ hne; simp [edgeToggle, hne, hcd]
        · intro ha; exact absurd (Finset.mem_univ _) ha
      · by_cases hud : u = d
        · subst hud
          rw [Finset.sum_eq_single c]
          · simp [edgeToggle, Ne.symm hcd]
          · intro w _ hne; simp [edgeToggle, hne, Ne.symm hcd]
          · intro ha; exact absurd (Finset.mem_univ _) ha
        · simp [edgeToggle, huc, hud]
    rw [hsumE]
    have hcancel : ∀ a b c' : ZMod 2, (a + b) + (b + c') = a + c' := by decide
    exact hcancel _ _ _

/-- **Bijective `(3k - 1)`-pebble indistinguishability of `(fksCliqueGraph0 k, fksCliqueGraph1 k)`:**
Duplicator slides the single parity defect along an unoccupied clique edge in one step. -/
theorem fksClique_bijPebble_3k_minus_one (k : Nat) (hk : 1 ≤ k) :
    DuplicatorWinsBijPebble (fksCliqueGraph0 k hk) (fksCliqueGraph1 k hk) (3 * k - 1) := by
  classical
  let m := 3 * k
  have hm : 2 ≤ m := by omega
  let v0 : Fin m := ⟨0, by omega⟩
  let charge0 : Fin m → ZMod 2 := fun _ => 0
  let charge1 : Fin m → ZMod 2 := fun u => if u.val = 0 then 1 else 0
  have hcharge1 : ∀ u : Fin m, charge1 u = if u = v0 then 1 else 0 := fun u => by
    dsimp only [charge1, v0]; by_cases h : u.val = 0
    · have : u = ⟨0, by omega⟩ := Fin.ext h; simp [this]
    · have : u ≠ ⟨0, by omega⟩ := fun he => h (congrArg Fin.val he); simp [h, this]
  let e0 := fksVertexEquiv hm charge0
  let e1 := fksVertexEquiv hm charge1
  let Win : PebbleConfig (fksCliqueNumV m) (3 * k - 1) → Prop := fun cfg =>
    ∃ (c : Fin m) (t : Fin m → Fin m → ZMod 2), IsFKSShift v0 c t ∧
      ∀ (j : Fin (3 * k - 1)) (p q : Fin (fksCliqueNumV m)), cfg j = some (p, q) →
        (e0 p).1.1 ≠ c ∧ (e1 q).1.1 = (e0 p).1.1 ∧
        (e1 q).1.2 = fun w => (e0 p).1.2 w + t (e0 p).1.1 w
  refine ⟨{
    Win := Win
    start_win := by
      refine ⟨v0, fun _ _ => 0, ⟨fun _ => rfl, fun _ _ => rfl, fun u => ?_⟩,
        fun j _ _ hj => by simp [emptyConfig] at hj⟩
      simp only [Finset.sum_const_zero]
      have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
      exact (h2 _).symm
    win_partialIso := fun cfg hwin => by
      obtain ⟨c, t, ht, hmatch⟩ := hwin
      rw [isPartialIso_eq_true_iff]
      intro i j p₁ q₁ p₂ q₂ hci hcj
      obtain ⟨_, hfib1, hvec1⟩ := hmatch i p₁ q₁ hci
      obtain ⟨_, hfib2, hvec2⟩ := hmatch j p₂ q₂ hcj
      constructor
      · constructor
        · rintro rfl
          apply e1.injective; apply Subtype.ext; apply Prod.ext
          · exact hfib1.trans hfib2.symm
          · exact hvec1.trans hvec2.symm
        · rintro rfl
          apply e0.injective; apply Subtype.ext; apply Prod.ext
          · exact hfib1.symm.trans hfib2
          · funext w
            have hv := congrFun (hvec1.symm.trans hvec2) w
            rw [hfib1.symm.trans hfib2] at hv
            exact add_right_cancel hv
      · dsimp only [fksCliqueGraph0, fksCliqueGraph1, fksCliqueGraph]
        change decide ((e0 p₁).1.1 ≠ (e0 p₂).1.1 ∧ (e0 p₁).1.2 (e0 p₂).1.1 = (e0 p₂).1.2 (e0 p₁).1.1) =
          decide ((e1 q₁).1.1 ≠ (e1 q₂).1.1 ∧ (e1 q₁).1.2 (e1 q₂).1.1 = (e1 q₂).1.2 (e1 q₁).1.1)
        rw [hfib1, hfib2, hvec1, hvec2]
        dsimp only
        refine decide_eq_decide.mpr (and_congr Iff.rfl ?_)
        rw [ht.2.1 (e0 p₂).1.1 (e0 p₁).1.1]
        exact ⟨fun h => congrArg (· + _) h, fun h => add_right_cancel h⟩
    win_step := fun cfg hwin i => by
      obtain ⟨c, t, ht, hmatch⟩ := hwin
      let occ : Finset (Fin m) := (Finset.univ.erase i).biUnion fun j =>
        match cfg j with
        | none => ∅
        | some pq => {(e0 pq.1).1.1}
      have hocc_card : occ.card ≤ 3 * k - 2 := by
        calc occ.card
            ≤ ∑ j ∈ Finset.univ.erase i,
                (match cfg j with | none => (∅ : Finset (Fin m)) | some pq => {(e0 pq.1).1.1}).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
              refine Finset.sum_le_sum fun j _ => ?_
              cases cfg j <;> simp
          _ = (Finset.univ.erase i).card := by simp
          _ = 3 * k - 2 := by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin]; omega
      have hfree_exists : ∃ d : Fin m, d ≠ c ∧ d ∉ occ := by
        have hlt : (insert c occ).card < (Finset.univ : Finset (Fin m)).card := by
          have h1 : (insert c occ).card ≤ occ.card + 1 := Finset.card_insert_le _ _
          simp only [Finset.card_univ, Fintype.card_fin, m]; omega
        obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨d, fun h => hd (Finset.mem_insert.mpr (Or.inl h)),
          fun h => hd (Finset.mem_insert.mpr (Or.inr h))⟩
      obtain ⟨d, hdc, hd_not_occ⟩ := hfree_exists
      let t' : Fin m → Fin m → ZMod 2 := fun u v => t u v + edgeToggle c d u v
      have ht' : IsFKSShift v0 d t' := isFKSShift_slide (Ne.symm hdc) ht
      let shiftVec : Fin m → Fin m → ZMod 2 := fun u => if u = c then t' u else t u
      have hshift_zero : ∀ u, shiftVec u u = 0 := fun u => by
        dsimp only [shiftVec]; split_ifs
        · exact ht'.1 u
        · exact ht.1 u
      have hshift_sum : ∀ u, (∑ w : Fin m, shiftVec u w) = charge1 u := fun u => by
        rw [hcharge1 u]
        dsimp only [shiftVec]
        by_cases huc : u = c
        · subst huc
          simp only [↓reduceIte]
          rw [ht'.2.2 u]
          have hne : ¬ (u = d) := Ne.symm hdc
          simp only [hne, ↓reduceIte, add_zero]
        · simp only [huc, ↓reduceIte]
          rw [ht.2.2 u]
          simp only [huc, ↓reduceIte, add_zero]
      let fFun : Fin (fksCliqueNumV m) → Fin (fksCliqueNumV m) := fun a =>
        let p := e0 a
        e1.symm ⟨(p.1.1, fun w => p.1.2 w + shiftVec p.1.1 w),
          by dsimp only; rw [p.2.1, hshift_zero, add_zero],
          by dsimp only; rw [Finset.sum_add_distrib, p.2.2, hshift_sum, zero_add]⟩
      have hfinj : Function.Injective fFun := fun a₁ a₂ h => by
        have h' := e1.symm.injective h
        have hfib : (e0 a₁).1.1 = (e0 a₂).1.1 := congrArg (fun v => v.1.1) h'
        have hvec : (fun w => (e0 a₁).1.2 w + shiftVec (e0 a₁).1.1 w) =
            (fun w => (e0 a₂).1.2 w + shiftVec (e0 a₂).1.1 w) := congrArg (fun v => v.1.2) h'
        apply e0.injective; apply Subtype.ext; apply Prod.ext hfib
        funext w
        have hw := congrFun hvec w
        rw [hfib] at hw
        exact add_right_cancel hw
      let f : FinBij (fksCliqueNumV m) := finBijOfInjective fFun hfinj
      refine ⟨f, fun a => ?_⟩
      have hf_eq : f.toFun a = fFun a := rfl
      by_cases hac : (e0 a).1.1 = c
      · refine ⟨d, t', ht', fun j p q hj => ?_⟩
        dsimp only [setPebble] at hj
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [hf_eq]
          dsimp only [fFun]
          rw [Equiv.apply_symm_apply]
          refine ⟨by rw [hac]; exact Ne.symm hdc, rfl, funext fun w => ?_⟩
          simp [shiftVec, hac]
        · simp only [hji, ↓reduceIte] at hj
          obtain ⟨hnc, hfib, hvec⟩ := hmatch j p q hj
          have hp_occ : (e0 p).1.1 ∈ occ := by
            refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, ?_⟩
            rw [hj]; exact Finset.mem_singleton_self _
          have hnd : (e0 p).1.1 ≠ d := fun h => hd_not_occ (h ▸ hp_occ)
          refine ⟨hnd, hfib, hvec.trans (funext fun w => ?_)⟩
          dsimp only [t', edgeToggle]
          simp [hnc, hnd]
      · refine ⟨c, t, ht, fun j p q hj => ?_⟩
        dsimp only [setPebble] at hj
        by_cases hji : j = i
        · simp only [hji, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [hf_eq]
          dsimp only [fFun]
          rw [Equiv.apply_symm_apply]
          refine ⟨hac, rfl, funext fun w => ?_⟩
          simp [shiftVec, hac]
        · simp only [hji, ↓reduceIte] at hj
          exact hmatch j p q hj
  }⟩

/-- **Roberson–Seppelt `SA_{3k-1}` Sharpness Theorem (`∀ k ≥ 1`):**
for every `k ≥ 1`, the explicit FKS/CFI clique-twist pair `(fksCliqueGraph0 k, fksCliqueGraph1 k)`
is `(3k - 1)-OWL` and `SA_{3k-1}`-indistinguishable, yet admits NO level-`k` Lasserre SDP
solution (separated by `homCount K_{3k} ≥ 1 ≠ 0`). -/
theorem roberson_seppelt_sa3k_minus_one_sharpness (k : Nat) (hk : 1 ≤ k) :
    DuplicatorWinsBijPebble (fksCliqueGraph0 k hk) (fksCliqueGraph1 k hk) (3 * k - 1) ∧
    Nonempty (SALevelSolution (fksCliqueGraph0 k hk) (fksCliqueGraph1 k hk) (3 * k - 1)) ∧
    IsEmpty (LasserreLevelSolution (fksCliqueGraph0 k hk) (fksCliqueGraph1 k hk) k) := by
  have hpeb := fksClique_bijPebble_3k_minus_one k hk
  refine ⟨hpeb, bijPebble_implies_saLevel hpeb, ⟨fun L => ?_⟩⟩
  have heq := lasserre_k_preserves_3k_clique_hom hk L
  have hpos := fksCliqueGraph0_hom_pos k hk
  have hzero := fksCliqueGraph1_hom_zero k hk
  omega

/-- Concrete `6`-vertex `6`-cycle `C_6`. -/
def graphC6 : SimpleGraphSpec 6 where
  adj u v := decide ((u.val + 1) % 6 = v.val ∨ (v.val + 1) % 6 = u.val)
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

/-- Concrete `6`-vertex disjoint union of two triangles `C_3 ⊔ C_3`. -/
def graphTwoC3 : SimpleGraphSpec 6 where
  adj u v := decide ((u.val < 3 ∧ v.val < 3 ∧ u ≠ v) ∨ (3 ≤ u.val ∧ 3 ≤ v.val ∧ u ≠ v))
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

/-- Choice-free `decide` witness separating `C_6` from `C_3 ⊔ C_3` by triangle homomorphisms:
`homCount K_3 C_6 = 0` whereas `homCount K_3 (C_3 ⊔ C_3) = 12`. -/
theorem c6_vs_two_c3_hom_k3_decide :
    homCount (completeGraph 3) graphC6 = 0 ∧ homCount (completeGraph 3) graphTwoC3 = 12 := by
  decide

/-- Concrete `2-OWL` / `SA_2` indistinguishability of `C_6` and `C_3 ⊔ C_3` (both `2`-regular on
`6` vertices). -/
theorem c6_vs_two_c3_2owl_indistinguishable :
    DuplicatorWinsBijPebble graphC6 graphTwoC3 2 := by
  have hstep : ∀ u v : Fin 6, ∃ f : Fin 6 → Fin 6,
      (∀ x y, f x = f y → x = y) ∧ f u = v ∧ ∀ x, graphC6.adj u x = graphTwoC3.adj v (f x) := by
    have hfin : ∀ u v : Fin 6, ∃ p : List (Fin 6),
        p.length = 6 ∧ p.Nodup ∧ p[u.val]? = some v ∧
        ∀ x : Fin 6, graphC6.adj u x = graphTwoC3.adj v (p.getD x.val 0) := by
      intro u v
      -- Explicit neighbor-preserving permutation of `Fin 6` for each `(u, v)`.
      let u1 : Fin 6 := ⟨(u.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
      let u2 : Fin 6 := ⟨(u.val + 5) % 6, Nat.mod_lt _ (by omega)⟩
      let u3 : Fin 6 := ⟨(u.val + 2) % 6, Nat.mod_lt _ (by omega)⟩
      let u4 : Fin 6 := ⟨(u.val + 3) % 6, Nat.mod_lt _ (by omega)⟩
      let u5 : Fin 6 := ⟨(u.val + 4) % 6, Nat.mod_lt _ (by omega)⟩
      let base : Nat := if v.val < 3 then 0 else 3
      let other : Nat := if v.val < 3 then 3 else 0
      have hbase_le : base ≤ 3 := by dsimp only [base]; split_ifs <;> omega
      have hother_le : other ≤ 3 := by dsimp only [other]; split_ifs <;> omega
      let v1 : Fin 6 := ⟨base + (v.val - base + 1) % 3, by omega⟩
      let v2 : Fin 6 := ⟨base + (v.val - base + 2) % 3, by omega⟩
      let v3 : Fin 6 := ⟨other, by omega⟩
      let v4 : Fin 6 := ⟨other + 1, by omega⟩
      let v5 : Fin 6 := ⟨other + 2, by omega⟩
      let g : Fin 6 → Fin 6 := fun x =>
        if x = u then v
        else if x = u1 then v1
        else if x = u2 then v2
        else if x = u3 then v3
        else if x = u4 then v4
        else v5
      refine ⟨(List.finRange 6).map g, by simp, ?_, ?_, ?_⟩
      · revert u v; decide
      · revert u v; decide
      · revert u v; decide
    intro u v
    obtain ⟨p, hlen, hnd, hget, hadj⟩ := hfin u v
    refine ⟨fun x => p.getD x.val 0, ?_, ?_, hadj⟩
    · intro x y hxy
      have hx : x.val < p.length := by omega
      have hy : y.val < p.length := by omega
      have h1 : p[x.val]'hx = p.getD x.val 0 := by simp [List.getD, hx]
      have h2 : p[y.val]'hy = p.getD y.val 0 := by simp [List.getD, hy]
      have heq : p[x.val]'hx = p[y.val]'hy := h1.trans (hxy.trans h2.symm)
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
    · have hu : u.val < p.length := by omega
      have h1 : p[u.val]? = some (p[u.val]'hu) := List.getElem?_eq_getElem hu
      rw [h1] at hget
      have h2 : p[u.val]'hu = p.getD u.val 0 := by simp [List.getD, hu]
      exact h2.symm.trans (Option.some.inj hget)
  refine ⟨{
    Win := fun cfg => isPartialIso graphC6 graphTwoC3 cfg = true
    start_win := by
      rw [isPartialIso_eq_true_iff]
      intro i _ _ _ _ _ h; simp [emptyConfig] at h
    win_partialIso := fun _ h => h
    win_step := fun cfg hwin i => by
      let j : Fin 2 := ⟨1 - i.val, by have := i.isLt; omega⟩
      have hji : j ≠ i := by intro h; have := congrArg Fin.val h; dsimp only [j] at this; omega
      have hother : ∀ r : Fin 2, r ≠ i → r = j := fun r hr => by
        ext; dsimp only [j]; have := r.isLt; have := i.isLt
        have : r.val ≠ i.val := fun h => hr (Fin.ext h); omega
      cases hcj : cfg j with
      | none =>
          refine ⟨finBijOfInjective id Function.injective_id, fun u => ?_⟩
          rw [isPartialIso_eq_true_iff]
          intro r s u₁ v₁ u₂ v₂ hr hs
          have hri : r = i := by
            by_contra hne
            have hrj := hother r hne
            subst hrj; simp [setPebble, hji, hcj] at hr
          have hsi : s = i := by
            by_contra hne
            have hsj := hother s hne
            subst hsj; simp [setPebble, hji, hcj] at hs
          subst hri; subst hsi
          simp only [setPebble, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr hs
          obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hs
          exact ⟨Iff.rfl, by rw [graphC6.irrefl, graphTwoC3.irrefl]⟩
      | some pq =>
          obtain ⟨fFun, hinj, hfu, hfadj⟩ := hstep pq.1 pq.2
          let f : FinBij 6 := finBijOfInjective fFun hinj
          refine ⟨f, fun u => ?_⟩
          rw [isPartialIso_eq_true_iff]
          intro r s u₁ v₁ u₂ v₂ hr hs
          by_cases hri : r = i <;> by_cases hsi : s = i
          · subst hri; subst hsi
            simp only [setPebble, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hr hs
            obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hs
            exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [graphC6.irrefl, graphTwoC3.irrefl]⟩
          · subst hri; have hsj := hother s hsi; subst hsj
            simp only [setPebble, ↓reduceIte, hji, Option.some.injEq, Prod.mk.injEq] at hr hs
            obtain ⟨rfl, rfl⟩ := hr
            rw [hcj, Option.some.injEq, Prod.mk.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            refine ⟨⟨fun h => by rw [h]; exact hfu, fun h => hinj u pq.1 (h.trans hfu.symm)⟩, ?_⟩
            rw [graphC6.symm, graphTwoC3.symm]
            exact hfadj u
          · have hrj := hother r hri; subst hrj; subst hsi
            simp only [setPebble, ↓reduceIte, hji, Option.some.injEq, Prod.mk.injEq] at hr hs
            rw [hcj, Option.some.injEq, Prod.mk.injEq] at hr
            obtain ⟨rfl, rfl⟩ := hr; obtain ⟨rfl, rfl⟩ := hs
            exact ⟨⟨fun h => by rw [← h]; exact hfu.symm, fun h => hinj pq.1 u (hfu.trans h)⟩,
              hfadj u⟩
          · have hrj := hother r hri; have hsj := hother s hsi; subst hrj; subst hsj
            simp only [setPebble, hji, ↓reduceIte, hcj, Option.some.injEq] at hr hs
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
            exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, by rw [graphC6.irrefl, graphTwoC3.irrefl]⟩
  }⟩

/-- Concrete `k = 1` sharpness witness: `C_6` and `C_3 ⊔ C_3` are `2-OWL` / `SA_2`-indistinguishable,
yet possess NO level-`1` Lasserre SDP solution (`homCount K_3 = 0 ≠ 12`). -/
theorem c6_vs_two_c3_sa2_sharpness_witness :
    DuplicatorWinsBijPebble graphC6 graphTwoC3 2 ∧
    Nonempty (SALevelSolution graphC6 graphTwoC3 2) ∧
    IsEmpty (LasserreLevelSolution graphC6 graphTwoC3 1) := by
  have hpeb := c6_vs_two_c3_2owl_indistinguishable
  refine ⟨hpeb, bijPebble_implies_saLevel hpeb, ⟨fun L => ?_⟩⟩
  have heq := lasserre_k_preserves_3k_clique_hom (le_refl 1) L
  change homCount (completeGraph 3) graphC6 = homCount (completeGraph 3) graphTwoC3 at heq
  have ⟨h0, h12⟩ := c6_vs_two_c3_hom_k3_decide
  omega

end PNP.RobersonSeppeltLasserreTreewidthCore
