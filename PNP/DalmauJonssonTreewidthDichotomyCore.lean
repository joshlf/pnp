/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LMSPathwidthSETHReductionCore
import PNP.HomomorphismBasisMobiusCore
import PNP.CanonicalGraphWidthFamilies
import PNP.Val79CountingReductionCore
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dalmau–Jonsson '04 `#Hom(ℋ)` Treewidth Dichotomy Core

This module formalizes the `#Hom(ℋ)` homomorphism-counting treewidth dichotomy of Dalmau and
Jonsson (*Theor. Comput. Sci.* 329(1–3):315–323, 2004, `doi:10.1016/j.tcs.2004.08.008`; Grohe,
*J. ACM* 54(1):Art. 1, 2007, `doi:10.1145/1206035.1206036`), anchored to
`PNP.HomomorphismBasisMobiusCore`, `PNP.CanonicalGraphWidthFamilies`,
`PNP.LMSPathwidthSETHReductionCore`, and `PNP.Val79CountingReductionCore`:

1. **Bounded-Treewidth Dynamic Programming (`Section 1`):**
   - Constructive recursive dynamic program `homCountDP` over any
     `TreeDecomp (simpleGraphToHypergraph H)`, proved exact (`homCountDP_eq_homCount`) via
     running intersection (`BagTree.LocalRI`) with table size bounded by
     `|T| · (|V(G)| + 1)^{w + 1}` whenever `td.width ≤ w` (`dj04_bounded_treewidth_dp`).

2. **Exact `m × m` Grid Treewidth Transfer (`Section 2`):**
   - Transfers `CanonicalGraphWidthFamilies.grid2Graph_tw_exact` to
     `grid2Simple m : SimpleGraphSpec (m * m)` (`grid2Simple_tw_exact : treeWidth = m` for
     `m ≥ 2`).

3. **Colored Homomorphisms, Grid-Clique Coding, & Minor Contraction (`Section 3`):**
   - Colored host graphs `ColoredHost H`, color-subset inclusion-exclusion
     (`colSurjHomCount_eq_sum_hom_subsets`), universal automorphism factorization
     (`colSurjHomCount_eq_autCount_mul_colHomCount`), exact `2^{|V(H)|}`-query `CountTuringRed`
     from `#ColHom(H, ·)` to `#Hom(H, ·)`, the `k × k` grid-clique encoding (`gridCliqueHost`),
     minor contraction (`colHom_minor_parsimoniousRed`), and the end-to-end `CountTuringRed` from
     `#Sub(K_k, ·)` to `#Hom(H, ·)` whenever `H` contains the `k × k` grid as a minor
     (`dj04_minor_grid_clique_countTuringRed`, `dj04_hom_treewidth_dichotomy`).

## References

- Víctor Dalmau and Peter Jonsson (2004), *"The Complexity of Counting Homomorphisms Seen from
  the Other Side"*, *Theor. Comput. Sci.* 329(1–3):315–323 (`doi:10.1016/j.tcs.2004.08.008`).
- Martin Grohe (2007), *"The Complexity of Homomorphism and Constraint Satisfaction Problems Seen
  from the Other Side"*, *J. ACM* 54(1):Art. 1 (`doi:10.1145/1206035.1206036`).
- Jörg Flum and Martin Grohe (2004), *"The Parameterized Complexity of Counting Problems"*,
  *SIAM J. Comput.* 33(4):892–922 (`doi:10.1137/S0097539703427203`).
-/

set_option autoImplicit false

namespace PNP.DalmauJonssonTreewidthDichotomyCore

open scoped BigOperators
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.DAGResolutionWidthSize (dedupLits memBool mem_dedupLits length_dedupLits_le)
open PNP.GraphBranchWidthAndTreeWidthCore
  (FiniteHypergraph BagTree bagCard TreeDecomp HasTreeWidth
   treeWidth treeWidth_le_of_hasTreeWidth hasTreeWidth_treeWidth tseitinToHypergraph)
open PNP.CanonicalGraphWidthFamilies
  (grid2Graph grid2Graph_tw_exact rectGridVert rectGridEndpoints)
open PNP.LMSPathwidthSETHReductionCore
  (simpleGraphEdges mem_simpleGraphEdges_iff simpleGraphToHypergraph
   simpleGraphToHypergraph_edge_adj simpleGraphToHypergraph_inc_iff
   hasTreeWidth_of_hasPathWidth intervalPathDecomp intervalPathDecomp_width_le)
open PNP.Val79CountingReductionCore
  (CountProblem ParsimoniousRed CountTuringRed parsimoniousRed_to_countTuringRed
   countTuringRed_trans)
open PNP.HomomorphismBasisMobiusCore


private theorem memBool_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  unfold memBool; simp

private theorem mem_incVerts_iff {H : FiniteHypergraph} {e : Fin H.numE} {v : Fin H.numV} :
    v ∈ H.incVerts e ↔ H.inc e v = true := by
  dsimp only [FiniteHypergraph.incVerts, PNP.GraphBranchWidthAndTreeWidthCore.canonSubset]
  simp

/-! ## Section 1: Dalmau–Jonsson '04 `#Hom(ℋ)` Treewidth Dichotomy -/

/-! ### 1A: Constructive Bounded-Treewidth Dynamic Programming (`homCountDP`) -/

/-- Decidable check that `φ : bag.toFinset → Fin b` preserves all edges of `H` inside `bag`. -/
def IsBagHom {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b)
    (bag : List (Fin a)) (φ : bag.toFinset → Fin b) : Prop :=
  ∀ u v : bag.toFinset, H.adj u.1 v.1 = true → G.adj (φ u) (φ v) = true

/-- Decidability of `IsBagHom`. -/
instance instDecidableIsBagHom {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b)
    (bag : List (Fin a)) (φ : bag.toFinset → Fin b) :
    Decidable (IsBagHom H G bag φ) := by
  unfold IsBagHom; infer_instance

/-- Decidable compatibility predicate: child bag assignment `ψ` agrees with parent `φ` on the
intersection `cbag ∩ bag`. -/
def BagCompat {a b : ℕ} (bag cbag : List (Fin a))
    (φ : bag.toFinset → Fin b) (ψ : cbag.toFinset → Fin b) : Prop :=
  ∀ (x : cbag.toFinset) (hx : x.1 ∈ bag.toFinset), ψ x = φ ⟨x.1, hx⟩

/-- Decidability of `BagCompat`. -/
instance instDecidableBagCompat {a b : ℕ} (bag cbag : List (Fin a))
    (φ : bag.toFinset → Fin b) (ψ : cbag.toFinset → Fin b) :
    Decidable (BagCompat bag cbag φ ψ) := by
  unfold BagCompat; infer_instance

mutual
  /-- Recursive tree-decomposition DP counting homomorphism extensions over subtree `t`
  conditioned on root bag assignment `φ : t.bag.toFinset → Fin b`. -/
  def dpCount {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) :
      (t : BagTree a) → (t.bag.toFinset → Fin b) → ℕ
    | .node bag children, φ =>
        letI : Decidable (IsBagHom H G bag φ) := instDecidableIsBagHom H G bag φ
        if IsBagHom H G bag φ then dpCountList H G bag φ children else 0

  /-- Product of compatible child-subtree DP counts across `children`. -/
  def dpCountList {a b : ℕ} (H : SimpleGraphSpec a) (G : SimpleGraphSpec b)
      (bag : List (Fin a)) (φ : bag.toFinset → Fin b) : List (BagTree a) → ℕ
    | [] => 1
    | c :: cs =>
        (∑ ψ : c.bag.toFinset → Fin b,
          if BagCompat bag c.bag φ ψ then dpCount H G c ψ else 0) *
        dpCountList H G bag φ cs
end

/-- **Bounded-Treewidth Homomorphism DP (`homCountDP`):**
sums `dpCount H G td.root φ` over all root-bag assignments `φ : td.root.bag.toFinset → Fin b`. -/
def homCountDP {a b : ℕ} (H : SimpleGraphSpec a)
    (td : TreeDecomp (simpleGraphToHypergraph H)) (G : SimpleGraphSpec b) : ℕ :=
  ∑ φ : td.root.bag.toFinset → Fin b, dpCount H G td.root φ

mutual
  /-- Total DP table entries across all bags of `t` for a host graph on `b` vertices. -/
  def dpTableEntries {a : ℕ} : BagTree a → ℕ → ℕ
    | .node bag children, b => b ^ bag.toFinset.card + dpTableEntriesList children b

  /-- Sum of `dpTableEntries` across a list of child subtrees. -/
  def dpTableEntriesList {a : ℕ} : List (BagTree a) → ℕ → ℕ
    | [], _ => 0
    | c :: cs, b => dpTableEntries c b + dpTableEntriesList cs b
end

private theorem toFinset_card_le_bagCard {a : ℕ} (bag : List (Fin a)) :
    bag.toFinset.card ≤ bagCard bag := by
  dsimp only [bagCard]
  have hsub : bag.toFinset ⊆ (dedupLits bag).toFinset := by
    intro v hv
    rw [List.mem_toFinset] at hv ⊢
    exact mem_dedupLits.mpr hv
  calc bag.toFinset.card
      ≤ (dedupLits bag).toFinset.card := Finset.card_le_card hsub
    _ ≤ (dedupLits bag).length := List.toFinset_card_le _

/-- **DP Table-Size Bound (`dpTableEntries_le`):**
if `t.maxBagCard ≤ w + 1`, then `dpTableEntries t b ≤ t.treeSize * (b + 1) ^ (w + 1)`. -/
theorem dpTableEntries_le {a : ℕ} (b w : ℕ) :
    ∀ t : BagTree a, t.maxBagCard ≤ w + 1 →
      dpTableEntries t b ≤ t.treeSize * (b + 1) ^ (w + 1) := by
  intro t
  obtain ⟨sz, hsz⟩ : ∃ sz, t.treeSize = sz := ⟨t.treeSize, rfl⟩
  induction sz using Nat.strongRecOn generalizing t with
  | ind sz ih =>
      cases t with
      | node bag children =>
          intro hmax
          dsimp only [dpTableEntries, BagTree.treeSize]
          have hbag_le : bag.toFinset.card ≤ w + 1 :=
            (toFinset_card_le_bagCard bag).trans
              ((BagTree.bagCard_root_le_maxBagCard (.node bag children)).trans hmax)
          have hpow : b ^ bag.toFinset.card ≤ (b + 1) ^ (w + 1) := by
            calc b ^ bag.toFinset.card
                ≤ (b + 1) ^ bag.toFinset.card := Nat.pow_le_pow_left (Nat.le_succ b) _
              _ ≤ (b + 1) ^ (w + 1) := Nat.pow_le_pow_right (Nat.succ_pos b) hbag_le
          have hlist : ∀ (cs : List (BagTree a)),
              (∀ c ∈ cs, c.treeSize < sz) →
              (∀ c ∈ cs, c.maxBagCard ≤ w + 1) →
              dpTableEntriesList cs b ≤ BagTree.treeSizeList cs * (b + 1) ^ (w + 1) := by
            intro cs
            induction cs with
            | nil => intro _ _; simp [dpTableEntriesList, BagTree.treeSizeList]
            | cons c cs' ihcs =>
                intro hlt hmc
                dsimp only [dpTableEntriesList, BagTree.treeSizeList]
                have hc1 := ih c.treeSize (hlt c List.mem_cons_self) c rfl (hmc c List.mem_cons_self)
                have hcs := ihcs (fun d hd => hlt d (List.mem_cons_of_mem c hd))
                  (fun d hd => hmc d (List.mem_cons_of_mem c hd))
                rw [Nat.add_mul]; omega
          have hch := hlist children
            (fun c hc => by
              have hlt := BagTree.treeSize_lt_of_mem (bag := bag) hc
              omega)
            (fun c hc => (BagTree.child_maxBagCard_le (.node bag children) hc).trans hmax)
          rw [Nat.add_mul, one_mul]; omega

/-- Subtree edge-closure invariant: every hyperedge incident to a vertex strictly below `t.bag` is
covered inside `t`. -/
def NoEscapingEdge (H : FiniteHypergraph) (t : BagTree H.numV) : Prop :=
  ∀ (e : Fin H.numE) (v : Fin H.numV),
    H.inc e v = true → t.hasVert v = true → v ∉ t.bag → t.coversHyperedge H e = true

private theorem noEscapingEdge_root {H : FiniteHypergraph} (td : TreeDecomp H) :
    NoEscapingEdge H td.root :=
  fun e _ _ _ _ => td.edge_covered e

private theorem noEscapingEdge_child {H : FiniteHypergraph}
    {bag : List (Fin H.numV)} {children : List (BagTree H.numV)}
    (hri : ∀ v : Fin H.numV, (BagTree.node bag children).LocalRI v)
    (hno : NoEscapingEdge H (.node bag children))
    {i : ℕ} (hi : i < children.length) :
    NoEscapingEdge H (children[i]'hi) := by
  intro e v hinc hv_in hv_not_cbag
  have hc_mem : children[i]'hi ∈ children := List.getElem_mem hi
  have hv_not_bag : v ∉ bag := fun hbag => hv_not_cbag ((hri v).down hc_mem hbag hv_in)
  have hv_node : (BagTree.node bag children).hasVert v = true := by
    rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨children[i]'hi, hc_mem, hv_in⟩
  have hcov := hno e v hinc hv_node hv_not_bag
  rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at hcov
  rcases hcov with hbag_cov | hch_cov
  · exfalso
    rw [List.all_eq_true] at hbag_cov
    have hmem_v : v ∈ H.incVerts e :=
      mem_incVerts_iff.mpr hinc
    exact hv_not_bag (memBool_iff.mp (hbag_cov v hmem_v))
  · rw [List.any_eq_true] at hch_cov
    obtain ⟨c', hc', hc'cov⟩ := hch_cov
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc'
    have hv_j : (children[j]'hj).hasVert v = true :=
      BagTree.hasVert_of_coversHyperedge H e (children[j]'hj) hc'cov v hinc
    by_cases hij : i = j
    · subst hij; exact hc'cov
    · exact absurd ((hri v).join hi hj hij hv_in hv_j) hv_not_bag

private theorem simpleGraph_edge_hyperedge {a : ℕ} (H : SimpleGraphSpec a)
    {u v : Fin a} (hadj : H.adj u v = true) :
    ∃ e : Fin (simpleGraphToHypergraph H).numE,
      (simpleGraphToHypergraph H).inc e u = true ∧
      (simpleGraphToHypergraph H).inc e v = true := by
  have hne : u ≠ v := fun h => by subst h; rw [H.irrefl] at hadj; cases hadj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (u, v) ∈ simpleGraphEdges H := (mem_simpleGraphEdges_iff H (u, v)).mpr ⟨hlt, hadj⟩
    obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hmem
    let e : Fin (simpleGraphToHypergraph H).numE := ⟨idx, hidx⟩
    refine ⟨e, ?_, ?_⟩
    · exact (simpleGraphToHypergraph_inc_iff H e u).mpr (Or.inl (congrArg Prod.fst hEq))
    · exact (simpleGraphToHypergraph_inc_iff H e v).mpr (Or.inr (congrArg Prod.snd hEq))
  · have hadj' : H.adj v u = true := by rw [H.symm]; exact hadj
    have hmem : (v, u) ∈ simpleGraphEdges H := (mem_simpleGraphEdges_iff H (v, u)).mpr ⟨hgt, hadj'⟩
    obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hmem
    let e : Fin (simpleGraphToHypergraph H).numE := ⟨idx, hidx⟩
    refine ⟨e, ?_, ?_⟩
    · exact (simpleGraphToHypergraph_inc_iff H e u).mpr (Or.inr (congrArg Prod.snd hEq))
    · exact (simpleGraphToHypergraph_inc_iff H e v).mpr (Or.inl (congrArg Prod.fst hEq))

private theorem hasVertList_mem_iff {a : ℕ} (v : Fin a) :
    ∀ cs : List (BagTree a), BagTree.hasVertList v cs = true ↔ ∃ c ∈ cs, c.hasVert v = true
  | [] => by simp [BagTree.hasVertList]
  | c :: cs => by
      dsimp only [BagTree.hasVertList]
      rw [Bool.or_eq_true, hasVertList_mem_iff v cs]
      exact ⟨fun h => h.elim (fun h1 => ⟨c, List.mem_cons_self, h1⟩)
          (fun ⟨d, hd, hdv⟩ => ⟨d, List.mem_cons_of_mem c hd, hdv⟩),
        fun ⟨d, hd, hdv⟩ => (List.mem_cons.mp hd).elim (fun h => Or.inl (h ▸ hdv))
          (fun h => Or.inr ⟨d, h, hdv⟩)⟩

private theorem dpCount_eq_extCard_pos {a b : ℕ} (hb : 0 < b)
    (H : SimpleGraphSpec a) (G : SimpleGraphSpec b) :
    ∀ (t : BagTree a),
      (∀ v : Fin a, t.LocalRI v) →
      NoEscapingEdge (simpleGraphToHypergraph H) t →
      ∀ (φ : t.bag.toFinset → Fin b),
        dpCount H G t φ =
          (Finset.univ.filter fun f : Fin a → Fin b =>
            (∀ v : Fin a, t.hasVert v = false → f v = ⟨0, hb⟩) ∧
            (∀ x : t.bag.toFinset, f x.1 = φ x) ∧
            (∀ u v : Fin a, t.hasVert u = true → t.hasVert v = true →
              H.adj u v = true → G.adj (f u) (f v) = true)).card := by
  let z0 : Fin b := ⟨0, hb⟩
  intro t
  obtain ⟨sz, hsz⟩ : ∃ sz, t.treeSize = sz := ⟨t.treeSize, rfl⟩
  induction sz using Nat.strongRecOn generalizing t with
  | ind sz ih =>
      cases t with
      | node bag children =>
          dsimp only [BagTree.bag]
          intro hri hno φ
          -- Auxiliary lemma over any sublist prefix/suffix `cs` of children whose vertices are
          -- pairwise disjoint outside `bag`, each satisfying `LocalRI` and `NoEscapingEdge`.
          have hbag_has : ∀ v : Fin a, v ∈ bag → (BagTree.node bag children).hasVert v = true := by
            intro v hv; rw [BagTree.hasVert_node, Bool.or_eq_true]; exact Or.inl (memBool_iff.mpr hv)
          by_cases hbh : IsBagHom H G bag φ
          · -- When `φ` is a valid bag homomorphism, prove the product bijection across `children`.
            dsimp only [dpCount]; simp only [hbh, ↓reduceIte]
            classical
            -- Key edge-routing property for any subset of `children`:
            have hedge_split : ∀ (cs : List (BagTree a)),
                (∀ i j : ℕ, (hi : i < cs.length) → (hj : j < cs.length) → i ≠ j →
                  ∀ v : Fin a, (cs[i]'hi).hasVert v = true → (cs[j]'hj).hasVert v = true → v ∈ bag) →
                (∀ c ∈ cs, ∀ v : Fin a, v ∈ bag → c.hasVert v = true → v ∈ c.bag) →
                (∀ c ∈ cs, ∀ v : Fin a, c.LocalRI v) →
                (∀ c ∈ cs, NoEscapingEdge (simpleGraphToHypergraph H) c) →
                (∀ c ∈ cs, c.treeSize < sz) →
                dpCountList H G bag φ cs =
                  (Finset.univ.filter fun f : Fin a → Fin b =>
                    (∀ v : Fin a, v ∉ bag → BagTree.hasVertList v cs = false → f v = z0) ∧
                    (∀ x : bag.toFinset, f x.1 = φ x) ∧
                    (∀ c ∈ cs, ∀ u v : Fin a, c.hasVert u = true → c.hasVert v = true →
                      H.adj u v = true → G.adj (f u) (f v) = true)).card := by
              intro cs
              induction cs with
              | nil =>
                  intro _ _ _ _ _
                  dsimp only [dpCountList]
                  let f0 : Fin a → Fin b := fun v =>
                    if hv : v ∈ bag.toFinset then φ ⟨v, hv⟩ else z0
                  have heq_s : (Finset.univ.filter fun f : Fin a → Fin b =>
                      (∀ v : Fin a, v ∉ bag → BagTree.hasVertList v [] = false → f v = z0) ∧
                      (∀ x : bag.toFinset, f x.1 = φ x) ∧
                      (∀ c ∈ ([] : List (BagTree a)), ∀ u v : Fin a,
                        c.hasVert u = true → c.hasVert v = true →
                        H.adj u v = true → G.adj (f u) (f v) = true)) = {f0} := by
                    ext f
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                    constructor
                    · rintro ⟨hzero, hbag_eq, _⟩
                      funext v
                      dsimp only [f0]
                      by_cases hv : v ∈ bag.toFinset
                      · simp only [hv, ↓reduceDIte]; exact hbag_eq ⟨v, hv⟩
                      · simp only [hv, ↓reduceDIte]
                        exact hzero v (by rwa [List.mem_toFinset] at hv) rfl
                    · rintro rfl
                      refine ⟨fun v hv _ => ?_, fun x => ?_, fun _ h => nomatch h⟩
                      · dsimp only [f0]
                        have hnv : v ∉ bag.toFinset := by rwa [List.mem_toFinset]
                        simp only [hnv, ↓reduceDIte]
                      · dsimp only [f0]; simp only [x.2, ↓reduceDIte]
                  rw [heq_s, Finset.card_singleton]
              | cons c cs' ihcs =>
                  intro hjoin hdown hri_cs hno_cs hlt_cs
                  dsimp only [dpCountList]
                  have hc_lt : c.treeSize < sz := hlt_cs c List.mem_cons_self
                  have hc_ri : ∀ v, c.LocalRI v := hri_cs c List.mem_cons_self
                  have hc_no : NoEscapingEdge (simpleGraphToHypergraph H) c := hno_cs c List.mem_cons_self
                  have hih_cs := ihcs
                    (fun i j hi hj hne v hv1 hv2 =>
                      hjoin (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (by omega) v
                        (by simpa using hv1) (by simpa using hv2))
                    (fun d hd => hdown d (List.mem_cons_of_mem c hd))
                    (fun d hd => hri_cs d (List.mem_cons_of_mem c hd))
                    (fun d hd => hno_cs d (List.mem_cons_of_mem c hd))
                    (fun d hd => hlt_cs d (List.mem_cons_of_mem c hd))
                  rw [hih_cs]
                  -- First rewrite the sum over `ψ` using `ih` as the cardinality of valid extensions of `c`
                  -- agreeing with `φ` on `c.bag ∩ bag`!
                  let S1 : Finset (Fin a → Fin b) := Finset.univ.filter fun f =>
                    (∀ v : Fin a, c.hasVert v = false → f v = z0) ∧
                    (∀ v : Fin a, ∀ hv : v ∈ bag.toFinset, c.hasVert v = true → f v = φ ⟨v, hv⟩) ∧
                    (∀ u v : Fin a, c.hasVert u = true → c.hasVert v = true →
                      H.adj u v = true → G.adj (f u) (f v) = true)
                  have hsum_c : (∑ ψ : c.bag.toFinset → Fin b,
                      if BagCompat bag c.bag φ ψ then dpCount H G c ψ else 0) = S1.card := by
                    have hpart : S1 = (Finset.univ.filter fun ψ : c.bag.toFinset → Fin b =>
                        BagCompat bag c.bag φ ψ).biUnion fun ψ =>
                        Finset.univ.filter fun f : Fin a → Fin b =>
                          (∀ v : Fin a, c.hasVert v = false → f v = z0) ∧
                          (∀ x : c.bag.toFinset, f x.1 = ψ x) ∧
                          (∀ u v : Fin a, c.hasVert u = true → c.hasVert v = true →
                            H.adj u v = true → G.adj (f u) (f v) = true) := by
                      ext f
                      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
                      constructor
                      · rintro ⟨hz, hbg, hedg⟩
                        refine Finset.mem_biUnion.mpr ⟨fun x => f x.1,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx => ?_⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, fun _ => rfl, hedg⟩⟩
                        have hcv : c.hasVert x.1 = true := by
                          cases c with
                          | node cb cch =>
                              rw [BagTree.hasVert_node, Bool.or_eq_true]
                              exact Or.inl (memBool_iff.mpr (List.mem_toFinset.mp x.2))
                        exact hbg x.1 hx hcv
                      · intro hf
                        obtain ⟨ψ, hψm, hfm⟩ := Finset.mem_biUnion.mp hf
                        have hcomp := (Finset.mem_filter.mp hψm).2
                        obtain ⟨hz, hψ, hedg⟩ := (Finset.mem_filter.mp hfm).2
                        refine ⟨hz, fun v hv hcv => ?_, hedg⟩
                        have hvc : v ∈ c.bag.toFinset :=
                          List.mem_toFinset.mpr (hdown c List.mem_cons_self v (List.mem_toFinset.mp hv) hcv)
                        exact (hψ ⟨v, hvc⟩).trans (hcomp ⟨v, hvc⟩ hv)
                    rw [hpart, Finset.card_biUnion]
                    · rw [← Finset.sum_filter]
                      refine Finset.sum_congr rfl fun ψ _ => ?_
                      exact ih c.treeSize hc_lt c rfl hc_ri hc_no ψ
                    · intro ψ₁ _ ψ₂ _ hne
                      change Disjoint _ _
                      rw [Finset.disjoint_left]
                      intro f hf1 hf2
                      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf1 hf2
                      exact hne (funext fun x => (hf1.2.1 x).symm.trans (hf2.2.1 x))
                  rw [hsum_c]
                  let S2 : Finset (Fin a → Fin b) := Finset.univ.filter fun f =>
                    (∀ v : Fin a, v ∉ bag → BagTree.hasVertList v cs' = false → f v = z0) ∧
                    (∀ x : bag.toFinset, f x.1 = φ x) ∧
                    (∀ d ∈ cs', ∀ u v : Fin a, d.hasVert u = true → d.hasVert v = true →
                      H.adj u v = true → G.adj (f u) (f v) = true)
                  let Stot : Finset (Fin a → Fin b) := Finset.univ.filter fun f =>
                    (∀ v : Fin a, v ∉ bag → BagTree.hasVertList v (c :: cs') = false → f v = z0) ∧
                    (∀ x : bag.toFinset, f x.1 = φ x) ∧
                    (∀ d ∈ c :: cs', ∀ u v : Fin a, d.hasVert u = true → d.hasVert v = true →
                      H.adj u v = true → G.adj (f u) (f v) = true)
                  change S1.card * S2.card = Stot.card
                  rw [← Finset.card_product]
                  -- Disjointness outside `bag`: `c.hasVert v = true ∧ hasVertList v cs' = true → v ∈ bag`!
                  have hdisj_v : ∀ v : Fin a, c.hasVert v = true →
                      BagTree.hasVertList v cs' = true → v ∈ bag := by
                    intro v hcv hcs'v
                    obtain ⟨d, hd, hdv⟩ := (hasVertList_mem_iff v cs').mp hcs'v
                    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
                    exact hjoin 0 (j + 1) (Nat.succ_pos _) (by simpa using hj) (by omega) v
                      (by simpa using hcv) (by simpa using hdv)
                  refine Finset.card_bij (fun p _ => fun v => if c.hasVert v then p.1 v else p.2 v)
                    ?_ ?_ ?_
                  · intro p hp
                    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
                    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp1
                    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
                    simp only [Stot, Finset.mem_filter, Finset.mem_univ, true_and]
                    refine ⟨fun v hv hlist => ?_, fun x => ?_, fun d hd u v hu hv hadj => ?_⟩
                    · dsimp only [BagTree.hasVertList] at hlist
                      rw [Bool.or_eq_false_iff] at hlist
                      simp only [hlist.1, Bool.false_eq_true, ↓reduceIte]
                      exact hp2.1 v hv hlist.2
                    · by_cases hcv : c.hasVert x.1 = true
                      · simp only [hcv, ↓reduceIte]; exact hp1.2.1 x.1 x.2 hcv
                      · simp only [hcv]; exact hp2.2.1 x
                    · rcases List.mem_cons.mp hd with rfl | hd'
                      · simp only [hu, hv, ↓reduceIte]; exact hp1.2.2 u v hu hv hadj
                      · have hu_eq : (if c.hasVert u = true then p.1 u else p.2 u) = p.2 u := by
                          by_cases hcu : c.hasVert u = true
                          · simp only [hcu, ↓reduceIte]
                            have hub : u ∈ bag.toFinset := List.mem_toFinset.mpr
                              (hdisj_v u hcu ((hasVertList_mem_iff u cs').mpr ⟨d, hd', hu⟩))
                            exact (hp1.2.1 u hub hcu).trans (hp2.2.1 ⟨u, hub⟩).symm
                          · simp [hcu]
                        have hv_eq : (if c.hasVert v = true then p.1 v else p.2 v) = p.2 v := by
                          by_cases hcv : c.hasVert v = true
                          · simp only [hcv, ↓reduceIte]
                            have hvb : v ∈ bag.toFinset := List.mem_toFinset.mpr
                              (hdisj_v v hcv ((hasVertList_mem_iff v cs').mpr ⟨d, hd', hv⟩))
                            exact (hp1.2.1 v hvb hcv).trans (hp2.2.1 ⟨v, hvb⟩).symm
                          · simp [hcv]
                        rw [hu_eq, hv_eq]
                        exact hp2.2.2 d hd' u v hu hv hadj
                  · intro p hp q hq heq
                    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
                    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
                    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hq1
                    simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and] at hp2 hq2
                    apply Prod.ext
                    · funext v
                      cases hcv : c.hasVert v with
                      | true => have := congrFun heq v; simpa [hcv] using this
                      | false => exact (hp1.1 v hcv).trans (hq1.1 v hcv).symm
                    · funext v
                      by_cases hcv : c.hasVert v = true
                      · by_cases hvb : v ∈ bag.toFinset
                        · exact (hp2.2.1 ⟨v, hvb⟩).trans (hq2.2.1 ⟨v, hvb⟩).symm
                        · have hcsf : BagTree.hasVertList v cs' = false := by
                            cases h : BagTree.hasVertList v cs' with
                            | false => rfl
                            | true => exact absurd (List.mem_toFinset.mpr (hdisj_v v hcv h)) hvb
                          exact (hp2.1 v (by rwa [List.mem_toFinset] at hvb) hcsf).trans
                            (hq2.1 v (by rwa [List.mem_toFinset] at hvb) hcsf).symm
                      · have := congrFun heq v; simpa [hcv] using this
                  · intro f hf
                    simp only [Stot, Finset.mem_filter, Finset.mem_univ, true_and] at hf
                    let f1 : Fin a → Fin b := fun v => if c.hasVert v then f v else z0
                    let f2 : Fin a → Fin b := fun v =>
                      if v ∈ bag ∨ BagTree.hasVertList v cs' = true then f v else z0
                    refine ⟨(f1, f2), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
                    · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
                      refine ⟨fun v hcf => by simp [f1, hcf],
                        fun v hv hcv => by simp only [f1, hcv, ↓reduceIte]; exact hf.2.1 ⟨v, hv⟩,
                        fun u v hu hv hadj => by
                          simp only [f1, hu, hv, ↓reduceIte]
                          exact hf.2.2 c List.mem_cons_self u v hu hv hadj⟩
                    · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
                      refine ⟨fun v hvb hcsf => by simp [f2, hvb, hcsf],
                        fun x => by simp only [f2, List.mem_toFinset.mp x.2, true_or, ↓reduceIte]; exact hf.2.1 x,
                        fun d hd u v hu hv hadj => by
                          have hu' : BagTree.hasVertList u cs' = true :=
                            (hasVertList_mem_iff u cs').mpr ⟨d, hd, hu⟩
                          have hv' : BagTree.hasVertList v cs' = true :=
                            (hasVertList_mem_iff v cs').mpr ⟨d, hd, hv⟩
                          simp only [f2, hu', hv', or_true, ↓reduceIte]
                          exact hf.2.2 d (List.mem_cons_of_mem c hd) u v hu hv hadj⟩
                    · funext v
                      by_cases hcv : c.hasVert v = true
                      · simp [f1, hcv]
                      · simp only [hcv, f2]
                        by_cases hvb : v ∈ bag ∨ BagTree.hasVertList v cs' = true
                        · simp [hvb]
                        · push Not at hvb
                          simp only [hvb.1, hvb.2]
                          have hcf : c.hasVert v = false := Bool.eq_false_iff.mpr hcv
                          have hcsf : BagTree.hasVertList v cs' = false := Bool.eq_false_iff.mpr hvb.2
                          exact (hf.1 v hvb.1 (by dsimp [BagTree.hasVertList]; simp [hcf, hcsf])).symm
            rw [hedge_split children
              (fun i j hi hj hne v hv1 hv2 => (hri v).join hi hj hne hv1 hv2)
              (fun c hc v hvb hcv => (hri v).down hc hvb hcv)
              (fun c hc v => ((BagTree.localRI_node v bag children).mp (hri v)).1 c hc)
              (fun c hc => by
                obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
                exact noEscapingEdge_child hri hno hi)
              (fun c hc => by have := BagTree.treeSize_lt_of_mem (bag := bag) hc; omega)]
            -- Finally show the two filter sets on `Fin a → Fin b` are IDENTICAL!
            congr 1; ext f
            constructor
            · intro hf
              obtain ⟨_, hzero, hbag_eq, hch_edg⟩ := Finset.mem_filter.mp hf
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_, hbag_eq,
                fun u v hu hv hadj => ?_⟩
              · dsimp only [BagTree.hasVert] at hv
                rw [Bool.or_eq_false_iff] at hv
                exact hzero v (fun h => by rw [memBool_iff.mpr h] at hv; cases hv.1) hv.2
              · by_cases hboth : u ∈ bag ∧ v ∈ bag
                · have hu' : u ∈ bag.toFinset := List.mem_toFinset.mpr hboth.1
                  have hv' : v ∈ bag.toFinset := List.mem_toFinset.mpr hboth.2
                  rw [hbag_eq ⟨u, hu'⟩, hbag_eq ⟨v, hv'⟩]
                  exact hbh ⟨u, hu'⟩ ⟨v, hv'⟩ hadj
                · -- At least one endpoint is strictly below `bag`; `NoEscapingEdge` places `{u, v}`
                  -- inside a single child `c ∈ children`!
                  obtain ⟨e, heu, hev⟩ := simpleGraph_edge_hyperedge H hadj
                  have hcov : (BagTree.node bag children).coversHyperedge (simpleGraphToHypergraph H) e = true := by
                    by_cases hub : u ∈ bag
                    · exact hno e v hev hv (fun hvb => hboth ⟨hub, hvb⟩)
                    · exact hno e u heu hu hub
                  let bag' : List (Fin (simpleGraphToHypergraph H).numV) := bag
                  let ch' : List (BagTree (simpleGraphToHypergraph H).numV) := children
                  have hcov' : (BagTree.node bag' ch').coversHyperedge (simpleGraphToHypergraph H) e = true := hcov
                  rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at hcov'
                  rcases hcov' with hbag_cov | hch_cov
                  · exfalso
                    rw [List.all_eq_true] at hbag_cov
                    have hu_b : u ∈ bag := memBool_iff.mp (hbag_cov u
                      (mem_incVerts_iff.mpr heu))
                    have hv_b : v ∈ bag := memBool_iff.mp (hbag_cov v
                      (mem_incVerts_iff.mpr hev))
                    exact hboth ⟨hu_b, hv_b⟩
                  · rw [List.any_eq_true] at hch_cov
                    obtain ⟨c, hc, hccov⟩ := hch_cov
                    exact hch_edg c hc u v
                      (BagTree.hasVert_of_coversHyperedge _ e c hccov u heu)
                      (BagTree.hasVert_of_coversHyperedge _ e c hccov v hev) hadj
            · intro hf
              obtain ⟨_, hzero, hbag_eq, hedg⟩ := Finset.mem_filter.mp hf
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                fun v hvb hlist => hzero v (by
                  dsimp only [BagTree.hasVert]
                  have hmb : memBool v bag = false := by
                    cases hm : memBool v bag with
                    | false => rfl
                    | true => exact absurd (memBool_iff.mp hm) hvb
                  simp [hmb, hlist]),
                hbag_eq,
                fun c hc u v hu hv hadj => hedg u v
                  (by rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]; exact Or.inr ⟨c, hc, hu⟩)
                  (by rw [BagTree.hasVert_node, Bool.or_eq_true, List.any_eq_true]; exact Or.inr ⟨c, hc, hv⟩)
                  hadj⟩
          · -- When `φ` is NOT a valid bag homomorphism, both sides are `0`.
            dsimp only [dpCount]; simp only [hbh, ↓reduceIte]
            symm; rw [Finset.card_eq_zero]
            ext f
            simp only [Finset.notMem_empty, iff_false]
            intro hf
            obtain ⟨_, _, hbag_eq, hedg⟩ := Finset.mem_filter.mp hf
            apply hbh; intro u v hadj
            rw [← hbag_eq u, ← hbag_eq v]
            exact hedg u.1 v.1 (hbag_has u.1 (List.mem_toFinset.mp u.2))
              (hbag_has v.1 (List.mem_toFinset.mp v.2)) hadj

/-- **Exactness of Bounded-Treewidth Dynamic Programming (`homCountDP_eq_homCount`):**
for every pattern `H`, tree decomposition `td`, and host graph `G`, `homCountDP H td G = homCount H G`. -/
theorem homCountDP_eq_homCount {a b : ℕ} (H : SimpleGraphSpec a)
    (td : TreeDecomp (simpleGraphToHypergraph H)) (G : SimpleGraphSpec b) :
    homCountDP H td G = homCount H G := by
  by_cases hb : 0 < b
  · unfold homCountDP homCount
    let rt : BagTree a := td.root
    have hsum : ∑ φ : rt.bag.toFinset → Fin b, dpCount H G rt φ =
        ∑ φ : rt.bag.toFinset → Fin b,
          (Finset.univ.filter fun f : Fin a → Fin b =>
            (∀ x : rt.bag.toFinset, f x.1 = φ x) ∧ IsHom H G f).card := by
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [dpCount_eq_extCard_pos hb H G rt td.running_intersection (noEscapingEdge_root td) φ]
      congr 1; ext f
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, IsHom]
      constructor
      · rintro ⟨_, hbag, hedg⟩
        exact ⟨hbag, fun u v hadj => hedg u v (td.vert_covered u) (td.vert_covered v) hadj⟩
      · rintro ⟨hbag, hhom⟩
        refine ⟨fun v hv => ?_, hbag, fun u v _ _ hadj => hhom u v hadj⟩
        have hvc : rt.hasVert v = true := td.vert_covered v
        rw [hvc] at hv; cases hv
    change ∑ φ : rt.bag.toFinset → Fin b, dpCount H G rt φ = _
    rw [hsum, ← Finset.card_biUnion]
    · congr 1; ext f
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hf⟩
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨Finset.mem_univ _, hf.2.2⟩
      · intro hf
        rw [Finset.mem_filter] at hf
        exact ⟨fun x => f x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl, hf.2⟩⟩
    · intro φ₁ _ φ₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      rw [Finset.mem_filter] at hf1 hf2
      exact hne (funext fun x => (hf1.2.1 x).symm.trans (hf2.2.1 x))
  · -- Degenerate host `b = 0`: `homCount = 1` iff `a = 0`, else `0`.
    have hb0 : b = 0 := by omega
    subst hb0
    by_cases ha : a = 0
    · subst ha
      have hcard : homCount H G = 1 := by
        unfold homCount
        have hEq : (Finset.univ.filter fun f : Fin 0 → Fin 0 => IsHom H G f) = Finset.univ := by
          ext f; simp [IsHom]
        rw [hEq, Finset.card_univ]; simp
      have hdp : homCountDP H td G = 1 := by
        have hbag0 : ∀ (t : BagTree 0) (φ : t.bag.toFinset → Fin 0), dpCount H G t φ = 1 := by
          intro t
          obtain ⟨sz, hsz⟩ : ∃ sz, t.treeSize = sz := ⟨t.treeSize, rfl⟩
          induction sz using Nat.strongRecOn generalizing t with
          | ind sz ih =>
              cases t with
              | node bag children =>
                  intro (φ : bag.toFinset → Fin 0)
                  have hbh : IsBagHom H G bag φ := fun u => u.1.elim0
                  dsimp only [dpCount]; simp only [hbh, ↓reduceIte]
                  have hlist : ∀ cs : List (BagTree 0), (∀ c ∈ cs, c.treeSize < sz) →
                      dpCountList H G bag φ cs = 1 := by
                    intro cs; induction cs with
                    | nil => intro _; rfl
                    | cons c cs' ihcs =>
                        intro hlt
                        dsimp only [dpCountList]
                        have hc1 := ih c.treeSize (hlt c List.mem_cons_self) c rfl
                        have hcs1 := ihcs (fun d hd => hlt d (List.mem_cons_of_mem c hd))
                        have : IsEmpty c.bag.toFinset := ⟨fun x => x.1.elim0⟩
                        have huniq : (Finset.univ : Finset (c.bag.toFinset → Fin 0)).card = 1 := by
                          simp
                        have hsum1 : (∑ ψ : c.bag.toFinset → Fin 0,
                            if BagCompat bag c.bag φ ψ then dpCount H G c ψ else 0) = 1 := by
                          have heq : (∑ ψ : c.bag.toFinset → Fin 0,
                              if BagCompat bag c.bag φ ψ then dpCount H G c ψ else 0) =
                              ∑ _ψ : c.bag.toFinset → Fin 0, (1 : ℕ) :=
                            Finset.sum_congr rfl fun ψ _ => by
                              have hbc : BagCompat bag c.bag φ ψ := fun x => x.1.elim0
                              simp only [hbc, ↓reduceIte, hc1 ψ]
                          rw [heq, Finset.sum_const, smul_eq_mul, mul_one, huniq]
                        rw [hsum1, hcs1, mul_one]
                  exact hlist children fun c hc => by
                    have := BagTree.treeSize_lt_of_mem (bag := bag) hc; omega
        unfold homCountDP
        have : IsEmpty td.root.bag.toFinset := ⟨fun x => x.1.elim0⟩
        have huniq : (Finset.univ : Finset (td.root.bag.toFinset → Fin 0)).card = 1 := by
          simp
        have heq : (∑ φ : td.root.bag.toFinset → Fin 0, dpCount H G td.root φ) =
            ∑ _φ : td.root.bag.toFinset → Fin 0, (1 : ℕ) :=
          Finset.sum_congr rfl fun φ _ => hbag0 td.root φ
        rw [heq, Finset.sum_const, smul_eq_mul, mul_one, huniq]
      rw [hdp, hcard]
    · have ha_pos : 0 < a := by omega
      have hcard : homCount H G = 0 := by
        unfold homCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _; exact (f ⟨0, ha_pos⟩).elim0
      have hdp : homCountDP H td G = 0 := by
        -- Vertex `v0 := ⟨0, ha_pos⟩` satisfies `td.root.hasVert v0 = true`, so some subtree has a
        -- nonempty bag and therefore `dpCount = 0`!
        have hzero_of_hasVert : ∀ (t : BagTree a), t.hasVert ⟨0, ha_pos⟩ = true →
            ∀ φ : t.bag.toFinset → Fin 0, dpCount H G t φ = 0 := by
          intro t
          obtain ⟨sz, hsz⟩ : ∃ sz, t.treeSize = sz := ⟨t.treeSize, rfl⟩
          induction sz using Nat.strongRecOn generalizing t with
          | ind sz ih =>
              cases t with
              | node bag children =>
                  intro hhv (φ : bag.toFinset → Fin 0)
                  rw [BagTree.hasVert_node, Bool.or_eq_true] at hhv
                  rcases hhv with hbag | hch
                  · exact (φ ⟨⟨0, ha_pos⟩, List.mem_toFinset.mpr (memBool_iff.mp hbag)⟩).elim0
                  · rw [List.any_eq_true] at hch
                    obtain ⟨c, hc, hcv⟩ := hch
                    dsimp only [dpCount]
                    split_ifs
                    · have hlist0 : ∀ cs : List (BagTree a), c ∈ cs →
                          (∀ ψ : c.bag.toFinset → Fin 0, dpCount H G c ψ = 0) →
                          dpCountList H G bag φ cs = 0 := by
                        intro cs; induction cs with
                        | nil => intro h; cases h
                        | cons d ds ihds =>
                            intro hmem hc0
                            dsimp only [dpCountList]
                            rcases List.mem_cons.mp hmem with rfl | hds
                            · have hs0 : (∑ ψ : c.bag.toFinset → Fin 0,
                                  if BagCompat bag c.bag φ ψ then dpCount H G c ψ else 0) = 0 :=
                                Finset.sum_eq_zero fun ψ _ => by rw [hc0 ψ]; simp
                              rw [hs0, zero_mul]
                            · rw [ihds hds hc0, mul_zero]
                      exact hlist0 children hc (ih c.treeSize
                        (by have := BagTree.treeSize_lt_of_mem (bag := bag) hc; omega) c rfl hcv)
                    · rfl
        unfold homCountDP
        exact Finset.sum_eq_zero fun φ _ => hzero_of_hasVert td.root (td.vert_covered ⟨0, ha_pos⟩) φ
      rw [hdp, hcard]

/-- **Dalmau–Jonsson '04 Bounded-Treewidth Easy Side (`dj04_bounded_treewidth_dp`):**
whenever `HasTreeWidth (simpleGraphToHypergraph H) w`, there is a `TreeDecomp` `td` of `H` whose
dynamic program `homCountDP H td G` computes `homCount H G` exactly with at most
`td.root.treeSize * (b + 1) ^ (w + 1)` DP table entries. -/
theorem dj04_bounded_treewidth_dp {a : ℕ} (H : SimpleGraphSpec a) (w : ℕ)
    (htw : HasTreeWidth (simpleGraphToHypergraph H) w) :
    ∃ td : TreeDecomp (simpleGraphToHypergraph H),
      td.width ≤ w ∧
      ∀ {b : ℕ} (G : SimpleGraphSpec b),
        homCountDP H td G = homCount H G ∧
        dpTableEntries td.root b ≤ td.root.treeSize * (b + 1) ^ (w + 1) := by
  obtain ⟨td, htd⟩ := htw
  refine ⟨td, htd, fun G => ⟨homCountDP_eq_homCount H td G, ?_⟩⟩
  have hmax : td.root.maxBagCard ≤ w + 1 := by dsimp only [TreeDecomp.width] at htd; omega
  exact dpTableEntries_le _ w td.root hmax

/-! ### 1B: `grid2Simple m` & Exact Treewidth Transfer from `CanonicalGraphWidthFamilies` -/

/-- Square `m × m` two-dimensional grid as a `SimpleGraphSpec (m * m)`. -/
def grid2Simple (m : ℕ) : SimpleGraphSpec (m * m) where
  adj u v :=
    let ru := u.val / m; let cu := u.val % m
    let rv := v.val / m; let cv := v.val % m
    decide ((ru = rv ∧ (cu + 1 = cv ∨ cv + 1 = cu)) ∨
            (cu = cv ∧ (ru + 1 = rv ∨ rv + 1 = ru)))
  symm u v := by simp only [decide_eq_decide]; tauto
  irrefl u := by simp

private theorem coversHyperedge_of_same_inc {H₁ H₂ : FiniteHypergraph}
    (hV : H₁.numV = H₂.numV)
    (e₁ : Fin H₁.numE) (e₂ : Fin H₂.numE)
    (hinc : ∀ v : Fin H₁.numV, H₁.inc e₁ v = H₂.inc e₂ (Fin.cast hV v)) :
    ∀ t : BagTree H₁.numV,
      t.coversHyperedge H₁ e₁ = true →
      (hV ▸ t : BagTree H₂.numV).coversHyperedge H₂ e₂ = true := by
  cases H₁ with | mk nV1 nE1 inc1 =>
  cases H₂ with | mk nV2 nE2 inc2 =>
  dsimp only at hV; subst hV
  intro t
  obtain ⟨sz, hsz⟩ : ∃ sz, t.treeSize = sz := ⟨t.treeSize, rfl⟩
  induction sz using Nat.strongRecOn generalizing t with
  | ind sz ih =>
      cases t with
      | node bag children =>
          intro hcov
          rw [BagTree.coversHyperedge_node, Bool.or_eq_true] at hcov ⊢
          rcases hcov with hbag | hch
          · left
            rw [List.all_eq_true] at hbag ⊢
            intro v hv
            have hv2 : inc2 e₂ v = true := mem_incVerts_iff.mp hv
            have hv1 : inc1 e₁ v = true := by
              have h := hinc v; dsimp only at h; exact h.trans hv2
            exact hbag v (mem_incVerts_iff.mpr hv1)
          · right
            rw [List.any_eq_true] at hch ⊢
            obtain ⟨c, hc, hccov⟩ := hch
            exact ⟨c, hc, ih c.treeSize
              (by have := BagTree.treeSize_lt_of_mem (bag := bag) hc; omega) c rfl hccov⟩

/-- Hypergraphs on the same vertex set with identical families of hyperedge incidence sets have
identical `HasTreeWidth` predicates and hence equal `treeWidth`. -/
theorem treeWidth_eq_of_same_inc_sets {H₁ H₂ : FiniteHypergraph}
    (hV : H₁.numV = H₂.numV)
    (h12 : ∀ e₁ : Fin H₁.numE, ∃ e₂ : Fin H₂.numE,
      ∀ v : Fin H₁.numV, H₁.inc e₁ v = H₂.inc e₂ (Fin.cast hV v))
    (h21 : ∀ e₂ : Fin H₂.numE, ∃ e₁ : Fin H₁.numE,
      ∀ v : Fin H₁.numV, H₁.inc e₁ v = H₂.inc e₂ (Fin.cast hV v)) :
    treeWidth H₁ = treeWidth H₂ := by
  have hiff : ∀ k : ℕ, HasTreeWidth H₁ k ↔ HasTreeWidth H₂ k := by
    intro k
    have hdir : ∀ {A B : FiniteHypergraph} (hAB : A.numV = B.numV),
        (∀ eB : Fin B.numE, ∃ eA : Fin A.numE,
          ∀ v : Fin A.numV, A.inc eA v = B.inc eB (Fin.cast hAB v)) →
        HasTreeWidth A k → HasTreeWidth B k := by
      intro A B hAB hmap ⟨td, htd⟩
      cases A with | mk nV1 nE1 inc1 =>
      cases B with | mk nV2 nE2 inc2 =>
      dsimp only at hAB; subst hAB
      refine ⟨⟨td.root, td.vert_covered, fun eB => ?_, td.running_intersection⟩, htd⟩
      obtain ⟨eA, heA⟩ := hmap eB
      exact coversHyperedge_of_same_inc (H₁ := ⟨nV1, nE1, inc1⟩) (H₂ := ⟨nV1, nE2, inc2⟩)
        rfl eA eB heA td.root (td.edge_covered eA)
    refine ⟨hdir hV h21, hdir hV.symm fun e₁ => ?_⟩
    obtain ⟨e₂, he₂⟩ := h12 e₁
    exact ⟨e₂, fun v => (he₂ (Fin.cast hV.symm v)).symm.trans (by simp)⟩
  apply le_antisymm
  · exact treeWidth_le_of_hasTreeWidth ((hiff _).mpr (hasTreeWidth_treeWidth H₂))
  · exact treeWidth_le_of_hasTreeWidth ((hiff _).mp (hasTreeWidth_treeWidth H₁))

/-- **Exact `m × m` Grid Treewidth (`grid2Simple_tw_exact`):**
transfers `CanonicalGraphWidthFamilies.grid2Graph_tw_exact` to `grid2Simple m`: for every `m ≥ 2`,
`treeWidth (simpleGraphToHypergraph (grid2Simple m)) = m`. -/
theorem grid2Simple_tw_exact (m : ℕ) (hm : 2 ≤ m) :
    treeWidth (simpleGraphToHypergraph (grid2Simple m)) = m := by
  have htw_ts := grid2Graph_tw_exact m hm
  have hmpos : 0 < m := by omega
  have hV : (simpleGraphToHypergraph (grid2Simple m)).numV =
      (tseitinToHypergraph (grid2Graph m)).numV := rfl
  have h12 : ∀ e₁ : Fin (simpleGraphToHypergraph (grid2Simple m)).numE,
      ∃ e₂ : Fin (tseitinToHypergraph (grid2Graph m)).numE,
        ∀ v : Fin (m * m),
          (simpleGraphToHypergraph (grid2Simple m)).inc e₁ v =
            (tseitinToHypergraph (grid2Graph m)).inc e₂ v := by
    intro e₁
    let es := simpleGraphEdges (grid2Simple m)
    set p := es[e₁.val]'e₁.isLt
    have hadj : (grid2Simple m).adj p.1 p.2 = true :=
      (simpleGraphToHypergraph_edge_adj (grid2Simple m) e₁).2
    dsimp only [grid2Simple] at hadj
    rw [decide_eq_true_eq] at hadj
    -- Build the matching edge index `e₂` in `grid2Graph m` (`rectGridEndpoints m m`).
    have hmk : ∀ (r c : ℕ) (hr : r < m) (hc : c < m) (u : Fin (m * m)),
        u.val / m = r → u.val % m = c → u = rectGridVert m m r c hr hc := by
      intro r c hr hc u hru hcu
      apply Fin.ext; dsimp [rectGridVert]
      have hdm := Nat.div_add_mod u.val m
      rw [hru, hcu, Nat.mul_comm] at hdm; omega
    have hex_ep : ∃ e₂ : Fin (m * (m - 1) + (m - 1) * m),
        (rectGridEndpoints m m e₂ = (p.1, p.2)) ∨ (rectGridEndpoints m m e₂ = (p.2, p.1)) := by
      rcases hadj with ⟨hr, hc1 | hc2⟩ | ⟨hc, hr1 | hr2⟩
      · -- Horizontal `(r, c) - (r, c+1)`.
        let r := p.1.val / m; let c := p.1.val % m
        have hr_lt : r < m := Nat.div_lt_of_lt_mul p.1.isLt
        have hc_lt : c < m - 1 := by
          have : p.2.val % m < m := Nat.mod_lt _ hmpos; omega
        have he_lt : r * (m - 1) + c < m * (m - 1) := by
          calc r * (m - 1) + c < r * (m - 1) + (m - 1) := Nat.add_lt_add_left hc_lt _
            _ = (r + 1) * (m - 1) := (Nat.succ_mul r (m - 1)).symm
            _ ≤ m * (m - 1) := Nat.mul_le_mul_right _ hr_lt
        refine ⟨⟨r * (m - 1) + c, by omega⟩, Or.inl ?_⟩
        unfold rectGridEndpoints; simp only [he_lt, ↓reduceDIte]
        have hd : (r * (m - 1) + c) / (m - 1) = r := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc_lt, Nat.add_zero]
        have hrm : (r * (m - 1) + c) % (m - 1) = c := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
        apply Prod.ext
        · exact (hmk r c hr_lt (by omega) p.1 rfl rfl).symm ▸ by simp [hd, hrm]
        · exact (hmk r (c + 1) hr_lt (by omega) p.2 hr.symm hc1.symm).symm ▸ by simp [hd, hrm]
      · -- Horizontal reversed `(r, c') - (r, c'+1)` with `p.2 = (r, c')`.
        let r := p.2.val / m; let c := p.2.val % m
        have hr_lt : r < m := Nat.div_lt_of_lt_mul p.2.isLt
        have hc_lt : c < m - 1 := by
          have : p.1.val % m < m := Nat.mod_lt _ hmpos; omega
        have he_lt : r * (m - 1) + c < m * (m - 1) := by
          calc r * (m - 1) + c < r * (m - 1) + (m - 1) := Nat.add_lt_add_left hc_lt _
            _ = (r + 1) * (m - 1) := (Nat.succ_mul r (m - 1)).symm
            _ ≤ m * (m - 1) := Nat.mul_le_mul_right _ hr_lt
        refine ⟨⟨r * (m - 1) + c, by omega⟩, Or.inr ?_⟩
        unfold rectGridEndpoints; simp only [he_lt, ↓reduceDIte]
        have hd : (r * (m - 1) + c) / (m - 1) = r := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc_lt, Nat.add_zero]
        have hrm : (r * (m - 1) + c) % (m - 1) = c := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
        apply Prod.ext
        · exact (hmk r c hr_lt (by omega) p.2 rfl rfl).symm ▸ by simp [hd, hrm]
        · exact (hmk r (c + 1) hr_lt (by omega) p.1 hr hc2.symm).symm ▸ by simp [hd, hrm]
      · -- Vertical `(r, c) - (r+1, c)`.
        let r := p.1.val / m; let c := p.1.val % m
        have hr_lt : r < m - 1 := by
          have : p.2.val / m < m := Nat.div_lt_of_lt_mul p.2.isLt; omega
        have hc_lt : c < m := Nat.mod_lt _ hmpos
        have hoff_lt : r * m + c < (m - 1) * m := by
          calc r * m + c < r * m + m := Nat.add_lt_add_left hc_lt _
            _ = (r + 1) * m := (Nat.succ_mul r m).symm
            _ ≤ (m - 1) * m := Nat.mul_le_mul_right _ hr_lt
        refine ⟨⟨m * (m - 1) + (r * m + c), by omega⟩, Or.inl ?_⟩
        unfold rectGridEndpoints
        simp only [Nat.not_lt.mpr (Nat.le_add_right (m * (m - 1)) (r * m + c)), ↓reduceDIte]
        have hsub : m * (m - 1) + (r * m + c) - m * (m - 1) = r * m + c := by omega
        have hd : (r * m + c) / m = r := by
          rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hc_lt, Nat.add_zero]
        have hrm : (r * m + c) % m = c := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
        apply Prod.ext
        · exact (hmk r c (by omega) hc_lt p.1 rfl rfl).symm ▸ by simp [hsub, hd, hrm]
        · exact (hmk (r + 1) c (by omega) hc_lt p.2 hr1.symm hc.symm).symm ▸ by simp [hsub, hd, hrm]
      · -- Vertical reversed `(r', c) - (r'+1, c)` with `p.2 = (r', c)`.
        let r := p.2.val / m; let c := p.2.val % m
        have hr_lt : r < m - 1 := by
          have : p.1.val / m < m := Nat.div_lt_of_lt_mul p.1.isLt; omega
        have hc_lt : c < m := Nat.mod_lt _ hmpos
        have hoff_lt : r * m + c < (m - 1) * m := by
          calc r * m + c < r * m + m := Nat.add_lt_add_left hc_lt _
            _ = (r + 1) * m := (Nat.succ_mul r m).symm
            _ ≤ (m - 1) * m := Nat.mul_le_mul_right _ hr_lt
        refine ⟨⟨m * (m - 1) + (r * m + c), by omega⟩, Or.inr ?_⟩
        unfold rectGridEndpoints
        simp only [Nat.not_lt.mpr (Nat.le_add_right (m * (m - 1)) (r * m + c)), ↓reduceDIte]
        have hsub : m * (m - 1) + (r * m + c) - m * (m - 1) = r * m + c := by omega
        have hd : (r * m + c) / m = r := by
          rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hc_lt, Nat.add_zero]
        have hrm : (r * m + c) % m = c := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
        apply Prod.ext
        · exact (hmk r c (by omega) hc_lt p.2 rfl rfl).symm ▸ by simp [hsub, hd, hrm]
        · exact (hmk (r + 1) c (by omega) hc_lt p.1 hr2.symm hc).symm ▸ by simp [hsub, hd, hrm]
    obtain ⟨e₂, he₂⟩ := hex_ep
    refine ⟨e₂, fun v => ?_⟩
    dsimp only [simpleGraphToHypergraph, tseitinToHypergraph, grid2Graph,
      PNP.CanonicalGraphWidthFamilies.rectGridGraph]
    rcases he₂ with h | h
    · simp only [h]; rfl
    · simp only [h, Bool.or_comm]; rfl
  have h21 : ∀ e₂ : Fin (tseitinToHypergraph (grid2Graph m)).numE,
      ∃ e₁ : Fin (simpleGraphToHypergraph (grid2Simple m)).numE,
        ∀ v : Fin (m * m),
          (simpleGraphToHypergraph (grid2Simple m)).inc e₁ v =
            (tseitinToHypergraph (grid2Graph m)).inc e₂ v := by
    intro e₂
    set ep := rectGridEndpoints m m e₂
    have hadj : (grid2Simple m).adj ep.1 ep.2 = true := by
      dsimp only [ep, rectGridEndpoints]
      split_ifs with h
      · let r := e₂.val / (m - 1); let c := e₂.val % (m - 1)
        have hc_lt : c < m - 1 := Nat.mod_lt _ (by omega)
        have hd1 : (r * m + c) / m = r := by
          rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hm1 : (r * m + c) % m = c := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hd2 : (r * m + (c + 1)) / m = r := by
          rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hm2 : (r * m + (c + 1)) % m = c + 1 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        dsimp only [grid2Simple, rectGridVert]
        rw [hd1, hm1, hd2, hm2]; simp
      · let r := (e₂.val - m * (m - 1)) / m; let c := (e₂.val - m * (m - 1)) % m
        have hc_lt : c < m := Nat.mod_lt _ hmpos
        have hd1 : (r * m + c) / m = r := by
          rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hc_lt, Nat.add_zero]
        have hm1 : (r * m + c) % m = c := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
        have hd2 : ((r + 1) * m + c) / m = r + 1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hc_lt, Nat.add_zero]
        have hm2 : ((r + 1) * m + c) % m = c := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt]
        dsimp only [grid2Simple, rectGridVert]
        rw [hd1, hm1, hd2, hm2]; simp
    have hlt_ep : ep.1 < ep.2 := by
      dsimp only [ep, rectGridEndpoints]
      split_ifs with h
      · dsimp only [rectGridVert]; exact Fin.mk_lt_mk.mpr (by omega)
      · dsimp only [rectGridVert]; exact Fin.mk_lt_mk.mpr (by rw [Nat.succ_mul]; omega)
    have hmem : ep ∈ simpleGraphEdges (grid2Simple m) :=
      (mem_simpleGraphEdges_iff (grid2Simple m) ep).mpr ⟨hlt_ep, hadj⟩
    obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨idx, hidx⟩, fun v => ?_⟩
    dsimp only [simpleGraphToHypergraph, tseitinToHypergraph, grid2Graph,
      PNP.CanonicalGraphWidthFamilies.rectGridGraph]
    rw [hEq]
  exact (treeWidth_eq_of_same_inc_sets hV h12 h21).trans htw_ts

/-! ### 1C: Colored Homomorphisms, Inclusion-Exclusion, Grid-Clique Coding, & Minor Contraction -/

/-- An `H`-colored host graph `Γ` whose edges only run between `H`-adjacent color classes. -/
structure ColoredHost {a : ℕ} (H : SimpleGraphSpec a) : Type where
  -- Number of vertices in the colored host graph.
  numV : ℕ
  -- Underlying simple host graph.
  graph : SimpleGraphSpec numV
  -- Vertex coloring into `V(H) = Fin a`.
  color : Fin numV → Fin a
  -- Edges only connect vertices whose colors are adjacent in `H`.
  edge_compat : ∀ x y : Fin numV, graph.adj x y = true → H.adj (color x) (color y) = true

/-- Vertex-count instance size of a `ColoredHost H`. -/
def colHostSize {a : ℕ} {H : SimpleGraphSpec a} (Γ : ColoredHost H) : ℕ := Γ.numV

/-- Predicate for a color-preserving homomorphism `f : H → Γ` (`Γ.color (f u) = u`). -/
def IsColHom {a : ℕ} (H : SimpleGraphSpec a) (Γ : ColoredHost H) (f : Fin a → Fin Γ.numV) : Prop :=
  IsHom H Γ.graph f ∧ ∀ u : Fin a, Γ.color (f u) = u

/-- Decidability of `IsColHom`. -/
instance instDecidableIsColHom {a : ℕ} (H : SimpleGraphSpec a) (Γ : ColoredHost H)
    (f : Fin a → Fin Γ.numV) : Decidable (IsColHom H Γ f) := by
  unfold IsColHom; infer_instance

/-- Exact count of color-preserving homomorphisms `colHom(H, Γ)`. -/
def colHomCount {a : ℕ} (H : SimpleGraphSpec a) (Γ : ColoredHost H) : ℕ :=
  (Finset.univ.filter fun f : Fin a → Fin Γ.numV => IsColHom H Γ f).card

/-- Exact count of color-surjective homomorphisms `f : H → Γ` hitting all `a` color classes. -/
def colSurjHomCount {a : ℕ} (H : SimpleGraphSpec a) (Γ : ColoredHost H) : ℕ :=
  (Finset.univ.filter fun f : Fin a → Fin Γ.numV =>
    IsHom H Γ.graph f ∧ ∀ c : Fin a, ∃ u : Fin a, Γ.color (f u) = c).card

/-- Induced subgraph of `Γ.graph` keeping only vertices whose color lies in `S : Finset (Fin a)`. -/
def colorSubhost {a : ℕ} {H : SimpleGraphSpec a} (Γ : ColoredHost H)
    (S : Finset (Fin a)) : GraphObj :=
  ⟨_, inducedSubgraph Γ.graph (Finset.univ.filter fun x : Fin Γ.numV => Γ.color x ∈ S)⟩

/-- **Exact Color-Subset Inclusion-Exclusion (`colSurjHomCount_eq_sum_hom_subsets`):**
`colSurjHomCount H Γ = ∑_{S ⊆ Fin a} (-1)^{a - |S|} · hom(H, Γ[S])`. -/
theorem colSurjHomCount_eq_sum_hom_subsets {a : ℕ} (H : SimpleGraphSpec a) (Γ : ColoredHost H) :
    (colSurjHomCount H Γ : ℤ) =
      ∑ S : Finset (Fin a), (-1 : ℤ) ^ (a - S.card) * (homCount H (colorSubhost Γ S).2 : ℤ) := by
  have hsub_hom : ∀ S : Finset (Fin a),
      homCount H (colorSubhost Γ S).2 =
        (Finset.univ.filter fun f : Fin a → Fin Γ.numV =>
          IsHom H Γ.graph f ∧ ∀ u : Fin a, Γ.color (f u) ∈ S).card := by
    intro S
    unfold colorSubhost
    rw [homCount_inducedSubgraph]
    congr 1; ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hrhs : ∑ S : Finset (Fin a), (-1 : ℤ) ^ (a - S.card) *
        (homCount H (colorSubhost Γ S).2 : ℤ) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin a → Fin Γ.numV => IsHom H Γ.graph f),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin a) =>
            (Finset.univ.image (fun u => Γ.color (f u))) ⊆ S),
          (-1 : ℤ) ^ (a - S.card) := by
    trans ∑ S : Finset (Fin a),
        ∑ f ∈ Finset.univ.filter (fun f : Fin a → Fin Γ.numV =>
          IsHom H Γ.graph f ∧ ∀ u : Fin a, Γ.color (f u) ∈ S), (-1 : ℤ) ^ (a - S.card)
    · refine Finset.sum_congr rfl fun S _ => ?_
      rw [hsub_hom S, Finset.sum_const, nsmul_eq_mul, mul_comm]
    · simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : IsHom H Γ.graph f
      · simp only [hf, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hiff : (∀ u : Fin a, Γ.color (f u) ∈ S) ↔
            Finset.univ.image (fun u => Γ.color (f u)) ⊆ S := by
          simp [Finset.subset_iff]
        by_cases h : ∀ u : Fin a, Γ.color (f u) ∈ S
        · simp only [h, hiff.mp h, implies_true, ↓reduceIte]
        · simp only [h, show ¬ (Finset.univ.image (fun u => Γ.color (f u)) ⊆ S) from
            fun h' => h (hiff.mpr h'), ↓reduceIte]
      · simp [hf]
  rw [hrhs]
  -- Evaluate the inner alternating sum over supersets `I ⊆ S ⊆ univ`: equals `1` iff `I = univ`, else `0`!
  have hinner : ∀ I : Finset (Fin a),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin a) => I ⊆ S), (-1 : ℤ) ^ (a - S.card)) =
        if I = Finset.univ then 1 else 0 := by
    intro I
    let T := Finset.univ \ I
    have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin a) => I ⊆ S), (-1 : ℤ) ^ (a - S.card) =
        ∑ D ∈ T.powerset, (-1 : ℤ) ^ (T.card - D.card) := by
      refine Finset.sum_bij (fun S _ => S \ I) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        intro x hx; rw [Finset.mem_sdiff] at hx ⊢; exact ⟨Finset.mem_univ x, hx.2⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
        rw [← Finset.union_sdiff_of_subset hS₁, ← Finset.union_sdiff_of_subset hS₂, hEq]
      · intro D hD
        rw [Finset.mem_powerset] at hD
        refine ⟨I ∪ D, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩, ?_⟩
        ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hxI | hxD, hxnI⟩
          · exact absurd hxI hxnI
          · exact hxD
        · intro hxD
          exact ⟨Or.inr hxD, (Finset.mem_sdiff.mp (hD hxD)).2⟩
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hcardI : I.card ≤ S.card := Finset.card_le_card hS
        have hcardS : S.card ≤ a := by
          simpa [Fintype.card_fin] using Finset.card_le_univ S
        have hT : T.card = a - I.card := by
          dsimp only [T]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ I)]
          simp [Fintype.card_fin]
        have hSD : (S \ I).card = S.card - I.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS]
        congr 1; omega
    rw [hbij]
    have hflip : ∑ D ∈ T.powerset, (-1 : ℤ) ^ (T.card - D.card) =
        ∑ D ∈ T.powerset, (-1 : ℤ) ^ D.card := by
      refine Finset.sum_bij (fun D _ => T \ D) ?_ ?_ ?_ ?_
      · intro D _; rw [Finset.mem_powerset]; exact Finset.sdiff_subset
      · intro D₁ hD₁ D₂ hD₂ hEq
        rw [Finset.mem_powerset] at hD₁ hD₂
        rw [← Finset.sdiff_sdiff_eq_self hD₁, ← Finset.sdiff_sdiff_eq_self hD₂, hEq]
      · intro D hD
        rw [Finset.mem_powerset] at hD
        exact ⟨T \ D, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hD⟩
      · intro D hD
        rw [Finset.mem_powerset] at hD
        conv_rhs => rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hD]
    rw [hflip]
    by_cases hI : I = Finset.univ
    · simp only [hI, ↓reduceIte]
      have hT0 : T = ∅ := by dsimp [T]; rw [hI, Finset.sdiff_self]
      rw [hT0]; simp
    · simp only [hI, ↓reduceIte]
      have hTne : T.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hT0
        apply hI
        ext x; simp only [Finset.mem_univ, iff_true]
        by_contra hx
        have : x ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        rw [hT0] at this; exact Finset.notMem_empty x this
      obtain ⟨x0, hx0⟩ := hTne
      have hpart : T.powerset =
          (T.erase x0).powerset ∪ ((T.erase x0).powerset.image (insert x0)) := by
        ext D; simp only [Finset.mem_powerset, Finset.mem_union, Finset.mem_image]
        constructor
        · intro hDT
          by_cases hmem : x0 ∈ D
          · right
            refine ⟨D.erase x0, fun y hy => ?_, Finset.insert_erase hmem⟩
            exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hDT (Finset.mem_of_mem_erase hy)⟩
          · left
            intro y hy
            exact Finset.mem_erase.mpr ⟨fun h => hmem (h ▸ hy), hDT hy⟩
        · rintro (hsub | ⟨D', hsub, rfl⟩)
          · exact hsub.trans (Finset.erase_subset _ _)
          · exact Finset.insert_subset_iff.mpr ⟨hx0, hsub.trans (Finset.erase_subset _ _)⟩
      have hdisj : Disjoint (T.erase x0).powerset ((T.erase x0).powerset.image (insert x0)) := by
        rw [Finset.disjoint_left]
        intro D hD1 hD2
        obtain ⟨D', _, rfl⟩ := Finset.mem_image.mp hD2
        exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hD1 (Finset.mem_insert_self x0 D'))).1 rfl
      rw [hpart, Finset.sum_union hdisj, Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun D hD => ?_
        have hx0_nmem : x0 ∉ D := fun h =>
          (Finset.mem_erase.mp (Finset.mem_powerset.mp hD h)).1 rfl
        rw [Finset.card_insert_of_notMem hx0_nmem, pow_succ]; ring
      · intro D₁ hD₁ D₂ hD₂ hEq
        have h1 : x0 ∉ D₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hD₁ h)).1 rfl
        have h2 : x0 ∉ D₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hD₂ h)).1 rfl
        have := congrArg (fun S => S.erase x0) hEq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  trans ∑ f ∈ Finset.univ.filter (fun f : Fin a → Fin Γ.numV => IsHom H Γ.graph f),
      (if Finset.univ.image (fun u => Γ.color (f u)) = Finset.univ then (1 : ℤ) else 0)
  · unfold colSurjHomCount
    rw [Finset.sum_boole]
    norm_cast
    congr 1; ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hhom, hsurj⟩
      refine ⟨hhom, ?_⟩
      ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact hsurj c
    · rintro ⟨hhom, himg⟩
      refine ⟨hhom, fun c => ?_⟩
      have : c ∈ Finset.univ.image (fun u => Γ.color (f u)) := by rw [himg]; exact Finset.mem_univ c
      simpa using this
  · exact Finset.sum_congr rfl fun f _ => (hinner _).symm

/-- **Universal Automorphism Factorization (`colSurjHomCount_eq_autCount_mul_colHomCount`):**
for EVERY simple graph `H` and EVERY `H`-colored host `Γ`,
`colSurjHomCount H Γ = autCount H * colHomCount H Γ`. -/
theorem colSurjHomCount_eq_autCount_mul_colHomCount {a : ℕ}
    (H : SimpleGraphSpec a) (Γ : ColoredHost H) :
    colSurjHomCount H Γ = autCount H * colHomCount H Γ := by
  -- Any bijective homomorphism `π : H → H` on finite `Fin a` is a graph automorphism!
  have hbij_hom_isAut : ∀ (π : Equiv.Perm (Fin a)),
      (∀ u v : Fin a, H.adj u v = true → H.adj (π u) (π v) = true) → IsAut H π := by
    intro π hhom u v
    let E : Finset (Fin a × Fin a) := Finset.univ.filter fun p => H.adj p.1 p.2 = true
    let mapE : Fin a × Fin a → Fin a × Fin a := fun p => (π p.1, π p.2)
    have hsub : E.image mapE ⊆ E := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hhom p.1 p.2 hp
    have hinj : Set.InjOn mapE E := fun p _ q _ hEq => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
      exact Prod.ext (π.injective h1) (π.injective h2)
    have heqE : E.image mapE = E :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
    cases huv : H.adj u v with
    | true => exact hhom u v huv
    | false =>
        cases hπ : H.adj (π u) (π v) with
        | false => rfl
        | true =>
            exfalso
            have hmem : (π u, π v) ∈ E.image mapE := by
              rw [heqE]; simp [E, hπ]
            obtain ⟨p, hp, hpEq⟩ := Finset.mem_image.mp hmem
            obtain ⟨h1, h2⟩ := Prod.mk.inj hpEq
            have hu : p.1 = u := π.injective h1
            have hv : p.2 = v := π.injective h2
            simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, hu, hv] at hp
            rw [huv] at hp; cases hp
  unfold colSurjHomCount autCount colHomCount
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => fun u => p.2 (p.1 u)) ?_ ?_ ?_
  · intro p hp
    rcases p with ⟨π, g⟩
    obtain ⟨hπ, hg⟩ := Finset.mem_product.mp hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ hg ⊢
    refine ⟨fun u v hadj => hg.1 (π u) (π v) (by rw [hπ u v]; exact hadj), fun c => ?_⟩
    exact ⟨π.symm c, by rw [Equiv.apply_symm_apply, hg.2 c]⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    cases p₁ with | mk pi1 g1 =>
    cases p₂ with | mk pi2 g2 =>
    obtain ⟨hπ₁, hg₁⟩ := Finset.mem_product.mp hp₁
    obtain ⟨hπ₂, hg₂⟩ := Finset.mem_product.mp hp₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ₁ hg₁ hπ₂ hg₂
    have hπEq : pi1 = pi2 := by
      apply Equiv.ext; intro u
      have := congrArg Γ.color (congrFun hEq u)
      simpa [hg₁.2, hg₂.2] using this
    subst hπEq
    exact Prod.ext rfl (funext fun v => by
      have := congrFun hEq (pi1.symm v)
      simpa using this)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨hhom, hsurj⟩ := hf
    let π : Equiv.Perm (Fin a) :=
      Equiv.ofBijective (fun u => Γ.color (f u)) (Finite.surjective_iff_bijective.mp hsurj)
    have hπ_aut : IsAut H π := hbij_hom_isAut π fun u v hadj =>
      Γ.edge_compat (f u) (f v) (hhom u v hadj)
    let g : Fin a → Fin Γ.numV := fun u => f (π.symm u)
    have hg : IsColHom H Γ g := by
      refine ⟨fun u v hadj => hhom (π.symm u) (π.symm v) ?_, fun u => ?_⟩
      · have h := hπ_aut (π.symm u) (π.symm v)
        simp only [Equiv.apply_symm_apply] at h
        exact h.symm.trans hadj
      · change π (π.symm u) = u
        exact π.apply_symm_apply u
    refine ⟨(π, g), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ_aut⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩⟩, ?_⟩
    funext u; dsimp [g]; simp

/-- **Exact `2^{|V(H)|}`-Query `CountTuringRed` from `#ColHom(H, ·)` to `#Hom(H, ·)`:**
valid for EVERY simple graph `H` with zero core/connectivity assumptions. -/
noncomputable def colHom_to_hom_countTuringRed {a : ℕ} (H : SimpleGraphSpec a) :
    CountTuringRed (colHostSize (H := H)) graphObjSize
      (fun Γ => colHomCount H Γ) (fun G => homCount H G.2) := by
  classical
  let allSubsets : List (Finset (Fin a)) := (Finset.univ : Finset (Finset (Fin a))).toList
  refine
    { queries := fun Γ => allSubsets.map (colorSubhost Γ)
      eval := fun Γ o =>
        ((∑ S : Finset (Fin a), (-1 : ℤ) ^ (a - S.card) * (o (colorSubhost Γ S) : ℤ)) /
          (autCount H : ℤ)).toNat
      local_eval := fun Γ o₁ o₂ hagree => by
        congr 2
        refine Finset.sum_congr rfl fun S _ => ?_
        have hmem : colorSubhost Γ S ∈ allSubsets.map (colorSubhost Γ) :=
          List.mem_map.mpr ⟨S, Finset.mem_toList.mpr (Finset.mem_univ S), rfl⟩
        rw [hagree _ hmem]
      correct := fun Γ => by
        have hIE := colSurjHomCount_eq_sum_hom_subsets H Γ
        rw [← hIE, colSurjHomCount_eq_autCount_mul_colHomCount H Γ]
        have hpos : (autCount H : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (autCount_pos H))
        rw [Nat.cast_mul, Int.mul_ediv_cancel_left _ hpos]
        exact (Int.toNat_natCast _).symm
      qC := 2 ^ a
      qK := 0
      queries_len_le := fun Γ => by
        rw [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_finset,
          Fintype.card_fin, pow_zero, mul_one]
      sC := 1
      sK := 1
      query_size_le := fun Γ G hG => by
        obtain ⟨S, _, rfl⟩ := List.mem_map.mp hG
        dsimp only [colorSubhost, inducedSubgraph, graphObjSize, colHostSize]
        rw [one_mul, pow_one]
        exact (Finset.card_le_univ _).trans (by simp [Fintype.card_fin]) }

/-- Vertex validity predicate in `gridCliqueHost k G`: diagonal cells `(i, i)` require `u = v`,
while off-diagonal cells `(i, j)` require `G.adj u v = true`. -/
def GridCellValid (k : ℕ) {b : ℕ} (G : SimpleGraphSpec b) (cell : Fin (k * k))
    (u v : Fin b) : Bool :=
  if cell.val / k = cell.val % k then decide (u = v) else G.adj u v

/-- **`k × k` Grid-Clique Coding Host (`gridCliqueHost k G`):**
vertices encode `(cell, u, v) ∈ Fin (k * k) × Fin b × Fin b`; horizontal edges preserve `u`,
vertical edges preserve `v`, and both endpoints must satisfy `GridCellValid`. -/
def gridCliqueHost (k : ℕ) {b : ℕ} (G : SimpleGraphSpec b) : ColoredHost (grid2Simple k) where
  numV := k * k * (b * b)
  color x := ⟨x.val / (b * b), by
    by_cases hb : b = 0
    · subst hb; simp at x; exact x.elim0
    · exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (Nat.mul_comm _ _))⟩
  graph :=
    { adj := fun x y =>
        if hb : 0 < b then
          let cellX : Fin (k * k) := ⟨x.val / (b * b),
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.isLt (Nat.mul_comm _ _))⟩
          let cellY : Fin (k * k) := ⟨y.val / (b * b),
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq y.isLt (Nat.mul_comm _ _))⟩
          let remX := x.val % (b * b)
          let remY := y.val % (b * b)
          let uX : Fin b := ⟨remX / b, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hb hb))⟩
          let vX : Fin b := ⟨remX % b, Nat.mod_lt _ hb⟩
          let uY : Fin b := ⟨remY / b, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hb hb))⟩
          let vY : Fin b := ⟨remY % b, Nat.mod_lt _ hb⟩
          let rX := cellX.val / k; let cX := cellX.val % k
          let rY := cellY.val / k; let cY := cellY.val % k
          GridCellValid k G cellX uX vX && GridCellValid k G cellY uY vY &&
            ((decide (rX = rY ∧ (cX + 1 = cY ∨ cY + 1 = cX)) && decide (uX = uY)) ||
             (decide (cX = cY ∧ (rX + 1 = rY ∨ rY + 1 = rX)) && decide (vX = vY)))
        else false
      symm := fun x y => by
        by_cases hb : 0 < b
        · simp only [hb, ↓reduceDIte, Bool.and_assoc]
          have h1 : ∀ a₁ a₂ b₁ b₂ : Bool, (a₁ && a₂ && (b₁ || b₂)) = (a₂ && a₁ && (b₁ || b₂)) := by
            intro a₁ a₂ b₁ b₂; cases a₁ <;> cases a₂ <;> simp
          have hEq1 : decide (x.val / (b * b) / k = y.val / (b * b) / k ∧
                (x.val / (b * b) % k + 1 = y.val / (b * b) % k ∨
                 y.val / (b * b) % k + 1 = x.val / (b * b) % k)) =
              decide (y.val / (b * b) / k = x.val / (b * b) / k ∧
                (y.val / (b * b) % k + 1 = x.val / (b * b) % k ∨
                 x.val / (b * b) % k + 1 = y.val / (b * b) % k)) := by
            simp only [decide_eq_decide]; tauto
          have hEq2 : decide (x.val / (b * b) % k = y.val / (b * b) % k ∧
                (x.val / (b * b) / k + 1 = y.val / (b * b) / k ∨
                 y.val / (b * b) / k + 1 = x.val / (b * b) / k)) =
              decide (y.val / (b * b) % k = x.val / (b * b) % k ∧
                (y.val / (b * b) / k + 1 = x.val / (b * b) / k ∨
                 x.val / (b * b) / k + 1 = y.val / (b * b) / k)) := by
            simp only [decide_eq_decide]; tauto
          have hEqU : decide ((⟨x.val % (b * b) / b, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hb hb))⟩ : Fin b) =
                ⟨y.val % (b * b) / b, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hb hb))⟩) =
              decide ((⟨y.val % (b * b) / b, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hb hb))⟩ : Fin b) =
                ⟨x.val % (b * b) / b, Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hb hb))⟩) := by
            simp only [eq_comm]
          have hEqV : decide ((⟨x.val % (b * b) % b, Nat.mod_lt _ hb⟩ : Fin b) =
                ⟨y.val % (b * b) % b, Nat.mod_lt _ hb⟩) =
              decide ((⟨y.val % (b * b) % b, Nat.mod_lt _ hb⟩ : Fin b) =
                ⟨x.val % (b * b) % b, Nat.mod_lt _ hb⟩) := by
            simp only [eq_comm]
          rw [hEq1, hEq2, hEqU, hEqV]
          cases GridCellValid k G ⟨x.val / (b * b), _⟩ _ _ <;>
            cases GridCellValid k G ⟨y.val / (b * b), _⟩ _ _ <;> simp
        · simp [hb]
      irrefl := fun x => by
        by_cases hb : 0 < b <;> simp [hb] }
  edge_compat := fun x y hadj => by
    by_cases hb : 0 < b
    · simp only [hb, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hadj
      dsimp only [grid2Simple]
      rw [decide_eq_true_eq]
      rcases hadj.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    · simp [hb] at hadj

private def encodeGridCliqueVert (k b : ℕ) (cell : Fin (k * k)) (u v : Fin b) :
    Fin (k * k * (b * b)) :=
  ⟨cell.val * (b * b) + (u.val * b + v.val), by
    have huv : u.val * b + v.val < b * b := by
      calc u.val * b + v.val < u.val * b + b := Nat.add_lt_add_left v.isLt _
        _ = (u.val + 1) * b := (Nat.succ_mul u.val b).symm
        _ ≤ b * b := Nat.mul_le_mul_right b u.isLt
    calc cell.val * (b * b) + (u.val * b + v.val)
        < cell.val * (b * b) + (b * b) := Nat.add_lt_add_left huv _
      _ = (cell.val + 1) * (b * b) := (Nat.succ_mul cell.val _).symm
      _ ≤ k * k * (b * b) := Nat.mul_le_mul_right _ cell.isLt⟩

/-- **Exact Grid-Clique Bijection (`colHomCount_gridCliqueHost_eq_injCount`):**
for every `k ≥ 2` and every host graph `G`, `colHom(grid2Simple k, gridCliqueHost k G)` equals
`injCount (completeGraph k) G = k! · subCount (completeGraph k) G`. -/
theorem colHomCount_gridCliqueHost_eq_injCount (k : ℕ) (hk : 2 ≤ k)
    {b : ℕ} (G : SimpleGraphSpec b) :
    colHomCount (grid2Simple k) (gridCliqueHost k G) = injCount (completeGraph k) G := by
  by_cases hb : 0 < b
  · have hbb : 0 < b * b := Nat.mul_pos hb hb
    have hkk : 0 < k := by omega
    unfold colHomCount injCount
    symm
    refine Finset.card_bij
      (fun (w : Fin k → Fin b) _ => fun cell : Fin (k * k) =>
        encodeGridCliqueVert k b cell (w ⟨cell.val / k, Nat.div_lt_of_lt_mul cell.isLt⟩)
          (w ⟨cell.val % k, Nat.mod_lt _ hkk⟩))
      ?_ ?_ ?_
    · -- Forward map: any injective `K_k → G` yields a valid `grid2Simple k`-colored homomorphism.
      intro w hw
      obtain ⟨_, hw⟩ := Finset.mem_filter.mp hw
      simp only [IsInjHom, IsHom, completeGraph] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hdiv_enc : ∀ (cell : Fin (k * k)) (u v : Fin b),
          (encodeGridCliqueVert k b cell u v).val / (b * b) = cell.val ∧
          (encodeGridCliqueVert k b cell u v).val % (b * b) / b = u.val ∧
          (encodeGridCliqueVert k b cell u v).val % (b * b) % b = v.val := by
        intro cell u v
        have huv : u.val * b + v.val < b * b := by
          calc u.val * b + v.val < u.val * b + b := Nat.add_lt_add_left v.isLt _
            _ = (u.val + 1) * b := (Nat.succ_mul u.val b).symm
            _ ≤ b * b := Nat.mul_le_mul_right b u.isLt
        have h1 : (cell.val * (b * b) + (u.val * b + v.val)) / (b * b) = cell.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hbb, Nat.div_eq_of_lt huv, Nat.add_zero]
        have h2 : (cell.val * (b * b) + (u.val * b + v.val)) % (b * b) = u.val * b + v.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt huv]
        have h3 : (u.val * b + v.val) / b = u.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
        have h4 : (u.val * b + v.val) % b = v.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
        exact ⟨h1, by dsimp [encodeGridCliqueVert]; rw [h2, h3],
          by dsimp [encodeGridCliqueVert]; rw [h2, h4]⟩
      have hvalid : ∀ cell : Fin (k * k),
          GridCellValid k G cell (w ⟨cell.val / k, Nat.div_lt_of_lt_mul cell.isLt⟩)
            (w ⟨cell.val % k, Nat.mod_lt _ hkk⟩) = true := by
        intro cell
        unfold GridCellValid
        by_cases heq : cell.val / k = cell.val % k
        · simp only [heq, ↓reduceIte, decide_eq_true_eq]
        · simp only [heq, ↓reduceIte]
          exact hw.1 _ _ (decide_eq_true (fun h => heq (congrArg Fin.val h)))
      refine ⟨fun c1 c2 hadj => ?_, fun cell => ?_⟩
      · dsimp only [gridCliqueHost]
        simp only [hb, ↓reduceDIte]
        let u1 : Fin b := w ⟨c1.val / k, Nat.div_lt_of_lt_mul c1.isLt⟩
        let v1 : Fin b := w ⟨c1.val % k, Nat.mod_lt _ hkk⟩
        let u2 : Fin b := w ⟨c2.val / k, Nat.div_lt_of_lt_mul c2.isLt⟩
        let v2 : Fin b := w ⟨c2.val % k, Nat.mod_lt _ hkk⟩
        obtain ⟨h1a, h1b, h1c⟩ := hdiv_enc c1 u1 v1
        obtain ⟨h2a, h2b, h2c⟩ := hdiv_enc c2 u2 v2
        let e1 := encodeGridCliqueVert k b c1 u1 v1
        let e2 := encodeGridCliqueVert k b c2 u2 v2
        have hu1 : (⟨e1.val % (b * b) / b,
            Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hb hb))⟩ : Fin b) = u1 := Fin.ext h1b
        have hv1 : (⟨e1.val % (b * b) % b, Nat.mod_lt _ hb⟩ : Fin b) = v1 := Fin.ext h1c
        have hu2 : (⟨e2.val % (b * b) / b,
            Nat.div_lt_of_lt_mul (Nat.mod_lt _ (Nat.mul_pos hb hb))⟩ : Fin b) = u2 := Fin.ext h2b
        have hv2 : (⟨e2.val % (b * b) % b, Nat.mod_lt _ hb⟩ : Fin b) = v2 := Fin.ext h2c
        change ((GridCellValid k G ⟨e1.val / (b * b), _⟩ ⟨e1.val % (b * b) / b, _⟩ ⟨e1.val % (b * b) % b, _⟩ &&
            GridCellValid k G ⟨e2.val / (b * b), _⟩ ⟨e2.val % (b * b) / b, _⟩ ⟨e2.val % (b * b) % b, _⟩) && _) = true
        simp only [hu1, hv1, hu2, hv2, u1, v1, u2, v2, hvalid c1, hvalid c2, Bool.true_and,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, e1, e2, h1a, h2a]
        dsimp only [grid2Simple] at hadj; rw [decide_eq_true_eq] at hadj
        rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
        · left; exact ⟨⟨hr, hc⟩, congrArg w (Fin.ext hr)⟩
        · right; exact ⟨⟨hc, hr⟩, congrArg w (Fin.ext hc)⟩
      · apply Fin.ext
        exact (hdiv_enc cell (w ⟨cell.val / k, _⟩) (w ⟨cell.val % k, _⟩)).1
    · -- Injectivity: read `w i` off diagonal cell `(i, i)`.
      intro w₁ _ w₂ _ hEq
      funext i
      let diag : Fin (k * k) := rectGridVert k k i.val i.val i.isLt i.isLt
      have hd : diag.val / k = i.val := by
        dsimp [diag, rectGridVert]
        rw [Nat.mul_comm, Nat.mul_add_div hkk, Nat.div_eq_of_lt i.isLt, Nat.add_zero]
      have hm : diag.val % k = i.val := by
        dsimp [diag, rectGridVert]
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      have hval := congrArg Fin.val (congrFun hEq diag)
      dsimp only [encodeGridCliqueVert] at hval
      let d1 : Fin k := ⟨diag.val / k, Nat.div_lt_of_lt_mul diag.isLt⟩
      let d2 : Fin k := ⟨diag.val % k, Nat.mod_lt _ hkk⟩
      have huv1 : (w₁ d1).val * b + (w₁ d2).val < b * b := by
        calc _ < (w₁ d1).val * b + b := Nat.add_lt_add_left (w₁ d2).isLt _
          _ = ((w₁ d1).val + 1) * b := (Nat.succ_mul _ b).symm
          _ ≤ b * b := Nat.mul_le_mul_right b (w₁ d1).isLt
      have huv2 : (w₂ d1).val * b + (w₂ d2).val < b * b := by
        calc _ < (w₂ d1).val * b + b := Nat.add_lt_add_left (w₂ d2).isLt _
          _ = ((w₂ d1).val + 1) * b := (Nat.succ_mul _ b).symm
          _ ≤ b * b := Nat.mul_le_mul_right b (w₂ d1).isLt
      have hmod := congrArg (· % (b * b)) hval
      rw [Nat.mul_comm diag.val, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt huv1, Nat.mod_eq_of_lt huv2] at hmod
      have hdiv := congrArg (· / b) hmod
      rw [Nat.mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero,
        Nat.mul_comm _ b, Nat.mul_add_div hb, Nat.div_eq_of_lt (Fin.isLt _), Nat.add_zero] at hdiv
      have hi_eq : d1 = i := Fin.ext hd
      rw [hi_eq] at hdiv
      exact Fin.ext hdiv
    · -- Surjectivity: extract `w i` from row `i` (constant `u`) and column `j` (constant `v`).
      intro f hf
      obtain ⟨_, hhom, hcol⟩ := Finset.mem_filter.mp hf
      let uOf : Fin (k * k) → Fin b := fun cell =>
        ⟨(f cell).val % (b * b) / b, Nat.div_lt_of_lt_mul (Nat.mod_lt _ hbb)⟩
      let vOf : Fin (k * k) → Fin b := fun cell =>
        ⟨(f cell).val % (b * b) % b, Nat.mod_lt _ hb⟩
      have hcol_div : ∀ cell : Fin (k * k), (f cell).val / (b * b) = cell.val := fun cell => by
        have := congrArg Fin.val (hcol cell)
        dsimp only [gridCliqueHost] at this; exact this
      -- Step 1: every cell has `GridCellValid k G cell (uOf cell) (vOf cell) = true` (since `k ≥ 2`
      -- gives every cell a horizontal neighbor).
      have hcell_valid : ∀ cell : Fin (k * k),
          GridCellValid k G cell (uOf cell) (vOf cell) = true := by
        intro cell
        let r := cell.val / k; let c := cell.val % k
        have hr : r < k := Nat.div_lt_of_lt_mul cell.isLt
        have hc : c < k := Nat.mod_lt _ hkk
        let c' := if c + 1 < k then c + 1 else c - 1
        have hc' : c' < k := by dsimp [c']; split_ifs <;> omega
        let nb : Fin (k * k) := rectGridVert k k r c' hr hc'
        have hnb_r : nb.val / k = r := by
          dsimp [nb, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_div hkk, Nat.div_eq_of_lt hc', Nat.add_zero]
        have hnb_c : nb.val % k = c' := by
          dsimp [nb, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']
        have hadj : (grid2Simple k).adj cell nb = true := by
          dsimp only [grid2Simple]
          rw [hnb_r, hnb_c, decide_eq_true_eq]
          left; refine ⟨rfl, ?_⟩
          dsimp [c']; split_ifs <;> omega
        have hgh := hhom cell nb hadj
        dsimp only [gridCliqueHost] at hgh
        simp only [hb, ↓reduceDIte, Bool.and_eq_true] at hgh
        have hcell_eq : (⟨(f cell).val / (b * b),
            Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (f cell).isLt (Nat.mul_comm _ _))⟩ : Fin (k * k)) = cell :=
          Fin.ext (hcol_div cell)
        simpa [hcell_eq, uOf, vOf] using hgh.1.1
      -- Step 2: `uOf` is constant along every row `r`, and `vOf` is constant along every column `c`.
      have hu_row : ∀ (r c : ℕ) (hr : r < k) (hc : c < k),
          uOf (rectGridVert k k r c hr hc) = uOf (rectGridVert k k r 0 hr hkk) := by
        intro r c hr hc
        induction c with
        | zero => rfl
        | succ c ih =>
            let cell1 := rectGridVert k k r c hr (by omega)
            let cell2 := rectGridVert k k r (c + 1) hr hc
            have h1r : cell1.val / k = r := by
              dsimp [cell1, rectGridVert]
              rw [Nat.mul_comm, Nat.mul_add_div hkk, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have h1c : cell1.val % k = c := by
              dsimp [cell1, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            have h2r : cell2.val / k = r := by
              dsimp [cell2, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_div hkk, Nat.div_eq_of_lt hc, Nat.add_zero]
            have h2c : cell2.val % k = c + 1 := by
              dsimp [cell2, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
            have hadj : (grid2Simple k).adj cell1 cell2 = true := by
              dsimp only [grid2Simple]; rw [h1r, h1c, h2r, h2c]; simp
            have hgh := hhom cell1 cell2 hadj
            dsimp only [gridCliqueHost] at hgh
            simp only [hb, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hgh
            have hu_eq : uOf cell1 = uOf cell2 := by
              rcases hgh.2 with ⟨_, h⟩ | ⟨⟨hce, _⟩, _⟩
              · exact h
              · exfalso; rw [hcol_div cell1, hcol_div cell2, h1c, h2c] at hce; omega
            exact hu_eq.symm.trans (ih (by omega))
      have hv_col : ∀ (r c : ℕ) (hr : r < k) (hc : c < k),
          vOf (rectGridVert k k r c hr hc) = vOf (rectGridVert k k 0 c hkk hc) := by
        intro r c hr hc
        induction r with
        | zero => rfl
        | succ r ih =>
            let cell1 := rectGridVert k k r c (by omega) hc
            let cell2 := rectGridVert k k (r + 1) c hr hc
            have h1r : cell1.val / k = r := by
              dsimp [cell1, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_div hkk, Nat.div_eq_of_lt hc, Nat.add_zero]
            have h1c : cell1.val % k = c := by
              dsimp [cell1, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
            have h2r : cell2.val / k = r + 1 := by
              dsimp [cell2, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_div hkk, Nat.div_eq_of_lt hc, Nat.add_zero]
            have h2c : cell2.val % k = c := by
              dsimp [cell2, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
            have hadj : (grid2Simple k).adj cell1 cell2 = true := by
              dsimp only [grid2Simple]; rw [h1r, h1c, h2r, h2c]; simp
            have hgh := hhom cell1 cell2 hadj
            dsimp only [gridCliqueHost] at hgh
            simp only [hb, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hgh
            have hv_eq : vOf cell1 = vOf cell2 := by
              rcases hgh.2 with ⟨⟨hre, _⟩, _⟩ | ⟨_, h⟩
              · exfalso; rw [hcol_div cell1, hcol_div cell2, h1r, h2r] at hre; omega
              · exact h
            exact hv_eq.symm.trans (ih (by omega))
      let w : Fin k → Fin b := fun i => uOf (rectGridVert k k i.val 0 i.isLt hkk)
      have hv_eq_w : ∀ j : Fin k, vOf (rectGridVert k k 0 j.val hkk j.isLt) = w j := by
        intro j
        let diag := rectGridVert k k j.val j.val j.isLt j.isLt
        have hdr : diag.val / k = j.val := by
          dsimp [diag, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_div hkk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hdc : diag.val % k = j.val := by
          dsimp [diag, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hdv := hcell_valid diag
        unfold GridCellValid at hdv
        simp only [hdr, hdc, ↓reduceIte, decide_eq_true_eq] at hdv
        rw [← hv_col j.val j.val j.isLt j.isLt, ← hdv, hu_row j.val j.val j.isLt j.isLt]
      have hw_hom : IsHom (completeGraph k) G w := by
        intro i j hadj
        dsimp only [completeGraph] at hadj; rw [decide_eq_true_eq] at hadj
        let cell := rectGridVert k k i.val j.val i.isLt j.isLt
        have hcr : cell.val / k = i.val := by
          dsimp [cell, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_div hkk, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
        have hcc : cell.val % k = j.val := by
          dsimp [cell, rectGridVert]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hcv := hcell_valid cell
        unfold GridCellValid at hcv
        have hne : i.val ≠ j.val := fun h => hadj (Fin.ext h)
        simp only [hcr, hcc, hne, ↓reduceIte] at hcv
        rwa [hu_row i.val j.val i.isLt j.isLt, hv_col i.val j.val i.isLt j.isLt, hv_eq_w j] at hcv
      have hw_inj : Function.Injective w := fun i j heq => by
        by_contra hne
        have hadj := hw_hom i j (decide_eq_true hne)
        rw [heq, G.irrefl] at hadj; cases hadj
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_hom, hw_inj⟩, ?_⟩
      funext cell
      apply Fin.ext
      dsimp only [encodeGridCliqueVert]
      let r := cell.val / k; let c := cell.val % k
      have hr : r < k := Nat.div_lt_of_lt_mul cell.isLt
      have hc : c < k := Nat.mod_lt _ hkk
      have hcell_eq : cell = rectGridVert k k r c hr hc := by
        apply Fin.ext; dsimp [rectGridVert, r, c]
        have := Nat.div_add_mod cell.val k; rw [Nat.mul_comm] at this; omega
      have hu_eq : w ⟨r, hr⟩ = uOf cell := by
        dsimp only [w]; rw [hcell_eq, hu_row r c hr hc]
      have hv_eq : w ⟨c, hc⟩ = vOf cell := by
        rw [← hv_eq_w ⟨c, hc⟩, hcell_eq, hv_col r c hr hc]
      rw [hu_eq, hv_eq]
      dsimp only [uOf, vOf]
      have hdm1 := Nat.div_add_mod (f cell).val (b * b)
      have hdm2 := Nat.div_add_mod ((f cell).val % (b * b)) b
      rw [hcol_div cell, Nat.mul_comm (b * b)] at hdm1
      rw [Nat.mul_comm b] at hdm2
      omega
  · -- Degenerate `b = 0`: both sides are `0` since `k ≥ 2 > 0`.
    have hb0 : b = 0 := by omega
    subst hb0
    have h1 : colHomCount (grid2Simple k) (gridCliqueHost k G) = 0 := by
      unfold colHomCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _; exact (f ⟨0, by nlinarith⟩).elim0
    have h2 : injCount (completeGraph k) G = 0 := by
      unfold injCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _; exact (f ⟨0, by omega⟩).elim0
    rw [h1, h2]

/-- Constructive graph minor witness `H' ≤_minor H`: a partial projection `proj : Fin a → Option (Fin a')`
whose fibers (branch sets) are nonempty and connected in `H`, with at least one `H`-edge between the
branch sets of every adjacent pair in `H'`. -/
structure GraphMinor {a' a : ℕ} (H' : SimpleGraphSpec a') (H : SimpleGraphSpec a) : Type where
  -- Partial projection mapping each vertex of `H` to its branch set in `H'` (or `none` if deleted).
  proj : Fin a → Option (Fin a')
  -- Canonical representative vertex in `H` for each branch set `u' : Fin a'`.
  rep : Fin a' → Fin a
  -- Every representative lies in its own branch set.
  rep_proj : ∀ u' : Fin a', proj (rep u') = some u'
  -- Connectedness of each branch set: every vertex in fiber `u'` reaches `rep u'` via intra-fiber edges.
  fiber_conn : ∀ (u' : Fin a') (x : Fin a), proj x = some u' →
    Relation.ReflTransGen (fun y z : Fin a => proj y = some u' ∧ proj z = some u' ∧ H.adj y z = true)
      x (rep u')
  -- Every edge `(u', v')` of `H'` is witnessed by at least one `H`-edge between their fibers.
  edge_wit : ∀ u' v' : Fin a', H'.adj u' v' = true →
    ∃ x y : Fin a, proj x = some u' ∧ proj y = some v' ∧ H.adj x y = true

/-- **Minor-Contraction Parsimonious Reduction (`colHom_minor_parsimoniousRed`):**
whenever `GraphMinor H' H`, `#ColHom(H', ·)` reduces parsimoniously in linear vertex size
(`≤ a · (|V(Γ')| + 1)`) to `#ColHom(H, ·)`. -/
noncomputable def colHom_minor_parsimoniousRed {a' a : ℕ} {H' : SimpleGraphSpec a'} {H : SimpleGraphSpec a}
    (M : GraphMinor H' H) :
    ParsimoniousRed (colHostSize (H := H')) (colHostSize (H := H))
      (fun Γ' => colHomCount H' Γ') (fun Γ => colHomCount H Γ) := by
  let cellFinset (Γ' : ColoredHost H') (x : Fin a) : Finset (Fin (Γ'.numV + 1)) :=
    match M.proj x with
    | some u' =>
        Finset.univ.filter fun s : Fin (Γ'.numV + 1) =>
          ∃ hs : s.val < Γ'.numV, Γ'.color ⟨s.val, hs⟩ = u'
    | none => {⟨Γ'.numV, Nat.lt_succ_self _⟩}
  let validVerts (Γ' : ColoredHost H') : Finset (Fin a × Fin (Γ'.numV + 1)) :=
    Finset.univ.filter fun p => p.2 ∈ cellFinset Γ' p.1
  let liftAdj (Γ' : ColoredHost H') (p₁ p₂ : Fin a × Fin (Γ'.numV + 1)) : Bool :=
    H.adj p₁.1 p₂.1 &&
      match M.proj p₁.1, M.proj p₂.1 with
      | some u₁, some u₂ =>
          if u₁ = u₂ then decide (p₁.2 = p₂.2)
          else if H'.adj u₁ u₂ then
            if hs₁ : p₁.2.val < Γ'.numV then
              if hs₂ : p₂.2.val < Γ'.numV then
                Γ'.graph.adj ⟨p₁.2.val, hs₁⟩ ⟨p₂.2.val, hs₂⟩
              else false
            else false
          else true
      | _, _ => true
  let liftHostExact (Γ' : ColoredHost H') : ColoredHost H :=
    let V := validVerts Γ'
    let eV : Fin V.card ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
    { numV := V.card
      color := fun i => (eV i).1.1
      graph :=
        { adj := fun i j => liftAdj Γ' (eV i).1 (eV j).1
          symm := fun i j => by
            dsimp only [liftAdj]
            generalize (eV i).1 = p₁
            generalize (eV j).1 = p₂
            rw [H.symm]
            cases M.proj p₁.1 <;> cases M.proj p₂.1
            · rfl
            · rfl
            · rfl
            · rename_i u₁ u₂
              by_cases hu : u₁ = u₂
              · subst hu
                simp only [↓reduceIte, eq_comm]
              · have hu' : u₂ ≠ u₁ := Ne.symm hu
                simp only [hu, hu', ↓reduceIte, H'.symm u₁ u₂]
                cases H'.adj u₂ u₁
                · rfl
                · by_cases hs₁ : p₁.2.val < Γ'.numV <;>
                    by_cases hs₂ : p₂.2.val < Γ'.numV <;>
                    simp only [hs₁, hs₂, ↓reduceDIte, Γ'.graph.symm]
          irrefl := fun i => by simp [liftAdj, H.irrefl] }
      edge_compat := fun i j hadj => by
        dsimp only [liftAdj] at hadj; rw [Bool.and_eq_true] at hadj; exact hadj.1 }
  refine
    { map := liftHostExact
      c := a + 1
      k := 1
      size_le := fun Γ' => by
        dsimp only [colHostSize, liftHostExact, validVerts]
        rw [pow_one]
        calc (Finset.univ.filter fun p : Fin a × Fin (Γ'.numV + 1) => p.2 ∈ cellFinset Γ' p.1).card
            ≤ (Finset.univ : Finset (Fin a × Fin (Γ'.numV + 1))).card := Finset.card_filter_le _ _
          _ = a * (Γ'.numV + 1) := by simp [Fintype.card_prod, Fintype.card_fin]
          _ ≤ (a + 1) * (Γ'.numV + 2) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
      count_eq := fun Γ' => by
        let V := validVerts Γ'
        let eV : Fin V.card ≃ V := (Fintype.equivFinOfCardEq (Fintype.card_coe V)).symm
        unfold colHomCount
        refine Finset.card_bij
          (fun (g : Fin a' → Fin Γ'.numV) hg => fun x : Fin a =>
            eV.symm ⟨(x, match M.proj x with
              | some u' => ⟨(g u').val, Nat.lt_succ_of_lt (g u').isLt⟩
              | none => ⟨Γ'.numV, Nat.lt_succ_self _⟩), by
              simp only [V, validVerts, Finset.mem_filter, Finset.mem_univ, true_and, cellFinset]
              cases hx : M.proj x with
              | none => exact Finset.mem_singleton_self _
              | some u' =>
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  have hg' := (Finset.mem_filter.mp hg).2
                  exact ⟨(g u').isLt, hg'.2 u'⟩⟩)
          ?_ ?_ ?_
        · -- Forward map lands in `IsColHom H (liftHostExact Γ')`.
          intro g hg
          have hg' : IsColHom H' Γ' g := (Finset.mem_filter.mp hg).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x₁ x₂ hadj => ?_, fun x => ?_⟩
          · dsimp only [liftHostExact]
            change liftAdj Γ' (eV (eV.symm _)).1 (eV (eV.symm _)).1 = true
            simp only [Equiv.apply_symm_apply]
            dsimp only [liftAdj]
            simp only [hadj, Bool.true_and]
            cases hx₁ : M.proj x₁ <;> cases hx₂ : M.proj x₂
            · rfl
            · rfl
            · rfl
            · rename_i u₁ u₂
              by_cases hu : u₁ = u₂
              · subst hu; simp
              · simp only [hu, ↓reduceIte]
                by_cases hH' : H'.adj u₁ u₂ = true
                · simp only [hH', ↓reduceIte, (g u₁).isLt, (g u₂).isLt, ↓reduceDIte]
                  exact hg'.1 u₁ u₂ hH'
                · simp [hH']
          · dsimp only [liftHostExact]
            change (eV (eV.symm _)).1.1 = x
            simp only [Equiv.apply_symm_apply]
        · -- Injectivity: read `g u'` off `M.rep u'`.
          intro g₁ hg₁ g₂ hg₂ hEq
          funext u'
          have hx := congrFun hEq (M.rep u')
          have hpair := congrArg (fun i => (eV i).1.2.val) hx
          simp only [Equiv.apply_symm_apply, M.rep_proj u'] at hpair
          exact Fin.ext hpair
        · -- Surjectivity: branch-set connectedness forces `f` to be constant on each fiber!
          intro f hf
          obtain ⟨_, hhom, hcol⟩ := Finset.mem_filter.mp hf
          have hf_first : ∀ x : Fin a, (eV (f x)).1.1 = x := hcol
          have hf_mem : ∀ x : Fin a, (eV (f x)).1.2 ∈ cellFinset Γ' x := fun x => by
            have hm := (eV (f x)).2
            simp only [V, validVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            rwa [hf_first x] at hm
          have hf_lt : ∀ (x : Fin a) (u' : Fin a'), M.proj x = some u' →
              ∃ hs : (eV (f x)).1.2.val < Γ'.numV, Γ'.color ⟨(eV (f x)).1.2.val, hs⟩ = u' := by
            intro x u' hpx
            have hm := hf_mem x
            simp only [cellFinset, hpx, Finset.mem_filter, Finset.mem_univ, true_and] at hm
            exact hm
          -- Constant across intra-fiber edges!
          have hf_const : ∀ (u' : Fin a') (x : Fin a), M.proj x = some u' →
              (eV (f x)).1.2 = (eV (f (M.rep u'))).1.2 := by
            intro u' x hpx
            have hconst_gen : ∀ {x y : Fin a},
                Relation.ReflTransGen
                  (fun v w => M.proj v = some u' ∧ M.proj w = some u' ∧ H.adj v w = true) x y →
                (eV (f x)).1.2 = (eV (f y)).1.2 := by
              intro x y hpath
              induction hpath with
              | refl => rfl
              | @tail y z _ hstep ih =>
                  obtain ⟨hpy, hpz, hadj⟩ := hstep
                  have hgh : liftAdj Γ' (eV (f y)).1 (eV (f z)).1 = true := hhom y z hadj
                  dsimp only [liftAdj] at hgh
                  simp only [hf_first y, hf_first z, hadj, Bool.true_and, hpy, hpz, ↓reduceIte,
                    decide_eq_true_eq] at hgh
                  exact ih.trans hgh
            exact hconst_gen (M.fiber_conn u' x hpx)
          let g : Fin a' → Fin Γ'.numV := fun u' =>
            ⟨(eV (f (M.rep u'))).1.2.val, (hf_lt (M.rep u') u' (M.rep_proj u')).1⟩
          have hg_valid : IsColHom H' Γ' g := by
            refine ⟨fun u₁ u₂ hadj' => ?_, fun u' => (hf_lt (M.rep u') u' (M.rep_proj u')).2⟩
            obtain ⟨x₁, x₂, hx₁, hx₂, hadj⟩ := M.edge_wit u₁ u₂ hadj'
            have hgh : liftAdj Γ' (eV (f x₁)).1 (eV (f x₂)).1 = true := hhom x₁ x₂ hadj
            dsimp only [liftAdj] at hgh
            have hne : u₁ ≠ u₂ := fun h => by subst h; rw [H'.irrefl] at hadj'; cases hadj'
            have hs₁ := (hf_lt x₁ u₁ hx₁).1
            have hs₂ := (hf_lt x₂ u₂ hx₂).1
            simp only [hf_first x₁, hf_first x₂, hadj, Bool.true_and, hx₁, hx₂, hne, ↓reduceIte,
              hadj', hs₁, hs₂, ↓reduceDIte] at hgh
            have h1 : (⟨(eV (f x₁)).1.2.val, hs₁⟩ : Fin Γ'.numV) = g u₁ :=
              Fin.ext (congrArg (fun z : Fin (Γ'.numV + 1) => z.val) (hf_const u₁ x₁ hx₁))
            have h2 : (⟨(eV (f x₂)).1.2.val, hs₂⟩ : Fin Γ'.numV) = g u₂ :=
              Fin.ext (congrArg (fun z : Fin (Γ'.numV + 1) => z.val) (hf_const u₂ x₂ hx₂))
            rwa [h1, h2] at hgh
          refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_valid⟩, ?_⟩
          funext x
          apply eV.injective
          apply Subtype.ext
          simp only [Equiv.apply_symm_apply]
          apply Prod.ext (hf_first x).symm
          cases hpx : M.proj x with
          | none =>
              have hm := hf_mem x
              simp only [cellFinset, hpx, Finset.mem_singleton] at hm
              exact hm.symm
          | some u' =>
              exact (Fin.ext (congrArg Fin.val (hf_const u' x hpx))).symm }

/-- **Dalmau–Jonsson '04 Grid-to-Clique Counting Reduction (`dj04_grid_clique_countTuringRed`):**
for every `k ≥ 2`, `#Sub(K_k, ·)` reduces via an explicit `Val79CountingReductionCore.CountTuringRed`
to `#Hom(grid2Simple k, ·)`. -/
noncomputable def dj04_grid_clique_countTuringRed (k : ℕ) (hk : 2 ≤ k) :
    CountTuringRed graphObjSize graphObjSize
      (fun G => subCount (completeGraph k) G.2)
      (fun G => homCount (grid2Simple k) G.2) :=
  let red1 : CountTuringRed graphObjSize (colHostSize (H := grid2Simple k))
      (fun G => subCount (completeGraph k) G.2)
      (fun Γ => colHomCount (grid2Simple k) Γ) :=
    { queries := fun G => [gridCliqueHost k G.2]
      eval := fun G o => o (gridCliqueHost k G.2) / Nat.factorial k
      local_eval := fun G o₁ o₂ h => by rw [h _ List.mem_cons_self]
      correct := fun G => by
        rw [colHomCount_gridCliqueHost_eq_injCount k hk G.2,
          injCount_eq_autCount_mul_subCount]
        have haut : autCount (completeGraph k) = Nat.factorial k := by
          unfold autCount
          have hEq : (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => IsAut (completeGraph k) σ) =
              Finset.univ := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            intro u v; dsimp [completeGraph]
            simp only [decide_eq_decide]
            exact ⟨fun h heq => h (congrArg σ heq), fun h heq => h (σ.injective heq)⟩
          rw [hEq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        rw [haut, Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]
      qC := 1
      qK := 0
      queries_len_le := fun _ => by simp
      sC := k * k
      sK := 2
      query_size_le := fun G Γ hΓ => by
        obtain rfl := List.mem_singleton.mp hΓ
        dsimp only [colHostSize, gridCliqueHost, graphObjSize]
        have hsq : G.1 * G.1 ≤ (G.1 + 2) ^ 2 := by nlinarith
        exact Nat.mul_le_mul_left (k * k) hsq }
  countTuringRed_trans red1 (colHom_to_hom_countTuringRed (grid2Simple k))

/-- **Dalmau–Jonsson '04 Minor-Hardness Reduction (`dj04_minor_grid_clique_countTuringRed`):**
for EVERY pattern graph `H` containing the `k × k` grid (`k ≥ 2`) as a minor, `#Sub(K_k, ·)`
reduces via `CountTuringRed` to `#Hom(H, ·)`. -/
noncomputable def dj04_minor_grid_clique_countTuringRed {a : ℕ} (H : SimpleGraphSpec a)
    (k : ℕ) (hk : 2 ≤ k) (M : GraphMinor (grid2Simple k) H) :
    CountTuringRed graphObjSize graphObjSize
      (fun G => subCount (completeGraph k) G.2)
      (fun G => homCount H G.2) :=
  let red1 : CountTuringRed graphObjSize (colHostSize (H := grid2Simple k))
      (fun G => subCount (completeGraph k) G.2)
      (fun Γ => colHomCount (grid2Simple k) Γ) :=
    { queries := fun G => [gridCliqueHost k G.2]
      eval := fun G o => o (gridCliqueHost k G.2) / Nat.factorial k
      local_eval := fun G o₁ o₂ h => by rw [h _ List.mem_cons_self]
      correct := fun G => by
        rw [colHomCount_gridCliqueHost_eq_injCount k hk G.2, injCount_eq_autCount_mul_subCount]
        have haut : autCount (completeGraph k) = Nat.factorial k := by
          unfold autCount
          have hEq : (Finset.univ.filter fun σ : Equiv.Perm (Fin k) => IsAut (completeGraph k) σ) =
              Finset.univ := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            intro u v; dsimp [completeGraph]
            simp only [decide_eq_decide]
            exact ⟨fun h heq => h (congrArg σ heq), fun h heq => h (σ.injective heq)⟩
          rw [hEq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        rw [haut, Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]
      qC := 1
      qK := 0
      queries_len_le := fun _ => by simp
      sC := k * k
      sK := 2
      query_size_le := fun G Γ hΓ => by
        obtain rfl := List.mem_singleton.mp hΓ
        dsimp only [colHostSize, gridCliqueHost, graphObjSize]
        exact Nat.mul_le_mul_left (k * k) (by nlinarith) }
  countTuringRed_trans
    (countTuringRed_trans red1 (parsimoniousRed_to_countTuringRed (colHom_minor_parsimoniousRed M)))
    (colHom_to_hom_countTuringRed H)

/-- **Dalmau–Jonsson '04 `#Hom(ℋ)` Treewidth Dichotomy Package (`dj04_hom_treewidth_dichotomy`):**
combines the bounded-treewidth polynomial DP (`O(|T| · (b + 1)^{w + 1})` table entries), the
exact `m × m` grid treewidth anchor `tw(grid2Simple m) = m`, and the `#Sub(K_k) ≤_T #Hom(H)`
counting Turing reduction whenever `H` contains a `k × k` grid minor (`k ≥ 2`). -/
theorem dj04_hom_treewidth_dichotomy :
    (∀ {a : ℕ} (H : SimpleGraphSpec a) (w : ℕ),
      HasTreeWidth (simpleGraphToHypergraph H) w →
      ∃ td : TreeDecomp (simpleGraphToHypergraph H), td.width ≤ w ∧
        ∀ {b : ℕ} (G : SimpleGraphSpec b),
          homCountDP H td G = homCount H G ∧
          dpTableEntries td.root b ≤ td.root.treeSize * (b + 1) ^ (w + 1)) ∧
    (∀ m : ℕ, 2 ≤ m → treeWidth (simpleGraphToHypergraph (grid2Simple m)) = m) ∧
    (∀ {a : ℕ} (H : SimpleGraphSpec a) (k : ℕ), 2 ≤ k →
      Nonempty (GraphMinor (grid2Simple k) H) →
      Nonempty (CountTuringRed graphObjSize graphObjSize
        (fun G => subCount (completeGraph k) G.2) (fun G => homCount H G.2))) :=
  ⟨fun H w htw => dj04_bounded_treewidth_dp H w htw,
   fun m hm => grid2Simple_tw_exact m hm,
   fun H k hk ⟨M⟩ => ⟨dj04_minor_grid_clique_countTuringRed H k hk M⟩⟩


end PNP.DalmauJonssonTreewidthDichotomyCore
